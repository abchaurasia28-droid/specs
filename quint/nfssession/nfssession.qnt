// SPDX-FileCopyrightText: 2026 The Quint Specs Authors
//
// SPDX-License-Identifier: MIT

/**
 * nfssession.qnt -- the lifetime of one NFSv4.1 session and the requests that
 * use it: who holds it, when it stops admitting work, and when it may be freed.
 *
 * RFC 8881 Section 2.10 gives a session a beginning (CREATE_SESSION) and
 * several ends: DESTROY_SESSION (Section 18.37), the expiry of the client's
 * lease, and the client record being replaced by a new EXCHANGE_ID from the
 * same owner.  None of those ends waits for the requests already using the
 * session, and none of them can: a compound may be in the middle of an
 * operation that takes a long time, and DESTROY_SESSION itself may be sent on
 * a connection other than the one the compound arrived on.  So a server has to
 * answer two questions the RFC leaves to it.
 *
 *   ADMISSION.  Which compounds does the session still serve?  A SEQUENCE
 *   that reaches a session after it was destroyed must be answered
 *   NFS4ERR_BADSESSION (Section 18.46.3).  One that arrived before must run to
 *   completion.  The decision has to be atomic with retirement: a compound is
 *   either admitted before the session starts retiring, or refused.
 *
 *   RETIREMENT.  When is the session's memory no longer reachable?  Not when
 *   it leaves the session table -- a request that already found it still
 *   holds it, and so does every connection that cached it.
 *
 * This model is the smallest one in which both questions have a wrong answer.
 * It does not model a server's replies; it models the session's bookkeeping
 * and requires that no step can use freed memory, that every reference is
 * accounted for, and that nothing is admitted after retirement starts.
 *
 * THE SESSION
 *
 * `session_state` is one of
 *
 *   HYDRATING    being restored from stable storage after a server restart.
 *                It is in the table, but refuses work; a server answers
 *                NFS4ERR_DELAY so the client retries rather than recreating
 *                the session.
 *   ACTIVE       serving compounds.
 *   RETIRING     out of the table, with admitted compounds still running.
 *                It admits nothing more.
 *   RECLAIMABLE  out of the table with no admitted work.  Its per-session
 *                state may be torn down; its memory may still be referenced.
 *   FREED        the last reference has gone.  Nothing may touch it.
 *
 * Three kinds of holder keep it alive, and `refs` counts them:
 *
 *   the session table, while `in_table`;
 *   one connection's cached pointer, while `conn_bound` (the connection the
 *   session was created on, which keeps using it until the connection closes
 *   or binds another session);
 *   each request, while `holds_ref` says so.
 *
 * `admitted` counts the compounds admitted and not yet ended, plus any request
 * that has incremented the count and not yet read the state (see below).
 *
 * A REQUEST
 *
 * `phase` moves each request through
 *
 *   idle -> referenced -> counted -> admitted -> ended -> released
 *                                 -> refused ----------> released
 *           referenced ------------------------------> released
 *
 * referenced: it found the session (in the table, or through its
 * connection's cached pointer) and took its own reference.  counted: it
 * incremented `admitted`.  Then it reads the state: ACTIVE admits it, anything
 * else makes it back the increment out and refuse.  An admitted compound ends
 * once, which unadmits it.  A request releases its reference when it is freed,
 * whatever happened to it.
 *
 * Admission is two steps on purpose.  A server cannot read the state and
 * increment the count in one indivisible step, so it increments first and
 * reads second; retirement reads the count after it has switched the state.
 * One of the two always sees the other, which is what makes a retire landing
 * between the two halves safe, and the model lets it land there.  A request
 * that backs out of a RETIRING session may be the one that brings the count
 * to zero, and it then completes the retirement exactly as the last compound
 * to end would.
 *
 * RETIREMENT never waits.  Under the table's lock it switches the state,
 * unhashes the session and drops the table's reference.  With no admitted
 * work the session is RECLAIMABLE at once; otherwise the last compound to end,
 * or the last request to back out, makes it RECLAIMABLE.  The memory goes when
 * the last reference does, whichever holder that is.
 *
 * WHAT A TRACE IS
 *
 * The state variables are the trace.  There is no `lastOp`: the step taken is
 * always recoverable from the difference between two consecutive states --
 * one request's phase changes, or the table, the connection or the hydration
 * flag does -- and a replay harness maps each difference onto the operation
 * it stands for and compares the counts afterwards.
 */
module nfssession {

    // ==================================================================
    // Configuration
    // ==================================================================

    /// The requests in play, numbered.  Two are enough for every
    /// interleaving that matters: one request admitted while another is
    /// mid-admission when the session retires.
    const REQS: Set[int]

    // ==================================================================
    // State
    // ==================================================================

    var session_state: str
    var refs: int
    var in_table: bool
    var conn_bound: bool
    var admitted: int
    var phase: int -> str
    var holds_ref: int -> bool

    /// The phases in which a request may touch the session's memory.
    pure val USING: Set[str] = Set("referenced", "counted", "admitted", "ended", "refused")

    // ==================================================================
    // Init
    // ==================================================================

    /// The session either is being restored (HYDRATING) or was just created
    /// (ACTIVE).  Either way it is in the table and cached by one connection,
    /// so it holds two references, and no request has touched it.
    action initAs(s: str): bool = all {
        session_state' = s,
        refs' = 2,
        in_table' = true,
        conn_bound' = true,
        admitted' = 0,
        phase' = REQS.mapBy(_ => "idle"),
        holds_ref' = REQS.mapBy(_ => false),
    }

    action init = {
        nondet s = Set("HYDRATING", "ACTIVE").oneOf()
        initAs(s)
    }

    // ==================================================================
    // Actions
    // ==================================================================

    /// Restoration completes; the session starts admitting.
    action finish_hydration = all {
        session_state == "HYDRATING",
        session_state' = "ACTIVE",
        refs' = refs, in_table' = in_table, conn_bound' = conn_bound,
        admitted' = admitted, phase' = phase, holds_ref' = holds_ref,
    }

    /// A request finds the session -- by session id in the table, under the
    /// table's lock, or through its connection's cached pointer -- and takes
    /// its own reference.  A session that is in neither place cannot be found.
    action take_ref(r: int): bool = all {
        phase.get(r) == "idle",
        in_table or conn_bound,
        phase' = phase.set(r, "referenced"),
        holds_ref' = holds_ref.set(r, true),
        refs' = refs + 1,
        session_state' = session_state, in_table' = in_table,
        conn_bound' = conn_bound, admitted' = admitted,
    }

    /// Admission, first half: increment the admitted count, before reading
    /// the state.
    action admit_count(r: int): bool = all {
        phase.get(r) == "referenced",
        phase' = phase.set(r, "counted"),
        admitted' = admitted + 1,
        session_state' = session_state, refs' = refs, in_table' = in_table,
        conn_bound' = conn_bound, holds_ref' = holds_ref,
    }

    /// Admission, second half: read the state.  ACTIVE admits.  Anything else
    /// backs the increment out and refuses -- NFS4ERR_DELAY while HYDRATING,
    /// NFS4ERR_BADSESSION once retirement has started.  Backing out to zero
    /// while RETIRING completes the retirement.
    action admit_check(r: int): bool = all {
        phase.get(r) == "counted",
        if (session_state == "ACTIVE") all {
            phase' = phase.set(r, "admitted"),
            admitted' = admitted,
            session_state' = session_state,
        } else all {
            phase' = phase.set(r, "refused"),
            admitted' = admitted - 1,
            session_state' =
                if (session_state == "RETIRING" and admitted - 1 == 0) "RECLAIMABLE"
                else session_state,
        },
        refs' = refs, in_table' = in_table, conn_bound' = conn_bound,
        holds_ref' = holds_ref,
    }

    /// The compound ends.  An admitted compound unadmits exactly once, and
    /// the last one out of a RETIRING session completes the retirement.
    action end_compound(r: int): bool = all {
        phase.get(r) == "admitted",
        phase' = phase.set(r, "ended"),
        admitted' = admitted - 1,
        session_state' =
            if (session_state == "RETIRING" and admitted - 1 == 0) "RECLAIMABLE"
            else session_state,
        refs' = refs, in_table' = in_table, conn_bound' = conn_bound,
        holds_ref' = holds_ref,
    }

    /// The request is freed and drops its reference.  The last reference
    /// frees the session.
    action release(r: int): bool = all {
        Set("referenced", "ended", "refused").contains(phase.get(r)),
        holds_ref.get(r),
        phase' = phase.set(r, "released"),
        holds_ref' = holds_ref.set(r, false),
        refs' = refs - 1,
        session_state' = if (refs - 1 == 0) "FREED" else session_state,
        in_table' = in_table, conn_bound' = conn_bound, admitted' = admitted,
    }

    /// Retirement: DESTROY_SESSION, lease expiry, or the client record being
    /// replaced.  Under the table's lock, switch to RETIRING, unhash, and
    /// drop the table's reference.  With no admitted work the session is
    /// RECLAIMABLE at once; otherwise the last unadmit completes it.
    action retire = all {
        Set("HYDRATING", "ACTIVE").contains(session_state),
        in_table,
        in_table' = false,
        refs' = refs - 1,
        session_state' =
            if (refs - 1 == 0) "FREED"
            else if (admitted == 0) "RECLAIMABLE"
            else "RETIRING",
        conn_bound' = conn_bound, admitted' = admitted, phase' = phase,
        holds_ref' = holds_ref,
    }

    /// The connection closes, or binds a different session, and drops the
    /// reference its cached pointer held.
    action unbind_conn = all {
        conn_bound,
        conn_bound' = false,
        refs' = refs - 1,
        session_state' = if (refs - 1 == 0) "FREED" else session_state,
        in_table' = in_table, admitted' = admitted, phase' = phase,
        holds_ref' = holds_ref,
    }

    // ==================================================================
    // Step
    // ==================================================================

    /// The only flavour: the three session events and one step of one
    /// request, drawn equally often.  It is disabled only once the session is
    /// FREED, and no walk takes more than 13 steps to get there.
    ///
    /// A random walk usually retires the session before any request has been
    /// admitted, so only about one walk in ten reaches RETIRING.  A narrower
    /// flavour that draws the request step more often does not help much --
    /// a referenced request is as likely to be released as to count itself --
    /// so the interleavings that matter most are pinned by named scenarios in
    /// nfssessionTest.qnt instead, which a config can export as traces.
    action step = any {
        finish_hydration,
        retire,
        unbind_conn,
        nondet r = REQS.oneOf()
        any { take_ref(r), admit_count(r), admit_check(r), end_compound(r), release(r) },
    }

    // ==================================================================
    // Invariants
    // ==================================================================

    /// Nothing touches a freed session.
    val no_use_after_free: bool =
        session_state == "FREED" implies REQS.forall(r => not(USING.contains(phase.get(r))))

    /// Every reference belongs to exactly one holder: the table, the
    /// connection, or a request.
    val refs_exact: bool =
        session_state != "FREED" implies
            refs == (if (in_table) 1 else 0) + (if (conn_bound) 1 else 0)
                    + REQS.filter(r => holds_ref.get(r)).size()

    /// A session past retirement admits nothing.  Any count it still shows
    /// belongs only to requests mid-admission -- counted, not yet checked --
    /// which will read the state and back out.
    val reclaimable_has_no_admitted: bool =
        Set("RECLAIMABLE", "FREED").contains(session_state) implies
            (REQS.forall(r => phase.get(r) != "admitted")
             and admitted == REQS.filter(r => phase.get(r) == "counted").size())

    /// The count is exactly the requests counted or admitted, so every
    /// admitted compound unadmits once.
    val admitted_count_exact: bool =
        admitted == REQS.filter(r => Set("counted", "admitted").contains(phase.get(r))).size()

    /// An admitted request belongs to an ACTIVE or RETIRING session.  This
    /// does not by itself tell a compound admitted before the retire from
    /// one admitted after it in a RETIRING session; that rests on
    /// `admit_check` admitting only from ACTIVE.
    val no_admit_after_retire: bool =
        REQS.forall(r => phase.get(r) == "admitted" implies
            Set("ACTIVE", "RETIRING").contains(session_state))

    val inv: bool = and {
        no_use_after_free,
        refs_exact,
        reclaimable_has_no_admitted,
        admitted_count_exact,
        no_admit_after_retire,
    }
}
