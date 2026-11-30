<!--
SPDX-FileCopyrightText: 2026 The Quint Specs Authors

SPDX-License-Identifier: MIT
-->

# nfssession — the lifetime of an NFSv4.1 session

RFC 8881 gives a session several ends: DESTROY_SESSION (Section 18.37), the
expiry of the client's lease, and the client record being replaced by a new
EXCHANGE_ID from the same owner. None of them waits for the compounds already
using the session. A compound that found the session a moment before it was
destroyed may still be running when the destroy returns, and DESTROY_SESSION
may arrive on a different connection from that compound. The RFC says what the
client sees: a SEQUENCE that reaches a destroyed session gets
NFS4ERR_BADSESSION (Section 18.46.3). It does not say how a server keeps its
own memory consistent while that happens. This suite is about that part.

It is a different kind of model from the others here. They predict replies and
are replayed over the wire. This one predicts the session's bookkeeping, its
lifecycle state, its reference count and its count of admitted compounds, and
a harness replays it in-process against the server's session code, comparing
those after every step.

## What the model says a server must do

Two questions, both left to the server by the RFC.

**Admission.** A compound is either admitted before the session starts
retiring, and then runs to completion, or it is refused. Nothing is admitted
afterwards. A session still being restored after a server restart refuses work
too, and the server answers NFS4ERR_DELAY so the client retries rather than
creating a new session.

**Retirement.** Leaving the session table does not end a session's life. A
request that already found the session still holds it, and so does the
connection that cached it. So every holder owns a reference: the table, one
connection, and each request. Retirement never waits. It switches the state,
unhashes the session and drops the table's reference. The last admitted
compound to end completes the retirement, and the last reference frees the
memory.

The invariants, checked at every state:

| invariant | says |
|---|---|
| `no_use_after_free` | nothing touches a freed session |
| `refs_exact` | the reference count is exactly the table, the connection and the requests that hold one |
| `reclaimable_has_no_admitted` | past retirement, no compound is admitted, and the count holds only requests mid-admission |
| `admitted_count_exact` | the admitted count is exactly the requests counted or admitted, so every compound unadmits once |
| `no_admit_after_retire` | an admitted compound belongs to an ACTIVE or RETIRING session |

`inv` is their conjunction. `no_admit_after_retire` cannot tell a compound
admitted before the retire from one admitted after it while the session is
RETIRING. That rule is in `admit_check`, which admits only from ACTIVE, and
`retireBetweenHalvesTest` pins it.

## Admission is two steps

A server cannot read the state and increment the admitted count in one
indivisible step. So it increments first and reads second, and retirement
switches the state before it reads the count. Whichever runs second sees the
other. The model keeps the two halves apart (`admit_count`, `admit_check`) so
that a retire can land between them. When it does, the request counted itself
into a session that is now RETIRING, reads the state, backs out and refuses.
If it brings the count to zero it completes the retirement, exactly as the
last compound to end would. `retireBetweenHalvesTest` is that case.

## What a trace is

The state variables are the whole trace. There is no `lastOp`, unlike every
other model here. Each step changes something a harness can see: one
request's phase, the table, the connection, or the restoring flag. So the step
taken can always be recovered from two consecutive states. A harness maps
each difference onto the operation it stands for:

| difference | action | operation |
|---|---|---|
| a request: idle to referenced | `take_ref` | look the session up by id, or take a reference through the connection's cached pointer |
| referenced to counted | `admit_count` | first half of admission |
| counted to admitted or refused | `admit_check` | second half; refused is NFS4ERR_DELAY while HYDRATING, NFS4ERR_BADSESSION after |
| admitted to ended | `end_compound` | the compound ends and unadmits |
| to released | `release` | the request is freed and drops its reference |
| `in_table` goes false | `retire` | DESTROY_SESSION, lease expiry, or the client record replaced |
| `conn_bound` goes false | `unbind_conn` | the connection closes or binds another session |
| HYDRATING to ACTIVE | `finish_hydration` | restoration completes |

A harness whose session admits in one call has nothing to do for
`admit_count`, and has to allow for a request the model counts but the server
does not.

## Files

| file | what is in it |
|---|---|
| `nfssession.qnt` | state, actions, the step, the invariants |
| `nfssession_run.qnt` | the two profiles |
| `nfssessionTest.qnt` | scenarios, one per rule, and random walks checking `inv` |
| `nfssession_all.qnt` | the umbrella that loads the run and test files together |

## Profiles

* **`nfssessionRef`**: two requests, the fewest for one compound to be
  admitted while another is mid-admission when the session retires. The
  corpus.
* **`nfssessionThree`**: three requests. `quint test` only. The model checker
  does not finish on it in reasonable time.

## Checking and generating

```sh
quint test   nfssessionTest.qnt --main=nfssessionTestRef
quint verify nfssession_run.qnt --main=nfssessionRef --invariant=inv --max-steps=12
```

The model checker finds no violation at 8 or 12 steps with two requests.

Every walk ends at FREED within 13 steps, so a batch of `"steps": 16` runs each
walk to the end. A walk usually retires the session before any compound is
admitted and reaches RETIRING about one time in ten. A config should therefore
export the scenarios that pin the retirement interleavings alongside its
random walks:

```json
"scenarios": [
  { "module": "nfssessionTestRef", "run": "retireBetweenHalvesTest", "flavor": "step" }
]
```

`hydratingRefusesTest`, `retireWaitsForAdmittedTest`,
`retireBetweenHalvesTest`, `backOutLeavesAdmittedTest` and
`lateRequestRefusedTest` all run on to FREED with every request released, so
each is a complete trace.

## What is deliberately not here

* **More than one session or connection.** One session and the connection it
  was created on. Several sessions sharing a connection reduce to
  `unbind_conn`: binding another session drops this one's reference.
* **The slot table and the reply cache.** Retirement discards the reply cache
  (RFC 8881 Section 18.37.3). Which replies are cached before then belongs
  with SEQUENCE, in the nfs4 model.
* **Replies.** The model does not say what an admitted compound answers, only
  that it runs to completion.
