---
id: FR-941
title: "Decide a finite-replay item over a supplied protocol trace"
type: FR
relationships:
  - target: ix://agent-ix/filament-spec-language/US-029
    type: implements
  - target: ix://agent-ix/filament-spec-language/FR-636
    type: specifies
  - target: ix://agent-ix/filament-spec-language/FR-217
    type: depends_on
  - target: ix://agent-ix/filament-specification/FR-331
    type: depends_on
  - target: ix://agent-ix/filament-specification/FR-433
    type: depends_on
  - target: ix://agent-ix/filament-specification/FR-464
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/FR-850
    type: references
---
# FR-941: Decide a finite-replay item over a supplied protocol trace

## Description

A `finite-replay` item (FR-636) SHALL decide its protocol clause over the one
finite trace the caller supplies, in two phases: it first reads the whole trace
document against FSpec FR-433's trace spelling, and only then replays it step
by step through the protocol system (FR-217). A **bare protocol claim**, a
clause that names the protocol and states no temporal formula, asserts that
the trace is a behaviour of the protocol, so it is `proved` exactly when every
step replays.

### Decision: a bare claim is proved when every step replays

A bare protocol claim's content is conformance: each step is a protocol
transition enabled at its pre-state, with the recorded post-state and send
record. A finite trace is a recorded prefix of a run, so it need not end in a
terminal state, and nothing beyond its last step is claimed. When every step
replays, every obligation of the claim that a finite prefix can settle holds,
so the item is `proved`. The proof is about that trace only: the record names
the trace and the number of steps replayed, and it is never read as a proof
over every behaviour, which is `global-conformance`'s item (FR-896).

### Decision: the wire shape is read before replay

FSpec FR-433 makes a `send` step without its `send_record`, and any other step
with one, a wire-shape defect that refuses before replay, like any missing or
extra member. A supplied trace is read by the same reader, so the same rule
applies to it: the defect is found when the document is read, before step 0
replays, and not when replay reaches that step. Reading first means the
answer never depends on how far replay got: a trace that is both malformed at
step 3 and stale at step 0 reports its shape defect, the same answer the
counterexample reader gives for the same document. In analyze the defect
settles the item, since the trace is item input, so it is `declined`
`invalid-input` and not a whole-request refusal.

## Inputs

- A `finite-replay` item naming a protocol clause, with its `trace`
  `{authority, identity}` (FR-636).
- The analyzed package, its subject, initial states and bindings.

## Outputs

The item's record: `proved` with the trace identity and replayed step count,
`refuted` with the trace as counterexample (a false or undefined required
clause, or an undefined protocol expression, cause `undefined-evaluation`),
`inconclusive`, `unsupported` or `incomplete` for a required clause the
trace does not decide ("Formula claims"), or `declined` `invalid-input` with
a diagnostic naming the defect. A claim with a formula carries the deciding
clause's FSpec FR-352 `disposition.temporal`.

Every supplied-trace decision also carries the mandatory generic or temporal
`disposition` defined by FSpec
[FR-520 "Finite-replay disposition"](ix://agent-ix/filament-specification/FR-520).
For a bare success it is `evaluate`/`success`, truth `true`, completed Boolean
`true`, basis `closed-scope`; for an invalid trace it is `admit`/`refusal`
with the actual diagnostic and present position/path fields, basis
`unavailable`; for an undefined protocol expression it is
`evaluate`/`violation`, truth `false`, the actual undefined reason, basis
`decisive-counterexample`. These three rows carry no `temporal` member.
The required formula's actual reading retains its existing complete temporal
disposition instead. The source and admitted-package routes use the same
shared native-result writer, and the shared reader admits the generic
undefined violation without accepting an undefined success or true violation.

## Behavior

- **Read.** The item SHALL read the whole supplied document against FSpec
  FR-433's trace spelling before any step replays. A missing, extra or
  mistyped member, a `send` step without a `send_record` and a non-`send` step
  with one SHALL each settle the item `declined` `invalid-input`, diagnostic
  `invalid_runtime_input`/`missing-member`, `unknown-member` or
  `wrong-value-kind`, with `details.position` the zero-based step index when
  the defect is inside a step and `details.path` the JSON pointer of the
  defect inside the trace document (such as `/prefix/0/send_record`). A
  `post_state` is FSpec FR-331's `State`: a `key` that is not the canonical
  unpadded base64url of any octets is `invalid-value` at its `post_state/key`.
  The first defect in document order is reported.
- **Read admission.** Before strict parsing, the producer SHALL poll the
  caller's cancellation token and charge the supplied byte count for work
  and storage on the item's meter. It SHALL fund materialization and step
  copies before use. A read stop ends the item before any diagnostic grant
  for a valid trace. A missing trace or a funded structural defect keeps its
  input refusal.
- **First denial.** Replay SHALL stop as soon as a charge fails, including
  while constructing an initial state before the requested index and
  while evaluating an invariant before candidate generation. A missing
  index or later candidate limit cannot replace that denial.
  The producer SHALL charge work and storage before allocating each owned
  prefix or suffix, including any nested values copied with its steps.
  Reusing the same steps across clauses requires no second allocation.
- **Cancellation.** The item SHALL poll the caller's `Cancel` before
  enumerating claim instances and before replaying each instance on both
  source and admitted-package routes. If cancellation has been requested at
  either boundary, the item SHALL stop there and settle `incomplete` with
  cause `cancelled` and the original source. Setup follows FR-255's
  charging and cancellation rules.
- **Strict input.** The reader SHALL reject duplicate member names at every
  depth before constructing the replay prefix. Compare names after JSON
  decoding. A duplicate is `invalid_runtime_input`/`duplicate-member`
  at the repeated member, with the step position when inside the prefix.
  All defect pointers use RFC 6901, encoding `~` as `~0` and `/` as `~1`
  within a member name. Nested transition and send-record objects use
  the same closed member tables as their writers (FSpec FR-425 and FR-426).
  A well-shaped but disabled step remains a replay decision.
- **Provision.** A supplied trace SHALL declare its own `identity` object,
  even when the request states a matching identity. The object contains
  exactly two nonempty strings, `authority` and `identity`.
  The command loader applies this rule to
  the document declaration and any stated identity before resolving items,
  reporting `invalid-request` at the offending provision member. A caller
  supplying the trace directly receives the corresponding document defect.
- **Replay.** A trace that reads SHALL then be replayed step by step as FR-217
  replays a counterexample. A step that is stale or not enabled at its
  pre-state, or whose recorded post-state, send record or finish summary differs from the
  replayed one, SHALL settle the item `declined` `invalid-input`, diagnostic
  `invalid_runtime_input`/`invalid-value`, `details.position` that step.
- **Finish summary.** The trace reader SHALL require a `recovery_summary`
  string on each `finish` wrapper and reject it elsewhere, including inside
  `transition` (FR-217-AC-12). Its values are `pending`, `untriggered`,
  `recovered`, `partially-recovered` and `unrecovered` (FSpec FR-736).
  A string outside this set is `invalid-value`.
- **Bare claim.** When every step replays, no protocol expression is
  undefined at a replayed state, and the clause states no temporal formula,
  the item SHALL settle `proved` over the trace. The trace need not
  end in a terminal state.
- **Claim with a formula.** A protocol clause *states a temporal formula*
  when it carries one or more `requires temporal` requirements (FR-218).
  When every step replays and the clause states a formula, the item SHALL
  evaluate each required temporal clause, in the admitted canonical
  requirement-set order, over the replayed finite behaviour, as "Formula claims" below
  states, and settle by the table there.
- **Undefined step.** When a protocol expression evaluates to the kernel's
  undefined value at a replayed state, the item SHALL settle `refuted`,
  cause `undefined-evaluation`, at that state, as "Undefined steps" below
  states, for a bare claim and a claim with a formula alike.

### Decision: a required temporal clause is judged on the replayed behaviour

A protocol clause that requires temporal clauses claims more than
conformance: each run of the protocol must also satisfy each required clause
(FR-218, FSpec FR-464). Over one supplied trace the replayed behaviour is a
finite run prefix, so each required clause is decided on it by the one
temporal evaluator (FR-327), the evaluator replay, monitors and the model
checker share, with positions and counted distance read by FSpec FR-431:
position 0 is the initial protocol state and position `i` the post-state of
step `i`, and only operation, event, send and receive steps count toward an
interval bound. The clause keeps its own profile, so a bounded profile reads
the replayed behaviour as a closed trace (FR-327) and the infinite-trace
profile reads it as a finite prefix (FR-328), where a clause that is neither
violated nor satisfied by the prefix is `pending`. No second evaluator and no
protocol-specific truth table exists. The record carries FSpec FR-352's
`disposition.temporal` (FR-621 "Temporal dispositions"), so a reader sees
the same disposition a monitor gives for the same clause over the same
observations.

### Formula claims

- The producer SHALL use the same item meter and cancellation token from
  trace admission through model setup, instance enumeration, successor
  expansion, binding, evaluation and any shortened replay. A denial on that meter or caller
  cancellation SHALL end the item immediately as `incomplete`, retaining the
  original limit and consumed prefix or the original cancellation source.
  Exhausting the local expansion candidate limit SHALL instead report
  `expansion.max_candidates` and its own bound as an incomplete item.
  No subsequent clause runs and no full witness replaces a stopped
  shortening attempt. A completed clause-local disposition such as
  `window-limit-reached` leaves the meter usable and participates in
  canonical selection. A selected refutation still requires independent
  replay.
- The item SHALL bind each required clause's `over` parameter to the
  protocol's subject object of the same type, and SHALL evaluate the clause
  over the observations of the replayed positions.
- The item SHALL evaluate the required clauses in the canonical order of the
  protocol's admitted `requirements` set (FSpec FR-464: ascending node-id
  order on resolved structural keys, with claim occurrence ordinal ordering
  distinct required claims at the same node) and
  SHALL report, as its record, the first clause whose disposition is
  `violated` or `undefined`; when none is, the first clause whose disposition
  is not `holds`; when every clause holds, a `proved` record. A protocol run
  fails its claim when any required clause fails on it, so one refuting
  clause decides the item. A preceding non-refuting disposition never masks a
  later `violated` or `undefined` disposition. The same canonical order
  applies on the source route and the package route
  ([FR-850](FR-850-analyze-a-selected-checked-package-from-its-bytes.md));
  authored `requires` order, source regions and wire-id spellings SHALL NOT
  select the reported clause. The order selects the deciding clause's
  disposition, counterexample and diagnostic; it does not turn one refuting
  requirement into a non-refuting one. FSpec FR-464's authored positions
  identify the recorded requirement binding. The structural set continues
  to determine [FR-449](FR-449-derive-the-control-to-temporal-activation-map-from-the-protocol-nodes.md)'s
  activation-map order.
- The reported clause's FSpec FR-352 kind SHALL settle the item as follows,
  with `disposition.temporal` that row's kind, members, `category`, `truth`,
  `basis` and `outcome`:

| FR-352 kind | Item `record` |
| --- | --- |
| `holds` (every required clause) | `proved` over the trace, naming the trace identity and the replayed step count, as a bare claim |
| `violated` | `refuted`; the counterexample is the supplied trace as an FSpec FR-433 protocol counterexample of `kind: formula` whose `trace_position` is the first false activation's position |
| `undefined` | `refuted`, cause `undefined-evaluation{where, cause}`, `where` the first undefined position and the atom's locus, `cause` the undefined value's catalogued reason; the counterexample is the supplied trace prefix through that position with FSpec FR-364's `undefined-evaluation` envelope |
| `insufficient-data` | `inconclusive`, cause `insufficient-data{count, min_count}` |
| `pending`, `pending-window`, `pending-next-event` | `inconclusive`, category `pending`, basis `unsettled`, exit 0 |
| `indeterminate` | `inconclusive`, category `indeterminate` |
| `missing-fairness-premise` | `unsupported`, `missing-fairness-premise` (FR-636 "Supplied trace refusals") |
| `incomplete`, `activation-incomplete`, `window-limit-reached`, `progress-limit-reached` | `incomplete`, `resource-incomplete`, cause `limit-reached{limit, value, setting}` naming the limit |
| `progress-contradicted`, `condition-refused`, `trace-refused` | `declined` `invalid-input`, with the refusal's code and cause |

- Every counterexample of a refuted formula item SHALL replay by FSpec
  FR-433 step 4 or step 6, with `reproduced` `true`.

### Worked canonical requirement selection

Use AC-4's order fixture, supplied trace `Placed`, `Got`, `Ship`, subject
binding and infinite-trace profile. Require both `Fails`, whose body is
`always holds(k.r1 != k.r1)`, and `Undefined`, whose body is
`always holds(q(k.r1 - k.r1) >= 0)` using AC-4's `Kernel`-checked `q`.
`Fails` is `violated` at position 0; `Undefined` is `undefined` at position 0
with cause `division-by-zero`. Each alone therefore refutes the item, but
their reported evidence differs: the first has the formula counterexample,
the second the undefined-evaluation locus and cause.

Let their admitted resolved structural keys be `K_F` and `K_U`. For this
worked case the checked-key comparison establishes `K_F < K_U`; this is a
fixture precondition read from those keys, not an inference from the labels
`Fails` and `Undefined`, their source positions or their wire ids. If a
fixture's admitted keys instead establish `K_U < K_F`, the selected clause
is `Undefined` in both source orders and on both routes.

| Authored requirements, with `K_F < K_U` | Canonical requirement order | Selected result on either intake |
| --- | --- | --- |
| `requires temporal Fails; requires temporal Undefined;` | `Fails`, `Undefined` | `refuted`, `violated` at position 0; `Fails`'s formula counterexample |
| `requires temporal Undefined; requires temporal Fails;` | `Fails`, `Undefined` | The same selected clause, disposition and evidence, never the later canonical clause's undefined-evaluation diagnostic |

Compile each source variant into its own handoff, run its source request,
then remove source provisions and run the corresponding package request with
the same trace, models, bindings and sufficient limits. Each package result
has the source result's selected clause, temporal disposition,
counterexample, replay and exit code. Reversing only the authored
requirements selects neither another clause nor another witness or cause;
source identity and locations retain their normal provenance rules. This
does not impose an identity or byte-equality rule on unrelated source
metadata. The protocol's requirement set keeps FSpec FR-464's one encoding;
no source-order witness or debug-span reconstruction is needed.

### Undefined steps

- **Which expressions are read.** At each replayed state, position 0
  through the last, the item SHALL evaluate the protocol expressions the
  protocol system evaluates when it expands that state (FSpec FR-426
  "Undefined protocol expressions": constraints, guards, `check`s,
  captures, activation, retry and recovery predicates, `terminal when`),
  as FR-217's replay does, in the system's expansion order. A state a
  supplied trace reaches is a reachable state of the protocol, so an
  expression undefined there is a defect of the protocol, not of the trace.
- **The settlement.** The first such expression that evaluates to the
  kernel's undefined value SHALL settle the item `refuted`, cause
  `undefined-evaluation{where, cause}`, `where` `{position, state_key,
  locus}` with `locus` `protocol` and the expression's source region (FSpec
  FR-331), and `cause` the undefined value's catalogued reason. The
  counterexample SHALL be the supplied trace's steps up to that state,
  carrying FSpec FR-364's `undefined-evaluation` envelope at that
  `trace_position`, and SHALL replay by FSpec FR-433 step 6 to
  `reproduced-with-evaluated-witness`. The undefined value is never read as
  `false` or as a disabled step, so it never settles `declined`.
- **Order.** Replay SHALL stop at the first defect in position order: a
  step that is stale or not enabled settles `declined` `invalid-input` at
  that step and no later state is expanded, and an undefined expression at
  the state before a later stale step settles `refuted` at that state. Steps
  after the undefined state are not replayed, and no required temporal
  clause is evaluated. Wire-shape defects are still reported first, before
  any step replays ("Read").

## Acceptance Criteria

The order fixture is FR-636's.

| ID | Criteria | Verification |
|----|----------|--------------|
| FR-941-AC-1 | A bare `finite-replay` item over the supplied trace `Placed`, `Got`, `Ship` settles `proved` naming the trace and 3 replayed steps; over the prefix `Placed`, `Got`, which ends before `Seller`'s choice, it also settles `proved`. | Test (TC-2621) |
| FR-941-AC-2 | The trace of AC-1 with `send_record` removed from step 0 settles `declined` `invalid-input`, `missing-member`, `details.path` `/prefix/0/send_record`; with a `send_record` added to the `receive` step it settles `unknown-member` at that step; a trace whose step 0 is stale and whose step 2 lacks a required member reports the step-2 shape defect, not the stale step. | Test (TC-2621) |
| FR-941-AC-3 | A trace beginning with `Got` settles `declined` `invalid-input`, `invalid-value`, `details.position` 0. | Test (TC-2621) |
| FR-941-AC-4 | The order fixture with `requires temporal R;` and `R` a clause `using t0 over (k: M::Core) clock "model-steps" on origin` under the infinite-trace profile, over the supplied trace `Placed`, `Got`, `Ship`: with `R` `eventually holds(k.r1 = k.r1)` the item settles `proved` with `disposition.temporal` kind `holds` and 3 replayed steps; with `always holds(k.r1 != k.r1)` it settles `refuted`, kind `violated`, `position` 0, and a `kind: formula` counterexample that replays with `reproduced` `true`; with `always holds(k.r1 = k.r1)` it settles `inconclusive`, kind `pending`, category `pending`, basis `unsettled`, exit 0; with `always holds(q(k.r1 - k.r1) >= 0)`, where `function q using v(x: Integer): Integer pure { 6 mod x }` has its body checked under `CheckMode::Kernel` and the Linked clause calls it (FR-495-AC-3, FR-952), it settles `refuted`, kind `undefined`, cause `undefined-evaluation` with `cause` `division-by-zero` at position 0; with two requirements `requires temporal P; requires temporal R;`, `P` pending and `R` violated, it reports `R`'s `violated` disposition. | Test (TC-2965) |
| FR-941-AC-5 | The order fixture with AC-4's `Kernel`-checked function `q`, the protocol capture `capture c: Integer = 0;` and the `Got` receive constraint `{ q(c) = 0 }`, over the supplied trace `Placed`, `Got`, `Ship` recorded from the fixture with constraint `{ true }`: the bare item settles `refuted`, cause `undefined-evaluation`, `where.position` 1, `where.locus` `protocol`, `cause` `division-by-zero`, with a counterexample of the one step `Placed` that replays to `reproduced-with-evaluated-witness`, never `declined`; the same trace with step 2's post-state key changed is still `refuted` at position 1; the same trace beginning with `Got` settles `declined` `invalid-input`, `invalid-value`, `details.position` 0. | Test (TC-2965) |
| FR-941-AC-6 | The trace of AC-1 with step 1's `post_state.key` written `AB`, whose unused trailing bits are not zero, settles `declined` `invalid-input`, `invalid_runtime_input`/`invalid-value`, `details.position` 1, `details.path` `/prefix/1/post_state/key`; the same bad key in step 2 behind a stale step 0 reports the step-2 defect, not the stale step. | Test (TC-2621) |
| FR-941-AC-7 | The worked canonical requirement selection, in both authored orders, reports the first `violated` or `undefined` clause in the admitted resolved-key order: with `K_F < K_U`, `Fails`'s position-0 `violated` disposition and formula counterexample, never `Undefined`'s diagnostic; with the opposite key order, `Undefined`'s position-0 undefined-evaluation locus and division-by-zero cause. Source and source-deleted package intakes select the same clause and evidence in each case; a preceding pending clause does not mask a later refutation, and all-holding requirements still settle `proved`. | Test |
| FR-941-AC-8 | Source and admitted-package finite replay publish FSpec FR-520-AC-20's exact generic dispositions for empty, nonterminal and complete bare traces, malformed and stale traces, and undefined protocol expressions, without a synthetic temporal row. The shared reader round-trips the generic undefined violation and rejects the same undefined outcome as success, with truth true or with an added refusal. Required formulas retain their actual complete temporal disposition; terminal records, trace/step counts, counterexamples and replay status remain unchanged. | Test |
| FR-941-AC-9 | The supplied `Placed`, `Got`, `Ship` trace with `recovery_summary` equal to `untriggered` on the finish wrapper replays. Removing the member, placing it on `Got` or supplying null declines with `missing-member`, `unknown-member` or `wrong-value-kind` respectively at that member. Substituting `recovered` declines with `invalid-value` at the finish position. | Test |
| FR-941-AC-10 | Given a stale receive followed by a send, removing the send's message path or record channel, adding a member to its thread or send record, or mistyping its message ordinal or record payload declines the item before replay. The cause is respectively `missing-member`, `unknown-member` or `wrong-value-kind` at position 1 and the exact nested pointer. An interval send with one entry replays. Removing the transition count or the entry outcome instead declines at the missing member. A Boolean delivery in a displaced entry, an operation on `cfail` or an extra member of its actor’s object type declines at that nested pointer. | Test |
| FR-941-AC-11 | Repeating `prefix` at the document root or repeating the first transition's `step` through an escaped spelling declines with `duplicate-member` at `/prefix` or `/prefix/0/transition/step`. Only the latter has position 0. | Test |
| FR-941-AC-12 | A trace missing its identity object refuses the request at `/documents/<index>/identity` with or without a stated identity. Direct reading reports `missing-member` at `/identity`. Equal declared and stated identities are accepted. An empty `authority` or `identity` in a provisioned trace refuses the request at `/documents/<index>/identity/<label>`. Direct reading reports `invalid-value` at `/identity/<label>`. | Test |
| FR-941-AC-13 | The extra root member `extra/name` declines with `unknown-member` at `/extra~1name`. The extra first step member `extra~1name` declines at `/prefix/0/extra~01name` with position 0. | Test |
| FR-941-AC-14 | On each of the source and admitted-package routes, a caller's `Cancel` tripped before instance enumeration stops enumeration. Tripped instead before replay of a selected instance, it stops that replay. At all four boundaries the item settles `incomplete` with `cancelled` and preserves `Requested` and `Deadline` in separate runs. | Test |
| FR-941-AC-15 | On both routes an N-byte supplied trace with either `accounting.work_units` or `accounting.result_units` set to N minus one stops at read admission with that limit and bound. Cancellation at the read preserves its source. Neither case enters strict parsing or model admission. The funded trace replays. A missing trace document refuses the request with `invalid-request` before the producer runs. An empty initial set with bounded universes declines the item with `invalid-value` at `/initial_state`. | Test |
| FR-941-AC-16 | On both routes a `pending` reading followed in canonical order by a false reading at position zero selects the latter and independently reproduces the empty prefix of AC-1's three steps. The same selection holds for a completed `window-limit-reached` reading followed by a violation in a direct check of the selector, since FR-194-AC-7 excludes window aggregates on model subjects. A work denial in the first initial guard, successor expansion, clause evaluation, shortened binding or shortened evaluation retains the cumulative `accounting.work_units` bound and stops immediately without further evaluation or evidence. This holds for a later selected root and a missing root, and for an invariant before another invariant and a competing candidate cap. With sufficient work the missing root declines and the local candidate denial retains the `expansion.max_candidates` bound. A denial of `accounting.result_units` after binding stops before the first root of each reconstruction, both for the two readings of the three-step prefix and for its shortened reading. A storage denial while splitting the prefix stops before reevaluation. Cancellation at shortening preserves its source and yields no fallback witness. | Test |

## Dependencies

- FR-636 owns the `finite-replay` item kind; FR-217 owns protocol replay.
- FSpec FR-433 owns the trace spelling and its wire-shape rule.
