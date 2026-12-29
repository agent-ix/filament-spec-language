---
id: FR-951
title: "Certify and replay an EN-1 invariant item"
type: FR
relationships:
  - target: ix://agent-ix/filament-spec-language/US-015
    type: implements
  - target: ix://agent-ix/filament-spec-language/FR-625
    type: specifies
  - target: ix://agent-ix/filament-spec-language/FR-338
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/FR-128
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/FR-158
    type: depends_on
  - target: ix://agent-ix/filament-specification/FR-364
    type: depends_on
---
# FR-951: Certify and replay an EN-1 invariant item

## Description

An invariant item, an `invariant` state clause over a model subject (FR-625),
SHALL be decided by EN-1 as the safety claim that the invariant holds at
every reachable state of the subject. Independent verification is opt-in.
An explored proof SHALL count as `certified` only after FR-338's closure
checker accepts its certificate. A native refutation SHALL retain the
concrete counterexample in ordinary and checked execution. Checked
execution independently replays the counterexample under FR-128.

- **Certificate.** A `ClosureCertificate` whose product states carry the
  invariant key-context root `["invariant",node,role,ordinal]` (FR-338
  "Canonical translation state"), over the fixed formula `always holds(I)`.
  `I` is true at a state exactly when the invariant's checked body is true
  for every object of the state whose most-specific type conforms to the
  context type. The binding is `[]`. A bad state is one where `I` is false
  or undefined.
- **Counterexample.** FSpec FR-364's finite prefix for a reachable-state
  invariant: the steps from an initial state to the first reached state
  where `I` is false, with an empty `loop`, `over_binding` `null` and `fairness` `[]`. It is the `undefined-evaluation`
  envelope when `I` is undefined there. FR-128 replays it with no fairness
  check.

The invariant item reuses the explicit-state search, certificate checker
and replay entry that clauses use, and adds a root and a letter, not a
second engine. An invariant is a state-model claim: its kind stays
`operation-contract` (FR-625 "Decision: an invariant item keeps its
family's kind").

## Inputs

- An analyze item naming an `invariant` state clause over a model subject.
- The subject's admitted initial states and universes (FR-120, FR-125).

## Outputs

- `proved` with basis `exhaustive` (or `reduced`, FR-623), certification
  `certified` once FR-338 accepts the certificate, and `backend` `en-1`.
- An ordinary finite induction proof reports basis `finite-induction`,
  `checking: not-checked` and `backend` `en-1`. It settles `proved`
  with `uncertified` when the effective policy allows it. If the policy
  requires certification, it settles `inconclusive` with
  `proof-not-certified` under FR-1052. The result omits exploration
  statistics, certificates and replay data.
- `refuted` with the finite-prefix counterexample, and with the FR-128
  replay result when independent replay reproduced it, with `backend` `en-1`.

## Behavior

- When it explores, EN-1 SHALL evaluate `I` at each stored state and
  report the first reached state in search order where `I` is false or
  undefined.
- The closure checker SHALL resolve the invariant root in the recompiled
  package, rederive `I`, and reject the certificate with `BadState` at a
  product state whose model state makes `I` false or undefined.
- When checking is selected, FR-128 SHALL replay the counterexample by
  its invariant rule and settle the item `refuted` only on
  `reproduced-with-evaluated-witness`.

### Ordinary finite induction

For an admitted finite source model, EN-1 MAY derive an inductive cover of
Cartesian field masks indexed by one bounded integer field. Each mask
starts with values of admitted roots and grows by union until stable.
The solver SHALL admit the complete initial domain, including all roots,
and preserve the empty-domain disposition.
The solver SHALL try discriminator fields written by guarded assignments
in checked layout order.

The supported fragment has one fixed, live receiver, bounded integer
fields, and parameter-free actions with scalar write frames. The solver
SHALL admit the original checked expressions and action frames, including
the complete receiver binding. It SHALL fall back for additional subjects
or services whose semantics the native projection does not cover.

For each cell and each applicable action with its actual receiver binding,
the solver SHALL intersect the cell with the whole checked guard and admit
only expressions whose evaluation is defined and within effective value
limits. It SHALL compute a sound image of the checked simultaneous writes,
preserve every unmodified field and verify the complete frame. It SHALL
establish closure for every image and check every applicable contract,
including the authored no-op and its identity effect. It SHALL establish
that every valuation of every cell satisfies the checked invariant for
every applicable receiver.

After inference stabilizes, the solver SHALL verify initial inclusion,
closure under every applicable original action and implication of the
invariant in a separate pass within ordinary solving. This verification
establishes the result.

An unsupported fragment, unproved premise or invalid candidate cover
selects ordinary exploration and supplies no counterexample. An explicit
search bound, an explicit exploration method or a request for enumeration,
graph or search statistics selects exploration. Ordinary state, transition
and candidate defaults apply when exploration runs. The request's value
and actual storage limits, deadline and cancellation apply to finite
induction. A stop during induction SHALL retain its typed cause.

## Acceptance Criteria

| ID | Criteria | Verification |
|----|----------|--------------|
| FR-951-AC-1 | Over FR-625-AC-4's Counter subject, `invariant AtMostThree using v on M::Counter at current { self.value <= 3 }` settles `proved`, basis `exhaustive`, `backend` `en-1`, certification `certified`; its certificate's product states carry the root `["invariant",N,"claim",O]`, `N` and `O` being the clause's `state_clause` node and `claim` occurrence ordinal, and the binding `[]`, and FR-338's checker accepts it. | Test (TC-2661) |
| FR-951-AC-2 | `invariant AtMostTwo` (`self.value <= 2`) over the same subject settles `refuted`, `backend` `en-1`, with a counterexample whose `prefix` ends at the state where `value = 3`, whose `loop` is empty, whose `over_binding` is `null` and whose `fairness` is `[]` (FSpec FR-364-AC-2); its FR-128 replay settles `reproduced-with-evaluated-witness` with `trace_position` the last state's position, and the item's `replay.reproduced` is `true`. | Test (TC-2661) |
| FR-951-AC-3 | Negative: AC-2's counterexample truncated to end at `value = 2` replays to `inconclusive`, `ReplayParity`; with a non-empty `loop` added, or with `kind` `deadlock`, it refuses `invalid_runtime_input`/`invalid-value` before any step is replayed; AC-1's certificate with one product state whose model state has `value = 4` is rejected `BadState` at that state; and a certificate whose root names a `constraint` state clause is refused as a foreign clause root. | Test (TC-2661) |
| FR-951-AC-4 | Over the Counter subject, the invariant `self.value <= 6 mod (3 - self.value)` checked under `CheckMode::Linked` refuses `undefined_expression`/`unproved-nonzero` at the `mod` at check, as every declared clause does whatever the check mode (FR-495, FR-952), so no item reaches EN-1; the invariant `self.value <= 7 mod 4`, whose divisor is a nonzero literal, checks and settles `proved`. | Test (TC-2661) |
| FR-951-AC-5 | The ordinary public TypeSafety request for the split-action commit model settles `proved` by `finite-induction`, with no exploration counts or independent evidence. Weakening the all-ready guard, changing an update, adding a root whose invariant is false, adding undefined contract evaluation, changing the no-op to an unsupported contract, or using an unsupported invariant causes exact exploration. Its verdict and any concrete counterexample come from that exploration. Explicit bounds and checking also select exploration. | Test |

## Dependencies

- FR-625: the invariant item and its routing to EN-1.
- FR-338: the invariant key-context root and the closure check.
- FR-128: the invariant counterexample replay.
- FR-158: the truth rule over every object of the context type.
- FSpec FR-364: the finite-prefix counterexample shape.
