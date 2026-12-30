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
every reachable state of the subject. The mathematical proof or refutation
settles by exact exploration or ordinary finite induction. Certificate writing, closure checking and
counterexample replay are opt-in evidence work; omission writes no evidence
and does not invoke those independent routes. When requested, their checked
outcomes retain the existing typed acceptance or rejection rules. The item
has two optional artifacts of its own:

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

- `proved` with the mathematically established basis `exhaustive`,
  `reduced` (FR-623), or `finite-induction`, with
  `certification` `uncertified` unless requested evidence is accepted, and
  `backend` `en-1`.
- For this item, an established finite-induction proof settles `proved`,
  `closed-scope`, with proof basis `ProofBasis::FiniteInduction` carrying the
  actual propagation rounds and total initial, preservation and invariant
  obligations checked at closure. Certification is `uncertified` under the
  ordinary EN-1 route. The result reports `checking: not-checked` and omits
  search depth and exploration statistics. If the effective policy requires
  certification, FR-1052 withholds the proof as `proof-not-certified`.
  FR-127 continues to govern typed stops and requested evidence outcomes.
- `refuted` with the finite-prefix counterexample; FR-128 replay evidence is
  present only when requested. The backend is `en-1`.

## Behavior

- EN-1 SHALL establish an invariant by either reachable-state exploration or
  finite-induction over a finite covering set `C` of product states. A valid
  covering set SHALL contain every admitted initial product state, preserve
  the complete invariant root, and include the exact subject transition
  relation: every admitted checked action from a state in `C` has established
  definedness and its exact transition outcomes, and each enabled transition
  has its defined target in `C`. The proof SHALL establish that `I` is defined
  and true at every state in `C`. If action definedness or complete transition
  coverage cannot be established, EN-1 SHALL use reachable-state exploration;
  it SHALL NOT treat an undecided action as absent. These obligations establish
  the `finite-induction` basis; a finite prefix without transition closure does
  not. When the request selects an explicit exploration ceiling, EN-1 SHALL use
  reachable-state exploration and preserve its typed stop if that ceiling is
  reached. A typed stop already returned by a route remains that route's typed
  incomplete result; failed mathematical inference alone selects fallback
  exploration.
- Reachable-state exploration evaluates `I` at each stored state and reports
  `Violated` at the first state in canonical search order where `I` is false
  or undefined. A finite-induction result SHALL report its `finite-induction`
  basis with its actual rounds and final obligation count, without inventing
  reachable-state counts or exploration completion that the proof route did
  not compute. If exploration finds a counterexample,
  the canonical first reached false or undefined state remains the semantic
  refutation regardless of optional evidence work.
- The closure checker SHALL resolve the invariant root in the recompiled
  package, rederive `I`, and reject the certificate with `BadState` at a
  product state whose model state makes `I` false or undefined.
- When replay evidence is explicitly requested, FR-128 SHALL replay the
  counterexample by its invariant rule and accept it only on
  `reproduced-with-evaluated-witness`. Without that request, the directly
  reached false or undefined invariant settles the semantic refutation.

## Shared runtime

Invariant refutation SHALL reconstruct the selected concrete prefix before settlement. Independent replay is optional. A finite induction proof reports its induction basis without invented frontier statistics. See [FR-127-AC-22](./FR-127-settle-a-model-check-verdict-as-a-terminal-record.md).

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

Criteria that inspect certificate or replay evidence explicitly select the
corresponding evidence work. Criteria without that selection assert the
mathematical result and do not require those artifacts.

| ID | Criteria | Verification |
|----|----------|--------------|
| FR-951-AC-1 | Over FR-625-AC-4's Counter subject, `invariant AtMostThree using v on M::Counter at current { self.value <= 3 }` settles `proved`, basis `exhaustive`, `backend` `en-1`; when a certificate is produced and checked, its product states carry the root `["invariant",N,"claim",O]`, `N` and `O` being the clause's `state_clause` node and `claim` occurrence ordinal, and the binding `[]`, and FR-338's checker accepts it. | Test (TC-2661) |
| FR-951-AC-2 | `invariant AtMostTwo` (`self.value <= 2`) over the same subject settles `refuted`, `backend` `en-1`; its semantic counterexample's finite prefix ends at the state where `value = 3`, its `loop` is empty, its `over_binding` is `null` and its `fairness` is `[]` (FSpec FR-364-AC-2). When replay is explicitly requested, FR-128 settles `reproduced-with-evaluated-witness` with `trace_position` the last state's position. | Test (TC-2661) |
| FR-951-AC-3 | With replay evidence requested, a negative control formed by truncating AC-2's counterexample to end at `value = 2` replays to `inconclusive`, `ReplayParity`; with a non-empty `loop` added, or with `kind` `deadlock`, it refuses `invalid_runtime_input`/`invalid-value` before any step is replayed. With certificate checking requested, AC-1's certificate with one product state whose model state has `value = 4` is rejected `BadState` at that state, and a certificate whose root names a `constraint` state clause is refused as a foreign clause root. | Test (TC-2661) |
| FR-951-AC-4 | Over the Counter subject, the invariant `self.value <= 6 mod (3 - self.value)` checked under `CheckMode::Linked` refuses `undefined_expression`/`unproved-nonzero` at the `mod` at check, as every declared clause does whatever the check mode (FR-495, FR-952), so no item reaches EN-1; the invariant `self.value <= 7 mod 4`, whose divisor is a nonzero literal, checks and settles `proved`. | Test (TC-2661) |
| FR-951-AC-5 | Over the Counter subject, an ordinary explicit-state proof of `invariant AtMostThree` settles `proved`, basis `exhaustive`, and certification `uncertified` when no certificate is produced and checked. The directly reached semantic result is unchanged; optional evidence work does not change it. | Test |
| FR-951-AC-6 | The ordinary public TypeSafety request for the split-action commit model settles `proved` by `finite-induction`, reporting actual rounds and closure obligations with no exploration counts or independent evidence. Weakening the all-ready guard, changing an update, adding a root whose invariant is false, changing the no-op to an unsupported contract, or using an unsupported invariant causes exact exploration. An undefined partial helper is refused during linked admission; with the admitted kernel package, finite induction declines it and ordinary exact exploration reports its undefined contract witness. Explicit bounds and checking also select exploration. | Test |

## Dependencies

- FR-625: the invariant item and its routing to EN-1.
- FR-338: the invariant key-context root and the closure check.
- FR-128: the invariant counterexample replay.
- FR-158: the truth rule over every object of the context type.
- FSpec FR-364: the finite-prefix counterexample shape.
