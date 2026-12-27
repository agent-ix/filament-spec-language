---
id: FR-1083
title: "Check component guarantees under peer assumptions"
type: FR
relationships:
  - target: ix://agent-ix/filament-spec-language/FR-1044
    type: references
  - target: ix://agent-ix/filament-spec-language/FR-530
    type: references
  - target: ix://agent-ix/filament-specification/FR-176
    type: depends_on
  - target: ix://agent-ix/filament-specification/FR-489
    type: depends_on
  - target: ix://agent-ix/filament-specification/FR-491
    type: references
  - target: ix://agent-ix/filament-specification/FR-492
    type: references
  - target: ix://agent-ix/filament-specification/FR-354
    type: references
---
# FR-1083: Check component guarantees under peer assumptions

## Description

When FSL settles an acyclic `assume-guarantee` composition through analyze,
FSL SHALL check each component guarantee under the exact declared peer
assumptions that its proof uses, and SHALL discharge that guarantee only under
FSpec FR-176 rule AG-1. An engine that cannot check a requested assumption
context SHALL return a non-proof outcome.

## Inputs

- FR-1044's checked `assume-guarantee` declaration and derived component
  guarantee slots.
- Each slot's declared peer assumptions from its `rely` and `depends` members.
- A registered engine's result for the component guarantee at a specific
  assumption context, including replayable counterexample or certificate
  evidence when supplied.

## Outputs

- A component-guarantee result bound to the exact component item and the
  assumption context checked.
- FR-489's composition discharge record naming each slot's declared and used
  assumption sets.
- `unsupported` or `inconclusive` when the engine or evidence cannot soundly
  establish the assumed check.

## Behavior

The analyzer SHALL preserve the typed assumption context while deriving,
keying, sharing, checking and settling component-guarantee items. An
assumption set is derived only from peer guarantees named by the checked
declaration's `rely` and `depends` members; callers cannot supply, remove,
reorder or relabel its formulas. Two component items may share a result only
when the result's exact used assumption set is a subset of each slot's
declared set, under FR-176 "Filling a slot by weakening".

For a component guarantee `G`, the assumed check under `U(G)` is the FR-176
claim that every `F_G`-fair behaviour of the same subject that satisfies each
peer guarantee in `U(G)` also satisfies `G`. The engine request SHALL bind the
exact component subject, claim, extent, fairness profile and sorted peer slot
identities in `U(G)`. The engine SHALL check the conditional property under
those assumptions, not merely rerun `G` without them. FSL MAY use the full
declared set `A(G)` when it needs assumptions; a proved result under any
smaller set is usable only when that set is a subset of `A(G)`.

Before the composition settles `proved`, every peer guarantee used by a
component item's context SHALL itself fill its slot with a proved result
under an authorized context. Every edge SHALL satisfy FR-176's same-subject,
extent, fairness and kind rules, and the declaration's dependency graph SHALL
be acyclic. A cycle remains `unsupported` before any premise result is read;
no item may assume its own result or another result from the same unresolved
cycle. A missing, non-proved or mismatched peer premise never supplies an
assumption and cannot yield a proved composition.

If an engine cannot check the exact conditional property, its answer SHALL
settle `unsupported` or `inconclusive` and SHALL never be promoted to
`proved`. The same rule applies when the engine cannot preserve the
guarantee's liveness/fairness semantics, its peer assumptions' fairness, the
shared subject or extent, or the trace's stutter behavior required by FR-176.
FSL SHALL not infer that an assumption is true from its presence in a
declaration.

A `refuted` assumed check may settle the composition `refuted` only when its
counterexample replays against the exact checked subject and used assumption
set, violates `G`, and meets FR-176's shared-subject, closure-stutter and
fairness rules. A counterexample that fails any of those checks SHALL leave the composition
`inconclusive`, `premise-unproved`, or use another independently replayed real
counterexample under FR-176; it SHALL not be reported as a refutation of the
conditional check.

The discharge record SHALL retain, for every component slot, its declared
assumptions, the exact used subset, the request index and typed item key for
the proof, and the source proof identity. Replay evidence SHALL name the same
used assumptions and check them on the same trace as `G`. A certificate SHALL
bind the canonical assumed query and the exact used assumption identities; the
FR-354 checker SHALL reconstruct that query from the checked package and
declaration. Missing or changed assumptions SHALL never be treated as a
certificate for the declared check. Solver agreement or an unchecked
certificate rule is not a certified proof.

## Acceptance Criteria

| ID | Criteria | Verification |
| --- | --- | --- |
| FR-1083-AC-1 | For an acyclic `assume-guarantee` composition whose component guarantee is valid only under a proved peer guarantee, FSL sends the exact peer assumption context to a capable engine, and a proved assumed check discharges the slot with the exact `assumptions_used` set and settles the composition `proved` under FR-176 AG-1. | Test (TC-3313) |
| FR-1083-AC-2 | An empty-context proof may fill a slot with a larger declared assumption set; a proof under a non-subset, stale, reordered or identity-mismatched context does not fill it. Items with different exact used contexts are not merged as one proof. | Test (TC-3313) |
| FR-1083-AC-3 | Circular assumptions settle `unsupported` before a premise item is checked; no guarantee in an unresolved cycle is used to prove another guarantee in that cycle. | Test (TC-3313) |
| FR-1083-AC-4 | If liveness, fairness, same-subject, extent or stutter semantics cannot be checked soundly, the affected result is `unsupported` or `inconclusive`, never `proved`; a `refuted` assumed check is accepted only after replay verifies the exact used assumptions and FR-176 counterexample conditions. | Test (TC-3313) |
| FR-1083-AC-5 | The discharge record, replay evidence and proof certificate each retain or bind the exact assumptions used; a missing, changed or forged assumption context cannot yield a proved or certified result. | Test (TC-3313) |

## Dependencies

- FSpec FR-176 defines AG-1, the assumed check, weakening, fairness,
  failed-component replay and cycle policy.
- FSpec FR-489 defines the typed premise and discharge record.
- FSL [FR-1044](./FR-1044-request-a-component-composition-item-through-analyze.md)
  owns analyze composition items and premise-item construction.
- FSL [FR-530](./FR-530-carry-and-check-liveness-and-fairness-premises-in-native-composition.md)
  owns the native composition settlement path.
- FSpec FR-491 and FR-492 define the checked declaration and its
  assumption-bound premise slots; FR-354 defines certificate checking.
