---
id: FR-228
title: "Derive flush fairness under tso and visibility fairness under ra"
type: FR
relationships:
  - target: ix://agent-ix/filament-spec-language/US-025
    type: implements
  - target: ix://agent-ix/filament-spec-language/ADR-025
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/ADR-018
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/ADR-027
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/FR-126
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/FR-212
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/FR-221
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/FR-222
    type: depends_on
  - target: ix://agent-ix/filament-specification/FR-436
    type: depends_on
  - target: ix://agent-ix/filament-specification/FR-437
    type: depends_on
  - target: ix://agent-ix/filament-specification/FR-365
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/FR-339
    type: depends_on
---
# FR-228: Derive flush fairness under tso and visibility fairness under ra

## Description

Every infinite-trace clause over a subject with a `tso` `parallel` SHALL
carry FSpec FR-436's flush fairness, `fair weak each flush(b)` per thread
(ADR-025 MF-1), and every infinite-trace clause over a subject with an `ra`
`parallel` SHALL carry FSpec FR-437's visibility fairness (ADR-025 MF-2),
each with a `memory` origin, beside the authored and scheduler constraints
(FR-212). FR-126's fairness filter and canonical loop SHALL read flush fairness
as weak constraints and visibility fairness as ADR-025 MF-2's per-pair edge
Streett condition (ADR-025 MF-3 to MF-5).

## Use case

A verification operator checks that a store is eventually visible. Real
hardware drains store buffers and real C11 implementations eventually show
new values, so a counterexample in which a buffer is never flushed would
report the model, not the protocol. The memory constraints keep such
behaviours out, and they are listed in every result so the premise stays
visible.

## Inputs

- An infinite-trace clause over a protocol subject with its fairness set
  (FR-212), the resolved models (FR-219), and the protocol check's
  `ignore_memory_constraints` selection (default `false`).

## Outputs

- The memory constraints in the clause's fairness set, each with origin
  `memory`: `fair weak each flush(b)` per thread under `tso`; one
  one visibility fairness member under `ra`, of kind `strong`, whose
  (thread, location) pairs are derived from the resolved program.

## Behavior

- The protocol model checker SHALL decide a liveness clause over a subject
  with an `ra` `parallel` as it decides one over `sc` and `tso`: by the
  liveness engine's two phases, its fairness filter reading visibility
  fairness as below. It SHALL NOT refuse such a clause as unsupported. A
  liveness counterexample under `ra` without visibility fairness would report
  a stale read the model allows forever but no implementation shows forever,
  so the constraint is what makes the verdict meaningful, and with it the
  verdict is decided.
- The checker SHALL add `fair weak each flush(b)` for each thread `b` of
  each `tso` `parallel`, and, for the item, one visibility fairness member of kind `strong` with
  target `{"type":"visibility","model":"ra"}` when it has an `ra` `parallel`,
  each with origin `memory`; the member's (thread, location) pairs are
  derived from the resolved program, one per location a thread loads.
- FR-126's fairness filter SHALL accept a lasso only when it meets each
  memory constraint as FSpec FR-436 and FR-437 define it.
- For visibility fairness on an SCC, the filter SHALL remove the edges on
  which a thread `b` loads a location `ℓ`, for each pair (`b`, `ℓ`) whose
  edges in the SCC include a load of `ℓ` by `b` but none from `ℓ`'s mo-last
  message (ADR-025 MF-2).
- The filter SHALL then decompose what remains into SCCs and apply the same
  rules to each.
- The filter SHALL apply the removals of every failing strong constraint (the
  states that enable it) and of every failing visibility pair in one
  refinement step, so the first passing component is the same under every
  order (ADR-025 MF-2, FSpec FR-365).
- The filter SHALL accept a component only when, for every pair it still
  loads, it holds an edge on which `b` loads `ℓ` from `ℓ`'s mo-last message.
  A component is its states with the edges the decomposition kept.
- The memory constraints SHALL be part of the clause's fairness set, its
  obligation identity, every counterexample and replay (FR-227). ADR-018
  CX-5's walk SHALL take each flush constraint as a weak obligation, and each
  visibility pair the passing component still loads as ADR-025 MF-2 states,
  using only the edges the decomposition kept.
- A TP-4 item over a subject with a weak `parallel` SHALL settle `proved`
  only with FR-126's `ComponentCertificate` that FR-339's checker accepts
  (FR-339 "Protocol subjects"). Each component's witness SHALL be the first
  that holds for it in FR-126 "Certificates"' witness order: a component no
  earlier witness covers and that a flush constraint starves carries
  `UnfairWeak{constraint}` naming that constraint's resolved index, and a
  visibility removal carries `UnfairVisibility{constraints, sub}` (ADR-018
  PC-4, FR-339); a `refuted` claim carries no certificate.
- The memory constraints change liveness verdicts only (ADR-025 MF-3); the
  safety verdicts of ADR-025 §10 are FR-221-AC-1's and FR-222-AC-1's.
- No request member, unit member or derived item SHALL remove a memory
  constraint from a fairness set: the constraints belong to the model
  (ADR-025 MF-1). FR-212's `scheduling adversarial` removes the scheduler
  constraints only and keeps the memory constraints (FSpec FR-430). That a memory constraint is what rejects a lasso is
  observed at FR-126's fairness filter, which is one function over an SCC and
  a fairness set (ADR-018 FA-5), given the set with and without its `memory`
  members. The explicit diagnostic selection below changes only the fairness
  set view used by that one liveness search; it removes no member from the
  checked clause, its obligation identity or the protocol's fairness set.
- The FSL protocol liveness request SHALL set `ignore_memory_constraints` to
  `false` by default.
- When `ignore_memory_constraints` is `true`, the FSL liveness search SHALL
  use the same clause and subject but omit only fairness members whose origin
  is `memory` from FR-126's fair-component filter. Authored and scheduler
  constraints remain active.
- When a lasso found with `ignore_memory_constraints: true` satisfies every
  original fairness constraint, the engine SHALL use the ordinary FR-127
  replay path.
- When a lasso found with `ignore_memory_constraints: true` violates one or
  more omitted memory constraints, the engine SHALL return the typed
  `RefutedIgnoringConstraints` diagnostic.
- FR-127 SHALL settle `RefutedIgnoringConstraints` as `inconclusive` with the
  matching typed cause, never as `refuted` or `proved`.
- A component certificate checker SHALL continue to validate certificates
  against the original fairness set (FR-339), regardless of the liveness
  request's `ignore_memory_constraints` selection.
- An authored constraint SHALL name one of FR-212's targets, whose classes
  hold no memory step.

## Acceptance Criteria

| ID | Criteria | Verification |
|----|----------|--------------|
| FR-228-AC-1 | `eventually holds(c1.r <= 1)` under infinite-trace over `SB` resolved to `tso` carries `fair weak each flush(left)` and `fair weak each flush(right)` with origin `memory` beside the three `scheduler` constraints, and with `scheduling adversarial` it carries the same two `memory` constraints and no `scheduler` constraint; resolved to `ra` it carries one visibility member of kind `strong` with origin `memory`, target `{"type":"visibility","model":"ra"}`, and one pair per (thread, loaded location) in the resolved program; resolved to `sc` it carries no memory constraint. | Test (TC-673) |
| FR-228-AC-2 | A weak `parallel` with branch `w`, one `relaxed` store `x := 1`, and branch `r`, a `repeat` with no maximum whose body is one `relaxed` load of `x` into `c.r` and whose guard is that load's binder reading 0, so that `x` is shared, with `x` and `c.r` initially 0, under `tso`: `eventually holds(c.r = 1)` returns `Holds{Exhaustive}` with a `ComponentCertificate` that FR-339's checker accepts (FR-339-AC-7), and FR-127 settles it `proved`, `Certified`. The lasso whose stem is `fork`, `w`'s store, and whose loop is `r`'s load reading 0, with `w`'s buffer `[x := 1]` throughout, meets every scheduler constraint, since `w` has no enabled step and `r` steps on every edge. FR-126's fairness filter, given the SCC that holds that loop, rejects it with `fair weak each flush(w)` as its only failing member over the clause's fairness set, and passes it over the same set without its `memory` members. | Test (TC-673) |
| FR-228-AC-3 | The fairness filter, given an SCC every cycle of which takes a load by thread `b` of `ℓ` from a message that is not mo-last, and none of whose edges loads `ℓ`'s mo-last message by `b`, rejects it under visibility fairness; given one that also holds a load by `b` of `ℓ`'s mo-last message, it passes it. | Test (TC-673) |
| FR-228-AC-4 | A `fair weak` constraint naming `flush` refuses `missing_declaration`/`missing-name`. | Test (TC-673) |
| FR-228-AC-5 | A synthesized accepting product SCC on states `p`, `q`, `r`, passed straight to the visibility filter as AC-3's SCCs are, with the edges `p → q`, `q → p` and `r → q` (thread `a`, which loads nothing) and `q → r` (thread `b` loads `ℓ` from a message that is not mo-last), `p` the only accepting state: the filter removes `q → r`, decomposes `{p, q, r}` into `{p, q}` then `{r}` in ADR-019 FS-6 discovery order, passes `{p, q}`, and the lasso `p q p q …` meets the lasso form of visibility fairness. (A protocol form of this vector needs `scheduling adversarial;`, since the default scheduler constraint for `b` would reject `{p, q}` unless `b` is disabled at `p`.) | Test (TC-673) |
| FR-228-AC-6 | Given an accepting SCC on `p`, `q` with the edges `p → p` (thread `b` loads `ℓ` from a message that is not mo-last), `p → q` and `q → p` (thread `a`, loading nothing), `p` accepting, the filter removes `p → p` and passes `{p, q}` with the edges `p → q`, `q → p` only; the loop CX-5 builds is `p q`, never `p p`, and replay accepts it. | Test (TC-673) |
| FR-228-AC-7 | Given an accepting SCC on `p`, `q`, `r`, `s` with the edges `p → q` (thread `c` loads `ℓ₂` from `ℓ₂`'s mo-last message), `q → p`, `r → s` (thread `a`), `s → q` (thread `a`), `q → r` (thread `b` loads `ℓ₁` from a message that is not mo-last) and `s → r` (thread `c` loads `ℓ₂` from a message that is not mo-last), `p` accepting, the filter removes `q → r` for the pair (`b`, `ℓ₁`) at the first level (it is the only pair that fails in the whole SCC), finds `{r, s}` holding a stale load of `ℓ₂` by `c` and no fresh one, removes `s → r` at the second level, and passes `{p, q}`. | Test (TC-673) |
| FR-228-AC-8 | Given a synthesized accepting SCC on states 0 to 4, with a strong constraint `s` enabled only at state 0 and taken by no edge, a visibility pair with the stale load edge `1 → 2` and no fresh load, a second pair with the stale load edge `3 → 3` and the fresh load edge `3 → 4`, and the edges `0 → 1`, `1 → 0`, `1 → 2`, `2 → 3`, `3 → 1`, `3 → 3`, `3 → 4` and `4 → 3`, state 3 accepting, the filter refines in one step that removes state 0 and the edge `1 → 2`, passes `{3, 4}`, and the loop CX-5 builds is `3 → 4 → 3`. | Test (TC-673) |
| FR-228-AC-9 | Given an SCC searched from state 0 (discovery order 0, 1, 2), with states 1 and 2 accepting, and the edges `e0` `1 → 1`, `e1` `2 → 2`, `e2` `0 → 1`, `e3` `0 → 2`, `e4` `2 → 0`, `e5` `2 → 1`, `e6` `1 → 2` and `e7` `2 → 2` (a second, stale self-loop), and two visibility pairs with no fresh load, pair A with stale load edges `e5`, `e6`, `e7` and pair B with stale load edges `e4`, `e5`, `e6`, the one refinement step removes the edges of both pairs, components are ranked by their earliest-discovered state (FS-6, FR-181 breadth-first order), and the first passing component is `{1}`. | Test (TC-673) |
| FR-228-AC-10 | FR-228-AC-2's protocol liveness request with `ignore_memory_constraints: false` is unchanged and settles its accepted component certificate `proved`, `Certified`. With the same request and the switch `true`, the lasso that keeps `w`'s buffer `[x := 1]` and polls `x` as 0 passes scheduler fairness but violates `flush(w)`; the engine returns `RefutedIgnoringConstraints`, and FR-127 settles `inconclusive` with cause `refuted-ignoring-constraints`, never `Refuted` or `Proved`. A lasso that also passes `flush(w)` still follows ordinary replay and may settle `refuted`. | Test (TC-673) |
| FR-228-AC-11 | FR-212's `Chatter` protocol with `Chatter::Both` resolved to `ra` and the clause `eventually holds(k.v = 1)` is decided, not refused: it settles `Holds` with exploration complete, and the clause's fairness set carries one visibility member of kind `strong` with origin `memory` beside the three `scheduler` constraints. FR-228-AC-2's protocol resolved to `ra` settles `eventually holds(c.r = 1)` `proved`, and the lasso that keeps loading the stale `x = 0` is rejected by visibility fairness. | Test (TC-2025) |

## Dependencies

- ADR-025 §5 MF-1 to MF-5 (as amended by ADR-027); ADR-018 §4 FA-1 to
  FA-6, CX-5; ADR-027 PA-1 to PA-3, SE-1 (h).
- [FR-126](FR-126-check-a-temporal-clause-over-every-behaviour-of-a-model.md)
  (fairness filter), FR-212 (fairness set and scheduler constraints),
  FR-221, FR-222, FR-339 (the component certificate); FSpec FR-365 (the SCC search and its refinement order).
- FSpec FR-436 and FR-437 own memory fairness and its `memory` origin.

## References

- Owning ticket: Linear QSL-372. FSpec half: FSpec FR-436, FR-437 (Linear STD-138).
