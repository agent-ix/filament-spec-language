---
id: FR-097
title: "S-6: classify claim extent and write bounded requests"
type: FR
relationships:
  - target: ix://agent-ix/filament-spec-language/US-011
    type: implements
  - target: ix://agent-ix/filament-spec-language/US-010
    type: traces_to
  - target: ix://agent-ix/filament-spec-language/ADR-014
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/ADR-013
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/FR-057
    type: traces_to
  - target: ix://agent-ix/filament-spec-language/FR-062
    type: traces_to
  - target: ix://agent-ix/filament-spec-language/FR-070
    type: traces_to
  - target: ix://agent-ix/filament-specification/FR-290
    type: depends_on
  - target: ix://agent-ix/filament-specification/FR-331
    type: depends_on
---
# FR-097: S-6: classify claim extent and write bounded requests

## Description

ADR-013 §7 slice **S-6** builds the interfaces ADR-014 §11
names for it. This requirement states their observable behaviour. ADR-014 is
the design authority; this requirement adds no rule of its own.

- F `bound`: `FiniteBound`, `ProofBound` and `IntervalKey`, and SV
  `bound`: `DomainKey` (ADR-014 B-4, TR-3).
- The layer-3 extent of a requested item, `ClaimExtent`, computed by the
  ADR-014 §4 extent rule (`fsl_semantics::family`).
- The O-20 request writer (`fsl_route::request`): the FR-331 extent
  classification with its available finite bound, and bounded requests.
- `fsl_eval::simulation::explore::Outcome::category()` (ADR-014 §7).
- The kernel field shapes `CollectionType.bound: Option<CardinalityBound>`
  and `ValueType::Population(Option<u64>)` (ADR-014 N-3).

An unbounded population has no bound (`None`) and lowers to its own
`model_population` node with no `max` member (FR-334), distinct from an
unbounded `Set<Reference<T>>`.

## Inputs

- A claim's argument and bound-variable types, each with the wire id of the
  checked node that carries it.
- The package's type environment.
- For a bounded request, a map from `DomainKey` to `FiniteBound`.

## Outputs

- `ClaimExtent::Bounded`, or `ClaimExtent::Unbounded` with each unbounded
  domain's key and kind.
- One requested item per call, with its own request index, its FR-331 extent
  classification and, for a bounded request, its proof bounds. Each proof
  bound carries its domain's `DomainKind`, paired with its `FiniteBound`
  variant per `DomainKind::finite_kind`: cardinality for `collection` and
  `population`, integer range for `integer`, depth for `recursive`. The kind
  is FR-331's `extent.bounds[].kind`.
- A refusal `invalid_runtime_input`/`invalid-value` for bad bounds.

## Behavior

The extent rule, the available finite bound and the bounded request are
ADR-014 §4's. The O-16 map for exploration is ADR-014 §7's. An absent bound
means unbounded (ADR-014 §2). No accounting limit, stage limit, profile
ceiling or backend budget converts into a proof bound (ADR-014 §1).

## Acceptance Criteria

| ID | Criteria | Verification |
| --- | --- | --- |
| FR-097-AC-1 | `FiniteBound::integer_range` refuses `lower > upper`, `FiniteBound::depth` refuses zero, and each admitted bound reports its kind. `IntervalKey::new` refuses `lower > upper`, and two keys that differ in any of `lower`, `upper`, profile or clock binding are unequal. `DomainKey`s order by variant: `Node` keys order by node, then path; every `Node` key sorts before every `Population` key; `Population` keys order by member type, then ordinal. | Test (TC-436) |
| FR-097-AC-2 | Over a claim's argument types, each collection with no bound that FR-120, FR-215 or FR-230 does not make finite, population with no maximum, `Integer` with no range, recursive record or tuple, and quantity is exactly one unbounded domain, keyed by its node and child-index path, with its kind (a `Text` or `Set<Clock>` that FR-215 or FR-230 makes finite adds none); a quantity's domain takes no finite bound. Every other type adds none, and a claim with none is `Bounded`. Classifying the same roots twice gives equal extents. The walk stops with a node-count stage limit at its ceiling, and a composite missing from the environment is an internal fault. | Test (TC-437) |
| FR-097-AC-3 | The request writer classifies a bounded item `bounded`, and an unbounded item `unbounded` with `finite_bound_available` true exactly when every domain is boundable; a loop or infinite-trace domain makes it false. A bounded request that supplies one bound of the right kind per domain is written as its own item, with its own request index, classified `bounded`, carrying its proof bounds in key order, each with its domain kind (FR-097-AC-9); the unbounded item keeps its own index and classification. Two bounded items with different bounds are different items. | Test (TC-438) |
| FR-097-AC-4 | The writer refuses, in this order: a bounded request for an item with no unbounded domain; a bound whose key names no unbounded domain of the item; an item with any domain no finite bound can stand for (loop, infinite trace, quantity), whether or not a bound was supplied for it; then, domain by domain in key order, a missing bound or a bound of the wrong kind. Each refusal is `invalid_runtime_input`/`invalid-value`, and no item is written. | Test (TC-438) |
| FR-097-AC-5 | `explore::Outcome::category()` maps `Exhaustive` to success, `BoundReached` (a completed `max_depth` horizon, FR-101) to inconclusive, `Bounded` and `Cancelled` to incomplete, and `Stopped` to the category of its cause's code (incomplete for `resource_exhausted`, internal failure for `runtime_invariant`, FR-101); the stopped outcomes keep their frontier and, for `Bounded`, the limit reached. | Test (TC-439; `Stopped`: TC-474) |
| FR-097-AC-6 | For record types FSL checks and emits, IR's v2 lowering with `require_bounds` returns `RequiresBound` exactly when FSL's extent is `Unbounded`, and IR's first unbounded node is a form FSL names as a domain; for a recursive type, whose domain FSL names `Recursive` at the type's root, it is a member of that root's recursion group. For operation-application requirement records (FR-062-AC-13), FSL's record is the authority for the extent, and the agreement is per application node for each record whose roots are all reachable from the application node through its operands: IR's predicate on that node returns `RequiresBound` exactly when the record's extent is `Unbounded`. In `function f using v(x: Int[0, 9], n: Integer): Integer pure { (x + 1) + n }`, IR's answer for the inner `+` agrees with its `Bounded` record and for the outer `+` with its `Unbounded` record. A record with a root reached through a `let` binder's bound value (FR-062's RR-7 `*`) or read only by a guard (the `+` of `if n = 0 then x + 1 else 0` over `x: Int[0, 9]`, `n: Integer`) is outside the agreement: its extent is the record's, and IR's predicate is not compared. | Test (TC-440) |
| FR-097-AC-7 | An unbounded collection type admits a collection value of any size with no cardinality refusal; it still charges `collection.bound`, and stops with `Incomplete` at that charge point only when the caller's meter runs out. `K<T>` and `K<T>[0, u64::MAX]` are different types and different v2 nodes. The checker types `map`, `flatMap`, `filter` and `flatten` over an unbounded source as unbounded, and proves no size maximum for it. | Test (TC-441) |
| FR-097-AC-8 | A `Population<T>` with no declared maximum is unbounded: `allInstances` over it checks to an unbounded `Set<Reference<T>>` and selects every member with no cardinality refusal; a population parameter admits a binding only when their declared maxima are equal, absence included; and it lowers to its own v2 node, distinct from an unbounded `Set<Reference<T>>`. | Test (TC-441) |
| FR-097-AC-9 | Every proof bound the request writer emits carries its domain's `DomainKind`, never none, and that kind pairs with the bound's `FiniteBound` variant per `DomainKind::finite_kind`: a `population` or `collection` domain's bound is a cardinality, an `integer` domain's an integer range, and a `recursive` domain's a depth. Each of the seven `DomainKind`s writes as its FR-331 wire spelling (`collection`, `population`, `integer`, `recursive`, `loop`, `infinite-trace`, `quantity`) and reads back to itself; a label not byte-equal to one of the seven, such as `Collection` or `infinite_trace`, is refused, not normalized. | Test (TC-436, TC-438) |
| FR-097-AC-10 | A requirement item reads its temporal subject's proof bounds (FSpec FR-331 `temporal.subject.proof_bounds`) from `RequirementItem::temporal_proof_bounds()`: `None` unless the item is `temporal-satisfaction` over a model subject (FR-123), else the bounds the caller supplied through `with_subject_proof_bounds`, in key order, `Some(&[])` when none. The caller supplies a `FiniteBound` per `DomainKey::Population` and FSL writes the `population` kind; the supplied bounds are independent of the item's extent, its `proof_bounds()`, index and occurrence, which they leave unchanged. The method refuses an item that is not over a model subject, a key that is not a population, and a bound that is not a cardinality, each `invalid_runtime_input`/`invalid-value`. | Test (TC-438) |

## Dependencies

- [ADR-014](../decisions/ADR-014-temporal-trace-and-boundedness-architecture.md)
  §1, §2, §4, §7, §9 N-3 and §11.
- [ADR-013](../decisions/ADR-013-canonical-type-package-conversion-ownership.md)
  O-19, O-20, O-21 and the §7 S-6 row.
- [FR-062](FR-062-implement-checked-family-contract.md) AC-4 and AC-13:
  `FamilyContract::requirements()`, which returns one `(ClaimSite,
  Requirements)` pair per claim site, each `Requirements` carrying this
  requirement's `ClaimExtent`.
- [FR-070](FR-070-implement-typed-counterexample-witness-envelope.md) AC-3:
  the witness envelope's `run_limits` and `FiniteBound` declared domains.
- IR's v2 lowering, the `fsl-package` dependency, for AC-6.
