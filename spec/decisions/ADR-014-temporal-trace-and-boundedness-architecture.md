---
id: ADR-014
title: "Temporal, trace and boundedness architecture (ARCH-42)"
type: ADR
relationships:
  - target: ix://agent-ix/filament-spec-language/ADR-013
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/ADR-012
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/ADR-011
    type: depends_on
  - target: ix://agent-ix/filament-specification/AD-013
    type: depends_on
  - target: ix://agent-ix/filament-specification/AD-016
    type: depends_on
  - target: ix://agent-ix/filament-specification/FR-144
    type: depends_on
  - target: ix://agent-ix/filament-specification/FR-346
    type: depends_on
  - target: ix://agent-ix/filament-specification/FR-161
    type: depends_on
  - target: ix://agent-ix/filament-specification/FR-090
    type: depends_on
  - target: ix://agent-ix/filament-specification/FR-250
    type: depends_on
  - target: ix://agent-ix/filament-specification/FR-255
    type: depends_on
  - target: ix://agent-ix/filament-specification/FR-360
    type: depends_on
  - target: ix://agent-ix/filament-specification/FR-290
    type: depends_on
  - target: ix://agent-ix/filament-specification/FR-331
    type: depends_on
  - target: ix://agent-ix/filament-specification/FR-181
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/FR-057
    type: relates_to
  - target: ix://agent-ix/filament-spec-language/FR-082
    type: relates_to
  - target: ix://agent-ix/filament-spec-language/FR-096
    type: relates_to
---
# ADR-014: Temporal, trace and boundedness architecture (ARCH-42)

## Context

- **FSpec, unbounded declarations** (FSpec#113). FSpec
  FR-144: the collection cardinality bound is optional, an absent bound means
  unbounded, and bound presence is part of collection type identity (FSpec
  FR-144-AC-9, AC-12, AC-13). FSpec AD-013 (accepted) states one rule with no
  compatibility layer. FSpec FR-153-AC-9: a population with no declared
  maximum is unbounded. FSpec FR-228-AC-5: a loop with a proved invariant and
  a well-founded variant is admitted with no finite maximum. FSpec FR-346,
  FR-347 and FR-348 (V1-EXPR-027 to 029): unbounded quantification, induction
  and composition are negotiated per item and settle `unsupported` with a
  warning when no capable backend is registered. The root definitions
  `filament.value.complete/v1` and `filament.model.complete/v1` state the
  collection-type identity preimage (N-1).
- **FSpec, infinite traces** (FSpec#112, on `main`). FSpec FR-090-AC-7:
  selecting `filament.temporal.infinite-trace/v1` admits the unbounded temporal
  operator forms, and no other profile does. FSpec FR-090, FR-250-AC-6 and
  FR-255: that profile admits no interval bound, and an operator admitted
  under it carries no interval object. FSpec FR-161: fairness restricts the
  admitted traces before evaluation; finite prefixes, absence of a
  counterexample and resource exhaustion never prove infinite satisfaction; a
  counterexample is a finite prefix plus a loop (a lasso); with no liveness
  backend an unbounded formula settles `unsupported` with a warning. FSpec
  FR-360 maps `proved`, `refuted`, `inconclusive`, `unsupported` and `failed`
  onto the FSpec FR-241 to FR-243 axes.
- **FSpec, capabilities.** FSpec FR-290 has twelve kinds and two modes. It has no
  liveness kind and no quantifier kind: a temporal claim under either profile
  is `temporal-satisfaction`, and quantification, induction and composition
  are obligation forms inside a claim that the selected backend's arm
  settles. Its advertised-mode table settles `requires-bound` for an
  unbounded extent on a bounded-only candidate when a finite bound is
  available, and `unsupported`/`unbounded-extent` when none is. CG reads that
  availability as `ExtentClassification.finite_bound_available` and computes
  none of it (CG `fsl-semantics-check/src/check/capability.rs:150-163`): it belongs to #222.
- **FSpec, diagnostics** (`filament.native.diagnostics/v1`).
  `stage_limit_exceeded` covers the limits of S1 to S4, the I2 reader, a
  family `check`, `replay` and `route`. `resource_exhausted` is the caller's
  work-budget meter, and "a maximum fixed by the language is not a caller work budget".
  There is no timeout, solver-absent or bound-exhausted code: those are FSpec
  FR-331 results.
- **FSpec, kernel.** AD-016's Shared-type row lists the kernel types exactly,
  including `CardinalityBound`.
- **FSL code.** Bounds: kernel `CardinalityBound{minimum, maximum}`
  (`filament-exact/src/collection.rs:75`), held by `CollectionType.bound`
  (`:126`), and `ValueType::Population(u64)`. The spine grammar requires the
  `[uint, uint]` collection bound (`fsl-cst/src/grammar.rs:419-429`) and an
  interval on every temporal operator (`:1000-1017`). Limits: F
  `diagnostic::LimitExceeded`/`LimitKind` (T-4), kernel
  `Meter`/`Incomplete`/`filament_exact::LimitKind`. Capability: `Capability`,
  `fsl_route::Mode`, `BackendDescriptor`, `Registry::candidates`,
  `routing::RouteDisposition`. Outcomes: `filament_semantic_value::catalog::Category` (FR-401),
  `fsl_replay::proof_result::{IncompleteCause, UnavailabilityCause, InconclusiveCause}`. Replay:
  `WitnessEnvelope<P: FamilyPayload>` with an opaque `TracePosition`, a
  `proof_bounds: ScalarLimits` member and `DeclaredDomain{parameter, domain:
  String}`. Simulation: `explore::Outcome{Exhaustive, Bounded{frontier,
  limit}, Cancelled}` and `SampleProvenance{seed, trace, sampler}` (TR-1).
  The bounded temporal evaluator (`src/temporal`) and the native-v1 ceilings
  are SEAM code that retires in ADR-011 M-6c. No infinite-trace code exists.

FSpec ids below are written "FSpec FR-nnn". A bare FR id is an FSL
requirement.

## Decision

Item ids `B-`, `A-`, `TR-` and `N-` are local to this record. Other artifacts
cite them as `ADR-014 B-n`.

### 1. Bound taxonomy (Q222-1)

Six kinds exist. Each is its own type with one owner. No value of one kind
converts into another kind.

| ID | Kind | Meaning | Type and owner | Supplied by | When reached |
| --- | --- | --- | --- | --- | --- |
| B-1 | Authored semantic bound | Part of the meaning of a declaration: which values the type admits | Kernel `CollectionType.bound: Option<CardinalityBound>` and `ValueType::Population(Option<u64>)`, where `None` is unbounded; the `BoundedInteger` range of a `bounded_domain`; the TemporalTrace `TemporalInterval` (§3). The S3 checker builds them from forms | the source author | A value outside the bound refuses `cardinality_out_of_bound` or `BoundViolation` (FSpec FR-144). Never a resource outcome |
| B-2 | Execution resource bound | How much work one evaluation, normalization or admission may spend | A ceiling of an accounting-contract limits type: kernel `ScalarLimits`/`Meter` (`filament.value.accounting/v2`, FSpec FR-323 `limits`), `ModelNormalizationLimitsV1`, `PopulationAdmissionLimitsV1`, the supplied-value limits type (FR-277) | the caller, per run | A denied charge yields `Incomplete` with its charge point, including FR-082 and NFR-012 `ancestor_steps` and `family_steps`, carrying `resource_exhausted` (or `cancelled`). A denied supplied-value phase event happens before any evaluation, so it yields FR-277's phase-marked pre-call limit record with no charge point |
| B-3 | Stage limit | How much input and work a compiler stage or reader may take | A ceiling of a stage's own limits type (`CheckingLimits`, `TypeEnvironmentLimits`, the reader limits), reported as F `diagnostic::LimitExceeded` (ADR-013 T-4, FR-096) | the caller of the stage, or that type's published default | `StageFailure::Limit(LimitExceeded)`, `stage_limit_exceeded`. A stage failure, not an outcome category |
| B-4 | Proof bound | A finite domain the caller substitutes for one unbounded domain of an item, to ask a bounded-mode backend | F `bound::ProofBound{domain: DomainKey, bound: FiniteBound}` (§4), built. On the wire: the item's `extent.bounds` (and, for a temporal subject, `temporal.subject.proof_bounds`) in the FR-331 request; the request has no request-level `domains`. In replay: `DeclaredDomain` holds a `ProofBound` | the caller of the request, explicitly | Not reached. It is part of the obligation identity (O-09), and a result qualifies only over it |
| B-5 | Backend tool budget | How long and how deep a backend tool runs (Kani unwind, solver time) | IR `ResourceBounds`. Not an FSL type | the backend provider | FSpec FR-331 `incomplete` with `IncompleteCause::{TimedOut, ResourceExhausted}`. Amended by ADR-018 §1: a run that completes its search horizon `k` (an unrolling or exploration depth; EN-1's `max_depth`) settles `inconclusive`, `BoundReached{depth: k}`; a run stopped before it completes the horizon settles `incomplete`. For FSL's own explicit-state provider (ADR-018 EN-1) the budget type is FSL's `ModelCheckLimits`: FR-101's `Limits` and `max_automaton_states` Amended by ADR-025 MB-2: the model-check request also holds `max_store_buffer` and `max_messages` beside `max_depth`, method bounds on the explored state space like the `max_depth` horizon rather than resource limits, set by the request and 4 when unset; the result states the bound used and whether it was reached, and a run that completes with a store limited by either settles `inconclusive`, `MemoryBoundReached`, unless it finds a counterexample. Amended by ADR-028 LM-1, LM-2: for FSL's exact probabilistic provider (EN-5) the budget type is `ExactProbLimits`: the `ModelCheckLimits` members plus iteration, precision, rational-size, policy-iteration and witness-path budgets; a precision budget reached with the interval still straddling the threshold settles `incomplete`, `PrecisionBudget{lower, upper}`. |
| B-6 | Profile ceiling | A maximum a selected profile fixes for every package | None on the spine. The native-v1 ceilings (`MAX_SEQUENCE_ITEMS`, `src/native_model/admission.rs:18`; `checked_handoff::MAX_POPULATION`; the `native_temporal` `MAX_*`; `NativeModelProfile`) are lane-private (ADR-013 §6) and retire with SEAM-1 and M-6c | none | Native-v1 admission keeps refusing until it retires. No spine stage reads a profile ceiling |

**Classification rule.** A limit is classified by the type that carries it,
not by the stage that reads it. A ceiling of an accounting-contract limits
type is B-2 wherever it is read, including `ModelNormalizationLimitsV1`,
which S3 `model` reads (FSpec FR-150, NFR-012, ADR-013 O-21). A ceiling of a
stage's own limits type is B-3. On this rule the only reclassification is the
expression checker's `TypeEnvironmentLimits{ancestor_steps, work_units}`: it
is a check-stage limits type, so it is B-3. §12 amends FR-082, FR-096 and ADR-013 T-4 to say this rule.

A caller may set a B-2 ceiling and a B-3 ceiling from one configured number,
for example the same `ancestor_steps` value for population admission and for
the type environment (FR-082-AC-6). That is configuration. No value converts.

**Relations between kinds.** A bounded authored domain needs no B-4 value: it
is already its own proof domain (AD-016 harness-domain rule). A B-4 value is
used only to build a bounded request (§4). No B-2, B-3, B-5 or B-6 value
ever becomes a B-1 or B-4 value.

The replay envelope's `proof_bounds: ScalarLimits`
(`fsl-replay/src/witness.rs:346`) holds the proving run's accounting limits,
a B-2 value. S-6 renames it `run_limits` and types
`DeclaredDomain` as a `ProofBound`.

### 2. Absent bounds (Q222-2, first part)

Every absent bound means exactly one of three things: unbounded, inherited or
invalid. No bound in FSL is "unspecified".

| Where the bound is absent | Meaning | Rule |
| --- | --- | --- |
| Collection cardinality `K<T>` | unbounded | FSpec FR-144. `CollectionType.bound == None`, part of type identity. `K<T>` and `K<T>[a,b]` are different types |
| Population maximum | unbounded | FSpec FR-153-AC-9. `ValueType::Population(None)` |
| Integer range (`Int` with no `[a,b]`) | unbounded | The kernel `Integer` is unbounded. Already the rule |
| Recursive value type depth | unbounded | FSpec FR-143 recursive types have no depth bound |
| Loop maximum | invalid, unless the loop carries an invariant and a well-founded variant | FSpec FR-228-AC-5, FR-171. S3 refuses a loop with neither a maximum nor a variant. A declared variant that is not proved settles `inconclusive`. A loop is never silently bounded |
| Temporal interval under a bounded profile | invalid | The S3 TemporalTrace `check` refuses it (FSpec FR-091, FR-092) |
| Temporal interval under `filament.temporal.infinite-trace/v1` | unbounded | Amended by ADR-018 IV-1: the interval is optional. An operator without one is unbounded (FSpec FR-161); an operator with a closed interval or an `[a,*]` interval is an interval operator; `lower > upper` refuses as under a bounded profile |
| B-2 or B-3 limit | inherited | The published default of that limits type (for example NFR-011, NFR-012). A limit is never unbounded at its point of use |
| B-4 for an unbounded domain | none supplied | §4 |
| Extent classification of a requested item | invalid | `invalid-request`, `invalid_capability`/`absent-extent` (FSpec FR-290, FR-057) |

### 3. Trace concepts (Q222-2, second part)

| ID | Concept | Owner and type | Rule |
| --- | --- | --- | --- |
| TR-1 | Trace identity | No new identity. A counterexample trace is identified by its packet (obligation identity O-09, occurrence key O-07) and compared lexically over its canonical encoding, as O-25 compares a transcript. A sampled trace is identified by `SampleProvenance{seed, trace, sampler}`: its seed, its trace index and the sampler's `DefinitionRef` (FR-101). An observation trace handed to S6a is an input value, not an identity | A trace never takes its identity from arrival order or storage position (ADR-013 R-05). FSpec FR-181 names the sampler by `DefinitionRef`. Amended by ADR-024 RP-1: a statistical run is identified by its provenance, the seed, the sampler and each test's trace-index range |
| TR-2 | Trace position | Layer-5 TemporalTrace evaluator: `TemporalPosition(u64)`, the zero-based index into the represented trace, prefix first, then loop. It crosses replay in `fsl_replay::TracePosition` as decimal ASCII with no leading zero (`0` is position zero). Replay stores it and does not read it (O-25) | Only the TemporalTrace evaluate hook decodes it. A position outside the represented trace refuses at reconstruction, `invalid_runtime_input`/`invalid-value` |
| TR-3 | Interval | Layer-3 TemporalTrace `check`: `TemporalInterval{lower: u64, upper: TemporalUpper}`, `TemporalUpper::{Finite(u64), Open}`, one validated constructor. It exists under a bounded profile and, amended by ADR-018 IV-1, on an interval operator under infinite-trace. Its key is FSpec FR-255's (`lower`, `upper`, profile identity, clock binding), and it is identified by the checked node id of the operator that carries it (O-04). A checked operator holds `Option<TemporalInterval>`: `Some` under a bounded profile; under infinite-trace `Some` for an interval operator and `None` for an unbounded one | `lower > upper`, a missing interval under a bounded profile, and `[a,*]` under a bounded profile each refuse as FSpec FR-091, FR-092 and FR-090 state. Under infinite-trace a closed interval and an `[a,*]` interval are admitted (amended by ADR-018 IV-1), and the key carries the infinite-trace profile identity. Bounded-profile and infinite-trace operators never share a representation |
| TR-4 | Horizon | Derived, not stored. The TemporalTrace `check` computes the greatest reach of a bounded-profile formula's intervals with checked arithmetic. Overflow past `u64` refuses as a TemporalTrace `check` stage limit, `LimitExceeded` with limit kind work budget (`stage_limit_exceeded`), at the operator. An infinite-trace formula has no horizon | A horizon is a B-1 consequence, never a budget |
| TR-5 | Evaluation budget | The kernel `Meter` (B-2). The S6a TemporalTrace evaluator charges `filament_exact::LimitKind::WorkUnits` once per (temporal node, position) visit | Running out yields `Incomplete`, never a truth value. The native `filament.native.temporal-work/1` counters retire with M-6c. Amended by ADR-024 WA-5: an aggregate atom also charges one unit per window position it visits |
| TR-6 | Seed | `SampleProvenance.seed` in `fsl_eval::simulation`. Exhaustive exploration (`explore`) has no seed: it is deterministic given its `Limits` and the model | The same seed and sampler reproduce the same traces. Amended by ADR-024 RP-2: a statistical model-checking run (EN-4) carries a seed, and the same seed, sampler, subject, claim (its confidence parameters included) and method reproduce its samples and its decision |
| TR-7 | Frontier | `fsl_eval::simulation::frontier::Frontier`, the unexplored states' canonical state keys (FR-101), in `explore::Outcome::{Bounded{stats, frontier, limit}, Cancelled{stats, frontier, cause}}` | An exploration that stops early reports its frontier and never claims exhaustive success (FSpec FR-181) |
| TR-8 | Liveness capability | No new type. It is the FSpec FR-290 pair (`temporal-satisfaction`, `unbounded`) in `BackendDescriptor.advertises`, plus a CG `negotiate_*` arm that discharges the infinite-trace IR form. Amended by ADR-018 §3: FSL's explicit-state model checker (ADR-018 EN-1) is a registered liveness backend; its arm reads the property form and the model subject, and it runs in process at S6c | §6 |

### 4. Extent, domains and the available finite bound (Q222-3)

Three concepts, three types:

- **Finite** is a property of a concrete value or trace. It is never an
  extent.
- **Extent** is a property of a requested item: `ClaimExtent{Bounded,
  Unbounded(UnboundedDomains)}`, in the layer-3 family core
  (`fsl-semantics::family`), beside `Requirements`. It is not named `Extent`,
  because `model::Extent{Closed, Open}` is FSpec FR-153 population closure.
  Wire spelling: FSpec FR-290 `bounded`/`unbounded`. `UnboundedDomains`
  is a non-empty map from each `DomainKey` to its domain kind, so the
  request writer can refuse a bound of the wrong kind.
- **Mode** is a property of a backend advertisement: `fsl_route::Mode{Bounded,
  Unbounded}`, which exists.

**Premise-only composition root.** FSpec FR-491's composition root has the
separate extent classification `unbounded` with `finite_bound_available:
false`. It quantifies over no independent domain and admits no independent
B-4 substitution. Its exact FR-331 extent is
`{"classification":"unbounded","domains":[],"finite_bound_available":false}`
for both native and process requests. Each component premise retains its
own classified domains and proof bounds. The root is neither a malformed
`ClaimExtent` nor a union of component domains. Planner work limits bound
settlement work, not semantic extent. A bounded-only composition provider
settles `unsupported`/`unbounded-extent`, never `requires-bound`. The ordinary
`UnboundedDomains` invariant remains nonempty; no new domain kind is added.

**Domain key.** SV `bound::DomainKey` names one unbounded domain by its
subject, an enum with one variant per kind of subject, so a key of one kind
never equals a key of another:
`Node{node: WireNodeId, path: Vec<u32>}` is a domain inside a node's type --
the checked node that carries it (a parameter, a bound variable, a loop, a
temporal clause, a frame, or the object type that declares a state field,
ADR-012 §15.4), then, for a type position, the child-index path into that
node's type (element, field, variant payload); a loop or a clause has an
empty path. `Population{member_type: WireNodeId, ordinal: u32}` is a
population with no maximum (ADR-012 §15.7). It is a
wire-level key because it crosses to CG and to replay; layer 3 converts its
`NodeKey`s to `WireNodeId`s when it builds the request (ADR-013 O-04). F
`bound` is a new foundation module that imports only K and F
`selection` (for `IntervalKey`'s `DefinitionRef`), so
`fsl-replay`, layer 3 and the request writer can all name it.

**Extent rule.** The owning family computes `ClaimExtent` in
`requirements()` (ADR-012 §2) over the transitive closure of the claim's
argument and bound-variable types. Each of these positions is an unbounded
domain:

| Unbounded domain | Boundable by a `FiniteBound` |
| --- | --- |
| collection with `bound: None` | yes: `Cardinality{maximum}` |
| population with `Population(None)` | yes: `Cardinality{maximum}` |
| `Integer` with no range | yes: `IntegerRange{lower, upper}` |
| recursive value type (FSpec FR-143) | yes: `Depth{maximum}` |
| quantity (its magnitude is an unbounded `Rational`) | no. No `FiniteBound` ranges over a rational magnitude, so a bounded-only candidate never settles it `supported` (ADR-013 C-22) |
| loop admitted under FSpec FR-228-AC-5 | no |
| temporal formula under `filament.temporal.infinite-trace/v1` | no. A finite prefix never proves infinite satisfaction (FSpec FR-161) |

No unbounded domain gives `Bounded`. Otherwise the extent is `Bounded`.

**Operation application claims.** A scalar operation application in a
`Value` function body is a claim of its own (FR-057, FR-062 "Requirement
records of a value function"): the application is defined and its result
lies in its result bound, for every assignment of its roots under which its
path condition holds. The path condition is the enclosing `if` conditions
and short-circuit left operands `check` walks the occurrence under. Its
roots are the function parameters and the query, `count`, `sum`, `fold`
(accumulator and element) and `reduce` binders that its argument subtrees
or its path condition read, other than a binder bound inside those
subtrees, each keyed by its parameter node. A read of a `let` binder contributes the
roots its bound value reads, and a literal contributes none, because a
literal is one value and not a domain. A root read only by the path
condition still counts, so an application reading `x: Int[0, 9]` under a
guard on `n: Integer` is `Unbounded` at `n`.

A `filament.op.numeric.narrow` is not a claim of its own. When it wraps a
scalar operation application, its target range is that application's
result bound; otherwise `check`'s `Coerce` range obligation discharges it
(FR-093). The result bound is finite or the application's own result type,
so it adds no domain. So `x + 1` over `x: Int[0, 9]`, checked into
`Int[0, 10]`, is one `Bounded` claim on the `+` node with result bound
`Int[0, 10]`, and `n + 1` over `n: Integer` is `Unbounded` with one
`Integer` domain at `n`.

**Available finite bound.** For an item with extent `Unbounded`, a finite
bound is available exactly when every domain in `domains` is boundable (the
table's right column). The O-20 request writer computes it and writes it
into the FSpec FR-331 item's extent classification. CG reads it
(`ExtentClassification.finite_bound_available`) and computes nothing. With it
true, a bounded-only candidate settles `requires-bound`. With it false, the
candidate settles `unsupported`, warned, `unbounded-extent`. No B-2, B-3, B-5
or B-6 value, default, profile or registered backend makes a bound available.

**Bounded request.** The caller answers `requires-bound` by submitting a new
request that carries one `ProofBound` for each domain in `domains`. The
request writer substitutes each `FiniteBound` for its domain, so the new
item's extent is `Bounded` (FSpec FR-290: a finite domain classifies as
bounded). Its obligation identity includes the substituted domains (O-09,
AD-016 arrow 5), and it has its own `request_index`. The unbounded item keeps
its terminal `requires-bound`. That closes the loop: a request with bounds is
bounded, a request without them is not.

The request writer refuses, before any request is emitted, a `ProofBound`
whose `DomainKey` names no unbounded domain of the item, a `ProofBound` on a
domain that is not boundable, a `FiniteBound` whose variant does not match the
domain's kind (for example `IntegerRange` on a collection), a set that misses
a domain, and a `FiniteBound` whose range is empty or inverted (its
constructor refuses those). The code is `invalid_runtime_input`/`invalid-value`. Two
bounds for one domain cannot be built: the writer takes a map keyed by
`DomainKey`.

**IR's predicate.** AD-016's IR `requires-bound` is the same classification
over the lowered form: which IR forms carry an unbounded domain. IR reads the
v2 wire FSL emits (ADR-011 FB-05), and an S-6 and IR conformance test over
the §10 scenarios confirms that the two agree. FSL's record is the authority
for an operation-application claim's extent. IR's predicate agrees with it
per application node for each record whose roots are all reachable from
the application node through its operands: IR's predicate on that node
answers `requires-bound` exactly when the record's extent is `Unbounded`.
A record with a root reached through a `let` binder's bound value, or read
only by a guard of its path condition, is outside that agreement, and the
driver uses the record's extent for it.

### 5. The `filament.temporal.infinite-trace/v1` facet (ticket decision 4)

| ID | Rule |
| --- | --- |
| A-1 | **Parse.** S1 and S2 parse the bare unbounded operators (no interval) under every profile. Parsing selects no meaning. The spine grammar makes the interval optional on the unary and binary temporal operators (QSL-43). |
| A-2 | **Admit.** The S3 TemporalTrace `check` admits a bare operator only when the unit's temporal profile selection is `filament.temporal.infinite-trace/v1` (FSpec FR-090-AC-7). Otherwise it refuses `unsupported_construct`/`expression-form`, located at the operator (ADR-012 §3). Under that profile it admits a closed interval or an `[a,*]` interval on any operator (TR-3, amended by ADR-018 IV-1). A unit selects exactly one temporal profile. The profile uses the event-position sequence authority without false-extension closure (FSpec FR-250-AC-6). The clause's authored fairness constraints are checked with it (FSpec FR-161). |
| A-3 | **Record.** An admitted infinite-trace clause yields `Requirements{kind: temporal-satisfaction, extent: Unbounded{domains}}`, where `domains` names the formula. |
| A-4 | **Execute.** Over a finite trace S6a uses three-valued finite-prefix evaluation and settles an infinite-trace claim from the prefix only where every extension agrees. As amended (QSL-2419), it returns holds when the prefix is a good prefix, one all of whose infinite extensions satisfy the formula at its activation position (`eventually p` once `p` has held), in or outside the safety fragment; a finite-replay item settles that holds `proved` with disposition kind `holds` (FR-941-AC-4), and a supplied-trace run reports it success with truth `true` (FR-328). It returns violation only when the formula is in the safety fragment (negation normal form over atoms, `and`, `or`, `always`, `release`, past operators and, amended by ADR-018 IV-4, every interval operator) and the prefix makes it false for every extension; it returns pending otherwise, the category pending, so a prefix that neither satisfies nor violates the formula for every extension never settles it (FSpec FR-161-AC-2 and FR-324-AC-2 call the same result inconclusive; FR-285 keeps the two categories apart). This rule is sound and incomplete: it never reports a false violation or a false holds, because each verdict is one every extension confirms. Over a lasso (a non-empty prefix or none, then a non-empty loop that re-enters at its first position) it first checks the shape: a lasso with an empty loop is refused with `invalid_runtime_input`/`invalid-value`. A supplied lasso, given as observations, carries no enabledness, so a clause with a non-empty fairness set over it has a missing fairness premise: its S6a result is O-16 category unsupported, cause `unsupported_projection`/`missing-fairness-premise` naming the clause's first fairness constraint, and no formula is evaluated (FSpec FR-362, FR-329). A lasso given as model steps (an initial state and transition identities, re-executed through FR-120 `ModelSystem`) is checked against the fairness set by FSpec FR-362's lasso rule: a constraint is taken at a loop step whose transition identity belongs to it and enabled where ADR-018 FA-2 holds, and an unfair one is refused as FR-329 states. A fair lasso is evaluated exactly, with work charged per visit under TR-5. A false result is a violation for that lasso. A true result is `tested`, evidence for that lasso only. This is replay of a given trace, not a liveness solver. Amended by ADR-018 SM-1: this lasso evaluation is the semantics every model-checking engine answers to, and every engine refutation is replayed through it. Amended by ADR-019 AM-6: the lasso fairness check covers strong constraints by ADR-019 SF-4 and reads enabledness at each loop position from the model subject (FR-120); a clause with any fairness constraint over a supplied trace, which carries no enabledness, settles `unsupported`, `MissingFairnessPremise{constraint}`; and `TemporalCounterexample.fairness` names each constraint with its kind, operation and granularity. Amended by ADR-023 HM-4: for a hyperproperty the evaluator takes a tuple of lassos, one per trace variable, read in lockstep; each indexed atom reads its own component at the joint position, read by ADR-018 SM-8, the joint behaviour's stem is the longest component stem and its period the least common multiple of the loop lengths, and work is charged per (temporal node, joint position) visit. |
| A-5 | **Discharge.** Proof of an infinite-trace claim over its whole subject goes only through negotiation (§6); the one settlement from a finite trace is A-4's good prefix, which proves the claim over that supplied trace only. FSpec FR-360 results map to O-16: `proved` → success, `refuted` → violation, `inconclusive` → inconclusive, `unsupported` → unsupported, `failed` → incomplete when resource-incomplete, otherwise internal failure. |

### 6. Capability negotiation for liveness and quantifier-capable backends (ticket decision 5)

No new capability kind, flag or mode is added. FSL records; CG settles.

1. FSL S3 records `Requirements{kind, evidence_kind, state_graph_form,
   extent, bounds}` per
   item (§4); `evidence_kind` carries the item's unmodified label when present
   for `probabilistic-satisfaction` and remains absent when the item omits it,
   so negotiation can distinguish valid, absent and unknown evidence.
2. `fsl_route::Registry::candidates` matches on capability kind, for
   `probabilistic-satisfaction` the item's exact evidence kind, and for a
   state-graph item the exact state-graph form advertised by the provider
   (FR-075); temporal items also match the item's dynamics. Other capability
   kinds match on kind alone.
3. The O-20 request writer writes the item's extent classification,
   including `finite_bound_available` (§4).
4. CG `negotiate_*` applies the FSpec FR-290 advertised-mode table, then the
   candidate's arm decides whether it discharges the IR obligation form
   (quantifier, induction, composition, infinite-trace formula, and, amended
   by ADR-022 SG-4, a state-graph form). An arm that
   does not discharge the form settles `unsupported`, warned,
   `unsupported_projection`/`unsupported-requested-capability`, naming the
   required capability. CG's `negotiate_kani` settles on modes alone; the
   form check is CG's, which the QSL-42 and QSL-43 exit cases do
   not need, since no liveness or quantifier backend is registered for them.
5. **Kani.** Kani advertises its kinds with mode `bounded` only. The Kani
   provider manifest that states this is CG's (FSpec FR-331); until CG
   publishes it, the QSL-42 exit tests register a test descriptor with the
   same advertisement. For an unbounded item on a Kani-only registry, Kani is
   never `supported` (FSpec FR-290-AC-6). It settles `requires-bound` when a
   finite bound is available, and `unsupported`, warned, `unbounded-extent`
   when not. A Kani result on the resulting bounded request carries that
   request's obligation identity, which includes the substituted domains
   (O-09). It is joined on the bounded request's own `request_index` in the
   FSpec FR-331 accounting record and never on the unbounded item's. FSL
   computes the extent from the checked types and never takes it from the
   caller, so no caller input can make an unbounded item classify `Bounded`
   without its bounds entering its identity.

### 7. Structured outcomes (ticket decision 6)

| Case | Where it is settled | Type | Catalog and O-16 category |
| --- | --- | --- | --- |
| Unsupported backend: empty candidate set, an arm that does not discharge the form, or an unbounded extent with no finite bound available | CG negotiation | `fsl_route::routing::RouteDisposition::Unsupported` (from FSpec FR-331 `dispositions`) | `unsupported_projection` with `unsupported-requested-capability` or `unbounded-extent`; unsupported |
| `requires-bound` | CG negotiation | `Disposition::RequiresBound` | FSpec FR-331 disposition; unsupported |
| Solver or tool absence at the probe | the routed backend's probe (ADR-012 §7.4) | FSpec FR-331 result `unsupported`, `UnavailabilityCause::SolverAbsent` | `unsupported_projection`/`tool-unavailable`; unsupported |
| Tool changed after a passing probe | the run | FSpec FR-331 result `failed` | `unsupported_projection`/`tool-unavailable`; internal failure |
| Bound exhaustion, S6a charge | S6a meter | `Outcome::Incomplete` | `resource_exhausted`/`insufficient-next-charge`; incomplete |
| Bound exhaustion, read-only B-2 ceiling | S3 model normalization and S6a population admission | `Incomplete` with `resource_exhausted`/`insufficient-next-charge` (FR-082) | `resource_exhausted`; incomplete (exit 22, FR-285) |
| Bound exhaustion, finite exploration | `fsl_eval::simulation::explore` | `Outcome::Bounded{stats, frontier, limit}`, `limit` `max_states` or `max_transitions` | incomplete; never success, never violation |
| Completed search horizon, finite exploration | `fsl_eval::simulation::explore` | `Outcome::BoundReached{stats, depth, frontier}` (FR-101; ADR-018 §1: `max_depth` is the search horizon, not a limit) | inconclusive; never success, never violation |
| Bound exhaustion, backend | backend | `IncompleteCause::ResourceExhausted` | FSpec FR-331 `incomplete`; incomplete |
| Stage ceiling | S1 to S4, I2, `check`, `replay`, `route` | `StageFailure::Limit(LimitExceeded)` | `stage_limit_exceeded`; a stage failure |
| Timeout | backend | `IncompleteCause::TimedOut` | FSpec FR-331 `incomplete`; incomplete |
| Cancellation | backend or exploration | `IncompleteCause::Cancelled`; `explore::Outcome::Cancelled{stats, frontier, cause}`, `cause` the F `CatalogCode` `cancelled`/`caller-cancelled` (FR-101) | `cancelled`/`caller-cancelled`; incomplete. The kernel `Outcome` has no cancellation variant, and S6a is not cancellable |
| Semantic violation | S6a or backend | `Completed(false)` of a claim; FSpec FR-331 `refuted` with its counterexample | violation |
| Unresolved liveness on a finite prefix | S6a | pending truth | pending (exit 0, FR-285) |

One mapping is new: `explore::Outcome` to O-16. `Exhaustive` is success;
`BoundReached` is inconclusive; `Bounded` and `Cancelled` are incomplete,
each keeping its frontier. It lives
in layer 5 as `fsl_eval::simulation::explore::Outcome::category()`, which
returns F's O-16 category type (layer 5 may depend on F; F may not depend on
layer 5).

### 8. Bounded reference runtime (ticket decision 7)

- Bounded evaluation is unchanged: FSpec FR-145 occurrence visiting, the
  bounded temporal profiles, and finite exploration. Every existing bounded
  corpus keeps its results.
- A concrete value of an unbounded type is finite, and S6a construction and
  traversal over it are exact. They never refuse for cardinality (FSpec
  FR-144-AC-12) and stop only on B-2.
- S6a never decides a claim whose extent is `Unbounded`. For `forall` and
  `exists` over an unbounded collection type, FSpec FR-346 makes the claim's
  decision a negotiated obligation (FSpec FR-346-AC-2). S6a evaluating the
  quantifier over one concrete input is a test of that input: a false result
  is a counterexample for that input, and a true result is `tested`. Neither
  is `proved` or a decision of the claim.
- The same holds for finite exploration and for a bounded backend request: a
  result is evidence only for what it evaluated (one input, one explored
  bound, one set of `ProofBound`s), and its identity carries that scope. Three
  consumers enforce this. The FSpec FR-331 accounting record joins a result
  only to its own `request_index`, so a bounded result cannot settle the
  unbounded item (§6 step 5). The O-16 map keeps `tested` distinct from
  `proved` and never promotes it. The replay settlement
  `reproduced-without-witness` never counts as backend evidence (O-25).
- The native-v1 ceilings (B-6) are not lifted. Native-v1 admission keeps
  refusing unbounded declarations (`UnrepresentableConstraint`) until SEAM-1
  retires. ADR-011 §10 scenario 3 forbids extending `NativeModelProfile`.

### 9. Version and package effects; compatibility (ticket decision 8)

| ID | Effect |
| --- | --- |
| N-1 | The collection-type identity preimage is the one FSpec's root definitions state (FSpec FR-144, FR-153). FSL implements it in its own code and copies none of the definitions. |
| N-2 | Every package with a collection type gets new node ids and a new `package_id` under the N-1 preimage, because the preimage changed. Bounded corpora keep their source spelling and meaning. Their expected identities are regenerated, not migrated. |
| N-3 | The kernel change is a field shape, not a new type: `CollectionType.bound` becomes `Option<CardinalityBound>` and `ValueType::Population` carries `Option<u64>`. AD-016's kernel row keeps its type list, and ADR-011 §6.1's "`ValueType::Population` carries its count only" still holds. Under the bounded profiles the interval stays mandatory, as today. The v2 contract stays `filament.checked-package/v2`; while it is prerelease, FSpec revises its node and operation set in place (ADR-013 QC-19). |
| N-4 | Compatibility: none. This is pre-release with no users. There is one rule for absent bounds (§2) and one spelling: `K<T>` is unbounded. |

A claim over an `Int` argument with no range has extent `Unbounded` (§4).
That is the existing AD-016 rule (a value outside a declared domain is
`requires-bound`, never narrowed; ADR-013 C-22), made explicit. An author who
wants a bounded claim declares a `bounded_domain` such as `Int[0, 9]`.

### 10. Change scenarios

1. **Unbounded `eventually`, with and without a liveness backend.** S2 parses
   the bare `eventually p` (A-1). The S3 TemporalTrace `check` admits it
   because the unit selects `filament.temporal.infinite-trace/v1` (A-2); under a
   bounded profile it refuses `unsupported_construct`. `requirements()` returns
   (`temporal-satisfaction`, `Unbounded{[formula]}`) (A-3). The formula is not
   boundable, so `finite_bound_available` is false (§4). With no backend
   registered, `Registry::candidates` is empty and `negotiate_*` settles
   `unsupported` with the warning naming `temporal-satisfaction` (FSpec
   FR-161-AC-7). With a backend advertising (`temporal-satisfaction`,
   `unbounded`) whose arm takes the infinite-trace form, it settles
   `supported`, `route` routes it, and the FSpec FR-360 result maps through
   A-5. A bounded-only temporal backend settles `unsupported`,
   `unbounded-extent`. Amended by ADR-018 §3: over a model subject, FSL's
   explicit-state model checker (ADR-018 EN-1) is that backend, so the item
   settles `supported` and reaches a `proved` or `refuted` verdict at S6c.
2. **Unbounded collection declaration with bounded native evaluation.**
   `Set<Account>` parses (QSL-42's grammar change). S3 builds
   `CollectionType{bound: None}`. S4 emits it under the N-1 preimage. S6a evaluates a concrete set of any size: construction never refuses
   for cardinality, it charges `collection.bound`, and it stops only with
   `Incomplete`/`resource_exhausted` when the caller's meter runs out (B-2). A
   claim over the declared type has extent `Unbounded`, and evaluating it on
   one input is a test of that input (§8). Native-v1 still refuses the
   declaration (B-6).
3. **Claim over an unbounded collection with Kani.** `requirements()`
   returns (`value-validity`, `Unbounded{[the set's DomainKey]}`). The domain
   is boundable, so `finite_bound_available` is true. The candidate is Kani,
   bounded-only, so `negotiate_*` settles `requires-bound` and emits no
   harness. The caller submits a new request with `ProofBound{domain,
   Cardinality{maximum: 8}}`. The writer substitutes it, the new item's
   extent is `Bounded`, and Kani settles its own disposition. A Kani `proved`
   on it is qualified by `maximum: 8` in its obligation identity and joined on
   its own `request_index`. The unbounded claim stays `requires-bound`. It is
   never narrowed. Had the claim also ranged over an FR-228-AC-5 loop, the
   bound would not be available, and the item would settle `unsupported`,
   warned, `unbounded-extent`, naming the kind, the candidate and its modes.
4. **Finite exploration that exhausts its bound.**
   `fsl_eval::simulation::explore` stops at `max_states` or
   `max_transitions` and returns `Outcome::Bounded{stats, frontier, limit}`,
   which `Outcome::category()` maps to incomplete (§7); a run that completes
   its `max_depth` search horizon returns `Outcome::BoundReached{stats,
   depth, frontier}`, which it maps to inconclusive. The frontier and the
   reached limit are kept. No exhaustive success and no verdict is reported.
   The run is deterministic given its `Limits` and the model, so it
   reproduces.
5. **Replay of a temporal counterexample.** A backend returns FSpec FR-331
   `refuted` with a lasso. The #231 envelope `WitnessEnvelope<P>` carries the
   obligation identity, occurrence key, `package_id` (which binds the
   clause's temporal profile: the package's `temporal_profile`
   `profile_selections` row, and no
   semantic profile selection names it, ADR-013 O-25), the semantic profile
   selections of the proving run (FR-071), `trace_position` (TR-2) and the
   TemporalTrace `FamilyPayload`, `TemporalCounterexample`, defined in
   `fsl-replay` beside the other family payloads, is FSpec FR-364's
   counterexample with its two arms: `trace: "observed"`, whose steps are
   the observed documents by `identity`, prefix then loop, for a
   counterexample over a supplied trace (FR-331), and `trace: "model"`,
   ADR-018 CX-2's model steps, for one over a model subject (FR-128). Its
   `interval` is FR-364's shape (`{lower, upper}`, `{lower, upper: null}` or
   `null`) and its `fairness` names the clause's fairness constraints. At
   ADR-011 E9 the
   layer-6 `replay` facade recompiles from identity-addressed source and
   resolves the occurrence key to the operator node. It refuses a malformed lasso (empty loop, position out of range)
   with `invalid_runtime_input`/`invalid-value`. The TemporalTrace evaluate
   hook then re-evaluates the formula over the lasso at the decoded
   `TemporalPosition` (A-4). Agreement settles
   `reproduced-with-evaluated-witness`. Disagreement settles `inconclusive`
   with a typed cause (O-27). The replay result holds the decoded position
   and the evaluated value, and the spine clause-run report (FR-109,
   FR-330) holds the disposition, the compiled `package_id` and the usage:
   each carries what replay and the verdict read.

### 11. Named interfaces for the dependent tickets

**ADR-013 §7 S-6** builds:

- the kernel field shapes `CollectionType.bound: Option<CardinalityBound>` and
  `ValueType::Population(Option<u64>)` (N-3);
- SV `bound`: `DomainKey` (FR-400);
- F `bound`: `FiniteBound{Cardinality, IntegerRange, Depth}`, `ProofBound`
  and `IntervalKey`;
- in `fsl-semantics::family`: `ClaimExtent`, the `Requirements` type and the
  `FamilyContract::requirements()` method (this moves FR-062-AC-4
  to S-6);
- the O-20 request writer: extent classification with
  `finite_bound_available`, `ProofBound` substitution and its refusals (§4);
- in `fsl-replay`: `DeclaredDomain` holding a `ProofBound` (keyed by the
  full `DomainKey`, so two bounds on one parameter at different paths stay
  distinct) and the rename of `proof_bounds` to `run_limits`;
- `fsl_eval::simulation::explore::Outcome::category()` (§7);
- the S-6 and IR agreement test for the extent classification (§4);
- O-19 `Capability` and the O-20 request representation, as ADR-013 lists.

**QSL-42 (V1-A12)** builds against them:

- the optional collection bound at the grammar
  (`fsl-cst/src/grammar.rs:419-429`), in `fsl-forms/src/value.rs` and in
  `check/type_form.rs`, and `Population(None)`;
- the N-1 preimage;
- `requirements()` for each claim form it touches, with the §4 extent rule;
- its exit tests on a bounded-only test descriptor (§6 step 5).

It does not touch `NativeModelProfile` or the native-v1 ceilings (B-6).

**QSL-43 (V1-A11)** builds:

- the TemporalTrace migration ADR-011 already gives #188 and #189: the M-3b
  temporal S2 forms, the bounded-profile S3 `check` and the layer-5
  evaluator, and the M-6c deletion of `src/temporal`;
- the optional interval on the unary and binary temporal operators in the
  spine grammar (A-1);
- `TemporalInterval` and the infinite-trace admission (A-2, TR-3) in the S3
  TemporalTrace `check`, and `requirements()` for temporal clauses (A-3);
- `TemporalPosition` and the finite-prefix and lasso evaluation (A-4) in the
  layer-5 TemporalTrace evaluator;
- `TemporalCounterexample: FamilyPayload` in `fsl-replay`, and the scenario 5
  replay refusals and settlement.

Temporal atoms over state and protocol operations need the checked types of
QSL-68 (#120) and #218; atoms over values alone do not.

`requirements()` for the `Value` function declaration returns
one `value-validity` record per scalar operation application occurrence,
with §4's operation-application extent (FR-062-AC-13), and the `route`
request builder turns a package's records into requested items
(FR-075-AC-8).

Both tickets settle their exit cases through `Registry::candidates`,
CG `negotiate_*` (agent-ix/filament-contract-codegen#86, which reads the extent
classification) and `routing::route`, which is unchanged.

### 12. Amendments made with this record

- ADR-013: Q222-1 to Q222-3 answered in its §8 question table; O-20's owner
  row names §4 and IR's form predicate separately; O-21 and the S-6 row point
  here.
- ADR-012 §1.1: negotiation settles from FSL's extent classification, and the
  "available finite bound" predicate is §4 of this record. ADR-012 §2's
  `requirements()` deferral and its §14 row move to S-6.
- ADR-013 T-4 and FR-096: "every stage ceiling" means a ceiling of a stage's
  own limits type (§1); FR-096 gains a third no-region case for the
  type environment.
- FR-057: the `requires-bound` row cites §4.
- FR-082: the expression checker's type-environment ceilings are stage limits
  (B-3), reported `stage_limit_exceeded` with limit kinds edge count
  (`ancestor_steps`, a count of `supertypes` edges followed) and work budget
  (`work_units`). The model's conformance walk and S6a population admission
  keep `resource_exhausted` (B-2). The code change belongs to S-5b
  (`LimitExceeded`), and TC-220's type-environment rows are pending until it
  lands.
- `spec/spec.md`: index row.

### 13. Open dependencies

1. **FSpec v2 temporal operation identities.** The FSpec operation catalog has
   `filament.op.temporal.clause` only, and the v2 `TemporalNode` body is
   unconstrained. S4 emission of any temporal formula, bounded or
   infinite-trace, waits for that spelling, and so does IR v2 temporal intake
   (Linear IR-7). No FSpec ticket tracks it yet. QSL-43's S3 admission, S6a
   evaluation and replay do not wait for it.
2. **`[a,*]` under the infinite-trace profile.** Amended by ADR-018 IV-1:
   the profile admits `[a,*]` and bounded profiles refuse it, as FSpec
   FR-048-AC-10 states.

There is no open STD-12 dependency: FSpec#113 is fully on FSpec `main`.

## Consequences

- S-6 can build its bound types, and QSL-42 and QSL-43 can build against
  them, with no further ownership question.
- A claim is never narrowed silently. FSL computes the extent from checked
  types, CG settles against Kani's bounded-only advertisement, and a bounded
  result joins only its own request.
- `resource_exhausted` and `stage_limit_exceeded` separate by one rule: the
  limits type. Only the type-environment ceilings change code.
- Bounded corpora keep their meaning. Their expected identities change once,
  under the N-1 preimage. Claims over unranged `Int` settle `requires-bound` on
  Kani, as C-22 already requires.
- The QSL-42 and QSL-43 ticket bodies still describe the native-v1 seam
  (`NativeModelProfile`, `src/temporal`, "re-vendor") and name IR-89
  (contract-ir#109) as the temporal IR form's source. ADR-011 and this record
  govern: the work lands on the spine, definitions are referenced and never
  vendored, and the temporal IR intake is IR-7.

## Alternatives Considered

- **New kernel `CollectionBound` and `PopulationBound` enums.** Rejected. They
  would add types to AD-016's closed kernel row, an FSpec amendment, for a
  distinction `Option` carries with one stated rule (`None` is unbounded).
- **A liveness or quantifier capability kind.** Rejected. FSpec FR-290 has
  none, and FSpec places these as obligation forms inside a claim. The (kind,
  mode) pair plus the arm's form check express them.
- **A default or a profile ceiling as the available finite bound.** Rejected.
  `requires-bound` would then imply a bound nobody chose.
- **`requires-bound` only when the caller already supplied bounds.**
  Rejected. The caller would never learn that a bound would help, and a
  resubmitted request would classify `Unbounded` again.
- **A `route` guard that re-checks a `supported` settlement against the
  extent.** Rejected. FSpec FR-290-AC-6 makes it `negotiate_*`'s obligation,
  `route` reads dispositions only (FR-075), and the §6 identity rule already
  keeps a bounded result off the unbounded item.
- **Lift the native-v1 ceilings through `NativeModelProfile`, as the QSL-42
  body says.** Rejected. ADR-011 §10 scenario 3 forbids extending
  `NativeModelProfile`, and that lane retires with SEAM-1.
- **Classify limits by the stage that reads them.** Rejected. It would
  reclassify FSpec accounting-contract meters that S3 charges (FSpec FR-150),
  which is FSpec's decision, not FSL's.
