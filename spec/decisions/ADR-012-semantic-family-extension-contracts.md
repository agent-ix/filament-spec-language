---
id: ADR-012
title: "Semantic-family extension and dispatch contracts (ARCH-11)"
type: ADR
relationships:
  - target: ix://agent-ix/filament-spec-language/ADR-010
    type: depends_on
  - target: ix://agent-ix/filament-specification/AD-016
    type: depends_on
  - target: ix://agent-ix/filament-specification/FR-290
    type: depends_on
  - target: ix://agent-ix/filament-specification/FR-340
    type: relates_to
  - target: ix://agent-ix/filament-spec-language/FR-036
    type: relates_to
  - target: ix://agent-ix/filament-spec-language/ADR-011
    type: relates_to
  - target: ix://agent-ix/filament-spec-language/ADR-013
    type: relates_to
---
# ADR-012: Semantic-family extension and dispatch contracts (ARCH-11)

## Context

#210 requires FSL semantic families to extend the compiler and the proof
pipeline through declared interfaces, with no central method that consumes a
complete grammar and no dispatch on strings. Three records bound this
decision.

- [ADR-010](ADR-010-observed-architecture-baseline.md) is the observed
  baseline. It routes six findings (OBS-003, OBS-004, OBS-012, OBS-013,
  OBS-014, OBS-033), the capability authority DA-11 and the program item L1-D1
  to #210. Its §4.3 lists the dispatch sites, five of them on strings in
  production code. Code citations below use ADR-010's `FSL:<path>:<line>`
  form.
- FSpec AD-016 (accepted) fixes the seven-arrow path for one family, function
  application, from source to native replay. It makes CG `negotiate_*` the
  single capability negotiation point, and it makes FSL admission
  language-only. This record applies AD-016's per-arrow contract to every
  family in #210's scope and does not reopen it.
- FSpec FR-290 and AD-010, as amended on agent-ix/filament-specification#133,
  restate the single negotiation point and its four terminal dispositions:
  `supported`, `requires-bound`, `unsupported` (warned) and `invalid-request`.

Sibling tickets own adjacent decisions. This record cites them as "decided in
#NNN" and does not decide them.

| Ticket | Owns |
|---|---|
| #209 | stages, stage edges, the crate and module DAG, and where each hook's code lives (ADR-011) |
| #211 | canonical types, identities, outcomes, refusals, provenance and version representations, and conversions (ADR-013, FSL PR #236; its O-rows are cited as `ADR-013 O-nn`) |
| agent-ix/filament-specification#134 | the capability vocabulary (FR-290's kinds) and its wire spelling; FR-331 there carries the candidate set |
| #229 | FSL's capability specification, aligned to agent-ix/filament-specification#134 (FSL PR #237): the absence policy, how a family declares, a backend advertises and a request selects a capability, and the claim form → kind table (FR-057). #229 consumes §6 and §7.1 of this record for the selection mechanics. |
| #213 | the canonical Rust `Capability` value type and the shared outcome types |
| #185 | the capability registry and routing; it alone implements them |
| #222 | the early boundedness design: finite, bounded and unbounded requests, the "available finite bound" predicate, and which bound representation #213 implements under #211's DA-12 ownership. It feeds #213, #188 and #189. |

This record designs the family contract and the selection mechanism. It consumes
the capability vocabulary from agent-ix/filament-specification#134 (FR-290), the
absence policy and the claim form → kind table (FR-057) from #229, the
`Capability` type and outcome types from #213, the registry from #185 and the
boundedness design from #222.

Item citations use ADR-010's form: `ADR-010 OBS-nnn`, `ADR-010 DA-nn`,
`ADR-010 L1-D1`. Other records cite this record's closed seams as
`ADR-012 S<n>` (§5.1). In this record a bare `S<n>` is always a seam of
§5.1; ADR-011's stage and edge ids are always written `ADR-011 S<n>` and
`ADR-011 E<n>`. Rust names in this record (`FamilyKind`,
`FamilyContract`, `Requirements` and so on) are design names; the
implementing tickets choose the final spelling within the rules stated here.

## Decision

1. FSL semantic families form a closed set, `FamilyKind`, with six members
   (§1). The domain extent of a claim (finite, bounded or unbounded) is data
   every family records, not a seventh family (§1.1).
2. Every family implements one shared contract with six parts: identity,
   provenance, typing context, requirements, structured outcome and stage
   hooks (§2). Everything else is family-owned (§3).
3. A construct whose clauses have independent meaning is a typed node with one
   typed subnode per clause, checked through a staged builder (§4). A central
   `match` is legal only as a dispatch seam whose arms each make one call into
   family code.
4. Adding a variant to a closed enum fails the build at every seam listed in
   §5.1. At the open seam (backend registration), each §5.2 case yields its
   explicit outcome, independent of registration order.
5. Syntax admission, semantic admission, backend capability and runtime
   availability are four separate decisions with four owners (§6). None
   implies another.
6. The #185 registry computes candidate backends from a claim's capability
   kind and, for probabilistic claims, its exact evidence kind. The registry
   is an explicit value, independent of registration
   order and of ambient state. CG `negotiate_*` settles every disposition,
   including `requires-bound` and `unsupported` (§7). Solver absence yields
   the terminal result FSpec defines (ADR-013 QC-9) on the routed backend alone.
7. The contract covers check, package, lower, execute or prove, witness and
   replay (§8), following AD-016's arrows.
8. Strings select semantics only at a listed edge, through one total
   conversion into a closed enum or a typed identity (§9).
9. The six routed findings and DA-11 are decided in §10. L1-D1 is decided in
   §11.
10. §12 gives the bounded change sets for a sum/case form, for a scoped frame
    clause and for a new backend.

## 1. Family catalogue

`FamilyKind` is a closed Rust enum. Each variant names one ownership unit:
the forms it parses, the checked nodes it produces, the diagnostics it emits
and the stage hooks it implements.

| `FamilyKind` | Scope in #210 | Reads checked types of (semantic order) | Design input | Implementation owners |
|---|---|---|---|---|
| `Value` | scalar and composite values, types, expressions, function application | none | none | #214 (function application), #120, #164, #170, #175 |
| `StateModel` | state, model population, lookup, inheritance, dispatch | `Value` | #220 | #120, #121, #164 |
| `SumCase` | sum types and `case` with its exhaustiveness obligation | `Value` | #221 | #187 |
| `TemporalTrace` | temporal and trace semantics, and the control-to-temporal activation map (FR-449, FSpec FR-464 "Activation relation") | `Value`, `StateModel`, `ProtocolClause` | #222 | #188, #189 |
| `ProtocolClause` | protocols, clauses, frames, scoped anchors | `Value`, `StateModel` | #223 | #218 |
| `Relation` | refinement and model-to-implementation relations. Amended by ADR-020 §1: the refinement declaration between two FSL models is a `Relation` declaration with `check` and `requirements` hooks at S3, checked into `CheckedRefinement` (ADR-020 RM-1 to RM-8, AX-1) | `StateModel`, `ProtocolClause` | #223 | #191, #192, #198 |

The "Reads checked types of" column is a semantic ordering, and it is a DAG.
It is carried by types in the layer-3 `check` core, not by module imports.
Families are modules in the ADR-011 §6.1 layer crates, and each family module depends only
on its layer's core and lower layers (ADR-011 §6.1). A checked type that one
family produces and another family reads is defined in the `check` core. The
producing family constructs it; the reading family matches on it. Everything
else a family module defines is private to that module. These types move into
the `check` core:

| Checked type in the `check` core | Produced by | Read by |
|---|---|---|
| checked expression node (today `NodeKind`, `value::expression::ir`, moved by ADR-011 M-5) and checked type node | `Value` | every other family |
| checked model element reference, population extent and dispatch target | `StateModel` | `TemporalTrace`, `ProtocolClause`, `Relation` |
| canonical checked clause kind (S5) | `ProtocolClause` | `TemporalTrace`, `Relation`, the layer-4 `package` emitter |
| checked operation header and checked clause subnodes (frame, scoped anchor, pre- and postcondition) | `ProtocolClause` | `TemporalTrace` (the FR-449 control-to-temporal activation map), `Relation` |

The same rule holds in layer 2 `forms`, layer 4 `package` and layer 5
`value::expression`: a family module depends on its layer's core only.

`SumCase` has no edge to `StateModel`. Variant payload types resolve through
the type environment in `CheckContext`, which lives in the `check` core.
#187's prerequisite on #121 is therefore a sequencing edge, not a family edge.
This record leaves that edge in place because L1-D1 concerns #185 only.

```mermaid
graph BT
  Value[Value]
  StateModel[StateModel] --> Value
  SumCase[SumCase] --> Value
  ProtocolClause[ProtocolClause] --> Value
  ProtocolClause --> StateModel
  TemporalTrace[TemporalTrace] --> Value
  TemporalTrace --> StateModel
  TemporalTrace --> ProtocolClause
  Relation[Relation] --> StateModel
  Relation --> ProtocolClause
```

### 1.1 Domain extent

Finite, bounded and unbounded domains cut across every family. No family owns
them. The extent vocabulary, the bound representation and the "available
finite bound" predicate are decided in #222. The mechanics below are fixed
here, and #212 can check them from this record alone.

- The family records each claim's declared extent, and any authored bound, as
  data in its `Requirements` (§2). This is recording, not a mode decision.
- AD-016's IR `requires-bound` classifies which lowered forms carry an
  unbounded domain. FSL writes the item's extent classification, including
  whether a finite bound is available, into the FR-331 request (ADR-014 §4),
  and IR's form predicate agrees with it, enforced by a conformance test. CG
  `negotiate_*` settles from that classification and the candidate's
  advertised modes (AD-016 arrow 4, ADR-013 O-20).
  Whether a backend advertises a mode beside each kind is
  agent-ix/filament-specification#134's (scope item 3).
- Backends advertise (capability kind, mode) pairs and, for
  `probabilistic-satisfaction`, a nonempty set of evidence kinds. Candidates
  match on capability kind and, for a probabilistic item, only when the
  backend advertises that item's exact evidence kind (§7.2). Other kinds still
  match on capability kind alone. The mode, bounded or unbounded extent, is
  compared in CG `negotiate_*`, after matching. `negotiate_*` settles:
  - When the extent is bounded, or the candidate advertises unbounded mode,
    it settles the form's own disposition.
  - When the extent is unbounded, the candidate advertises only bounded mode
    and a finite bound is available, it settles `requires-bound`.
  - When the extent is unbounded, the candidate advertises only bounded mode
    and no finite bound is available, it settles `unsupported`, warned.
  - `supported` for a bounded-only backend requires a bounded extent.
- A bounded extent is within both modes. An unbounded extent is within
  unbounded mode only.
- Each requested item has exactly one capability kind and, for
  `probabilistic-satisfaction`, one evidence kind (FR-057, FR-290), so
  `negotiate_*` applies these rules once, to that kind, evidence and extent.
- An unbounded claim keeps its extent. A `requires-bound` item runs only after
  the caller supplies a bound, which makes a new bounded request with its own
  identity (AD-016 arrow 5).
- A bounded result reports the bound it held over. The report travels from IR
  `KaniOutcome` to the FR-331 accounting record and reaches it intact.

#212 scenario 5 needs one input from #222: the "available finite bound"
predicate. ADR-014 §4 defines it: a finite bound is available exactly when
every unbounded domain of the item is boundable, and the O-20 request writer
computes it.

## 2. Shared family contract

The shared contract is the minimum every family implements. It has six parts.

| Part | Contract | Representation owner |
|---|---|---|
| Identity | Every checked node carries a stable identity, minted by FSL at check time. It is content-addressed over the ADR-013 O-04 preimage, whose owner subject is the declaring source's `SourceOwner` or definition's `DefinitionOwner` (`{authority, identity}`), or for a model-owned node the domain package's identity plus the IR node identity, with no version (FSpec FR-322-AC-28); a builtin or anonymous type node has no owner and shares one id across packages. It is therefore independent of counters, display strings and collection positions. Nodes identical in structure, qualified name and owner share one id. Each source occurrence is keyed by (node id, role, ordinal) (ADR-013 O-07). | ADR-013 O-04 (DA-02) and O-07; package identity O-02 |
| Provenance | Every checked node occurrence maps to its source span through a source map keyed by its occurrence key. FSL is the only minter (AD-016 arrow 1). | ADR-013 O-12 (DA-13) |
| Typing context | A family's `check` receives `&mut CheckContext`. Resolved declarations, the type environment and limits are read-only through it. The S3 stage-local `work_units` counter, diagnostic sink and scope stack are the only mutable parts. Nothing is read from global or thread-local state. | contents: this record; placement: the FSL `check` core (ADR-011, #209) |
| Requirements | A pure function of a checked item, `requirements()`, returns one claim per claim site the item carries: a clause, or a scalar operation application in a `Value` function body (FR-062 "Requirement records of a value function"). Each claim holds its site, its one capability kind (FR-057, FR-290), its evidence kind when it is `probabilistic-satisfaction`, and its extent, classified by `check` with each domain keyed by the binder that carries it. A probabilistic claim names exactly one of `statistical` or `exact`; other claim kinds carry no evidence kind. A claim form whose FR-057 kind is none yields no claim and requests no backend (§7.2). After lowering, S3 keys each claim by its site's occurrence key, renames each binder to its parameter node, and derives the record's `Requirements`: the kind, any evidence kind, the extent and any authored bound (§13.5). | kinds and evidence kinds from agent-ix/filament-specification#134 (FR-290); each family records the Requirements of its own claim forms, by the claim form → kind table of FR-057 (FSL PR #237); Rust type in #213; extent and bound decided in #222 |
| Structured outcome | A family `check` returns the checked node or a refusal with a family-typed cause. A family `check` that reaches a stage limit, including its S3 `work_units` counter, returns `StageFailure::Limit(LimitExceeded)` (ADR-013 T-4); `Incomplete` is an S6a outcome only. Each cause maps to a stable catalog code through one exhaustive `catalog_code()`. | ADR-013 O-16 (outcomes) and O-17 (refusals): each family has its own `Cause` enum with `catalog_code()`; the shared part is `RefusalRecord` in F `diagnostic` (O-17); the kernel `Refusal` carries kernel causes only |
| Stage hooks | The family implements a hook for each stage in §8 that it takes part in: `check` and `requirements` at S3, and `evaluate` at S6a for every family whose declarations S6a calls or selects (`Value` and `ProtocolClause` today), and never for `Relation` or `StateModel` (ADR-016 FP-3). `SumCase` has none either, because its `case` and construction nodes evaluate inside the enclosing declaration's evaluation (§16.6). Every hook takes checked input; none takes CST, tokens or display strings. S4 has no family hook ("Packaging" below). | this record |

Design-level shape of the contract:

```text
trait FamilyContract {
    const KIND: FamilyKind;
    type Form;              // parsed semantic form: typed subnodes (§4)
    type Checked;           // checked payload with identity and provenance
    type Cause: CatalogCoded;
    fn check(form: Self::Form, cx: &mut CheckContext)
        -> CheckOutcome<Self::Checked, Self::Cause>;
        // CheckOutcome<T, C> = Result<Staged<T>, StageFailure<C>> (ADR-013 T-4):
        // checked | refused | limit | fault
    type Claim;             // one claim: its ClaimSite, kind and extent
    fn requirements(checked: &Self::Checked) -> Vec<Self::Claim>;
        // one per claim. ClaimSite: FR-062 "Requirement records of a value
        // function" (location, result bound, path condition). Extents are
        // classified in `check`, under its stage limits, with each domain
        // keyed by the binder that carries it: parameter node ids exist only
        // once lowering has keyed the nodes. S3 then keys each claim by the
        // occurrence recorded at its site's own location and renames each
        // binder to its parameter node, giving the record's `Requirements`
        // (§13.5).
}

trait ReferenceEvaluation: FamilyContract {
    type Observed;          // kernel value, state observation or trace verdict
    fn evaluate(checked: &Self::Checked, env: &mut EvalEnv,
                bounds: &mut EvaluationBounds, cancel: &Cancel)
        -> Result<EvalOutcome<Self::Observed>, InternalFault>;
        // EvalOutcome<T> { Kernel(Outcome<T>), Family(FamilyResult) }:
        // Family is a family-owned evaluation-time refusal or undefined
        // result; Err is an S6a invariant break (ADR-013 O-16, T-4)
}
```

Both traits are static contracts, implemented once per family and dispatched
through closed enums (§5). Each family is reached through a `match` on a closed
enum, so the set of families is fixed at compile time.

`ReferenceEvaluation` is implemented by every family whose declarations S6a
calls or selects. It is not implemented by `Relation`, whose gates run over
compiled corpora; by `StateModel`, whose model forms are always nested in
another family's body and evaluate inside that family's `evaluate` hook
through `value::model_query` (ADR-016 FP-3); or by `SumCase`, whose `case`
and construction nodes evaluate inside the enclosing declaration's
evaluation (§16.6). The S1 evaluation seam (ADR-011 S6a)
dispatches over the families that implement `ReferenceEvaluation`: its input
type has no `Relation` variant, so it has no `Relation` arm. The seam's
outcome is an FSL layer-3 `check`-core type,
`FamilyOutcome { Evaluated(kernel::Outcome), FamilyEvaluated(FamilyResult) }`,
because the kernel `Refusal` carries only kernel causes; the seam returns it
inside the layer-5 `Evaluation`, beside the evaluation's location and loss
records (ADR-011 §2.3). `FamilyResult { Refused, Undefined }` carries a family-owned evaluation-time cause that the `evaluate`
hook returns: the family owns the cause type and implements F `diagnostic`'s
`CatalogCoded` or `UndefinedCoded` for it, so a new family cause needs no
`check`-core edit (ADR-013 O-16, O-17). The seam passes each hook result
through unchanged: `EvalOutcome::Kernel(o)` as `FamilyOutcome::Evaluated(o)`,
`EvalOutcome::Family(r)` as `FamilyOutcome::FamilyEvaluated(r)`, and
`Err(fault)` as `Err(fault)`. `EvalOutcome` is a `check`-core type because
it is the hook's return type and the `check` core defines the hook.

The rule for a family that sits out a stage depends on the stage. At an
evaluation stage, the family is absent from the stage's input type, so no arm
and no refusal exists for it, by the rule for contract parts with no
construction below: a contract part that nothing can legitimately construct
is left out, not stubbed. Nothing produces an S6a evaluation of a `Relation` declaration:
the abstraction relation has no FR-057 capability kind (§7.2), so no
counterexample of it exists, and the refinement gates are test gates whose
cases reach S6a as clause runs (ADR-017 RF-1), not as a `Relation` declaration
(owner ruling on FR-090-OQ-2, ADR-013 O-16). At a lowering or proof stage, the family has an explicit arm that
returns `unsupported` with a catalog code (§5.1).

**Packaging.** A family's packaging is its `check` lowering. `check` lowers
each checked item to the nodes of the checked semantic graph and mints their
keys at E3 (FR-093, ADR-011 FB-13). The layer-4 v2 emitter
(`fsl_package::emit_checked`) writes every family's nodes: it matches the
node tag with one arm per tag and no `_` arm, so a new node tag with no v2
arm fails to compile (ADR-013 C-03), and a node whose (tag, form) IR's v2
vocabulary does not decode is omitted with `UnsupportedForm`, its
dependents with it. It builds no body term and mints no key
(FR-093-CON-2). `FamilyContract` has no `package` part.

The emitter is all-or-nothing over the nodes a node names. It writes a node
only when it writes every node that node names: its `dependencies`, its
`semantic_type` and its body's type annotations. When it omits a node, it
omits every node that names it, transitively, so the bytes never hold a
declaration node without a node its body names. An emission that fails
after it has read some nodes returns its refusal and no bytes (FR-062
"Packaging is all-or-nothing").

Decided under QSL-242, for these reasons:

- Nothing family-specific is left at S4. What a family's checked item
  becomes in the package is fixed by its S3 lowering, and FR-093-CON-2
  forbids the `package` crate from building a term or a key. A per-family
  S4 hook would have no decision of its own to make.
- `FamilyContract` is in the layer-3 `check` core. A method that writes v2
  nodes would name layer-4 and `filament-contract-model` types from layer 3,
  which ADR-011 §6.1 forbids ("`check` never imports
  `filament-contract-model`"). `ReferenceEvaluation` sits in layer 5 as a
  subtrait because evaluation is family-specific behaviour; packaging is
  not, so the same placement has nothing to hold.
- The closed-seam guarantee the hook was meant to give already holds at the
  emitter: its node-tag `match` and IR's (tag, form) decode are
  exhaustive, so a new family's nodes fail to compile, or are omitted with
  `UnsupportedForm` and their dependents with them, until they have an arm.
- The one `package` hook ever implemented (#214, deleted in PR #262 review,
  F1/F2) had no consumer: its caller discarded its output and built the
  bytes another way.

**Contract parts with no construction.** A family implements a contract
part only where that part has a real construction site in the family. A part
that nothing can legitimately construct is left out, not stubbed: no
uninhabited type, no method that returns `None` unconditionally, and no
variant that no caller builds. The parts above therefore hold for every
family as follows.

- `Cause`: every family's `check` refuses with `StageFailure::Refused` of its
  own `Cause`, which implements `CatalogCoded`. A family whose refusals are
  the shared checking refusals takes `SemanticCheckRefusal` as its `Cause`, and adds
  its own enum, with its seam-probe entry (§5.3), when it has a refusal
  `SemanticCheckRefusal` does not name.
- `requirements()`: every family implements it, and a family whose claim
  forms carry no FR-057 kind returns no claim (§7.2). Its value is read from
  the extents `check` classified, so the method stays pure and total.
- `StageFailure` holds `Limit`, `Refused`, `Cancelled` (ADR-029 LC-3) and
  `Fault`. `Fault` carries an `InternalFault` (FR-275) only from a check
  whose failure is possible: never from a pure function compared with its
  own output.
- There is no `package` part ("Packaging" above) and no stage-participation
  table. A family's participation in a stage is the hooks it implements and
  the stage input types it appears in, and both are checked by the compiler.
- An `evaluate` hook uses the caller's finite owner-specific value, storage
  and discrete visit bounds, finite deadline and direct cancellation handle.
  Reaching a bound or stop returns the kernel `Outcome`'s typed incomplete
  result inside `EvalOutcome::Kernel`. The separate S3 `work_units` counter
  produces `StageFailure::Limit` and never an incomplete result (FR-062-AC-5).
- A family's `check` makes the family's admission decision: the typing,
  definedness and termination verdict of its forms, beside its identity and
  provenance. The S3 typer reaches a migrated form only through a thin
  dispatch seam (§4.3) and holds no second checker for it (FR-065-CON-2).

## 3. Family-owned responsibilities

Each family owns the following. The shared layer owns none of it.

| Responsibility | Family-owned contract |
|---|---|
| Parsing structure | The family owns its grammar productions and the typed `Form` they produce. The parser composes families through one closed entry table keyed by a closed leading-token kind enum. Each entry calls one family production function. The leading-token kind alone selects the production. |
| Validation | Clause-level checks and cross-clause constraints, run through the family's builder (§4). |
| Normalization | Any canonical form the family needs, such as sorted variant sets or resolved frame targets. It runs inside the family's `check`, before identity is minted, so identity is taken over the normalized form. |
| Evaluation and lowering | The `evaluate` hook, the checked-package emission arm, and the family's arms in downstream IR, RT and CG seams (§8). |
| Diagnostics | A family `Cause` enum. Every variant has a catalog code in the FSpec diagnostic catalog; the catalog version follows ADR-013 O-17 and O-23 (OBS-023). |
| Tests | Clause-level unit tests, builder ordering tests, the seam probe (§5.3), wire totality tests, and one backend-absence corpus case per capability kind and required evidence kind the family's claim forms request (§7). |

The per-family assignment:

| Family | Parsing forms | Validation and normalization | Evaluation and lowering | Distinct diagnostics |
|---|---|---|---|---|
| `Value` | literals, name reads (a parameter or `let` binding), operators, `let`, `if`, calls, records, collections, function declarations | typing, coercion, `Int[..]` range obligations, termination (`Value`'s whole-package `check::termination` pass over the call graph's recursive components; §14.1, FR-065-AC-4 row) | `value::expression` evaluator; v2 value and expression nodes; IR `Operator`; RT exact ops; CG oracle arm | ill-typed, operator-ineligible, range, termination |
| `StateModel` | model declarations, populations, lookups, inheritance, dispatched calls | population extent, redefinition conflicts, dispatch preconditions, query-only restriction | model normalize; population evaluation through `value::model_query`, called from the enclosing family's `evaluate` hook (no `evaluate` hook of its own, ADR-016 FP-3); v2 `model` and `relation` nodes | missing-name, redefinition, dispatch-ineligible |
| `SumCase` | `union` declarations, union construction, `case` with arms (§16.2) | arm resolution per arm; exhaustiveness as its own obligation (FR-146) | `case` evaluation inside the enclosing declaration's evaluation; v2 union and case nodes (§16.4) | `undefined_expression`/`unproved-exhaustiveness`, with obligation `duplicate-arm`, `unknown-member`, `arm-arity` or `missing-arm`. An unreachable arm is a `duplicate-arm`. Construction and scrutinee errors are `ill_typed`/`type-mismatch` (§16.5). |
| `TemporalTrace` | temporal formulas, intervals, clock roles, profiles; the control-to-temporal mapping over checked protocol operations; amended by ADR-023, `hyper` clauses over model behaviours and `relation` clauses over model executions | interval and window typing, profile facet admission; amended by ADR-023, trace-variable binding to model aliases, indexed atoms, step labels and the `match` split, per-variable fairness, hyperproperty form classification (ADR-023 HS-1 to HS-8, §3) | temporal evaluation over a trace; v2 temporal nodes | unbounded without facet, clock role, interval |
| `ProtocolClause` | protocols, operation clauses, frames, scoped anchors | clause ordering, frame target eligibility (FR-340), anchor scoping | protocol and state evaluation; v2 `state`/`frame` and clause nodes | frame target, anchor scope, clause order |
| `Relation` | refinement relations, abstraction relations from model elements to implementation state | binding refusals (ADR-017 AR-3) and the per-item unbound-element refusal at export (ADR-017 AR-4); no totality check | corpus-differential gates (`xtask`, no family hook); abstraction relation export in the checked package; no native `evaluate`: ADR-011 S6a's input type has no `Relation` variant (§2). The refinement gates (#191, #192) are test gates that emit no claim (ADR-017 RF-1); FR-290 (FSpec PR #135) keeps `refinement` for refinement between protocols | unbound element, refinement violation |

## 4. Typed subnodes and staged builders

### 4.1 Rule

A construct whose clauses have independently meaningful semantics is parsed
into a typed node with one typed subnode per clause. It is checked by a staged
builder. No routine consumes and validates the construct's complete grammar in
one pass.

A clause has independent meaning when it has its own refusal causes, or its
own identity, or when a backend can accept or refuse it separately.
Preconditions, postconditions, frames, anchors, `case` arms, temporal
intervals and refinement premises all meet this test.

### 4.2 Builder shape

The builder is a runtime state machine over the construct's clause order. Its
one step function is `accept(state, clause) -> (state, ClauseResult)`. It
matches on the pair (current state, clause kind) with an explicit arm for
every pair and no `_` arm.

- An admitted pair checks exactly that clause with the clause's own function,
  and moves to the next state.
- A pair that is out of order returns a typed clause-order refusal and leaves
  the state unchanged.
- A clause that is in order but fails its own check returns its refusals and
  still advances the state, so the sibling clauses after it are checked.

`finish(state)` checks only the constraints that span clauses. It runs each
cross-clause check only when every clause that check reads was checked
successfully. A construct with any refusal emits no checked node (AD-016
arrow 1, "Rejected item → substitute? No").

The diagram shows an operation builder. It is illustrative.
The admitted clause sequences are the grammar's (FSpec FR-340 and the
operation clause grammar). Every state reached after `Header` may finish.

```mermaid
stateDiagram-v2
  [*] --> Header: begin
  Header --> Anchored: scoped anchor
  Anchored --> Anchored: scoped anchor
  Header --> Framed: frame clause
  Anchored --> Framed: frame clause
  Header --> Pre: precondition
  Anchored --> Pre: precondition
  Framed --> Pre: precondition
  Pre --> Pre: precondition
  Header --> Post: postcondition
  Anchored --> Post: postcondition
  Framed --> Post: postcondition
  Pre --> Post: postcondition
  Post --> Post: postcondition
  Header --> [*]: finish
  Anchored --> [*]: finish
  Framed --> [*]: finish
  Pre --> [*]: finish
  Post --> [*]: finish
```

Builder rules:

- Clause order is encoded in the state machine. No sequencer inspects the
  clause list afterwards.
- Each clause check is a free function over that clause's `Form` and the
  context. A unit test drives it without building the enclosing construct.
- Diagnostics are ordered by builder state, then by source position within a
  state. The order is a property of the builder, so it can be tested.

**Extension forms (amended for FR-354).** A selected extension's declaration
forms are checked by one schema-driven builder, written once. Its states are
the clause positions of the form's production, read from the extension's
typed-node schema, and its step function `accept(state, clause)` matches on
the closed pair (position present or absent, clause present or absent) with
an explicit arm for each and no `_` arm. Each clause checks against the type
or node kind the schema names through the core's own checkers. The same
order, refusal and `finish` rules apply. The builder adds no Rust type per
extension.

### 4.3 Dispatch seams are thin

A central `match` over a closed form enum is a dispatch seam. It is legal
when every arm makes exactly one call into the owning family and holds no
semantic logic of its own.

Building an arm's argument, wrapping its result in the seam's enum variant and
propagating an error with `?` are not semantic logic. A branch, a lookup or a
check in the arm is.

The observed `infer_form` (`FSL:src/value/expression/check.rs:683-966`, about
280 lines) is a seam that also holds semantic logic, for both `Value` and
`StateModel` forms. #214 makes the function-application arms thin. The
remaining `Value` arms move with #120, #164, #170 and #175. The `StateModel`
arms (model lookup, population and dispatched call) move with #120, #121 and
#164 under #220's mapping (§14). Of the arms at `check.rs:761-784`, `Present`
and `Value` are option operations and stay in `Value`; `Deref` reads a model
element reference and moves with the `StateModel` arms; `Pre` is legal only in
an operation postcondition and moves to `ProtocolClause` with #218.

The one `Expression` enum (S2) is defined in the `forms` core. Each variant's
owning family is the family whose hook its arm calls, and that family adds and
removes the variant.

## 5. Exhaustive extension behaviour

### 5.1 Closed seams (compile-time failure)

Adding a variant to any of the following enums fails the build at every
listed seam.

| # | Closed enum | Seams that must fail to compile | Owner |
|---|---|---|---|
| S1 | `FamilyKind` | every `match` on `FamilyKind`: the `catalog_code()` family prefix. Which hook a family has at a stage is the set of hooks it implements and the stage input types it appears in, so no table states it (§2). The ADR-011 S6a seam dispatches over the S6a family kind, a closed enum beside `ReferenceEvaluation` in layer-5 `value::expression` (ADR-011 §6.2 `family` row) with one variant per family that implements `ReferenceEvaluation`, matched with one arm per variant and no `_` arm, so `Relation` and `StateModel` have no evaluation arm (§2, FR-090-AC-4, ADR-016 FP-3). The calls into a family's `check`, `requirements` and `evaluate` are S2 and S3 arms, grouped by family. | FSL (#214) |
| S2 | parsed form enum (for expressions, the one `Expression` enum) and the leading-token kind enum. Every selected extension's declaration forms are one `Extension` variant of each, carrying the extension's definition identity, the production and its clauses (amended for FR-354). | parser entry table; check seam | FSL, owning family |
| S3 | checked node enum (today `NodeKind`). Every admitted extension form is one `Extension` variant carrying the extension's definition identity, its schema node kind and its typed subnodes, built by §4.2's schema-driven builder (amended for FR-354). | evaluator, v2 emitter, requirement derivation | FSL, owning family |
| S4 | family `Cause` enums | `catalog_code()` | owning family |
| S5 | clause kind. Canonical: the FSL checked clause kind in the layer-3 `check` core, where ADR-011 M-5 moves `value::expression::check` (ADR-013 O-10, as ruled by the coordinator). The layer-4 `package` emitter converts it to v2 and depends downward. The v2, IR and CG conversions are total; IR → RT is total with refusal. | FSL → IR conversion, IR → RT observation conversion, IR → CG obligation kind (AD-016 scenario 2) | FSL, IR, RT, CG |
| S6 | IR checked-node tag and semantic-form enums, decoded at v2 intake | IR `lower` arm; CG `negotiate_*` arm; CG harness arm; RT op selection. No vocabulary is re-derived from a wire string after intake. | IR (agent-ix/filament-contract-ir#141), CG, RT |
| S7 | capability kind enum and probabilistic evidence-kind labels (agent-ix/filament-specification#134 vocabulary, #213 type) | requirement derivation per family; registry advertisement and evidence-kind check; CG `negotiate_*` capability arm | FSL (#213, #185), CG |
| S8 | IR `KaniOutcomeKind` and any later backend outcome enum | outcome → FR-331 result map (AD-016 arrow 6) | IR |
| S9 | CG backend kind enum (closed) | CG `negotiate_*` backend arm; CG artifact generation arm. Every capability is settled inside a `negotiate_*` arm over this enum; a new backend kind is a compile error until it has an arm. | CG (agent-ix/filament-contract-codegen#86) |

These rules make the failure certain:

- No `match` at a listed seam has a `_` or catch-all arm. Seam modules deny
  `clippy::wildcard_enum_match_arm` and
  `clippy::match_wildcard_for_single_variants`, and the lint gate runs them.
- The `Extension` variants of S2 and S3 are ordinary variants. Every seam
  matches them with one explicit arm; adding an extension adds catalog data,
  never a variant, so no seam changes. A seam that cannot run an extension
  node settles it `unsupported` with a catalog code in that arm.
- No S1–S9 enum is `#[non_exhaustive]`. A cross-crate match on a
  `#[non_exhaustive]` enum must have a `_` arm, which would defeat the seam.
- S9 is a settlement point by construction, not by coincidence. Today CG has one
  concrete function, `negotiate_kani_obligations`
  (`CG:src/kani_obligations.rs:454` at CG `origin/main` on 2026-09-19).
  agent-ix/filament-contract-codegen#86 makes settlement a `negotiate_*` arm over
  the closed S9 enum, with a test that fails when any capability is settled
  outside such an arm.
- S6 has one rule past intake: no vocabulary is re-derived from a wire string.
  Intake already decodes most tags once. The defect is the `as_str()` sites in
  IR `src/kani/` after intake (27 measured), which
  agent-ix/filament-contract-ir#141 removes.
- A downstream arm that cannot yet lower or prove a new variant is still an
  explicit arm. It returns `unsupported` with a catalog code, as AD-016 does
  for frames today. That arm is written by hand.

### 5.2 Open seam (explicit registry failure)

The set of registered backends is open at run time. Backends register with the
#185 registry, which fails explicitly in these cases, each with the outcome in
the table, independent of registration order.

| Case | Behaviour |
|---|---|
| Two registrations with the same `BackendId` | every second registration of one identity, equal complete descriptors included, refuses the identity once with `invalid_capability`/`duplicate-backend`, and the identity is unregistered (FR-075-AC-4, AC-7; FSpec FR-290-AC-10) |
| A registration advertising a capability kind outside the agent-ix/filament-specification#134 vocabulary | handled by the unknown-kind rule of #229's specification, aligned to agent-ix/filament-specification#134; this record adds nothing |
| A request naming a `BackendId` that is not registered | `negotiate_*` settles `invalid-request`, naming the unknown identity. A CLI argument naming it is refused at the CLI edge with the same identity named (§9), so no request is formed. |
| A requirement whose capability kind no registrant advertises, or whose probabilistic evidence kind no matching registrant advertises | empty candidate set; `negotiate_*` settles `unsupported`, warned (§7.3) |
| More than one registrant matches the item's capability and (for probabilistic items) exact evidence kind, and the request names none | `negotiate_*` settles `invalid-request`, naming every candidate (§7.2) |

### 5.3 Evidence

- **Seam probe.** Each S1–S4 enum has a probe variant behind the cargo feature
  `seam-probe`, which only the probe build enables. An `xtask seam-probe` builds
  each affected crate with the feature and asserts that the set of rustc E0004
  locations equals a checked-in list of seam functions, no more and no fewer. It
  runs in the full gate. #214 builds it for S1–S4. Every S1–S4 enum and every
  match site over it is in an ADR-011 §6.1 layer crate (§1). The probe builds
  each crate that defines or matches an S1–S4 enum, and the union of their
  E0004 locations is compared with the list. The seams that cross repositories are probed where their enums are
  defined: S5 in FSL, IR, RT and CG with #218; S6 by
  agent-ix/filament-contract-ir#141; S7 by #185 for the registry arm and by
  agent-ix/filament-contract-codegen#86 for the CG arm; S8 in IR with each backend
  outcome enum; S9 by agent-ix/filament-contract-codegen#86.
- **Mapping mutants.** AD-016's `cargo mutants` requirement covers the
  conversions at S1 and S4 (`catalog_code()`) and S5–S9, which are ADR-013
  C-05, C-06, C-09, C-15 and C-20. A surviving `cargo mutants` mutant in any
  of these mappings fails the gate. No mutant is allow-listed.
- **Registry.** Under #185:
  - a property-based test that registries built from any permutation of the
    same descriptors are equal and give identical candidate sets;
  - a `cargo-deny` ban on `inventory`, `linkme` and `ctor`, and a lint gate
    that finds no `static`, `OnceLock` or `thread_local!` in the registry
    module;
  - one unit test per §5.2 row.
- **Dispositions end to end.** The #185 and #217 end-to-end disposition
  test runs in CG over the candidate-set wire and the v2 bytes as data, at
  the FSL revision CG depends on, and never calls `route`. It runs the #185 exit
  corpus, including the backend-absence case of §3, and asserts §7.3:
  `unsupported` with its warning, no artifact, and one accounting record per
  `request_index`. FSL tests only `route`'s candidate-set output.

## 6. Four admissions

| Decision | Question | Owner and stage | Input → output | Failure | Does not imply |
|---|---|---|---|---|---|
| Syntax admission | Is this text a well-formed form of an admitted edition? | FSL parser; family productions | source → family `Form` | parse diagnostic; no form | that the form type-checks |
| Semantic admission | Is this form meaningful in the language? | FSL checker; family `check` | `Form` + `CheckContext` → checked node + `Requirements` | family refusal with catalog code, or `StageFailure::Limit(LimitExceeded)`; no checked node | that any backend supports it |
| Backend capability | Which registered backends advertise the item's capability kind and, for probabilistic items, its exact evidence kind, and what is settled for the item? | candidates: the #185 registry, in the FSL `route` module (layer R), after ADR-011 S4 and before ADR-011 E7. Disposition: CG `negotiate_*` only (AD-016 arrow 4) | `Requirements` + registry → candidate set; candidate set + IR form → disposition | `unsupported` (warned), `requires-bound` or `invalid-request`, each settled by `negotiate_*` | that the backend's tool is installed |
| Runtime availability | Is the selected backend's tool present? | the executing adapter, after negotiation and before the run (CG for Kani) | backend descriptor (its FR-331 provider manifest) → tool present, or absence cause | solver-absence outcome (§7.4) | anything about language meaning |

Consequences of the separation:

- The checker's inputs exclude the registry. A checked package is the same bytes
  whatever backends are registered. This is AD-016's rule that FSL admission
  is language-only and negotiates nothing.
- The checker records `Requirements` as data, in per-item requirement
  records (ADR-011 §2.2 E3). Recording a requirement grants nothing. The v2
  `capability_report` is FR-322's feature-level report, not these records.
- Registration records descriptors only; tool probing happens at run time
  (§7.4). One registry value gives the same candidates on machines with and
  without the tool.

## 7. Capability-based backend selection

### 7.1 Parties

| Party | Declares | Owner |
|---|---|---|
| Family | `Requirements` of each checked node (§2) | each family |
| Backend | `BackendDescriptor { id: BackendId, advertises: set of (capability kind, mode), evidence_kinds: set of evidence-kind labels }`. `evidence_kinds` is required and nonempty when `probabilistic-satisfaction` is advertised; it is not required for other kinds. `BackendId` is a typed identity. | the backend's repository; registered in #185 |
| Registry | a value built from descriptors, read by FSL `route` (ADR-011 layer R): `route` computes each item's candidate set before E7 and, after negotiation, returns the `BackendId` of each item settled `supported` | #185 |
| Negotiator | the one per-item disposition, over the candidate set | CG `negotiate_*` arms over the closed backend kind S9 (AD-016; FSpec FR-290 and AD-010 as amended by PR #133; agent-ix/filament-contract-codegen#86) |

`BackendDescriptor`, the candidate set and `Capability` cross repository
boundaries as FSpec data, not through a shared Rust crate (ADR-013 T-7). A
backend's descriptor is its FR-331 provider manifest, which FSL `route`
converts into its `BackendDescriptor`. On the wire, a `BackendId` is the
`backend` member, the backend identity alone (ADR-013 O-19). A candidate set
is one list of `backend` members per `request_index`, sorted by identity.

The registry is an ordinary value, for example a `BTreeMap` keyed by
`BackendId`. The orchestrating driver (ADR-011 T-13, #248) builds it and passes
it as an argument. It lives in the driver's call frame and reaches every
consumer as an argument (§5.3 holds the gates). Two registries built from the
same descriptors in any order are equal and select identically.

The candidate step runs in the FSL `route` module (layer R), after ADR-011
S4 and before ADR-011 E7. The routing step runs in `route` after E7: it reads
the FR-331 dispositions as wire and returns the `BackendId` of each item
settled `supported`. The orchestrating driver is a separate crate downstream
of CG (ADR-011 T-13, implemented by #248; #225 accepts its design). It calls
FSL for the checked package and the `route` candidate sets, calls CG with
both, then passes each `BackendId` that `route` returns to CG generation. CG
settles every disposition. No FSL library module depends on or calls CG
(ADR-011).

### 7.2 Selection and negotiation

For each requested item the steps run once, in this order, before any backend
runs:

1. **Candidates.** FSL `route` writes one requested item per requirement
   record of the checked package (§13.5), in record key order, and computes
   each item's candidate set from its `Requirements`, matching on capability
   kind and, for `probabilistic-satisfaction`, the exact evidence kind
   (FR-075 "Requested items from a package's requirement records"). A backend
   matches when it advertises the item's kind and, for a probabilistic item,
   its exact evidence kind (FR-057, FR-290). Other capability kinds match on
   kind alone. The mode is compared in step 3:
   - If the request names a registered `BackendId`, the set is that backend
     when it advertises the item's kind and (for a probabilistic item) exact
     evidence kind, and empty otherwise.
   - If the request names an unregistered `BackendId`, the set is marked
     unknown-backend.
   - If the request names none, the set is every registrant that advertises
     the item's kind and (for a probabilistic item) exact evidence kind.
   - If a probabilistic item has no evidence kind or names a value other than
     `statistical` or `exact`, the candidate set is empty and the evidence
     value is preserved for `negotiate_*` to refuse as
     `absent-evidence-kind` or `unknown-evidence-kind` (FR-290).
   - An item needs a kind to have candidates. A claim form whose FR-057 kind
     is none requests no backend and gets no candidates: the `case`
     exhaustiveness obligation, discharged at language admission, and the
     abstraction relation. Every item that requests a backend reaches
     `negotiate_*` exactly once.
2. **Target-neutral IR.** IR lowers the checked item (AD-016 arrows 2 and 3).
3. **Negotiation.** CG `negotiate_*` receives the IR form, the item's extent
   and the candidate set, and settles exactly one disposition.
4. **Routing.** After negotiation, FSL `route` reads the FR-331
   dispositions as wire and returns the `BackendId` of each item settled
   `supported`. The driver passes it to CG's backend-specific generation,
   which follows target-neutral IR (AD-016 arrows 4 and 5). Each step has one
   owner: `route` computes candidates and returns the routed `BackendId`s,
   and CG `negotiate_*` settles.

| Candidate set | Disposition settled by `negotiate_*` |
|---|---|
| unknown-backend | `invalid-request`, naming the unknown `BackendId` |
| empty | `unsupported`, warned, naming the item's unmet capability kind, its required evidence kind when probabilistic, and any backend the request named (backend absence, §7.3) |
| more than one, request names none | `invalid-request`, naming every candidate; the caller resolves it by naming a backend |
| exactly one | the CG `negotiate_*` arm for that backend's kind (seam S9), over the IR form and the extent rules of §1.1: `supported`, `requires-bound`, `unsupported` (warned) or `invalid-request` |

Every settlement is an arm of CG `negotiate_*`, whichever repository
implements the backend. A backend outside CG (for example the filament-analyze
implication backend, or a temporal backend for #188) contributes a descriptor,
a CG `negotiate_*` arm, and its own generation and runner. CG maps the
descriptor's `BackendId` to its closed backend kind through one total
conversion. Before any negotiation, the orchestrating driver passes every
registered `BackendId` through that conversion once. When any has no CG kind,
it refuses the run with `invalid_capability`/`unknown-backend`, naming each
unconverted `BackendId` in bytewise order. That refusal is command-level, and
#225 renders it. FR-290's per-item `invalid-request` row stays as CG's guard
for requests formed outside the driver.

Selection computes candidates, and `negotiate_*` settles. The candidate set is
a function of the requirements and the registry's contents alone. A routed
item is not re-routed later.

The candidate set reaches CG as a typed argument of the negotiation request. Its
wire form is a field of the FSpec FR-331 negotiation request, and FSpec owns
that field (agent-ix/filament-specification#134 scope item 4).

### 7.3 Backend absence

Backend absence (FR-290, FR-057) is an item whose candidate set is empty. At
admission, capability absence is a different thing: the `absent-kind` refusal.

- `negotiate_*` settles it `unsupported` with a warning naming the item's unmet
  capability kind (FR-290 kinds as widened by agent-ix/filament-specification#134),
  its required evidence kind when probabilistic, and any backend the request
  named, per FR-057 and FSpec FR-290-AC-4. The
  outcome constructor comes from #213 and the catalog code from #229.
- No backend is invoked, and no artifact is emitted for the item at any later
  stage.
- The outcome is a terminal `unsupported` disposition of the request. The
  language form stays admitted.
- The accounting record joins it on `request_index`, like every other
  disposition. AD-016's completeness test on zero or two records applies.

### 7.4 Solver absence

Solver absence is a property of an item already settled `supported` and
routed.

- The adapter that would run the tool probes it after routing and before the
  run, and nowhere earlier. The probe checks that the tool is present.
- A missing tool is a typed absence cause. One exhaustive
  function maps it to the FR-331 result that FSpec owns (ADR-013 QC-9, filed
  as TK-06); #229 cites that result. IR `KaniOutcomeKind::Unavailable` is the
  observed carrier for Kani.
- The result names the backend, the tool and the claim.
- The result is terminal for the item on the routed backend, in the mode
  negotiation settled.
- Evidence: a fault-injection test runs with the tool missing from `PATH`.
  It asserts that the QC-9 result names the backend, the tool and the
  claim, that no other candidate runs, and
  that no probe runs before routing. It replaces the `expect` panic in IT-010
  (ADR-010 §2.1) and belongs to agent-ix/filament-contract-codegen#86 (§14.1).
- A failure after the tool starts (crash, timeout, malformed output) is a
  backend outcome. It maps through S8 to its FR-331 result, and §7.4 covers
  only the probe before the run.

## 8. Stage coverage

The contract spans six stages. The arrow numbers are AD-016's.

| Stage | AD-016 arrow | Family hook | Owner | Closed seams | Backend absence or unsupported form |
|---|---|---|---|---|---|
| Check | 1 | `check`, `requirements` | FSL family | S1–S4, S7 | not consulted; requirements recorded as data |
| Package | 2 | none: the family's `check` lowering (FR-093) is what the v2 emitter writes, through one arm per node tag, all-or-nothing over the nodes a node names (§2 "Packaging") | FSL layer-4 `package`; wire in FSpec | S3 | per-item requirement records carried in the in-process `CheckedPackage`, not dropped; the v2 `capability_report` is FR-322's feature-level report |
| Lower | 2, 3 | IR `lower` arm per (tag, form); RT op selection | IR, RT | S5, S6 | explicit `unsupported` arm with catalog code |
| Execute or prove | 4, 5 | candidates and routing (#185, §7.2); CG `negotiate_*` and harness arm per IR form and backend kind; `evaluate` for native execution | #185, CG, FSL | S6, S7, S9 | every disposition from `negotiate_*` (§7.2, §7.3); solver absence after routing (§7.4) |
| Witness | 6 | the family's witness binding schema, derived from the obligation identity's arguments; the payload is the FSpec FR-351 record unchanged | IR (packet, witness and the `WitnessBinding` type); CG builds the family's bindings (AD-016) | S8 | no packet without a counterexample; no placeholder witness |
| Replay | 7 | the family's `evaluate` hook, reached through the ADR-011 layer-6 `replay` facade, the only CG-facing surface | CG reconstruction; FSL `replay` facade | S1, S3 | refused decode yields no verdict; disagreement is `inconclusive` with a typed cause; a `Relation` declaration is not an S6a input (§2): an abstraction relation has no FR-057 kind (§7.2), and a refinement gate's `operation-contract` counterexample replays its clauses as clause expressions |

Two rules apply at every stage.

- A hook takes checked input or a versioned checked package. No stage
  reparses FSL text, CST, display strings or diagnostics to recover
  semantics.
- An item refused, or settled `requires-bound`, `unsupported` or
  `invalid-request`, emits no substitute artifact at any later stage (AD-016
  terminal-disposition rule).

Each family result maps to the eight ADR-013 O-16 categories through the three
outcome families of O-16. `check` refusals are the refusal category. A `check`
limit failure and an S6a `Incomplete` are the incomplete category. `evaluate`
returns the kernel `Outcome<T>`. Dispositions come from CG. Proof results come
from CG's C-09 map over IR's `KaniOutcomeKind` and the E9 replay result
(ADR-013 C-09). No family adds a category.

The witness envelope follows ADR-013 O-25, the replay request O-26 and the
replay result O-27. #231 implements them. The replay executor's key is a typed
`QualifiedName` (ADR-013 O-11, OQ-5 option 1, by owner ruling). It keeps
AD-016 arrow 7: the executor resolves it against the recompiled package's
declarations.

## 9. String dispatch

Rule: a string may select semantics only at a listed edge. At an edge, one
total conversion turns it into a closed enum or a typed identity, or refuses
it with a typed cause. A typed identity over an open set (a `BackendId`) is
resolved by a lookup in the registry value, and an unknown name is refused
with a cause naming it. After the edge, no code compares a string to choose
behaviour.

The edges are:

- source lexing, where keywords become closed leading-token kinds;
- the typed v2 reader and the other wire readers named in the table;
- the protocol-artifact and state-input intake readers;
- CLI argument parsing.

The v2 reader refuses an unknown wire tag or node kind with a named code. Each
edge function carries the marker attribute `#[string_edge]`, a tool attribute
owned by the neutral crate `ix-trace-rs` (agent-ix/ix-trace-rs) and imported from
it; FSL defines no marker of its own.
An `xtask string-edge` scan over the FSL crates reports every string comparison
or string `match` outside a marked function in non-test code, and runs in the
lint gate. Each allow-list entry names the user value it compares and
selects no behaviour. #214 builds the scan; the attribute is `ix-trace-rs`'s.
agent-ix/filament-contract-ir#141, agent-ix/filament-contract-codegen#86 and the RT
ticket run the same scan in their repositories.

| Site (ADR-010 §4.3, OBS-014, OBS-033) | OBS-014 site | Decision | Owner |
|---|---|---|---|
| `"allocation"` relationship category (`FSL:fsl-semantics/src/model/systems.rs:269`) | yes | typed category enum; FSL PR #200 removes the string | FSL `StateModel` |
| `"filament.protocol.finite-global/v1"` (`FSL:src/protocol_artifact/validate.rs:287,291`) | yes | typed profile enum decoded once at protocol-artifact intake. Done: intake resolves each definition to the closed `RegisteredDefinition`, and validation reads that, not the identity string | FSL `ProtocolClause` |
| `"filament-canonical-json-1"` (`FSL:src/state/evaluation.rs:2478-2484`) | yes | typed canonicalization enum decoded at state-input intake. Done: `CanonicalizationDomain` | FSL `StateModel` |
| `"filament.state.authority-adapter"` (`FSL:src/state/evaluation.rs:2781-2783`) | yes | typed adapter-kind enum decoded at intake. Done: `AdapterArtifact` is constructed once from the wire reference by `TryFrom` | FSL `StateModel` |
| `"clock:"` prefix (`FSL:src/temporal.rs:50`) | yes | a typed clock-role field carried on the wire, so readers stop re-parsing the prefix. Done: version-2's `temporal_bindings` delta carries a typed `clock_name: String` field alongside `v1`'s `clock:`-prefixed binding name (FR-050 extends `/1` without changing its bytes, meaning or strict reader). `ClockNames::of_v2` reads that typed field directly for every v2 admission and emission path, so no v2 reader re-parses the prefix; the prefix itself is still parsed twice — once at v2 emission, to derive `clock_name` from the legacy name, and once at v2 intake's consistency check, to refuse an offer whose typed field disagrees with the inherited legacy spelling (`v2.binding.offer-clock-name`) — plus once more at `/1`-only admission, where `ClockNames::of`'s legacy parsing remains the sole source of the name. The two facts cannot silently diverge, but the prefix is not parsed "once, at lexing"; it is parsed at each of those three sites. | FSL `TemporalTrace` |
| composed `Backend{identity: &str}` (`FSL:src/linking/composed/requests.rs:80`) | no | removed from the linker; candidates use `BackendId` in the #185 registry (§7) | #185 |
| value call by function name `&str` (`FSL:src/value/expression/mod.rs:635`) | no | this is the replay executor entry; keyed by a typed `QualifiedName` (ADR-013 O-11, owner ruling on OQ-5), the one name lookup after checking that ADR-013 R-06 allows | #214 |
| backend CLI argument | no | resolved to `BackendId` by registry lookup in `route`; it is the only backend choice. `--target` and `ProjectionTarget` (`FSL:src/lowering/target.rs:39-46`) are deleted with `lowering` (ADR-011 §7.3 M-6a). | #185 |
| `CapabilityId(String)` (`FSL:fsl-semantics/src/complete/package.rs:690`) | no | replaced by the #213 capability type | #213 |
| IR `CheckedNodeTag::from_wire`, `required_by(tag, form: &str)`, `DispatchIndex::resolve(&str)`, and the `as_str()` sites in IR `src/kani/` | no | wire strings decoded at v2 intake into closed tag and form enums; no vocabulary re-derived from a wire string after intake | agent-ix/filament-contract-ir#141 |
| CG `semantic_form == "call"`, `node_tag == "state" && semantic_form == "frame"` | no | CG matches on IR's enums (seam S6) | CG (agent-ix/filament-contract-codegen#86) |
| RT function lookup by name | no | keyed by the wire node id (`WireNodeId`, ADR-013 O-04) that RT receives in IR wire data. This is an id lookup, not name resolution, so ADR-013 R-06 holds. RT may hold shared `NodeKey`s inside `filament_exact::Value` and constructs none in non-test code (its library code and the CG-generated harness code it runs); that RT constructs no key is checked by inspection until a backend gate exists (ADR-013 O-04) | RT |

The IR, CG and RT rows describe code in those repositories. This record
states the contract; the change belongs to their own tickets (§14).

## 10. Findings and DA-11 decided

| Item | Decision |
|---|---|
| ADR-010 OBS-003 | The composed linker performs no backend negotiation. `requests::report` records requests as data and has no `Backend` parameter, no `UnsupportedCapability` disposition and no `UnsupportedFamily` disposition. Candidates and routing live only in the #185 registry, and dispositions only in CG `negotiate_*` (§7). #185 implements the removal unconditionally: four-kind compatibility is refused as unsupported (owner ruling on #229, recorded in agent-ix/filament-specification#134). FSL FR-036 (line 97, AC-5, AC-6) and TC-115 change with it (§14). |
| ADR-010 OBS-004 | `negotiate_integer_division`, `negotiate_ieee` and `IeeeBackendCapabilities` are RT capability predicates (AD-016 arrow 3). A CG `negotiate_*` arm may take them as inputs (arrow 4, WP7 open), but they are not settlement points and settle no disposition; today CG calls neither (agent-ix/filament-contract-codegen#86). CG `negotiate_*` arms over S9 are the only settlement points. The predicate list is decided by AD-016 WP7. FSL has no copy of them: X-1 (#213 S-1) moved `division` and `ieee` into `filament-exact` without cutting these (its own summary said so), so FSL carried both until #213 S-1b removed them (ADR-011 §6.1's K-leaf bullet). FSL value semantics keep their evaluation functions, which are not negotiation. |
| ADR-010 OBS-012 | "Capability" has one meaning: the requirement kind that semantic admission records as per-item requirement data (AD-016 arrow 1, whose `capability_report` wording is stale here; ADR-011 §2.2 E3), from the agent-ix/filament-specification#134 (FR-290) vocabulary. This is how this record reads AD-016's row "FSL `Capability` = language admission": the values are recorded during admission and decide nothing. The FSL four-variant request label enum is replaced by the #213 type. IR `CheckedCapability`, `CapabilityDisposition` and `OutputCapability`, and CG `ObligationDisposition`, are dispositions or output kinds. They stay layer-owned, with total conversions (AD-016 shared-type strategy). |
| ADR-010 OBS-013 | The Kani backend is one `BackendDescriptor` in the #185 registry. Its implementation is CG (harness and its `negotiate_*` arm) plus IR (outcome), per AD-016. FSL owns the registry, not the backend. FR-290's wording "filament-spec-language's Kani backend" is corrected by agent-ix/filament-specification#134 (scope item 5). |
| ADR-010 OBS-014 | The five production string sites are the rows marked "yes" in §9. Each is typed at its intake edge. |
| ADR-010 OBS-033 | Cross-repository dispatch is on closed enums decoded at v2 intake; no vocabulary is re-derived from a wire string after intake (§9, seams S6 and S9). The enum sets follow the vocabulary as widened by agent-ix/filament-specification#134. agent-ix/filament-contract-ir#141 and agent-ix/filament-contract-codegen#86 implement it; RT owns its edits. |
| ADR-010 DA-11 | One authority per role. Vocabulary and wire spelling: agent-ix/filament-specification#134 (FR-290). FSL alignment and the claim form → kind table: #229 (FR-057, FSL PR #237). Rust type: #213. Requirement derivation: each family's `requirements` hook. Advertisement: each backend's descriptor. Registry and routing: #185, using the candidate mechanism in §7.2. Per-item disposition: CG `negotiate_*` only. Runtime availability: the executing adapter. #210 owns DA-11; #229 is its secondary owner for FSL's alignment to the vocabulary. |
| Control-to-temporal activation map (derived by FR-449) | The map belongs to `TemporalTrace`, which reads checked `ProtocolClause` output (§1): FR-449 derives it from the `protocol_clause` node's `activation` and `requirements` (FSpec FR-464 "Activation relation"), with no wire of its own. Its FSL consumer is #188. |

## 11. L1-D1: which ladder tickets wait on #185

Test used: a ticket waits on #185 if and only if one of its exit criteria needs
a candidate set from the #185 registry. Any ticket that waits on #185 also waits
on agent-ix/filament-contract-codegen#86, which makes `negotiate_*` take the
candidate set (§14), because only `negotiate_*` settles the outcome. The same
holds for #185's own exit criterion.

| Ticket | Waits on #185? | Waits instead on | Reason |
|---|---|---|---|
| #186 (A09) | No, relaxed | #231 | State `forall` witness on `native-run-result/2`, produced by the native reference runtime. No solver, no routing. The witness payload is the FSpec FR-351 record unchanged. |
| #187 (A10) | No, relaxed | #212, #213, #214, agent-ix/filament-specification#115 | Sum types and `case` are semantic admission in `SumCase`, with reference evaluation inside the enclosing declaration's evaluation (§16.6). Exhaustiveness is a checker obligation with its own refusal, not a backend claim. It needs the S1–S4 seams from #214. Proof lowering of sum/case is later work. |
| #188 (A11) | Yes, kept | n/a | Its exit criterion "with no backend registered it settles `unsupported` with the warning" needs the empty candidate set from #185 and the CG `negotiate_*` change. Profile and facet work may start earlier; closure waits. Its boundedness is decided in #222. |
| #189 (A12) | Yes, kept | n/a | Its exit criterion "a claim over an unbounded collection settles `unsupported` with the warning" needs a #185 candidate set and the §1.1 extent rule in CG `negotiate_*`. Declaration admission may start earlier; closure waits. Its bound semantics are decided in #222. |
| #191 (A13) | No, relaxed | #212 | Corpus-differential `xtask` gate; no family hook, no solver, no routing. It shares agent-ix/filament-specification#116 with #185 but does not consume #185. |
| #192 (A14) | No, relaxed | #212 | Same as #191, for profile layering. |
| #198 (A15) | No, relaxed | #212, #214 | Declares, checks and exports the abstraction relation. Its emission request is a checked-package export request and names no `BackendId`. The unbound-element refusal is a checker or export refusal. Kani and Verus consumption of the relation stays after #185 as backend breadth. |

The "Woven in after" order among the ladder rungs is sequencing for a single
writer. Where it runs through #185, it is not a technical prerequisite for the
five relaxed tickets. Outside the ladder, #217 and #223 keep their dependency
on #185. This record edits no issue; the owner applies the edges after #212
(§14.2).

## 12. Representative change sets

Each table lists the full touch set. A row outside the table is a defect in
this design and reopens #210 at #212. #212 checks each row by inspection
against the #209 module map. The landing PRs of #187 and #218 change only paths
inside the modules their table names. The #219 and #224 gate walks check this
until #226 lands, and #226 enforces it after that.

### 12.1 Add a sum type and an exhaustive `case`

Amended 2026-09-29: §16 is the decision-complete mapping and holds
where it differs from this table. In particular:

- the keyword is `union` (FSpec AD-015);
- the Diagnostics row needs no new catalog code (§16.5);
- construction has no S2 form (§16.2);
- `SumCase` has no S6a declaration kind (§16.6);
- the kernel shape is SC-Q1, option (a) (ADR-013 OQ-I).

Normative input: agent-ix/filament-specification#115 (spelling, FR-143 and FR-146). The capability kind of a sum/case proof claim is the one
FR-057's claim form → kind table (FSL PR #237) assigns (§13.3 Q2). The table
covers admission, evaluation and packaging, which need no capability kind.

FSL paths are ADR-011 §6.1 target modules. Paths in other repositories are at
their `origin/main` on 2026-09-19 and are cited as `RT:`, `CG:`, `IR:` and
`FSpec:`.

| Stage | Change | Module or path | Seam forced |
|---|---|---|---|
| Canonical type | a sum type is a checked type node; the kernel `ValueType` gains a sum shape (ADR-013 O-14, DA-05) | `filament-exact` `ValueType`; checked type node in the `check` core | type `match`es at S3 and S6 |
| Kernel consumers | a sum arm in every exhaustive `match` over the kernel `ValueType` (ADR-013 O-13 consumers), and in IR's own `ValueType` (C-05) | kernel: `RT:src/exact/composite.rs`, `RT:src/exact/equality.rs`; `CG:src/oracle.rs`, `CG:src/composite_equality.rs`, `CG:src/kani.rs`, `CG:src/bound_strategy/generation.rs`. IR, over IR's own `ValueType` (C-05), not the kernel: `IR:crates/filament-contract-model/src/expression.rs`, `IR:crates/filament-contract-model/src/wire.rs`, `IR:src/kani/witness.rs` | compile-forced arms. Until its operation exists, an RT evaluation arm returns the kernel `Refused` with a named cause, and an IR or CG lowering or proof arm returns `unsupported` with a catalog code. |
| Parse | `SumCase` productions: variant declaration and `case` with arms; one leading-token kind and one entry in the parser entry table | `token` (leading-token kind); `forms` core (entry table); `forms::sum_case` | S2 |
| Form | `CaseForm { scrutinee, arms: Vec<ArmForm> }` and `ArmForm { member, binders, body, span }` typed subnodes (§16.4) | `forms::sum_case` | S2 |
| Check | builder: scrutinee → each arm (pattern typed against the scrutinee's variants, independently) → `finish` runs the exhaustiveness obligation as its own check with its own cause | `check::sum_case`; `check` core dispatch arm | S1, S4 |
| Diagnostics | none new. The catalog already has `undefined_expression`/`unproved-exhaustiveness` and `ill_typed`/`type-mismatch` (§16.5) | none | S4 (`SumCaseCause`) |
| Checked node | `Case` variant in the checked node enum | `check` core | S3 |
| Requirements | none; the existing `Value` requirements of the arm bodies apply | none | none |
| Evaluate | `case` arm selection by variant identity | `value::expression::sum_case` | S3 |
| Package | v2 emission arm for variant and case nodes | `package` (v2 emitter, `SumCase` arm) | S1, S3 |
| FSpec wire | variant and case node spelling (agent-ix/filament-specification#115). v2 is prerelease: FSpec revises its node-kind set in place with no version bump, and a v2 reader refuses an unknown node kind explicitly with a named code (owner ruling) | `FSpec:proposals/checked-package-v2/schema.json` and its fixtures | none in FSL |
| IR | tag and form enum variants decoded at v2 intake; an explicit `unsupported` lower arm until the IR form exists | `IR:crates/filament-contract-model/src/checked_package/v2/mod.rs`, `IR:crates/filament-contract-model/src/checked_package/v2/lower.rs` | S6 |
| CG | explicit `negotiate_*` arm returning `unsupported` with a catalog code until a harness exists | `CG:src/kani_obligations.rs` | S6 |
| RT | variant value operation, when lowering lands | `RT:src/exact/composite.rs` | S6 |
| Witness, replay | none while the item settles `unsupported`. When a harness exists: the variant witness bindings, built by CG over the IR-owned `WitnessBinding` type (AD-016), and replay through the enclosing `Value` function's `evaluate` via the ADR-011 layer-6 `replay` facade; `SumCase` has no `evaluate` hook (§16.6) | `IR:src/kani/witness.rs` (`WitnessBinding`); CG binding construction; `value::expression::sum_case` | S8 |

Tests (§16.8 is the bounded plan): arm-level unit tests; the non-exhaustive
`case` refusal; the duplicate-arm refusal, which covers unreachable arms
(§16.5); builder diagnostic order; `case` evaluation on each
variant; the agent-ix/filament-specification#115 sum and `case` vectors (FR-143,
FR-146); a v2 round trip; one downstream `case` item settling `unsupported`. The
FSL modules changed are the ones in the table; every other family module is
unchanged.

### 12.2 Add a scoped frame clause to a protocol operation

Normative input: FSpec FR-340 (frame body), FR-013 (frame enforcement),
`choreography-surface.md` (the `attempt` row and scoped references) and
agent-ix/filament-specification#101 and agent-ix/filament-specification#106. The
frame obligation's kind is `operation-contract`, an existing kind, per FR-057
(FSL PR #237, merged; §13.3 Q2).

A protocol operation is an `attempt ... on M::T::op` event node. Its frame is
the frame of the operation it attempts, which enters only through the domain
package's `Operation.frame` at I1 (FR-103); FSL source has no frame
production. A scoped anchor is a protocol node reference with the lexical
control scope it is written in. It is represented only inside S2 and S3: it
has no checked clause kind and no v2 node. FR-112 to FR-116 are the
requirements.

Amended 2026-09-27, recording the team-leader rulings
on PR #497: the source `frame` production and `FrameForm`, the `Frame` and
`ScopedAnchor` checked clause kinds, the v2 scoped anchor node and the
`finish` check of postcondition writes are not part of this change set. A
(`state`, `frame`) node decodes to no clause kind (FR-088-AC-4, FR-105).

| Stage | Change | Module or path | Seam forced |
|---|---|---|---|
| Clause kind | none. The frame is the operation's `state`/`frame` node, which decodes to no clause kind (FR-088-AC-4, FR-105) | none | none |
| FSpec wire | none beyond STD-111's `state`/`operation_anchor` and `state`/`frame` body rules (FR-105). A scoped anchor has no wire form | `FSpec:proposals/checked-package-v2/schema.json` (STD-111) | none in FSL |
| Parse | none. The CST already parses the protocol productions and their `NodeReference`s | `fsl-cst` | none |
| Form | `ScopedAnchorForm { scope, anchor }`, one per protocol node reference (FR-112) | `forms::protocol_clause` | S2 |
| Check | each scoped anchor resolved through its nested control scopes by its own scope function, with its missing, ambiguous, shadowing, wrong-kind and wrong-channel refusals (FR-113); each `attempt` bound to its operation's one anchor and frame node and its `contracts` list checked against that anchor (FR-114) | `check::protocol_clause` | S1, S4 |
| Diagnostics | the existing catalog codes (`missing_declaration`, `ambiguous_declaration`, `ill_typed`, `wrong_snapshot`, `frame_violation`, `population_delta_mismatch`) | `FSpec:proposals/filament-v1/definitions/native-diagnostics.md` | none |
| Checked node | the checked attempt holds the identity of its operation's anchor and frame nodes; resolved anchors are held by their targets' identities | `check` core | S3 |
| Requirements | the frame obligation records `operation-contract`, one per operation that a clause or an attempt names (FR-104, FR-114). That kind exists, so the capability vocabulary is unchanged | `check::protocol_clause` | none; S7 is unchanged |
| Evaluate | runtime frame check over an admitted invocation: a change outside the frame is a violation verdict carrying the evaluated frame witness (FR-115) | `value::expression::protocol_clause` | S3 |
| Package | the operation's `state`/`operation_anchor` and `state`/`frame` nodes: one anchor per operation, and its operation's frame node (FR-105); no scoped anchor node; and the protocol nodes of a checked protocol (FR-383) | `package` (v2 emitter, `ProtocolClause` arm) | S1, S3, S5 |
| IR, CG | explicit `unsupported` arms until agent-ix/filament-contract-ir#109 and agent-ix/filament-contract-codegen#49 land (AD-016 "Frames and unbounded constructs") | `IR:crates/filament-contract-model/src/checked_package/v2/lower.rs`; `CG:src/kani_obligations.rs` | S6 |
| Witness, replay | the `ProtocolClause` `FrameCounterexample` payload on the FR-070 envelope, replayed through the `ProtocolClause` `evaluate` arm via the ADR-011 layer-6 `replay` facade (FR-116). The decode from the frame witness bindings CG builds over the IR-owned `WitnessBinding` type (AD-016) waits on agent-ix/filament-contract-ir#109 and agent-ix/filament-contract-codegen#49 | `fsl-replay`; `IR:src/kani/witness.rs` (`WitnessBinding`); `value::expression::protocol_clause` | S8 |

Tests: scoped anchor forms; anchor resolution through nested scopes; one
refusal each for a missing anchor, an ambiguous name, a shadowing binder, a
wrong target kind and a wrong channel; an attempt bound to its operation's
frame with no second frame node; the frame run's success and violation
verdicts; frame counterexample replay;
a downstream `operation-contract` item settling `unsupported`; the backend-absence corpus case for
`operation-contract`. No `Value` or `SumCase` module changes, and
`TemporalTrace` and `Relation` do not change.

### 12.3 Add a backend

| Stage | Change | Seam forced |
|---|---|---|
| Descriptor | the backend's FR-331 provider manifest, which is its `BackendDescriptor` (identity, advertised (capability kind, mode) pairs, and evidence-kind set for probabilistic satisfaction). It crosses as FSpec data, with no shared crate (ADR-013 T-7, §7.1) | none |
| Registration | the backend registers its provider manifest: the orchestrating driver reads it, FSL `route` converts it into the `BackendDescriptor`, and the driver adds that to the registry value | none (§5.2 failures apply) |
| CG | one backend kind variant, its `negotiate_*` arm and its generation arm | S9 |
| Runner | the backend's runner and its availability probe (§7.4) | none |
| Outcome | the backend outcome enum and its FR-331 map | S8 |
| Replay | replay through the ADR-011 layer-6 `replay` facade and the existing FSL `evaluate` hooks, if the backend emits counterexamples | none |

No FSL parser, checker, family or checked-package change. This is #212
scenario 7.

Registration changes selection for requests that name no backend. For a
non-probabilistic kind, each registrant advertising that kind is a candidate;
for `probabilistic-satisfaction`, only registrants advertising the item's
exact evidence kind are candidates (§7.2). Multiple matching registrants make
the item settle `invalid-request`, naming each candidate. This holds when
matching registrations differ in mode: an unbounded-mode backend and a
bounded-only backend advertising the same matching kind (and, if
probabilistic, evidence kind) give `invalid-request` for an unbounded request
that names neither. Registrations advertising different probabilistic evidence
kinds do not become candidates for each other's items. agent-ix/filament-specification#134
records `invalid-request` with no preference order as the rule. #212 scenario 7
records this effect.

## 13. Questions for siblings and the owner

### 13.1 For #209 (answered by ADR-011, FSL PR #235)

| Question | ADR-011 answer, adopted here |
|---|---|
| Stage and crate of the #185 candidate and routing steps (§7.2) | crate `fsl-route`, module `route` (layer R), after ADR-011 S4 and before ADR-011 E7; CG `negotiate_*` settles |
| No FSL library crate calls CG (§7.1) | confirmed; the orchestrating driver is a separate crate downstream of CG (ADR-011 T-13, #248) |
| Family DAG placement (§1) | families are modules in their layers' crates (ADR-011 §6.1 crate map) |
| `CheckContext` placement (§2) | the `check` core |

### 13.2 For #211 (answered by ADR-013, FSL PR #236)

| Q | Question | ADR-013 answer, adopted here |
|---|---|---|
| Q1 | Replay executor key | a typed `QualifiedName` (O-11), by owner ruling on OQ-5; AD-016 arrow 7 is kept, so no FSpec amendment |
| Q2 | Canonical clause kind for S5 | the FSL checked clause kind in the layer-3 `check` core (O-10, with the coordinator's ruling that it sits in `check`, not layer-5 `value::expression`); v2, IR and CG conversions total; IR → RT total with refusal |
| Q3 | Family refusal type | a per-family `Cause` enum with `catalog_code()`; the shared part is `RefusalRecord` in F `diagnostic` (O-17); the kernel `Refusal` carries kernel causes only |
| Q4 | Sum type | a checked type node; the kernel `ValueType` gains a sum shape; agent-ix/filament-specification#115 spells it in v2 (O-14) |
| Q4 | `BackendId` on the wire | the `backend` member, the backend identity alone (O-19) |
| T-7 | Crate for `BackendDescriptor`, candidate set, `Capability` | none; they cross as FSpec data (T-7) |

### 13.3 For #229

1. The catalog code for solver absence (§7.4). Its FR-331 result is owned by
   FSpec (ADR-013 QC-9, TK-06), and #229 cites it.
2. The frame obligation and the sum/case claim: which kinds, if any, do they
   require? FR-057's claim form → kind table (FSL PR #237) answers this over
   agent-ix/filament-specification#134's vocabulary. §12.1 and §12.2 follow that
   table, and #212 judges scenarios 2 and 3 against it.

Answered: four-kind compatibility is refused as unsupported (owner ruling on
#229, agent-ix/filament-specification#134 non-goals), so this record designs no
reader. The FR-290 Kani wording (OBS-013) is agent-ix/filament-specification#134
scope item 5.

### 13.4 Owner questions

1. agent-ix/filament-specification#134 widens FR-290 to value, state, replay and
   temporal claims and adds the FR-331 candidate set. #212 needs #134 settled,
   because §7 cannot select a backend for the #217 function exemplar without a
   kind. Owner: agent-ix/filament-specification#134.
2. What produces the `NodeKey`s a `filament_exact::Value` holds in RT in
   production (§13.5, "how RT obtains `NodeKey`s")? No backend module may call
   `NodeKey::decode_admitted` (ADR-011 T-12), and none is specified yet. A
   source, for example keys passed through from the FSL `replay` facade, needs
   its own spec decision. Owner: IR-882, the RT cutover to `filament_exact::Value`.

Answered: when more than one backend matches and the request names none, the
item settles `invalid-request` with no preference order
(agent-ix/filament-specification#134 scope item 6, §7.2).

### 13.5 Answers to sibling questions

| Question | Answer |
|---|---|
| ADR-011: per-stage hooks and how a missing hook fails | Hooks per stage (§2, §8): ADR-011 S2 family form builder, ADR-011 S3 `check` (which lowers the family's checked nodes, FR-093) and `requirements`, ADR-011 S6a `evaluate` (`ReferenceEvaluation`). ADR-011 S4 has no family hook: the v2 emitter writes every family's lowered nodes (§2 "Packaging"). A missing hook is a compile error: the S2 and S3 matches that call a family's hooks have one arm per family and no `_` arm, and a family takes part in a stage exactly through the hooks it implements (§2, §5.1). At ADR-011 S6a a family that sits out evaluation is absent from the input type (for `Relation`, the S6a family kind has no `Relation` variant), so it has no arm and no refusal (§2). At lowering and proof stages a family that sits out the stage has an explicit, hand-written arm that returns `unsupported` with a catalog code. |
| ADR-011: what ADR-011 S3 records as per-item requirement records | exactly one record per occurrence of a claim site that has `Requirements`: a clause, or a scalar operation application in a `Value` function body (FR-062). The record is keyed by that site's occurrence key (ADR-013 O-07): for an operation application, the application node's `expression` occurrence recorded at the site's own location, so the key names the node CG generates an obligation for and tells two occurrences of it apart. An operation-application record also holds the application's result bound and path condition (FR-062). `request_index` is the bytewise order of those keys, so two identical claims stay distinct. Each entry holds exactly the item's one capability kind and, for `probabilistic-satisfaction`, its exact evidence kind (FR-057; vocabulary per agent-ix/filament-specification#134, FR-290), the declared extent and the authored bound (#222), because ADR-011 S3 negotiates nothing (§2, §6). The v2 `capability_report` member is FR-322's feature-level report, not these records. |
| ADR-011: v2 family forms replacing IR's admission of FSL types | predicate admission reads the v2 value and expression nodes `Value`'s `check` lowers; temporal admission reads the v2 temporal nodes `TemporalTrace`'s `check` lowers. The S4 v2 emitter writes both (§2 "Packaging"). FSpec owns their spelling. IR decodes them at v2 intake (agent-ix/filament-contract-ir#141) and admits them there (#218 and #223 with agent-ix/filament-contract-ir#109). |
| ADR-013 Q210-1: does a selected capability travel in the packet or replay request? | No. Capability values cross only in FR-331 negotiation: the provider manifest, the request with its candidate set, and the dispositions. The counterexample packet and the replay request carry the `backend` member (O-19), which identifies the backend that settled `supported`, and the obligation identity. They do not carry a capability. Replay needs none: it runs the family's `evaluate` hook, which selects no backend. |
| ADR-013 Q210-2: does §1.1 need anything beyond O-20? | Yes. In addition to the mode and extent vocabulary (Q222-3), FSL records each probabilistic item's evidence kind and each backend's evidence-kind set; candidate matching requires the exact item evidence kind. Other selection rules are unchanged. |
| ADR-013: how RT obtains `NodeKey`s | RT may hold shared `NodeKey`s inside `filament_exact::Value` and constructs none in non-test code, preserving one kernel with no RT copy. No backend module may call `NodeKey::decode_admitted` (ADR-011 T-12), the CG-generated harnesses hold no key, and RT has no FSL edge, so no production source of a key held in a `Value` is specified yet: until one is, keys held in a `Value` come only from test code (a `NodeKey` mint, exempt under T12-B), and a production source, for example keys passed through from the FSL `replay` facade, needs its own spec decision. RT sees `WireNodeId`s from the wire (ADR-013 O-04) in the CG-generated harnesses built from IR wire data. Only FSL converts a `WireNodeId` to a `NodeKey`: ADR-011 E4 and the `replay` facade. |
| ADR-013 Q210-3: family results → the O-16 categories | `check`: a refusal is `refusal`, a `StageFailure::Limit(LimitExceeded)` is `incomplete`; a checked node is not an outcome. `evaluate` (every family that implements `ReferenceEvaluation`, per §2 and §16.6, including the simulation lane; a `StateModel` cause travels in the enclosing family's result, ADR-016 FP-3): the kernel `Outcome<T>` maps by O-16's evaluation column: `Completed` → `success` or `violation`, `Undefined` → `undefined`, `Refused` → `refusal`, `Incomplete` → `incomplete`. `Relation` gates: pass → `success`, differential mismatch → `violation`, gate refusal → `refusal`, otherwise as ADR-017 RF-4 (tool failure → `internal-failure`, unresolved → `unsupported` or `incomplete`). `Relation` has no S6a result (§2). `FamilyOutcome::Evaluated` carries the kernel `Outcome` unchanged. A family-owned evaluation cause is `FamilyOutcome::FamilyEvaluated`: `FamilyResult::Refused` → `refusal`, `FamilyResult::Undefined` → `undefined` (O-16's refusal and undefined rows). Dispositions and proof results use O-16's own columns. No family adds a category, and no family maps to `internal-failure` except through the executor's runtime-invariant rule. |
| ADR-013 Q210-4: FSpec FR-351 unchanged for family witnesses? | Confirmed. Every family witness, including #186's state `forall`, is the FSpec FR-351 record unchanged. A family contributes only its witness binding schema (§8), so O-25 needs no family-specific envelope. |

## 14. Work this record hands on

### 14.1 Implementation

| Work | Ticket |
|---|---|
| `FamilyKind`, `FamilyContract`, `ReferenceEvaluation`, seams S1–S4, the seam probe, the thin check seam for function application, the `xtask string-edge` scan (its `#[string_edge]` attribute is `ix-trace-rs`'s) | #214 |
| Capability type and outcome constructors for §7.3 and §7.4 | #213 |
| Registry value, `BackendDescriptor`, candidate sets and routing (§7.2), the S7 registry arm and its seam probe, removal of the composed-linker negotiation (the `requests` backend disposition), registry evidence (§5.3) | #185 |
| Removal of the FSL `negotiate_*` copies from `value::ieee` and `value::division` (OBS-004); `filament-exact`'s own `division`/`ieee` (moved in by X-1, #213 S-1) never carried them | Done |
| FSL FR-036 amendment (line 97, AC-5, AC-6: requests recorded as data; dispositions in CG `negotiate_*`) and the TC-115 rewrite, through `/specify` before #185 starts | #185 |
| `negotiate_*` taking the candidate set and extent (§7.2, §1.1), backend kind enum S9, the solver-absence fault-injection test (§7.4), CG S6 enum matches | agent-ix/filament-contract-codegen#86 (the last two are §14.2 amendments to #86); #185 exit, #188, #189 and #217 wait on it. #86's S6 matches wait on agent-ix/filament-contract-ir#141. #86 and #141 take their S6, S7 and S9 variant sets from agent-ix/filament-specification#134. |
| Remaining `Value` forms | #120, #164, #170, #175 |
| `StateModel` migration, including the `StateModel` arms of `infer_form` | #120, #121, #164 via #220 |
| `SumCase` | #187 via #221 (§16) |
| `TemporalTrace`, including the FR-449 activation map | #188, #189 via #222 |
| `ProtocolClause` | #218 via #223 |
| `Relation` | #191, #192, #198 via #223 |
| IR tag and form enums decoded at v2 intake; removal of the post-intake `as_str()` sites in IR `src/kani/` | agent-ix/filament-contract-ir#141 |
| CG enum matches in place of string compares | agent-ix/filament-contract-codegen#86 |
| RT enum matches in place of string compares | RT ticket, to be opened by the RT owner |
| S2 (parser leading-token-kind entry table/parsed-form-enum check seam) and S3 (checked-node-enum evaluator/v2-emitter/requirement-derivation matches) seam-probe coverage, over the crate-wide enums (`token::Kind`, `Expression`, `NodeKind`) every `Value` form uses, not only function declaration/application | Done |
| Marking or converting the FSL crate's remaining string-dispatch sites so `xtask string-edge` joins the lint gate (FR-064): done for the literal-comparison scan; `string-edge` is a `make ci` prerequisite and the workspace scan is clean, same-crate named `const NAME: &str` operands included (FR-064 Status) | Done |
| `FamilyContract::requirements()` and the `Requirements` type (ADR-012 §2's fourth contract part), moved here by ADR-014 §11 (FR-062-AC-1's `requirements` half, AC-4) | Done |
| `Relation`'s absence from S6a's input type (FR-090-AC-4, backed); FR-062-AC-8's S4 cause-bearing-family seam-probe coverage (backed, `CheckCause::code`) | Done |
| Decision: `FamilyContract` has no `package` part, and S4's all-or-nothing rule is the emitter's omission closure (§2 "Packaging"); FR-062-AC-1, AC-5's third clause and AC-9 amended to match | Done |
| Tests for the amended FR-062-AC-1 (TC-160 step 1: `compile_fail` doctests on `FamilyContract` for omitting `requirements` and the checked-input parameter, plus a compiling control; `evaluate` is crate-private to `fsl-eval`, so its omission is not a case), AC-5's third clause (`check` and `emit_checked` never return `Incomplete`) and AC-9 (TC-160 step 8), all backed | Done |
| `StageLimits`'/`LimitKind`'s (then `StageLimitKind`) input-bytes, node-count and work-budget limit kinds, with a real producer and consumer for each, and the `evaluate`-hook `Incomplete` outcome once `filament-exact`'s meter-charge API is exported (FR-062-AC-5) | Done |
| FR-063's S1-S4 seam-probe coverage of the mechanism itself (`xtask seam-probe`'s own end-to-end behavior, dedicated trace-tagged tests), and the checked-in list's coverage across all five of AC-6's named categories (tracked here) (FR-063-AC-1, AC-2, AC-3, AC-4, AC-6, AC-7) | Done |
| Spec defects: FR-063-AC-5's gate-stubbing test, and FR-064-AC-6's second half (corrected; the gate now runs `xtask string-edge`) | Done (spec defect) |
| The add-then-remove-reappears scan sequence, the CLI process-exit-code assertion, and a real test against the ADR-010 §4.3 production dispatch sites still in the tree (FR-064-AC-2, AC-4, AC-5; the AC-5 real-site half landed with the detector widening) | Done |
| A compile-fail test that the function packaging/lowering public API accepts no raw-CST/source-string overload (backed: `.into()` and a direct `link(..)` call both fail to compile), and a real occurrence-span-survives-linking test (a call's source occurrence resolves to the same byte span before linking, after linking and after a real v2 emit/decode round trip, with a corrupted-alternate control) (FR-065-AC-1, AC-3 -- both now backed, `TC-163`) | Done |
| Moving function declaration and application typing and definedness checking into `Value`'s family check code (`ValueFunctionFamily::check` for declarations, `check::family::Application` for calls) and removing it from `Typer`, one S3 checker per form (FR-065-CON-2), with a thin `Call` arm (FR-065-CON-3). Termination checking stays `Value`'s whole-package pass, `check::termination::check`, which runs after every declaration is checked, finds the call graph's recursive components (Tarjan strongly connected components) and returns at most one refusal per component (FSpec FR-146); a mutually recursive component's obligations need every member's typed measure together, so that pass decides termination once per component, with every member's typed measure in hand. Which `Value` ticket deletes SEAM-2's (`src/checking/composed/`) `predicate` and `Invoke` checking is FR-065-OQ-1. Also owns FR-062-AC-7 (a real recursive-descent fixture and a limit-varied-by-one control) (FR-062-AC-7, FR-065-AC-4, AC-5) | Done |
| Two typing contexts constructed from the same resolved declarations, checking the same form through each, produce identical checked output (FR-062-AC-3's third clause, backed by `TC-160`/`two_contexts_from_the_same_declarations_check_identically`; its first two clauses are backed by tests in the same module) | Done |
| The family-migration recipe document's programmatic content check (FR-066-AC-1 through AC-4; `TC-165` has zero tests) | Done |
| The real `PreimageTerm`-conformant identity preimage (external `filament.checked-package-id/v2` `ApplicationNode`/`PreimageTerm` schema), replacing this migration's `Debug`-rendered (`{:?}`) pragmatic stopgap | Done |
| The layer-6 `replay` facade's typed `QualifiedName` call against a family's widened `evaluate` hook (FR-062-AC-10, FR-065-AC-6); implemented and tested, `TC-166` | Done |
| `Value` function `requirements()` at operation-application granularity: one `value-validity` record per scalar operation application occurrence, with ADR-014 §4's operation-application extent (FR-062-AC-4, AC-13; FR-057-AC-10), and the `route` request builder over a package's records (FR-075-AC-8) | Done |

Requirements needed before implementation starts:

- #185: the FR-036 amendment above, and a registry FR over #229's
  specification.
- #213: the capability and outcome FRs from #229 and #211.
- #214: an FR for the family contract and the seam probe, derived from §2,
  §4 and §5.

### 14.2 Issue-body amendments for the owner after #212

- #185: add the composed-linker removal, the FSL `negotiate_*` copy removal,
  the FR-036 amendment and the registry evidence.
- #214: add the seam probe and the string-edge scan; state that only the
  function-application arms of `infer_form` are in scope.
- #186, #187, #191, #192, #198: replace the #185 edge with the §11 "Waits
  instead on" edges.
- #185 (exit), #188, #189, #217: add agent-ix/filament-contract-codegen#86 as a
  prerequisite.
- #188, #189: add agent-ix/filament-contract-ir#109, which supplies the
  temporal IR form that `negotiate_*` takes, as a prerequisite of closure.
- #229: cite §6 and §7.1 of this record as the selection mechanics it
  consumes.
- #86: add the solver-absence fault-injection test, the CG S6 enum matches and
  the string-edge scan; add agent-ix/filament-contract-ir#141 and
  agent-ix/filament-specification#134 as prerequisites. #141: add the string-edge
  scan and agent-ix/filament-specification#134 as a prerequisite.
- #212: add #229 and agent-ix/filament-specification#134 as prerequisites. #212
  judges scenarios 5 and 7 on agent-ix/filament-contract-codegen#86 and
  agent-ix/filament-contract-ir#141 being open with this record's scope; their
  landing is an implementation exit, not a gate condition.
- The exit cases of #185, #188 and #189 that need a disposition run in CG
  over the candidate-set wire and the v2 bytes as data (§5.3), so they need
  no #225 edge.

## 15. State clauses on the shared contract (#220 mapping)

This section maps the state behaviour that native-run/1 executes today
(FR-023, FR-026, FR-028, FR-031 and FR-032) onto the families, stages and
seams of this record. FR-102 to FR-109 are the requirements. §15.8 fixes
when the native path is deleted.

### 15.1 Scope

In scope is a `1-draft` unit that imports one domain package with
`model M = ...` and declares state clauses over it, with the grammar of FSpec
`shared-grammar.md`:

- `invariant N using p on M::T at current { e }`;
- `pre N using p on M::T::op { e }`;
- `post N using p on M::T::op { e }`.

The domain package declares the object types, their fields, their
populations and their operations with parameters, result and frame
(`model-complete.md` Frames row). The clauses are evaluated over supplied
finite observations. An invariant is evaluated over a current snapshot taken
at a named initialization or handler anchor, which the selection names and
the snapshot records (FSpec `state-contract.md`: "a bare context type or
arbitrary current snapshot is not a substitute"). A precondition or
postcondition is evaluated over an invocation with a pre and a post snapshot.

Out of scope are protocols and protocol transitions (#218), temporal clauses
(#188, #189), finite exploration (FR-101), and model state values that are
not object fields. Native-run/1's `values` roots (a State root such as
ConfigVersion's `other`) have no `1-draft` spelling, so a comparison of two
selected objects is a function over two references, run through FR-109's
function arm (FR-108). Sets, bags and ordered sets are outside FSpec's
selected state extension ("Sets, bags, OrderedSet ... remain outside this
selected extension"), so a snapshot value, a `reaches` edge and a frame
comparison never take one (FR-104, FR-106).

### 15.2 Family assignment

The §1 catalogue already names the owners. This is how each state concern
falls to them.

| Concern | Family | Why |
| --- | --- | --- |
| The `invariant`, `pre` and `post` declaration forms, their anchors and their frames | `ProtocolClause` | §1 and §3 give it "operation clauses, frames, scoped anchors" and "v2 `state`/`frame` and clause nodes" |
| `self`, `result`, `pre(e)` and the observation of every read inside a clause | `ProtocolClause` | they read the clause's observation; §4.3 moves `Pre` here, and ADR-013 T-6 makes `wrong_snapshot` its cause |
| Admitting operations, frames and populations of the domain package at I1 and E3 | `StateModel` | §3 gives it model declarations, populations and dispatch |
| Admitting a snapshot's populations and objects, and an invocation's pre/post pair and frame, before S6a | `StateModel` | `model::population::admit_binding` and `admit_invocation` are its code today |
| Field reads, `deref`, `reaches` and object identity equality | `StateModel` | §4.3 moves `Deref` to `StateModel` |
| The clause's Boolean body, arithmetic, `let`, `if` and connectives | `Value` | unchanged |

The `StateModel` rows are values `ProtocolClause` reads, which is the §1
order. No family edge is added. `reaches` is legal only inside a state
clause, because only a clause has an observation to traverse (FR-104); the
`Value` evaluator therefore never meets a `reaches` node.

### 15.3 Stage table

| Stage | Change | Module | Seam forced | Requirement |
| --- | --- | --- | --- | --- |
| S1 | none. The CST already parses the three clause forms and `self`, `result` and `reaches` | `fsl-cst` | none | none |
| S2 | three leading-token kinds (`Invariant`, `Pre`, `Post`) with one entry, `protocol_clause::state_clause`; `DeclarationForm::StateClause`; `Expression` variants for `self`, `result` and `reaches` | `forms` core; `forms::protocol_clause` | S2 | FR-102 |
| I1 and E3 | operation frames become `OperationEffect`; the assembler declares operations of object types instead of refusing them | `model::intake`; `check::assemble` | none | FR-103 (amends FR-056) |
| S3 | the state clause check: context, anchor, observation-keyed facts, body typing under the clause kind, and one `operation-contract` requirement record per clause and per frame | `check::protocol_clause`; `check` core dispatch arm | S1, S3, S7 | FR-104 |
| S4 | `state`/`state_clause`, `state`/`operation_anchor` and `state`/`frame` nodes. Model members are named by object-type node plus member name (ADR-013 O-06, FR-094); no `field_declaration` or `operation_declaration` node is emitted | `package` (v2 emitter, `ProtocolClause` arm) | S1, S3, S5 | FR-105 (amends FR-088, ADR-013 O-08 to O-10) |
| E6 input | the snapshot and invocation documents and their admission into an observation set | `model::observation` (admission); layer-6 reader | none | FR-106 |
| S6a | the `ProtocolClause` variant of the S6a family kind and its `evaluate` hook; observation-qualified reads; `reaches` | `value::expression::protocol_clause` | S1 | FR-107 |
| Layer 6 | the clause run entry beside FR-100's `spine::run`: compile, select, admit, evaluate, report | `fsl_replay::spine` | none | FR-109 |

A state clause is one clause with one body. It is not a construct with
several clauses, so it needs no §4 staged builder. The pre and post clauses of
one operation are separate declarations in `1-draft`, joined only through the
operation anchor node they share.

### 15.4 Identity and wire

- **Clause identity.** A state clause's identity is the checked node id of its
  `state`/`state_clause` node (ADR-013 O-09, as amended). Two declarations
  with equal kind, anchor and body share one node, which carries one `claim`
  occurrence per declaration, ordinals in source order (ADR-013 O-07). The
  clause name is not on the wire, because a `state` node carries no
  `declaration` (FSpec `DeclarationTagRules`). The in-process
  `CheckedPackage` keeps the name → (node id, occurrence) table the run entry
  selects by (FR-109). A clause name equal to another clause's or a
  function's name refuses at S3 (FR-104).
- **Clause kind and clause operation.** The layer-3 `CheckedClauseKind`
  (ADR-013 O-10) gains `Invariant`, `Precondition` and `Postcondition`. All
  three spell the pair (`state`, `state_clause`) and the clause operation
  `filament.op.state.clause`, which STD-111 adds to the operation catalog. The
  application's `member` names the kind, so (operation identity, kind member)
  is injective over the enum. `StateTransition` moves from (`state`, `frame`)
  to (`state`, `transition`), its FSpec form as STD-111 item 5 defines it
  (a `filament.op.state.transition` body root; a frame carries no clause
  application). The TC-250 fixed table (`fsl-semantics/src/check/
  identity.rs:619-631`) changes with it. A (`state`, `frame`) node
  decodes to no clause kind: its body is FR-340's frame term, which carries
  no clause operation, so a frame under an `operation_anchor` is never read
  as a transition (FR-088-AC-4, as amended).
- **Model members.** A field, and an operation, is named by its declaring
  object type's `model`/`object_type` node plus its member name, as ADR-013
  O-06, FR-094, FSpec FR-322 "Model-owned members" and FSL's own `deref(r).f`
  lowering already do. S4 emits no `model`/`field_declaration` or
  `model`/`operation_declaration` node, so FR-094's "a field member and an
  operation member has no node of its own" stays true and needs no amendment.
  A frame's `modifies` entries are therefore (object type node, field name)
  pairs; `reaches` lowers to `filament.op.model.reaches_field` with the `field`
  member kind; an `operation_anchor` names its operation by a text literal.
- **Model member domain keys.** A field, an operation parameter and an
  operation result have no node either, so the ADR-014 §4 domain a proof
  bound substitutes for one is keyed as FSpec FR-331 "Model member domain
  keys" defines: `DomainKey::Node{node, path}` with `node` the model
  declaration node of the type that *declares* the member, and `path` a
  member-kind tag, the member's position, then the child-index path into
  the member's type (empty for the whole value). A field is `[0, f, ...]`,
  `f` its ordinal among the declaring type's own fields in ascending
  field-name UTF-8 byte order; a parameter is `[1, o, p, ...]`, `o` the
  operation's ordinal among the declaring type's own operations in
  ascending operation-name UTF-8 byte order and `p` the parameter's
  zero-based declared position; a result is `[2, o, ...]`. A population is
  keyed by its own `DomainKey::Population` variant (§15.7), so a member and
  a population never share a key. An inherited member is keyed under its
  declaring type, never under the subtype it is named through. The node is
  content-derived from the declaration, so the key is the same whether or
  not a package's lowering keyed that node, and reordering declarations
  shifts no key. `fsl_replay::call_site` computes it for a `FieldName`
  selection (FR-121).
- **Operation anchor identity.** One anchor per (declaring object type,
  operation name). An operation inherited by a subtype and named as
  `M::Sub::op` anchors at its declaring type, so `M::Base::op` and
  `M::Sub::op` share one anchor and one frame (FR-105).
- **Frame identity.** ADR-013 O-08, as amended: the checked node id of the
  `state`/`frame` node, whose subjects are field members as (object type
  node, name) pairs and object types for `creates` and `deletes`.
- **Wire changes.** STD-111 carries every FSpec change this needs: the
  `state_clause`, `operation_anchor` and `frame` body rules, the
  (object type, member name) frame entry, `filament.op.model.reaches_field`, and
  `filament.op.state.clause`. Only FR-105's emission criteria and FR-108's
  reading of the emitted package wait on STD-111; everything else in FR-102
  to FR-109 reads the in-process `CheckedPackage`. v2 is prerelease and FSpec
  revises it in place (§12.1).
- **Not emitted.** FSL emits no `state`/`snapshot` node. A snapshot is an
  observation supplied at E6, and a package's identity must not depend on its
  observations (ADR-011 E6). FSL emits a `state`/`transition` node only for
  the Boolean model-field case FR-105 "Boolean model-field transitions"
  fixes: one per (operation anchor, eligible Boolean field), derived at S4,
  with `pre` and `post` bound to the conjunction (`filament.op.boolean.and`) of
  the operation's preconditions and of the postconditions that constrain the
  field. Every authored clause keeps its own `state_clause` node. FSpec FR-341's wire
  shape needs no change, but its occurrence rule ("one `claim` occurrence per
  declaration"), its "no conjunction node is synthesized" sentence and its OPEN
  paragraph need a wording follow-up (FSpec STD ticket). A transition is otherwise a protocol control that carries a
  `protocol_profile` law and belongs to `ProtocolClause`'s protocol emission
  (#218).

### 15.5 Observations

A snapshot is a document with its own FR-001 labels, and an invocation names
its pre and post snapshots by that identity (FR-106). The run entry receives
them by identity, like domain packages, and
reads no path, environment variable or search location. Admission converts
them into the `StateModel` types that exist today (`PopulationBinding`,
`ObjectEnvironment`, `admit_invocation`) and adds what they lack: every field
value of every object, per observation, so that `pre(self.f)` reads the pre
snapshot, and so that a frame compares scalar fields as well as reference
fields.

At S3 every model read carries its observation (current, pre or post), and
presence and interval facts are keyed by (observation, read path). A fact
about `pre(self.parent)` therefore never discharges a read of `self.parent`,
which is FSpec's cross-observation rule (FR-104).

### 15.6 Outcomes

Every result maps to the ADR-013 O-16 categories through the three places
that produce one. None adds a category.

| Where | Result | O-16 category | Catalog code |
| --- | --- | --- | --- |
| compile (S1 to S4, I1) | refusal or limit | refusal, incomplete | the stage's own code, such as `missing_import` |
| selection (FR-109) | a name that is no clause or function, a function whose result is not `Boolean` | refusal | `missing_declaration`, `ill_typed` |
| admission (FR-106) | an absent selected document | incomplete | `unavailable_observation` |
| admission (FR-106) | a document over a reader limit | incomplete | `stage_limit_exceeded` |
| admission (FR-106) | a re-run `model.*` walk past its `ModelNormalizationLimitsV1` ceiling | incomplete | `resource_exhausted` |
| admission (FR-106) | a wrong format | refusal | `unknown_wire` |
| admission (FR-106) | a bad document, selection or value | refusal | `invalid_runtime_input`, `wrong_snapshot`, `invalid_model_binding` |
| admission (FR-106) | a reference to a key absent from a complete population | refusal | `dangling_reference` |
| admission (FR-106) | a required population declared incomplete | incomplete | `incomplete_population` |
| admission (FR-106) | a change outside the frame, or a declared delta that disagrees | refusal | `frame_violation`, `population_delta_mismatch` |
| S6a (FR-107) | `Completed(true)` or `Completed(false)` | success, violation | none |
| S6a (FR-107) | every other kernel or family outcome | as FR-100's outcome table | as FR-100's outcome table |

FR-109 fixes the report and the FR-301 exit code of each row by reference to
FR-100, which already owns the spine run's outcome mapping.

### 15.7 Requirements

Each state clause records one `operation-contract` requirement, and so does
each frame an anchored operation carries, as FR-057 assigns. Each is keyed by
its node's own occurrence (§13.5). Its extent follows ADR-014 §4 as FR-097
classifies it: an invariant ranges over every object of its context's
population, and `reaches` over the population it walks, so each such
population whose declaration has no maximum (`Population(None)`) is an
unbounded domain, boundable by `Cardinality`. ConfigVersion's
`config_history` declares none, so its clauses are `Unbounded` there.

A population has no node (FR-094), so its domain is keyed by its own
subject: `DomainKey::Population{member_type, ordinal}` (ADR-014 §4), with
`member_type` the `model`/`object_type` node of the member type, and
`ordinal` its ordinal among the package's population declarations in
ascending `DeclarationKey` order (`package`, then `node`, as UTF-8 bytes).
It is not a `DomainKey::Node`, so it never coincides with a state field's
key under the same object type node (§15.4). The context
population is the one population with no maximum whose member types include
the context type. A clause whose context type belongs to two or more such
populations cannot name exactly one, and refuses at S3 with
`ambiguous_declaration`/`ambiguous-name` at its `on` (FR-104). When the
context type belongs to several populations, a run's context object is in
the population the selection's `self` names (FR-106).
Recording a requirement grants nothing; no backend proves a state clause
until IR admits `state` nodes (IR `lower` returns no form for them).

### 15.8 Replacement and deletion

The native modules have users besides native `run` today: native `compile`
of `0-draft` sources (FR-027, kept until M-6c by the 2026-09-24 ruling),
`NativePackage` and its native-linked-package/1 reader (FR-028), and the
`0-draft` route of CLI `run`, which FR-100 sends to native run (FR-026).
`native_model`, `model_source` and `mapped` are imported by native compile
(`src/linking.rs`, `fsl-replay-spine/src/spine/native_result/wire/extraction.rs`), by `NativePackage`
(`src/package/reading.rs`), by SEAM-2 (`fsl-hybrid-reference/src/solver.rs`) and
by SEAM-3 (`src/protocol_artifact/mod.rs`). So the order is:

1. FR-102 to FR-109 land. Nothing native is deleted. FR-108's parity test
   runs both paths.
2. M-6c retires the `0-draft` native path as a whole: FR-100's
   `0-draft` route of CLI `run`, native `compile` and `lower`, `NativePackage`
   and the native-linked-package/1 reader, with native `run`, `state`,
   `runtime`, `mapped`, `model_source` and `located_json`, the modules only
   those paths reach (ADR-011 §7.3 M-6c), and FR-108's parity test. Each
   path is deleted in the slice that makes it unreachable, and no two paths
   run side by side: `model_source`, with `located_json`, which only
   `model_source` imports, goes in the slice that deletes the native front
   end (the `0-draft` parser). `formal_source` is SEAM-2 and is not deleted in step 2 (ADR-011
   §7.3 X-2, M-6e). FR-108's check against its independent expected
   dispositions stays.
3. `native_model` goes last. SEAM-2 (`fsl-hybrid-reference/src/solver.rs`) and
   SEAM-3 (`src/protocol_artifact/mod.rs`) import `NativeModel`, so it is
   deleted in the PR that removes the last of those importers (ADR-011 §7.3
   M-6d and M-6e), not in step 2.

No native module is deleted before step 2, and no module is deleted while a
remaining path still imports it.

## 16. Sum types and `case` on the shared contract (#221 mapping)

This section maps sum types and `case` onto the families, stages and seams of
this record. It is the #221 (ARCH-41) mapping that §14.1 hands to #187
(QSL-44). It refines §12.1, which was written before FSpec specified the
feature. Where §12.1 and this section differ, this section holds, and §12.1's
rows now point here. This section decides no FSpec wire and writes no code.

### 16.1 Normative inputs

FSpec merged the sum/case design for agent-ix/filament-specification#115 in
FSpec PR #121. It has these parts:

- the design record, FSpec AD-015 (accepted);
- the `union-decl`, `union-member`, `case` and `case-arm` productions in
  `proposals/filament-v1/shared-grammar.md`;
- FR-143 ("Evaluate records, tuples and finite recursive values"): its
  section "Declarations and identity", FR-143-AC-12 (construction and
  equality) and FR-143-AC-13 (recursion);
- FR-146 ("Check total pure functions and recursion"): its section "Case
  exhaustiveness", FR-146-AC-10 (obligations) and FR-146-AC-11 (evaluation),
  with FSpec TC-264 and TC-265 as their test cases;
- the catalog cause `undefined_expression`/`unproved-exhaustiveness`, from
  `native-diagnostics.md`.

FSL FR-057 already assigns the capability kinds. A state clause that contains
a `case` expression requests one `operation-contract`, its own. The `case` exhaustiveness
obligation requests none (FR-057 claim-form table).

Terms used below:

- A **union** is a `union-decl`: a closed set of named **members**, each with
  an optional ordered **payload**. A member with no payload is nullary.
- An **enum** is an `enum-decl`. It stays a separate declaration: a
  (`scalar_type`, `enum`) node owned by `Value` (FR-091-OQ-1 ruling).
  ADR-013 O-14 calls an enum "the sum whose variants carry no payload". In the
  source language, an enum and a union with only nullary members are still
  different declarations.
- A **union value** carries one active member and one value for each payload
  position of that member (FR-143).

### 16.2 Family assignment

| Concern | Family | Why |
| --- | --- | --- |
| The `union` declaration: member names, payload types, and the FR-143 recursion rule applied to payload positions | `SumCase` | §1 and §3 ("variant type declarations") |
| Union value construction, `U::m` and `U::m(e, ...)` | `SumCase` | §3 ("variant construction"). The grammar has no separate production for it (below). |
| `case`: scrutinee typing, arm resolution, arm binders, the exhaustiveness obligation and arm selection at evaluation | `SumCase` | §3 ("`case` with arms", "exhaustiveness as its own obligation") |
| Arm bodies, the scrutinee expression and payload argument expressions | `Value`, or the family of the nested form | each nested expression is checked by its own family, under the enclosing clause kind (FR-065 Behavior) |
| `enum` declarations and enum member references | `Value` | FR-091-OQ-1 ruling. No `case` over an enum exists: FR-146 admits `case` over a declared union only |
| Declarations that union payloads name, including records, tuples, `Option` and collections | `Value` | unchanged |

`SumCase` reads only the checked types of `Value` (§1). It has no edge to
`StateModel`, `TemporalTrace`, `ProtocolClause` or `Relation`.

**Construction dispatch.** The FSpec grammar has one qualified reference and
call production. Static resolution, not the parser, decides whether
`U::m(e)` is a union construction, a tuple constructor or a function call.
FSpec states this in shared-grammar.md ("the parser does not duplicate those
token strings into `enum-value`, `tuple-value`, `union-value` and call
alternatives"). S2 therefore builds no construction form. `U::m(e, ...)`
reaches S3 as `Expression::Call` and a nullary `U::m` as `Expression::Name`.
The check core now has `ResolvedTarget` and `resolve_target` in
`fsl-semantics-check/src/check/call_target.rs`. Both the `Call` and `Name`
arms of `Typer::infer_form` call this seam. The `Call` arm supplies
`Application::resolve` as the fallback for non-union targets; the `Name` arm
uses the seam to resolve nullary union members and delegates other names to
`Typer::name`, which continues to resolve enum members.
#187 adds the following:

1. **One `check`-core call-target seam function**, in the module
   `check::call_target` (`fsl-semantics-check/src/check/call_target.rs`). The
   `Call` and `Name` arms each call `resolve_target` once. For `Call`, the
   fallback closure invokes `Application::resolve`; for `Name`, the fallback
   marks a non-union target and the arm then invokes `Typer::name`. The seam
   performs S3 name binding (ADR-011 §1) and returns a closed check-core enum
   distinguishing a union member from the existing `Value` resolution path.
2. **Resolution precedence.** The scope admits several types under one
   name and refuses only an ambiguous use (`check/check.rs:572-591`,
   `check/type_form.rs:124-133`). `q::m` follows that rule:
   - The candidates are the declared unions, declared enums and import
     aliases named `q` that have a member `m`. Ambiguity is decided over
     these candidates, not over the qualifier alone, which is how enum
     members resolve today (`check/check.rs:1375-1402`).
   - Exactly one candidate: `q::m` resolves against it, as a union member,
     an enum member (through `Typer::name`, as today) or an import member
     (through `Application::resolve`, as today).
   - More than one candidate, for example two unions named `q` that both
     declare `m`: `q::m` refuses `ambiguous_declaration`/`ambiguous-name`,
     naming every candidate. Two same-named types exist only on hand-built
     scopes: a single source unit refuses a second declaration of the same
     type name at the assembler, so only a union and an import alias both
     named `q` reach this rule from source.
   - No candidate: `q::m` refuses exactly as an unresolved name does today.

   Every unqualified name resolves exactly as it does today.
3. **Dispatch after the seam function.** Each caller exhaustively matches the
   resolved target with no `_` arm. A union member goes to
   `check::sum_case::construct` in the `Call` arm or is finished as a nullary
   value in the `Name` arm. A non-union `Call` uses `Application::resolve`; a
   non-union `Name` uses `Typer::name`. The seam function and resolved-target
   enum are seam-probe locations (§16.6).

The arm makes one call and holds no logic, so §4.3's thin-arm rule holds.
The resolution sits in the `check` core, not in a family, so no
`Value`→`SumCase` family edge exists. `Application` gains no variant.
`evaluate_declaration` (`fsl-eval/src/value/expression/mod.rs:273-315`) is
the precedent for a seam matching a resolved pair and making one call per
arm. The `Call` and `Name` arms are the only `Value`-owned seam code that
#187 changes.

### 16.3 Identity

Every identity below follows an ADR-013 row. None needs a new identity scheme.

| Object | Identity | Kind (ADR-013 §2) | Owner row |
| --- | --- | --- | --- |
| Union declaration | the checked node id of its (`composite_type`, `union`) node. It is keyed by FSL's `filament.structural-node/v1` preimage with the declaring source's `SourceOwner`, as records and tuples are (FR-092, FR-091-OQ-3). FSpec defines no nominal preimage for it (FR-143, AD-015). | normalized | O-04, O-14 |
| Union member | (union node id, member identifier) (FR-143) | declared | O-06 |
| Kernel member identity | a `VariantId` (QC-15: "`VariantId` (enum and sum)"), computed by FSL from the member identity. Its preimage is SC-G3 (§16.10). | normalized | O-14, C-26, C-30 |
| Union value | the pair (active member identity, payload values in declared position order). Two union values are equal exactly when their active members are equal and each payload position compares equal (FR-143-AC-12). Values of different unions are never equal, even with the same member shape. | semantic | O-13 |
| `case` expression, union construction | an undeclared `expression` node, or a `value` node, keyed by content with no owner (FR-092, FR-093). An admitted `case` has exactly one arm per member of `U`. It lowers its arms in `U`'s declared member order, not in source order, so the arm order in source does not reach the preimage. FSpec FR-440 states this rule (SC-G1). Each source occurrence is keyed by (node id, role, ordinal). | normalized | O-04, O-07 |
| Arm binder | a parameter-like binder scoped to its arm's body. It has no declaration and no wire node beyond its uses. | not an identity | none |

The checked union type node is new. It is a `CheckedTypeNode` variant beside
today's `Sum` (`fsl-semantics-check/src/check/identity.rs:538`). Today's `Sum` is
the enum node, despite its name. Its variant list is `SumVariant{name}`
(`:414`), which has no payload, and it maps to the kernel
`ValueType::Enum(EnumShape)` at `to_kernel_value_type` (`:578`). #187 adds a
separate union variant and leaves the enum path unchanged. How the union
type reaches the kernel is SC-Q1, ruled option (a) (§16.11, ADR-013 OQ-I).

**Round-trip requirements owned by #187.** #187 carries each of these as an
acceptance criterion with a test.

| ID | Requirement |
| --- | --- |
| SC-R1 | A union's node id and every member identity are the same after S4 emission and the I2 read (the `WireNodeId` equals the emitted id), and after replay's S1 to S4 recompile of the identity-addressed source (E9). The replay executor's recompiled package has the same `package_id` as the proved package (O-26). |
| SC-R2 | A presentation-only edit changes no union node id, no `VariantId`, no `case` node id and no `package_id`. Examples are whitespace, comments, and reordering the arms of a `case` (arms lower in member order, per the row above). Renaming a member, adding a member or changing a payload type changes the union's node id. It also changes the identity of every value, expression and function node that names the union (O-04 content addressing). |
| SC-R3 | A kernel union value converts to its v2 `union_value` node spelling (FSpec FR-440) and back without loss (C-07 extended to unions). Argument admission refuses a supplied union value with `invalid_runtime_input`/`wrong-value-kind`, before evaluation begins, in four cases (FR-143): its union node key is not a union of the evaluating package; its `VariantId` is not a member of that union; its payload count differs from the member's declared arity; or a payload value is not admitted by the member's declared position type. Admission walks union payloads for nested references exactly as it walks record slots. Kernel `ValueType::admits` checks only a composite's key (`filament-exact/src/value.rs:221-242`), so these member and payload checks belong to FSL argument admission (`fsl-eval/src/value/expression/mod.rs:176-229`), which reads the type environment. A value that passes admission therefore always matches an arm. |
| SC-R4 | The `VariantId` computed at check time (C-26) and the one computed at argument admission for the same member are equal. A `VariantId` of another union, or of an enum, never selects an arm (C-30 extended). |
| SC-R5 | Two constructions of the same member with equal payloads are equal values. The same member name and payload shape under two different unions give values that are not equal (FR-143-AC-12). |

SC-R1 and SC-R3's wire round trip read the union spelling of FSpec FR-440
and the member key of FSpec FR-441 (SC-G1 to SC-G3). SC-R3's admission
refusals, SC-R2, SC-R4 and SC-R5 are tested in process.

### 16.4 Stage table

Modules are ADR-011 §6.1 layer crates. "Seam forced" names the §5.1 closed
enum whose new variant makes the listed match sites fail to compile until
they have an arm.

| Stage | Change | Module | Seam forced | Blocked by |
| --- | --- | --- | --- | --- |
| S1 | a `union` keyword in the token vocabulary (`fsl-cst/src/token.rs:138`, `vocabulary!`); the `union-decl` production; the expression `case` production. `case` is already a keyword (`token.rs:159`) and the protocol `choice` production uses it (`fsl-cst/src/grammar.rs:1205-1213`). The two productions differ by syntactic context (shared-grammar.md). | `fsl-cst` | none | none |
| S2 | the leading-token kind `Union` (`fsl-forms/src/dispatch.rs:159`, spelling table `:460-472`) with one entry, `sum_case::union_declaration`, in `dispatch` (`:415`); `DeclarationForm::Union(UnionForm)` (`fsl-forms/src/syntax.rs:1496`); `Expression::Case(CaseForm)` (`syntax.rs:253-480`) with `CaseForm { scrutinee, arms: Vec<ArmForm> }` and `ArmForm { member, binders, body, span }`. There is no construction form (§16.2). | `forms` core; new `fsl-forms/src/sum_case.rs` | S2 | none |
| S3 declaration | the assembler's `DeclarationForm::Union` arm (`fsl-semantics-check/src/check/assemble.rs:476-477` region) registers the union in the type environment. `SumCaseFamily: FamilyContract` checks the declaration: duplicate member names, payload type resolution, and the FR-143-AC-13 recursion rule. Payload positions join the existing record and tuple recursion graph, `filament_semantic_value::declaration::TypeEnvironment::check_recursion`, as named edges. That call site is shared code, not a family's internals. | new `fsl-semantics-check/src/check/sum_case.rs`; `check::assemble`; `filament_semantic_value::declaration` | S1 (first real `FamilyKind::SumCase` implementer), S3 | none |
| S3 construction | the `check`-core call-target seam function (§16.2), then `check::sum_case::construct`. The member is resolved against the union, and each payload argument is checked against its declared position type. FR-143's four construction refusals are the existing `CheckCause::IllTyped` with tag `type-mismatch` (§16.5). | `check::sum_case`; the `check`-core call-target seam function; the `Call` and `Name` arms of `Typer::infer_form` | S3 | none |
| S3 `case` | the `Case` arm of `Typer::infer_form` makes one call to `check::sum_case::check_case`. That function is a §4 staged builder with states Scrutinee, then Arms (§16.5). Each arm is a clause with independent meaning (§4.1). | `check::sum_case`; `check` core dispatch arm | S3, S4 | none |
| S3 checked nodes | `NodeKind` is owned by the checked representation in `filament-checked::node`; `fsl-semantics-check/src/check/ir.rs` imports and consumes it. The compiler forces one arm at each existing match over `NodeKind`. `Pre` forced the same sites: `check/check/typing.rs`, `check/lowering.rs` (`Lowering::lower_node`, `:2739`), `check/claims.rs`, `check/facts.rs`, `check/observation.rs`, `ir.rs` children (`:590`) and the evaluator's `Machine::apply` (`fsl-eval/src/value/expression/evaluate.rs:929`). Each forced arm walks children or makes one call into `sum_case`. | `filament-checked` defines the type; the listed check/evaluation sites consume it | S3 | none |
| S3 collection element types | a set, bag or ordered set whose element type contains a union is admitted at S3 and keyed by FSpec FR-144's union row (FR-323): sets and bags in key order, ordered sets in first-occurrence order. The kernel's key arm for a union value produces exactly that key and invents no other order. A union whose payload contains a `Float32` or `Float64` is admitted and keyed by the FR-144 union row over its payload keys (a float by its FR-148 `totalOrder` key), its members being the same member by bit identity of the floats (FSpec FR-144's membership relation). A `Sequence<U>` needs no key and is admitted. | `filament_semantic_value::declaration`; `filament-exact` `key.rs` | none | FSpec FR-144 (SC-G5) |
| S3 requirements | none new. A state clause containing `case` records one `operation-contract` claim, the clause's own, through the state family. A scalar operation application in an arm body is a `Value` claim site found by the existing walk (`check/claims.rs`), which only gains the forced child-walk arm. `SumCaseFamily::requirements()` returns no claim (FR-057; recipe "A note on `requirements()`"). | none | none | none |
| S3 lowering | FR-093 lowering of the union type node, a union construction and a `case` expression to v2 nodes. The distinct owners are `NodeKind` in `filament-checked::node` (checked representation), `NodeTag` in `fsl-semantics-value/src/value/identity.rs:267` (wire vocabulary), and `BodyTerm` in `fsl-semantics-check/src/check/node_key/mod.rs:185` (check-side body-key representation). The lowerer consumes these types and the wire vocabulary `SemanticTerm` and `Operator`; the union member variant is in `fsl-semantics-value/src/value/member.rs:96` region. | `check::lowering`, `check::node_key`, `value::member` | S3, S5 wire totality | FSpec FR-440, FR-441 (SC-G1 to SC-G3, §16.10) |
| S4 | `BodyTerm` remains owned by `fsl-semantics-check::check::node_key`; the package writer consumes it in `BodyNames::of` (`fsl-package-write/src/emit.rs:730-733`; the `BodyTerm::Frame` arm at `:754` is the precedent). `emit_checked` is not the emitter precedent; `BodyNames` supplies the names required by emission. | `package` consumes the check-side type | S3 | SC-G1 |
| I2 | none. `library` exposes exported declarations as data and classifies no node kind (ADR-013 T-2, QC-19). | none | none | none |
| S6a | `case` arm selection and construction. `Machine::apply` gets one arm per new `NodeKind` variant, each making one call into `value::expression::sum_case`. Selection evaluates the scrutinee, selects the arm whose member identity equals the value's active member, binds the payload positionally and evaluates the body (FR-146-AC-11). A scrutinee outcome other than `Completed` propagates unchanged. Argument admission refuses every ill-formed supplied union value before S6a, per SC-R3 (`InputRefusal`, T-4). A checked `case` is exhaustive, so a value that reaches S6a and matches no arm can only come from an FSL defect. That is `Err(InternalFault)`, an S6a invariant break (O-16), and never a refusal. There is no `S6aFamilyKind` variant (§16.6). | new `fsl-eval/src/value/expression/sum_case.rs`; `evaluate.rs`; argument admission in `fsl-eval/src/value/expression/mod.rs` | S3 | finite value-size, storage and case-visit bounds: SC-G4 |
| Route, E7 | none in FSL. No `SumCase` claim requests a kind. For a `value-validity` item whose function body contains `case`, IR decodes the new tag and form at v2 intake and returns an explicit `unsupported` lower arm until an IR form exists. CG `negotiate_*` settles it `unsupported` with a catalog code (§12.1 IR and CG rows, unchanged). | IR, CG | S6 | IR, CG tickets |
| Witness, replay | none while every such item settles `unsupported`. Replay of a function that contains `case` needs no `SumCase` hook: it runs through `ValueFunctionFamily::evaluate`, reached by the `replay` facade (`fsl-replay/src/execute.rs:259`), and the `case` node evaluates inside it. Decoding a union-typed witness argument needs IR `WitnessBinding` support, which arrives with the first backend that proves such an item. §12.1's Witness row is amended to match (§16.6). | `fsl-replay` unchanged | none | IR, CG tickets |

### 16.5 Refusals, oracles and provenance

FR-146 fixes the order of the exhaustiveness obligations and says only the
first failure is reported. FR-146 also checks typing before reachability.

**One refusal per `case`.** The S3 `Typer` fails fast.
`Typer::infer_form` returns `Result<Step, SemanticCheckRefusal>`
(`fsl-semantics-check/src/check/check/typing.rs:613-619`), and a family `check`
returns one refusal (`fsl-semantics/src/family/contract.rs:370-373`). A
`case` therefore yields at most one refusal, and it is the first refusal in
this order:

1. `accept(Scrutinee)` types the scrutinee and resolves its static type to a
   declared union `U`. A scrutinee refusal, including "scrutinee not a
   union", ends the builder: no arm is resolved and `finish` does not run.
2. Each `accept(Arm)`, in source order, resolves the arm's head (its member
   name and binder count) against `U` and records the result: a resolved
   member, `unknown`, or an arity mismatch. Recording a head refuses nothing.
   When the head resolved with the right arity, it types the arm's binders
   from the member's payload types and checks the body. The first body
   refusal is the `case`'s refusal (typing before reachability, FR-146). An
   arm whose head is unknown, or whose arity mismatches, has untyped binders,
   so its body is not checked.
3. `finish` reads only the recorded arm heads, never the arm bodies, so
   §4.2's rule holds: every clause it reads was checked. It runs the four
   FR-146 obligations in FR-146 order and returns the first failure as the
   one exhaustiveness refusal.

This is §4.2's builder with the engine's fail-fast outcome. The builder still
checks each arm with its own clause function and advances in clause order.
It returns the first refusal instead of accumulating them, because the S3
outcome type carries one refusal. A `case` with a refusal emits no checked
node (AD-016 arrow 1).

**Result type.** The grammar gives `case` no result annotation
(shared-grammar.md `case` production). FR-146 checks each arm body against
"the `case` expression's declared result type", which FSpec FR-146 "Case
result type" defines (SC-G6), and FSL types `case` by that rule (FR-318): the expected type the `case`'s
position supplies when that is unique, and otherwise the type inferred from
the arm bodies (one shared type, or `Integer` when every arm body is
`Integer` or an `Int[..]` type). The arm bodies are checked against it in
source arm order (step 2); lowering orders them by member (§16.3), but
checking does not. The first arm body without that type is refused at that
body.

FR-146's text (`:72-74`) can be read as sending an unknown member or a wrong
arity through FR-143's construction refusal. FSpec TC-264 cases E03 and E04
settle both as the obligations `unknown-member` and `arm-arity`, and this
section follows TC-264.

| Behaviour | Owner and stage | Oracle: catalog code and cause | Payload (catalog row) | Locus |
| --- | --- | --- | --- | --- |
| Duplicate arm: two arms name the same member | `SumCase`, S3 `finish`, obligation 1 | `undefined_expression`/`unproved-exhaustiveness`, obligation `duplicate-arm` | `U`'s declaration identity, the arm set, the obligation | the later duplicate arm, the first such pair in source order |
| Unreachable arm | `SumCase`, S3 | the same as the row above | as above | as above |
| Unknown member: the arm names no member of `U`, including a member of another union | `SumCase`, S3 `finish`, obligation 2 | `undefined_expression`/`unproved-exhaustiveness`, obligation `unknown-member` | as above | the first such arm |
| Arm arity: binder count differs from the member's payload arity | `SumCase`, S3 `finish`, obligation 3 | `undefined_expression`/`unproved-exhaustiveness`, obligation `arm-arity` | as above | the first such arm |
| Missing arm (non-exhaustive): the arm set is a strict subset of `U`'s members | `SumCase`, S3 `finish`, obligation 4 | `undefined_expression`/`unproved-exhaustiveness`, obligation `missing-arm` | as above | the `case` expression |
| Scrutinee not a union | `SumCase`, S3 `accept(Scrutinee)`. FR-146 does not name this case. `ill_typed`/`type-mismatch` is FSL's choice: the catalog's nearest code, the one FR-143 uses for a construction naming the wrong shape. | the existing `CheckCause::IllTyped`, tag `type-mismatch` | expected "a declared union", actual type | the scrutinee |
| Arm body not of the `case` result type | the body's family, S3, under FSpec FR-146 "Case result type" above | `ill_typed`/`type-mismatch` | expected and actual type | the body |
| Construction: undeclared member, payload on a nullary member, missing call on a payload member, or wrong argument count | `SumCase`, S3 construction | `ill_typed`/`type-mismatch` (FR-143) | expected and actual shape | the construction expression |
| Union recursion that does not escape | `SumCase` declaration check, through the shared recursion graph. Payload positions are named edges (FR-143), so they enter the `NonEscaping` subgraph and not the `Unnamed` (tuple-position) one. | `ill_typed`, from the existing `DeclarationCause::Recursion { edges: NonEscaping, cycle }` (`filament_semantic_value::declaration`) | the cycle | the union declaration |
| Duplicate member name in one union | `SumCase` declaration check | `ambiguous_declaration`/`ambiguous-name`, from the existing `DeclarationCause::DuplicateMember` (same function) | the member name | the union declaration |
| Stage limit inside a family `check` | `SumCase`, S3 | `StageFailure::Limit(LimitExceeded)`, the node-count limit when the `case` nodes exceed `s3.nodes`, or the stage-local `work_units` limit when the family check reaches its configured counter (§2, T-4), each naming its value and setting. `case` nesting depth is never a limit kind: nesting of any depth is admitted, bounded only by those stage limits (FSpec FR-146; ADR-030 D-1) | the limit record, naming the limit, its value and the setting that raises it (FR-255) | the recorded stage-limit locus |

The unreachable-arm row explains why the table has no separate code for it.
The grammar has no wildcard arm, no guard and no nested pattern. An arm is
therefore unreachable exactly when an earlier arm names the same member,
which is `duplicate-arm`. An arm naming a member of another union is
`unknown-member`. The catalog has no unreachable-arm code and no
wrong-variant code, and O-17 forbids inventing one. The three separate codes
that §3 and §12.1 planned are replaced by this table.

**Cause type.** A new `SumCaseCause` enum in `check::sum_case` holds only
the exhaustiveness refusal: `UnprovedExhaustiveness { union, arms,
obligation: ExhaustivenessObligation }`, where the obligation is one of
`DuplicateArm`, `UnknownMember`, `ArmArity` or `MissingArm`. It has its own
exhaustive `code()` and `tag()` with no `_` arm. It is carried as one boxed
`CheckCause` arm, exactly as `ProtocolAnchorCause` is
(`fsl-semantics/src/check/refusal.rs:19`, `:234`; wired at `:668`, `:884`,
`:926`). `CheckCause::UnprovedDecrease` (`:591`, `:874`) is the catalog
precedent: one `undefined_expression` cause whose payload names the failed
obligation. The scrutinee refusal and the construction refusals reuse
`CheckCause::IllTyped` (`:561`), so each (code, cause) pair has one cause
path. No `Code` variant is added to `fsl-foundation/src/diagnostic.rs`.

**Provenance.** Every refusal's locus is a `filament_semantic_value::location::ExpressionLocation` resolved through
the unit's S2 form spans to `Locus::Region` (O-12, T-5, FR-096). `ArmForm`
and `CaseForm` therefore carry their spans. Each `case` and construction node
records its occurrences (O-07). A replayed evaluation of a function body that
contains `case` reports the failing node's occurrence key through the v2
source map (C-14).

### 16.6 Exhaustive core dispatch

The §5.1 closed seams are the extension points #187 uses. All but the last
row exist today:

| Seam | Where it is today | What #187 adds |
| --- | --- | --- |
| S1 `FamilyKind` | `fsl-semantics/src/family/mod.rs:90`. `SumCase` is already a variant (`:96`). Its one match is `catalog_code_prefix` (`:124-149`, prefix `"sum-case"` at `:128`), beside the const prefix-distinctness assertion (`:198-219`). `S6aFamilyKind::family` (`fsl-eval/src/value/expression/s6a/mod.rs:121-137`) maps the S6a kind to `FamilyKind` and does not match over `FamilyKind`. | the first `FamilyContract` implementer for `SumCase`. `FamilyKind` gets no new variant, so no S1 site changes. |
| S2 `LeadingTokenKind`, `Expression`, `DeclarationForm` | `fsl-forms/src/dispatch.rs:159`, `:415`; `fsl-forms/src/syntax.rs:253-480`, `:1496` | `Union`, `Expression::Case`, `DeclarationForm::Union` |
| S3 `NodeKind` | imported and matched in `fsl-semantics-check/src/check/ir.rs:294`; the enum definition is in the checked representation | the construction and `Case` variants |
| S4 family causes | `CheckCause::code` (`fsl-semantics/src/check/refusal.rs:868`) | the boxed `SumCaseCause` arm and its own `code()` |
| resolved-target kind and the call-target seam function (§16.2) | `ResolvedTarget` and `resolve_target` are defined in `fsl-semantics-check/src/check/call_target.rs`; `Typer::infer_form` consumes them in its `Call` and `Name` branches. The call branch falls back to `Application::resolve`, and the name branch falls back to `Typer::name`. | the closed enum, its union-member variant, and exhaustive caller matches with no `_` arm under the §5.1 lint rules |

The **representative variant mechanism** that validates these seams exists
and is test-only. It is the FR-063 seam probe. Each S1 to S4 enum carries a
`#[cfg(seam_probe)]` (or `seam_probe_forms`) `__SeamProbe` variant.
`xtask seam-probe` builds with those cfgs and compares the rustc E0004
locations against `checked_in_locations()` (`xtask/src/seam_probe.rs:179-251`,
15 entries). It already proves that a new variant of `FamilyKind`,
`LeadingTokenKind`, `Expression`, `NodeKind` or `CheckCause` fails to compile
at every listed seam, including `Typer::infer_form`, `Lowering::lower_node`,
`Machine::apply` and `fsl-forms` `dispatch`. It proves nothing about sum/case
semantics. It is the mechanism #187's new variants pass through, and it does
not claim #187 complete.

#187 adds these seam-probe items:

- a `SeamLocation` for the new `sum_case` family match functions, and for
  `SumCaseCause::code` if that function matches over an enum of its own;
- a probe variant on the resolved-target kind, and a `SeamLocation` for the
  call-target seam function;
- the resolved-target kind in `closed_enums_carry_no_non_exhaustive_attribute`
  (`xtask/src/seam_probe.rs:1122`).

**S6a.** `SumCase` gets no `S6aFamilyKind` variant, and `SumCaseFamily` does
not implement `ReferenceEvaluation`. `S6aFamilyKind` is the kind of a
declaration that `CheckedPackage::call` or `evaluate_clause` evaluates
(`fsl-eval/src/value/expression/mod.rs:273`, `:417`, `:471`). A union
declaration is not such a declaration. `case` and construction are
expressions, and they evaluate inside the node machine of the enclosing
`Value` function or clause (§16.4 S6a row). This applies §2's #214 rule: a
contract part that nothing can legitimately construct is left out, not
stubbed. It corrects §2's sentence "and `evaluate` at S6a for every family
except `Relation`". The families with an S6a declaration kind are the ones
whose declarations are called or selected. Today those are `Value` and
`ProtocolClause` (`s6a/mod.rs:102-108`). Reopen condition: a `SumCase`
declaration that the run entry selects by name.

### 16.7 Allowed change set for #187

#187's change set has four parts. A change outside them is a defect in this
mapping and reopens #221. A change inside the Excluded list below always
reopens #221.

1. **Family modules and seam code:** the paths in the table.
2. **Compile-forced arms.** An arm that the compiler forces, in any file of
   the crates in the table, because of the new variants of
   `LeadingTokenKind`, the CST `Production` inventory, `Expression`,
   `DeclarationForm`, `NodeKind`, `CheckedTypeNode`, `CheckCause`, the
   resolved-target kind or the kernel `Value`. Each such arm walks children,
   passes a value through, refuses explicitly, or makes one call into
   `sum_case`. It holds no sum/case semantics of its own. This covers the
   exhaustive walks named in the table and any the compiler finds beyond
   them.
3. **Tests and evidence:** each crate's `tests/`, unit-test modules, and
   `xtask/src/seam_probe.rs`.
4. **Specification and docs:** #187's own FR and TC files, their rows in
   `spec/spec.md`, and `docs/native-error-codes.md` if
   it lists causes.

| Crate | Paths | Nature |
| --- | --- | --- |
| `fsl-cst` | `token.rs` (the `union` keyword); `grammar.rs` (`union-decl` and expression `case`); `cst.rs` (the `Production` inventory). The expression production takes a name distinct from the protocol `Production::Case` (`grammar.rs:1206`), because the two share only the `case` keyword. | S1 productions |
| `fsl-forms` | new `sum_case.rs`; `dispatch.rs` (one kind, one entry, one table row); `syntax.rs` (the `Case`, `CaseForm`, `ArmForm`, `Union` and `UnionForm` variants and types); `value.rs` (its CST-to-`Expression` builder builds `Expression::Case`, as it builds `Expression::If`, and its exhaustive `Production` matches get forced arms); `lib.rs` (the module) | S2 family module and forms-core variants |
| `fsl-semantics` | new `check/sum_case.rs`; `check/mod.rs` (the module and the family wiring); new `check/call_target.rs`, a `check`-core module declared in `check/mod.rs`, holding the call-target seam function and the resolved-target enum (§16.2); `check/assemble.rs` (the `Union` arm); `check/identity.rs` (the union `CheckedTypeNode` variant and its `to_kernel_value_type` arm); `check/check/typing.rs` (the `Case` arm, and the `Call` and `Name` arms per §16.2); `check/check.rs` (the scope member index, so the seam function can see union members); `check/ir.rs` (the `NodeKind` variants and children); `check/checked_dispatch.rs` (its FR-151 `Expression` rewrite gets a forced `Case` arm, which renames inside the scrutinee and the arm bodies but never renames an arm binder); `check/family.rs` (forced `Expression` walk arms only; `Application` is unchanged, §16.2); the forced `NodeKind` arms in `check/lowering.rs`, `check/lowering/*`, `check/claims.rs`, `check/facts.rs` and `check/observation.rs`; `check/refusal.rs` (the boxed `SumCaseCause` arm); `check/region.rs` (the locus arm); `check/node_key/mod.rs` and `value/member.rs` (wire vocabulary, with the §16.10 proposed spelling); `filament-semantic-value/src/declaration.rs` (the union in the type environment, in `check_recursion`, and in the collection element rule of §16.4) | S3 family module, seam code and compile-forced arms |
| `fsl-package` | `emit.rs` (`BodyNames::of` arms); any forced arm in `emit/*` | S4 arm |
| `fsl-eval` | new `value/expression/sum_case.rs`; `value/expression/evaluate.rs` (the `Machine::apply` arms); `value/expression/mod.rs` (union argument admission, SC-R3) | S6a arms and admission |
| `filament-exact` | per SC-Q1 option (a) (ADR-013 OQ-I): the union value shape and its admission, equality and key arms (`value.rs`, `equality.rs`, `key.rs`; the key arm yields no key, §16.4) | kernel value |
| `fsl-replay`, root crate | only compile-forced arms (part 2), for example value conversions in `fsl-replay/src/execute.rs` and `spine/call.rs` | compile-forced |
| docs | `docs/family-migration-recipe.md` is amended by this PR (§16.6), not by #187 | none for #187 |

SC-Q1 is ruled (a) (ADR-013 OQ-I): unions join the record and tuple
composites in the type environment, so every exhaustive match over the
composite shape gets a forced arm under part 2. Those matches are in
`family/requirements.rs`, `check/lowering.rs`, `fsl-eval` `evaluate.rs` and
`fsl-package` `emit/extent_agreement.rs`.

**Excluded.** #187 changes no `StateModel`, `TemporalTrace`,
`ProtocolClause` or `Relation` family module:

- `check/state_clause.rs`, `check/protocol_clause/`,
  `check/lowering/state*`;
- `s6a/protocol_clause.rs`;
- `model/*`;
- the root crate's `temporal`, `state` and `protocol_artifact`;
- `fsl-route`.

It adds no `S6aFamilyKind` variant, no `FamilyKind` variant, no `Code`
variant and no capability kind. It changes no FSpec file. The FSpec items in
§16.10 are FSpec's.

**M-6e.** No SEAM-2 code implements sum types or `case`. The `case` in
`xtask/src/merge_gate_recipe/roots.rs:84` and `src/parser/composed/protocol.rs`
is the protocol `choice` guard, a `ProtocolClause` concern. The M-6e exit
criterion that #221 adds (lane deletions above) therefore deletes nothing in
#187's PRs, and #187 must not delete protocol `choice` code.

### 16.8 Test ownership in #187

Every test below belongs to #187. None belongs to #221. Each row is bounded
to the named cases.

| Class | Cases | Stage | Oracle |
| --- | --- | --- | --- |
| Positive | a union with nullary and payload members; a recursive union that escapes (`union Tree { Leaf, Node(Integer, Option<Tree>, Option<Tree>) }`, FR-143); construction of a nullary and of a payload member; `case` selecting each member of a two-member union; a nested `case` in an arm body; `case` inside a state clause body and inside a `decreases` measure, each under its clause kind (FR-065-AC-5 pattern) | S2 to S6a | the checked node, then `Completed` with the expected value |
| Adverse, resolution | on hand-built scopes only (a single source unit refuses a second declaration of the same type name at the assembler): `q::m` where a union and an enum named `q` both declare `m`, and where two unions named `q` both declare `m`, each refusing `ambiguous_declaration`/`ambiguous-name` with every candidate named; and two unions named `q` where only one declares `m`, which resolves to that one; as source: `q::m` where a union named `q` declares `m` and an import alias `q` exports `m`, refusing the same way | S3 | §16.2 precedence |
| Adverse, exhaustiveness | one `case` per obligation (`duplicate-arm`, `unknown-member` naming a member of a second union, `arm-arity`, `missing-arm`); one `case` that violates two obligations at once (`duplicate-arm` and `missing-arm`), asserting only `duplicate-arm` is reported (FR-146 order); an `unknown-member` arm whose body is ill-typed, asserting only `unknown-member` (its body is not checked) | S3 | §16.5 rows, with payload and locus |
| Refusal order | one `case` with an ill-typed body in a resolved arm and a missing arm, asserting only `ill_typed` at that body (typing first); a scrutinee that is not a union, followed by arms naming unknown members, asserting only the scrutinee's `ill_typed` (a scrutinee refusal ends the builder) | S3 | §16.5 "One refusal per `case`" |
| Adverse, typing | a scrutinee of enum type and one of `Integer`; an arm body of the wrong type | S3 | `ill_typed`/`type-mismatch` |
| Adverse, construction | FR-143's four construction refusals, one case each | S3 | `ill_typed`/`type-mismatch` at the construction |
| Adverse, declaration | `union L { Nil, Cons(Integer, L) }` (does not escape) refuses `ill_typed`, and the same union with `Option<L>` is admitted (AD-015 decision row); a union declaring one member name twice refuses `ambiguous_declaration`/`ambiguous-name` | S3 | §16.5 declaration rows |
| Adverse, parse | a `case` whose scrutinee is an unparenthesized record value is not parsed as a scrutinee; the parenthesized form parses (shared-grammar.md `case` rule) | S1 | parse diagnostic, and the admitted form |
| Collections | `Set<U>`, `Bag<U>` and `OrderedSet<U>` of a union are admitted and keyed by the FR-144 union key (sets and bags in key order, ordered sets in first-occurrence order); a union with a float payload is admitted and keyed by its payload keys; `Sequence<U>` is admitted (§16.4, FR-323) | S3 | §16.4 collection row |
| Limits | a `case` nested 1,000 levels deep is admitted under the default limits; a nested `case` fixture of N nodes checked with `s3.nodes` at N - 1 returns `StageFailure::Limit` with the node-count kind, bound N - 1, count N and setting `s3.nodes`, and the same fixture at N is admitted (FR-062-AC-7 pattern). No outcome names a nesting-depth limit | S3 | §16.5 limit row |
| Adverse, admission | one supplied union argument for each SC-R3 refusal case: a foreign union key, a non-member `VariantId`, a wrong payload count, and a payload of the wrong type; and a union payload holding a dangling reference, refused by the reference walk | argument admission | `invalid_runtime_input`/`wrong-value-kind` before evaluation begins |
| Builder | out-of-order clause submission refuses with a clause-order refusal, and in-order submission admits (recipe item 2); diagnostic order by builder state, then source position | S3 | §4.2 |
| Evaluation | `case` on each member with payload binding (FR-146-AC-11); a scrutinee that evaluates `Undefined` propagates `Undefined`; an injected invariant break yields `InternalFault` (§16.4 S6a row), not a refusal | S6a | O-16 categories |
| Identity | SC-R2 (including the `case` node id under arm reordering), SC-R4, SC-R5 and SC-R3's admission half in process; SC-R1 and SC-R3's wire half over the FSpec FR-440 spelling (SC-G1, SC-G2) | S3, S4, E9 | §16.3 |
| Seam probe | `xtask seam-probe` passes with the §16.6 additions | build | FR-063 |
| Wire totality | every new `NodeKind` variant has a lowering and emitter arm; every `SumCaseCause` variant has a catalog code with no `_` arm (recipe item 4) | S3, S4 | C-03, C-15 |
| FSpec cases | the cases of FSpec TC-262 (construction and equality), TC-263 (recursion), TC-264 (exhaustiveness obligations) and TC-265 (evaluation). Where FSpec publishes vectors for them, they run over `FSPEC_DIR` like the existing conformance targets (`Makefile:120-181`). Otherwise they are FSL tests citing those TCs. | S3, S6a | FSpec |
| Downstream `unsupported` | one `value-validity` item whose function body contains `case`, settled `unsupported` with its catalog code by the IR and CG arms (§12.1 "one downstream `case` item settling `unsupported`") | E7 | FR-331 disposition |

There is no backend-absence corpus case: `SumCase` requests no capability
kind (recipe item 5; FR-057).

### 16.9 Compatibility and versions

Prerelease with no users. There is no compatibility layer, migration,
fallback reader or deprecation window (ADR-011 §7.3 "Compatibility
disposition: none"; ADR-013 §5).

- **Packages that predate unions.** A package with no union declaration
  emits the same v2 nodes, the same node ids and the same `package_id` as
  before #187. Adding a node kind to the vocabulary changes no existing
  node's preimage. Nothing is read, converted or regenerated.
- **The v2 wire.** FSpec revises the v2 node-kind set in place while v2 is
  prerelease, with no version bump (ADR-013 O-14, QC-19; §12.1 FSpec wire
  row). A reader built before the union spelling refuses a union node as an
  unknown node kind, with a named code. That rule is the owner ruling recorded
  in §9 (the v2 reader row) and in §12.1's FSpec wire row; FSpec itself has no
  unknown-node-kind code yet (ADR-013 QC-19). That refusal is the whole
  treatment.
- **Editions.** Unions and `case` are `1-draft` forms (`fsl_cst::EDITION`,
  `fsl-cst/src/lib.rs:38`). The `0-draft` native lane gets nothing; it
  retires under M-6c. There is no per-feature edition gate.
- **Profiles.** FSpec FR-143 "Value profile" admits a union under the
  value-profile selections that admit records and tuples (SC-G7), and FSL
  uses exactly those selections, with the same profile identity.
- **Catalog.** `unproved-exhaustiveness` is in the catalog.

### 16.10 FSpec rules §16 relies on

FSpec owns the wire and the language text (ADR-013 R-02). §16 relies on
these FSpec requirements, and FR-313 and FR-316 to FR-324 cite them.

| ID | FSpec requirement | Used by |
| --- | --- | --- |
| SC-G1 | FSpec FR-440 (union, union construction and `case` nodes) | S3 lowering, S4 emission, SC-R1, a downstream `case` item settling `unsupported` |
| SC-G2 | FSpec FR-440 (`union_value` nodes; the `case` application) | the union member on the wire, C-18 for unions, SC-R3 |
| SC-G3 | FSpec FR-441 (union member key) | the kernel carrier of member identity, a retyped `VariantId` (SC-R4) |
| SC-G4 | FSpec FR-143 (construction bounds) and FR-146 (`case` bounds) | finite owner-specific value-size, storage and discrete construction/`case` visit bounds |
| SC-G5 | FSpec FR-144 (union canonical key) | union values as set, bag or ordered-set elements (FR-323, §16.4) |
| SC-G6 | FSpec FR-146 "Case result type" | the `case` result type (FR-318, §16.5) |
| SC-G7 | FSpec FR-143 "Value profile" | union admission under the value profile (FR-324, §16.9) |

Where the IR cannot decode the FSpec FR-440 spelling, S4 omits each union
node with `UnsupportedForm`, together with every node that names it (§2
"Packaging"). The emitter never writes a partial body. SC-R1, SC-R3's wire
half and a downstream `case` item settling `unsupported` read the FR-440
spelling (FR-320).

### 16.11 Owner ruling

| ID | Question | Options | Ruling |
| --- | --- | --- | --- |
| SC-Q1 | How does the union type reach the kernel? ADR-013 O-14 says the kernel `ValueType` gains one sum shape whose variants are opaque `VariantId`s. The kernel implemented that sum shape as the enum-only `EnumShape` (`filament-exact/src/value.rs:87`). FSpec accepted AD-015 after ADR-013, and FR-143-AC-13 admits recursive unions (`Tree`). An inline shape that holds each member's payload `ValueType`s cannot represent a recursive union. The kernel already solves this for records and tuples: `ValueType::Composite(NodeKey)` (`value.rs:175-206`) with `Value::Composite(CompositeValue { declaration: NodeKey, slots })` (`value.rs:767`). | (a) The union type is `ValueType::Composite(union node key)`, and its member list lives in the layer-3 type environment, as for records. `Value` gains one union variant carrying the union node key, the active member's `VariantId` and the payload values. The key lets admission check SC-R3's foreign-union case, as `CompositeValue.declaration` does for records. (b) An inline sum shape per O-14, with union recursion refused until the kernel gains named-type indirection. That contradicts FR-143-AC-13. | (a), ruled by the ADR-013 owner on 2026-09-29 (ADR-013 §8 OQ-I). O-14's original "inline sum shape" decision predates FSpec's acceptance of AD-015/FR-143-AC-13 (recursive unions), which an inline shape cannot represent — this is not a preference between two working designs, (b) is incompatible with an accepted spec requirement that postdates the original decision. Option (a) reuses the kernel's existing record/tuple precedent, so it introduces no new kernel invariant, and the blast radius is compile-forced arms for one new `Value` variant in RT and CG, nothing else. The ruling authorizes #221 to reopen the O-14 cell it amends (ADR-013 Status, OQ-I). |

These parts of §16 are written for option (a), now settled:

- SC-R3's foreign-union admission check, which needs the union node key in
  the value;
- the §16.4 S6a row's argument admission and the §16.7 `filament-exact` row;
- unions join the type environment's composites, which decides the shared
  `check_recursion` graph (§16.4) and the extra forced composite-shape arms
  (§16.7);
- the kernel key arm of §16.4's collection row.

Nothing else in §16 depended on it.

## Consequences

- #212 can apply scenario 2 (sum type and case) and scenario 3 (protocol
  clause with a frame) against §12.1 and §12.2, scenario 5 (unbounded proof
  request) against §1.1 and §7.2, and scenario 7 (a backend without syntax or
  checking authority) against §6, §7 and §12.3.

| #212 scenario | Evidence |
|---|---|
| 1 exact scalar operator | §3 `Value` row (operator-ineligible cause) and §4.3 thin seam: one `Value` family arm per operator, the kernel operation in `filament-exact`, IR `Operator` and RT exact op arms; seam probe at S2 and S3 |
| 2 sum type and case | §16.8 tests (refining §12.1); seam probe at S1–S4 (§16.6) |
| 3 frame clause | §12.2 tests; seam probe at S2 and S3 |
| 5 unbounded proof request | CG `negotiate_*` tests: `requires-bound` with an available bound, `unsupported` (warned) without one, `supported` only for a bounded extent; the bound round trip from IR `KaniOutcome` to the FR-331 record |
| 6 nested counterexample replay | §8 Witness and Replay rows: the O-25 witness, O-26 request and O-27 result (#231); replay through the family `evaluate` hook keyed by `QualifiedName` |
| 7 new backend | §12.3 touch set; a metamorphic test that the checked package has the same bytes with and without the new descriptor registered; the ADR-011 layer check that `check` and the family modules (layer 3) do not depend on `route` (layer R) |

- A new family or form costs one family module plus compiler-forced arms. A
  new backend costs one descriptor plus one CG `negotiate_*` arm and its
  runner. Neither edits the checker.
- The checked package does not vary with installed backends, so the same
  package is reproducible across machines.
- The five production string-dispatch sites and the composed-linker
  negotiation are removed, not kept beside the typed paths.
- An ambiguous request settles `invalid-request`. Callers with two matching
  backends name one.

## Alternatives Considered

- **Open plug-in families behind `dyn FamilyContract`, registered at link
  time.** Rejected. Adding a variant would no longer fail the build, and
  dispatch would depend on registration and ambient state, which #210
  forbids.
- **One visitor that walks the whole grammar per stage.** Rejected. It is the
  monolithic routine the handoff rule forbids; clause order and diagnostics
  would be testable only through complete constructs.
- **Dispositions settled by the registry, or by a negotiator in each backend
  repository.** Rejected. Either adds a second negotiation point beside CG
  `negotiate_*`, which AD-016 and agent-ix/filament-specification#133 forbid.
- **Candidates matched on (capability kind, mode).** Rejected. An unbounded
  claim would find no bounded-only backend, so no path would settle
  `requires-bound`.
- **Selection inside the checker.** Rejected. It makes the checked package
  depend on installed backends and contradicts AD-016's language-only
  admission.
- **First-registered backend wins on ambiguity.** Rejected. It is dispatch on
  registration order.
- **Fall back to another backend when the selected tool is absent.**
  Rejected. It turns runtime availability into a hidden change of the proof
  claim, and the program forbids fallbacks.
- **Treat unbounded mode as a seventh family.** Rejected. Every family can
  have unbounded claims, so extent is data of the requirement, not an
  ownership unit.
