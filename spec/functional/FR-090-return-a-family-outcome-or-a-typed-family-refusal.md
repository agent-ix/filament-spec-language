---
id: FR-090
title: "Return a family outcome or a typed family refusal from S6a evaluation"
type: FR
relationships:
  - target: ix://agent-ix/filament-spec-language/US-013
    type: implements
  - target: ix://agent-ix/filament-spec-language/ADR-013
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/ADR-012
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/ADR-011
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/FR-062
    type: traces_to
  - target: ix://agent-ix/filament-exact/FR-090
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/FR-068
    type: traces_to
---
# FR-090: Return a family outcome or a typed family refusal from S6a evaluation

## Description

ADR-011 S6a reference evaluation SHALL return
`Result<Evaluation<T>, InternalFault>`, where
`Evaluation<T> { outcome: FamilyOutcome<T>, location: Option<filament_semantic_value::location::ExpressionLocation>,
losses: Vec<LocatedLoss> }` is a layer-E `filament-eval` type
([FR-401](FR-401-host-the-evaluation-interface-in-the-filament-eval-leaf.md)) and `T` is
the evaluated family's `ReferenceEvaluation::Observed`. `CheckedPackage::call`
and `CheckedPackage::evaluate` return `Evaluation<Value>`, written
`Evaluation`: `FamilyOutcome<Value>` beside the location and the losses.
The public `fsl_eval::value::ApplicationObservation` passed to checked
function-body evaluation SHALL expose that same evaluation's outcome and
losses, the kernel Cursor's stream-ordinal range and W/R/P sums for the
operation, and the account's scalar-size counters. W/R/P are operation
intervals; scalar-size counters are account-wide values with the v2
high-water or cumulative meaning assigned by FSpec #1126. FSL SHALL NOT
derive interval size maxima by subtracting account snapshots. FR-397 defines
the ordered charge points for IEEE evaluation. The observation does not
redefine the v2 schedule or counter semantics.

Per-event evidence remains required where an acceptance criterion names
individual admitted and denied charge requests. Because a Cursor snapshot
does not expose those events, the kernel SHALL provide a bounded observer
seam that reports each event in stream order, including its descriptor,
admission result and requested amounts. The seam SHALL retain a complete
event whole or omit it whole, and report truncation and the admitted prefix;
FSL SHALL NOT reconstruct these records from Cursor deltas or diagnostic
logs. Ordinary evaluation SHALL NOT enable event capture. Caller-owned
observer data displaced by a requested capture SHALL be returned intact,
including when truncated or when evaluation fails.
`FamilyOutcome` is a layer-E `filament-eval` type with exactly two variants:
`Evaluated(filament_exact::Outcome<T>)`, which carries the kernel evaluation
outcome unchanged, and `FamilyEvaluated(FamilyResult)`, which carries a
family-owned evaluation-time result. `FamilyResult` is a layer-E type with
exactly three variants: `Refused(Box<dyn CatalogCoded>)`, category
`refusal`; `Undefined(Box<dyn UndefinedCoded>)`, category `undefined`; and
`Incomplete(Box<dyn IncompleteCoded>)`, category `incomplete`. The incomplete
cause retains its shared catalog code and fields plus its optional source
occurrence index, and remains distinct from kernel meter exhaustion.
`CatalogCoded` and `UndefinedCoded` are SV `catalog` traits; `IncompleteCoded`
is the SV `incomplete` trait. A family's invariant identity is ADR-013 T-4's
type in SV `catalog` (`filament_semantic_value::catalog::InternalFault`). At
FSL-owned evaluation boundaries that can retain a concrete source error, FSL
returns its own `diagnostic::FaultEnvelope`, which stores that SV identity and
an optional source error and exposes the latter through `std::error::Error::source`.
The envelope does not derive its stable stage or invariant from the source's
display text. A family's `evaluate` hook returns
`Result<EvalOutcome<T>, InternalFault>`, where `EvalOutcome` is a layer-E type
with exactly two variants: `Kernel(Outcome<T>)` and `Family(FamilyResult)`.

S6a's input type SHALL admit no `Relation` declaration. The S6a family kind,
the closed `check`-core enum the S6a seam dispatches over, has one variant
per family that implements `ReferenceEvaluation` and no `Relation` variant.
S6a's other entry, `CheckedPackage::evaluate`, takes a `CheckedExpression`,
which is not a `Relation` declaration. So no S6a result exists for a
`Relation` declaration and no family-dispatch refusal is representable.

The evaluation-time `wrong_snapshot` cause (`WrongSnapshotCause`) and the
model-query refusal SHALL reach an S6a caller in
`FamilyOutcome::FamilyEvaluated(FamilyResult::Refused(_))`, carrying their own
catalog codes. `PreconditionFalse` and the absent lookup key SHALL reach an
S6a caller in `FamilyOutcome::FamilyEvaluated(FamilyResult::Undefined(_))`,
carrying the undefined reasons `precondition-false` and `absent-key`. None of
the four is a variant of the kernel `Refusal` or `Undefined`.

An `allInstances<T>` result that is incomplete because its admitted
population has no declared member type to which `T` conforms SHALL reach
the S6a caller as
`FamilyOutcome::FamilyEvaluated(FamilyResult::Undefined(_))`, with undefined
reason `incomplete-closure`. Its structured fields SHALL name queried type
`T` and `uncovered_subtypes` equal to `[T]`, the minimal witness that no
declared member type covers the query. Declaring `T` itself or any supertype
of `T` as a member type resolves this subtype-closure incompleteness. At the
contract boundary (FSpec FR-153-AC-14) the same undefined record is reported with
the code `incomplete_population` and the cause `unclosed-subtypes`: the record
exposes them as a projection of its reason `incomplete-closure`, derived and not
stored, so a consumer that reads a catalog code reads these and a consumer that
reads the family result reads the reason. This is
a family-owned undefined result, not `FamilyResult::Incomplete`, and it carries
no partial collection. Object closure is established
at admission under FR-084; an object-closure failure admits no binding and
is not an S6a query result.

This requirement carries testable criteria for decisions already taken:

- ADR-013 O-16: the three outcome families, the S6a result type, the
  `FamilyOutcome` and `FamilyResult` shapes, the owner ruling on
  FR-090-OQ-1 (QSL-174) that places the family evaluation causes in
  `FamilyOutcome::FamilyEvaluated`, the owner ruling on FR-090-OQ-2
  (QSL-174) that S6a's input type admits no `Relation`, and the owner ruling
  on FR-090-OQ-3 (QSL-174) that `Evaluation` carries the location and the
  loss records beside the `FamilyOutcome`.
- ADR-013 O-17: each cause type has one exhaustive `catalog_code()` with no
  `_` arm, and a fixed O-16 category.
- ADR-013 T-4: `InternalFault` names the stage and the violated invariant,
  maps to category `internal failure`, and is never a `Refusal`.
- ADR-013 T-6: `WrongSnapshotCause` leaves the kernel `Refusal` and becomes
  an evaluation cause, with its own `catalog_code()`, of `ProtocolClause`,
  the family that owns `Pre`; family causes are never kernel causes;
  `diagnostic::Code` leaves the kernel `Refusal`.
- ADR-011 §2.2, §2.3 and §6.1: the S6a signature, the E6 row that carries
  `Evaluation.location`, the E6 row that refuses bad arguments at admission
  before S6a (`CheckedPackage::call` returns
  `CallFailure::Input(InputRefusal)`), and the layer-E row that places
  `FamilyOutcome`, `FamilyResult` and `EvalOutcome` in `filament-eval`.
- ADR-012 §2, §3, §5.1 S1 and §13.5: every family except `Relation`
  implements `ReferenceEvaluation`, whose hook returns
  `Result<EvalOutcome<Observed>, InternalFault>`; a kernel `Outcome`'s
  category follows O-16's evaluation column, and a `FamilyResult` is
  `refusal`, `undefined` or `incomplete`; S6a dispatches over the families that implement
  `ReferenceEvaluation`, so `Relation` has no S6a arm.

## Inputs

- An S6a family kind, a checked declaration identity of that family, the
  family's evaluation environment (for `Value`, the checked package, the
  caller's object environment and argument values) and a
  `filament_exact::Meter`.
- For a clause expression (a postcondition, an invariant or another checked
  expression that is not a function declaration): the checked package, the
  `CheckedExpression`, its argument values, the caller's object environment
  and a `filament_exact::Meter`, passed to `CheckedPackage::evaluate`.
- For argument admission: the caller's argument values, including
  `Value::Population(PopulationId)` arguments.
- For the `wrong_snapshot` path: a postcondition whose `pre(..)` reads a
  `Value::Population` argument admitted through `admit_binding`, which
  attaches no pre anchor.
- For the model-query path: an `allInstances<T>(p)` or `lookup<T>(p, r)`
  query that `model::population` refuses with a `ModelRefusal`.
- For the `precondition-false` path: an FR-151 dispatched call
  `receiver.member(args)` whose selected method's effective precondition
  evaluates to `false`.
- For the `absent-key` path: a `lookup<T>(p, r) absent undefined` query
  (FR-153) whose reference `r` names no member of the population bound to
  `p`.

## Outputs

- `Ok(e)`, where `e` is an `Evaluation` whose `outcome` is one of:
  - `FamilyOutcome::Evaluated(outcome)`, where `outcome` is a
    `filament_exact::Outcome<Value>`;
  - `FamilyOutcome::FamilyEvaluated(FamilyResult::Refused(cause))`, where
    `cause.catalog_code()` is the family cause's catalog code;
  - `FamilyOutcome::FamilyEvaluated(FamilyResult::Undefined(cause))`, where
    `cause.undefined_record()` is the family cause's `UndefinedRecord`: its
    undefined reason and that reason's catalog payload;
  - `FamilyOutcome::FamilyEvaluated(FamilyResult::Incomplete(cause))`, where
    `cause` retains its `IncompleteCoded` catalog code, catalog fields and
    optional occurrence index. This is distinct from
    `FamilyOutcome::Evaluated(Outcome::Incomplete(_))`, which represents meter
    exhaustion.
- `e.location`, the `filament_semantic_value::location::ExpressionLocation` of the node at which an evaluation that
  did not complete stopped. A root `function.call` charge denied or cancelled
  after successful Begin carries the checked body root location
  (FR-262-AC-13). A completed evaluation carries `None`. A refusal raised
  before any node runs without an established root call site, such as the
  FR-380-AC-7 population-bound refusal, also carries `None`.
- `e.losses`, the loss records of the operations a completed evaluation
  performed, in evaluation order; empty unless `e.outcome` is
  `FamilyOutcome::Evaluated(Outcome::Completed(_))`.
- `Err(InternalFault)` when an S6a invariant breaks.
- From `CheckedPackage::call` and `CheckedPackage::evaluate`, S6a's
  `Ok(e)` unchanged, `Err(CallFailure::Input(InputRefusal))` for an argument
  refused at admission, before S6a, and
  `Err(CallFailure::Fault(InternalFault))` for an S6a invariant break.
- `FamilyResult::Refused` carrying catalog code `wrong_snapshot` with the
  `WrongSnapshotCause` cause tag, or `ModelRefusal::catalog_code()`, for the
  `wrong_snapshot` and model-query paths above; `FamilyResult::Undefined`
  carrying reason `precondition-false` or `absent-key` for the
  `precondition-false` and `absent-key` paths, or `incomplete-closure` for
  an `allInstances<T>` query whose admitted population does not cover every
  effective subtype of `T` (including queried type `T` and every uncovered
  effective subtype).

## Behavior

### S6a returns one of three results

The S6a seam SHALL dispatch on the S6a family kind, which has one variant
per family implementing `ReferenceEvaluation` and no `Relation` variant, with
one hand-written arm per variant and no `_` arm (ADR-012 §5.1 S1). Each
arm SHALL call its family's `evaluate` hook, whose design-level shape is

```text
fn evaluate(checked: &Self::Checked, env: &mut EvalEnv, meter: &mut Meter)
    -> Result<EvalOutcome<Self::Observed>, InternalFault>;

enum EvalOutcome<T> {
    Kernel(Outcome<T>),     // the kernel evaluation outcome
    Family(FamilyResult),   // a family-owned refusal, undefined or incomplete result
}
```

The arm SHALL pass each hook result through unchanged:
`Ok(EvalOutcome::Kernel(o))` becomes `Ok(e)` with `e.outcome` equal to
`FamilyOutcome::Evaluated(o)`, `Ok(EvalOutcome::Family(r))` becomes `Ok(e)`
with `e.outcome` equal to `FamilyOutcome::FamilyEvaluated(r)`, and
`Err(fault)` becomes `Err(fault)`. The kernel outcome's category follows
O-16's evaluation column (ADR-012 §13.5, Q210-3); the seam does not rewrite
it. This holds for every arm. The three results are an `Evaluation` whose
`outcome` is `FamilyOutcome::Evaluated`, an `Evaluation` whose `outcome` is
`FamilyOutcome::FamilyEvaluated`, and `Err(InternalFault)`.

The hook has its own `InternalFault` channel because it is where two S6a
invariant breaks are detected (a consumed environment and an unresolved
identity, below), and FR-090-AC-3 requires both to reach the caller as
`Err(InternalFault)`. Refusal and undefined are outcome categories (ADR-013
O-16), so a hook returns them in `Ok`, never in `Err`.

`Completed`, `Undefined` and kernel `Refused` keep their variant and payload.
A meter-budget `Incomplete` is an `Evaluated` outcome, never a
`FamilyResult` and never an `InternalFault` (ADR-013 T-4: `Incomplete` is an
S6a outcome only). When the `evaluate` hook's own meter charge is denied, the
hook returns `Ok(EvalOutcome::Kernel(Outcome::Incomplete(i)))` and the seam
SHALL return `Ok(e)` with `e.outcome` equal to
`FamilyOutcome::Evaluated(Outcome::Incomplete(i))`.

### `Evaluation` carries the location and the loss records

The S6a seam SHALL return the `FamilyOutcome` inside an `Evaluation`, beside
the evaluation's `location` and `losses`. A family's `evaluate` hook records
both in the evaluation environment it receives (`EvalEnv`, a layer-5 type;
for `Value`, `EvaluationEnv`) as it evaluates, and the seam SHALL build the
`Evaluation` from the hook's result and that environment, carrying both
unchanged (ADR-011 §2.2 E6: carried, never re-derived). The caller receives
them only inside the `Evaluation`, so it cannot drop them apart from the
outcome. `FamilyOutcome`, `FamilyResult` and `EvalOutcome` hold no
location.
`location` is `filament_semantic_value::location::ExpressionLocation`, the declaration
origin and child-index path that every checked expression node carries. It
is the one locus of the evaluation: the node at which an evaluation that did
not complete stopped. A root `function.call` charge denied or cancelled after
successful Begin carries the checked body root location (FR-262-AC-13). A
completed evaluation carries `None`. A refusal raised before any node runs
without an established root call site, such as the FR-380-AC-7
population-bound refusal, also carries `None`; a consumer reports `None` as
"unavailable" (`filament.native.diagnostics/v1` common context). `losses` holds
the loss records of operations a completed evaluation performed, in
evaluation order, as FSpec FR-140-AC-3 requires
("the rounded value plus a canonical-rational loss record"); it is empty
unless the outcome is `FamilyOutcome::Evaluated(Outcome::Completed(_))`.
`Evaluation` is a layer-E `filament-eval` type, because the shared evaluation
interface returns it (FR-262); `LocatedLoss` is an SV type it can name.

Each catalog locus of a family cause is `Evaluation.location`, the node
whose evaluation raised the cause. For `precondition-false`, the catalog's
call locus is the location of the dispatched call node
`receiver.member(args)` whose selected method's precondition is `false`, not
the root of the evaluated expression. For `absent-key`, the lookup locus (and
for `invalid_runtime_input`/`absent-key`, the query locus) is the location of
the `lookup` node.

### Clause expressions evaluate through `CheckedPackage::evaluate`

`CheckedPackage::evaluate` is the S6a entry point for a checked clause
expression. It is a method of the `CheckedPackageEvaluation` extension trait,
which `value::expression` defines and implements for `CheckedPackage`
(ADR-011 §4), so a caller brings that trait into scope. Its target signature
is

```text
fn evaluate(
    &self,
    expression: &CheckedExpression,
    arguments: Vec<Value>,
    objects: &ObjectEnvironment,
    meter: &mut Meter,
) -> Result<Evaluation, CallFailure>;
```

It SHALL admit `arguments` against the expression's parameters before S6a
and return `Err(CallFailure::Input(InputRefusal))` for an argument refused
there. It SHALL return S6a's `Ok(Evaluation)` unchanged, and an S6a
`Err(InternalFault)` as `Err(CallFailure::Fault(fault))`. It returns the same
`FamilyOutcome` arms as the function-declaration seam: the evaluation-time
family results of the sections below reach a clause-expression caller
through it. `call` is a method of the same trait.

### `Relation` never enters S6a

S6a's input type SHALL admit no `Relation` declaration: the S6a family kind
has no `Relation` variant (ADR-012 §2, §3). `Relation` implements no
`ReferenceEvaluation` hook. The abstraction relation has no FR-057
capability kind (ADR-012 §7.2), so no backend proves it and no counterexample
of it exists. The refinement gates are test gates that request no kind
(ADR-017 RF-1); their cases reach S6a as clause runs, not as a `Relation`
declaration. No path produces an S6a evaluation of a `Relation` declaration,
so `FamilyOutcome` has no arm for "the family does not run here". This is the
precise statement of FR-062-AC-6's non-native evaluability.

Every `FamilyOutcome::FamilyEvaluated` result means "the family ran": a
`FamilyResult::Refused(_)` is "the family ran and refused the answer", which
routing (#185) never retries.

### A family's evaluation-time result is family-owned

`FamilyResult::Refused` holds a family-owned refusal cause behind SV
`catalog`'s `CatalogCoded` trait, whose methods are O-17's
`fn catalog_code(&self) -> CatalogCode` and the catalog payload
`catalog_fields` ([FR-096](FR-096-stage-limits-refusal-records-and-readers-carry-a-locus.md));
its category is `refusal`.
`FamilyResult::Undefined` holds a family-owned undefined cause behind SV
`catalog`'s `UndefinedCoded` trait, whose one method is
`fn undefined_record(&self) -> UndefinedRecord`; its category is `undefined`.
`UndefinedRecord { reason, fields }` is an SV `catalog` type, the
undefined-side counterpart of O-17's `RefusalRecord`. `reason` is an
`UndefinedReason`, the closed reason set of the
`filament.native.diagnostics/v1` "Undefined reasons" table, which the catalog
states is not a refusal code or cause. `fields` is the structured payload that
table requires for that reason. The trait returns the record, not the bare
reason, because the catalog requires the payload and a consumer outside the
family holds only the trait object, so without the record it could reach
the payload only by downcasting to the family's type. The locus is
`Evaluation.location`, not a field of `UndefinedRecord`.

The `check` core names no family cause type: it holds each cause only
through these traits. A consumer outside the family reads the O-17
`RefusalRecord` built from a `FamilyResult::Refused` cause's
`catalog_code()`, or the `UndefinedRecord` of a `FamilyResult::Undefined`
cause, never the cause itself (ADR-013 O-16, O-17).

### A family result is an in-process trait object

`CatalogCoded` and `UndefinedCoded` each have the supertraits
`fmt::Debug + Send + Sync + 'static`, so a `FamilyOutcome` is `Debug`, can
cross a thread, and holds no borrow. `FamilyResult` and `FamilyOutcome`
derive no `Clone`, `PartialEq` or `Eq`. A test matches the arm with
`matches!` and compares `catalog_code()` or `undefined_record()`; the kernel
`Outcome` inside `Evaluated` keeps its own `Eq` and is compared with
`assert_eq!`. An assertion on a concrete cause type lives in the producing
family's unit tests (the TC-387 pattern), not at the S6a seam. `FamilyOutcome`
and `FamilyResult` are in-process only and have no serde implementation: a
result crosses a process boundary as the `RefusalRecord` or `UndefinedRecord`
built from it (ADR-013 O-16 records the rejected representations).

### Bad arguments are refused at admission; a broken invariant is an internal fault

`CheckedPackage::call` SHALL admit its arguments before S6a and return
`Result<Evaluation, CallFailure>`, with `CallFailure { Input(InputRefusal),
Admission(CallAdmissionFailure), Fault(InternalFault) }` (ADR-013 T-4;
ADR-011 §2.3 E6 row). An object environment `call`, `call_supplied` or
`evaluate` refuses at entry is `CallFailure::Admission`, a caller-input
refusal `invalid_runtime_input`/`wrong-value-kind` naming the object and
attribute (FR-049-AC-2, TC-136 H6). A
`Value::Population(population_id)` argument whose identity names no recorded
binding, or whose resolved binding's declared maximum differs from the
parameter's, SHALL be refused there as `CallFailure::Input(InputRefusal)`.
FR-089-AC-4 and FR-089-AC-5 already refuse both at admission (`validate`).

When an S6a invariant breaks, the seam SHALL return `Err(InternalFault)`
naming stage S6a and the violated invariant by a stable identifier (ADR-013
T-4). Because the E6 row places bad input at admission, the following
S6a-internal conditions are invariant breaks:

- an evaluation environment whose arguments an earlier call already consumed
  (`EvaluateRefusal::EnvironmentAlreadyConsumed`);
- a checked identity that the package does not resolve
  (`EvaluateRefusal::UnknownIdentity`), since `call` resolved the function
  before S6a;
- a `Value::Population` identity the evaluator cannot resolve, or whose
  declared maximum does not match (today's evaluator-level
  `Refusal::UnresolvedPopulation` and `Refusal::PopulationMaximumMismatch`).

No S6a path panics, and no S6a path reports an internal fault as a
`FamilyResult` or as a kernel `Refused` outcome.

### Every family refusal has a catalog code and category `refusal`

F `diagnostic` SHALL provide the map from a `CatalogCode` to its O-16
`Category`. That map SHALL yield `Category::Refusal` for every code the
`catalog_code()` of a `FamilyResult::Refused` cause type returns: the
`ProtocolClause` snapshot cause and `ModelRefusal` (sections below). F
`diagnostic` names no `check`-core type and no family cause type: the map
reads the `CatalogCode` only.

### The evaluation-time snapshot cause is a family cause

`ProtocolClause`, the family that owns `Pre` (ADR-012 §4.3; FR-091-AC-8),
SHALL own an evaluation cause type carrying `WrongSnapshotCause` and
implementing `CatalogCoded`, defined in `value::expression` beside the
`ProtocolClause` evaluator, with its own exhaustive
`catalog_code()` returning
code `wrong_snapshot` and the cause tag of the variant it holds:
`wrong-anchor` for `WrongAnchor`, `forbidden-pre-read` for
`ForbiddenPreRead`. F `diagnostic`'s map SHALL yield `Category::Refusal` for
each of these codes. When evaluation of a `pre(..)` read meets a
`Value::Population` with no attached pre anchor, S6a SHALL return `Ok(e)` with `e.outcome` equal to
`FamilyOutcome::FamilyEvaluated(FamilyResult::Refused(cause))`, where
`cause.catalog_code()` is `wrong_snapshot`/`wrong-anchor`. This is an S6a
result, not an admission refusal: `admit_binding` admits the argument, and
the refusal arises when evaluation reads `pre(..)`. Under O-17, the caller
reads this as a `RefusalRecord`, never as the family cause itself. The cause
belongs to `ProtocolClause` because a cause belongs to the family whose
construct produces it, and `wrong_snapshot` arises only from a `pre(..)`
read.

### The model-query refusal is carried with its own code

`ModelRefusal` is the `StateModel` family's evaluation cause, defined in
`model` (ADR-012 §1 and §3 assign population evaluation to `StateModel`). It
SHALL have one
exhaustive `catalog_code()` (ADR-013 O-17 lists `ModelRefusal` among the
cause types that each have one) and implement `CatalogCoded`. When
`allInstances<T>(p)` or `lookup<T>(p, r)` is refused by `model::population`
with a `ModelRefusal`, S6a SHALL return `Ok(e)` with `e.outcome` equal to
`FamilyOutcome::FamilyEvaluated(FamilyResult::Refused(cause))`, where
`cause.catalog_code()` is that refusal's `ModelRefusal::catalog_code()`. The
carried refusal holds no native-v1 `fsl_foundation::diagnostic::Code` value:
ADR-013 R-09 gives a lane-private representation no canonical authority and
no new consumer.

### A false dispatched precondition is a family-owned undefined result

The `StateModel` family SHALL own an undefined cause type implementing
`UndefinedCoded`, defined in `value::expression` beside the `StateModel`
evaluator, with a `PreconditionFalse` variant and an `AbsentKey` variant.
For `PreconditionFalse`, `undefined_record()` returns reason
`precondition-false` with the reason's
catalog payload as `fields`: the called effective operation, the selected
method's effective identity and the receiver reference. The call locus is
`e.location`, the location of the dispatched call node.
When an FR-151 dispatched call's selected method's effective precondition
evaluates to `false`, S6a SHALL return `Ok(e)` with `e.outcome` equal to
`FamilyOutcome::FamilyEvaluated(FamilyResult::Undefined(cause))`, where
`cause.undefined_record().reason` is `precondition-false`. The result is
category `undefined`, never `refusal`. The operation, selected method and receiver come from FR-151 dispatch, which
is FSL model vocabulary (ADR-013 O-13). The kernel's `Undefined` variant set is
`ix://agent-ix/filament-exact/FR-090`'s.

The owner is `StateModel` because ADR-012 assigns dispatch and dispatch
preconditions to it (§1 family table and checked-type table, §3 per-family
table, §4.3). The module path does not decide the owner: layer 5
`value::expression` holds every family's evaluator (ADR-011 §6.1).

### An absent lookup key is a family-owned undefined result

When a `lookup<T>(p, r) absent undefined` query (FR-153) finds no member of
`r`'s key in the population bound to `p`, S6a SHALL return `Ok(e)` with `e.outcome` equal to
`FamilyOutcome::FamilyEvaluated(FamilyResult::Undefined(cause))`, where
`cause` is the `StateModel` undefined cause's `AbsentKey` variant and
`cause.undefined_record()` has reason `absent-key` and, as `fields`, the
reason's catalog payload: the population binding and the requested reference
key. The `lookup` locus is `e.location`, the location of the `lookup`
node. The result is category `undefined`. This `UndefinedRecord` is the
only carrier of undefined reason `absent-key`; that the kernel's `Undefined`
has no `AbsentKey` variant is `ix://agent-ix/filament-exact/FR-090`'s.

`absent-key` is a `StateModel` undefined cause for three reasons. The
catalog requires a payload for it, which a payload-free kernel variant
cannot carry. `StateModel` lookup is the only code that detects an absent
key. A key-lookup cause is model vocabulary, which ADR-013 O-13 keeps out of
the kernel.

`lookup<T>(p, r) absent refused` is a different query: FR-153 has it refuse
an absent key. That refusal is `ModelRefusalCause::AbsentKey`, catalog code
`invalid_runtime_input` with cause tag `absent-key`, category `refusal`
(native-diagnostics `invalid_runtime_input` row; FSpec TC-198 L03), and
reaches the caller in `FamilyResult::Refused` as the model-query refusal
above. The catalog defines the `absent-key` cause tag of
`invalid_runtime_input` and the `absent-key` undefined reason as separate
entries, and each has exactly one carrier: the absence mode the query names
selects which one S6a returns.

### The kernel refusal holds kernel causes only

What the kernel `Refusal` and `Undefined` variants may name is
`ix://agent-ix/filament-exact/FR-090`'s. A caller that matches
`FamilyOutcome::Evaluated(Outcome::Refused(r))` reads a kernel cause.

### FSL-owned invariant producers

When a producer in the following table detects its stated condition during
S6a, FSL SHALL return `Err(InternalFault)` with stage `S6a` and the table's
stable invariant identifier. These are FSL-owned conditions, not kernel
`CheckedInvariantCause` variants. FSL SHALL NOT manufacture a kernel
`Refusal::CheckedInvariant`, choose a kernel cause by resemblance, or attach
synthetic kernel provenance to these faults. The table fixes classification,
not a requirement to expose unchecked constructors to public callers.

The model-query bridge SHALL classify a failed `ObjectId::new(key.object)`
for an empty object identity as `model-query-object-identity-empty`. Population
binding admission and FR-089 argument validation do not establish nonempty
member identities; this condition can be reached through a public
`allInstances` call on an otherwise admitted binding. It is not an ordinary
input refusal and SHALL NOT be replaced with a claim of admission
unreachability, a fabricated identity, or a successful partial collection.

| Producer and detected condition | Invariant identifier |
| --- | --- |
| Model-query bridge: empty `ReferenceKey.object` when converting a selected or looked-up key | `model-query-object-identity-empty` |
| Model-query `allInstances`: result collection element type is not Reference | `model-query-reference-element-expected` |
| Model-query `lookup`: supplied value is not Reference | `model-query-reference-value-expected` |
| Model-query option wrapping: result type is not Option | `model-query-option-result-expected` |
| Evaluator completion: final value stack does not hold exactly one value | `evaluation-result-stack-invalid` |
| Evaluator `pop` or `pop_many`: fewer values than required | `evaluation-value-stack-underflow` |
| Evaluator integer operand extraction: value is not Integer | `integer-value-expected` |
| Evaluator Boolean operand extraction: value is not Boolean | `boolean-value-expected` |
| Evaluator collection operand extraction: value is not Collection | `collection-value-expected` |
| Evaluator rational operand extraction: value is not Rational | `rational-value-expected` |
| Evaluator decimal operand extraction: value is not Decimal | `decimal-value-expected` |
| Evaluator local-slot access: no frame or slot index outside that frame | `evaluation-local-slot-unresolved` |
| Evaluator Local: resolved slot has no bound value | `evaluation-local-value-unbound` |
| Evaluator Return or DispatchGuard completion: no frame to remove | `evaluation-return-frame-missing` |
| Evaluator Branch task: node is not If | `evaluation-branch-node-expected` |
| Evaluator Short task: node is not Connective | `evaluation-connective-node-expected` |
| Evaluator apply: Literal, Local, Let, If, Connective or Pre node scheduled for value application instead of its structural task | `evaluation-apply-node-invalid` |
| Evaluator Reaches: source or target value is not Reference | `reaches-reference-value-expected` |
| Evaluator decimal conversion: operand kind is outside its checked conversion cases | `decimal-conversion-operand-invalid` |
| Evaluator IEEE arithmetic: either operand is not Float | `ieee-float-value-expected` |
| Evaluator IEEE arithmetic or IEEE-to-rational conversion: no admitted IEEE profile | `ieee-profile-unresolved` |
| Evaluator IEEE arithmetic: typed operation construction returns an error rather than a kernel outcome | `ieee-operation-rejected` |
| Evaluator quantity arithmetic: either operand is not Quantity | `quantity-value-expected` |
| Evaluator quantity arithmetic: typed operation construction returns an error rather than a kernel outcome | `quantity-operation-rejected` |
| Evaluator Field: operand is not Composite | `field-composite-value-expected` |
| Evaluator Field: the value's own declaration has no slot for the checked field identity | `field-slot-unresolved` |
| Evaluator Attribute: operand is not Reference | `attribute-reference-value-expected` |
| Evaluator Attribute: its reference names an object absent from the current state, or the checked field names no attribute of the object's type | `attribute-slot-unresolved` |
| Call or expression entry admitting the object environment, evaluator Attribute, protocol reader or edge traversal: admitting a stored attribute value against the package's declarations is denied storage | `object-field-admission-allocation-denied` |
| Call or expression entry admitting the object environment, evaluator Attribute, protocol reader or edge traversal: admitting a stored attribute value exceeds a storage capacity | `object-field-admission-capacity-overflow` |
| Call or expression entry admitting the object environment, evaluator Attribute, protocol reader or edge traversal: admitting a stored attribute value returns a limit or declaration refusal the package's own declarations cannot produce | `object-field-admission-contract-broken` |
| Evaluator Present or Value: operand is not Option | `option-value-expected` |
| Evaluator local Call, imported Call, dispatch guard or dispatch body: checked callable is not resolved | `evaluation-callable-unresolved` |
| Evaluator imported Call: imported package graph is not resolved | `evaluation-imported-graph-unresolved` |
| Evaluator Tuple: typed tuple constructor rejects its declaration or arguments | `tuple-construction-rejected` |
| Evaluator Record: checked declaration is absent or not a Record declaration | `record-declaration-unresolved` |
| Evaluator Record: a Present slot has no corresponding argument value | `record-present-value-missing` |
| Evaluator Record: typed record constructor rejects its declaration or fields | `record-construction-rejected` |
| Evaluator IEEE-to-rational conversion: operand is not Float | `ieee-conversion-float-value-expected` |
| Evaluator Flatten: checked result type is not Collection | `flatten-collection-result-expected` |
| Evaluator Flatten: outer collection contains a non-Collection element | `flatten-inner-collection-expected` |
| Evaluator AllInstances or Lookup: population operand value is not Population | `query-population-value-expected` |
| Evaluator AllInstances or Lookup: checked population operand type is not Population | `query-population-type-expected` |
| Evaluator AllInstances: checked result type is not Collection | `all-instances-collection-result-expected` |
| Evaluator Lookup: checked reference operand type is not Reference | `lookup-reference-type-expected` |
| Evaluator Lookup: checked result type is neither Reference nor Option of Reference | `lookup-reference-result-expected` |
| Evaluator Dispatch: receiver value is not Reference | `dispatch-reference-value-expected` |
| Evaluator Dispatch: operation index is not resolved | `dispatch-operation-unresolved` |
| Evaluator Dispatch: table index is not resolved | `dispatch-table-unresolved` |
| Evaluator Dispatch: receiver subtype has no linked candidate | `dispatch-candidate-unresolved` |
| Evaluator edge traversal: current object's type has no attribute declarations | `edge-attribute-declarations-unresolved` |
| Evaluator edge traversal: declared edge attribute is not resolved | `edge-attribute-unresolved` |
| Evaluator edge traversal: stored edge attribute slot is not resolved | `edge-slot-unresolved` |
| Evaluator edge traversal: reference-valued edge slot disagrees with its declared presence or value kind | `edge-reference-slot-invalid` |
| Evaluator edge traversal: sequence-valued edge slot is not a present Collection | `edge-sequence-slot-invalid` |
| Evaluator edge traversal: sequence contains a non-Reference element | `edge-reference-element-expected` |
| Evaluator edge traversal: declared field type is neither Reference nor Sequence | `edge-field-type-invalid` |
| Evaluator field projection: slot presence, optionality and checked result type do not match a projection case | `field-projection-shape-invalid` |
| Evaluator field projection: checked Option constructor rejects a present payload that does not conform to the option's payload type | `field-option-payload-rejected` |
| Evaluator ordered enumeration comparison: variant is not resolved | `ordered-enumeration-variant-unresolved` |
| Evaluator ordered enumeration comparison: typed comparator construction rejects operands | `ordered-enumeration-comparison-rejected` |
| Evaluator ordered text comparison: typed comparator construction rejects operands | `ordered-text-comparison-rejected` |
| Evaluator ordered quantity comparison: typed comparator construction rejects operands | `ordered-quantity-comparison-rejected` |
| Evaluator ordering: operand kinds disagree with the checked OrderedKind | `ordered-operand-kind-invalid` |
| Evaluator iteration resumption: awaiting source position has no element | `iteration-source-position-invalid` |
| Evaluator query iteration: body value kind disagrees with the checked visit (Boolean for predicates/count, Integer for sum) | `query-body-value-invalid` |
| Evaluator sum iteration or finish: existing accumulator is not Integer | `sum-accumulator-value-invalid` |
| Evaluator iteration start, resumption or finish: node is neither the required Query nor Fold | `iteration-node-invalid` |
| Evaluator Fold iteration or finish: accumulator is missing | `fold-accumulator-missing` |
| Evaluator stop reporting: node is not Query | `query-stop-node-expected` |
| Evaluator stop reporting: next position is zero or has no source element | `query-stop-position-invalid` |
| Evaluator stop reporting: provenance has no entry at the source position | `query-stop-provenance-position-invalid` |
| Evaluator Map or Filter finish: checked result type is not Collection | `query-collection-result-expected` |

The table SHALL NOT serve as a default classification for a new or unrelated
producer. Existing independently named invariant faults retain their own
identifiers. A downstream compile-only seam probe is not a production
producer. Operation-construction errors in the table are distinct from
ordinary `Completed`, `Undefined`, `Refused` and `Incomplete` outcomes returned
by a successfully constructed kernel operation.

The IEEE-to-rational caller SHALL use the kernel's Rational-only
`ieee_to_exact(&RationalDomain, Meter) -> Outcome<IeeeExact>` API. Because
conversion directly returns a kernel outcome, it has no outer construction
error to map to an S6a fault. The obsolete `ieee-conversion-rejected`
producer classification and its temporary Inspection exception are retired.
Float operand checks, IEEE profile checks, ordinary IEEE
Completed/Undefined/Refused/Incomplete outcomes and exact charge prefixes
remain executable obligations. Cancellation remains FSL-owned; the kernel
Outcome has no cancellation variant.

FSL SHALL preserve the charges already performed before the detected break
and SHALL perform no fault-specific charge, retry, query rerun or result
retention after that break. An earlier denied charge or cancellation remains
`Incomplete`; it does not become a fault for a producer not reached. Shape
checks before a model query retain zero query charges. Bridge conversion and
option wrapping after a successful model query preserve that query's visit,
bound and retention charges without charging them again.

Public `CheckedPackage::call` and `CheckedPackage::evaluate` SHALL propagate
these faults as `CallFailure::Fault`, not `CallFailure::Input`. Replay SHALL
propagate them through its existing fault channel to `TerminalValue::Failed`
with an internal-failure diagnostic and unavailable replay basis, not an
ordinary-refusal `Inconclusive` terminal. Fault stage and invariant identifier
SHALL survive both mappings. Ordinary argument admission refusals (including
unknown population identity and maximum mismatch), model refusals (including
type mismatch, above-maximum and absent-key), undefinedness, and cancellation
or budget exhaustion retain their existing contracts.

### Layering

`FamilyOutcome`, `FamilyResult` and `EvalOutcome` are
defined once, in the layer-E crate `filament-eval` (FR-401), beside
`Evaluation`, which carries `FamilyOutcome`, and the shared evaluation
interface that returns it. `CatalogCoded`, `UndefinedCoded`
and `UndefinedRecord` are defined once, in SV `catalog`, so that `model`
(below the `check` core) and `value::expression` (above it) can each
implement the traits for their own cause types, and E can name them. Under
ADR-011 §6.1's "Depends on" column, the FSL crates that may name the three
layer-E types are the ones at layer 5 or above: `fsl-eval` with its family
evaluators and `simulation`, `fsl-replay`, `fsl-analyze` and the root
crate's `command`, `cli` and `main`. K (`filament-exact`), SV
(`filament-semantic-value`), F (`fsl-foundation`), layer 1 (`fsl-cst`), layer
2 `forms`, layer 3 `fsl-semantics`, layer 4 `package` and layer R `route`
name none of them.
Today `semantic_value`'s modules are `value::{definition, enumeration, unit,
quantity, key, reference}` (ADR-011 §6.2).

The `check` core names no family cause type: no item under it names the
`ProtocolClause` snapshot cause type, `ModelRefusal` or the `StateModel`
undefined cause type.

## Acceptance Criteria

| ID | Criteria | Verification |
| --- | --- | --- |
| FR-090-AC-1 | Given a checked `Value` function `f(x: Float[binary64]): Rational[-9..9 / 1..9] = convert(x)`, which the checker admits (an IEEE-to-rational conversion carries no definedness obligation), S6a returns `Ok(e)` with exactly these `e.outcome` values. For `x = 0.5` with an unlimited meter: `FamilyOutcome::Evaluated(Outcome::Completed(Value::Rational(1/2)))`, with `e.location` `None` and `e.losses` empty. For `x = NaN`: `FamilyOutcome::Evaluated(Outcome::Undefined(Undefined::IeeeNotFinite))`, with `e.location` `Some` and `e.losses` empty. For `x = 20.0`: `FamilyOutcome::Evaluated(Outcome::Refused(Refusal::IeeeRationalOutOfDomain))`, with `e.location` `Some` and `e.losses` empty. For `x = 0.5` with a meter whose work limit is zero, the hook's `Ok(EvalOutcome::Kernel(Outcome::Incomplete(i)))` becomes `FamilyOutcome::Evaluated(Outcome::Incomplete(i))`, and `i` names `ChargePoint::FunctionCall`. None of the four is returned as `FamilyOutcome::FamilyEvaluated` or as `Err`. | Test |
| FR-090-AC-3 | Each S6a invariant break returns `Err(fault)` without panicking. The cases are: a second S6a call on a `Value` evaluation environment whose arguments an earlier S6a call already consumed; and an S6a call with a checked identity the package does not resolve. For each, `fault.stage()` names S6a, `fault.invariant()` is the stable identifier of that invariant (distinct for the two cases), and `fault.category()` is `Category::InternalFailure`. The result is not an `Ok(e)` whose `e.outcome` is `FamilyOutcome::Evaluated(Outcome::Refused(_))` or a `FamilyOutcome::FamilyEvaluated`. | Test |
| FR-090-AC-4 | S6a's input type admits no `Relation`. The S6a family kind has no `Relation` variant, and the S6a seam's family parameter has that type; `FamilyOutcome` has exactly the two variants `Evaluated` and `FamilyEvaluated`. A test holds an exhaustive `match` with no `_` arm over each type whose arms name neither `Relation` nor a third `FamilyOutcome` variant, so adding either variant fails to compile, and the test passes each S6a family kind variant to the S6a seam's dispatch, which compiles only if the seam takes that type. This is the precise form of FR-062-AC-6. | Test |
| FR-090-AC-5 | F `diagnostic`'s catalog-code-to-category map returns `Category::Refusal` for every code the `ProtocolClause` snapshot cause's `catalog_code()` returns and for every code `ModelRefusal::catalog_code()` returns; `fsl-foundation` has no dependency on the crate that defines `FamilyOutcome` or on any crate at layer 3 or above. | Test |
| FR-090-AC-6 | The `ProtocolClause` family cause carrying `WrongSnapshotCause` has an exhaustive `catalog_code()` with no `_` arm that returns `wrong_snapshot`/`wrong-anchor` for `WrongAnchor` and `wrong_snapshot`/`forbidden-pre-read` for `ForbiddenPreRead`. | Test |
| FR-090-AC-7 | Given a postcondition `pre(allInstances<T>(p))` evaluated through `CheckedPackage::evaluate` with a population argument admitted through `admit_binding` (no pre anchor), the result is `Ok(e)` with `e.outcome` equal to `FamilyOutcome::FamilyEvaluated(FamilyResult::Refused(cause))` and `cause.catalog_code()` equal to `wrong_snapshot`/`wrong-anchor`. The result is not a panic, not `FamilyOutcome::Evaluated(Outcome::Refused(_))` and not `Err(CallFailure::Input(_))`. | Test |
| FR-090-AC-8 | Given an `allInstances<T>(p)` query whose selected member count is above the population's declared maximum, evaluated through `CheckedPackage::evaluate`, the result is `Ok(e)` with `e.outcome` equal to `FamilyOutcome::FamilyEvaluated(FamilyResult::Refused(cause))` and `cause.catalog_code()` equal to the refusing `ModelRefusal`'s `catalog_code()`, `cardinality_out_of_bound`/`above-maximum`. The result is not a panic and not `FamilyOutcome::Evaluated(Outcome::Refused(_))`. The carried refusal holds no `fsl_foundation::diagnostic::Code` value. | Test |
| FR-090-AC-9 | `FamilyOutcome`, `FamilyResult` and `EvalOutcome` are each defined once, in the layer-E crate `filament-eval`, and no FSL crate defines any of them. No `use` edge or inline path under `fsl-cst/src/`, `fsl-forms/src/`, `fsl-semantics/src/` or `fsl-package/src/` resolves to any of the three. No `use` edge or inline path under the `check` core resolves to the `ProtocolClause` snapshot cause type, `ModelRefusal` or the `StateModel` undefined cause type. None of `fsl-foundation`, `fsl-cst`, `fsl-forms`, `fsl-semantics` and `fsl-package` depends on `filament-eval`. | Test |
| FR-090-AC-10 | Given a checked `Value` function with a `Population<T>[N]` parameter, `CheckedPackage::call` with an argument whose `PopulationId` names no recorded binding, or whose resolved binding's declared maximum differs from `N`, returns `Err(CallFailure::Input(_))` before S6a runs. Given the same argument passed directly to the S6a seam, bypassing admission, S6a returns `Err(InternalFault)`, not a kernel or family refusal. | Test |
| FR-090-AC-11 | Given an FR-151 dispatched call `receiver.member(args)` whose selected method's effective precondition evaluates to `false` (FSpec TC-196 D06), evaluated through `CheckedPackage::evaluate`, the result is `Ok(e)` with `e.outcome` equal to `FamilyOutcome::FamilyEvaluated(FamilyResult::Undefined(cause))`, where `cause.undefined_record()` has `reason` `precondition-false` and `fields` naming the called effective operation, the selected method's effective identity and the receiver reference, and `e.location` is the location of the dispatched call node, not of the evaluated expression's root. The result is not `FamilyOutcome::FamilyEvaluated(FamilyResult::Refused(_))`, not `FamilyOutcome::Evaluated(Outcome::Undefined(_))` and not a panic. | Test |
| FR-090-AC-12 | Given a `lookup<T>(p, r) absent undefined` query whose reference `r` names no member of the population bound to `p`, evaluated through `CheckedPackage::evaluate`, the result is `Ok(e)` with `e.outcome` equal to `FamilyOutcome::FamilyEvaluated(FamilyResult::Undefined(cause))`, where `cause.undefined_record()` has `reason` `absent-key` and `fields` naming the population binding and the requested reference key. The result is not `FamilyOutcome::Evaluated(Outcome::Undefined(_))`, not `FamilyOutcome::FamilyEvaluated(FamilyResult::Refused(_))` and not a panic. The same query with `absent refused` returns `Ok(e)` with `e.outcome` equal to `FamilyOutcome::FamilyEvaluated(FamilyResult::Refused(cause))` and `cause.catalog_code()` equal to `invalid_runtime_input`/`absent-key`. | Test |
| FR-090-AC-21 | Given an admitted population with no declared member type to which queried type `T` conforms, an `allInstances<T>` query evaluated through `CheckedPackage::evaluate` returns `Ok(e)` with `e.outcome` exactly `FamilyOutcome::FamilyEvaluated(FamilyResult::Undefined(cause))`; `cause.undefined_record()` has reason `incomplete-closure`, names queried type `T`, and has `uncovered_subtypes` equal to `[T]` as the minimal witness, with no member collection, and projects to the code `incomplete_population` and cause `unclosed-subtypes`. Declaring `T` itself or any supertype of `T` as a member type resolves this subtype-closure incompleteness. `FamilyOutcome` retains exactly its two variants; `FamilyResult` has the three variants specified above. | Test (TC-227) |
| FR-090-AC-13 | For an admitted population binding containing a selected member with empty object identity, public `allInstances` evaluation returns `CallFailure::Fault` with stage `S6a` and invariant `model-query-object-identity-empty`. The fault has no synthetic kernel cause. | Test |
| FR-090-AC-14 | Each model-query shape producer in the table returns the table's `S6a` fault when its stated condition is supplied through a private seam, including option wrapping after a successful query. | Test |
| FR-090-AC-15 | Each production evaluator producer in the table other than `record-present-value-missing`, exercised at the detecting site with its stated malformed state, returns the table's `S6a` fault rather than a manufactured kernel CheckedInvariant. | Test |
| FR-090-AC-16 | A metered run reaching a table producer records precisely its ordinary charge prefix through that producer; a run stopped by an earlier denied charge or cancellation records its existing Incomplete outcome instead. | Test |
| FR-090-AC-17 | An FSL-owned table fault propagated through public call, public evaluate or replay retains its stage and invariant identifier in the existing fault channel. | Test |
| FR-090-AC-18 | Inspection of the Record producer establishes that `record-present-value-missing` is locally unreachable: `pop_many(present)` either stops earlier or supplies exactly the number of Present slots counted, and `zip(slots, declared)` consumes at most that many values. | Inspection |
| FR-090-AC-20 | The production IEEE-to-rational caller uses `ieee_to_exact(&RationalDomain, Meter) -> Outcome<IeeeExact>` directly. The evaluator contains no outer construction-error arm or `ieee-conversion-rejected` producer row, and the producer inventory retains verification obligations for every remaining producer. | Inspection |
| FR-090-AC-22 | When an admitted state predicate reads an attribute through a reference to an object absent from the current state, S6a returns `Err(InternalFault)` with stage `S6a`, invariant `attribute-slot-unresolved` and category `Category::InternalFailure`; the public call or evaluate seam preserves it as `CallFailure::Fault`. The evaluator does not panic or manufacture a kernel/family result. | Test (TC-917) |
| FR-090-AC-23 | Given one checked function-body evaluation, `ApplicationObservation` exposes an `outcome` and ordered `losses` equal to that evaluation, the kernel Cursor's inclusive operation stream-ordinal range (empty when no event is granted), the operation's W/R/P sums, and the account's scalar-size counters. The same fixture's bounded kernel observer seam reports each admitted request and denied boundary in stream order with its closed event descriptor and complete requested amounts; a completed evaluation and typed refusal retain the complete expected event sequence, while an incomplete evaluation retains the admitted prefix and identifies the denied request. The fixture's expected requests are the oracle; FSL does not infer events from Cursor snapshots or diagnostic logs. The observation adds no outcome or accounting semantics. | Test (TC-1338) |
| FR-090-AC-24 | Given explicit whole-operation event and size-request capacities, an observing call that exceeds either capacity returns the operation Cursor range and W/R/P sums together with a typed, truncated kernel event capture. The capture omits an event whole when it does not fit, reports its admitted prefix and truncation, and preserves the same evaluation and account-wide scalar-size counters as an adequately sized capture of the same call. | Test |
| FR-090-AC-25 | Given an unread caller-owned kernel observer capture, the observing report returns that capture intact as displaced evidence, including when it was truncated or the observing call fails. | Test |
| FR-090-AC-26 | After any observing-call return, event capture is disabled until the caller explicitly enables a new capture. | Test |
| FR-090-AC-27 | Given an S6a evaluation whose model atom or temporal certificate clause returns `FamilyResult::Incomplete`, FSL preserves the semantic family cause as an incomplete result with the same catalog code, cause fields and optional occurrence index through atom evaluation, temporal closure checking and the native temporal/call result readers. The result has no fabricated meter limit. A kernel meter `Outcome::Incomplete` remains a meter incomplete, and a typed family refusal remains a refusal. | Test |
| FR-090-AC-28 | When an FSL-owned evaluation boundary retains a concrete source error for an internal fault, its `FaultEnvelope` exposes that error through the standard error source chain while preserving the underlying SV `InternalFault` stage and invariant unchanged; absent source errors remain absent. | Test |

The observing API SHALL return one owned report containing the actual evaluation
or call failure, completed applications, import availability and function-case
accounting. Its Cursor range and W/R/P sums describe the operation interval;
its scalar-size counters describe the account. The bounded kernel observer
capture SHALL start before the operation's first event. Every event, including
a denied boundary, SHALL count against its explicit whole-operation capacity.
An event that does not fit SHALL be omitted whole, and capture SHALL report the
retained stream-ordinal range, admitted prefix and truncation. Event payloads,
including duplicate size requests and opaque-kernel amounts, come from this
observer seam. The observer SHALL detach unread caller capture before enabling
its requested capacities. Ordinary calls SHALL NOT enable event capture. The
Cursor interval SHALL remain distinct from account-wide size values and from
any truncated event capture.

## Dependencies

- **Upstream:** [FR-062](FR-062-implement-checked-family-contract.md) owns
  `FamilyContract`, `ReferenceEvaluation` and `FamilyKind`. `FamilyContract`
  and `FamilyKind` are layer-3 `family`; `ReferenceEvaluation` and the S6a
  family kind are layer-5 `value::expression::s6a` (ADR-011 §6.2 `family`
  row, amended). The S6a family
  kind has one variant for each `FamilyKind` that implements
  `ReferenceEvaluation`. FR-090-AC-4 is the precise form of FR-062-AC-6.
  [FR-068](FR-068-split-expression-checking-into-check-stage.md) placed
  `WrongSnapshotCause` in `crate::check` (FR-068-AC-4, AC-8).
  [FR-089](FR-089-carry-population-identity-across-the-kernel-boundary.md)
  owns the population-identity admission checks FR-090-AC-10 routes through
  `CallFailure::Input`. `CatalogCode`, `Category` and `InternalFault` are
  SV `catalog`'s (FR-401).
- **Downstream:** none. The removal of `src/value/outcome.rs`'s kernel
  copy in favour of `filament_exact::{Outcome, Refusal, Undefined}` needs no
  FR-090-AC change. The kernel's variant set is
  `ix://agent-ix/filament-exact/FR-090`'s. FR-090-AC-1's `Evaluated`
  payload was already `filament_exact::Outcome<T>`; that removal is exactly the
  one that lets the `Value` evaluator produce it directly, with no
  coupled change on either side.
- ADR-012 §14.1 lists `Relation`'s non-native evaluability
  (FR-062-AC-6). FR-090-AC-4 specifies it as a property of S6a's input type;
  which ticket builds that type is a ticketing question, not a design one.
