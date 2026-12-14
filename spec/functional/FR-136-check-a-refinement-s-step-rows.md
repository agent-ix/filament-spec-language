---
id: FR-136
title: "Check a refinement's step rows at S3"
type: FR
relationships:
  - target: ix://agent-ix/filament-spec-language/US-018
    type: implements
  - target: ix://agent-ix/filament-spec-language/ADR-016
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/ADR-020
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/ADR-027
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/FR-103
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/FR-135
    type: depends_on
---
# FR-136: Check a refinement's step rows at S3

## Description

The refinement checker (FR-135) SHALL check the declaration's `step` rows
into `CheckedRefinement.steps` (ADR-020 RM-5, as amended by ADR-027 PR-1).
Every concrete step class has exactly one explicit row, and each right side
is written out: an abstract operation application, `stutter` or `any`.
Nothing defaults.

## Use case

A specification author maps each concrete operation to the abstract step it
implements, or to a stutter. When they forget an operation, or write a
right side whose arguments do not fit the abstract operation, the compiler
says so at the row, so no concrete step passes the refinement unchecked.

## Inputs

- The parsed `step` rows, each with its left side (a concrete operation, or
  over a protocol subject a node, template, channel, role, trigger or memory
  step kind) and its right side, with spans; the source is unclassified until
  S3 resolves it (FR-310).
- The concrete and abstract models' admitted operations with their
  parameters, results and frames (FR-103); over a concrete protocol subject,
  its checked protocol clause and memory model (ADR-027 PS-1, SE-1).

## Outputs

```rust
pub struct StepRow { pub class: StepClass, pub target: StepTarget }

pub enum StepClass {
    Operation(DeclarationKey),
    AttemptNode(NodeKey),            // takes precedence over its operation's row
    CompensationTemplate(NodeKey),   // `cattempt`, `cend`, `cfail`, `ctimeout`, `cexpire`
    ProtocolNode { kind: ProtocolStepKind, node: NodeKey }, // recommend, event, send, receive, fork, join, fence, timeout, finish
    Channel { kind: ChannelStepKind, channel: NodeKey },    // duplicate, lose
    Role { kind: RoleStepKind, role: NodeKey },             // spawn, retire
    Trigger(NodeKey),                                       // activate
    MemoryStep(MemoryStepKind),
}

pub enum StepTarget {
    Abstract {
        operation: DeclarationKey,
        receiver: CheckedExpr,
        arguments: Vec<Option<CheckedExpr>>,   // None is `_`
        binds_result: bool,
    },
    Stutter,
    Any,
}
```

## Behavior

### Whole-model identity at S4

- The checked model binding that FR-135 retains for each side SHALL include
  the selected model package's canonical identity and version. S4 SHALL emit
  the identity-bound `model_root` node required by FSpec FR-322 for each
  selected package, regardless of declaration count; the selected version
  participates in the root key, while the source alias does not.
- For a model subject, S4 SHALL set the refinement node's `semantic_type` to
  the concrete model root and its body `abstract` to the abstract model root.
  For a protocol subject, `semantic_type` remains the concrete model root,
  body `abstract` remains the abstract model root, and body `protocol` names
  the exact selected protocol clause. A dependency-package abstract root uses
  the FSpec local-or-dependency key form; a concrete root in the package being
  emitted is local.
- The concrete model root is an annotation at `semantic_type` and is not
  added to `dependencies` solely for that reason. The abstract model root is
  included in `dependencies` through the body `abstract` key. Protocol clause
  `owner_model` edges continue to name exact declaration nodes; class-catalog
  joins associate those declarations with the selected package identity.
- S3 derives both model bindings from existing model-selection state. This
  requirement adds no FCD declaration or selection field.

### Order of the checked rows

- A row's `StepRowRef` (FR-146) SHALL be its zero-based position among the
  refinement's step rows in source order.
- S4 SHALL emit the checked rows in that source order in the refinement's
  `steps` array. Each entry SHALL retain the checked class and target. The
  array SHALL NOT be digest-ordered. `StepRowRef` is the separate reference
  used by `StepSimulationRecord` (FR-146), not an emitted `steps` member.

### Selecting the concrete protocol

- The concrete alias `<C>` of the header (FR-135) names the concrete model
  and never a protocol. The step rows select the protocol: a row whose left
  side is `<C>::<protocol>::<name>`, `fork`, `join`, `cend`, `cfail`,
  `ctimeout`, `cexpire`, `duplicate`, `lose`, `spawn` or `retire` followed
  by that form, or `activate <C>::<protocol>` (FSpec FR-432), names the
  protocol clause `<protocol>`, a protocol clause of the declaring package
  whose roles act on `<C>`.
- S3 SHALL classify a row's source by resolving the segment after `<C>::`
  among the concrete model's object types and the protocol clauses of the
  declaring package (FR-310 builds the source unclassified): a type makes it
  an operation row, a protocol clause makes it a protocol row.
- A refinement SHALL have one concrete protocol, or none. When no row names
  a protocol clause, the concrete subject is a model subject. When the rows
  name one, the concrete subject is that protocol subject and the checker
  SHALL record the clause as `CheckedRefinement.concrete_protocol` (FR-135).
- When rows name more than one protocol clause, the clause named by the
  first such row in source order SHALL be the selected one, and the checker
  SHALL refuse each other protocol once, `invalid_model_binding`/`conflicting-binding`,
  at the first row, in source order, that names it, naming that row and the
  first row that names the selected protocol. With rows naming `P`, `Q` and
  `R` in that order, that is two refusals, at `Q`'s first row and at `R`'s,
  each also naming `P`'s first row. A second protocol is a second refinement.
- A protocol name that is no protocol clause of the declaring package SHALL
  refuse `missing_declaration`/`missing-name` at that segment. A clause
  whose roles act only on a model other than `<C>` SHALL refuse
  `invalid_model_binding`/`malformed-declaration` at that segment, as FSpec
  FR-375 states for the abstract side.
- A `memory <kind>` row names no protocol. Its kind SHALL resolve among the
  memory step kinds of the protocol's memory models (below), and with no
  protocol selected, or with a kind those models lack, it SHALL refuse
  `missing_declaration`/`missing-name` at the kind.
- S3 SHALL decide memory-step coverage against the memory models the
  selected clause declares: each outermost `parallel` has the model of its
  source memory clause, else the source default (ADR-027 SE-4; the
  weak-memory record's MM-2), which S3 resolves without request input. The
  protocol's memory step kinds are the union of those models' kinds, and one
  `memory <kind>` row covers that kind for every outermost `parallel`, since
  the row names no node.
- The check request MAY select another memory model for an outermost
  `parallel` (ADR-027 SE-4). When the request's models have a memory step
  kind that the source-resolved models lack and no `memory <kind>` row names
  it, the check request SHALL refuse, when it is admitted,
  `missing_declaration`/`missing-name` naming the kind. A row for a kind the
  request's models lack decides nothing and is admitted.
- S3 coverage SHALL read the selected clause only. The clause's `over`
  binding, its role bindings and the replicated roles' universes are inputs
  of the check request (ADR-027 PS-1; FR-142), which takes the clause from
  `concrete_protocol` and supplies those; none changes which rows S3
  requires.

Every protocol clause declares exactly one `finish` node (the shared
grammar's `protocol-clause`), whose row coverage below requires, so a
protocol subject always has at least one row that names its clause. A
protocol is never selected by the absence of rows.

### Order of the checks

- S3 SHALL check a refinement's header, population, object, fairness and
  history rows and a model subject's step rows wherever the refinement is
  reached, since they depend on the models only. Resolving an abstract
  protocol header (`abstract <A>::<protocol>`, FR-147) is the one header
  check that needs a clause.
- S3 SHALL check the protocol clauses of the unit before it checks the
  coverage of a refinement over one of them, and before it resolves the
  abstract protocol header of a refinement that names one declared in the
  unit.
- When the selected clause was refused, S3 SHALL report the clause's own
  refusals, SHALL NOT report coverage refusals for classes drawn from it,
  and SHALL produce no `CheckedRefinement` for the refinement.
- S3 SHALL NOT make a refinement over a model subject wait for protocols.
- The unit's check stops before its protocol clauses are checked when a
  declaration of the unit that is not a refinement is refused first (a
  function body, a state clause, a repeated protocol reference), or when an
  S3 stage that refuses the whole unit, such as model conformance, runs
  first. A refinement's own refusals SHALL NOT stop the unit before its
  protocol clauses are checked.
- When the unit's check stops before its protocol clauses are checked, S3
  SHALL still report, for every refinement the
  unit declares, the refusals of every check that needs no clause of the
  unit: its header, except resolving an abstract protocol header that names
  a protocol declared in the unit; its population, object, fairness and
  history rows; a model subject's step rows; and the classification of its
  step rows and the selection of its concrete protocol (above). S3 SHALL NOT
  resolve such an abstract protocol header and SHALL NOT check coverage over
  a protocol subject, and SHALL report no refusal for either. These
  refusals SHALL follow the refusals that stopped the unit, with every
  refinement of the unit, whatever its subjects, in source order and each refinement's refusals in the order
  its checks run, and the unit SHALL be refused with them.

Coverage draws its classes from the selected clause's nodes, templates,
channels, roles, trigger and memory models (FR-218, FR-215), which is why it
follows the clause check. A pass that defers the coverage of a protocol
subject until the checked clause is available meets the same rule.

### Coverage over a model subject

- For each operation of the concrete model, the checker SHALL require
  exactly one row. An operation with no row SHALL refuse
  `missing_declaration`/`missing-name`, naming the operation. An operation
  with two rows SHALL refuse `invalid_model_binding`/`conflicting-binding`,
  naming both rows.
- A row whose left side names no concrete operation SHALL refuse
  `missing_declaration`/`missing-name` at its span.

### Coverage over a protocol subject

- When the rows select a concrete protocol (above), the checker SHALL
  require one row for every concrete step class of that protocol
  (ADR-027 ST-1 to ST-18):
  - an `attempt` step SHALL be covered by its operation's row or by a row
    naming its attempt node, and the node row SHALL take precedence for that
    node;
  - a `cattempt` step SHALL be covered by its operation's row or by a row
    naming its compensation template;
  - each compensation template SHALL have a template row of its own for each
    of `cend`, `cfail`, `ctimeout` and `cexpire`: these steps apply no
    operation (FSpec FR-432, FR-736);
  - each `recommend` node SHALL have its own node row: a row of the
    recommended operation does not cover it, because a `recommend` step
    applies no operation and changes no state (FSpec FR-432, FR-822);
  - each `event`, `send`, `receive`, `fork`, `join`, `fence`, `timeout` and `finish`
    node SHALL have a node row;
  - each channel whose delivery policy admits `duplicate` or `lose` SHALL
    have a channel row for each step kind it admits;
  - each replicated role SHALL have a role row for `spawn`, and, when its
    lifetime is `until`, for `retire`;
  - each `activation on each` trigger SHALL have a trigger row;
  - each memory step kind in the union over the outermost `parallel` nodes'
    source-resolved memory models SHALL have a memory-step row.
- The checker SHALL require an operation row only where an attempt or
  `cattempt` of that operation has no node row or template row. An operation
  row that no such step needs decides nothing and is admitted.
- A class with no row SHALL refuse `missing_declaration`/`missing-name`,
  naming the node, template, channel, role, trigger or memory step kind.
  Two rows for one class SHALL refuse
  `invalid_model_binding`/`conflicting-binding`.

### Right sides

- `stutter` and `any` SHALL be accepted as written. A row with no right side
  is a parse error at S2.
- For an abstract operation application, the operation SHALL resolve to an
  operation of the abstract model, refusing
  `missing_declaration`/`missing-name` otherwise.
- The receiver and each argument SHALL be checked as FR-135 checks a field
  row, with `self` bound to the concrete receiver, the concrete step's
  arguments in scope by parameter name, `pre(...)` reads of the concrete
  pre-state, history fields (FR-138) and population-valued forms (FR-139).
  The receiver SHALL conform to a reference to the abstract operation's
  receiver type after reference lifting, and each argument to its abstract
  parameter type; a mismatch SHALL refuse `ill_typed`/`type-mismatch` at the
  expression.
- The argument count SHALL equal the abstract operation's parameter count,
  with `_` for an argument the concrete step leaves open; a different count
  SHALL refuse `ill_typed`/`operator-ineligible` at the row, as FSpec FR-375
  states.
- When both the concrete step's operation and the abstract operation
  declare a result, the concrete result type SHALL conform to the abstract
  result type after reference lifting, refusing `ill_typed`/`type-mismatch`
  otherwise, and the row SHALL record `binds_result: true`. Otherwise it
  SHALL record `false`.

### Model subject and field-set rows

- The header selects the abstract and concrete model packages. A model
  subject SHALL NOT require exactly one `state_machine` record on either
  side. The checked model and its mapped state are identified by the header
  model keys and the refinement's `object` rows (FSpec FR-375; FR-135).
- Each `state_machine` declaration's field set is mapped by its explicit
  `object` row (FR-135). An object-type-only model, such as ADR-020 §8's
  `Spec` or `Impl`, is a valid subject and uses its population/object rows;
  it needs no synthetic `state_machine` record.
- A model with several `state_machine` records is not ambiguous: each
  abstract machine has its own row and row-level missing, duplicate and
  kind-mismatch rules apply under FR-135. Step rows continue to cover the
  concrete model's operations, or the selected concrete protocol's classes,
  according to the rules above; they do not select a `state_machine` record.

## Acceptance Criteria

| ID | Criteria | Verification |
|----|----------|--------------|
| FR-136-AC-1 | ADR-020 §8's `CasRefinesCounter` checks seven step rows: `commitA` and `commitB` as `Abstract{inc, receiver self, arguments [], binds_result: false}`, and the five others as `Stutter`. `RingIsQueue`'s `put` row checks as `enq(self.ring, x)` and its `take` row as `deq(self.ring)` with `binds_result: true`. | Test (TC-541) |
| FR-136-AC-2 | Removing the `peek` row refuses `missing_declaration`/`missing-name` naming `Impl::Counter::peek`; writing `peek` twice, once `-> stutter` and once `-> any`, refuses `invalid_model_binding`/`conflicting-binding` naming both rows. A row `step Impl::Counter::nope -> stutter` refuses `missing_declaration`/`missing-name`. | Test (TC-541) |
| FR-136-AC-3 | `step Impl::Counter::commitA -> Spec::Counter::inc(self, 1)` refuses `ill_typed`/`operator-ineligible` (one argument too many). In `RingIsQueue`, `put -> enq(self.ring, self.index = 0)` refuses `ill_typed`/`type-mismatch` at the argument; `put -> enq(self.ring, _)` checks with `arguments [None]`; `take` mapped to an abstract operation whose result is `Boolean` refuses `ill_typed`/`type-mismatch`. | Test (TC-541) |
| FR-136-AC-4 | Over a concrete protocol subject whose model has the two operations `incA` and `incB`, each mapped `-> Spec::Counter::inc(self)`, and whose `run` is a `parallel` with branches `A` and `B` holding one attempt of `incA` and one of `incB`, with rows for both operations and no `fork`, `join` or `finish` row, the checker refuses `missing_declaration`/`missing-name` naming the `fork` node first in source order. With node rows for `fork`, `join` and `finish` written `-> stutter` it checks; a further row naming branch `A`'s attempt node `-> any` checks and takes precedence over `incA`'s row for that node; two rows for the `join` node refuse `invalid_model_binding`/`conflicting-binding`. | Test (TC-541) |
| FR-136-AC-5 | **RETIRED (the digest step-order requirement is removed; rows are referenced by declaration position).** | Test, retired |
| FR-136-AC-6 | With FR-136-AC-4's protocol, named `Run`, the concrete alias `M` names the model and the rows naming `M::Run::…` select the protocol, recorded as `concrete_protocol`; a refinement whose rows name no protocol clause has a model subject and `concrete_protocol` absent. A row `step M::Other::fin -> stutter` naming a second protocol clause `Other` of `M` beside `Run` refuses `invalid_model_binding`/`conflicting-binding` at that row naming both rows; `step M::Nope::fin -> stutter` refuses `missing_declaration`/`missing-name` at `Nope`; a clause of the package acting only on another model refuses `invalid_model_binding`/`malformed-declaration` at the protocol name. A `step memory flush` row under a model subject, and one naming a kind the selected memory model lacks, each refuse `missing_declaration`/`missing-name` at the kind. An operation row for an operation no attempt uses checks. | Test (TC-541) |
| FR-136-AC-7 | **RETIRED (the digest step-order requirement is removed; rows are referenced by declaration position).** | Test, retired |
| FR-136-AC-8 | A protocol clause that fails its own checks, named by a refinement's rows, reports the clause's refusals and no coverage refusal for a class drawn from it, and gives no `CheckedRefinement` for the refinement; a refusal of a row not drawn from the clause is still reported. The same clause checked cleanly gives FR-136-AC-4's coverage refusals when a row is missing, whatever the declaration order of the clause and the refinement in the source. | Test (TC-541) |
| FR-136-AC-9 | With rows naming `P`, `Q` and `R` in that order, `P` is selected and two `conflicting-binding` refusals are reported, at `Q`'s first row and at `R`'s, each naming that row and `P`'s first row. A protocol clause declared in a package other than the declaring one is not a clause for the rows and refuses `missing_declaration`/`missing-name` at its segment. | Test (TC-541) |
| FR-136-AC-10 | Over FR-136-AC-4's protocol extended with a channel `ch` whose delivery is `unknown` and with its outermost `parallel` under `tso`, the source-resolved memory model of its outermost `parallel` is `tso`, so a `memory flush` row is required and a `memory nope` row refuses `missing_declaration`/`missing-name` at `nope`. With a protocol whose `parallel` is under `sc` and a `memory flush` row, S3 refuses at `flush`. A check request that selects `tso` for the `sc` protocol, with no `flush` row, is refused when admitted with `missing_declaration`/`missing-name` naming `flush`; a request that selects `sc` for the `tso` protocol admits and leaves the `flush` row unused. With two outermost `parallel` nodes, one `sc` and one `tso`, one `memory flush` row covers the kind for both. | Test (TC-541) |
| FR-136-AC-11 | In a build whose support set holds `protocol-abstract-side`, a unit declaring, in this source order, an invariant over a concrete object type whose body is a non-Boolean field read, `CasTwice` (FR-147) with its `population` row written twice, and FR-136-AC-6's refinement over `Run` with a further row naming a second protocol clause `Other` and no `fork`, `join` or `finish` row, is refused with exactly, in order: the invariant's `ill_typed`/`non-boolean-root`; `CasTwice`'s `invalid_model_binding`/`conflicting-binding` naming both `population` rows (FR-135-AC-2); and the `Run` refinement's `invalid_model_binding`/`conflicting-binding` at `Other`'s first row. No refusal names `Twice`'s header or a coverage class, and no `CheckedRefinement` is produced. With the invariant and the `Other` row removed, `CasTwice`'s refusal does not stop the unit, and the unit reports `CasTwice`'s `conflicting-binding` and FR-136-AC-4's `missing-name` naming the `fork` node. | Test (TC-541) |
| FR-136-AC-12 | `CasRefinesCounter` over object-type-only models with no `state_machine` record emits and reads back as a refinement whose `abstract` and `semantic_type` keys identify the canonical whole-model roots selected by `Spec` and `Impl`, and whose `objects` row maps `Spec::Counter` from `Impl::Counter`; it has no synthetic state-machine key and chooses no object type as the model identity. A refinement with two state-machine declarations on each side emits one object row per mapped field set, ordered by the canonical object-row rule, with no missing-subject or ambiguous-subject refusal. | Test (TC-541) |
| FR-136-AC-13 | With two concrete step rows declared in the order `commitB`, then `commitA`, S4 emits exactly two `steps` entries in that order, each retaining its checked class and target. Reversing the declarations reverses the emitted entries consistently; the `steps` array is not digest-ordered. | Test (TC-541) |
| FR-136-AC-14 | Over a protocol with the compensation template `Refund`, `on origin` or `on each`, complete step rows check exactly one `cend`, one `cfail`, one `ctimeout` and one `cexpire` template class of `Refund`. Removing only the `cfail`, only the `ctimeout` or only the `cexpire` row refuses `missing_declaration`/`missing-name` once, naming that keyword and the template. | Test (TC-541) |
| FR-136-AC-15 | With Handover as the concrete protocol and each of its step classes mapped to `stutter`, analysis decides the refinement over the lock model. It returns a proof or a refutation with a counterexample. | Test |

## Dependencies

- ADR-020 §1 RM-5 and §11 RU-1; ADR-027 §2 ST-1 to ST-18, PR-1 and RU-5.
- [FR-135](FR-135-check-a-refinement-declaration-s-subjects-and-state-mapping.md),
  [FR-103](FR-103-admit-model-operations-and-frames-on-the-spine.md).
- ADR-027 SE-4 (the resolved memory model of an outermost `parallel`).
- FR-218 (the checked protocol clause) and FR-215 (memory step kinds):
  coverage over a protocol subject reads them, which fixes the order of the
  checks above.
- FR-310 builds the unclassified row sources this requirement classifies.
- FR-141 reads each row when it decides a step.

## References

- The FSpec half (grammar and step semantics): FSpec FR-375 and FR-377 (Linear STD-133).
