---
id: ADR-020
title: "Refinement mappings between FSL models"
type: ADR
relationships:
  - target: ix://agent-ix/filament-spec-language/ADR-011
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/ADR-012
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/ADR-013
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/ADR-014
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/ADR-015
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/ADR-016
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/ADR-017
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/ADR-018
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/ADR-027
    type: relates_to
  - target: ix://agent-ix/filament-spec-language/FR-057
    type: relates_to
  - target: ix://agent-ix/filament-spec-language/FR-098
    type: relates_to
  - target: ix://agent-ix/filament-spec-language/FR-101
    type: relates_to
  - target: ix://agent-ix/filament-spec-language/FR-104
    type: relates_to
  - target: ix://agent-ix/filament-spec-language/FR-120
    type: relates_to
  - target: ix://agent-ix/filament-specification/FR-013
    type: depends_on
  - target: ix://agent-ix/filament-specification/FR-151
    type: depends_on
  - target: ix://agent-ix/filament-specification/FR-161
    type: depends_on
  - target: ix://agent-ix/filament-specification/FR-177
    type: relates_to
  - target: ix://agent-ix/filament-specification/FR-181
    type: depends_on
  - target: ix://agent-ix/filament-specification/FR-243
    type: depends_on
  - target: ix://agent-ix/filament-specification/FR-290
    type: depends_on
  - target: ix://agent-ix/filament-specification/FR-331
    type: depends_on
  - target: ix://agent-ix/filament-specification/FR-348
    type: relates_to
  - target: ix://agent-ix/filament-specification/FR-353
    type: relates_to
---
# ADR-020: Refinement mappings between FSL models

## Context

A layered design proves properties of an abstract model once, then shows
that each more detailed model implements the abstract one. The detailed
model then inherits the abstract model's properties through the mapping.
TLA+ does this with a refinement mapping: a function from concrete states to
abstract states, under which every concrete behaviour is an abstract
behaviour up to stuttering, with the abstract fairness holding on the mapped
behaviour. TLC checks it as a temporal property; deductive tools check it as
per-step simulation obligations.

FSL relates models in three other ways today, none of which relates the
behaviours of two FSL state models:

- **Protocol refinement** is FSpec FR-177: an implementation protocol model
  against a specification under a trace, failure and observation relation,
  with permitted internal steps, refusal sets, divergence and environment
  assumptions. It is FSpec FR-290's `refinement` kind, a `protocol`-family
  member. FSL's S4 emits the nodes of a checked protocol (FR-383) and no
  refinement member, and no FSL engine explores a protocol refinement.
- **The abstraction relation** is FSpec FR-353 and ADR-017 §3: an authored
  binding from model objects, populations and operation frames to Rust types,
  collections and functions. FSL checks its keys and the syntax of its Rust
  paths and carries it to CG in the checked package. Kani and Verus read it
  as a premise of `operation-contract` claims. FSL never resolves or runs the
  code side (ADR-017 AR-2).
- **Spec-versioning and profile-layering gates** (ADR-017 §2) are corpus
  tests that compare spine outcomes of two revisions of one specification.
  They record no claim.

ADR-018 gives FSL every-behaviour verdicts over a **model subject** (ADR-018
SM-2): a checked package with a state model, its initial states and
universes, with FR-120's `ModelSystem` as its successor relation. Its
explicit-state engine EN-1 builds a product of the subject's state graph with
a property automaton on FR-101's canonical breadth-first engine, retains the
product edges, and finds fair accepting cycles by SCC decomposition under
weak fairness (ADR-018 FA-1 to FA-5). Behaviours are maximal paths, each
position carries the transition that reached it, and a terminal state is
extended by a terminal stutter step (ADR-018 SM-3, SM-4). Counterexamples are
model traces replayed through `ModelSystem` (ADR-018 CX-1 to CX-4). ADR-018
IV-7 records that a transfer through a refinement mapping relies on stutter
invariance.

FSpec FR-290 already names the claim form for step-wise refinement of state
models: "Refinement between two operation contracts or state models",
required kind `operation-contract`, "each implication between the two
contracts' clauses is one `operation-contract` claim". ADR-017 RF-1 records
that no route owns it. FSpec FR-161 gives infinite-trace operators their
meaning; its until is non-strict. Under the infinite-trace profile FSpec
FR-092 admits the unbounded past operators previous, historically, once and
since, with previous false at position zero, and ADR-018 §11 admits interval
operators nested under unbounded ones. ADR-018 IV-7 records that an interval
operator counts positions.

"FSpec FR-nnn" names a filament-specification requirement; a bare FR id is an FSL
requirement. Item ids `RM-`, `RS-`, `CO-`, `AX-`, `RE-`, `RC-`, `MC-`, `DS-`,
`QS-` and `RU-` are local to this record. Other artifacts cite them as
`ADR-020 RS-2`. Items of ADR-018 are cited as `ADR-018 SM-3`.

## Decision

### 1. The refinement declaration

A refinement is one declaration in an FSL unit that selects both models. The
spelling below is illustrative; FSpec's shared grammar owns it (QS-1).

```text
refinement <Name> using <infinite-trace profile> abstract <A>[::<protocol>] concrete <C> {
  population <A>::<pop> from <C>::<pop>;
  object <A>::<Type> from <C>::<Type> {
    <abstract field> = <expression over the concrete object>;
    …
  }
  step <C>::<Type>::<op> -> <A>::<Type>::<op>(<receiver>, <argument>, …);
  step <C>::<Type>::<op> -> stutter;
  step <C>::<Type>::<op> -> any;
  step <C>::<protocol>::<node> -> <A>::<Type>::<op>(…) | stutter | any;   // protocol subject (ADR-027 PR-1)
  history <C>::<Type>.<field>: <bounded type> = <history-literal> { on <C>::<Type>::<op>: <expression>; … }
  assume fair (weak | strong) [each | whole] <C>::<Type>::<op>;
  ensure fair (weak | strong) [each | whole] <A>::<Type>::<op>;
}
```

| ID | Rule |
| --- | --- |
| RM-1 | **Placement.** The declaration is a `Relation` family declaration (ADR-012 §3, ADR-017 AR-1), parsed at S2 and checked at S3. `<A>` and `<C>` are model aliases of the unit's `model` declarations, or `<A>` is a model alias of a dependency package compiled against supplied libraries (ADR-015). The **abstract subject** is the checked package that holds the abstract model's contract clauses: the declaring package itself, or that dependency's checked package from the S4 closure. The **concrete subject** is the declaring package. Both models' domain packages are admitted at I1. |
| RM-2 | **Population map.** Each abstract population is the key-preserving image of one concrete population: the abstract object with key `k` exists in a state exactly when the concrete object with key `k` exists in the source population. The abstract universe of a population is the concrete universe of its source. S3 refuses an abstract population with no `from` row, or with two, naming it. A concrete population with no abstract image is concrete-only state. |
| RM-3 | **Object and state-machine field-set map.** Each abstract object type that an abstract population admits is mapped from one concrete object type of its source population. Its most-specific type in the mapped state is the abstract type whose `from` names the concrete object's most-specific type. When a concrete object type is named by rows for several abstract populations, lifting its reference to a declared abstract reference type considers the rows whose abstract types conform to that declared type and selects the most-specific conforming type (one that conforms to every other conforming candidate); if none conforms or there is no unique most-specific candidate, the mapping is a fault. Each abstract `state_machine` declaration's field set is also mapped by one `object` row to one concrete `state_machine` declaration; this row is not population-bound and creates no object. A model with no `state_machine` declaration remains refinable through its object-type rows. Each row `f = e` defines abstract field `f` by expression `e`, whose `self` is the concrete object or machine field set named by the row. `e` reads the concrete state through the forms a state-clause body admits (ADR-016 FE-4): field reads, `deref`, `reaches`, history fields (AX-1), pure function application and RM-8's population-valued forms. A concrete reference to an object of a mapped type denotes the abstract object with the same key, so a field of type `Reference<T_A>` is mapped by an expression of type `Reference<T_C>` where `T_A` is mapped from `T_C`. |
| RM-4 | **Typing.** S3 checks each `e` against the abstract field's declared type with `TypeEnvironment::conforms` (ADR-016 SC-2) and refuses `ill_typed`/`type-mismatch` at `e`. A field named twice refuses `invalid_model_binding`/`conflicting-binding` naming both rows. A field with no row is a **hidden field** (AX-2). |
| RM-5 | **Step map.** Each concrete operation has exactly one `step` row; S3 refuses an operation with none (`missing_declaration`/`missing-name`, naming the operation) or with two (`invalid_model_binding`/`conflicting-binding`). The right side is one of: an abstract operation applied to a receiver and one expression per declared parameter, each over the concrete receiver as `self`, the concrete arguments by parameter name and the concrete pre-state, typed against the abstract parameter types, with `_` for an argument the concrete step leaves open; `stutter`; or `any`, written out. When both operations declare a result, S3 checks that the concrete result type conforms to the abstract one after reference lifting (RM-3), and RS-4 binds the abstract result to the concrete step's result. **Over a protocol subject** (amended by ADR-027 PR-1) the rule covers every concrete step class, not only operations. An `attempt` step maps by its operation's row, or by a row naming the attempt node, which takes precedence over the operation's row for that node; a `cattempt` step maps by its operation's row or a row naming its compensation template. Every step with no operation needs its own row, with its right side written out: a node row for `event`, `send`, `receive`, `fork`, `join`, `timeout` and `finish`; a template row for `cend`; a channel row for `duplicate` and `lose`; a role row for `spawn` and `retire`; a trigger row for `activate`; and a memory-step row, naming the step kind, for each memory step the memory model has. A class with no row refuses `missing_declaration`/`missing-name` naming the node, template, channel, role, trigger or memory step kind; two rows for one class refuse `invalid_model_binding`/`conflicting-binding`. |
| RM-6 | **Fairness rows.** `assume` rows are the concrete fairness set `F_C` and `ensure` rows the abstract fairness set `F_A`, each an ADR-018 FA-1 constraint over its own model's operations. A row with no granularity is `whole`, as ADR-018 FA-6 reads an unmarked constraint; a row that means `each` spells it. Either set may be empty. **Over a protocol subject** (amended by ADR-027 PA-3) `F_C` also holds the concrete protocol's derived scheduler constraints, one `fair weak whole` per thread target, with their `scheduler` origin, unless the concrete protocol declares `scheduling adversarial`. |
| RM-7 | **Mapping functions.** For a concrete state `s` with history values `h`, `map(s, h)` is the abstract state built by RM-2 and RM-3 from the visible rows. A row whose evaluation is undefined at a reachable state refutes the refinement there (RE-5); one that is refused or stopped by a caller bound makes `map` undetermined there (RE-4). Each `e` is evaluated through the one clause evaluator (ADR-016 FE-3) over `s`'s synthesized observation (ADR-016 ID-10), as a value-typed body under the caller's bounds. A caller-bound stop carries the common `StopRecord`. |
| RM-8 | **Population-valued expressions (data refinement).** Inside a refinement declaration (mapping rows, step-row arguments and history updates), a concrete population name `<C>::<pop>` denotes the set of that population's objects in the current state, of type `Set<Reference<T>>[0, n]` with `T` the population's member type and `n` its universe size. Rows read it through these forms: `count(x in P where c)`, `sum(x in P where c: e)`, `exists(x in P where c)`, `all(x in P where c)`, `only(x in P where c: e)`, which is `e` for the one object of `P` satisfying `c`, and `seq(i in lo .. hi: e)`, the sequence of `e` for each integer from `lo` to `hi` (empty when `hi < lo`), whose declared maximum length is computed from the bounds of `lo` and `hi`. One abstract object or field value can so be built from a whole concrete population. S3 types each form and checks the result against the abstract field as RM-4 does. An `only` that finds no object or several objects evaluates undefined, which refutes the refinement with `UndefinedEvaluation{where, cause}` at that state (RE-5). State-clause bodies keep ADR-016 FE-4; the forms live in refinement declarations. The spelling is FSpec's (QS-10). |
| RM-9 | **An abstract protocol side.** The abstract side may name a checked protocol clause of the abstract model, written `abstract <A>::<protocol>`, which makes the abstract subject a protocol subject (MC-1, ADR-027 PS-1). The declaration carries no `internal` or `visible` row: the refinement's internal list names the abstract step classes that are internal, and an abstract step class the list does not name is visible (FSpec FR-432, MC-1). A profile selection carries an identity only, so the list is the compilation's optional `refinement_internals` input, whose shape, spellings, resolution, node member, lock and replay are FSpec's (FR-375, FR-432); FR-147 states how S3 applies them, and a build that has not built the list refuses a non-empty one. A step row may target an abstract protocol node as well as an abstract operation. FSpec's shared grammar owns the spelling (QS-11). |

The refinement declaration enters the checked package as a node, and its node
key enters every obligation identity that cites it (ADR-013 O-09). Its rows
are the node's body and not its node key (FSpec FR-375), and the package
identity does not depend on them (ADR-013 O-02). Its v2 node is QS-4.

### 2. Mapped behaviours and stuttering

| ID | Rule |
| --- | --- |
| RS-1 | **The step check is the semantics.** One function in layer 6, crate `fsl-replay`, decides each concrete step: `check_step(refinement, abstract subject, (s, h), t, (s', h')) -> StepVerdict`. EN-1 (layer A, crate `fsl-analyze`), the SMT encodings, replay and the simulation certificate checker (CT-1) answer to it, as every temporal engine answers to the trace evaluator (ADR-018 SM-1, SM-7). |
| RS-2 | **Initial states.** For each initial state `c0` of the concrete subject, with history initial values `h0`, `map(c0, h0)` equals, by state key, one initial state of the abstract subject. The abstract subject's initial states are its own FR-106 snapshots. |
| RS-3 | **A `stutter` step** passes when `map(s', h') = map(s, h)` by state key. |
| RS-4 | **An abstract-operation step** passes when the abstract transition identity it names (the abstract operation; the receiver; the arguments evaluated at `(s, h)`, each `_` ranging over its parameter domain) is a transition from `a = map(s, h)` to `a' = map(s', h')` under FR-120: the effective precondition holds at `a`, the frame decision (`population::decide_frame`) over `(a, a')` returns a delta, and the effective postcondition is true over `(a, a', delta)` with the abstract result bound to the concrete step's result when RM-5 binds it, or with some value of the result domain otherwise. These are the same calls `ModelSystem` makes when it expands `a`, applied to one candidate. |
| RS-5 | **An `any` step** passes when it passes RS-3 or passes RS-4 for some abstract transition identity enabled at `a`. |
| RS-6 | **Terminal stutter.** The concrete terminal stutter step (ADR-018 SM-4) is a `stutter` step. |
| RS-7 | **Abstract progress comes from abstract fairness.** With `F_A` empty, a mapped behaviour may stutter forever at any abstract state, as in TLA+: a refinement with no `ensure` row is a safety refinement, accepted even when the concrete model spins or halts where the abstract model could move. With `F_A` non-empty, a stutter tail violates the refinement exactly when it violates some `F_A` constraint: the constraint is enabled at the tail's constant mapped state and no step of the tail takes it (ADR-018 FA-3, CO-2). A concrete terminal state is the tail made of the concrete terminal stutter (RS-6), which takes no constraint. The failure is `Divergence` when the violating loop has only `stutter` steps (RC-1). FSpec FR-177 keeps divergence-freedom as part of its own relation (MC-1). |
| RS-8 | **Refinement.** The concrete subject refines the abstract subject under the declaration exactly when RS-2 holds and every behaviour of the concrete subject that is fair under `F_C` passes RS-3 to RS-5 at every step and satisfies `F_A` on its mapped behaviour (CO-2), which carries RS-7. Each concrete step maps to one abstract step or to a stutter. |
| RS-14 | **Protocol assumption weakening.** When the abstract subject is a protocol, let `I` be the conjunction of the concrete model's checked `assume` constraints in `F_C`. Let `S` be the conjunction of (1) the operation-class fairness constraints in `CheckedTemporalClause::fairness()` for only the temporal clauses directly named by the selected abstract protocol's checked `requires temporal` requirements, (2) the protocol's derived scheduler constraints, and (3) its derived memory fairness constraints. FR-218 binds each requirement to its checked clause position and FR-383 records that clause node in the checked protocol's `requirements` set; a source identity for an authored row is the pair of that required clause `NodeKey` and its exact checked `FairnessOperation`, with kind and granularity. `ensure` constraints are guarantees and are excluded from both sets; their satisfaction does not add them to `I` or `S`. Unrequired temporal clauses contribute no authored constraints. Protocol-target fairness rows are excluded because FR-337 refuses to admit such a temporal clause to the checked package. On every reachable paired behaviour of the refinement product, `S` SHALL imply `I`. A reachable paired lasso satisfying every constraint in `S` and violating a named constraint in `I` yields FSL's typed `ProtocolAssumptionNotEstablished{reason: strengthened}` outcome, not a `RefinementFailure` and not `refuted`: FSpec FR-379 explicitly leaves assumption weakening out of its failure vocabulary. The outcome identifies the exact typed implementation and specification assumptions and carries the paired path for replay. The implication is evaluated over each source's own enabled and taken classes; it does not equate differently typed operation, scheduler, or memory target identities. Empty `I` is true, and empty `S` imposes no restriction. A `requires temporal` link without one exact admitted temporal clause, or an operation-class fairness row without one exact checked `FairnessOperation`, is rejected before the product runs (FR-218-AC-16, FR-383-AC-17); no runtime relation-undetermined outcome is generated for a missing source, and no identity is inferred from a display name. A directly required clause with no fairness rows contributes no authored constraint. A configured exploration limit that prevents deciding the implication yields incomplete, never proved. |

Under this definition the mapped behaviour, with its stutter positions
removed, is a behaviour of the abstract subject when it is infinite. When it
is finite, it is a prefix of one, followed by a stutter tail that `F_A`
admits (RS-7). Removing stutter positions removes no abstract state change.

**Deadlocks.** ADR-018 DL-1 to DL-7 define them per model. A package
declares the intended terminal states of a state model with `terminal when P`, or declares
every terminal state intended with `terminal any`, the opt-out. A deadlock is
a reachable terminal state not marked intended (DL-2), and the request writer
adds one derived deadlock-freedom item per model subject unless the package
declares `terminal any` for that model (DL-3). That reporting applies unchanged with a
refinement. A concrete halt is stutter-extended (ADR-018 SM-4), and the
refinement reads the extension by RS-7. Deadlock-freedom and RS-7 answer
different questions and stay separate:

| ID | Rule |
| --- | --- |
| RS-9 | **Separate items.** The refinement item's subject is the concrete subject, so a request with a refinement item gets the concrete model's deadlock-freedom item (DL-3). The abstract subject gets its own deadlock-freedom item when the request has a temporal item over it. The refinement item reads neither model's `terminal` declaration, and its verdict is the same under every combination of them. |
| RS-10 | **A concrete terminal state in the refinement.** The refinement reads a concrete terminal state's stutter extension as a stutter tail at its mapped state. If the mapped state is abstract-terminal, the tail matches the abstract terminal stutter and the refinement holds there, whether or not the abstract model marks that state intended. If an abstract transition is enabled at the mapped state, the refinement holds when `F_A` is empty, and when `F_A` is non-empty it settles `refuted` with failure `Divergence` exactly when some `F_A` constraint is enabled there (RS-7, RC-1). Neither model's `terminal` declaration changes this reading. |
| RS-11 | **The abstract `terminal` declaration maps by authoring.** The concrete deadlock-freedom item reads only the concrete model's own `terminal` declaration, which is part of the concrete subject (DL-1). An author can write the concrete declaration as the abstract predicate read through the mapping: `terminal when P_A'`, where `P_A'` is `P_A` with each abstract field replaced by its RM-3 row. This is possible when `P_A` reads only fields mapped by rows over concrete fields, since hidden fields and history fields have no expression in the concrete package. When `F_A` has a constraint on every abstract operation (`whole` suffices), RS-10 puts every concrete terminal state of a proved refinement on an abstract-terminal state; with that declaration and the abstract deadlock-freedom item proved, `P_A` is true there, so the concrete deadlock-freedom item holds too. EN-1 checks the concrete item directly. A recorded derivation from the premises is FSpec's (CO-5). |
| RS-12 | **Combinations.** The deadlock-freedom items report by DL-1 to DL-7 in every row of the table below, and the refinement verdict at a concrete halt is RS-10's in every row: it holds when the mapped state is abstract-terminal; when an abstract transition is enabled there, it holds with `F_A` empty and is refuted `Divergence` when an `F_A` constraint is enabled there. |
| RS-13 | **Stuttering is not a deadlock.** A concrete state where only `stutter`-mapped operations are enabled (such as `peek` in §8) is not terminal, so it is no deadlock. RS-7 refutes a loop there only when `F_A` is non-empty, an `F_A` constraint is enabled at the mapped state, and the loop is fair under `F_C`. |

| Concrete `terminal` declaration | Abstract `terminal` declaration | Concrete deadlock-freedom item at a concrete halt | Abstract deadlock-freedom item (when the request has one) |
| --- | --- | --- | --- |
| none or `terminal when P_C` | none or `terminal when P_A` | reports the halt unless `P_C` covers it | reports the mapped state when it is abstract-terminal and `P_A` does not cover it |
| none or `terminal when P_C` | `terminal any` | reports the halt unless `P_C` covers it | none |
| `terminal any` | none or `terminal when P_A` | none | reports the mapped state when it is abstract-terminal and `P_A` does not cover it |
| `terminal any` | `terminal any` | none | none |

### 3. What carries over

| ID | Rule |
| --- | --- |
| CO-1 | **Safety.** RS-2 to RS-5 are a safety property of the concrete subject: every violation is a finite prefix ending at the first failing step. Over a functional mapping (no hidden field), EN-1 decides it in its first phase by running `check_step` on every product edge it explores, the way it detects a rejecting monitor state (ADR-018 EN-1). |
| CO-2 | **Liveness.** `F_A` holds on a mapped behaviour when each constraint satisfies ADR-018 FA-3 read through the mapping: an abstract transition identity is **enabled** at a position when it is enabled at that position's mapped state (ADR-018 FA-2, evaluated by the abstract subject's `ModelSystem`), and it is **taken** at a step when that step is an abstract-operation step for it (RS-4) or an `any` step that RS-5 matches to a transition of that constraint. `F_A`, which carries RS-7, is a liveness property of the concrete subject under `F_C`. EN-1 checks it in its second phase, which runs when `F_A` is non-empty, with the concrete fairness filter `F_C` on each SCC (ADR-018 FA-4). |
| CO-3 | **Transfer of abstract claims.** When the abstract subject satisfies an infinite-trace clause `P` under fairness set `F_P` where `F_A` implies every constraint of `F_P` (a constraint of `F_A` implies one of `F_P` on the same operation only when the kinds are compatible: `strong` implies `weak` or `strong`, `weak` implies only `weak`; and the granularity is equal, or the `F_P` constraint is the `whole` form of an `each` constraint in `F_A`, since `each` implies `whole` for one operation, with the same kind rule), and the concrete subject refines it, the concrete subject satisfies `P` read through `map` under `F_C`. `P`'s atoms read abstract state only, and `P`'s `over` parameter ranges over the images of the concrete objects (RM-2). Transfer covers the **stutter-invariant fragment**: infinite-trace clauses built from `always`, `eventually`, `until`, `release`, `historically`, `once`, `since` and `triggered` over state-predicate atoms, with no interval operator and no previous operator. On that fragment, inserting a step that repeats a state changes no truth value (FSpec FR-161's until and since are non-strict), and that is what makes transfer sound. A safety clause (TP-1, TP-3) transfers from its ordinary abstract verdict: a refuting prefix of a mapped behaviour would, with its stutters removed, refute the clause on an abstract behaviour. A liveness clause (TP-4) transfers only from a verdict over the abstract subject's **stutter closure**, the subject with a stutter step added at every state outside every fairness constraint, under `F_P`. RS-7 admits stutter tails that `F_A` does not rule out, and a verdict over maximal abstract behaviours (ADR-018 SM-3) does not cover them. EN-1 computes such a verdict by adding the stutter edge to each product state. A clause outside the fragment carries over only by being checked on the concrete subject directly (CO-4). |
| CO-4 | **Clauses with an interval or previous operator are checked on each model.** Transfer is per clause, and a clause carries over exactly when it is in CO-3's stutter-invariant fragment. **Previous** reads the position before, so at a concrete step mapped to `stutter` it reads the same abstract state where the abstract behaviour would read the state before the last abstract step: `previous p` can be true on the abstract behaviour and false on the concrete one at the corresponding position. Strong previous is `once[1,1]` (FSpec FR-092), an interval operator. An interval operator counts event positions (ADR-018 SM-3, IV-7), and a concrete behaviour has more positions than its mapped abstract behaviour, so a stutter step changes which states an interval covers. This covers bounded-profile clauses and **mixed** infinite-trace clauses, whose interval operators are nested under unbounded ones (ADR-018 IV-1 admits them under the infinite-trace profile). In a mixed clause the part that does not carry is every interval or previous subformula, and with it every operator whose scope contains one; in `always (fail implies eventually always[0,10] healthy)` that is `always[0,10] healthy`, and so the whole clause. Such a clause about the concrete model is checked on the concrete subject directly (ADR-018 TP-2 for a bounded clause, TP-3 or TP-4 by its form for an infinite-trace one). An author who wants a part inside the fragment transferred writes it as its own clause. **Over a protocol subject** (amended by ADR-027 PB-3) an interval counts counted steps only, so `fork`, `join`, `finish` and the other uncounted steps move a position without moving a distance; this changes nothing above, since a `stutter`-mapped counted step still adds a distance that the abstract behaviour does not have. |
| CO-5 | **Recording a transferred verdict is FSpec's.** FSpec specifies the transferred claim over the concrete subject, its two premises (the abstract claim and the refinement), the subject match between them and its settlement (QS-7). FSL implements that record as FSpec states it and defines no interim form. CO-3 and CO-4 state the soundness conditions the record rests on. |

**Step labels.** FSL behaviours carry each step's transition identity
(ADR-018 SM-3), and the step map reads it. So a refinement can require that a
particular concrete operation is a particular abstract operation, which a
purely state-based mapping states only through auxiliary variables. §8
shows a lost update that the step map refutes and a state-only mapping
(`any`) accepts.

### 4. Auxiliary state

A refinement mapping can be missing for two reasons. The abstract state can
depend on the concrete past, which the concrete state no longer holds; TLA+
adds a history variable. Or the abstract model resolves a choice earlier
than the concrete model does; TLA+ adds a prophecy variable. Both change the
concrete specification, and each needs a side argument that the change
removes no concrete behaviour. FSL keeps that argument inside the checker.

| ID | Rule |
| --- | --- |
| AX-1 | **History fields.** A `history` row adds a field to every object of a concrete type, for this refinement only. It has a bounded declared type, an initial `history-literal` (also the value of an object created by a step), whose spellings and value-set conformance FSpec FR-375 defines, and at most one update per concrete operation. An update is an expression over the step's receiver as `self` (post-state fields), `pre(...)` of pre-state fields and of the history field, and the step's arguments. A step whose operation has no update keeps every history value; an update writes only the receiver's history field. S3 type-checks updates as RM-4 does. History fields never appear in the concrete package, its clauses or its successor relation. |
| AX-2 | **Hidden fields.** An abstract field with no RM-3 row is hidden. EN-1 tracks, per product state, the set of abstract states whose visible fields equal the mapped ones and that are consistent with the behaviour so far: initially the abstract initial states matching `map(c0)`; after a `stutter` step the same set, provided the visible part is unchanged; after an abstract-operation or `any` step every RS-4 or RS-5 successor of a member whose visible part equals `map(s', h')`. A step whose set becomes empty fails. |
| AX-3 | **Soundness of history.** History values are a function of the concrete prefix, and updates gate no step. So the product of the concrete subject with its history fields has exactly the concrete subject's behaviours, each with one history annotation. An update that evaluates undefined refutes the refinement with `UndefinedEvaluation` (RE-5). An update that leaves its declared type, or evaluates refused or incomplete, settles the item `inconclusive`, `MappingUndetermined` (RE-4). Neither removes the step. |
| AX-4 | **Hidden fields replace prophecy for safety.** The set in AX-2 keeps every abstract choice alive until a later concrete step rules it out, so a safety refinement that would need a prophecy variable is checked exactly, with no change to the concrete model. The cost is the set size, bounded by the hidden fields' finite domains and by FR-101's `Limits`. |
| AX-5 | **Liveness through hidden fields (FSL FR-899).** A refinement with a hidden field and a non-empty `F_A` checks its safety half as AX-2 states and decides its liveness half exactly. With hidden fields the mapped abstract behaviour is not unique, so the half asks whether, for every concrete behaviour fair under `F_C`, some abstract behaviour that the candidate-set product admits along it satisfies `F_A`. That is language inclusion of a finite Streett automaton's language in a nondeterministic one's, which is decidable on the finite product. A refutation is a concrete fair lasso together with the finite candidate graph over it, which replay checks holds no `F_A`-fair run. RS-7 is part of that half. With `F_A` empty there is no liveness half. |
| AX-6 | **Strong `F_A` (FSL FR-899).** A strong constraint in `F_A` is read strongly: a loop violates it when the class is enabled at some loop state and taken by no loop edge, as ADR-019's strong filter reads a concrete strong constraint. The concrete strong constraints of `F_C` are honoured by the same filter's recursive SCC refinement. The safety half is decided and reported beside the liveness half. |

**Example of each.** An abstract `Counter` with a field `total` counting
increments, refined by a concrete counter that keeps only `value`, maps
`total = self.commits` with `history Impl::Counter.commits: Int[0, 4] = 0 {
on Impl::Counter::commitA: pre(self.commits) + 1; … }`. An abstract coin whose
`toss` fixes a field `side`, refined by a concrete coin whose `reveal`
chooses the shown side, leaves `side` hidden: after the concrete `toss` the
set holds both sides, and the concrete `reveal` prunes it to the one shown.

### 5. Engines and verdicts

| ID | Engine | Checks | Verdicts |
| --- | --- | --- | --- |
| RE-1 | **EN-1, refinement product.** The product `TransitionSystem` (ADR-018 EN-1) whose state is (concrete state, history values, monitor state), plus the AX-2 set when hidden fields exist; its key adds the history values and the set's sorted abstract state keys. Phase 1 runs `check_step` on each retained edge (CO-1). Phase 2 runs SCC decomposition on the retained graph when `F_A` is non-empty, with the Büchi automaton for the negation of `F_A` read through the mapping (CO-2, carrying RS-7) and the `F_C` filter. | the whole refinement, RS-8 | V-1, V-4, V-5, V-6, V-7; V-8 for AX-5 |
| RE-2 | **SMT per-step simulation.** One `operation-contract` obligation per `step` row and one for RS-2, as FSpec FR-290's state-model refinement row states. For a step row of operation `o`: the concrete invariants, `o`'s effective precondition, its frame and its postcondition over `(s, s')` imply RS-3 or RS-4 over `(map(s), map(s'))`. The invariant clauses whose context is an object type of the concrete model are the induction hypothesis (the declaring package can also hold the abstract model, RM-1); each is its own `operation-contract` record. | safety half of a declaration with no hidden field, no history field and no `any` row (FSpec FR-377 Engines, FR-377-AC-7) | V-3 with `Inductive{depth: 1}` and basis `decisive-witness`; V-6 `InductionNotClosed{depth: 1}` when a step obligation fails from a pre-state that satisfies the invariants |
| RE-3 | **SMT unrolling (ADR-018 EN-2)** with the RS-1 edge monitor | safety half refutation, liveness half lasso refutation | V-4, V-5 |
| RE-4 | **Verdict causes.** `InconclusiveCause` gains `MappingUndetermined`, wire cause `mapping-undetermined`: a mapping row, an argument expression or a history update was refused or incomplete, or a history update left its declared type, at a reachable state. It also gains `ProtocolAssumptionNotEstablished{reason, identities, witness}` for FR-148, written `protocol-assumption-not-established`; its witness is the paired protocol-assumption witness when `reason` is `strengthened` and is optional for `relation-undetermined`. This is not a `RefinementFailure` and never settles `refuted`. `UndecidedSuccessor` (ADR-018 V-6) covers an undecided contract conjunction of either subject during expansion or `check_step`. | | V-6 |
| RE-5 | **Undefined evaluation.** ADR-018 UE-1 to UE-6 apply to the mapping. When a mapping row, an argument expression or a history update evaluates undefined at a reachable state, the refinement settles `refuted`, V-4, with cause `UndefinedEvaluation{where, cause}`. `where` names the position of the step's post-state (0 for an initial state), the row, argument or update, and the object; `cause` is the evaluator's undefined cause. The counterexample is a refinement counterexample (RC-1) ending at that step, its `kind` the `UndefinedEvaluation`, and it ranks like any other failure: the first in canonical breadth-first order. | | V-4 |

**Claim kinds.** The whole refinement is one requirement record of kind
`temporal-satisfaction`: it is a temporal property of the concrete subject,
`init ∧ □[step map]_map ∧ progress ∧ F_A` read through the mapping, and
EN-1's provider manifest already advertises that kind (ADR-018 §3). RE-2's
per-step obligations are `operation-contract` records, which is FSpec
FR-290's existing row. FSpec FR-290's `refinement` kind stays the
`protocol`-family member of FSpec FR-177. No capability kind is added. FSL's
S3 writes every one of these records, as it writes every requirement record
(ADR-012): the refinement record (FR-144) and the RE-2 per-step records
(FR-146). A refinement whose abstract side is a protocol subject (FR-147)
writes the same `temporal-satisfaction` refinement record, never a
`refinement` record (FSpec FR-375-AC-8); its family is `relation-claim`
(FR-507). RE-2 records are written for a refinement with
no hidden field, no history field and no `any` row, since `map` is then a
function of the concrete state alone and every step row has an obligation.

**Strength.** RE-1's `proved` holds for the concrete subject (its initial
states and universes) against the abstract subject with the derived
universes (RM-2), as ADR-018 §1 "Scope" states. RE-2's `proved` holds for
every state of the declared types, so it is independent of universes. An
RE-2 failure from an unreachable pre-state is not a refutation, so RE-2 never
settles `refuted`. A refutation comes from RE-1 or RE-3 and is replayed
(RC-2).

**Negotiation.** CG's EN-1 arm (ADR-018 DS-2) reads the property form; a
refinement record carries form `TP-5 Refinement` with two halves: safety
(RS-2 to RS-5, phase 1) and liveness (`F_A` with RS-7, phase 2, present when `F_A` is non-empty). The
SMT arm routes RE-2 and RE-3 records after IR admits state nodes and transition relations (ADR-018 DS-3).

### 6. Counterexamples and replay

| ID | Rule |
| --- | --- |
| RC-1 | **Content.** A refinement counterexample is ADR-018's `TemporalCounterexample` over the concrete subject (ADR-018 CX-2) with a `RefinementFailure` member: `InitialNotAbstract{initial}` (RS-2); `StutterChanged{position}` (RS-3); `AbstractStepRejected{position, transition, cause}` with cause `Precondition{clause}`, `Frame{code}` or `Postcondition` (RS-4); `NoAbstractMatch{position}` (RS-5, or an empty AX-2 set); `Divergence{constraint}` (RS-7: an `F_A` constraint violated by a lasso whose loop has only `stutter` steps, including the concrete terminal stutter; over an abstract protocol side, MC-1's observable divergence, naming the abstract step class that can move); `AbstractUnfair{constraint}` (an `F_A` constraint violated by a lasso whose loop takes abstract steps). For a protocol abstract subject only, the counterexample additionally admits FSpec FR-379's `RefusalNotPermitted{position, label}` and `TerminalSuccessMismatch{position, direction}` with exactly its members and witness rules. A safety failure is a finite prefix ending at its failing step; a liveness failure is a lasso fair under `F_C`. The counterexample carries concrete steps only; replay recomputes mapped states and history values. Over a concrete protocol subject (amended by ADR-027 PX-1) the steps are protocol transition identities with their post-states. An undefined mapping row, argument expression or history update (RE-5) gives a refinement counterexample whose prefix ends at that step, whose `RefinementFailure` is `Undefined{position, row}` (FSpec FR-379), and whose `kind` is `UndefinedEvaluation{where, cause}`. `ProtocolAssumptionNotEstablished` is a separate FSL product outcome and is never encoded in `RefinementFailure`. |
| RC-2 | **Replay.** E9 replay recompiles the concrete package and the abstract subject's package (FR-098, ADR-015), re-executes the concrete steps through the concrete `ModelSystem` as ADR-018 CX-3 does, recomputes history values, `map` and the AX-2 sets along the trace, and reruns `check_step` at the failing position or, for a lasso, checks it fair under `F_C` and evaluates the violated `F_A` constraint over its loop (RS-7). For a lasso, replay recomputes history values and the AX-2 sets over the prefix and one pass of the loop, and refuses `invalid_runtime_input`/`invalid-value` when the history values or the set at the loop's last position differ from those at its entry, as ADR-018 CX-3 refuses a loop that does not close: EN-1's lasso closes in the product state, which holds them. Positions past the recomputed loop are read by ADR-018 SM-8's lasso evaluation; the `F_A` constraints and RS-7 read state only, so their past reach is 0 and one loop pass decides them. Agreement on an ordinary `RefinementFailure` settles `reproduced-with-evaluated-witness` and the item `refuted`. A recomputed failure of a different kind or at a different position settles `inconclusive`, `ReplayParity`. For `ProtocolAssumptionNotEstablished`, replay uses the distinct `ProtocolAssumptionWitness` arm in FR-145, reconstructs both paired paths and their checked identities, and recomputes every predicate in `S` and the named `I` predicate. Agreement reproduces the typed FSL outcome but keeps the item `inconclusive`; mismatch settles `inconclusive`, `ReplayParity`. ADR-018 CX-3's refusals apply unchanged. Over a concrete protocol subject (amended by ADR-027 PX-2) replay re-executes the steps through `ProtocolSystem` with ADR-027 PX-2's refusals, and checks a lasso fair under `F_C` over ADR-027 PA-1's classes, scheduler constraints included. An `UndefinedEvaluation` counterexample replays by ADR-018 UE-5 over the recomputed history values and mapped states: the first undefined evaluation along the prefix at `where`, with an equal cause, reproduces it. |
| RC-3 | **Source arm.** An ordinary counterexample packet uses ADR-018's `ReplaySource::ModelTrace` with the refinement node's identity, and the arm result names the `RefinementFailure` it reproduced. `ProtocolAssumptionNotEstablished` uses FR-145's separate `ReplaySource::ProtocolAssumption` arm; its result names the typed cause it reproduced and does not settle the item `refuted`. |

### 6a. The simulation certificate and its checker

A `proved` safety half rests on a simulation relation between the concrete
subject, with its history values, and the abstract subject. EN-1 hands that
relation over as a certificate, and a checker in the qualified core accepts
it with its own code, reading nothing from EN-1's search but the
certificate (ADR-029 CB-2, RU-2).

| ID | Rule |
| --- | --- |
| CT-1 | **Certificate.** A `SimulationCertificate` names the refinement node, the concrete and abstract `package_id`s and the request's obligation identity, and holds the relation: a list of positions, each a concrete state key, the history values (FSpec FR-378's encoding) and the abstract candidate set as sorted abstract state keys; for each concrete initial state, in the subject's order, the index of its position; and for each position, one entry per concrete successor in FR-120's canonical transition order, each the transition identity, the index of the post position and the `Taken` that `check_step` returned. EN-1 writes it from the retained product of a safety half that completed with no failure. |
| CT-2 | **Check rule.** `check_simulation_certificate`, a layer-6 entry of `fsl-replay` beside `replay`, recompiles both packages (FR-098) and re-admits both subjects from the byte provision. It accepts exactly when: (a) for each concrete initial state, `check_initial` passes with the position the certificate names for it; (b) for each position, the concrete successors that FR-120's `ModelSystem` computes are exactly the listed entries, in order; and (c) for each entry, `check_step` from that position passes with the listed post position and `Taken`. A relation that holds the initial states and is closed under (b) and (c) is a step-wise simulation, so every concrete behaviour passes the step rules: the safety half holds. The checker calls the same `check_step` as EN-1 and replay (RS-1), so it adds no second step semantics. |
| CT-3 | **Verdict path.** A safety half that EN-1 proves leaves S6c with its certificate over ADR-018's E11, as a refutation leaves with its counterexample, and its `proved` settles only after the checker accepts. A rejection settles `inconclusive`, `CertificateRejected{rule, at}` (ADR-018 PC-2), naming the check that failed and the position it failed at. A checker that a caller limit (FR-126's `max_states`, `max_transitions`) stops settles V-7, naming the limit. |
| CT-4 | **Certified and uncertified proofs.** A `proved` whose every half was accepted by a core certificate checker carries ADR-018 PC-1's `Certified` label. A `proved` that rests on a half with no core checker settles `proved` all the same, labelled `Uncertified`, which says it is not qualified evidence (ADR-018 PC-1, ADR-020 RU-7). This record specifies the checker for the safety half only, so a refinement with a liveness half (`F_A` non-empty) settles `proved`, `Uncertified`. RE-2 per-step records settle by their own backends' rules (ADR-012). |

### 7. One mechanism, with the abstraction relation as its code-side premise

**Decision.** Model-to-model refinement and FSpec FR-177 protocol refinement
are one mechanism: a behaviour-inclusion check over two explored
`TransitionSystem`s through an authored mapping, decided by `check_step` on
the EN-1 product. The model-to-code abstraction relation is a separate
mechanism: a representation binding that supplies the abstraction function
for code-side `operation-contract` claims. It shares only the per-step
obligation shape of RE-2, and it is discharged by CG's backends.

| | Model-to-model (this record) | Protocol refinement (FSpec FR-177) | Abstraction relation (FSpec FR-353) |
| --- | --- | --- | --- |
| Both sides | two checked packages, each a model subject with a `ModelSystem` (FR-120) | two protocol models with an exact correspondence | a model element and a Rust item named by `RustPath` (ADR-017 AR-2) |
| Who explores the sides | FSL layer A (`fsl-analyze`), EN-1 over both | FSL layer A (`fsl-analyze`), EN-1 over `ProtocolSystem` (ADR-027 TS-1) | neither side; Kani and Verus check the code |
| Mapping | `map` from concrete to abstract state, plus the step map | correspondence relation, visible-step matching, internal steps | model key to Rust path; the abstraction function is reading the bound representation |
| FSL check | S3 typing (RM-4, RM-5); `check_step` at S6c | the same `check_step`, with each concrete step's explicit row giving its observation label or making it internal (ADR-027 PR-2), the abstract control state hidden and tracked by AX-2's set, plus divergence-freedom, refusal-set, terminal-success and assumption checks on the same product | S3 key and syntax checks (ADR-017 AR-3); per-item unbound refusal at export (AR-4) |
| Claim kind | `temporal-satisfaction` (RE-1); `operation-contract` per step (RE-2) | `refinement` | none; a premise of the `operation-contract` claim it binds |
| Stage | S3, S4, E10 to S6c; SMT through S5, E7, S6b | S3, S4, then S6c | S3, S4, layer-4 export, then CG at S6b |

| ID | Reason |
| --- | --- |
| MC-1 | **FR-177 is the same check with more observations.** FR-177's "permitted internal steps" are `stutter` rows, its visible-step matching is the step map with the observation as label, and its paired initial states are RS-2. Divergence-freedom is part of FR-177's own relation: a protocol refinement refutes an observable divergence, a loop of internal steps at a specification state that can move, whatever fairness says, where a model refinement reads stutter tails by abstract fairness (RS-7). That check, its refusal sets, terminal-success matching and assumption weakening are further checks over the same product edges and states. One `check_step`, one product and one counterexample type serve both. Amended by ADR-027 PR-2: the protocol `TransitionSystem` is `ProtocolSystem` (ADR-027 TS-1). Each concrete step's observation comes from its explicit row (RM-5): a row to an abstract node or operation makes it visible with that abstract step's observation label, `stutter` makes it internal, and `any` admits either; nothing is visible or internal by rule. Which abstract steps are internal is the refinement's internal list. The abstract protocol's rest points, binders, queues and instances are hidden fields tracked by AX-2's set, closed under abstract internal steps after every concrete step. |
| MC-2 | **The abstraction relation has no explored side.** FSL never resolves a `RustPath` (ADR-017 AR-2), so it cannot run `check_step` on code. Its claims are `operation-contract` claims over code, and Kani and Verus establish each implementation function against its operation's contract through the bound representation. That is RE-2's per-step obligation with the code as the concrete side, discharged at CG. For example, if the concrete counter model's `inc` operation is bound to a Rust compare-and-set function, the code obligation proves that function's precondition, frame and postcondition under the declared invariant; the invariant itself is established initially and preserved by each bound operation before it can be assumed by this obligation. The model-to-model refinement remains a separate checked declaration. |
| MC-3 | **They compose vertically.** An abstract model refined by a concrete model whose operations are bound to code gives three layers: the abstract claims hold for the concrete model by CO-3, and the concrete model's `operation-contract` claims hold for the code through the abstraction relation. The two mappings stay separate declarations with separate keys. |

### 8. Worked example: a counter refined by a compare-and-set implementation

**Abstract model.** Domain package `example/counter-spec`: object type
`Counter` with `value: Int[0, 2]`, population `counters`, operation `inc()`
with frame `modifies [value]`.

**Concrete model.** Domain package `example/counter-cas`: object type
`Counter` with `value: Int[0, 2]`, `tmpA: Int[0, 2]`, `busyA: Boolean`,
`tmpB: Int[0, 2]`, `busyB: Boolean`, population `counters`. Two workers, A
and B, each read `value` into a scratch field, then write it back with a
compare-and-set. Operations: `beginA()` with frame `modifies [tmpA, busyA]`,
`commitA()` with `modifies [value, busyA]`, `retryA()` with `modifies
[busyA]`, the same three for B, and `peek()` with an empty frame.

```text
profile v   = "filament.value.complete/v1" …;
profile inf = "filament.temporal.infinite-trace/v1" …;
model Spec = "example/counter-spec" …;
model Impl = "example/counter-cas" …;

pre  CanInc     using v on Spec::Counter::inc     { self.value < 2 }
post Inc        using v on Spec::Counter::inc     { pre(self.value) < 2 and self.value = pre(self.value) + 1 }

pre  BeginAPre  using v on Impl::Counter::beginA  { not self.busyA }
post BeginAPost using v on Impl::Counter::beginA  { self.busyA and self.tmpA = pre(self.value) }
pre  CommitAPre using v on Impl::Counter::commitA { self.busyA and self.tmpA = self.value and self.value < 2 }
post CommitAPost using v on Impl::Counter::commitA { pre(self.tmpA) < 2 and self.value = pre(self.tmpA) + 1 and not self.busyA }
pre  RetryAPre  using v on Impl::Counter::retryA  { self.busyA and self.tmpA != self.value }
post RetryAPost using v on Impl::Counter::retryA  { not self.busyA }
// the same six clauses for B over tmpB and busyB

refinement CasRefinesCounter using inf abstract Spec concrete Impl {   // illustrative spelling (QS-1)
  population Spec::counters from Impl::counters;
  object Spec::Counter from Impl::Counter {
    value = self.value;
  }
  step Impl::Counter::commitA -> Spec::Counter::inc(self);
  step Impl::Counter::commitB -> Spec::Counter::inc(self);
  step Impl::Counter::beginA  -> stutter;
  step Impl::Counter::beginB  -> stutter;
  step Impl::Counter::retryA  -> stutter;
  step Impl::Counter::retryB  -> stutter;
  step Impl::Counter::peek    -> stutter;
  assume fair weak each Impl::Counter::beginA;   // and beginB, commitA, commitB, retryA, retryB, each spelled
  ensure fair weak each Spec::Counter::inc;
}
```

The postconditions carry the guard `pre(...) < 2`. S3's range prover types
`pre(self.value) + 1` over `Int[0, 2]` as `[1, 3]`, which does not conform to
`self.value`'s declared `Int[0, 2]`, so an unguarded `self.value = pre(self.value) + 1`
refuses `Unproved(Range{required: [0, 2], proved: [1, 3]})`. The guard narrows
the operand to `[0, 1]` inside the conjunction, and the clause checks. The
guard also states what the unguarded clause left implicit: an increment from
`value` 2 has no successor. `CanInc` rules that pre-state out, so no
reachable step is lost.

Every fairness row spells `each`, the granularity meant. With one receiver
and no parameters each operation has one transition identity, so `whole`
would give the same verdicts here; the spelling stays explicit because an
unmarked row is `whole`.

**Subjects.** Universe `counters = {c}`. Abstract initial snapshot: `c` with
`value` 0. Concrete initial snapshot: `c` with every integer field 0 and both
`busy` fields false. Write a concrete state as `(value, tmpA, busyA, tmpB,
busyB)` with `t` and `f` for the Booleans. The mapped state is `value`. RS-2
holds: the concrete initial state maps to `value` 0, the abstract initial
state.

**A stuttering step.** `beginA` from `(0, 0, f, 0, f)` reaches `(0, 0, t, 0,
f)`. Both map to `value` 0, so the `stutter` row passes RS-3. The concrete
model took a step; the abstract model did not move.

**The refinement holds.** The concrete subject has 28 reachable states. Every
edge passes `check_step`: each `begin`, `retry` and `peek` leaves `value`
unchanged, and each `commit` is enabled only when its scratch value equals
`value` and `value < 2`, so it writes `value + 1`, which `CanInc` and `Inc`
admit at the mapped state. Phase 2 finds no SCC that passes the `F_C` filter
while staying at a mapped `value` below 2 with only `stutter` steps: in each
such SCC some `begin`, `commit` or `retry` constraint is enabled at every
state and taken in none. At `value` 2, `inc` is disabled at the mapped state,
so `F_A` admits stuttering there. The
item settles `proved`, basis `closed-scope`, `TerminalValue::Proved{basis:
Exhaustive, certification: Uncertified}` (ADR-018 V-1), since its liveness
half has no core checker (CT-4). By CO-3, an abstract claim such as `always
eventually holds(c.value = 2)`, proved over the abstract subject's stutter
closure under `fair weak each Spec::Counter::inc`, holds for the concrete
subject under `F_C` read through `map`, recorded as FSpec specifies (CO-5).

**A broken refinement: lost update.** Change both commit preconditions to
`self.busyA and self.tmpA < 2` (and the B analogue), dropping the
compare-and-set guard, and drop the `retry` operations and rows. The commit
now writes its stale scratch value plus one. The concrete subject has 36
reachable states. EN-1's phase 1 settles `refuted` (ADR-018 V-4) with this
prefix, the first failing edge in canonical breadth-first order:

| Position | Concrete state | Mapped `value` | Step into this position | `check_step` |
| --- | --- | --- | --- | --- |
| 0 | `(0, 0, f, 0, f)` | 0 | initial | RS-2 holds |
| 1 | `(0, 0, t, 0, f)` | 0 | `beginA` → `stutter` | passes RS-3 |
| 2 | `(0, 0, t, 0, t)` | 0 | `beginB` → `stutter` | passes RS-3 |
| 3 | `(1, 0, f, 0, t)` | 1 | `commitA` → `inc(c)` | passes RS-4: `CanInc` at 0, frame, `Inc` from 0 to 1 |
| 4 | `(1, 0, f, 0, f)` | 1 | `commitB` → `inc(c)` | fails RS-4: `CanInc` holds at 1 and the frame admits the pair, but `Inc` needs `value` 2 |

The failure is `AbstractStepRejected{position: 4, transition: inc(c),
cause: Postcondition}`. Replay (RC-2) re-executes the four steps, recomputes
the mapped values 0, 0, 0, 1, 1, reruns `check_step` at position 4 and gets
the same failure.

Had the author written both commit rows as `-> any`, position 4 would pass
RS-5 as a stutter: the mapped behaviour 0, 0, 0, 1, 1 is an abstract
behaviour up to stuttering, so the first lost update is invisible to the
refinement. The item is still refuted, later and for a different reason: the
first failing edge is at position 6, where a commit with a stale scratch value
lowers `value` from 2 to 1 (for example `beginA`, `beginB`, `commitA`,
`beginA`, `commitA`, then `commitB` from `(2, 1, f, 0, t)` to `(1, 1, f, 0,
f)`), which no `inc` and no stutter matches, failure `NoAbstractMatch{position:
6}`. A lost update that keeps `value` the same is never reported under `any`.
The step map is what makes "every commit is an increment" part of the claim.

**A broken refinement: divergence.** Keep the compare-and-set model and
replace the `assume` rows by `assume fair weak each Impl::Counter::commitA;
assume fair weak each Impl::Counter::commitB;`. Phase 2 finds the SCC `{(0,
0, f, 0, f)}` with its `peek` self-loop: both commits are disabled there, so
the loop is fair under `F_C`, every step is `stutter`, and `inc` is enabled
at the mapped state 0. The item settles `refuted` with the lasso whose stem is
empty and whose loop is one `peek` step, failure `Divergence{inc}`. The
refutation comes from the `ensure` row: `inc` is a fair abstract constraint,
enabled at 0 and never taken. With the `ensure` row removed the declaration
is a safety refinement, and the same model settles `proved`: endless
`peek` steps are admitted stuttering (RS-7).

**SMT per-step (RE-2), when the SMT path lands.** For the compare-and-set
model each step obligation holds with no invariant, and each `step` record
settles `proved` with `Inductive{depth: 1}`. For the lost-update model the
`commitB` obligation fails from `(1, 0, f, 0, t)`, which satisfies every
concrete invariant (there are none), and settles `inconclusive`,
`InductionNotClosed{depth: 1}`; EN-1's refutation above is the replayable
counterexample.

**A data refinement: ring buffer to queue (RM-8).** Abstract package
`example/queue-spec`: object type `Queue` with `items: Sequence<Int[0, 1]>[0,
2]`, population `queues`, operations `enq(x: Int[0, 1])` (pre: fewer than two
items; post: `x` appended) and `deq(): Int[0, 1]` (pre: non-empty; post: the
result is the first item and the rest remain). Concrete package
`example/ring-buffer`: object type `Ring` with `head: Int[0, 1]` and `size:
Int[0, 2]`, population `rings`; object type `Slot` with `ring:
Reference<Ring>`, `index: Int[0, 1]` and `value: Int[0, 1]`, population
`slots`. `Slot::put(x)` writes `x` into the slot at index `(head + size) mod
2` of its ring and increments `size`; `Slot::take()` returns the value of the
slot at `head`, advances `head` and decrements `size`.

```text
refinement RingIsQueue using inf abstract Q concrete R {   // illustrative spelling (QS-1, QS-10)
  population Q::queues from R::rings;
  object Q::Queue from R::Ring {
    items = seq(i in 0 .. self.size - 1:
              only(s in R::slots where s.ring = self and convert<Integer>(s.index) = (self.head + i) mod 2: s.value));
  }
  step R::Slot::put  -> Q::Queue::enq(self.ring, x);
  step R::Slot::take -> Q::Queue::deq(self.ring);
}
```

`slots` is concrete-only state (RM-2), read as a whole population by `only`.
The `mod` result is an `Integer`, which FSpec FR-149 does not compare with an
`Int[0, 1]` operand, so the row converts the index explicitly.
The receiver `self.ring` is a `Reference<Ring>`, lifted to the abstract
`Queue` with the same key (RM-3). With universes `rings = {r}` and `slots =
{s0, s1}` (indices 0 and 1), the state `head = 1`, `size = 2`, `s1.value =
1`, `s0.value = 0` maps to `items = [1, 0]`. `take` from it returns 1 and
reaches `head = 0`, `size = 1`, which maps to `[0]`: RS-4 passes, `deq(r)`
from `[1, 0]` with result 1 (bound by RM-5) and post-state `[0]`. A broken
`take` that returns the slot at `head + 1` returns 0 from the same state and
is refuted `AbstractStepRejected{…, cause: Postcondition}`, since `deq`'s
postcondition needs result 1.

### 9. Downstream impact and sequencing

**Stage DAG (ADR-011 §1).** No stage or edge is added. The refinement
declaration is an S2 form and an S3 checked node, emitted at S4. Its
`temporal-satisfaction` record routes to EN-1 at ADR-018's S6c over E10;
S6c receives the abstract subject's checked package from the S4 dependency
closure or from the declaring package itself (RM-1). RE-2 and RE-3 records run
on S5 → E7 → S6b. A refutation leaves S6c as an S7 typed witness and replays
through E9 at S8.

**Module DAG (ADR-011 §6.1).** Layer 3 `check` gains the refinement
declaration's checker and `CheckedRefinement`. Layer 5 `model_check` gains
`check_step`, the history and AX-2 product extensions, and the `F_A`
automaton. Layer 6 `replay` gains RC-2 inside the `ModelTrace` arm. The
mapping-row evaluation is a value-typed use of the FE-3 clause evaluator.

| ID | Repository | Change |
| --- | --- | --- |
| DS-1 | FSL | S2 form and S3 checks (RM-1 to RM-6, AX-1 typing); the S4 node; `check_step`, `map_state`, the simulation certificate checker (CT-1) and settlement in `fsl-replay`; the refinement product (RE-1) in `fsl-analyze`; history fields, the AX-2 set, the `F_A` automaton, RM-8's population-valued forms, `MappingUndetermined`; `RefinementFailure` in `TemporalCounterexample`; RC-2 in replay. |
| DS-2 | CG | The EN-1 arm reads form TP-5 and its halves; the SMT arm routes RE-2 per-step `operation-contract` records and RE-3. |
| DS-3 | IR | The SMT encoding of RE-2's step obligation (two models' transition relations and the mapping as terms), with ADR-018 DS-3's state-node admission. |
| DS-4 | Driver | Supplies the abstract subject's package to S6c and to E9 replay. |
| DS-5 | FSpec | §10. |

**Sequencing.**

1. **Specification.** This record, then FSpec (§10), then the FSL compiler
   requirements.
2. **Prerequisite.** ADR-018 steps 2 and 3: FR-120 `ModelSystem`, the
   temporal spine and EN-1 with its SCC phase. Refinement adds nothing to
   that critical path.
3. **Safety half on EN-1.** RM-1 to RM-7, RS-1 to RS-6, phase-1 `check_step`,
   RC-1 and RC-2 for prefix failures, and the §8 holding and lost-update
   cases as the first conformance vectors. It can start as soon as EN-1's
   phase 1 exists.
4. **Liveness half on EN-1.** `F_A`, carrying RS-7, on phase 2, and the
   divergence vector with and without its `ensure` row. Strong fairness in `F_C` or `F_A` comes with the strong-fairness
   feature (ADR-018 FA-5) with no change here.
5. **Auxiliary state.** History fields (AX-1, AX-3) and hidden fields (AX-2,
   AX-4, AX-5). Independent of step 4.
6. **Population-valued mapping expressions** (RM-8), once FSpec specifies
   them (QS-10). Independent of steps 4 and 5.
7. **Transfer** (CO-3, CO-5), as FSpec specifies it (QS-7). It waits on that
   FSpec work, with no interim FSL form.
8. **SMT per-step simulation** (RE-2, RE-3), after IR admits state nodes and
   transition relations and the SMT backend in the contract IR lane exists
   (ADR-018 RU-1, DS-3).
9. **Protocol refinement** (FSpec FR-177) on the same product, over
   `ProtocolSystem` (ADR-027 TS-1, PR-2; MC-1).

State-space reduction (the record ADR-018 IV-7 cites) applies to the refinement product with
one restriction: symmetry over universe keys is sound when the mapping and
the step map treat keys uniformly, which every RM-2 key-preserving map does.

### 10. What FSpec must specify

| ID | Item | Where |
| --- | --- | --- |
| QS-1 | Surface syntax of the refinement declaration in the shared grammar: the header with abstract and concrete model aliases and profile; population, object and field rows; step rows with abstract operation application, `_` arguments, `stutter` and `any`; history rows; `assume` and `ensure` fairness rows, an unmarked granularity read as `whole` | FSpec FR-375 |
| QS-2 | Refinement semantics: RS-2 to RS-8 over model subjects, the key-preserving population map, reference lifting through object maps, hidden fields as existentially chosen abstract state, the rule that a refinement verdict is independent of either model's deadlock opt-out with a concrete terminal state classified by its mapped state (RS-9 to RS-13), and how an abstract `terminal when` predicate is written for the concrete model (RS-11), abstract progress through `F_A` only (RS-7), and the abstract result bound to the concrete result (RM-5, RS-4) | FSpec FR-377, citing FSpec FR-181 and FR-161 |
| QS-3 | History fields: initial value, per-operation update, receiver-only writes, and the rule that an update never removes a step (AX-1, AX-3) | FSpec FR-378 |
| QS-4 | The `filament.checked-package/v2` node for a refinement declaration and its place in the obligation identity | FSpec v2 contract, FR-331 |
| QS-5 | Claim kinds: the whole refinement as `temporal-satisfaction`; the per-step obligations as the existing `operation-contract` row, with the step obligation of RE-2 stated as that row's "implication between the two contracts' clauses"; the `refinement` kind's scope as the `protocol` family only | FSpec FR-290 |
| QS-6 | Counterexample wire: the `RefinementFailure` member and its seven model-subject kinds plus FSpec FR-379's two protocol-relation kinds, `Undefined{position, row}` among them; replay rules of RC-2; the `mapping-undetermined`, `protocol-assumption-not-established` and `replay-parity` inconclusive causes; the distinct typed FSL assumption witness is never an FSpec `RefinementFailure` | FSpec FR-379, FR-331 and the counterexample contract; FSpec FR-360; FSL FR-145 and FR-148 |
| QS-7 | Vertical composition: a claim over a concrete subject discharged from an abstract claim and a refinement (CO-3, CO-5); the per-clause transfer rule over the stutter-invariant fragment, under which a clause with an interval operator (bounded or mixed) or a previous operator does not carry (CO-3, CO-4); fairness implication between `F_A` and the claim's fairness set; transfer of liveness clauses from a verdict over the abstract subject's stutter closure (CO-3); the record FSL implements with no interim form of its own (CO-5); its premises, its basis, and whether FSpec FR-348 covers it or a new FR does | FSpec FR-380 |
| QS-8 | FSpec FR-177's relation stated over the same step rules: internal actions as `stutter`, visible steps as step-map rows with observations, with divergence-freedom, refusal sets, terminal success and assumption weakening as the protocol-only additions (MC-1); divergence, refusal and terminal violations use the corresponding FSpec FR-379 `RefinementFailure` kinds, with divergence decided on the safety product with no fairness as `Divergence` naming the abstract step class that can move. Assumption strengthening remains an FSL typed inconclusive product outcome because FSpec FR-379 explicitly leaves it out of its failure vocabulary. | FSpec FR-177 and FR-379; FSL FR-145 and FR-148 |
| QS-9 | Conformance vectors, each with expected verdict and, for a refutation, a counterexample that must replay: (a) §8's holding case, lost-update case, divergence case refuted with its `ensure` row, and the same divergence model holding as a safety refinement without it; (b) the lost-update model with both commit rows `-> any`, whose first lost update passes as a stutter and which is refuted `NoAbstractMatch{position: 6}` where a stale commit lowers `value` from 2 to 1 (§8); (c) an initial-state mismatch; (d) a `stutter` step that changes a mapped field; (e) a history-field refinement that holds, and the same refinement with the row for the history-backed abstract field removed, so that field is hidden and, with an `ensure` row, the liveness half settles `unsupported`; (f) a hidden-field safety refinement that holds where every functional mapping fails (the coin of §4); (g) a mapping row that evaluates undefined, settling `refuted` with cause `undefined-evaluation` and a counterexample that replays to the undefined value, and a row that is refused, settling `inconclusive`, `mapping-undetermined`; (h) replay refusals and a `ReplayParity` case; (i) a concrete halt at an abstract-terminal state, with the same refinement verdict under every combination of the two models' `terminal` declarations, and with the concrete deadlock-freedom item proved under `terminal when` written from the abstract predicate (RS-11); (j) a concrete halt at a state where the abstract model can move, holding with `F_A` empty and refuted `Divergence` when an `F_A` constraint is enabled there, with the same verdicts under every combination of `terminal` declarations; (k) a mixed clause and a clause using previous, each proved on the abstract subject, that do not transfer, and are checked directly on the concrete subject, with a model where the previous clause's concrete verdict differs; (l) §8's ring-buffer refinement holding, and the broken `take` refuted; (m) an `only` that finds no object, settling `refuted` with cause `undefined-evaluation`; (n) a liveness clause proved over maximal abstract behaviours but refuted over the stutter closure, which does not transfer | FSpec TC-200 neighbourhood and new TCs |
| QS-10 | Population-valued expressions in refinement declarations (RM-8): a concrete population name as the set of its objects, the `count`, `sum`, `exists`, `all`, `only` and `seq` forms, their typing, the declared maximum length of `seq`, and undefinedness of `only` | FSpec FR-376 |
| QS-11 | The abstract protocol side of a refinement declaration (RM-9): `abstract <A>::<protocol>`, the refinement's internal list of abstract step classes, and step rows targeting abstract protocol nodes, with the relation of QS-8 over them | FSpec FR-375, FR-177 and FR-432 |
| QS-12 | The simulation certificate as an accepted certificate kind beside ADR-018 PC-3 and PC-4, with ADR-018 PC-1's label and PC-2's `CertificateRejected` cause for refinement items (CT-1 to CT-4) | FSpec FR-379, FR-331 and FR-281 |

### 11. Rulings on the draft's questions

The plan lead and the owner ruled on the draft's questions on 2026-10-01.
The decisions above carry each ruling.

| ID | Question | Ruling | Where |
| --- | --- | --- | --- |
| RU-1 | Whether an unmapped concrete operation defaults to `any` | **Every concrete operation needs an explicit step row.** An unmapped operation is a compile error, and `any` is written out | RM-5 |
| RU-2 | Whether abstract progress applies with no abstract fairness | **Only when the abstract model declares fairness**, as in TLA+. A safety-only refinement is accepted even when the concrete model spins. FSpec FR-177 keeps divergence-freedom as part of its own relation | RS-7, RS-10, RS-12, RS-13, CO-2, CO-3, MC-1, §8 divergence case, QS-9 (a), (j), (n) |
| RU-3 | Whether transferred claims wait for FSpec | **They wait for FSpec's record (QS-7).** FSL defines no interim form | CO-5, §9 step 7 |
| RU-4 | Whether liveness with hidden fields may settle `unsupported` | **`unsupported` in this version**, as an explicit verdict that names its cause | AX-5 |
| RU-5 | Whether to ask FSpec for population-valued expressions | **Yes, now**, for data refinement such as a queue built from a ring buffer's slots and its head and size | RM-8, §8 data refinement, QS-10 |
| RU-6 | How an undefined mapping row or history update settles | **Refuted**, cause `UndefinedEvaluation{where, cause}`, with a refinement counterexample ending at that step, which replay reproduces; refused and incomplete stay `MappingUndetermined`. ADR-018 RU-5 applies to every proof engine, and the mapping is part of the refinement claim | RM-7, AX-3, RE-4, RE-5, RC-1, RC-2 |
| RU-7 | How a proof without a core certificate checker settles | **`proved`, labelled `uncertified`** (owner, 2026-10-01). Certificate checkers are specified for every engine where a known certificate exists; for refinement that is the simulation relation of the safety half. The label goes per engine as its checker lands | CT-1 to CT-4 |
| RU-8 | Whether an object-type-only model is a valid refinement subject and how a state-machine's fields enter the mapping | **Yes. Object-type-only models are refinable; represent each state-machine field set as an explicit `object` row to another state-machine field set.** A state-machine row is not population-bound, and no single `state_machine` node is required as the refinement subject (owner ruling, 2026-10-26). | RM-1, RM-3, QS-1; QSL-1128 |

## Consequences

- An author can verify a design in layers: prove claims on a small abstract
  model, then show each concrete model refines it and inherit the claims in
  the stutter-invariant fragment through the mapping, recorded as FSpec
  specifies.
- A refinement with no abstract fairness is a safety refinement, as in TLA+;
  `ensure` rows add the liveness half.
- Data refinement builds abstract values from whole concrete populations
  (RM-8).
- Refinement is checked by the same engine, product and counterexample type
  as every other temporal claim over a model, and its counterexamples replay
  as ordinary model traces.
- History values and hidden abstract fields live in the refinement
  declaration and the checker. The concrete model, its clauses and its other
  verdicts are unaffected by them, and the checker guarantees they remove no
  behaviour.
- Step labels make operation correspondence part of the claim, so bugs that a
  state-only mapping would accept as stuttering are refuted.
- Liveness refinement with hidden abstract state settles `unsupported` with
  its cause named; the author maps the field or checks the claim directly.
- FSpec FR-177's protocol refinement has a defined implementation path that
  reuses this record's check.

## Amendments

Made in place, each with an "Amended by ADR-020" note: **ADR-011** §1 (the
S6c row and E10 read the abstract subject's checked package) and §6.1
(layer 3 `Relation` checker, layer A `model_check` with the refinement
product, layer 6 `replay` with `check_step` and the certificate checker); **ADR-012** §3 `Relation` row (the refinement
declaration with its `check` and `requirements` hooks); **ADR-017** RF-1
(FSpec FR-290's state-model refinement row is owned by RE-2; the
spec-versioning and profile-layering gates stay corpus tests), §3 AR-1 (a
second `Relation` declaration with `CheckedRefinement`);
**ADR-018** §1 (property form TP-5 Refinement, settled by EN-1 for both
halves, the SMT backend per step, RE-2, and SMT unrolling, RE-3), V-6
(`MappingUndetermined`), §5 CX-2 (the optional `RefinementFailure` member)
and IV-7 (its transfer restriction is this record's CO-3 and CO-4, which
also exclude previous operators).

ADR-017 §5 PF-7 item 5, the protocol transition system as ADR-027 amends
it (ADR-027 carries that text), is the `ProtocolSystem` on
which protocol refinement runs this record's product (MC-1); this record
cites it and does not amend it.

## Alternatives Considered

- **State-only mappings, as in TLA+.** Rejected as the only form. FSL
  behaviours carry transition identities, so the step map is available at no
  cost and refutes bugs that a state-only mapping reads as stuttering (§8).
  `any` keeps the state-only reading for a step where the author wants it.
- **History and prophecy variables as ordinary fields of the concrete
  model.** Rejected. They would enter the concrete package, its successor
  relation and every other verdict about it, and the side argument that they
  remove no behaviour would be the author's. AX-1 and AX-3 keep history out of
  the model and make the argument a checker rule; AX-2 replaces prophecy for
  safety.
- **A relational mapping written as a Boolean predicate over concrete and
  abstract states.** Rejected. Evaluating it needs enumeration of abstract
  candidates at every state. Hidden fields give the same expressiveness
  where it matters, with the visible part still a typed function.
- **One concrete step covering several abstract steps.** Rejected for this
  record. Each concrete step is one abstract step or a stutter, as in TLA+;
  a concrete model that batches abstract steps is refined through an
  intermediate model.
- **A new capability kind for model refinement.** Rejected. The whole
  refinement is a temporal property of the concrete subject, and the
  per-step form is FSpec FR-290's existing `operation-contract` row.
- **One mechanism covering the abstraction relation as well.** Rejected. FSL
  explores neither side of a code binding (MC-2); forcing it into
  `check_step` would need FSL to run Rust.
- **Transferring a mixed clause with its intervals counted in abstract
  steps.** Rejected. That reading counts only the concrete steps that are not
  stutter steps, which is not a formula the trace evaluator states over the
  concrete behaviour (ADR-018 SM-1), so its verdict could not be re-checked or
  replayed on the concrete subject. CO-4 checks such a clause directly.
- **Abstract initial condition as a predicate.** Rejected. Model subjects
  have initial snapshots (ADR-018 SM-2), and RS-2 compares by state key.

## References

- Owning ticket: Linear QSL-367. Built on ADR-018 (Linear QSL-366). Sibling
  features on EN-1: QSL-365 (strong fairness), QSL-368 (state-space
  reduction), QSL-369 (EF and AG EF), QSL-370 (hyperproperties).
- ADR-017's refinement gates and abstraction relation: Linear QSL-40,
  QSL-39 and QSL-36; CG Verus and Kani consumers IR-32 and IR-93; the planned
  SMT backend and its parity corpus IR-33.
- The FSpec half, FSpec FR-375 to FR-380 (Linear STD-133): FR-375 the
  declaration, FR-376 population-valued expressions (QS-10), FR-377 the
  step rules and engines (QS-2), FR-378 history and hidden fields, FR-379
  verdicts, counterexamples and replay (QS-6), FR-380 transfer (QS-7); and
  FSpec FR-177 for protocol refinement over the same step rules (QS-8).
- Liveness refinement with hidden abstract fields, explored later: Linear
  QSL-380.
- The protocol transition system whose amendments RM-5, RM-6, CO-4, MC-1,
  RC-1 and RC-2 carry: ADR-027, Linear QSL-396.
