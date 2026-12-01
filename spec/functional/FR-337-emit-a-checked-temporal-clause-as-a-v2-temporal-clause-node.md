---
id: FR-337
title: "Emit a checked temporal clause as a v2 temporal clause node"
type: FR
relationships:
  - target: ix://agent-ix/filament-spec-language/US-015
    type: implements
  - target: ix://agent-ix/filament-spec-language/ADR-011
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/ADR-018
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/FR-093
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/FR-123
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/FR-125
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/FR-104
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/FR-381
    type: references
  - target: ix://agent-ix/filament-spec-language/FR-383
    type: references
  - target: ix://agent-ix/filament-spec-language/FR-447
    type: references
  - target: ix://agent-ix/filament-spec-language/FR-218
    type: references
  - target: ix://agent-ix/filament-spec-language/FR-326
    type: depends_on
---
# FR-337: Emit a checked temporal clause as a v2 temporal clause node

## Description

The S4 package emitter (ADR-011 layer 4 `package`, edge E4) SHALL emit each
checked temporal clause as one `filament.checked-semantic-graph/v2` node with
`node_tag: "temporal"` and `semantic_form: "temporal_clause"`, whose body is
the `filament.op.temporal.clause` application FSpec FR-370 states, and FSL's
I2 reader SHALL read that node back. This is the compiler side of FSpec
FR-370 (ADR-018 QS-11): FSpec owns the body, the operation identities, the
member kinds and the reader's refusals; FSL emits them from its checked
clause and reads them through its I2 reader. It also states the S3 check
of an `on each` activation's `when` guard and of the clause's captures, which
S4 lowers into the node, and how the engine observes a capture.

## Use case

A verification operator compiles a unit with a liveness claim under weak
fairness. The emitted package carries the clause as a temporal node that
any FR-370 reader admits, so the claim's obligation identity, its fairness
set and its intervals are the same for FSL, the model checker and every
backend that reads the package. They also write a response claim that
starts at every state where a counter reaches 2, `on each (q: M::Counter)
when (c.value >= 2)`: the package carries the activation's trigger and
guard, so the checker reads the guard from the package, not from the
request. They also fix the counter's value at the activation, `capture n:
Int[0, 3] = c.value;`, so a later reading cannot replace it: the package
carries the capture's initializer and the checker reads it from the package
too.

## Semantic authority and boundary

FSpec FR-370 owns the node's body, the `filament.op.temporal.*` catalog
entries, the `temporal_interval` and `fairness` member kinds, the placement
and profile-fit rules and the reader order (References). This requirement
specifies what FSL's emitter writes from its checked clause and what its I2
reader returns.

## Inputs

- A checked temporal clause (FR-123): its profile selection, `over`
  parameter, clock role, activation, captures, resolved fairness set,
  property form and checked formula. For an `on each (q: T) [when (g)]`
  activation, the parameter `q` with its resolved type `T` and, when `g` is
  written, the typed guard (§ "`on each` activation at S3").
- The package's clause profile selections (`profile_selections`) and the node keys
  FR-092 mints.

## Outputs

- One v2 node per distinct checked clause, its body as FR-370 states, with
  `semantic_type` the package's `scalar_type`/`boolean` node and every
  occurrence of role `claim`.
- One identity triple `[node, role, ordinal]` per `claim` occurrence of the
  clause node: `node` is the emitted node's FR-322 NodeId, `role` is
  `claim`, and `ordinal` is that occurrence's ordinal (O-07). Node ids are
  content-addressed, so two structurally identical clause declarations share
  one node and differ only by occurrence ordinal (FR-088-AC-3); each
  declaration has its own triple. The triple is the clause root of FR-338's
  automaton-state context.
- The clause's `over` node: the NodeId of the parameter node the first
  argument of the `filament.op.temporal.clause` application references. A
  clause always has an `over` node: FSpec FR-370 admits no temporal clause
  without an `over` parameter (FR-370-AC-13), and S1 refuses one with
  `invalid_syntax`/`unexpected-token` at the token that stands where `over` is
  required.
- From the I2 reader: the checked clause's v2 view, or FR-370's refusal
  with its locus.

## Behavior

For FR-621's source-analysis exception, the clause's identity triple and
`over` reference MAY be resolved from its typed identity row retained by the
canonical emitter when an unrelated temporal declaration lacks a clock
selection. This is an identity lookup, not an admitted clause view. Unknown
or unavailable roots retain FR-621's refusal rules; every byte-package I2
lookup and evaluation view below retains strict admission.

- The emitter SHALL write the body as one `filament.op.temporal.clause`
  application with one `temporal_profile` law, equal to the package's
  `profile_selections` row of that role, and the six arguments over, clock,
  activation, captures, fairness and formula, in that order (FSpec FR-370).
- The emitter SHALL write each temporal operator of the formula as an
  application with its own `filament.op.temporal.*` identity, and each `holds`
  atom's Boolean operand as FR-093 lowers a Boolean expression.
- The emitter SHALL write an interval operator's member as
  `temporal_interval` with `{lower, upper}` as decimal strings, an `[a,*]`
  operator's interval as `{lower, upper: null}`, and an unbounded
  operator's interval as `null` (FSpec FR-370).
- The emitter SHALL write an interval of a clause under the finite-window
  profile as `temporal_interval` `{lower, upper}` of its integer tick bounds,
  never as a `timed_interval` or a rational. The check admits only integral
  closed tick intervals under that profile (FR-326), so an interval of another
  shape reaching the emitter breaks the check's invariant: the emitter SHALL
  fail with an internal fault (`StageFailure::Fault`) and SHALL NOT refuse it
  as a binding or write it.
- The I2 reader SHALL refuse a clause node selecting the finite-window profile
  whose interval member is a `timed_interval` or a `temporal_interval` with
  `upper: null`, `invalid_package`/`operation-member-mismatch` (FSpec FR-370),
  so a package from other bytes meets the same rule at read time.
- The emitter SHALL write one `filament.op.temporal.fair` application per
  member of the resolved fairness set, in fairness-set order, each with the
  resolved `fairness_kind` and `granularity`, so an unmarked constraint and
  its written `weak whole` form emit identical bytes (ADR-018 FA-6).
- The emitter SHALL write strong previous as `filament.op.temporal.once` with
  interval `{lower: "1", upper: "1"}`.
- The emitter SHALL emit, for every clause, a node that carries the
  clause's `over` reference and one `claim` occurrence per declaration, so
  the identity triple and `over` node are derivable from the package alone.
- The emitter SHALL write the `over` argument as a reference to the
  parameter node, never as a value.
- The concrete binding of an `over` parameter comes from the model subject
  a check explores (FR-125), not from the package.
- A consumer resolves a clause root against the package (FR-338 states the
  checker's resolution) and takes the `over` node only from the package;
  it takes neither a clause the package does not hold nor an `over` node
  from its caller.
- The I2 reader SHALL return, for each `claim` occurrence, its identity
  triple and its `over` node.
- If a looked-up clause root names a NodeId the package does not hold, a
  node that is not a `temporal`/`temporal_clause` node, or an occurrence
  whose role or ordinal differs, then the I2 reader SHALL return the lookup
  refusal `clause-root-unresolved` at the looked-up triple. This is a
  FSL lookup result, not an FR-370 package refusal, because the package
  itself is well-formed. Whether it rejects a certificate or refuses a
  request is decided by the caller: FR-338 refuses the request when the
  request's own clause root is unresolved and rejects the certificate when
  a key's context root is.
- The emitter SHALL key the node and its dependencies by FR-322's
  application-node rule, so equal checked clauses emit equal node keys and
  a different interval, fairness set or profile emits a different key.
- The I2 reader SHALL admit an emitted temporal node.
- The I2 reader SHALL refuse a node that breaks an FR-370 rule with
  FR-370's code at FR-370's locus, in FR-370's reader order.

### `on each` activation at S3

An `on each (q: T) [when (g)]` activation, written over an `over (c: U)`
parameter, names the clause's trigger binder `q` and, optionally, its guard
`g`. Over a model subject every position the clause reads is a candidate
activation, and `q` names the activation's object: the instance's object at
the activation position, the object `c` names there. `q` is an alias of
that object that the guard may read, as a hybrid claim's guard reads its
`on each` parameter (FR-447).

- S3 SHALL resolve `T` as it resolves every parameter type of the clause
  (`TemporalCause::ParameterType`, with the type-form fault's code and tag:
  `missing_declaration`/`missing-name` for a name that resolves to nothing).
- S3 SHALL refuse an `on each` parameter whose resolved type `T` is not
  `U`, the `over` parameter's resolved type, with `ill_typed`/
  `type-mismatch` at `T`'s type form, as FR-447 refuses a hybrid claim's
  `on each` parameter of another model (FR-447-AC-9).
- S3 SHALL refuse an `on each` parameter named as the `over` parameter is
  with `conflicting_declaration`/`duplicate-declaration` at the binder's
  name, naming both declarations, as FR-447 refuses a repeated capture name.
- S3 SHALL type `g` as it types a `holds` condition of the clause, with the
  `over` parameter bound at slot 0 and the trigger binder `q` at slot 1,
  both of type `U`, and nothing else of the clause in scope: no `self`,
  each field read through `c` or `q` a model read of the activation
  position's current state, and the guard a population position (FR-391),
  so the populations it names join the clause's named populations. Its
  nodes are located at the guard's own expression tree.
- The trigger binder SHALL be in the scope of the guard alone: S3 SHALL
  refuse a read of `q` in a `holds` condition with `missing_declaration`/
  `missing-name` at the read, the cause an unresolved name has.
- S3 SHALL refuse a guard whose type is not `Boolean` with `ill_typed`/
  `non-boolean-root` at the guard, as it refuses such a `holds` condition
  and such a protocol activation guard (FR-381).
- S3 SHALL check the guard's definedness as a `holds` condition's (FR-104
  definedness over the current-state observation) and SHALL refuse an
  undischarged obligation with `undefined_expression` and FR-104's tag
  (`unproved-range`, `unproved-nonzero`, `unproved-presence`) at the
  operation that carries it. Two undefined readings remain possible at run
  time, and neither is an S3 obligation: a read through `c` or `q` at a key
  whose object does not conform to `U`, or at which no object is held,
  which is FR-125's `absent-key` undefined value; and a kernel undefined
  value reached through a Kernel-checked function the guard calls (a function
  of a package checked under `CheckMode::Kernel`, FR-952, which a run selects
  through its request's `package` member; a unit a `native-run/1` request
  compiles from source is checked under `Linked`), such as
  that function's integer `mod` by a divisor that may be zero
  (`division-by-zero`). A possibly-zero `mod` or `div` written in the guard
  itself is an `unproved-nonzero` obligation and S3 SHALL refuse it under
  Linked (FR-495-AC-3, FR-952), because a declared clause is always checked
  Linked. Either ends the run with
  `kind: UndefinedEvaluation` located at the activation (FR-126), never a
  false guard.
- S3 SHALL check the activation, the binder's type and name and then the
  guard, before the clause's `holds` conditions, the activation preceding
  the body in source, so a clause with a defect in both refuses at the
  activation.
- An absent guard is the guard that is always true, and S3 SHALL record it
  as absent: `on each (q: T)` checks to `Activation::Each { guarded: false
  }` with no guard, and `on each (q: T) when (true)` to `Activation::Each {
  guarded: true }` with the guard `true`. They are different checked
  clauses, as the protocol activation forms are (FR-381 "Activation"):
  FR-338 keys the first with activation `"each"` (a bounded or TP-4 clause)
  or `"infinite"` (an infinite-trace TP-1 or TP-3 clause) and the second with
  `"each-when"`.
- The checked clause SHALL keep the typed guard, with its evaluation slot
  count, beside its `holds` conditions, so the letter seam (FR-125) and the
  certificate checkers (FR-338, FR-339) read the guard from the checked
  package.
- Every refusal above uses an existing code and tag; this requirement adds
  no refusal cause and no wire-visible field. The `T`-is-not-`U` and
  repeated-name refusals are new sites of the existing `ill_typed`/
  `type-mismatch` and `conflicting_declaration`/`duplicate-declaration`
  causes.

### `on each` activation at S4

- The emitter SHALL write the activation argument of an `on origin` clause
  as the aggregate that binds `kind` to the text `origin` alone.
- The emitter SHALL write the activation argument of an `on each (q: T)`
  clause as the aggregate that binds `kind` to the text `each` and
  `trigger` to a reference to the `value`/`parameter` node of `q` (name
  `q`, level 1, `semantic_type` `T`'s type node, which is `U`'s), as FR-447
  writes a hybrid claim's trigger and FR-383 a protocol's. The `over`
  parameter stays at level 0.
- The emitter SHALL record the trigger node's one `expression` occurrence,
  and a `type` occurrence of its type node, at the binder's name, as it
  records the `over` parameter node's at the `over` parameter's name.
- When the clause writes `when (g)`, the emitter SHALL also bind `guard` to
  `g`'s term, lowered as FR-093 lowers a Boolean expression and as a `holds`
  condition is lowered: a read of `c` is a reference to the `over`
  parameter's node, and a read of `q` a reference to the level-1 trigger
  node, as FR-447 lowers `ActivationVariable`. With no `when`, the aggregate
  binds no `guard` (FSpec FR-370: absent otherwise).
- The emitter SHALL key the clause node over the guard and the trigger node
  by FR-322's application-node rule, so `on each (q: T)` with no guard,
  `on each (q: T) when (true)` and `on origin` emit three different clause keys and checked-package values; a different guard or a renamed trigger binder emits a different clause key and checked-package value, while reformatting leaves the checked-package value unchanged, as
  FR-383-AC-2 and FR-383-AC-14 state for a protocol.
- The I2 reader SHALL return for an emitted `each` clause the identity
  triple and `over` node of "Outputs", never the trigger node as the `over`
  node.
- The I2 reader SHALL admit an emitted `each` clause node. FSpec FR-370
  states no reader refusal for the activation argument, so this requirement
  adds none.

### Captures at S3

A capture `capture n: T = e;` fixes the value of `e` at the position where an
instance of the clause activates and keeps it for that activation (FSpec
FR-093: immutable, evaluated once at the activation anchor). S3 checks it as
FR-381 checks a protocol capture and keeps it.

- S3 SHALL resolve `T` as it resolves every parameter type of the clause
  (`TemporalCause::ParameterType`: `missing_declaration`/`missing-name` at
  the type form for a name that resolves to nothing).
- S3 SHALL type `e` as it types a `holds` condition of the clause (the
  current-state observation at the activation position; each field read
  through `c`, `q` or an earlier capture of object type a model read; the
  initializer a population position, FR-391, so its populations join the
  clause's named populations), with the `over` parameter `c` at slot 0, the
  trigger binder `q` at slot 1 when the activation is `on each`, and the
  captures written earlier at the following slots in source order (the first
  capture is slot 2 under `on each` and slot 1 under `on origin`, where there
  is no `q`), and nothing else in scope: no `self`. Its nodes are located at the
  initializer's own expression tree.
- S3 SHALL refuse an initializer whose type is not the declared type `T`
  with `ill_typed`/`type-mismatch` at the initializer, retaining `capture`,
  `expected` and `actual`, as FR-381 refuses a protocol capture.
- S3 SHALL check the initializer's definedness as FR-381 checks a protocol
  capture's (FR-104 definedness over the current-state observation) and SHALL
  refuse an undischarged obligation with `undefined_expression` and FR-104's
  tag at the operation that carries it; a possibly-zero `mod` or `div`
  written in the initializer is refused `undefined_expression`/`unproved-nonzero`
  under Linked (FR-495-AC-3, FR-952). A kernel undefined value reached through
  a Kernel-checked function the initializer calls, and a read at a key that
  holds no object of the required type (`absent-key`), remain run-time
  undefined readings (§ "Capture observation").
- A capture is in the scope of the captures written after it and of the
  `holds` conditions of the formula. It is not in the scope of the
  activation's `when` guard, which decides whether the activation exists
  before any capture is fixed, and not in the scope of an earlier capture's
  initializer or its own. S3 SHALL refuse a read of a capture where it is not
  in scope (a later capture, itself, or the guard) with `missing_declaration`/
  `missing-name` at the read, the cause an unresolved name has.
- S3 SHALL refuse a capture whose name is the `over` parameter's, the
  trigger binder's or an earlier capture's with `conflicting_declaration`/
  `duplicate-declaration` at the capture's name, naming both declarations,
  as it refuses a repeated trigger binder.
- S3 SHALL check the activation (binder, type and name, then guard) first,
  then the captures in source order, then the `holds` conditions, so a clause
  with a defect in more than one refuses at the earliest in that order.
- The checked clause SHALL keep its captures in source order, each as name,
  declared type, typed initializer and evaluation slot count (the number of
  binders in scope for the initializer, `c`, `q` when `on each` and the
  earlier captures, that is `1 + e + j` for the zero-based `j`th capture,
  `e` being 1 for `on each` and 0 for `on origin`; a `holds` condition's
  count is `1 + e + k` for the `k` captures), beside the
  guard and the `holds` conditions, so S4, the letter seam (FR-125) and the
  certificate checkers (FR-338, FR-339) read them from the checked package.
  Each `holds` condition's slot names SHALL list the captures after `c` and
  `q`.
- The clause's extent already ranges over each capture's type position
  (`temporal-satisfaction`); this requirement does not change that record.
- Every refusal above uses an existing code and tag; this requirement adds no
  refusal cause and no wire-visible field.

### Captures at S4

- The emitter SHALL write the captures argument as the aggregate with one
  binding per capture, in source order, each named by the capture and holding
  the initializer's term, lowered as FR-093 lowers a Boolean or value
  expression and as a `holds` condition is lowered: a read of `c` is a
  reference to the `over` parameter's node, a read of `q` a reference to the
  level-1 trigger node and a read of an earlier capture a reference to that
  capture's node. A clause with no capture keeps the empty aggregate.
- The emitter SHALL mint, for each capture, the capture's own
  `value`/`parameter` node, named by the capture, with `semantic_type` the
  type node of its declared type `T`, at level `1 + e + j`, where `e` is 1 for
  an `on each` activation and 0 for `on origin`, and `j` is the capture's
  zero-based position in source order (the trigger is level 1 and each
  capture the next, as FR-383 numbers a protocol's, never by source offset).
  The node is keyed by FR-322's parameter-node rule over its name, level and
  type, so the node does not depend on the initializer: the initializer's term
  is in the captures aggregate, and an `holds` read of the capture is a
  reference to this node. The emitter SHALL record the node's one
  `expression` occurrence, and a `type` occurrence of its type node, at the
  capture's name.
- The emitter SHALL lower a `holds` condition's read of a capture as a
  reference to the capture's node.
- The emitter SHALL key the clause node over the captures aggregate by
  FR-322's application-node rule, so a clause with a capture and the same
  clause without it, a renamed capture, a changed initializer, a changed
  declared type, two captures in the other order and an added capture each
  emit a different clause key and checked-package value, while reformatting emits
  the same checked-package value. The emitted capture nodes enter the clause node's dependencies
  as references of its body. A capture does not change the clause's `claim`
  occurrence, identity triple or `over` node. A `requires temporal Due;`
  requirement (FR-218-AC-16) binds `Due`'s position among the unit's temporal
  clauses and is carried by the emitted clause node of that position (the
  protocol's `requirements` set holds the temporal clause nodes, FR-383), so
  its key is that clause node's key: it is the same for the clause emitted
  twice and different from the key of the same clause without its captures.
- The I2 reader SHALL admit an emitted clause with captures and return its
  identity triple and `over` node of "Outputs", never a trigger or capture
  node as the `over` node. FSpec FR-370 states no reader refusal for the
  captures argument beyond its shape (an aggregate of named bindings), so this
  requirement adds none.

### Capture observation

- For an instance of the clause at an activation position, the engine
  (FR-126) SHALL read the guard first (FR-125 "The `on each` activation
  guard"); only when the guard is true, or the activation is `on origin`
  (position 0) or has no guard, SHALL it evaluate the clause's captures, in
  source order, once, through the clause evaluator over that position's
  observation, with the `over` parameter bound as FR-125 "Instancing" binds
  it, `q` bound to the same reference and each earlier capture bound to its
  value. Where the guard is false no capture is evaluated and no capture can
  be undefined.
- A capture's value SHALL be fixed for that activation: a later position does
  not re-evaluate it, and a capture of one activation never satisfies another
  activation's condition.
- A capture whose evaluation is undefined (a read at a key whose object does
  not conform to the required type or at which no object is held,
  `absent-key`, or a kernel undefined value such as `division-by-zero`) SHALL
  end the run with `kind: UndefinedEvaluation` located at the capture
  (FR-126), never a default value and never a false capture. A capture
  evaluation that gives no reading SHALL stop the check as a guard
  evaluation that gives none does (FR-125), and one that returns `Incomplete`
  naming an exhausted counter stops it with `ResourceExhausted` (FR-126).
- A capture no `holds` condition reads changes no verdict except by the
  undefined reading above: the clause with and without it returns the same
  verdict and counterexample where every capture is defined.
- A clause some `holds` condition of which reads a capture SHALL be decided
  by the engine (FR-126) when every capture a condition reads is
  **keyable**: its declared type is a step identity type (FSpec FR-828) or an
  `Option` of one, or a type whose value set FR-120's `domains()` classifies
  as finite under the subject's universes (`Boolean`, a bounded integer, an
  enum, a reference into a finite population, and their finite compositions).
  Two facts make this sound. First, the engine evaluates the atoms of each
  live obligation under that obligation's own capture vector, so no letter is
  shared between activations whose vectors differ; the letter of an
  obligation is (position, capture vector). Second, the product state's
  automaton component carries each obligation's capture vector (FR-338
  "Capture vectors and bound instances"), so a `Holds` certificate never
  identifies two product states whose futures differ. A keyable capture has
  finitely many values in reachable states (a step identity's labels are
  those of the reachable cycle keys, FR-205), so the product stays finite
  wherever the capture-free product is.
- A clause some `holds` condition of which reads a capture that is not
  keyable (its type's value set is unbounded, such as `Integer`, `Text` or an
  unbounded collection) SHALL be refused by the engine with
  `ModelCheckRefusal::CaptureRead`, naming the clause and the first such
  capture in source order, before any state is explored, and returns no
  verdict; the clause still checks at S3 and is emitted at S4. An unbounded
  capture would give unboundedly many capture vectors, so no finite key set
  and no exhaustive certificate exists. `analyze` reports the refusal on the
  wire as `unsupported_construct`/`not-yet-implemented`.
- The capture's footprint (FR-156 "Atom footprints") SHALL be the locations
  its initializer reads, with the `over` parameter as the receiver of a read
  through `over`, the trigger binder or an earlier capture, joined into the
  atoms' as the guard's is. FR-128's replay and FR-338's and FR-339's checkers
  SHALL read the captures through the same seam, from the recompiled package.

### Clauses S4 does not emit

- A checked clause whose fairness constraint resolves to a protocol target
  (FR-212), or that is checked under the timed profile (FR-234) SHALL be
  refused `unsupported_construct`/`not-yet-implemented`
  (`TemporalCause::NotEmitted`, or `ProtocolFairnessNotEmitted` at the
  protocol-target constraint) and is not compiled into a package, since S4
  writes no protocol fairness member and no timed interval. An `on each`
  activation, guarded or not, and a capture are not reasons to refuse a
  clause `NotEmitted`.
- FR-218-AC-16 and TC-1056 row 23a require a clause with an `on each`
  activation and a capture to check and S4 to mint its node key; they are
  satisfiable now that S4 emits captures.

### Notes for the implementation

- `fsl-analyze/src/model_check/liveness.rs` still returns
  `ModelCheckRefusal::GuardedActivation` for a guarded TP-4 clause (lines
  176 and 283). FR-126 decides such a clause over FR-338's guarded automaton
  and FR-126-AC-16's TP-4 halves require it, so the coding change removes
  that refusal.
- The trait method `ModelLetters::activation` (`pub trait ModelLetters`,
  `fsl-eval/src/model_subject.rs`, lines 178-183) returns
  `Result<AtomReading, Incomplete>`, and so does its production
  implementation `ClauseLetters::activation` (`impl ModelLetters for
  ClauseLetters`, `fsl-eval/src/simulation/model/letters.rs`, lines
  271-278), which today returns `True` unconditionally. FR-125 requires a
  guard evaluation that gives no reading to stop the check as a `holds`
  atom's does, so the trait method's error type widens to `AtomStop` and
  the implementation evaluates the guard.
- `fsl-semantics/src/check/temporal_clause/tests.rs`'s
  `the_package_check_refuses_a_clause_no_emission_writes` expects
  `NotEmitted` for `on each (d: Counter) when (d.level = 1)`; that clause
  now checks and emits.

For QSL-1081 (captures):

- `fsl-semantics/src/check/temporal_clause.rs`'s `is_emitted` stops testing
  `form.captures.is_empty()`, and the checked clause keeps the captures
  beside the guard (`TypedConditions` in `temporal_clause/condition.rs`
  gains the typed initializers; the slot names of every condition list the
  captures after `c` and `q`).
- `fsl-semantics/src/check/lowering/temporal.rs` writes the captures
  aggregate (it writes `GroupTerm::new(Vec::new())` today) and mints the
  capture parameter nodes, with a `TemporalSite::Capture(index)` site for
  their occurrences.
- `ModelLetters` (`fsl-eval/src/model_subject.rs`) gains a capture reading at
  an activation, and `fsl-analyze/src/model_check/liveness.rs` and the
  bounded monitors evaluate each obligation under its capture vector and key
  it as FR-338 "Capture vectors and bound instances" states, refusing with
  `ModelCheckRefusal::CaptureRead` only a read capture that is not keyable
  (QSL-2568).

### Clause names and clock bindings per occurrence

A `temporal_clause` node is shared by every structurally equal clause
declaration, so its identity says nothing about which declaration, name or
clock a consumer is reading. The package therefore carries that information in
two sidecar arrays keyed by `claim` occurrence, not by node, and the emitter
writes them from the checked graph at the same point as the nodes
(FSpec FR-322-AC-342 to FR-322-AC-370).

- The emitter SHALL write exactly one `temporal_clause_names` row
  `{declaration, occurrence, name}` for every `claim` occurrence of every
  `temporal_clause` node, whatever the clause's profile: `declaration` is the
  node's emitted NodeId, `occurrence` is that occurrence's ordinal and `name`
  is the clause's declared name. Two structurally equal clauses with different
  names share one node and carry two rows with their own ordinals and names;
  the name enters no node key, so renaming a clause changes a row and no
  NodeId. A package with no `temporal_clause` node omits the member.
- The emitter SHALL write one `temporal_bindings` row
  `{declaration, occurrence, clock_name, clock}` for every `claim` occurrence
  of a clause whose selected profile is clock-configured (the event-position
  and fixed-sample false-extension profiles, and
  `filament.temporal.timestamped-event.finite-window/v1`): `occurrence` is the
  occurrence's ordinal and `clock_name` and `clock` are that declaration's own
  clock text and `ClockConfiguration`. The configuration is per occurrence,
  not per node, so two declarations sharing a node may carry different
  configurations. The emitter SHALL refuse an occurrence with no clock
  selection, a selection that no occurrence uses, or a selection whose kind
  the profile does not determine, and writes no package. A clause whose
  profile selects no clock writes a name row and no binding, and a package
  with no binding omits `temporal_bindings`.
- The emitter SHALL write no `temporal_bindings` row for a clause under
  `filament.temporal.timed/v1` (FSpec FR-322 "Temporal clock bindings",
  FR-322-AC-386): that profile selects none of the three clock
  configurations and its `clock_name` is `model-time`. For a clause over a
  model subject the model time binding and exact unit come from the
  package's `timed_model` root and `time_source` that the emitter writes for
  the model's `time` declaration (FSpec FR-415), which the reader joins to
  the clause's subject; S3 refuses such a clause over a model with no `time`
  declaration, so no package is written. A clock selection supplied for a
  Timed clause is a selection no occurrence uses and the emitter refuses it
  as in the paragraph above; the reader refuses a `temporal_bindings` row
  supplied for a Timed clause `invalid_package`/`timed-node-reference` at
  that row.
- **Read-back of an explicit clock selection.** A clock selection the
  caller supplied is carried only in the rows it produced
  (`temporal_bindings`, `profile_selections`), never as a declaration, so
  whole-package read-back SHALL admit a selected role and configuration with
  no matching clock declaration and hand the row to the temporal formula
  reader of its clause. It SHALL NOT refuse the selection as a clock with no
  configured declaration. A row for a role no clause writes refuses
  `unused-clock-selection`, and a row whose kind its clause's profile does
  not determine refuses `clock-kind-mismatch`, as at emission. The identity of
  an item that reads the binding is equal when computed from source plus
  selection and from the package alone.
- The emitter SHALL sort both arrays by (`declaration` NodeId, `occurrence`),
  so the order is a function of the checked graph and not of declaration
  order.
- The emitter SHALL return with its `Emission` the join between the in-memory
  checked graph and the emitted ids, so that an in-process caller never derives a
  NodeId: for every `claim` occurrence of a `temporal_clause` node, one
  `TemporalClauseRef { declaration: CheckedNodeId, occurrence, clause }` where
  `declaration` and `occurrence` are the values of that occurrence's
  `temporal_clause_names` row as written and `clause` is the position of the
  clause in the graph's temporal clauses. The `Emission` also returns the
  `profile_selections` rows and the `temporal_bindings` rows exactly as written
  into the lock and the package. These values are the emitter's own output and
  are neither recomputed nor re-derived by a caller; the ids are hash-assigned
  during emission, so deriving them elsewhere would duplicate the assignment and
  could drift from the bytes.

Hyper clauses and hybrid claims write into the same arrays by the rules of
FR-488 and FR-447.

## Acceptance Criteria

| ID | Criteria | Verification |
|----|----------|--------------|
| FR-337-AC-1 | Compiling ADR-018 §6's example unit emits the clause `ReachesTwo` as a `temporal`/`temporal_clause` node whose body is a `filament.op.temporal.clause` application with one `temporal_profile` law naming `filament.temporal.infinite-trace/v1`, a `null` member and the arguments over (a reference to `c`'s parameter node), clock `"model-steps"`, activation `origin`, an empty captures aggregate, one `filament.op.temporal.fair` application (`weak`, `each`, `attemptUpdate`) and the formula `always(eventually(holds(...)))` with `null` intervals; the package's I2 reader admits it. | Test (TC-524) |
| FR-337-AC-2 | The clause written with `fair weak attemptUpdate` and with `fair weak whole attemptUpdate` emits byte-identical fairness applications and equal node keys; changing `each` to `whole`, or the formula's `eventually` to `eventually[0,5]`, changes the node key and checked-package value while retaining the package identity and version. | Test (TC-524) |
| FR-337-AC-3 | `eventually[0,5] holds(c.versionNumber = 2)` under event-position false-extension emits `filament.op.temporal.eventually` with member `temporal_interval` `{lower: "0", upper: "5"}` and an empty fairness argument; strong previous emits `filament.op.temporal.once` with `{lower: "1", upper: "1"}`; under infinite-trace `eventually[3,*] holds(c.versionNumber = 2)` emits `{lower: "3", upper: null}`. | Test (TC-524) |
| FR-337-AC-4 | Fed to FSL's I2 reader, AC-1's node with its arguments reordered fails the schema; with a `null` interval under a bounded profile it refuses `invalid_package`/`operation-member-mismatch`; with a fairness member naming an absent operation it refuses `missing_declaration`/`missing-name`; with a `filament.op.temporal.fair` application inside the formula it refuses `ill_typed`/`operator-ineligible`, each at FR-370's locus. | Test (TC-524) |
| FR-337-AC-5 | Compiling ADR-018 §6's example unit, the I2 reader returns for `ReachesTwo` the triple `[node, "claim", ordinal]` with `node` equal to the emitted node's NodeId and the `over` node equal to `c`'s parameter node; resolving that triple in the recompiled package finds the clause. Two structurally identical clause declarations share one node and the reader returns two triples with distinct ordinals, each resolving to its own declaration. A temporal clause written with no `over` parameter refuses `invalid_syntax`/`unexpected-token` at the token that stands where `over` is required, with no node. A triple with an unknown NodeId, a non-temporal node's NodeId, role `invariant` or another ordinal returns `clause-root-unresolved` at that triple. | Test (TC-1079) |
| FR-337-AC-6 | Over FR-124-AC-1's `Counter` unit (`over (c: M::Counter)`), under infinite-trace, `always holds(c.value <= 1)` `on each (q: M::Counter) when (c.value >= 3)` compiles with no `NotEmitted` refusal and emits a `temporal`/`temporal_clause` node whose activation argument binds `kind` `each`, `trigger` a reference to the `value`/`parameter` node named `q` at level 1 typed by `Counter`'s type node, and `guard` the term of `c.value >= 3` whose field read references `c`'s parameter node at level 0; the same clause `on each (q: M::Counter)` binds `kind` and `trigger` and no `guard`, `when (true)` binds `guard` the lowered term of `true`, and `on origin` binds `kind` `origin` alone. The four give four different clause keys and checked-package values; `when (c.value >= 2)` and the binder renamed `r` each change the clause key and checked-package value; reformatting changes neither the key nor the checked-package value. The trigger node's `expression` occurrence and its type node's `type` occurrence are located at the binder's name `q`. FSL's I2 reader admits each package and returns each clause's triple and `over` node. | Test (TC-1265) |
| FR-337-AC-7 | Over the same unit: `when (q.value = 1)` checks, and its guard term's field read references the level-1 trigger node; a refused clause gives no package: `when (c.value)` refuses `ill_typed`/`non-boolean-root` at the guard; `holds(q.value <= 1)` in the body refuses `missing_declaration`/`missing-name` at the read of `q`; `when (c.value = c.value + 1)` refuses `undefined_expression`/`unproved-range` at `c.value + 1`, as FR-104-AC-12 refuses the unguarded sum; `when (c.value != 0 and 6 mod c.value = 0)` checks, the left conjunct proving the divisor nonzero, and `when (6 mod (2 - c.value) = 0)` refuses `undefined_expression`/`unproved-nonzero` at `6 mod (2 - c.value)`; `on each (q: M::Absent)` refuses `missing_declaration`/`missing-name` at `Absent`; `on each (q: Integer)` refuses `ill_typed`/`type-mismatch` at `Integer`; `on each (c: M::Counter)` refuses `conflicting_declaration`/`duplicate-declaration` at the binder `c`, naming both declarations; a clause whose guard is `c.value` and whose `holds` condition is non-Boolean refuses once, at the guard. | Test (TC-1265) |
| FR-337-AC-8 | Over the same unit, `always holds(c.value <= 1)` `on each (q: M::Counter) when (c.value >= 1)` with the body capture `n: Int[0, 3] = c.value;` then `m: Int[0, 3] = q.value;` checks, and the checked clause keeps `n` then `m`, each with its declared type, typed initializer and slot count (2 and 3 under `on each`, 1 and 2 under `on origin`; a `holds` condition's count is 4 under `on each` and 3 under `on origin`); `holds(c.value >= n)` and `holds(m = n)` check; the same captures under `on origin` check. Each refuses with no package: `b: Boolean = c.value` `ill_typed`/`type-mismatch` at the initializer, `expected` `Boolean`; `x: M::Absent = c.value` `missing_declaration`/`missing-name` at `Absent`; `n: Int[0, 3] = c.value + 1` `undefined_expression`/`unproved-range` at `c.value + 1`; a capture initializer reading a later capture or itself, and the `when` guard reading a capture, each `missing_declaration`/`missing-name` at the read; a capture named `c`, `q` or as an earlier capture `conflicting_declaration`/`duplicate-declaration` at the capture's name, naming both declarations. A clause whose guard is `c.value` and whose capture initializer is ill typed refuses once, at the guard; one whose capture is ill typed and whose `holds` condition is non-Boolean refuses once, at the capture. | Test (TC-1267) |
| FR-337-AC-9 | Over the same unit, `on each (q: M::Counter) when (c.value >= 1)` with the captures of AC-8 emits a clause node whose captures argument binds `n` to the term of `c.value`, whose field read references `c`'s parameter node at level 0, and `m` to the term of `q.value`, whose read references the level-1 trigger node; the `value`/`parameter` nodes `n` and `m` are at levels 2 and 3 typed by `Int[0, 3]`'s type node, and `holds(c.value >= n)` lowers its read of `n` as a reference to `n`'s node; under `on origin` the nodes are at levels 1 and 2; a clause with no capture binds the empty aggregate. Each capture node's `expression` occurrence and its type node's `type` occurrence are located at the capture's name. FSL's I2 reader admits each package and returns each clause's triple and `over` node, never a trigger or capture node as `over`. | Test (TC-1267) |
| FR-337-AC-10 | The clause of AC-9 and the same clause with the capture `n` renamed `p`, with `n`'s initializer `q.value`, with `n` declared `Int[0, 9]`, with `n` and `m` in the other order, with a third capture added and with no capture each emit a different clause key and checked-package value; reformatting changes neither; `requires temporal Due;` over the clause with the captures (FR-218-AC-16) binds to `Due`'s position among the unit's temporal clauses, and the node the protocol's `requirements` set holds for it is the emitted clause node, so its key equals the clause key of AC-9 and differs from the key over the same clause with no capture. | Test (TC-1267) |
| FR-337-AC-11 | Read through FSL's production letter seam over the `Counter` subject under event-position false-extension, `eventually[0,1] holds(c.value = 3)` `on each (q: M::Counter) when (c.value = 1)` with an added unread `capture n: Int[0, 3] = c.value;` returns `Violated` with the prefix `0 -inc-> 1 -inc-> 2`, as AC-18 of FR-125 returns it without the capture, and with `when (c.value >= 2)` returns `Holds{Exhaustive}`; under infinite-trace `always holds(true)` `on each (q: M::Counter) when (true)` with `capture z: Boolean = (q(2 - c.value) = 0);`, `q` the function `q using v(x: Integer): Integer pure { 6 mod x }` whose body is checked under `Kernel` (FR-495-AC-3; S3 refuses a possibly-zero `mod` written in the initializer), returns `Violated` with `kind: UndefinedEvaluation` at position 2, cause `division-by-zero`, its site naming the capture `z`, and with `when (false)` (S3 refuses `c.value = 7` over `Int[0, 3]`, an unproved range) returns `Holds{Exhaustive}` because no activation evaluates the capture. | Test (TC-1267) |
| FR-337-AC-12 | Capture reads, decided when keyable ("Capture observation"). Over AC-11's `Counter` subject (initial `c.value` 0) under event-position false-extension, the clause `eventually[0,1] holds(n < 3 and c.value = n + 1)` `on each (q: M::Counter) when (c.value = 1)` with `capture n: Int[0, 3] = c.value;` checks, S4 emits it, and the engine returns the same verdict and counterexample as the capture-free clause `eventually[0,1] holds(1 < 3 and c.value = 1 + 1)` under the same activation, because the guard fixes `n` to 1 at every activation; the bounded `on origin` monitor clause with `capture n: Int[0, 3] = c.value;` and `always holds(c.value >= n)` returns the verdict of `always holds(c.value >= 0)`, and a `Holds` it returns carries a certificate whose automaton keys hold the capture vector `[[n, 0]]` and is accepted by FR-338. The same two clauses with `capture n: Integer = c.value;` (an unbounded type) return `ModelCheckRefusal::CaptureRead` naming the clause and `n`, no verdict, exploring no state (no state is charged to the meter); a clause whose conditions read only its second capture, of type `Integer`, names that capture; a clause whose unit has an unbounded root returns `RequiresBound`, not `CaptureRead`; the clause with the `holds` condition `c.value = 3` returns AC-11's verdict with the capture unread. An engine that still refuses the `Int[0, 3]` clauses, or decides the `Integer` ones, fails this criterion. | Test (TC-1267) |
| FR-337-AC-13 | Over the `Counter` subject with a capture `n: Int[0, 3] = c.value;` no `holds` reads: infinite-trace `always holds(c.value <= 1)` `on each (q: M::Counter) when (c.value >= 3)` is `Violated`, as FR-125-AC-18 returns it, and FR-128 replays its counterexample to `reproduced-with-evaluated-witness`; the unguarded `on each (q: M::Counter)` clause with the same capture is `Holds{Exhaustive}` (a guarded clause carries no closure certificate) and FR-338's checker accepts the `ClosureCertificate`, reading the captures from the recompiled package. For AC-11's `z` clause, FR-338's checker rejects a certificate for a reached state at which `z` is undefined `BadState` at the reached product state, as it rejects an undefined atom. FR-128 replays the same clause's `UndefinedEvaluation` counterexample to `reproduced-with-evaluated-witness` with the undefined value at position 2 located at `z`, and the payload with `where.locus` naming the activation or another capture, or with `where.position` 1, settles `inconclusive`, `ReplayParity`; FR-339's component checker is not built, so its rejection of the same certificate waits on it. | Test (TC-1267) |
| FR-337-AC-14 | The footprint (FR-156 "Atom footprints") of `always holds(true)` `on each (q: M::Counter) when (true)` with `capture n: Int[0, 3] = c.value;` holds the location `Counter::value` with the `over` parameter as its receiver, which the same clause with no capture does not, and FR-126's partial-order run joins it into the atoms'; a capture initializer reading through `q` has the same receiver. | Test (TC-1267) |
| FR-337-AC-15 | A clause with an aggregate atom emits a `temporal`/`formula` node applying `filament.op.temporal.aggregate` whose one argument is FSpec FR-370's "Window aggregate atom" `aggregate`: for each kind its bindings and literals are those of the FSpec accepted vector over the same inputs (AG-01 to AG-06, AG-08, AG-09); its `predicate`, `value` and `filter` references reach the clause's `over` parameter; spans resolve through the source map; an omitted and an explicit `min_count 1` give one node; changing the window, `min_count`, value, filter, comparison, threshold or kind changes the formula key and package identity; a `duration` window lowers to quantity literals of the selected clock unit when S3 is given the clock, `past[0 M::s, 300000 M::ms]` to `0` and `300000` of `M::ms` under a clock in `M::ms` and to `0` and `300` of `M::s` under a clock in `M::s`, and otherwise of its lower bound's unit, `past[0 ms, 300 s]` to `0` and `300000` of `ms`; a bound whose converted value is past `s3.rational_bits` refuses `LimitExceeded(S3RationalBits)` at the bound, `past[0 ms, 255 s]` under a ceiling of 16 (the converted `255000` is 18 bits) and checks under 18; and a `duration` window whose unit node is not the `scalar_type`/`unit` node the selected `timestamp_unit` names refuses the emission with no package. | Test (TC-1267) |
| FR-337-AC-16 | Two structurally equal clauses `eventually[0,1] holds(true)` over one subject named `Alpha` and `Beta` emit one `temporal_clause` node and two `temporal_clause_names` rows at occurrences 0 and 1 with the names `Alpha` and `Beta`, whatever the clause's profile. | Test (TC-1326) |
| FR-337-AC-17 | Renaming `Alpha` changes that name row and no NodeId or `package_id` of any node. | Test (TC-1326) |
| FR-337-AC-18 | A unit with no clause omits `temporal_clause_names`, and a unit whose clauses each have one occurrence carries one row at occurrence 0 per clause. | Test (TC-1326) |
| FR-337-AC-19 | The two clauses of AC-16 under event-position false-extension with two distinct clock configurations emit one `temporal_bindings` row per occurrence, each with its own `clock_name` and `clock`; the same holds under `filament.temporal.timestamped-event.finite-window/v1` with timestamped-event configurations. | Test (TC-1326) |
| FR-337-AC-20 | A compile with an occurrence that has no clock selection, with a selection no occurrence uses, or with a selection of a kind its profile does not determine refuses and produces no package. | Test (TC-1326) |
| FR-337-AC-21 | Under an unclocked profile (infinite-trace) the package carries the name rows and no `temporal_bindings` member. | Test (TC-1326) |
| FR-337-AC-22 | The same declarations written in reversed source order emit `temporal_clause_names` and `temporal_bindings` arrays equal to those of the original order, each sorted by (`declaration` NodeId, `occurrence`); an emitter that writes rows in node or declaration order fails this. | Test (TC-1326) |
| FR-337-AC-23 | For two structurally equal clauses with ordinals 0 and 1 under a clocked profile, `Emission` returns two `TemporalClauseRef` values whose `declaration` and `occurrence` equal the two `temporal_clause_names` rows read back from the emitted bytes, whose `clause` positions name the two declarations in the checked graph, and whose rows for `profile_selections` and `temporal_bindings` equal the lock's and the package's byte for byte; reordering the declarations changes `clause` and no `declaration`. | Test (TC-1326) |
| FR-337-AC-24 | `eventually[0,5] holds(p)` under the finite-window profile emits `temporal_interval` `{lower: "0", upper: "5"}`; a checked clause of that profile whose interval is constructed as the timed interval `(0 ms, 5 ms]` (past the check) makes the emitter fail with an internal fault and writes no node; fed to the I2 reader, the emitted node with its interval replaced by a `timed_interval` member, and with `temporal_interval` `{lower: "0", upper: null}`, each refuse `invalid_package`/`operation-member-mismatch`. | Test (TC-524) |
| FR-337-AC-25 | A clause under `filament.temporal.timed/v1` over a model with a `time` declaration emits with no clock selection and writes no `temporal_bindings` row, in the bytes or in `Emission`'s rows, while its name row is written; the package carries the `timed_model` root whose `model` is the clause subject's model and whose `source` is the `time_source` whose unit is the declared unit, and FSL's I2 read admits it. | Test (TC-1326) |
| FR-337-AC-26 | A Timed clause over a model with no `time` declaration refuses at S3 (`ModelTimeOnUntimedModel`, located at the clause's `model-time` clock text) and no package is written. | Test (TC-1326) |
| FR-337-AC-27 | A clock selection of any kind supplied for a Timed clause is refused as a surplus selection at the clause's span, `invalid_package`/`timed-node-reference`, and no package is written. | Test (TC-1326) |
| FR-337-AC-28 | A `temporal_bindings` row supplied for a Timed clause in an otherwise emitted package refuses in the reader `invalid_package`/`timed-node-reference` at `/temporal_bindings/0`; the package without the row is admitted. | Test (TC-1326) |
| FR-337-AC-29 | A unit compiled as package `acme/orders` with `model M = "acme/rpc"` (base dimension `Time`, units `s` and `ms`), whose timestamped-event clause has `count over past[0 M::s, 300000 M::ms] >= 1` under a clock in `ix://acme/rpc/unit/ms`, emits both bounds typed by the node `{package: "acme/rpc", path: ["scalar_type", "unit", "ix://acme/rpc/unit/ms"], ordinal: 0}`, which carries the `ModelOwner` of `acme/rpc`; the package holds exactly one node with that path, and the clause node's `node_id.package` is `acme/orders`. | Test (TC-1267) |
| FR-337-AC-30 | A unit with a timestamped-event clause on role `plant-ms` and an explicit selection naming it emits a package that whole-package read-back admits with no clock declaration for `plant-ms`; the temporal formula reader receives that clause's row with its role and unit, and a state-graph item over it has one identity from source plus selection and from the package alone. A row appended for an unwritten role refuses `unused-clock-selection`, and a row whose kind is fixed-sample for a timestamped-event clause refuses `clock-kind-mismatch`, neither as a clock with no configured declaration. | Test (TC-1326) |

### Aggregate formula emission

For a checked temporal clause containing aggregate atoms, the emitter SHALL
write each aggregate atom as a `temporal`/`formula` node applying
`filament.op.temporal.aggregate` with exactly the wire shape of FSpec FR-370
"Window aggregate atom" (QSL-1644): operator class `temporal_formula`, no
law, member or mode, the result type the `Boolean` node, and one argument,
an `aggregate` of these bindings in this order, a binding the row does not
require omitted:

1. `kind`: the text `count`, `sum`, `min`, `max`, `fraction` or `quantile`;
2. `q`: for `quantile` only, the exact rational literal `0 < q < 1`;
3. `predicate`: for `fraction` only, the term of the `holds(P)` predicate;
4. `value`: for `sum`, `min`, `max` and `quantile` only, the term of the
   value expression;
5. `filter`: when a `where holds(...)` filter is written, its term;
6. `window_kind`: the text `positions` under event-position, `duration`
   under timestamped-event;
7. `lower` and `upper`: the bounds `a` and `b` of `past[a, b]`, integer
   literals for `positions`; for `duration` quantity literals typed by the
   clause's clock unit node, both bounds converted exactly to it (FSpec
   FR-370), so `past[0 s, 300000 ms]` under a clock in `ms` is `0` and
   `300000` of `ms`;
8. `min_count`: the integer literal `min_count`, 1 when the source omits it;
9. `comparison`: the text `<`, `<=`, `=`, `>=` or `>`;
10. `threshold`: the threshold term, of the aggregate's result family.

Each `predicate`, `value` and `filter` term SHALL be lowered in the clause's
binder scope and bound as a reference to its node. A threshold written as a
literal SHALL be bound as a literal of the result family: `integer` for
`count`, `rational` for `fraction`, otherwise the value's family, an integer
literal written as the rational of its value where a rational is required,
and an exact fraction `n/d` of integer literals (FR-194) as the rational
literal `n/d`, so `fraction holds(e.w = 0) over past[0, 3] >= 1/2` binds the
threshold of FSpec's AG-05 vector; a quantity threshold in another unit of the value's dimension is converted to
the value's unit and bound as a reference to the converted node; any other
threshold is bound as a reference to its node. S3 refuses, before emission,
a value that is not of family `integer`, `rational` or `quantity` and a
threshold of another family, as FR-194 states.

The clause's clock unit is the `scalar_type`/`unit` node that the selected
clock's `timestamp_unit` `T` names (FR-965): the model-owned node whose path
is `["scalar_type", "unit", T]` when `T` is the FCD identity of a unit an
admitted domain package declares, or the source-owned unit node of the unit
named `T` that the clause's own source unit declares. Either is a linear unit
of a dimension named `Time`; a `T` that names neither has no clock unit node
and refuses the clause as FR-965 states.
The caller that selects the clause's timestamped-event clock SHALL give the
selection to S3 as well as to the emitter (the spine passes each selection
of the unit's source to its check). S3 SHALL convert both bounds of each
`duration` window exactly to the time unit whose node is the clock unit
node, and SHALL refuse a bound whose unit is a declared unit of another
dimension, or is a time unit that does not convert to the clock unit (a
`Time` of another owner with no admitted equivalence),
`ill_typed`/`unit-mismatch` at the bound's unit (FR-194); a unit that names
no declared unit stays `missing_declaration`/`missing-name` and an affine
time unit stays `ill_typed`/`type-mismatch`. The `s3.rational_bits`
ceiling SHALL bound each bound's converted value as well as its written
magnitude, and a converted value past it SHALL be refused
`LimitExceeded(S3RationalBits)` at the bound. A model-owned clock unit node and its dimension are written
by the emitter, with an empty body, the model owner and a `generated`
occurrence at the clause, as a timed source's are. The clock unit node is
the unit's one model-owned node, and its `node_id.package` is the identity of
the domain package that declares `T` (FSpec FR-322 "Structural node
identity"), not the clause node's package: in a unit compiled as package
`acme/orders` with `model M = "acme/rpc"`, a window under a clock in `M::ms`
types both bounds by the node `{package: "acme/rpc", path: ["scalar_type",
"unit", "ix://acme/rpc/unit/ms"], ordinal: 0}`. The emitter SHALL NOT write a
second `scalar_type`/`unit` node, in the clause's package or any other, to
stand for the clock unit, so the bounds and every other quantity of that
unit name one node; a reader matches the bounds' `type` against the clock
unit by path, as FSpec FR-370-AC-20 states. Without a selected
clock, or when no time unit has the clock unit node, S3 converts both
bounds to the lower bound's written unit. The emitter SHALL refuse a clause
whose `duration` window's unit node is not the clock unit node with
`InvalidTemporalClockValue` naming `timestamp_unit`, and SHALL write no
package. A source-declared unit's node path is its declared name, never
`["scalar_type", "unit", T]`; when `T` names a source-declared time unit, the
clock unit node is that declared node, written once as every declared unit
is, so a `duration` window emits in the time units of the clause's own source
(`ms`, `s`) as well as in those of a selected model package (`M::s`, `M::ms`)
(FR-965).

The bindings are inputs of the node's structural identity, so a change of any
binding changes the formula node, and an omitted `min_count` and `min_count 1`
give one node. Each expression is located in the source map at its own
expression tree, and the node at the aggregate atom; source spans SHALL NOT
enter the identity preimage.

## Dependencies

- ADR-011 §6.1 layer 4 `package` and §2.1 E4; ADR-018 QS-11, FA-6, IV-1.
- [FR-123](FR-123-check-fairness-and-interval-operators-of-infinite-trace-clauses.md)
  (the checked clause), [FR-093](FR-093-lower-checked-value-expressions-to-fr-322-terms.md)
  (lowering a Boolean operand), FR-092 (node keys),
  [FR-104](FR-104-check-state-clauses.md) (the guard's definedness),
  [FR-381](FR-381-check-protocol-captures-activation-and-compensation-recovery-at-s3.md)
  and [FR-383](FR-383-emit-a-checked-protocol-as-v2-protocol-nodes.md) (the
  protocol activation's check and emission, the analogue of the `on each`
  rules), FR-447 (a hybrid claim's trigger node at level 1),
  [FR-125](FR-125-read-a-model-subject-s-behaviours-as-temporal-traces.md)
  (the `over` binding and the instances of a clause),
  [FR-338](FR-338-check-an-en-1-closure-certificate.md) (the clause root
  that consumes the triple), ADR-013 O-07 (occurrence ordinals), FSpec
  FR-322 (NodeId).

## References

- FSpec FR-370 (checked-package temporal clause body and temporal operation
  identities), FR-322 (the artifact and its reader order): Linear STD-99 and
  STD-131.
- FSpec FR-093 (a capture is immutable and evaluated once at the activation
  anchor) and FR-370 item 4 (the captures aggregate: one binding per capture,
  named by the capture, holding its initializer term). FR-370 states no term
  for a `holds` read of a capture; this requirement uses the `value`/`parameter`
  reference FR-447 uses for a hybrid claim's `Capture(j)`.
- FSpec FR-370-AC-13 owns the rule that a temporal clause always names an
  `over` parameter, which FR-337-AC-5 and TC-1079 step 3 apply.
- Owning ticket: Linear QSL-366. The `on each` activation rules are
  specified under Linear QSL-926; their implementation (the S3 guard check,
  the S4 emission and the letter seam's guard read) is owned by QSL-1037.
  Capture emission: specified by QSL-1081 (this requirement); the code half,
  also under QSL-1081, implements it. The engine decides a clause whose `holds`
  conditions read keyable captures and refuses only an unkeyable one
  ("Capture observation"); the earlier standing refusal of every capture read
  (QSL-1092) is retired by QSL-2568; the replay of an authored clause's undefined evaluation,
  including at a capture, is FR-128-AC-5 and FR-337-AC-13 (QSL-1096).
