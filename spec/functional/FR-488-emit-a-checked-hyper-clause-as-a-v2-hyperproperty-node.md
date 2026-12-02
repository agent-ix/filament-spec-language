---
id: FR-488
title: "Emit a checked hyper clause as a v2 hyperproperty claim node"
type: FR
relationships:
  - target: ix://agent-ix/filament-spec-language/US-021
    type: implements
  - target: ix://agent-ix/filament-spec-language/ADR-011
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/ADR-023
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/FR-172
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/FR-487
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/FR-337
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/FR-093
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/FR-315
    type: references
  - target: ix://agent-ix/filament-spec-language/FR-338
    type: references
---
# FR-488: Emit a checked hyper clause as a v2 hyperproperty claim node

## Description

The S4 package emitter (ADR-011 layer 4 `package`, edge E4) SHALL emit each
checked hyper clause over `behaviours` (FR-172) as one
`filament.checked-semantic-graph/v2` node with `node_tag: "claim"` and
`semantic_form: "hyperproperty"`, whose body is the seven-binding aggregate
FSpec FR-402 states, together with the nodes that aggregate references: the
clause's object-parameter and subject model nodes, its `match` conjunct
nodes, its `align skip` operation anchors and its body's formula nodes.
FSL's I2 reader reads the node back, and the checked clause exposes its
`claim` occurrence (§ "Outputs"). This is the compiler side of FSpec FR-402
(ADR-023 QS-7) and the hyper analog of FR-337: FSpec owns the aggregate and
the obligation identity it binds; FSL emits them from its checked clause.

FR-487 lowers each atom's condition and each conjunct to a checked Boolean
node. This requirement writes those conditions into the package.

## Use case

A verification operator compiles ADR-023 §1's `NonInterference`. The
package carries the clause as a `hyperproperty` node, so FR-315's
`HyperProductIdentity` names the clause by a `claim` occurrence of the
package, the SMT backend reads the clause's atoms and `match` conjuncts from
the package, and two clauses that differ in a quantifier order, a fairness
set, a `match` conjunct, an `align skip` list or a body have different
node ids.

## Semantic authority and boundary

FSpec FR-402 owns the `hyperproperty` body's seven bindings and their order,
and the obligation identity. FSpec FR-370 owns the `temporal` node forms,
the `filament.op.temporal.*` identities and the placement rules this
requirement relies on. FSpec states no node form for a `match` conjunct, no
encoding of a hyper body's indexed atoms and no reader refusal for the
`hyperproperty` body (it is a term body of FR-322's grammar). Where this
requirement chooses a form for those, the choice is FSL's and stays within
what FR-322, FR-370 and FR-402 permit; the choices that FSpec may replace
are listed in "Open FSpec questions".

## Inputs

- A `CheckedHyperClause` over `behaviours` (FR-172, FR-487): aliases,
  object parameters, quantifier prefix with each variable's resolved
  fairness set, the `mu_universal()` and `mu_existential()` conjuncts and
  their checked conditions, `align_skip()`, the body `CheckedFormula`, the
  atom slots with their checked conditions and component records, and the
  profile.
- The package's clause profile selections (`profile_selections`) and the node keys
  FR-092 mints.
- `CheckedHyperClause::conjuncts() -> Vec<(MatchPart, usize)>`, which this
  requirement adds beside FR-487's accessors: both parts' conjuncts in
  source order (ordered by `CheckedStepPredicate::span()`).

A hyper clause over a finite trace domain (FR-191) and a `relation` over
model executions (HP-1) are outside this requirement and are emitted as
they are today.

## Outputs

- One `claim`/`hyperproperty` node per distinct checked clause, with
  `semantic_type` the package's `scalar_type`/`boolean` node and every
  occurrence of role `claim`. Node ids are content-addressed, so two
  structurally equal clause declarations share one node and differ only by
  occurrence ordinal (FR-088-AC-3). The clause's name enters no key.
- One `claim` occurrence per declaration, located at the
  `Origin::TypeDeclaration` site `hyper <c>`, `c` being the clause's index
  among the unit's hyper clauses over `behaviours` (FR-487's site scheme).
- On `CheckedHyperClause`, once the package is assembled:

  ```rust
  /// The `claim` occurrence [node, "claim", ordinal] (ADR-013 O-07) of the
  /// clause's `hyperproperty` node: the `clause` member of FR-315's
  /// `HyperProductIdentity`.
  pub fn occurrence(&self) -> &OccurrenceKey;
  ```

  The occurrence is assigned by the emitter, not by S3, so a clause checked
  and not assembled has none; the accessor belongs to the clause as the
  assembled package carries it, as a claim's `occurrence()` does
  (`fsl-semantics/src/check/claims.rs`).
- From the I2 reader, for each `claim` occurrence of a
  `claim`/`hyperproperty` node: its identity triple and the NodeId of its
  body wrapper node (the `body` binding's target, § "The body"), or FR-402's
  refusal. A looked-up triple that names a NodeId the package does not hold,
  a node that is not a `claim`/`hyperproperty` node, or an occurrence whose
  role or ordinal differs SHALL return the lookup refusal
  `hyper-root-unresolved` at the triple. It is an FSL lookup result, not a
  package refusal, as `clause-root-unresolved` is (FR-337).
  A package whose `claim`/`hyperproperty` node holds two quantifier Groups
  with one `variable` text is FSpec FR-402's Shape refusal
  `ambiguous_declaration`/`ambiguous-name` at the later Group's `variable`
  binding, which the I2 reader reports unchanged. The emitter never writes
  such a node, because S3 refuses a source clause that names one trace
  variable twice (ADR-023 HS-2), so each Group's variable keys exactly one
  clock row.

## Behavior

For source analysis, FR-621's retained-emission identity table MAY resolve
the exact assembled hyper claim occurrence when only an unrelated temporal
clock selection is missing. It SHALL use the final canonical hyper root,
never its body wrapper's occurrence, and SHALL retain wrong-kind, unknown
and unavailable-root refusals. This supplies identity only; the byte-package
reader, hyper forms and evaluation views retain strict admission.

### The node and its aggregate

The emitter SHALL write the node's body as the aggregate of FSpec FR-402
with its seven bindings in that order:

- `domain`: the `text` literal `behaviours`.
- `subjects`: one `binding(alias, reference)` per alias of `aliases()`, in
  order of first naming. The reference is to the `model`/`model_root` node
  of the domain package the alias selects (FSpec FR-402), the node FSpec
  FR-322 derives once per selected package identity, whatever object types
  the alias's parameters name.
- `parameters`: one `binding(name, reference)` per object parameter in
  declaration order, the reference being to the `model` node of the object
  type `T` that `v: V::T` declares.
- `quantifiers`: one `binding("quantifiers", tuple)`, `tuple` being an
  `aggregate` of one **quantifier Group** per quantifier, in source order
  (FSpec FR-402; a Tuple of FSpec FR-322 "Body grammar").
  - A quantifier Group is an `aggregate` of three `binding`s with `text`
    literal values, in order: `variable` = the trace variable's name,
    `quantifier` = `forall` or `exists`, and `alias` = the alias's name;
    then one `reference` per constraint of the variable's resolved fairness
    set, in fairness-set order (none for the empty set).
  - Each reference targets the `temporal`/`fairness` node whose body root
    is the constraint's `filament.op.temporal.fair` application, minted by the
    routine FR-337 uses for a clause's fairness argument, with FSpec
    FR-370's `fairness` member resolved as FR-337 resolves it, so an
    unmarked constraint and its written `weak whole` form emit one node
    (ADR-018 FA-6), and a constraint shared with a temporal clause shares
    that clause's fairness node.
  - The member's `operation` target takes `declaration` and `name` from the
    resolved constraint (FR-123, checked at S3 against the quantifier's
    model): the most derived effective operation and its declaring type, as
    FSpec FR-370 "Fairness resolution" does, which the FSpec reader re-checks
    for a quantifier's references (FSpec FR-402 "Reader order"). The emitter
    SHALL refuse a constraint whose declaring node is a
    `model`/`systems_interface` node `unsupported_construct`/
    `not-yet-implemented` at the constraint, as FR-370-AC-11 refuses such a
    fairness member of a clause (Remaining work: QSL-1094).
  - A constraint belongs to the Group of its variable; moving it to another
    variable moves its reference to that variable's Group.

**Grammar fit.** Every shape the aggregate uses is legal in FR-322 "Body
grammar", and the FSpec reader's flat-wire rules (`flat_wire.rs`, `Flat::enter`
and `aggregate_stratum`) place it as follows. The node body is a Body
aggregate, so each of the seven bindings stands as a Member `binding`
(rule: Body aggregate members are Members; `Place::Member` takes a
`binding`), whose value is read as `BindingValue`:
`domain` a Leaf literal; `subjects`, `parameters` and `align_skip` an
`aggregate` whose first non-Leaf member is a `binding` (or none), hence a
Group whose members are `binding(name, Leaf)` or Leaves; `match` an `aggregate`
of Leaves (references; a constant conjunct is a reference to its
`value`/`literal` node), hence a Group;
`quantifiers` an `aggregate` whose first non-Leaf member is an `aggregate`,
hence a Tuple whose members are Groups, each Group's members being
`binding(name, Leaf)` (`Place::GroupMember` takes a `binding` whose value is
`LeafOnly`) and then Leaf `reference`s; `body` a `binding` of a Leaf
reference. The depth chain is
Member binding, Tuple, Group, binding, Leaf, the longest the grammar allows.
An `aggregate` in a `GroupMember` or `LeafOnly` position, or a `binding`
anywhere but a Member or Group member, is `malformed_wire`; this encoding has
none. The `aggregate_stratum` rule reads a binding value by its first
non-Leaf member, so the `quantifiers` Tuple SHALL hold only Groups and a
Group only Leaves and bindings of Leaves.

**Structural stage.** After the flat wire, the FSpec reader's structural
stage (`structural.rs`, `validate_structural_nodes`) checks per node kind. For
the kinds this requirement emits:

- `value`/`parameter` (`parameter_defect`): the `semantic_type` is a binder
  type, a node of tag `scalar_type`, `composite_type` or `bounded_domain` (a
  `Reference<T>`, `Option<…>` or `String` slot type qualifies) or a record or
  hybrid model type; the body is the aggregate of `binding("name", text
  literal)` and `binding("level", integer literal)` with the name an ASCII
  identifier (§ "Slot node names") and the level a non-negative integer
  string; `dependencies` is empty; every occurrence has role `expression`.
- `state`/`operation_anchor`: `typed_anchor_body`, written by the existing
  anchor routine.
- `claim`/`hyperproperty`, `temporal`/`temporal_clause`, `temporal`/`formula`
  and `expression` nodes have no structural form; an application node's
  `dependencies` equal the references of its body (`application_dependencies`),
  as the existing emitters write them. The `hyperproperty` body is an
  aggregate and has no application join; its `dependencies` are the nodes it
  references (FSpec FR-402).
- The `model` nodes the body references are the existing declaration nodes
  of the parameters' object types and the `model`/`model_root` nodes of the
  subjects' packages.

No other structural rule applies to a node of these kinds, so the slot name is
the one rule this requirement's new nodes can break there.

- `match`: one term per conjunct of `mu_universal()` and `mu_existential()`
  together, in source order. The order comes from
  `CheckedHyperClause::conjuncts()`, which this requirement adds to FR-487's
  accessors: the conjuncts of both parts as `(MatchPart, index)` pairs
  ordered by `CheckedStepPredicate::span()` start. The package keeps no part
  or index member. A package reader recovers both from the slot nodes a
  conjunct reads: a conjunct is in `μ_E` exactly when one of its slot names
  decodes to an existential variable, and its index is its rank among the
  conjuncts of its part in this order (FR-940 "Package form of a hyper
  clause"). FR-315's `match-conjunct` refusal reads the part of S3's clause. Each term is the conjunct's lowered
  condition (§ "Match conjuncts"). The
  aggregate is empty with no `match` block.
- `align_skip`: one `reference` per listed operation, in the order written,
  to the `state`/`operation_anchor` node of that operation, minted by the
  same routine that mints a state clause's anchor for the operation, so an
  `align skip` of `V::Vault::mix` and a state clause naming `mix` share one
  anchor node, and an operation FR-342 refuses an anchor for is refused as
  FR-342 refuses it. The aggregate is empty with no list.
- `body`: a `reference` to the body wrapper node (§ "The body").

The emitter SHALL key the node by FR-322's rule over this body, so equal
checked clauses emit equal keys, and reversing two quantifiers, moving a
fairness constraint from one variable to another, renaming the alias a
variable ranges over, or changing the `match` conjuncts, the `align skip`
list or the body changes the key (FSpec FR-402-AC-2). It adds no member for
the instance, which FR-315's `HyperProductIdentity` binds beside the
occurrence, or for the copy-swap symmetry, a function of the clause.

### Atom slots as parameter nodes

- **Atom slot levels.** The atom slots are the body wrapper's binders in
  scope, its slot scope (FSpec FR-402 "Wrapper slot scope"): the atom slots
  the body reads, in ascending byte order of their encoded names. An atom
  slot's level SHALL be its position in that list, the same in every atom,
  and never its index in `atom_slots()`, which follows quantifier order. Two
  clauses whose bodies are equal and whose prefixes differ (reversed
  quantifiers, another alias for one variable) therefore mint the same slot
  nodes and share one wrapper, as FSpec FR-322 "Hyper clause rows" requires.
  An atom slot the body never reads mints no node.
- **Conjunct slot levels.** A `match` conjunct's slot level SHALL be its
  index `j` in the conjunct's `slots()`. A conjunct is a term of the
  `hyperproperty` node, not of the wrapper, and each slot of it is a free
  parameter of its term, as an `on each` trigger is of its guard. The same
  read therefore mints different nodes where its position differs: the node
  `op_sb` (the `b.step.op` read) is level 1 in a conjunct that reads
  `a.step.op` first and level 0 in a conjunct that reads only `b`. Parameter nodes are keyed by name, level and
  type (FR-322), so equal reads at equal levels share one node across atoms,
  conjuncts and clauses.
- The emitter SHALL mint, for each atom slot (`t`, `p`) of
  `atom_slots()` (FR-487 "Atom slots") that the body reads, one `value`/`parameter` node named
  `slot_s<esc(p)>_s<esc(t)>` (§ "Slot node names"), at the level the rule above gives, typed by the type node of
  the slot's checked type `Reference<T>`.
- It SHALL record the node's one `expression` occurrence at the site
  `hyper <c> slot <k>`, `k` the slot's position in the slot scope (its
  level), never its index in `atom_slots()`, so the site does not depend on the
  quantifier order, and a `type` occurrence of its type node there, as
  FR-337 records the `over` parameter node's.
- Every atom of the clause SHALL read the same slot nodes, whatever the atom.

The slot is the component: a read of slot `slot_sv_sa` (`v@a`) is a read in the state of
the component that trace variable `a` names (FSpec states no other carrier,
Q-3).

### Slot node names

The FSpec reader requires a `value`/`parameter` node's `name` to be an ASCII
identifier, `[A-Za-z_][A-Za-z0-9_]*` (`typed_parameter_binding` with
`is_identifier`, structural stage), so a name cannot carry `@`, `.` or `:`.
The emitter SHALL write every slot node name by FSpec FR-402's "Slot
parameters" encoding, which a consumer decodes by the same rule. It is
restated here for the emitter and is deterministic and injective:

- `esc(x)` maps each byte of the UTF-8 text `x` as follows: an ASCII letter
  or digit is itself; `_` is `__`; any other byte is `_x` followed by two
  uppercase hexadecimal digits.
- A name is a tag, then one `_s` and `esc(field)` for each field, in order:
  - atom slot (`p`, `t`): `slot_s<esc(p)>_s<esc(t)>` (object parameter name,
    trace variable name), e.g. `slot_sv_sa` for `v@a`;
  - conjunct `op` read of `t`: `op_s<esc(t)>`, e.g. `op_sa`;
  - conjunct `receiver` read of `t`: `rcv_s<esc(t)>`;
  - conjunct argument read of `t`, operation `O` = `T::name`, parameter `p`:
    `arg_s<esc(t)>_s<esc(T)>_s<esc(name)>_s<esc(p)>`, e.g.
    `arg_sa_sVault_sstep_si`.
- **Injective.** The tags `slot`, `op`, `rcv` and `arg` contain no `_` and
  each name begins with a tag followed by `_s`, so the tag, and with it the
  number of fields, is determined by the name. Within the remainder every `_`
  starts exactly one of the codes `__` (a literal `_`), `_x` plus two hex
  digits (one byte) or `_s` (a field separator), and no code is a prefix of
  another, so reading left to right splits the name into its fields uniquely
  and each field decodes uniquely. Two distinct (tag, fields) therefore give
  distinct names, whatever underscores or non-ASCII characters the source
  names hold, and a name begins with a letter, as an identifier must.
- The name is unique per (tag, fields); the node's identity still comes from
  its (name, level, type) key (FR-322), and the level rule above is
  unchanged.

### Reserved slot names

FSpec FR-402 "Reserved slot names" reserves every name its slot decoder
accepts to slot parameters, and a reader classifies a `value`/`parameter`
node as a slot parameter by its name alone. The reserved slot form is a tag
`slot`, `op`, `rcv` or `arg`, then exactly that tag's field count (2, 1, 1,
4) of fields, each `_s` and one or more units (an ASCII letter or digit,
`__`, or `_x` and two uppercase hexadecimal digits) whose decoded bytes are
well-formed UTF-8; non-canonical escapes such as `op_s_x41` are in the form.

The checker SHALL refuse a source identifier in the reserved slot form
wherever the emitter would write that identifier as the `name` of a
`value`/`parameter` node: a function or operation parameter, a clause's
`over` parameter, trigger or capture, a quantifier or clock-guard binder, a
synthesis candidate, and every other declaration that lowers to a
`value`/`parameter` node. The refusal is
`ambiguous_declaration`/`ambiguous-name` at the identifier's declaring source
region, naming the identifier and the slot tag it decodes as, and the unit
emits no package. A source parameter named `op_sx` would otherwise be read
as the operation label of a trace `x`, and a hyper body wrapper whose formula
reads it would lose its `model_root` `over`. A name outside the form, such as
`slot_sv`, `op_sa_sb`, `rcv_s`, `op_sa_x4`, `op_s_xC3`, `op_s_xc3` or
`slotted`, is an ordinary identifier, and a created timed binder such as
`ts#0` is never in the form.

The checker SHALL locate the refusal at the identifier's own name token
wherever the source has one: a function parameter; a `let`, quantifier,
query, `fold` or `reduce` accumulator or element, `count` or `sum`,
population-form, `seq` or case-arm binder; a clock-guard or time invariant
binder; and each protocol binder. A model operation parameter has no source
region in the unit (FR-103), so the refusal names no region for it.

### The body

- The emitter SHALL write the body of the clause as one
  `temporal`/`temporal_clause` node (the **body wrapper**) whose body is a
  `filament.op.temporal.clause` application, with one `temporal_profile` law
  equal to the package's `profile_selections` row of role
  `temporal_profile` for the clause's profile and the six arguments of FSpec FR-370, in order:
  1. `over`: a reference to the first slot node of the slot scope (the
     least encoded name among the atom slots the body reads) or, when
     the body reads no atom slot (its body reads no object parameter's state
     in any trace, which is always so for a clause with no object
     parameter), a reference to the `model`/`model_root` node of the
     clause's first `subjects` binding, the root of the package the first
     quantifier's alias selects. A clause with no atom slot has no
     parameter node for `over` to reference, and the model root is the one
     node every behaviours-domain clause has whose meaning does not depend
     on the body, so the wrapper stays a well-formed FR-370 clause and its
     identity stays a function of the checked clause;
  2. `clock`: the `text` literal `model-steps`;
  3. `activation`: the aggregate that binds `kind` to the text `origin`
     alone;
  4. `captures`: the empty aggregate;
  5. `fairness`: the empty aggregate;
  6. `formula`: a reference to the `temporal`/`formula` node of the body's
     root.
  This wrapper is FSpec FR-402's "Body wrapper", the target of its `body`
  binding. The hyper body carries no `over` parameter, no
  clock and no activation of its own; the wrapper fills the argument
  positions FR-370 requires with these fixed values, and the slots are
  where a consumer reads the body's parameters, never `over`.
- The emitter SHALL write the wrapper's formula as FR-337 writes a temporal
  formula: each node of `body()` as a `temporal`/`formula` application with
  its own `filament.op.temporal.*` identity and its operands as references to
  their formula nodes, each interval and unbounded operator as FR-337
  writes it. A `holds` atom's operand is the atom's checked condition
  lowered as FR-093 lowers a Boolean expression, with slot `k` of the
  condition bound to the slot node of atom slot `k`, and the locals the
  atom binds taking the binder levels after the `n` slots of the scope, from
  `n` (FSpec FR-322 "Binder levels in a temporal clause leaf"). `@ t` lowers to no
  term (FR-487).
- The emitter SHALL record one `claim` occurrence of the wrapper at the site
  `hyper <c> body`, one `expression` occurrence of each formula node at
  `hyper <c> node <i>`, `i` its arena index, and the condition's
  occurrences at `hyper <c> holds <n>` (FR-487). The wrapper's `over`
  parameter is named `slot_s<esc(p)>_s<esc(t)>`, a name no source clause can
  declare (§ "Reserved slot names"), so no standalone clause shares the
  wrapper's `over` parameter.
- **Consequence.** FR-370 gives a `temporal_clause` node `claim`
  occurrences only, and FSpec FR-402 "Body wrapper" makes the wrapper's
  `claim` occurrences the hyper clause's and gives it no name row (the
  clause's name is on its `hyperproperty` node's `claim_names` row), so every consumer, inside
  FSL or not, SHALL exclude it from the single-trace temporal claims. Inside
  FSL: the I2 reader SHALL skip a
  `temporal`/`temporal_clause` node that is the `body` target of a
  `hyperproperty` node when it lists FR-337's clause roots; a looked-up
  clause root that names the wrapper SHALL return `clause-root-unresolved`;
  and every FSL consumer that enumerates or resolves temporal clause roots
  (FR-338's resolution, FR-315's lookups, FR-337's listing) SHALL go through
  that reader and so skip it. A consumer outside FSL (FSpec's readers, CG's
  item enumeration) is bound by FSpec FR-402 to skip it too.

### Match conjuncts

- Each conjunct is its checked condition lowered as FR-093 lowers a Boolean
  expression. The aggregate member is the term the lowering returns: a
  `reference` to the condition's root `expression` node; a constant conjunct
  such as `true` lowers to a boolean `literal` `value` node and the
  term is a `reference` to it, as FSpec FR-402 states.
- The condition's slot `j` (FR-487 "Slots") is bound to a
  `value`/`parameter` node, at level `j` (the level rule above), named by the
  step-label read it stands for as § "Slot node names" gives (`op_s<t>`,
  `rcv_s<t>` or `arg_s<t>_s<T>_s<name>_s<p>`, each field escaped), typed by the type node of `StepRead::read_type()`,
  which is a `String` for `op` (FR-487 "Lowered form") and an `Option` for a
  receiver or argument. A conjunct reading `a.step.op` twice has one slot.
- The emitter SHALL record each slot node's `expression` occurrence and its
  type's `type` occurrence at `hyper <c> match <k> slot <j>` for a conjunct
  of `μ_U`, or `hyper <c> match exists <k> slot <j>` for `μ_E`, and each
  conjunct root's `expression` occurrence at the conjunct's site
  (`hyper <c> match <k>`, `hyper <c> match exists <k>`, FR-487).
- A label constant lowers to the `String` literal FR-487 gives it and
  `stutter` to the `String` literal `stutter`, so `a.step.op = V::Vault::step`
  carries the operation text of `step`.

### Clauses S4 does not emit

A clause below is refused `unsupported_construct`/`not-yet-implemented`
(a new site of the existing cause) and is not compiled into a package, as
FR-337 refuses a clause it does not emit. The checks run per clause in unit
order, and a clause stops at its first refusal, in this order:

1. a clause under the timed profile (FR-234), at the clause;
2. a clause whose quantifier has a non-empty fairness set under a profile
   that FSpec FR-370's profile fit gives an empty fairness argument (the
   three bounded profiles), at the constraint, when S3 admitted it;
3. a clause with a constraint whose declaring node is a `systems_interface`
   (§ "The node and its aggregate"), at the constraint;
4. a clause with a model read that has no encodable component, at the read
   (the first in atom arena order, then source order).

A clause with an alias that binds no object parameter is not refused: FSpec
FR-402 gives such an alias its package's `model_root` as subject, and the
emitter writes that subject (FR-631-AC-4 requires such a clause to emit and
settle, which wins over the earlier refusal of this requirement; ruling on
finding FND-005 of the review of PR #2957).

A read's **roots** are the slots in its lowered object operand's subtree,
with a `let`-bound name replaced by its initializer's subtree. The read is
encodable exactly when its roots are non-empty and all have the component
that `component_reads(atom)` records for the read. A read with no root (the
operand is a call result or a constant) and a read rooted in slots of two
components are therefore refused, as is a read whose recorded component
differs from its roots'. A read of `v.l @ a`, and a read `deref(value(r)).l`
of a reference `r` that `let r = v.next` binds inside the same `@ a`, are
encodable; `let r = (v.next @ a) in deref(value(r)).l` inside `@ b` is not.

A package term carries no component of its own beside the slot (Q-3), so a
read outside these cases has no encoding. Remaining work: QSL-1094 lifts
refusals 1, 2, 4 and 5. No code or tag is added.

### Profiles

A clause under any profile FR-172 admits, other than the timed profile, is
emitted with that profile's `temporal_profile` law. Its intervals are
written as FR-337 writes them (integer `[a,b]` under a bounded profile; `null`,
`[a,*]` and `[a,b]` under infinite-trace), and `until`, `release` and the
other binary operators as their own identities.

### Node accounting

The nodes this requirement mints count toward the package's node ceiling
and checking work (NFR-011), the conditions as FR-487 states.

### Clause names and clock bindings

A hyper clause is named and clocked by its `hyperproperty` node, the node a
consumer resolves as the clause's claim. Its body wrapper has no
`temporal_clause_names` row (FSpec FR-322 "Temporal clause names", FR-402
"Body wrapper"). The reason is the same for the name and the clock: the node's identity holds the quantifier prefix and the wrapper's does
not, so two clauses with equal bodies and different prefixes share one
wrapper and keep their own per-trace rows (FSpec FR-322 "Hyper clause rows").

- The emitter SHALL write one `claim_names` row
  `{declaration, occurrence, name, qualified_name, declaration_region, source_unit}` for
  every hyper clause, whatever its profile and domain, and no `temporal_clause_names` row
  for its wrapper. `declaration` is the `hyperproperty` node's emitted NodeId,
  `occurrence` is the clause's `claim` occurrence of that node (AC-14), `name`
  and `qualified_name` are the declared clause name and its package-local path,
  and `declaration_region` is the whole hyper declaration's span. `source_unit`
  is the `lock.sources` identity of the source unit that declares the
  clause, the unit in which the reader resolves every unit name the clause
  owns (FSpec FR-322 "Hyper clause source unit"); it is never the unit of a
  subject's model. The clause's `temporal_bindings` rows carry no
  `source_unit`, and no other `claim_names` row carries one. Two
  structurally equal hyper clauses share one `hyperproperty` node and carry two
  rows at their own ordinals. The name enters no key (AC-12).
- The emitter SHALL write, for a hyper clause whose profile is
  clock-configured, one `temporal_bindings` row
  `{declaration, occurrence, trace, clock_name, clock}` per quantifier, in
  quantifier order: `declaration` is the `hyperproperty` node's NodeId,
  `occurrence` the ordinal of the clause's `claim` occurrence of that node
  (AC-14), `trace` the quantifier's variable, `clock_name` the text of the
  wrapper's clock argument (`model-steps`) and `clock` the configuration
  FR-640 derives for that trace from its alias's model. The emitter writes no
  `temporal_bindings` row for the wrapper. A clause under an unclocked
  profile writes a name row and no binding.
- These rows share the arrays, the (NodeId, occurrence) order, with binding
  rows of one occurrence then in quantifier order, and the
  omission rule of FR-337 "Clause names and clock bindings per occurrence"
  with the temporal clauses of the same unit.

## Acceptance Criteria

The vault, `NonInterference` and `SavesPower` are ADR-023 §1's and §8's, as
in FR-487. "Admitted" means FSL's I2 admission of the emitted package
(`fsl-package`), which runs FSpec FR-370's reader.

| ID | Criteria | Verification |
|----|----------|--------------|
| FR-488-AC-1 | Compiling `NonInterference` emits one `claim`/`hyperproperty` node of Boolean `semantic_type` whose body is an aggregate of exactly the seven bindings `domain`, `subjects`, `parameters`, `quantifiers`, `match`, `align_skip`, `body`, in that order. | Test (TC-1266) |
| FR-488-AC-2 | In AC-1's node, `domain` is the text `behaviours`; `subjects` is one binding `V` to the `model`/`model_root` node of `V`'s package; `parameters` is one binding `v` to the `model` node of `Vault`; `quantifiers` is a Tuple of exactly two quantifier Groups, `a` then `b`, each binding `variable`, `quantifier` `forall` and `alias` `V` and holding no fairness reference; `align_skip` is empty; `body` references a `temporal`/`temporal_clause` node. | Test (TC-1266) |
| FR-488-AC-3 | The I2 reader admits AC-1's package and returns the clause's `claim` triple and the body wrapper's NodeId. | Test (TC-1266) |
| FR-488-AC-4 | The body wrapper of `NonInterference` is a `filament.op.temporal.clause` application with one `temporal_profile` law equal to the package's row and the arguments `over` a reference to the `value`/`parameter` node `slot_sv_sa` at level 0, clock `model-steps`, activation binding `kind` to `origin` alone, empty captures, empty fairness, and `formula` a reference to a `filament.op.temporal.always` node with a `null` interval whose operand is a `holds` node. | Test (TC-1266) |
| FR-488-AC-5 | The `holds` operand of AC-4 is the equality of the field read `l` of `slot_sv_sa` (level 0) and of `slot_sv_sb` (level 1), with no term for `@`; the slot nodes have `expression` occurrences at `hyper 0 slot 0` and `hyper 0 slot 1` and `type` occurrences of their type node. | Test (TC-1266) |
| FR-488-AC-6 | `SavesPower` emits `subjects` with two bindings `S` and `N` in order of first naming, each to the `model`/`model_root` node of its alias's package, `parameters` `d` and `e` in declaration order, slot nodes `slot_sd_ss` and `slot_se_sn`, and a `holds` operand reading `used` of `slot_sd_ss` and of `slot_se_sn`. | Test (TC-1266) |
| FR-488-AC-7 | `NonInterference`'s `match` aggregate holds, in source order, a reference to the equality of the `parameter` nodes `op_sa` and `op_sb` (levels 0 and 1, `String`), then a reference to the equality of `arg_sa_sVault_sstep_si` and `arg_sb_sVault_sstep_si` (`Option<Int[0, 1]>`), with each conjunct root's `expression` occurrence at `hyper 0 match <k>`. | Test (TC-1266) |
| FR-488-AC-8 | In `match { a.step.op = V::Vault::step and b.step.op = stutter }` the first term compares its one slot with the `String` literal of `step`'s operation text and the second compares its one slot with the `String` literal `stutter`. A constant conjunct `true` is a `reference` to a boolean `literal` `value` node. A conjunct that reads only `b.step.op` has `op_sb` at level 0, and `op_sb` in `a.step.op = b.step.op` is a different node at level 1. | Test (TC-1266) |
| FR-488-AC-9 | For a clause whose conjuncts `c0` (universal), `c1` (reads an existential variable) and `c2` (universal) are written in that order, `match` holds `c0`, `c1`, `c2`, as `CheckedHyperClause::conjuncts()` returns them, with `c1` at `hyper 0 match exists 0`. | Test (TC-1266) |
| FR-488-AC-10 | `NonInterference` with `align skip { V::Vault::mix }` binds `align_skip` to one reference, to the `state`/`operation_anchor` node of `mix`, equal to the anchor node a state clause naming `mix` references; two listed operations give two references in written order. | Test (TC-1266) |
| FR-488-AC-11 | Each of these gives a `hyperproperty` NodeId different from `NonInterference`'s: the two quantifiers' aliases changed; one quantifier `exists`; the quantifier order reversed; `fair weak V::Vault::step` on `a`; the same constraint on `b` (its reference in `b`'s Group, not `a`'s); an added `match` conjunct; an `align skip` list; a changed body atom. | Test (TC-1266) |
| FR-488-AC-12 | Reformatting and a changed clause name give `NonInterference` the same NodeId; two structurally equal clause declarations share one node and have two `claim` occurrences with ordinals 0 and 1. A renamed trace variable gives a different NodeId (FSpec FR-402-AC-3). | Test (TC-1266) |
| FR-488-AC-13 | With `fair weak V::Vault::step` on `a`, the `quantifiers` Tuple holds `a`'s Group and then `b`'s; `a`'s Group binds `variable` `a`, `quantifier` `forall` and `alias` `V` and then holds one `reference` to a `temporal`/`fairness` node whose `fairness` member is `fairness_kind` `weak`, `granularity` `whole` (an unmarked granularity is `whole`, ADR-018 FA-6, FR-123) and an `operation` target naming `Vault`'s `model` node and `step`; `b`'s Group holds no reference. `fair weak whole V::Vault::step` emits identical bytes and `fair weak each V::Vault::step` a different fairness node and a different NodeId. The package is admitted. A constraint whose declaring node is a `systems_interface` is refused `unsupported_construct`/`not-yet-implemented` at the constraint. | Test (TC-1266) |
| FR-488-AC-23 | Every slot node name of AC-5 to AC-8 matches `[A-Za-z_][A-Za-z0-9_]*`, and the encoding is injective: `slot_s` names for object parameters `a_b` with trace variable `c` and `a` with trace variable `b_c` differ (`slot_sa__b_sc` and `slot_sa_sb__c`), a non-ASCII or punctuation byte is `_x` plus two uppercase hex digits, and names built from every pair of distinct (tag, fields) over a set including `_`, `s`, `x` and digit-leading names are pairwise distinct. The I2 admission raises no structural refusal (`invalid_package`/`InvalidSemanticGraph`) at any parameter node. | Test (TC-1266) |
| FR-488-AC-22 | Every emitted `hyperproperty` body of AC-1 to AC-13 passes strict wire validation of the flat grammar (FSpec FR-322 "Body grammar"): no term is refused `malformed_wire`, and the `quantifiers` binding is a Tuple of Groups whose members are bindings of text literals followed by references to `temporal`/`fairness` nodes, and the FSpec reader's temporal-step placement admits those references (FSpec FR-370-AC-21). | Test (TC-1266) |
| FR-488-AC-14 | After assembly, `CheckedHyperClause::occurrence()` of `NonInterference` equals the triple the I2 reader returns and FR-315-AC-12's `HyperProductIdentity::clause()`. A looked-up triple with an unknown NodeId, a non-`hyperproperty` NodeId, role `invariant` or another ordinal returns `hyper-root-unresolved` at the triple. | Test (TC-1266) |
| FR-488-AC-15 | The body wrapper is not among the I2 reader's temporal clause roots, looking it up as a clause root returns `clause-root-unresolved`, and FR-338's resolution of the wrapper's triple does the same. | Test (TC-1266) |
| FR-488-AC-16 | `Linked` with `B` = `(let r = v.next in present(r) and deref(value(r)).l = 1) @ a` emits. | Test (TC-1266) |
| FR-488-AC-17 | `Linked` with `B` = `(let r = (v.next @ a) in present(r) and deref(value(r)).l = 1) @ b` is refused `unsupported_construct`/`not-yet-implemented` at the read of `l`, and so is an atom whose read has no slot root (the object operand a call result) and one rooted in slots of two components. No package is produced. | Test (TC-1266) |
| FR-488-AC-18 | A clause under the timed profile is refused `unsupported_construct`/`not-yet-implemented` at the clause. A clause with an alias that binds no object parameter is not refused and emits (FR-631-AC-4 ruling). A clause with two refusals reports the first in the order of "Clauses S4 does not emit". | Test (TC-1266) |
| FR-488-AC-19 | An event-position false-extension clause with body `always[0,3] holds(...)` emits a wrapper whose law is that profile's row and an `always` node with the interval `{lower: "0", upper: "3"}`; an infinite-trace `v.l @ a = 0 until v.l @ b = 1` clause emits `filament.op.temporal.until` with a `null` interval and `eventually[2,*]` emits `{lower: "2", upper: null}`. All are admitted. | Test (TC-1266) |
| FR-488-AC-20 | A bounded-profile clause with `fair weak V::Vault::step` on `a`, which S3 admits, is refused `unsupported_construct`/`not-yet-implemented` at the constraint. | Test (TC-1266) |
| FR-488-AC-21 | The nodes this requirement mints count toward the package node ceiling: with a ceiling one node below `NonInterference`'s emission, compiling is refused with the ceiling's existing refusal, and at the ceiling it compiles. | Test (TC-1266) |
| FR-488-AC-24 | `NonInterference` emits one `claim_names` row keyed by its `hyperproperty` node's NodeId, at the ordinal of its `claim` occurrence of that node, with the name and `qualified_name` `NonInterference` and the whole hyper declaration as `declaration_region`; the body wrapper has no `temporal_clause_names` row, and the strict reader admits the package and refuses it with a wrapper row added; two structurally equal hyper clauses with different names share one `hyperproperty` node and carry two rows at distinct ordinals; renaming one changes no NodeId; and the rows sort with the unit's other `claim_names` rows by (NodeId, occurrence). | Test (TC-1327) |
| FR-488-AC-25 | Under event-position false-extension, `NonInterference` emits two `temporal_bindings` rows at the `hyperproperty` node's NodeId and the ordinal of its `claim` occurrence, `trace` `a` then `b`, each with `clock_name` `model-steps` (the wrapper's clock text) and the configuration FR-640 derives from `V`; no `temporal_bindings` row names the body wrapper; under infinite-trace the clause has a name row and no binding. | Test (TC-1327) |
| FR-488-AC-26 | Two hyper clauses with equal bodies, `Fwd` over `forall trace a of V forall trace b of V` and `Rev` over `forall trace b of V forall trace a of V`, emit two `hyperproperty` nodes whose `body` references one wrapper, and binding rows `a`, `b` at `Fwd`'s node and `b`, `a` at `Rev`'s node, none at the wrapper; the package is admitted. | Test (TC-3000) |
| FR-488-AC-27 | The package FSL emits for `hyper Same using inf over behaviours (c: Config::ConfigVersion) forall trace a of Config forall trace b of Config { always holds(c.versionNumber @ a = c.versionNumber @ b) }`, edited so its second quantifier Group's `variable` is `a`, is refused by the reader with `ambiguous_declaration`/`ambiguous-name` at that Group's `variable` binding, `/semantic_graph/nodes/{n}/body/members/3/value/members/1/members/0`; the unedited package is admitted. | Test (TC-3007) |
| FR-488-AC-28 | `hyper Whole using inf over behaviours () forall trace a of V forall trace b of V { always holds(true) }` over the vault model emits a body wrapper whose `over` argument references the `model`/`model_root` node of the vault package, which is among the wrapper's `dependencies`, and the strict reader admits the package; `NonInterference`, whose body reads `v @ a`, keeps `over` on the slot node `slot_sv_sa`. A package whose wrapper for `NonInterference` has `over` edited to the model root refuses `invalid_model_binding`/`malformed-declaration` at `/semantic_graph/nodes/{w}/body/arguments/0`, and one whose wrapper for `Whole` references the root of a package no `subjects` binding names refuses the same. | Test (TC-3010) |
| FR-488-AC-29 | The checker refuses `ambiguous_declaration`/`ambiguous-name` at the identifier's own name token, naming `op_sa` and the tag `op`, for `function f(op_sa: Integer): Integer pure { op_sa }`, and naming `op_s_x41` and the tag `op` for the same function with that parameter name; it refuses the same, naming `slot_sx_sy` and the tag `slot`, for the clock guard binder of `pre F using v on Config::ConfigVersion::attemptUpdate { forall(slot_sx_sy in self.us: slot_sx_sy.x < 5 ms) }` over a `us: Sequence<Timer>` field; and refuses, at the binder's own name token, `function g(x: Integer): Integer pure { let op_sa = x in op_sa }` naming `op_sa`, a `fold` accumulator named `op_sa`, and a case-arm binder named `rcv_sa`; no refused unit emits a package. The function with its parameter named `slot_sv`, `op_sa_sb`, `rcv_s`, `op_sa_x4`, `op_s_xC3`, `op_s_xc3` or `slotted` is admitted and emits a parameter node of that name (FSpec FR-402-AC-12). | Test (TC-3082) |
| FR-488-AC-30 | In AC-26's `Fwd` and `Rev`, whose body reads `v @ a` and `v @ b`, the one wrapper's slot nodes are `slot_sv_sa` at `level` 0 and `slot_sv_sb` at `level` 1 and its `over` references `slot_sv_sa`, in both clauses, although `Rev`'s first quantifier is `b`; compiling `Rev` alone emits the wrapper `node_id` that compiling `Fwd` alone emits. A clause over `forall trace a of V forall trace b of V` whose body reads only `v @ b` mints no node for `slot_sv_sa`, and its wrapper's scope is `slot_sv_sb` at `level` 0, its `over`. AC-16's `Linked`, whose body reads only `v @ a`, emits the `let` binder `r` at `level` 1. The strict reader admits every package (FSpec FR-402-AC-14, FR-402-AC-15). | Test (TC-3000) |
| FR-488-AC-31 | `NonInterference` declared in unit `example` over the vault model of another unit emits its `claim_names` row with `source_unit` `{"authority": "agent-ix", "identity": "example"}` and its two `temporal_bindings` rows with no `source_unit`; the unit's state-clause `claim_names` rows carry none; and FSpec FR-322-AC-511's finite-domain clause `Fast`, compiled in `example` with the role `t` bound to `{"kind": "timestamped_event", "timestamp_unit": "ms"}`, emits a package whose `ms` resolves in `example` and which the strict reader admits. | Test (TC-1327) |

## Open FSpec questions

FSpec FR-402 answers Q-1, Q-2, Q-4, Q-5, Q-6, Q-7 and Q-8 (QSL-1093), and this
requirement follows it: each quantifier is one Group whose fairness is a list
of references to `temporal`/`fairness` nodes, which FSpec FR-370 now places
and FSpec FR-402's reader resolves (Q-1, Q-7); a subject is its package's
`model_root` (Q-2); a constant conjunct is a reference to its literal node
(Q-4); the body wrapper is FSpec's, excluded by every consumer from the
single-trace claims (Q-5); the slot names are FSpec's encoding (Q-8); and renaming a trace variable is
not spelling, so it changes the identity (Q-6). Q-3 is answered too: a
field read in a package carries no observation or component member, and
FSpec FR-402 makes the slot parameter node the read is rooted in its one
carrier (a consumer decodes the trace from the slot's name), and FR-402
"Wrapper slot scope" states the wrapper's binder scope: its atom slots in
name order at levels 0 to `n - 1`, with `over` on the first. FSL therefore
writes atom slots by that scope (§ "Atom slots as parameter nodes") and
still refuses a read it cannot root in one slot (§ "Clauses S4 does not
emit", refusal 5).

## Dependencies

- ADR-011 §6.1 layer 4 `package` and §2.1 E4; ADR-023 QS-7, HV-7.
- [FR-172](FR-172-check-hyper-and-relation-clauses-over-model-subjects.md)
  (the checked clause), [FR-487](FR-487-lower-hyper-atoms-and-match-conjuncts-to-checked-nodes.md)
  (the atoms, slots, conjuncts, components and sites),
  [FR-337](FR-337-emit-a-checked-temporal-clause-as-a-v2-temporal-clause-node.md)
  (the formula emission this reuses),
  [FR-093](FR-093-lower-checked-value-expressions-to-fr-322-terms.md),
  FR-092, FR-342 (the operation anchor).
- [FR-315](FR-315-encode-the-smt-lib-transition-relation.md) ("Product
  identity", the consumer of the occurrence) and
  [FR-338](FR-338-check-an-en-1-closure-certificate.md).
- FSpec FR-402, FR-370, FR-322.

## References

- FSpec FR-402 (hyperproperty claim body and obligation identity), FR-370
  (temporal clause body): Linear STD-136 and STD-99.
- Owning ticket: Linear QSL-1071.
