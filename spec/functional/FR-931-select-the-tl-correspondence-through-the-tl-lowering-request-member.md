---
id: FR-931
title: "Select the TL correspondence of a lowering through the tl_lowering request member"
type: FR
relationships:
  - target: ix://agent-ix/filament-spec-language/US-004
    type: implements
  - target: ix://agent-ix/filament-spec-language/FR-757
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/FR-527
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/FR-045
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/FR-026
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/FR-312
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/FR-285
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/ADR-011
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/FR-329
    type: depends_on
  - target: ix://agent-ix/tl-mltl/FR-031
    type: depends_on
  - target: ix://agent-ix/filament-specification/FR-095
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/FR-267
    type: depends_on
---
# FR-931: Select the TL correspondence of a lowering through the tl_lowering request member

## Description

A `native-run/1` request may ask for FR-757's optional TL lowering record
through its `tl_lowering` member. Ordinary supported discrete evaluation uses
the TL producer under FR-757 whether or not this member is present. When
present, the member names the clause, may name the versioned TL correspondence
the record is to use, and may ask for differential cross-evaluation. The correspondence is
part of the claim: `mltl.closed-trace/v1` and `mltl.online-prefix/v1` read the
same formula under a complete and an open surrounding execution, and
`mltl.origin-complete-history/v1` reads past operators back to an
authoritative origin over a finite history, and `mltl.infinite-trace/v1` reads
closed past operators over an infinite lasso trace from its origin. Naming it lets a caller require one reading and get a
typed answer when the clause does not have it, instead of a formula under a
reading the caller did not ask for.
This FSL `tl_lowering` producer and qualification route is distinct from
Contract IR FR-350's projection bridge. For `mltl.infinite-trace/v1`, this
record route's formula production/qualification does not assert that FR-350
can currently issue a lasso projection; that bridge remains pending its
versioned TL lasso-request input and strict-reader prerequisite.

## Inputs

A `native-run/1` request (FR-026, FR-312) carrying a program unit, or a selected checked package
(FR-1039, "The lowering input" below), and the `tl_lowering` member; for cross-evaluation, a trace or a model snapshot.

## Outputs

The `native-tl-lowering-result/1` document (ADR-037): `format` and the one
member `tl_lowering`, the lowering record, declared once as
`fsl_command::command::TlLoweringDocument`. An optional record member is
omitted when absent and never written as `null`. A refused request writes the
`native-run-result/2` command error (FR-267) instead. The strict reader
`fsl_command::command::read_tl_lowering_result` returns either form, the
record or the command error.

The record's `formula` member is display text rendered from the typed,
owner-admitted formula. The execution path SHALL pass that typed formula value
to `tl-mltl`; it SHALL NOT reparse display text as execution authority.

## Behavior

### The member

- `tl_lowering` SHALL be an object decoded under FR-026's closed-envelope
  rules with exactly the members `clause` (required), `correspondence`
  (optional) and `cross_evaluate` (optional). A missing `clause`, a member that
  is `null` or of the wrong JSON kind, or an unknown member SHALL refuse
  `invalid-request` at stage `request`, exit 20, naming the member path
  (`tl_lowering.clause`, `tl_lowering.correspondence`, ...), before any source
  file is read.
- `clause` SHALL name a temporal clause of the program unit by its declared
  name. A name that names no temporal clause SHALL refuse
  `missing_declaration`/`missing-name` naming `tl_lowering.clause` and the
  name, exit 20, with `details` `{"member": "tl_lowering.clause", "name":
  <the name>}`.

### The correspondence

- `correspondence`, when present, SHALL be exactly one of
  `mltl.closed-trace/v1`, `mltl.online-prefix/v1`,
  `mltl.origin-complete-history/v1` and `mltl.infinite-trace/v1`, compared
  byte for byte; these are the TL targets of FR-045's support table. Any other
  string SHALL refuse `unknown_profile`/`unsupported-selection`, exit 20,
  naming `tl_lowering.correspondence` and the value, before the unit is
  compiled; its `details` are `{"member": "tl_lowering.correspondence",
  "value": <the value>}`.
- The member fixes the surrounding-execution closure under which FR-527
  classifies the clause: `mltl.online-prefix/v1` classifies it under an open
  surrounding execution, and `mltl.closed-trace/v1`,
  `mltl.origin-complete-history/v1` and `mltl.infinite-trace/v1` under a
  complete one (the infinite-trace row does not read the closure, FR-045).
- When `correspondence` is absent, the clause SHALL be classified under a
  complete surrounding execution and lowered under the target that
  classification names; the default is therefore `mltl.closed-trace/v1` for a
  future-only clause and `mltl.origin-complete-history/v1` for a past-only
  clause under a false-extension profile, and `mltl.infinite-trace/v1` for a
  closed-interval past-only clause under `filament.temporal.infinite-trace/v1`.
- Under `mltl.infinite-trace/v1`, the lowered formula SHALL be a
  `tl-syntax.formula-unbounded/v1` document whose semantic profile is
  `mltl.infinite-trace/v1` and whose clock is the event position, each
  closed past interval `[a, b]` lowered to the same closed interval; it is
  evaluated by `tl-mltl`'s infinite-trace evaluator (`tl-mltl` FR-031), which
  `fsl-analyze` enables through that crate's `infinite-trace` feature. The
  lowering relies on that evaluator reading a closed past interval that
  reaches before position 0 as FSpec FR-092 "Positions before the origin"
  states, the reading `tl-mltl` adopted in tl-mltl #186; `fsl-analyze`'s
  `tl-mltl` dependency SHALL be a release or revision that holds it.
- When the classification is supported and its target equals the named
  correspondence (or none is named), the lowering SHALL proceed as FR-757
  states, and the record SHALL carry `disposition: "supported"`,
  `correspondence` the target, `formula` the lowered `tl-syntax` formula in its
  display form and `atoms` the atom table (each TL atom name mapped to the
  atom text of its `holds` leaf, "Atom text" below). The run exits 0 unless cross-evaluation
  reports a fault.
- A supported record SHALL also carry `classification`, as "Classification
  is preserved by lowering" below states.
- When the classification is unsupported, or is supported under a target other
  than the named correspondence, the record SHALL carry
  `disposition: "unsupported"`, `correspondence` the named or default target
  (absent when the classification names none), `classified` the target the
  classification names (absent when it names none) and `dimensions` the
  classification's unmatched dimensions in FR-045 order (`profile`,
  `infinite-trace`, `direction`, `closure`, ...), and no `formula` or `atoms`;
  the run SHALL exit 21 (unsupported, FR-285). A named correspondence that
  differs from a supported target only by closure SHALL report `closure`, and
  one that differs by operator direction SHALL report `direction`. A named
  correspondence that differs from a supported target by the trace it reads,
  `mltl.infinite-trace/v1` named for a false-extension past clause or a
  finite-trace correspondence named for an infinite-trace past clause, SHALL
  report `profile`.

### The lowering input

The lowering record is a function of four pieces of the named clause and of
the request's `correspondence`, and of nothing else: the clause's **declared
name**, its **temporal profile**, its **formula graph** (each temporal
operator with its direction and interval, each Boolean connective and
constant, and each leaf: a `holds` operand or a window aggregate atom) and the
**atom text** of each leaf ("Atom text"). The classification reads the
profile, the operator directions and the interval closures; `formula` reads
the graph; `atoms` reads the atom texts; `clause` is the name. Each route
builds these four pieces and hands them to the one lowering, so the lowering
holds no route-specific step:

| Piece | Source route | Package route (FR-1039) |
| --- | --- | --- |
| declared name | the declared name of the checked temporal clause `tl_lowering.clause` names | the `name` of the `temporal_clause_names` row equal to `tl_lowering.clause` (FSpec FR-322 "Temporal clause names") |
| temporal profile | the checked clause's profile | the `temporal_profile` law of the `filament.op.temporal.clause` application that is the body of that row's `declaration` node, which equals the lock's `profile_selections` row of that role (FSpec FR-370) |
| formula graph | the checked clause's formula | the `formula_graph()` entries of FR-515's temporal subject view over that node, read through FR-940's `AnalysisView` package form: each `filament.op.temporal.*` application with its operator identity and `temporal_interval` member, each connective and constant, and each leaf (the node's sixth argument, `formula`, FSpec FR-370) |
| atom texts | printed from each leaf's checked expression | printed from each leaf's term read through its reader projection (FR-940 "Package forms of the source-checked evaluators"), by the same printer; printing is not evaluation, so this read takes names and term structure from the package's own nodes and needs no identity row and no world: a declaration no identity row selects is named by its own declaration node |

For one unit and one request, the source route and the package route over
that unit's checked package SHALL produce byte-equal lowering records:
the same members in the same order, the same `disposition`, `correspondence`,
`classified`, `dimensions`, `formula`, `atoms`, `classification` and
`cross_evaluation`, and the same exit code. Two clauses with one structure
share one `temporal_clause` node with one row each; a request naming either
lowers that node, and the record's `clause` is the name the request gave.

A package the strict reader admits always holds the profile, the formula
graph and the name rows of every temporal clause, because the reader's
FSpec FR-370 "Profile check" and FSpec FR-322 "Temporal clause names" run at
admission; a package with a defect in any of them refuses the whole request
at stage `request` with the reader's code and locus (FR-1039 "A package that
cannot run"), exit 20, and writes no lowering record. Over an admitted
package:

- A `tl_lowering.clause` that equals no `temporal_clause_names` row's `name`
  (the member absent included, a package with no temporal clause) SHALL
  refuse `missing_declaration`/`missing-name` naming `tl_lowering.clause` and
  the name, exit 20, as the source route refuses a name that names no
  temporal clause. A name that only a `claim_names` row carries (a state
  clause, a refinement, a hyper clause or another claim) names no temporal
  clause and refuses the same way, with the code, cause and exit the source
  route gives for that name.
- A leaf the printer refuses on the source route is refused the same way on
  the package route, with no record.
- `cross_evaluate` reads states of the package's model world, as a `clause`
  run does, so it needs the handoff's identity and equality rows: over a
  `{file}` or `{file, equality}` selection a request carrying it SHALL refuse
  `invalid-request` at stage `request` with `details` `{"member":
  "tl_lowering.cross_evaluate", "requires": "directory"}`, exit 20, and over a
  `{directory}` selection it SHALL evaluate the trace or the snapshot's
  behaviours from the package and return the source route's
  `cross_evaluation`, byte-equal.

### Cross-evaluation

- `cross_evaluate`, when present, SHALL be an object with exactly one of two
  forms: `trace` (with an optional `over`), read exactly as FR-312 reads the
  `trace` and `over` members of a `temporal` selection, of which a `finite`
  and a `lasso` trace are admitted (a `timestamped` trace refuses
  `invalid-request` naming `tl_lowering.cross_evaluate.trace`); or `initial`
  (a snapshot file of the model subject) with `max_steps` (an integer of at
  least 1), which evaluates every finite behaviour of the subject's model from
  that snapshot of 1 to `max_steps` steps, in FR-120's enumeration order. Both
  forms, neither form, or `max_steps` 0 SHALL refuse `invalid-request` at stage
  `request`, exit 20, naming the member.
- The trace form SHALL match the correspondence: a `lasso` trace is read only
  under `mltl.infinite-trace/v1`, and that correspondence reads only a
  `lasso` trace, because its claim is about an infinite trace and the other
  three correspondences' claims are about a finite one. A `lasso` trace
  beside a named `correspondence` other than `mltl.infinite-trace/v1`, and a
  `finite` trace or the `initial` form beside a named
  `mltl.infinite-trace/v1`, SHALL refuse `invalid-request` at stage `request`,
  exit 20, naming `tl_lowering.cross_evaluate.trace` (or
  `tl_lowering.cross_evaluate.initial`), before any source file is read. When
  no correspondence is named, a supported lowering whose target and trace
  form do not match SHALL refuse the same way after classification, still at
  stage `request` and with no result document. The `initial` form is not read
  under `mltl.infinite-trace/v1` because FR-120's enumeration yields finite
  behaviours, not lassos.
- In the `lasso` form, the trace SHALL be read as FR-329 reads a
  `Lasso::Observed` (a prefix of `n >= 0` samples and a loop of `L >= 1`), the
  native verdict SHALL be FR-329's exact evaluation, and `tl-mltl` SHALL
  evaluate the lowered formula over a `tl-syntax.lasso-trace/v1` document
  holding the same prefix and loop, each position's atom valuation the native
  value of each atom's `holds` leaf at that sample, with no fairness premises.
  The verdicts SHALL be compared at every activation position among FR-329's
  `n + m × L` unrolled positions, `m` the unroll count FR-329 computes for the
  clause; every later position reads as one of them, so agreement there is
  agreement at every position of the infinite trace. One lasso is one trace in
  `traces`. A clause with a non-empty fairness set over the lasso settles as
  FR-329 settles it (`MissingFairnessPremise`), exit 21, and the record
  carries no `cross_evaluation`, since the native side has no verdict to
  compare. An empty loop SHALL refuse as FR-329 refuses it.
- In the `initial` form, the subject SHALL be the model subject built from
  the one snapshot: its initial state is that snapshot, and its universes are
  the complete populations the snapshot declares, each the set of object keys
  it holds, as FR-620 builds the default subject's universes and FR-120
  admits them. A population the snapshot marks incomplete SHALL settle
  `incomplete_population` at stage `request`, category incomplete, exit 22
  (ADR-029 CB-4, as FR-109 settles it), naming it, because a universe is a
  complete population and the run cannot enumerate one it lacks. A snapshot the subject builder refuses
  (FR-120's admission refusals) SHALL refuse at stage `request` with that
  refusal, exit 20.
- In the `initial` form, the clause SHALL be evaluated for every instance of
  its `over` parameter: for a reference-typed parameter every object key of
  the universe of a population that admits the parameter's type, in
  ascending key order, as FR-125's instancing enumerates them; for a finite
  non-reference type every value of its domain in canonical order. `over` is
  not admitted beside `initial`, because the instances are the subject's.
  An `over` population with no object SHALL give zero traces, and the record
  SHALL report `traces` 0 and `positions` 0, exit 0, never a vacuous
  agreement over an invented instance.
- In the `initial` form, each behaviour of `j` steps, for each `j` from 1 to
  `max_steps` and each path of FR-120's enumeration from the snapshot, SHALL
  be read as a closed finite trace of `j + 1` states, positions 0 to `j`, the
  snapshot at position 0, under the lowering's correspondence: a shorter
  behaviour is its own trace, not a prefix of a longer one, and a state with
  no successor ends every path through it. One trace is one (instance,
  behaviour) pair, counted in `traces`, in instance order then FR-120's path
  order, and the `trace` index of a `correspondence-loss` fault is that
  position in that order.
- Cross-evaluation SHALL run only on a supported lowering, and SHALL compare
  the native and `tl-mltl` verdicts at every activation position of every
  trace (FR-757). The record's `cross_evaluation` SHALL hold `traces` (the
  number evaluated), `positions` (the number of activation positions
  compared), `agree` (true exactly when `faults` is empty) and `faults`, each a
  `correspondence-loss` entry naming the clause, the trace index, the position
  and both verdicts. A fault SHALL make the run exit 30 (internal-failure,
  FR-285), because two conforming evaluators of one correspondence never
  disagree. A work-budget stop during enumeration SHALL report the counts
  reached and exit 22.
- On an unsupported lowering `cross_evaluate` SHALL be ignored and the record
  SHALL carry no `cross_evaluation`.

### Classification is preserved by lowering

A clause's classification is the pair FR-932's corpus is organised by: the
correspondence (the FR-527 target) and the fragment, `bounded-future` for a
clause whose temporal operators are all future operators and `bounded-past`
for one whose operators are all past operators, every window bounded. The
lowered formula has a classification of its own, read from the `tl-syntax`
formula alone: its semantic profile is the correspondence, and the temporal
family (future or past) of its temporal nodes, every one with a bounded
interval, is the fragment. A formula with no temporal node takes, on both
sides, the fragment its correspondence's direction names: `bounded-past`
under `mltl.origin-complete-history/v1` and `mltl.infinite-trace/v1`,
`bounded-future` otherwise. Under `mltl.infinite-trace/v1` the lowered
formula is the unbounded edition, and its fragment is `bounded-past` exactly
when every temporal node is a past node with a closed interval.

- On a supported lowering, `fsl-command` SHALL compute the lowered
  formula's classification from the formula alone, with no reverse lowering
  and no reference to the native clause, and SHALL compare it with the
  native classification. When they are equal the record SHALL carry
  `classification` `{"correspondence": <target>, "fragment":
  "bounded-future" | "bounded-past"}`.
- When they differ the record SHALL carry no `classification` and a
  `classification_fault` `{"kind": "classification-loss", "clause",
  "native", "lowered"}` naming the clause and both classifications, and the
  run SHALL exit 30 (internal-failure, FR-285), as a `correspondence-loss`
  fault does, because a lowering that changes the correspondence
  or the direction of a formula hands the TL tools a claim the clause did
  not make.
- The `fsl-command` library entry SHALL let a library caller replace the
  lowered formula's correspondence before it is classified, never through
  the request, so the loss path can be shown, as a mis-mapped atom table
  shows the cross-evaluation loss.
- An unsupported record carries no `classification`, since there is no
  lowered formula to classify.

The lowering is one-way and needs no inverse: each side is classified
directly, so "the lowered form has the clause's classification" is checked
without reconstructing the native clause from the TL formula.

### Atom text

The `atoms` entry of an atom SHALL be its **atom text**: the canonical
text of the atom's `holds(e)` leaf, printed from the leaf's checked
expression `e` by one canonical printer. The source route and the package
route (FR-1039) SHALL call the same printer on the same checked expression,
so the two routes give byte-equal `atoms`. The printer reads the checked
expression and the names the checked package records for it, and never
reads source text or a source span: a package carries no source bytes, and
an atom text sliced from source would differ from the package route's
whenever the author's spacing or grouping differs from the canonical form.
Atom names (`p0`, `p1`, ...) keep their order of first occurrence in the
formula.

The atom text is `holds(` + `T(e)` + `)`, one line, with no line break,
tab or comment, where `T` prints a checked expression as follows.

**Tokens and spacing.** `T` writes the source tokens of the shared
grammar's complete-V1 expression productions, spaced by FR-003's canonical
style ("Canonical style": parentheses, brackets, type arguments,
separators, operators and words), with one change: where FR-003 ends a line
(after `{` and `;`, before `}`), `T` writes one space, so a record value is
`Q::R { a: 1, b: 2 }` and a case is `case x { A: 1; B: 2; }`. No space
follows `(` or `[` or precedes `)` or `]`; every binary operator, `implies`,
`in` and `=` has one space on each side; unary `-` touches an operand that does not begin with a grouping parenthesis (`-1`, `-x`) and is followed by one space before one that does (`- (a + b)`), as FR-003 spaces a grouping parenthesis after an operator;
`not` is followed by one space.

**Operator spelling.** Each checked operation prints as the one source
spelling that denotes it: `implies`, `or`, `and`; `=`, `!=`, `<`, `<=`,
`>`, `>=`; `+`, `-`; `*`, `/`, `div`, `rem`, `mod`; prefix `not` and `-`;
`^` with its signed-integer exponent; `.` for a field or member read and
for an operation call `x.f(a)`; `[i]` for an index or key; each built-in
form by its keyword (`present`, `value`, `deref`, `ref`, `pre`, `size`,
`contains`, `forall`, `exists`, `filter`, `map`, `collect`, `flatMap`,
`flatten`, `dropFirst`, `removeOne`, `fold`, `reduce`, `count`, `sum`,
`only`, `seq`, `reaches`, `lookup`, `allInstances`, `convert`, `Text`);
`let x = e in b` (`let x: T = e in b` when the checked `let` records an
annotation), `if c then a else b` and `case`. A checked node with two
source spellings prints the first one this list gives, so `!=` is never
spelled another way.

**Parenthesisation.** `T` writes a pair of grouping parentheses exactly
where the checked tree needs one to parse back to the same tree under the
shared grammar's "Precedence and bindings" (lowest to highest: `let`/`if`/
`case`; `implies`; `or`; `and`; comparison; `+`/`-`; product; prefix `not`/
`-`; `^`; postfix selection, calls and primaries), and nowhere else:

- an operand whose operator binds less tightly than its position is
  parenthesised;
- for the left-associative `or`, `and`, `+`/`-` and product levels, a right
  operand at the same level is parenthesised and a left operand is not
  (`a - (b - c)`, `a - b - c`);
- for the right-associative `implies`, a left operand that is an `implies`
  is parenthesised and a right one is not;
- a comparison operand of a comparison, and a `^` base that is a `^`, are
  parenthesised, because neither chains;
- a `let`, `if` or `case` that is an operand of any operator or postfix
  form is parenthesised;
- the operand of prefix `not` or `-` that is a binary operation is
  parenthesised (`not (a = b)`, `- (a + b)`), and a `^` operand of prefix
  `-` is not (`-x ^ 2`);
- a grouping the author wrote and the tree does not need is not kept, and
  an argument list, a quantifier body, a bracket or a record field value is
  a delimited position that adds no parentheses of its own.

**Binders.** Every binder a printed expression introduces (a `case` arm's
payload binder, a `let` binder, a query, quantifier, `count` or `sum`
binder, a `fold` or `reduce` accumulator or element binder, a `seq` index
binder) and every read
of one prints as the binder's **declared name**: the source identifier the
author bound, which the checked package already records as the `name` of
the binder's `value`/`parameter` node (FSpec FR-322, FSpec FR-440 "Arm
binder"). The name therefore lives in the checked record, not in the
printer: a checked binding site carries, beside each slot it binds, that
slot's declared name (FR-400 "Canonical read projections"), the source
checker filling it from the source identifier and the package reader from
the parameter node's `name`, so both routes hand the printer the same
names. The printer never generates, renumbers or alpha-normalises a name,
for three reasons. The name is part of the binder's package identity (a
parameter node id derives from its name, level and type), so renaming a
binder changes the package and should change the label with it. A
generated spelling such as a level number is an identifier the author may
already use, so it could capture a read on re-parse. And the label is meant
to be read beside the source it came from.

The printer resolves each local read through the binding sites that
enclose it, innermost first, and never through one slot-to-name table for
the whole expression, because sibling `case` arms start from the same
binder level (FSpec FR-440 "Binder levels") and so reuse a slot under
different names. Printed this way, the binders keep their scopes:
re-parsing the atom text binds every local read to the same binding site
it was printed from, so every binder gets back its name, its level and
its type, and so its parameter node id. Under FSL FR-016 and FSpec FR-038, a
`let` or quantifier binder may shadow a visible parameter for bare reads in
its body; its initializer or domain is resolved before that binder is active.
For this rule, temporal-clause `over`, trigger and capture binders are
parameter-kind bindings and may be shadowed by a `let` or quantifier binder in
a `holds` expression. Other active local binders, aliases and native
declarations remain unshadowable. Because the printer emits each binding site's
declared name and reparsing applies the same lexical scopes, shadowing does not
require renaming to preserve binding sites. The grammar has no
wildcard pattern: `_` is an ordinary identifier, so an arm written
`Rect(_, h)` binds a binder named `_` and prints `Rect(_, h)`. Every binder
the author wrote has a declared name, because every binding production binds
an `ident`.

The checker makes one binder of its own. An IEEE ordering comparison (`<`,
`<=`, `>`, `>=` over floats) evaluates each operand once (FR-397
"Comparison"), so the checker binds each operand that is not already a local
read or a literal by a `let` around the comparison's composition, the left
operand's `let` outermost, under the declared name `#ieee_operand` (FR-397
"Operand binders"). No source identifier begins with `#`, so that name marks
the binder as the checker's on both routes: the package records it as the
binder's parameter node `name`, and no author can write it. The printer
never prints that binder or its name. It prints the expression the binder
holds in the place of each read of it, and prints the composition as the
one comparison it denotes.

The printer recognises exactly the following shapes, on both routes alike.
Write `C(l, g)` for FR-397's strict composition `N(l) and N(g) and
(totalOrder(l, g) and not numericEqual(l, g))` and `C=(l, g)` for its
non-strict composition `N(l) and N(g) and (totalOrder(l, g) or
numericEqual(l, g))`, with `N(x)` for `numericEqual(x, x)`, `l` and `g` each a
local read or a literal, and the connectives nested as FR-397 nests them.

- **No checker `let`.** `C(l, g)` prints `T(l) < T(g)` and `C=(l, g)` prints
  `T(l) <= T(g)`. This holds whoever wrote the expression. An author who
  spells the composition with `filament::value::ieee::numericEqual` and
  `filament::value::ieee::totalOrder` over locals or literals writes a
  different in-process term: its connectives are source connectives
  (FR-265), and FR-397 "Ordering parts" represents it as the comparison it
  spells, because that comparison follows the expression's shape. It prints
  as the comparison because it computes the same Boolean value.
- **One checker `let`.** `let #ieee_operand = e in C(l, g)` (or `C=`), where
  exactly one of `l` and `g` reads that binder, prints with `T(e)` in place
  of that read, the lesser operand on the left: `T(l) < T(g)` or
  `T(l) <= T(g)`. With one operand bound, `a > b` and `b < a` check to the
  same tree, so printing either as `b < a` re-checks to that tree.
- **Two checker `let`s.** `let #ieee_operand = e1 in let #ieee_operand = e2
  in C(l, g)` (or `C=`), where `l` and `g` read the two binders, prints in
  source orientation: `T(e1)` on the left and `T(e2)` on the right, the
  operator `<` (`<=` for `C=`) when `l` reads the outer binder and `>`
  (`>=`) when `g` does. Here the outer binder is the source's left operand,
  so `a > b` and `b < a` are different trees (their binders hold different
  expressions at each level), and only the source orientation re-checks to
  the same one.

A timed node's producer-created place binder (FR-230, `<field>#<depth>`) never reaches the printer: it binds no checked-term slot (FR-400).

A `let` whose binder is named `#ieee_operand` anywhere else is not a checker
composition; the printer refuses that checked expression as malformed and
writes no atom text for it. Every other `let`, including an author's
`let ieee_operand_0 = e in ...`, is an ordinary `let` and prints with its
declared name, whatever its body is.

A `case` prints as `case`, its scrutinee, then one arm per member of the
scrutinee's union **in member declaration order**, the order the checked
node keeps whatever order the source arms were written in (FSpec FR-440
"Case node"). Each arm prints as the bare member name, then the
parenthesised binder names in payload position order (none, and no
parentheses, for a nullary member), `: `, the arm body and `;`. The member
name is bare because an arm resolves against the scrutinee's union
(FSpec FR-146), so the bare name is unambiguous and holds no alias.

**Names.** A local binder or parameter prints as its declared name
("Binders" above); a field,
operation or relationship-end member as its member name. A declaration (a
function, a type, a population, a model declaration) prints as its
**declaration key**, the alias-free identity text the checked package
records for it, because a source alias is no part of a package (FSpec
FR-322 node ids are alias-independent) and the package route has no alias
to print (a type argument the source wrote as a type alias is the one
exception, "Type arguments" below):

- a declaration of a selected domain package: the `node` of its
  `ModelOwner`, `ix://<package identity>/<path>` (FSpec FR-322 "Model-owned
  members"), for example `ix://acme/orders/Order`;
- a declaration of the unit's own source: its source declaration key
  `ix://<SourceOwner identity>/<qualified name, segments joined by />`
  (FR-995, FSpec FR-610 "Declaration keys");
- a declaration of a dependency package: `ix://<dependency package
  identity>/<declaration.qualified_name, segments joined by />`.

An enumeration or variant case prints as its type's declaration key, `::`
and the case name (`ix://acme/orders/Tier::Gold`).

**Type arguments.** `allInstances`, `lookup`, `convert` and `seq` print the
type argument `<…>` their checked application carries (the `type_argument`
member of FSpec FR-322). `size` prints `<N>` exactly when its checked
application records the `N` the source wrote (FR-981), so `size(xs)` with no
recorded argument prints `size(xs)` on both routes.

`count`, `sum`, `fold`, `reduce` and `only` SHALL always print a type
argument, whether or not the source wrote one, and it SHALL be the checked
result type of the application:

| Form | Printed | The type argument |
| --- | --- | --- |
| collection `count` | `count<N>(x in c: p)` | `N`, the integer type the count yields |
| collection `sum` | `sum<N>(x in c: e)` | `N`, the type the sum yields |
| `fold` | `fold<A>(acc, x in c: s, identity: i)` | `A`, the accumulator type the fold yields |
| `reduce` | `reduce<A>(acc, x in c: s)` | `A`, the accumulator type the reduce yields |
| population `count` | `count<N>(x in P where q)` | `N`, the bounded integer type its checked node records (FSpec FR-322 "Population value"), whose upper bound may be symbolic |
| population `sum` | `sum<N>(x in P where q: e)` | `N`, the bounded type its checked node records (FSpec FR-322 "Population value") |
| population `only` | `only<T>(x in P where q: e)` | `T`, the type of `e`, which `only` yields |

A population form prints ` where q` exactly when its checked form holds a
`where` condition, so an omitted `where` prints none on both routes. The
source writes no type argument on a population form and must write one on a
collection form (FR-091), so only the checked node holds the type for every
form. The checker SHALL record the result type on the checked node of each of
these forms (on the package route, the node the application's `type_argument`
member names, which equals its `result_type`, FSpec FR-322), and the printer
SHALL read it from the checked node on both routes. The printer never
re-derives it from the operands, the binder bodies or the source text. A
re-derived type could differ from the checked one: `count<Small>` with
`type Small = Int[0, 4]` is checked at `Small`, and a type rebuilt from the
collection's bound would be the structural `Int[0, 4]`. Every other form
prints no type argument.

The argument prints as the declaration key of a named type, or as the type's
canonical spelling (`Int[0, 9]`, `Sequence<Integer>[0, 4]`, FR-003) for a
structural type. A type argument the source wrote as a type alias is named
by the alias: it prints as the alias's declaration key (`ix://I/Small` for
the unit's own `type Small`; for a chain `Small = Tiny`, the alias the source
wrote). The source route reads the alias from the name the checker retains on
the checked node; a package holds no alias node, so the package route reads
it from the `alias` member of the application's `type_argument` member, the
alias's original declaration key, and prints its `node` (FSpec FR-322 "Named
type arguments"). An application whose member carries no `alias` prints its
`declaration` node as above. The alias is a label only. It is the key the producer wrote for the alias the source named, and it is not evidence that the alias is declared or that it resolves to `declaration`: the reader checks its shape, its owner, its spelling and, for a domain-package alias, its resolution, but nothing else. The package checks and evaluates the application from `declaration` alone, so an admitted alias changes the atom text and nothing else. A declaration key touches its neighbours as a
qualified name does. The atom text is therefore a label that repeats the expression's
structure and the package's identities exactly; it is not source that the
parser reads back with the unit's aliases.

**Literals.** An integer prints in decimal with no leading zero, `0` for
zero and a leading `-` for a negative value; `true`, `false`, `null`,
`none`, `absent` as written; a rational as `rational(n, d)` in lowest terms
with `d > 0`; a decimal as `decimal(c, s)` with its checked coefficient and
scale; a float as `float32(bits: 0x…)` or `float64(bits: 0x…)` with 8 or 16
lowercase hex digits; a quantity as its magnitude, one space and its unit's
qualified spelling (`3 ms`); a text as a JSON string serialized as RFC 8785
serializes a string (`"` and `\` escaped, U+0000 to U+001F as `\b`, `\t`,
`\n`, `\f`, `\r` or `\u00xx` with lowercase hex, every other scalar written
as itself), whatever escapes the source used; a collection value as
`sequence[…]`, `set[…]`, `bag[…]` or `orderedSet[…]` with its elements in
checked order; a record value with its fields in the record's effective
field order; a reference literal as `Q#"key"`.

### Caller bounds

- `fsl_command::command::PreparedLowering` SHALL expose
  `clause_request_mut(&mut self) -> &mut ClauseRunRequest`, a mutable
  reference to the one typed clause request that the lowering's valuation run
  and its cross-evaluation read. A caller applies its bound overrides to that
  request, as it applies them to a prepared clause run through
  `PreparedClauseRun`, and then calls `execute_tl_lowering`.
- `execute_tl_lowering` SHALL run the lowering under the request's stage
  limits, observation limits and owner-specific discrete counts as they stand when it is
  called. A bound the lowering reaches SHALL settle FR-255's typed limit
  outcome naming the setting and its configured value, category `incomplete`,
  exit 22, with no lowering record.
- The reason is that every FSL-enforced bound of a prepared run is
  caller-configurable (FR-287, FR-312). Without the accessor, a caller holding a
  prepared lowering could only run it under the limits fixed when it was
  prepared, so a command-line `--limit` could not reach a `tl_lowering` request.
  The accessor exposes only the request; the clause, the requested
  correspondence and the cross-evaluation inputs stay as FSL prepared them.

### Placement

- `fsl-command` SHALL expose the request and result as part of `native-run/1`.
  The TL lowering and cross-evaluation adapter belongs to `fsl-analyze` under
  ADR-043; `fsl-command` delegates to that adapter. During the extraction, the
  existing command implementation may remain until that move lands. Once the
  move is complete, `fsl-analyze` is the only FSL production crate with direct
  `tl-syntax` and `tl-mltl` dependencies and enables `tl-mltl`'s
  `infinite-trace` feature. `fsl-command` SHALL name those crates only as
  dev-dependencies for command-level integration tests, which exercise the
  public request through the `fsl-analyze` adapter.
- The TL libraries SHALL remain consumable without an FSL dependency. FSL's
  native `TemporalTrace` and replay checker SHALL remain independent of TL
  formula production, monitor/property automata, and compiled atom
  evaluation. If monitor or property automata are later placed in a separate
  AGPL layer above the permissive TL crates, only the automata owner and
  direct dependency/feature edges change: the FSL adapter's production edge
  is to the AGPL integration crate instead of a direct `tl-mltl` automata
  edge, and `fsl-command` wires that integration through the adapter's
  feature. The TL formula syntax dependency and all correspondence semantics
  remain. No reverse dependency from TL or the AGPL integration layer to FSL
  is allowed. The classification, verdict-comparison, refusal, and
  checker-independence requirements in FR-757 and this requirement do not
  change.

## Acceptance Criteria

| ID | Criteria | Verification |
| --- | --- | --- |
| FR-931-AC-1 | For the event-position clause `Low` (`on origin { always [0, 3] holds(c.versionNumber <= 2) }`), `tl_lowering` `{"clause": "Low"}` and `{"clause": "Low", "correspondence": "mltl.closed-trace/v1"}` each return `disposition` `supported`, `correspondence` `mltl.closed-trace/v1`, `formula` `G[0,3] p0` and an `atoms` entry for `p0`, exit 0; the two records are byte-equal. | Test (TC-2601) |
| FR-931-AC-2 | For `Low`, `"correspondence": "mltl.online-prefix/v1"` returns `supported` under `mltl.online-prefix/v1`; `"correspondence": "mltl.origin-complete-history/v1"` returns `unsupported`, `classified` `mltl.closed-trace/v1`, `dimensions` `["direction"]`, no `formula`, exit 21. For a past-only clause `on origin { historically [0, 2] holds(c.versionNumber <= 2) }` the default is `mltl.origin-complete-history/v1`. The timed form of `Low`, over the ConfigVersion model timed by `dimension Time; unit ms : Time = rational(1, 1); time Config dense unit ms;` (FR-233-AC-5), under `filament.temporal.timed/v1` with no `clock` member (its default binding `model-time`, FR-233) and the body `always [0 ms, 3 ms] holds(c.versionNumber <= 2)`, checks and returns `unsupported` with no `classified` and no `formula`, exit 21. | Test (TC-2601) |
| FR-931-AC-3 | `"correspondence": "mltl.closed-trace/v2"` refuses `unknown_profile`/`unsupported-selection` naming `tl_lowering.correspondence` and the value, exit 20; `"correspondence": 1`, `"correspondence": null`, a missing `clause`, an unknown member `formula`, `cross_evaluate` with both `trace` and `initial`, with neither, with `max_steps` 0, with a `timestamped` trace, and with a `lasso` trace (refused after classification, because `Low`'s default target reads a finite trace) each refuse `invalid-request` at stage `request`, exit 20, naming the member; `"clause": "Nothing"` refuses `missing_declaration`/`missing-name` naming `tl_lowering.clause`. No refusal writes a result document. The first refusal's `details` are `{"member": "tl_lowering.correspondence", "value": "mltl.closed-trace/v2"}` and `"Nothing"`'s are `{"member": "tl_lowering.clause", "name": "Nothing"}`, and `read_native_run_result` and `read_tl_lowering_result` each read either as a command error. | Test (TC-2602) |
| FR-931-AC-4 | `Low` with `cross_evaluate` `{"initial": S, "max_steps": 2}`, `S` AC-6's snapshot (config versions `a` and `b`, each with `versionNumber` 0, anchored at an initialization as FR-120 requires of an initial state, over the ConfigVersion model with `versionNumber: Int[0, 3]` and AC-6's `bump`, so each application enumerates at most 16 candidates), returns `cross_evaluation` with `traces` at least 2, `positions` at least `traces`, `agree` true and `faults` `[]`, exit 0; FR-757-AC-2's deliberately mis-mapped atom table (`p0` mapped to the negated leaf, supplied at the `fsl-command` library entry, never through the request) renders through the same record writer as one `correspondence-loss` fault naming `Low`, the trace index, the position and both verdicts, `agree` false, exit 30. | Test (TC-2603) |
| FR-931-AC-5 | After the ADR-043 adapter move, only `fsl-analyze`'s production manifest among FSL workspace crates names `tl-syntax` or `tl-mltl` and enables `tl-mltl`'s `infinite-trace` feature; `fsl-command` names those crates only as dev-dependencies for integration tests and delegates production and comparison to `fsl-analyze`. | Inspection (TC-2603) |
| FR-931-AC-6 | `Low` with `cross_evaluate` `{"initial": S, "max_steps": 2}`, `S` a snapshot anchored at an initialization holding config versions `a` and `b`, each with `versionNumber` 0, over the ConfigVersion model with `versionNumber: Int[0, 3]`, whose model steps `bump` (`versionNumber + 1`): the run evaluates both instances, `a` then `b`, and each behaviour of 1 and of 2 steps as its own closed trace of 2 and 3 states, so `traces` is the number of instances, 2, times the number of 1- and 2-step paths from `S` in FR-120's order, `positions` at least `traces`, and `agree` true, exit 0. | Test (TC-2962) |
| FR-931-AC-7 | `cross_evaluate` with `initial` and `over` refuses `invalid-request` naming `tl_lowering.cross_evaluate.over`, exit 20; a snapshot whose `ConfigVersion` population is marked incomplete settles `incomplete_population`, category incomplete, naming it, exit 22 (ADR-029 CB-4); a snapshot whose population holds no object gives `traces` 0, `positions` 0, exit 0. | Test (TC-2962) |
| FR-931-AC-8 | Over every trace of FR-932's corpus, each past case's supported record carries `classification` `{"correspondence": "mltl.origin-complete-history/v1", "fragment": "bounded-past"}` and each future case's `{"correspondence": "mltl.closed-trace/v1", "fragment": "bounded-future"}`, equal to the native classification of the clause (its record's `correspondence` and its operators' direction); the future clause `always[0,3] holds(c.level <= 2)` over FR-932's `Counter` record under `"correspondence": "mltl.online-prefix/v1"` carries `{"correspondence": "mltl.online-prefix/v1", "fragment": "bounded-future"}`; the mixed case `eventually[1,1] once[1,1] not p` returns `unsupported` with no `classification`. A lowered formula stamped with the wrong correspondence (the future clause `always[0,2] holds(c.level = 1)` lowered with its formula's profile replaced by `mltl.origin-complete-history/v1`, supplied at the `fsl-command` library entry and never through the request) yields a record with no `classification` and a `classification_fault` of kind `classification-loss` naming the clause `C`, the native classification `{"correspondence": "mltl.closed-trace/v1", "fragment": "bounded-future"}` and the lowered one `{"correspondence": "mltl.origin-complete-history/v1", "fragment": "bounded-future"}`, exit 30; the same entry with no replacement gives the native classification, exit 0. | Test (TC-2979) |
| FR-931-AC-9 | For the infinite-trace clause `C` (`filament.temporal.infinite-trace/v1`, `on each { once[1,1] not holds(c.level = 0) }` over FR-932's `Counter` record), `tl_lowering` `{"clause": "C"}` and `{"clause": "C", "correspondence": "mltl.infinite-trace/v1"}` each return `supported`, `correspondence` `mltl.infinite-trace/v1`, a formula of the `tl-syntax.formula-unbounded/v1` edition with one closed past node `[1,1]`, and `classification` `{"correspondence": "mltl.infinite-trace/v1", "fragment": "bounded-past"}`, exit 0; with `cross_evaluate` `{"trace": {"lasso": {"prefix": [], "loop": [L0]}}}` (`L0` the sample `level` 0) the record's `cross_evaluation` has `traces` 1, `positions` equal to FR-329's unrolled position count, `agree` true and `faults` `[]`, exit 0. `"correspondence": "mltl.origin-complete-history/v1"` for `C` returns `unsupported`, `classified` `mltl.infinite-trace/v1`, `dimensions` `["profile"]`, exit 21, and `"correspondence": "mltl.infinite-trace/v1"` for the event-position clause `historically [0, 2] holds(c.versionNumber <= 2)` returns `unsupported`, `classified` `mltl.origin-complete-history/v1`, `dimensions` `["profile"]`, exit 21. The infinite-trace clauses `once holds(c.level = 0)` and `eventually[0,2] holds(c.level = 0)` return `unsupported`, `dimensions` `["infinite-trace"]`, with no `classified`, exit 21. | Test (TC-3023) |
| FR-931-AC-10 | A `lasso` trace beside `"correspondence": "mltl.closed-trace/v1"`, and a `finite` trace or the `initial` form beside `"correspondence": "mltl.infinite-trace/v1"`, each refuse `invalid-request` at stage `request`, exit 20, naming `tl_lowering.cross_evaluate.trace` (or `tl_lowering.cross_evaluate.initial`), before the unit is compiled; `C` with no named correspondence and a `finite` trace refuses the same way after classification; a lasso with an empty loop refuses as FR-329 refuses it; the infinite-trace `C` with a weak fairness constraint over an observed lasso settles `MissingFairnessPremise`, exit 21, with no `cross_evaluation`; none of the refusals writes a result document. Through the `fsl-command` library entry, FR-757-AC-2's mis-mapped atom table (`p0` mapped to the negated leaf) over `C` and the lasso of AC-9 gives exactly one `correspondence-loss` fault, naming `C`, trace 0, position 1, native `false` and `tl` `true`, exit 30, and the faithful table agrees. | Test (TC-3023) |
| FR-931-AC-11 | Over the `Low` fixture written `on origin { always [0, 3] holds( ( c.versionNumber<=2 ) ) }`, the `atoms` entry of `p0` is exactly `holds(c.versionNumber <= 2)`, the same bytes as for FR-931-AC-1's spelling. Over a variant whose `c` also has Boolean fields `a`, `b`, `p`, `q`, Integer fields `x`, `y` and a Text field `name`, a leaf written `holds(not(c.a=c.b) and ((c.x+1)-(c.y-2))>=0 implies c.p implies c.q)` prints `holds(not (c.a = c.b) and c.x + 1 - (c.y - 2) >= 0 implies c.p implies c.q)`, and a leaf written `holds(c.name = "a\u0041\t")` prints `holds(c.name = "aA\t")`; and the same requests over the unit's checked package selected as `package` (FR-1039) give byte-equal `atoms`, with the source file removed. | Test (TC-2601) |
| FR-931-AC-12 | Over the `Low` unit with the ConfigVersion model `example/config-version` selected under the alias `Config`, with a source enumeration `enum Mode { On, Off }` declared by the unit (its `SourceOwner` identity `I`) and a state read `c.mode: Mode`, the leaves `holds(c.mode = Mode::On)` and `holds(size(allInstances<Config::ConfigVersion>(Config::P)) >= 1)` (`P` the model's population of `ConfigVersion`) give the atom texts `holds(c.mode = ix://I/Mode::On)` and `holds(size(allInstances<ix://example/config-version/ConfigVersion>(ix://example/config-version/P)) >= 1)`; the same unit with the alias renamed to `K` throughout gives byte-equal `atoms`, and so does each unit's checked package selected as `package` (FR-1039) with the source removed. | Test (TC-2601) |
| FR-931-AC-13 | Over the `Low` unit with a source union `union Shape { Circle(Integer), Rect(Integer, Integer), Empty }` declared by the unit (its `SourceOwner` identity `I`), the leaf written `holds(case Shape::Rect(c.versionNumber,2) { Empty: true; Rect(w, h): w+h<=4; Circle(r): r<=2; })` has the atom text `holds(case ix://I/Shape::Rect(c.versionNumber, 2) { Circle(r): r <= 2; Rect(w, h): w + h <= 4; Empty: true; })`, arms in member declaration order and binders under their declared names; the leaf `holds(let k = c.versionNumber in case Shape::Rect(k, 1) { Circle(r): r <= k; Rect(_, h): case Shape::Circle(h) { Circle(x): x + k <= 4; Rect(a, b): false; Empty: true; }; Empty: true; })` prints `holds(let k = c.versionNumber in case ix://I/Shape::Rect(k, 1) { Circle(r): r <= k; Rect(_, h): case ix://I/Shape::Circle(h) { Circle(x): x + k <= 4; Rect(a, b): false; Empty: true; }; Empty: true; })`, with `_` printed as an ordinary binder; the first leaf with `w` renamed to `width` throughout prints `Rect(width, h): width + h <= 4`, so the atom texts differ; and each unit's checked package selected as `package` (FR-1039) with the source removed gives byte-equal `atoms`. | Test (TC-3039) |
| FR-931-AC-14 | Over FR-931-AC-13's unit, with `A` = `float64(bits: 0x3ff0000000000000)` and `Z` = `float64(bits: 0x0000000000000000)`: the leaf `holds(-A < Z)` (one checker `let`) has the atom text `holds(-float64(bits: 0x3ff0000000000000) < float64(bits: 0x0000000000000000))`, and `holds(Z > -A)` gives the same text; `holds(-A > -Z)` (two checker `let`s) prints `holds(-float64(bits: 0x3ff0000000000000) > -float64(bits: 0x0000000000000000))` as written and `holds(-Z < -A)` prints `holds(-float64(bits: 0x0000000000000000) < -float64(bits: 0x3ff0000000000000))`, two different texts; no atom text contains `let` or `#ieee_operand`; the author-written `holds(let ieee_operand_0 = -A in ieee_operand_0 < Z)` prints `holds(let ieee_operand_0 = -float64(bits: 0x3ff0000000000000) in ieee_operand_0 < float64(bits: 0x0000000000000000))`; and each unit's checked package selected as `package` (FR-1039) with the source removed gives byte-equal `atoms`. | Test (TC-3039) |
| FR-931-AC-15 | The FR-931-AC-1 request `{"clause": "Low"}`, prepared through `prepare_run`, is `PreparedRun::TlLowering`; executed through `execute_tl_lowering` with its request unchanged it returns the record `run` returns for the same request, byte-equal, exit 0. With the `s1.nodes` bound of `clause_request_mut().limits` set to 1 through `SettingLimits::set_bound`, `execute_tl_lowering` settles the typed limit outcome naming `s1.nodes` with configured value 1, category `incomplete`, exit 22, and writes no lowering record; with that bound set back to 50000 the record equals the unchanged one. Setting the bound changes no other member of the request: its selection, its other stage limits, its observation limits and its other discrete stage counts are equal before and after. | Test (TC-3065) |
| FR-931-AC-16 | Over a variant of the `Low` unit whose `c` also has a field `xs: Sequence<Int[0, 9]>[0, 4]` and which declares `type Small = Int[0, 4]` (its `SourceOwner` identity `I`), each request returns `supported` with an `atoms` entry, exit 0, never the no-printer refusal, and the leaves print: `holds(count<Small>(x in c.xs: x>1) >= 1)` as `holds(count<ix://I/Small>(x in c.xs: x > 1) >= 1)`; `holds(count<Int[0, 4]>(x in c.xs: x > 1) >= 1)` as itself, a text different from the `Small` one; `holds(sum<Int[0, 36]>(x in c.xs: x) <= 9)` as itself; `holds(fold<Integer>(acc, x in c.xs: acc+x, identity: 0) <= 9)` as `holds(fold<Integer>(acc, x in c.xs: acc + x, identity: 0) <= 9)`; and `holds(reduce<Integer>(acc, x in c.xs: acc+x) <= 9)` as `holds(reduce<Integer>(acc, x in c.xs: acc + x) <= 9)`. The same requests over the unit's checked package selected as `package` (FR-1039), with the source removed, give byte-equal `atoms`: in that package the `count<Small>` application's `type_argument` member carries `alias` `{"package": "I", "node": "ix://I/Small"}` beside the `Int[0, 4]` node and the `count<Int[0, 4]>` application's carries no `alias` (FSpec FR-322 "Named type arguments", FSpec FR-322-AC-491), and the package route prints `count<ix://I/Small>` from that `alias`. With `type Small = Tiny; type Tiny = Int[0, 4];` both routes print `count<ix://I/Small>`. A copy of the package with the `alias` member removed prints `count<Int[0, 4]>` on the package route and settles every request with the same `disposition`, `formula` and `classification`. | Test (TC-2601) |
| FR-931-AC-17 | Over FR-931-AC-12's unit, whose model gives `versionNumber` the type `Int[0, 3]`, each request returns `supported` with an `atoms` entry, exit 0, never the no-printer refusal, and the leaves print: `holds(only(x in Config::P where x.versionNumber = 0: x.versionNumber) = 0)` as `holds(only<Int[0, 3]>(x in ix://example/config-version/P where x.versionNumber = 0: x.versionNumber) = 0)`; `holds(only(x in Config::P: x.versionNumber) = 0)` as `holds(only<Int[0, 3]>(x in ix://example/config-version/P: x.versionNumber) = 0)`, with no `where`; and `holds(count(x in Config::P where x.versionNumber = 0) >= 1)` as `holds(count<T>(x in ix://example/config-version/P where x.versionNumber = 0) >= 1)`, with `T` the FR-003 spelling of the result type the checked `count` node records, whatever its bound. The same unit with the alias renamed to `K` throughout gives byte-equal `atoms`, and so does each unit's checked package selected as `package` (FR-1039) with the source removed. | Test (TC-2601) |
| FR-931-AC-18 | Route-neutral lowering input. Each of FR-931-AC-1's two requests, FR-931-AC-2's three `Low` requests and its past-only clause's default, and FR-931-AC-9's requests without `cross_evaluate` (clause `C`, its `mltl.origin-complete-history/v1` request and the two `dimensions` `["infinite-trace"]` clauses), sent over the unit's checked package selected as `package` `{"file": P, "equality": E}` (FR-1039, `E` its FR-517 handoff's `equality.json`) with the source removed, returns the record the source route returns, byte-equal, with the same exit code (0 or 21). A unit declaring `Low` and a second clause `Low2` of the same body (one `temporal_clause` node, two `temporal_clause_names` rows) gives the record of `Low` with `clause` `Low2` for `{"clause": "Low2"}` on both routes. `{"clause": "Missing"}` and, for a unit that also declares `invariant Inv using v on Config::ConfigVersion { self.versionNumber <= 3 }`, `{"clause": "Inv"}` and, for a unit that also declares FR-940-AC-16's hyper clause `Equal`, `{"clause": "Equal"}` each refuse `missing_declaration`/`missing-name` naming `tl_lowering.clause` and the name, exit 20, on both routes. FR-931-AC-9's lasso request with `cross_evaluate` over `{"file": P, "equality": E}` refuses `invalid-request` at stage `request` with `details` `{"member": "tl_lowering.cross_evaluate", "requires": "directory"}`, exit 20, and over the unit's FR-517 handoff `{"directory": D}` returns the source route's record, `cross_evaluation` included, byte-equal, exit 0. | Test (TC-2601) |
| FR-931-AC-19 | For a `Low` temporal clause whose `over` parameter is `c: Config::ConfigVersion`, a `holds` leaf containing `let c = c.versionNumber in c = 2` is supported. Its printed atom is `holds(let c = c.versionNumber in c = 2)`. Re-parsing that atom resolves `c.versionNumber` in the initializer to the `over` parameter and the bare `c` in the body to the `let` binder; the resulting reads retain those same binding sites. The source and checked-package routes return byte-equal records and atom text. | Test (TC-2601) |
| FR-931-AC-20 | Each of AC-1's `Low` request (formula `G[0,3] p0`, `p0` `holds(c.versionNumber <= 2)`), AC-2's `unsupported` request (`classified` `mltl.closed-trace/v1`, `dimensions` `["direction"]`), AC-8's classification-loss lowering, AC-4's cross-evaluation request (`agree` true, `faults` `[]`) and AC-18's package-route request, written as a result and strictly read by `read_tl_lowering_result`, returns the record form with label `native-tl-lowering-result/1` and a value equal to the one written, and writing it again gives the same canonical bytes. The reader returns the command-error form for AC-3's refusal of `mltl.closed-trace/v2`, refuses a `native-run-result/2` clause-run document, and `read_native_run_result` refuses the label as an unsupported format naming `native-tl-lowering-result/1`. It refuses a record member given as a JSON array (`classification` as `[correspondence, fragment]`), an unknown member, `"formula": null` naming `tl_lowering.formula`, a `null` in place of any other optional member, and a `supported` record with no `formula`. | Test (TC-2601) |

## Dependencies

- FR-757 (lowering and cross-evaluation), FR-527 and FR-045 (classification and
  targets), FR-026 and FR-312 (request decoding, trace members), FR-120
  (behaviour enumeration), FR-329 (exact lasso evaluation), FR-285 (exit
  codes), ADR-011 (TL edges).
- `tl-mltl` FR-031 (the infinite-trace evaluator `mltl.infinite-trace/v1`
  names, with its closed-past-before-origin reading).
- FSpec FR-095 (correspondence contract).
- FR-400 (binder names on the checked read projections), FSpec FR-440 (arm
  binder names and levels in the checked package).
- FR-091 (the type arguments the source writes), FSpec FR-322 (the
  `type_argument` and `result_type` of a checked application, "Population
  value", "Named type arguments").
- FR-1039 (the package route), FR-515 (the temporal subject view), FR-940
  (the reader projection the package route reads), FSpec FR-370 (the temporal
  clause body: profile law and formula argument) and FSpec FR-322 "Temporal
  clause names" (the lowering input on the package route).
