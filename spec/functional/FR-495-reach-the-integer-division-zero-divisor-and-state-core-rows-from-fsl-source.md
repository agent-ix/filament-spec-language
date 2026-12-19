---
id: FR-495
title: "Reach the integer-division, zero-divisor and state-core rows from FSL source"
type: FR
relationships:
  - target: ix://agent-ix/filament-spec-language/US-003
    type: implements
  - target: ix://agent-ix/filament-spec-language/FR-040
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/FR-068
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/FR-091
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/FR-094
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/FR-096
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/FR-100
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/FR-104
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/FR-110
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/FR-335
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/FR-766
    type: references
  - target: ix://agent-ix/filament-specification/FR-044
    type: depends_on
  - target: ix://agent-ix/filament-specification/FR-140
    type: depends_on
  - target: ix://agent-ix/filament-specification/FR-142
    type: depends_on
  - target: ix://agent-ix/filament-specification/FR-147
    type: depends_on
---
# FR-495: Reach the integer-division, zero-divisor and state-core rows from FSL source

## Description

FSpec's scalar vectors (TC-192 integer division, TC-185 decimal, TC-187
quantity) name outcomes that a checked FSL program meets at two different
stages: a refusal the checker issues from source, and a kernel outcome the
evaluator meets only when the checker did not prove the obligation. This
requirement states which FSL source text reaches each row and which
observation each stage gives, so a row is never classified admission-only for
lack of a source route. It owns five things: the range the checker gives an
integer `div`, `rem` or `mod` (QSL-1389), the two observations of a bounded
result domain (QSL-1389), the two observations of a zero divisor (QSL-1393),
the order in which a state-core declaration is refused (QSL-1392), and
the finite-backend negotiation of an integer division over unbounded operands
(QSL-1485).

## Inputs

- A unit whose declarations use `div`, `rem`, `mod`, `/` over decimal,
  rational or quantity operands, or the clause forms `invariant`, `pre` and
  `post`.
- The integer-division law for `div` and `rem`: the law a unit header
  profile selects (FR-670), or an optional caller-supplied owner-admitted
  selection obtained through `admit_integer_division`; its three
  profiles are `Euclidean`, `Floor` and `Truncating`, and a header and a
  caller-supplied selection that disagree are refused (FR-670). `mod` retains its
  independently defined Euclidean semantics and demands no irrelevant
  `div`/`rem` selection.
- A check mode, `CheckMode::Linked` (the default) or `CheckMode::Kernel`
  (FR-068), supplied to the package-level check (`PackageDeclarations::check`).
- For a Kernel evaluation, the function or expression position whose checked
  `Int[lo, hi]` type is the consumer domain.

## Outputs

- Under `CheckMode::Linked`, a checked package or a located check refusal.
- Under `CheckMode::Kernel`, a checked package whose S6a evaluation returns the
  kernel outcome of FSpec FR-147 and FR-140 (a completed value, `Undefined`,
  `Refused` or `Incomplete`).

## Behavior

### Public compile-facade division selection

The existing FSL public compile facade SHALL accept the caller's owner-admitted integer
division selection and carry it unchanged into package declarations, checking
and lowering.

The facade SHALL NOT replace a supplied selection with `None`, select a default
law, or infer a law from operator spelling or operand values.

The selected `div`/`rem` profile and its original owner definition reference
SHALL agree with the emitted operation's law binding.

The existing source-backed checking, emission and CG agreement path SHALL
retain the supplied admitted capability and its exact owner law binding.

When a source-backed operation's definition binding is foreign to or conflicts
with the admitted selection, the native admission boundary SHALL return its
typed mismatch refusal before CG or source-backed execution.

When `div` or `rem` demands a selection that is absent, neither selected by a
unit header profile (FR-670) nor supplied by the caller, the facade SHALL return
the existing typed `MissingSelection` for the `IntegerDivision` role at the
operator.

When definition inputs are unknown, multiple or incompatible, the owner
admission boundary SHALL retain its distinct native refusal.

When a program contains no `div` or `rem`, the facade SHALL NOT require an
integer division selection, including for a `mod`-only program.

This obligation supplies the admitted law to CG and the source-backed
IR-1391 agreement cells through the existing compile facade. A new byte-only
execution surface is outside this scope. Existing CG intake may strict-read
the original emitted checked-package bytes; that is not a requirement for a
new FSL execution entry over bytes alone. Bounded operands and the existing
range/nonzero obligations remain authoritative. Providing a law proves no new
bound and does not authorize a CG-side result-bound workaround.

### Scalar operation behavior

- **Range of an integer division.** The checker SHALL give `a div b`, `a rem b`
  and `a mod b` the smallest interval that contains the result of the operator
  for every pair `(x, y)` with `x` in the range of `a`, `y` in the range of `b`
  and `y` not zero, taking the retained division law for `div` and `rem`
  (FSpec FR-147) and the Euclidean remainder for `mod`. When both ranges are
  singletons the result range is the singleton of the exact result. The
  operator's exposed member alone decides the range (FSpec FR-147: the
  unexposed member is never checked). A result range inside a bounded
  `Int[lo, hi]` position is proved; otherwise the checker SHALL refuse
  `undefined_expression`/`unproved-range` at the operator. The nonzero
  obligation of the divisor is decided first.
- **Type of an integer division node.** The checked node of `a div b`,
  `a rem b` and `a mod b` SHALL have the type `Int[lo, hi]` of that interval
  when the interval is finite, and `Integer` only when it is unbounded, so a
  consumer reads the proved range from the node's type. (An integer `+`, `-`
  or `*` node is typed `Integer`, and its range is read from the operands'
  static ranges; an integer division node carries its range in its type.)
  The type is the same in every position the node occupies: no consumer,
  coercion, argument upcast or call changes it, and an `Integer` position
  admits the `Int[lo, hi]` node unchanged ("Representation of an integer
  division result" below). A remainder is bounded by its divisor alone: for a divisor whose
  range excludes zero and whose largest magnitude is `m`, the Euclidean
  remainder of `mod` (and of `rem` under the Euclidean law) lies within
  `[0, m - 1]`, the truncating `rem` within `[-(m - 1), m - 1]` narrowed by
  the sign of the dividend's range, and the floor `rem` within
  `[-(m - 1), m - 1]` narrowed by the sign of the divisor's range, even when
  the dividend is an unbounded `Integer`. These are bounds, not the type: the
  type is the smallest interval, which is often narrower (`Int[0, 2] mod
  Int[5, 6]` is `Int[0, 2]`, not `Int[0, 5]`). A `div` over an unbounded
  dividend is unbounded. The remainder has this type because the standard
  defines it so (FSpec FR-147-AC-12), and a node typed `Integer` would refuse
  every bounded consumer of a remainder that is in fact bounded.
- **Computing the quotient interval.** A `div` needs no search. For a divisor
  range of one sign the quotient under each law is monotone in the dividend
  and, for a fixed dividend, monotone in the divisor, so its extremes are
  among the four quotients at the corners of the operand ranges. A divisor
  range that contains zero under an exact nonzero guard is split into its
  negative part and its positive part, and the interval is the hull of the two
  corner sets.
- **Computing the remainder interval.** The checker SHALL compute the
  smallest interval of a remainder exactly, and SHALL NOT widen it to one of
  the bounds above because the exact interval is costlier to find. The exact
  lower endpoint has no known closed form: whether a singleton dividend `n`
  has remainder 0 for some divisor in `[2, k]` is whether `n` has a factor no
  larger than `k`, the decision form of integer factorization, for which no
  algorithm polynomial in the bit length of `n` is known. The checker
  therefore computes the interval by the bounded walk below, whose cost is
  charged to the checking work ceiling.
  - *Reduction.* Every remainder reduces to the Euclidean remainder
    `x mod d` of a dividend interval `[A, B]` by a divisor magnitude interval
    `[L, U]`, `1 <= L <= U`. The magnitudes of a divisor range that excludes
    zero are `[min(|lo|, |hi|), max(|lo|, |hi|)]`; those of a range that
    contains zero under an exact nonzero guard are `[1, max(|lo|, |hi|)]`.
    `mod` and the Euclidean `rem` are `x mod d`; the truncating `rem` is
    `x mod d` for `x >= 0` and `-((-x) mod d)` for `x < 0`; the floor `rem` is
    `x mod d` for a positive divisor and `-((-x) mod d)` for a negative one.
    A dividend range spanning zero and a divisor range spanning zero split
    into at most four such sub-problems, and the interval is the hull of
    theirs.
  - *Unbounded operands.* An unbounded dividend has width at least `U`, so
    the first closed form below applies. A magnitude interval with no upper
    end (an unbounded `Integer` divisor under an exact nonzero guard) is cut
    at `M = max(|A|, |B|)`: every magnitude above `M` leaves a nonnegative
    dividend unchanged and maps a negative dividend `x` to `d + x`, which is
    unbounded above. The interval is then unbounded (`Integer`) when the
    sub-problem's dividend range has a negative member, and otherwise the
    hull of `[A, B]` and the interval over `[L, M]`.
  - *Closed forms.* If `B - A + 1 >= U`, every magnitude meets every residue
    and the interval is `[0, U - 1]`. If `0 <= A` and `B < L`, every dividend
    is below every divisor and the interval is `[A, B]`. Each closed form
    charges one work unit.
  - *Run walk.* Otherwise the checker SHALL walk the runs of `[L, U]`. A run
    is a maximal interval `[d1, d2]` of magnitudes on which `floor(A / d)` and
    `floor(B / d)` are both constant, `qa` and `qb`. On a run with `qa = qb`
    the residues at `d` are exactly `[A - qa*d, B - qa*d]`, which are linear
    in `d`, so the run contributes the smaller of `A - qa*d1` and
    `A - qa*d2` as its minimum and the larger of `B - qa*d1` and `B - qa*d2`
    as its maximum. On a run with `qa < qb` the multiple `(qa + 1)*d` lies in
    `[A, B]` for every `d` of the run, so the run contributes the minimum 0
    and the maximum `d2 - 1`. The walk visits the runs from the largest
    magnitude down and stops as soon as the minimum found is 0 and the maximum
    found is `U - 1`, the bounds no run can pass; otherwise it visits every
    run. The interval is the minimum and maximum over the visited runs.
    `floor(n / d)` takes at most `2*ceil(sqrt(|n|)) + 1` distinct values, so
    there are at most `min(U - L + 1, 2*ceil(sqrt(|A|)) + 2*ceil(sqrt(|B|)) + 2)`
    runs.
  - *Cost and limit.* The walk charges one unit of the checking work
    ceiling (`s3.work_units`, NFR-011) per run it visits, before visiting it.
    If a charge would exceed the ceiling, checking SHALL stop with NFR-011's
    stage limit: `stage_limit_exceeded`/`work-budget-exceeded` naming
    `s3.work_units`, its bound and the count the charge would have reached,
    located at the operator, and the package does not check. The checker
    SHALL NOT fall back to a wider interval when the ceiling is reached: a
    node's type is always the smallest interval, so every work ceiling under
    which a package checks gives it the same node types, and a caller who
    reaches the limit raises `s3.work_units` (FR-255) to finish the walk.
- **Representation of an integer division result (QSL-2002).** The checked
  node, the lowered node and the requirement record each carry the result as
  follows, for `div`, `rem` and `mod` alike:
  - *Lowered node.* FR-093's lowering SHALL lower the checked node to one
    `binary` application of `filament.op.integer.div`, `.rem` or `.mod` over
    `[ref(l), ref(r)]` whose `result_type` is the builtin `Integer` node, the
    operation catalog's result type, and SHALL leave the checked node's
    type at its interval. This is the one exception to FR-093's rule that
    `result_type` is the type node of the checked type. The *lowered type*
    of such an application is therefore `Integer`; the lowered type of a
    read of a `let` binder is the lowered type of the binder's bound value;
    the lowered type of an integer-typed control node (an `if`, `let` or
    `case` whose checked type is `Integer` or an `Int[..]` interval) is the
    hull of the lowered types of the leaves it yields (each branch of an
    `if`, the body of a `let`, each arm body of a `case`), where `Integer`
    absorbs every interval; the lowered type of every other node, every
    control node of another type included, is its checked type.
  - *Control nodes.* FR-093's lowering SHALL give an integer-typed control
    node the `result_type` of its lowered type, so `if c then a mod b else 0` in an
    unbounded position lowers to a `filament.op.control.if` whose
    `result_type` is the builtin `Integer` node, as its `mod` leaf's is,
    while its checked type stays the interval hull of its branches. The
    lowered graph then never holds a control node typed narrower than a
    value it can yield, so FSpec FR-322's typing of a control application
    over its branches holds with no exception for this case, and a consumer
    of the control node sees the same `Integer` it would see consuming the
    leaf directly. In a bounded position `check` coerces each leaf (below),
    each leaf then lowers to its narrow, and the hull is the target
    interval again.
  - *Binder bound to a control node.* For `let x = if c then a mod b else 0
    in x` read into `Int[lo, hi]`, the read of `x` has the lowered type of
    the `if`, `Integer`, so FR-093's lowering SHALL wrap that read in exactly
    one `filament.op.numeric.narrow` to the target, with the range
    obligation of the `Coerce` below discharged against the read's checked
    interval. As for a direct binder read, that narrow is no claim (FR-062),
    and the `mod` application's record has no direct narrow.
  - *Bounded position.* A bounded position is one that `check` coerces into
    an `Int[lo, hi]` type: a function result, an argument of an `Int[..]`
    parameter, or any other `Coerce` site. `check` passes an expected type
    through an `if` to each branch, through a `let` to its body and through
    a `case` to each arm body, so the coerced node is the leaf the expected
    type reaches: the application itself for `a mod b` or
    `if c then a mod b else 0`, and the binder read `r` for
    `let r = a mod b in r`. `check` SHALL wrap that leaf in a `Coerce` to
    the target interval, and FR-093's lowering SHALL lower that `Coerce` to
    exactly one `filament.op.numeric.narrow` over the leaf's lowered node
    whenever the leaf's lowered type is `Integer`, even when the leaf's
    checked interval lies inside the target. A narrow over a binder read is
    no claim (FR-062), so the application's record then has no direct
    narrow.
  - *Range obligation of that `Coerce`.* Under `CheckMode::Linked`, `check`
    SHALL discharge the `Coerce`'s range obligation when the leaf's checked
    interval lies within the target, and otherwise SHALL refuse
    `undefined_expression`/`unproved-range` at the leaf (at the operator for
    a `Coerce` directly over the application). Under `CheckMode::Kernel`
    `check` SHALL record no range obligation for it (the Kernel bullet
    below), SHALL still build the `Coerce` and its narrow, and S6a meets an
    out-of-domain value as FSpec FR-147 states.
  - *Every other position.* Every position `check` does not coerce into
    `Int[..]` (an `Integer` result or parameter, an operand of an ordering,
    equality or arithmetic operator, a `let` binding's value, and a binder
    read consumed at `Integer`) is an unbounded position. There `check`
    SHALL add no `Coerce` and FR-093's lowering SHALL add no node: the
    consumer references the lowered application, or the binder read.
  - *Requirement record.* `check` SHALL record the application's
    `value-validity` record (FR-062) with, as its result bound, the target
    of the narrow that directly wraps the application, with that narrow's
    `type_argument` type node and the narrow's `expression` occurrence as
    its conversion context; with no such narrow, the application's interval
    (its checked type), with the FR-092 type node of that interval and no
    conversion context. The checked graph SHALL hold that type node. The
    record's `ValueType` and type node SHALL name the same type, and the
    request writer (FR-404) and the replay executor (FR-098) SHALL read
    that one bound.
- **The same obligations for `div`, `rem` and `mod`.** The nonzero
  obligation and the result interval apply equally to `div`, `rem` and `mod`
  under every selected law; `mod` is not exempt because it needs no law.
- **Bounded result domain, two observations.** FSpec FR-044 states that an
  expression its check admitted has its result membership proved, so a bounded
  consumer's out-of-domain refusal of FSpec FR-147 is met only by an expression
  that did not pass that check. FSL gives each such row two observations:
  - Under `CheckMode::Linked` the observation is the check refusal of the
    previous bullet, located at the operator, with no evaluation.
  - Under `CheckMode::Kernel` the checker SHALL record no range or nonzero
    obligation for `div`, `rem` and `mod`, as it records none for `sum`
    (FR-100, FR-096-AC-14), and S6a evaluation SHALL return FSpec FR-147's
    outcome for the operands and the consumer domain with caller-provided
    value and storage bounds. The consumer domain is the checked result type
    of the evaluated function. The evaluation entries (`call`, `evaluate`,
    `evaluate_closed_with_frame`) take no result-domain parameter.
  - A kernel `DivisionOutOfDomain` and `ModuloOutOfDomain` render as FR-096
    states: `division_out_of_domain` with `quotient-outside-domain` or
    `remainder-outside-domain`, `modulo_out_of_domain`/`outside-domain`, each
    with `expected` the consumer domain and no member exposed.
- **Zero divisor, two observations.** A division carries a nonzero obligation
  (FR-104 "Definedness facts", FR-091), so a zero divisor is not met at
  S6a under `CheckMode::Linked`. For an integer `div`, `rem` or `mod`, a
  decimal or rational `/`, a quantity `/` and a quantity `^` with a negative
  exponent, whose base is its divisor (FR-093 "Integer power"):
  - Under `CheckMode::Linked`, an integer `div`, `rem` or `mod`, or a rational
    `/`, whose divisor is a zero literal or has a range containing zero with
    no exact nonzero guard (FSpec FR-044-AC-7), refuses
    `undefined_expression`/`unproved-nonzero` at the operator before
    evaluation. A divisor whose range excludes zero, is a nonzero literal, or
    is proved nonzero by an exact guard discharges that obligation.
  - A decimal `/` follows FR-104 "Definedness facts" and FR-093 "Decimal
    constructors": only a nonzero `decimal(c, s)` literal discharges the
    obligation. A zero literal or any other divisor refuses
    `undefined_expression`/`unproved-nonzero` at the division, even when a
    declared range or exact nonzero guard excludes zero.
  - A quantity `/` and a quantity `^` with a negative exponent follow FR-093
    "Quantity literals" and "Integer power": only a nonzero quantity literal
    (or its direct unary-negation chain) discharges the obligation; a guard
    does not. Otherwise they refuse `undefined_expression`/`unproved-nonzero`
    at the operation.
  - Under `CheckMode::Kernel` a zero divisor evaluates to the kernel
    `Undefined::DivisionByZero`, spelled `division-by-zero` (FR-100), at the
    operation, with no value and no loss record.
- **What `CheckMode::Kernel` leaves unrecorded, and what it keeps.** `Kernel`
  drops the unproved definedness obligations of a function body (range, nonzero, presence, rational-range and nonempty-reduction), so the
  evaluator meets them as kernel outcomes. It SHALL NOT change what else the
  check refuses. Four boundaries follow (QSL-1963):
  - The presence obligation of `value(e)` (FR-104 "Definedness facts") is one
    of the obligations `Kernel` drops: a function body whose `value(x)` has no
    proved `present(x)` SHALL refuse `undefined_expression`/`unproved-presence`
    under `Linked` and SHALL check under `Kernel`, where the evaluator meets
    the absent value.
  - `Kernel` selects how a function body is checked, wherever that body is
    evaluated: a function body that the model-check, protocol, probability
    or hybrid paths call under a world built with `CheckMode::Kernel` is
    checked and evaluated under `Kernel`, as a body that S6a calls directly
    is (FR-952). Every declared clause (state, temporal, hyper and value
    clauses, and a declared `vc`) stays under `Linked`. A state clause a package
    declares (`invariant`, `pre`, `post`; FR-104), checked through
    `PackageDeclarations::check`, SHALL refuse its unproved obligation under
    `Kernel` as under `Linked`, so `Kernel` never admits a declared clause
    whose obligation `Linked` refuses. `CheckedGraph::check_clause_expression`
    is a different entry that takes its own `CheckMode` and does drop
    obligations under `Kernel`; this boundary does not govern it.
    A `count<N>` result range in such a clause is one of these obligations:
    it refuses at check under both modes, and only a `count` outside a
    declared state clause reaches FR-766's kernel run-time refusal.
  - A termination measure is not a definedness obligation of the body. The
    `decreases(..)` expression and the recursion's missing-measure and
    unproved-decrease refusals (FSpec FR-146, FR-091-AC-30) SHALL be checked
    as under `Linked` in both modes, including an unproved obligation inside
    the measure expression.
  - A malformed structure is a fault in what was supplied, not an obligation
    the evaluator could meet. The definedness walk of an already-checked body
    SHALL refuse a rational operation whose operand is not of `Rational`
    type, and `PackageDeclarations::check` SHALL refuse a dispatch declaration
    whose table, operation or candidate function index or signature is
    invalid, under `Kernel` exactly as under `Linked`. The typer builds a
    rational operation only from `Rational` operands, so no FSL source or
    package declaration produces the first fault, and no source text produces
    the second.
- **Declaration form before expression form.** Under a header profile that
  names only `filament.state.core/v1`, S3 SHALL refuse each declaration whose form
  the layer does not admit (the layer admits `invariant`, `pre` and `post`;
  FSpec `state-core.md`) as `unsupported_construct`/`declaration-form` at the
  declaration, naming the layer, and SHALL NOT classify any expression of that
  declaration (FR-110 "Layer selection"). A `function` declaration is therefore
  refused as a declaration, and the operators in its body receive no
  `expression-form` refusal. This order is intended. An integer `div`, `rem`
  or `mod` in an admitted clause form refuses `unsupported_construct`/
  `expression-form` at the operator, naming the layer, including in a dead
  branch (FR-091-AC-39). The state-only subcases of FSpec TC-192 DIV-17 and
  DIV-18 are written as clause bodies; their complete-facet subcases are
  written as function bodies under `filament.value.complete/v1`, except AC-6's,
  which stays a clause body under both profiles.
- **SMT verdict row (FSpec TC-192 DIV-14).** The provider and route are the
  ones FSpec FR-349 and TC-266 already state: the SMT backend (cvc5, with Z3 as
  a cross-check whose absence is a warned outcome, FR-349-AC-6) registered
  under the AD-010 provider contract, an FR-147 mathematical-integer obligation
  carried as a value-validity item (FSpec FR-484), and the verdicts `proved`
  and `refuted`, a `refuted` result carrying a counterexample that replays
  through the FSL complete-V1 executor (FSpec FR-197, FR-098). The row is not
  an FSL evaluation and is not admission-only: until a cvc5 provider is in a
  consumer's lock the row is pending with that missing provider as its owner
  work, and no synthetic verdict counts. FSL adds no verdict route of its own.
  A provider registered through FR-281's external provider arm owns its verdict, and FSL settles `refuted`
  only after the counterexample replays to the violation at the original
  integers, so a provider's `refuted` is never assumed. A test double
  provider exercises that arm and does not make the DIV-14 row `proved` or
  `refuted`: only the registered cvc5 provider does.

- **Finite-backend negotiation (FSpec FR-147-AC-3).** An integer `div`,
  `rem` or `mod` application is a `value-validity` claim site (FR-062), and
  its requirement record's extent is computed from the checked operand types,
  never narrowed. When an operand's domain is a mathematical `Integer`, the
  derived domain is not complete, so a finite (bounded-mode) backend has no
  complete operand, intermediate and result bound to work in. The request
  writer SHALL write the item with its `Unbounded` extent over those roots and
  `finite_bound_available` true, as FR-335 states for any boundable integer
  root. A `requires-bound` disposition SHALL settle it `requires-bound` with
  no harness emitted and no S6a evaluation, and FSL SHALL NOT narrow the
  `Integer` operands to any `Int[..]`. The disposition is the same whether or
  not an SMT backend is in the lock, so the SMT verdict row above leaves it
  unchanged (FSpec FR-147-AC-8's second clause).
- **FSpec FR-147 trace.** FR-495-AC-5 is FSpec FR-147-AC-7 and AC-8 through
  FSL, and FR-495-AC-7 is FSpec FR-147-AC-3 and AC-8's unchanged-disposition
  clause. A test that asserts one of these ACs also carries the FSpec AC's
  trace tag.

## Acceptance Criteria

| ID | Criteria | Verification |
|----|----------|--------------|
| FR-495-AC-1 | Under `filament.value.complete/v1` and each of the three division definitions, `function s1 using v(a: Int[10, 10], b: Int[3, 3]): Int[3, 3] pure { a div b }`, `function s2 using v(a: Int[10, 10], b: Int[7, 7]): Int[3, 3] pure { a rem b }` and `function s3 using v(a: Int[-7, -7], b: Int[3, 3]): Int[2, 2] pure { a mod b }` check, as does `function s4 using v(y: Int[1, 10]): Int[1, 10] pure { 10 div y }` (FSpec TC-192 DIV-15 and DIV-16: the quotient range is `[1, 10]`) and `function s5 using v(x: Int[-10, 5]): Int[-10, 5] pure { x rem (-1) }` (the remainder range is `[0, 0]`, although the quotient of `-10` would be `10`, outside the domain). `function s6 using v(a: Int[10, 10], b: Int[5, 5]): Int[1, 10] pure { a rem b }` refuses `undefined_expression`/`unproved-range` at the `rem` (DIV-15's `10 rem 5`, remainder `0`); `function s7 using v(a: Int[-9223372036854775808, -9223372036854775808], b: Int[-1, -1]): Int[-9223372036854775808, 9223372036854775807] pure { a div b }` refuses `unproved-range` at the `div` (DIV-05, DIV-06), while the same function with `b: Int[1, 1]` and `a` at either signed-64 endpoint checks; `function s8 using v(a: Int[-7, -7]): Int[0, 1] pure { a mod 3 }` refuses `unproved-range` (DIV-12: the Euclidean remainder `2`). `function s9 using v(a: Int[1, 10], b: Int[-2, 2]): Int[-10, 10] pure { a div b }` refuses `undefined_expression`/`unproved-nonzero` at the `div`, not `unproved-range`. | Test (TC-1284) |
| FR-495-AC-2 | Under `CheckMode::Kernel`, under each of the three division definitions and for the checked result type shown as the consumer domain, S6a evaluation of `(-9223372036854775808) div (-1)` over `Int[-9223372036854775808, 9223372036854775807]` returns `refused { code: division_out_of_domain, cause: quotient-outside-domain }` with `expected` that domain and no quotient, while `(-9223372036854775808) rem (-1)` completes with `0` (DIV-05); `MIN div 1` and `MAX div 1` complete and `MIN div -1` is refused as above (DIV-06); `(-7) mod 3` over `Int[0, 1]` returns `refused { code: modulo_out_of_domain, cause: outside-domain }` with no result value, and a caller bound that cannot retain the result returns the common stop record at `integer-modulus.domain` (DIV-12); over `Int[1, 10]`, `10 div 3` returns `3`, `10 rem 7` returns `3` and `10 rem 5` returns `refused { code: division_out_of_domain, cause: remainder-outside-domain }` after `integer-division.domain` (DIV-15); `10 div y` at `y = 5` over `Int[1, 10]` returns `2` and `x rem (-1)` at `x = -10` over `Int[-10, 5]` returns `0` (DIV-16). No refusal exposes a quotient or remainder. | Test (TC-1284) |
| FR-495-AC-3 | `function d1 using v(a: Int[0, 9], b: Int[0, 9]): Int[0, 9] pure { a div b }`, the same with `rem` and `mod`, `function d2 using v(a: P, b: P): P pure { a / b }` with `type P = Decimal[-1000, 1000; 0, 2; nearest-even];`, `function d3 using v(): Boolean pure { 1 cm / 0 cm = 1 cm / 0 cm }` (with TC-187's units) and `function d4 using v(): P pure { decimal(1, 0) / decimal(0, 3) }` each refuse `undefined_expression`/`unproved-nonzero` at the operator under `CheckMode::Linked`; `function d5 using v(a: Int[0, 9], b: Int[1, 9]): Int[0, 9] pure { a div b }` and `if b != 0 then a div b else 0` over `b: Int[0, 9]` check (the guard is an exact nonzero guard; the second function's result range is inside `Int[0, 9]`). Under `CheckMode::Kernel`, the same bodies evaluate at a zero divisor to `Undefined::DivisionByZero` (`division-by-zero`): `decimal(1, 0)` divided by `decimal(0, 3)` into `Decimal[-1000, 1000; 0, 2; nearest-even]` is undefined with no decimal value or loss record (TC-185 D06), and D15's bounded case is undefined after `decimal.operands` when its inputs are defined; if a caller bound stops that evaluation, the result is the common stop record at `decimal.operands` with no value. `7 div 0` and `7 mod 0` follow TC-192 DIV-01 and DIV-11, and `1 cm / 0 cm` follows TC-187 U27. | Test (TC-1284) |
| FR-495-AC-4 | Under a header profile `filament.state.core/v1` alone, `function f using v(a: Int[0, 9]): Int[0, 9] pure { a div 3 }` refuses `unsupported_construct`/`declaration-form` at the function declaration, naming `filament.state.core/v1`, and no `expression-form` refusal is made for its `div`; the same unit with `rem` and with `mod`, and a function whose only operator is the dead branch of `if true then 1 else (7 div 3)`, each refuse once, as a declaration. The same operators in the body of `invariant`, `pre` and `post` clauses over a model object type (FR-361-AC-5's unit) each refuse `unsupported_construct`/`expression-form` at the operator, naming `filament.state.core/v1`: `1 + 7 div 3 * 2 = 0`, `7 rem 3 = 0` and `-7 mod 3 = 0` (FSpec TC-192 DIV-17, state-only), and `(if true then 1 else (7 div 3)) = 0`, `(if true then 1 else (7 rem 3)) = 0` and `(if true then 1 else (7 mod 3)) = 0` (DIV-18, dead branch), the operator located at its own span. Under `filament.value.complete/v1` the same function bodies check and evaluate. | Test (TC-1284) |
| FR-495-AC-5 | With a cvc5 provider registered, FSpec TC-192 DIV-14's holding obligation settles `proved` and its violated obligation settles `refuted` through the FR-349 route, and the `refuted` counterexample replays through the FSL complete-V1 executor to the violation (FR-098); a lock with no provider reports DIV-14 pending on the provider and never `proved` or `refuted`; Z3 absent leaves cvc5's verdict settled with the absent-cross-check warning. | Test (TC-1284) |
| FR-495-AC-6 | Under a header profile `filament.state.core/v1` alone, an `invariant`, `pre` or `post` clause body over a model object type that states `7 / 3 = rational(7, 3)` refuses `ill_typed`/`type-mismatch` at the `/` operator, because the integer operands are never implicitly converted to a rational (FSpec FR-044 and TC-192 DIV-18: no ambient integer-to-rational conversion), and the same body refuses the same way when no rational type is expected; under `filament.value.complete/v1` the same body checks with the rational type expected (result 7/3) and refuses `ill_typed`/`type-mismatch` when no rational type is expected. This is the state-only subcase of FSpec TC-192 DIV-18's slash row. | Test (TC-1284) |
| FR-495-AC-7 | Finite-backend negotiation (QSL-1485; FSpec FR-147-AC-3, AC-8). Under `filament.value.complete/v1` and each of the three division definitions, `function q using v(a: Integer, b: Integer): Integer pure { if b != 0 then a div b else 0 }` checks, and its `div` application has one `value-validity` requirement record whose extent is `Unbounded` over the parameter nodes of `a` and `b` (domain kind integer); the same with `rem` and with `mod`. First, in a locked run with a cvc5 provider registered beside a test descriptor advertising (`value-validity`, `bounded`) whose disposition for the item is `requires-bound`, the bounded descriptor's item is written with `finite_bound_available` true and settles `requires-bound`, no harness is emitted for it, S6a evaluates nothing, and the request names `a` and `b` as `Integer`, not as any `Int[..]`. Then, in a locked run with the bounded descriptor alone and no SMT provider registered, each item settles the same `requires-bound` disposition with the same request. | Test (TC-1284) |
| FR-495-AC-8 | Through the existing public `fsl-replay` compile facade, compile genuine bounded-operand `div` and `rem` functions with each owner-admitted Euclidean, Floor and Truncating selection. The supplied capability, checked nodes and emitted `operation.laws` retain that exact owner law into CG; the existing source-backed FSL/CG agreement path matches FSpec TC-192 at positive and negative operands, including negative-divisor controls that distinguish the laws. This obligation supplies the admitted law to CG/source-backed IR-1391 agreement; a new byte-only execution surface is outside this scope. Missing demanded selection returns typed `MissingSelection(IntegerDivision)` at the operator; unknown, foreign or conflicting definition bindings retain native typed refusals before execution. A non-division and a `mod`-only control compile without a division selection. No test assigns a private declarations field, invents a law string or substitutes CG behavior for the public-facade selection. | Test |
| FR-495-AC-9 | Complete-facet subcases of FSpec TC-192 DIV-18's slash row, written as function bodies under `filament.value.complete/v1` (the state-only subcases are AC-6's clause bodies, which stay clause bodies under both profiles). `function sl1 using v(): Rational[0, 7; 1, 3] pure { 7 / 3 }` checks, the integer operands promoted to `7/1` and `3/1` by FSpec FR-149, and evaluates to `7/3` after the nonzero and domain checks; `function sl2 using v(): Boolean pure { 7 / 3 = 7 / 3 }` has no expected rational type and refuses `ill_typed`/`type-mismatch` at the first `/`; neither body is read as `div`. Under `filament.state.core/v1` a `function` carrying either body is refused as a declaration first (AC-4), so the slash refusal code of the state-only subcase is only AC-6's clause form. | Test (TC-1284) |
| FR-495-AC-10 | `function p using v(x: Option<Integer>): Integer pure { value(x) }` refuses `undefined_expression`/`unproved-presence` at the `value` under `CheckMode::Linked` and checks under `CheckMode::Kernel`, which records no presence obligation; `function g using v(x: Option<Integer>): Integer pure { if present(x) then value(x) else 0 }` checks under both modes. | Test (TC-1419) |
| FR-495-AC-11 | Over the ConfigVersion package (FR-103-AC-1), checked through `PackageDeclarations::check` (not `CheckedGraph::check_clause_expression`), `invariant NoGuard using v on Config::ConfigVersion at current { deref(value(self.parent)).versionNumber < self.versionNumber }` refuses `undefined_expression`/`unproved-presence` at the `value` under `CheckMode::Linked` and under `CheckMode::Kernel`, one refusal each; the guarded `present(self.parent) implies deref(value(self.parent)).versionNumber < self.versionNumber` (FR-104-AC-1's `ParentOrder`) checks under both. | Test (TC-1419) |
| FR-495-AC-12 | `function w using v(x: Option<Integer>): Int[0, 9] pure decreases(value(x)) { 0 }` refuses `undefined_expression`/`unproved-presence` under `CheckMode::Linked` and under `CheckMode::Kernel`. `function f using v(x: Int[0, 9]): Int[0, 9] pure { f(x) }` refuses `undefined_expression`/`unproved-decrease` with the `missing-measure` obligation at the call `f(x)`, the root of the body, under both modes. `function f using v(x: Int[0, 9]): Int[0, 9] pure { f(x) + 1 }` refuses `unproved-range` at the `+` under `Linked`, as its only refusal, and under `Kernel`, which records no range obligation, refuses `unproved-decrease`/`missing-measure` at the call `f(x)`, path `[0]`, the first operand of the `+`, as its only refusal. | Test (TC-1419) |
| FR-495-AC-13 | Under `CheckMode::Kernel` and under `CheckMode::Linked`, the definedness walk of an already-checked body holding a rational operation (`Rational` or `RationalNegate`) whose operand node has type `Integer` refuses `undefined_expression`/`unproved-range` at that operation. Through `PackageDeclarations::check` under each mode, a package whose dispatch operation names a dispatch table index equal to the table count, and one whose dispatch table names a candidate function index equal to the function count, each refuse `invalid_package`/`invalid-value`. Each outcome is the same refusal under both modes; `Kernel` leaves none of the three to the evaluator. The dispatch refusals are made before any body walk, so today they cannot differ by mode; the criterion guards that they stay independent of the mode. | Test (TC-1420) |
| FR-495-AC-14 | `function r using v(a: Rational[0, 1; 1, 2], b: Rational[0, 1; 1, 2]): Rational[0, 1; 1, 2] pure { a + b }` refuses `undefined_expression`/`unproved-range` at the `+` under `CheckMode::Linked`, as its only refusal (the declared domain bounds the reduced numerator to `[0, 1]` and the denominator to `[1, 2]`; the checker adds the two operand domains and gets numerator `[0, 4]` and denominator `[1, 4]`, which the declared domain does not contain; the refusal is the rational-range obligation), and checks under `CheckMode::Kernel`, which records no rational-range obligation, so the evaluator meets the out-of-domain result. | Test (TC-1421) |
| FR-495-AC-15 | `function q using v(a: Rational[0, 1; 1, 2], b: Rational[0, 1; 1, 2]): Rational[0, 100; 1, 100] pure { a / b }` refuses `undefined_expression`/`unproved-nonzero` at the `/` under `CheckMode::Linked`, as its only refusal (the divisor's range contains zero with no exact nonzero guard), and checks under `CheckMode::Kernel`, which records no nonzero obligation for a rational `/`, so a zero divisor is met by the evaluator as `Undefined::DivisionByZero` ("Zero divisor, two observations"). | Test (TC-1421) |
| FR-495-AC-16 | With `type S = Int[0, 3];`, `function m using v(q: Sequence<S>[0, 2]): S pure { reduce<S>(acc, x in q: acc) }` (a `reduce` with no identity over a source that may be empty) refuses `undefined_expression`/`unproved-range` at the `reduce` under `CheckMode::Linked`, as its only refusal (the nonempty-reduction obligation, `size(q) >= 1` unproved), and checks under `CheckMode::Kernel`, which records no nonempty-reduction obligation, so the evaluator meets the empty source; the same function with `q: Sequence<S>[1, 2]` proves `size(q) >= 1` and checks under both modes. | Test (TC-1421) |
| FR-495-AC-17 | Under `CheckMode::Linked`, from source with no law header: `function m0 using v(a: Int[0, 100], b: Int[0, 12]): Int[0, 11] pure { a mod b }` refuses `undefined_expression`/`unproved-nonzero` at the `mod`, as its only refusal; `function m1 using v(a: Int[0, 100], b: Int[1, 12]): Int[0, 11] pure { a mod b }` checks and the checked `mod` node has type `Int[0, 11]`; `function m2 using v(a: Integer, b: Int[1, 12]): Int[0, 11] pure { a mod b }` checks (the remainder is bounded by the divisor alone); `function m3 using v(a: Int[0, 100], b: Int[1, 12]): Int[0, 10] pure { a mod b }` refuses `unproved-range` at the `mod`. Under `CheckMode::Kernel`, `m0` checks and calling it with `b = 0` returns `Undefined::DivisionByZero` (`division-by-zero`) located at the `mod`. | Test (TC-1783) |
| FR-495-AC-18 | Under `CheckMode::Linked` and a law header for each of the three laws (FR-670): `function r1 using v(a: Int[-100, 100], b: Int[1, 12]): Int[-11, 11] pure { a rem b }` checks, its `rem` node typed `Int[0, 11]` under Euclidean and floor and `Int[-11, 11]` under truncating; the same with result `Int[0, 11]` checks under Euclidean and floor and refuses `unproved-range` at the `rem` under truncating; `function q1 using v(a: Int[0, 100], b: Int[1, 12]): Int[0, 100] pure { a div b }` checks with its `div` node typed `Int[0, 100]`; and `q1` and `r1` with `b: Int[0, 12]` each refuse `undefined_expression`/`unproved-nonzero` at the operator, as their only refusal. | Test (TC-1783) |
| FR-495-AC-19 | Under `CheckMode::Linked`, each remainder below checks into its stated exact interval and refuses `undefined_expression`/`unproved-range` at the operator, as its only refusal, into the interval with its lower endpoint raised by one and into the interval with its upper endpoint lowered by one: `a mod b` with `a: Int[0, 2]`, `b: Int[5, 6]` into `Int[0, 2]` (dividends below every divisor); `a: Int[91, 91]`, `b: Int[2, 12]` into `Int[0, 7]` (`91 = 7 * 13`, `91 mod 12 = 7`); `a: Int[97, 97]`, `b: Int[2, 12]` into `Int[1, 9]` (97 is prime, `97 mod 11 = 9`); `a: Int[-7, -7]`, `b: Int[3, 5]` into `Int[1, 3]`; under a truncating law header `a rem b` with `a: Int[-7, -7]`, `b: Int[3, 5]` into `Int[-3, -1]`; under a floor law header `a rem b` with `a: Int[7, 7]`, `b: Int[-5, -3]` into `Int[-3, -1]`. With `b: Integer`, `if b != 0 then a mod b else 0` over `a: Int[0, 9]` checks into `Int[0, 9]`, and over `a: Int[-1, 9]` refuses `unproved-range` into `Int[0, 1000]` (the remainder of a negative dividend by an unbounded divisor is unbounded). | Test (TC-2210) |
| FR-495-AC-20 | Under `CheckMode::Linked` and `CheckingLimits::default()`, `function big using v(a: Int[1000000007, 1000000007], b: Int[2, 1000000006]): Int[1, 500000003] pure { a mod b }` checks and the same function into `Int[2, 500000003]` refuses `unproved-range` at the `mod` (1000000007 is prime, so the walk visits every run and the minimum is 1, at `b = 1000000006`). With the work ceiling set to 10000 (`with_work_budget(10000)`), `big` refuses `stage_limit_exceeded` with the `WorkBudget` kind and bound 10000 at the `mod`, as its only refusal, never `unproved-range`, and no checked graph is returned. | Test (TC-2211) |
| FR-495-AC-21 | Under `CheckMode::Linked`, each function below checks; its checked division node has the stated type and its lowered `filament.op.integer.mod`, `.div` or `.rem` application has the builtin `Integer` node as `result_type`. **`mod` unit** (no law header), over `a: Int[0, 100]`, `b: Int[1, 12]` unless stated, with `function acc using v(r: Int[0, 20]): Boolean pure { true }` and `function accw using v(r: Integer): Boolean pure { true }`; each `mod` node has type `Int[0, 11]` unless stated. Narrow directly over the application: `equal` (`: Int[0, 11] { a mod b }`), `wider` (`: Int[0, 20] { a mod b }`), `arg` (`: Boolean { acc(a mod b) }`) and `ifb` (`function ifb using v(a: Int[0, 9], c: Integer): Int[0, 9] pure { if c != 0 then a mod c else 0 }`, FR-495-AC-19's guarded case, its `mod` node `Int[0, 9]`) each have exactly one `numeric.narrow` directly over the application, and the `mod` record's result bound is `Int[0, 11]`, `Int[0, 20]`, `Int[0, 20]` and `Int[0, 9]`, with that narrow's `type_argument` node as type node and that narrow's `expression` occurrence as conversion context; `ifb`'s record has the guard `c != 0` true. Narrow over a binder read: `letb` (`: Int[0, 20] { let r = a mod b in r }`) has no narrow over the application and exactly one `numeric.narrow` over the read of `r`, which holds no record; the `mod` record's bound is `Int[0, 11]` with the checked graph's `Int[0, 11]` type node and no conversion context. No narrow: `integer` (`: Integer { a mod b }`), `argw` (`: Boolean { accw(a mod b) }`), `cmp` (`: Boolean { a mod b >= 0 }`), `bound` (`: Integer { let r = a mod b in r }`), `derived` (`: Integer { (a mod b) + 1 }`) and `derivedb` (`: Int[1, 12] { (a mod b) + 1 }`) each have no narrow over the application or over a read of it, and the `mod` record's bound is `Int[0, 11]` with the graph's `Int[0, 11]` type node and no conversion context; `derived`'s `+` record is `Integer` with no context and `derivedb`'s is `Int[1, 12]` with its narrow's occurrence. **`div` and `rem` unit**, under the Euclidean law header (`filament.value.integer-division.euclidean/v1`, FR-670), over `a: Int[-100, 100]`, `b: Int[1, 12]`: `qb` (`: Int[-100, 100] { a div b }`) and `rb` (`: Int[-11, 11] { a rem b }`) each have exactly one narrow directly over the application, the `div` node typed `Int[-100, 100]` and the `rem` node `Int[0, 11]`, and records bound `Int[-100, 100]` and `Int[-11, 11]` with the narrow's type node and occurrence; `qi` (`: Integer { a div b }`) and `ri` (`: Integer { a rem b }`) have no narrow, the same node types, and records bound `Int[-100, 100]` and `Int[0, 11]` with the graph's type node of that interval and no context. In both units every record's bound `ValueType` and type node name the same type (FR-062-AC-16), and `fsl-route`'s request item for each record carries the record's type node and conversion context. | Test (TC-2270) |
| FR-495-AC-22 | Over each unit of AC-21, for each function that holds an integer division, the call `run_with_replay_context` runs that function under `CallerLimits::default()` with `a = 100` and `b = 12` (`ifb`: `a = 9`, `c = 4`), and `PluginReplayContext::request` for the division record's member with the same assignment and the plugin `acme` builds a request whose `occurrence_key` is the member's and whose result bound node and conversion context are the record's. `replay` of it under the `CallerLimits`' `replay` limits settles `inconclusive` with cause `Verdicts`, proved category `violation` and replayed category `success`, and evaluated value `true` (FR-098 "Application claim: the observation", FR-404-AC-2): the observed value (`100 mod 12` is `4`, `9 mod 4` is `1`, `100 div 12` is `8`, `100 rem 12` is `4`) lies inside the record's result bound, which the executor reads from the record. No replay settles `NoValue`. The item settles `inconclusive` with cause `replay-parity`, naming `acme`. | Test (TC-2270) |
| FR-495-AC-23 | Under `CheckMode::Linked` with no law header, `function ifi using v(a: Integer, b: Int[1, 12], c: Boolean): Integer pure { if c then a mod b else 0 }` lowers its `if` to a `filament.op.control.if` whose `result_type` is the builtin `Integer` node, the `result_type` of its `mod` application, while the checked `if` node has type `Int[0, 11]`; `function ifb using v(a: Integer, b: Int[1, 12], c: Boolean): Int[0, 11] pure { if c then a mod b else 0 }` lowers its `if` with `result_type` the `Int[0, 11]` node and one narrow directly over the `mod` application; `function letif using v(a: Integer, b: Int[1, 12], c: Boolean): Int[0, 11] pure { let x = if c then a mod b else 0 in x }` lowers exactly one narrow, over the read of `x`, to `Int[0, 11]`, its range obligation discharged, and the `mod` record has no direct narrow and its interval `Int[0, 11]` as its bound; the same body with result `Int[0, 5]` refuses `undefined_expression`/`unproved-range` at the read of `x`. | Test (TC-2298) |
| FR-495-AC-24 | Under `CheckMode::Linked`, an equality over an integer division application emits and the independent reader admits it, the equality decision's source type for that operand being the node type the application itself lowers at (the builtin `Integer` node), never the division's checked interval: `n mod 2 = 0`, `0 = n mod 2` and `n mod 2 != 1` over the selected model's `versionNumber`, `n mod 2 = 0` over `n: Int[0, 100]`, `n mod a = 0` over `n: Integer`, `a: Int[1, 3]`, `n mod a = 1` over `n: Int[0, 100]`, `a: Int[1, 3]`, and under the Euclidean law header `n div a = 0` and `n rem a = 0` over `n: Int[0, 100]`, `a: Int[1, 3]`. | Test (TC-2873) |
| FR-495-AC-25 | Under `CheckMode::Linked`, an `if` whose branches are integer arithmetic emits and the independent reader admits it, and its checked hull interval is not a node of the emitted package when the `if` lowers at `Integer` (a control node names no interval node that no edge or occurrence places): `(if amount < 1000 then amount else amount + 1000) >= 0` over `amount: Int[0, 999]` (no `bounded_domain` with maximum 1999), `(if amount < 1000 then amount else amount + 1) >= 0` over `amount: Int[0, 1000]` (none with maximum 1001), and the same two conditions over the selected model's `versionNumber` as invariants (none with maximum 2000 and 1001). | Test (TC-2874) |
| FR-495-AC-26 | Under `CheckMode::Linked`, an equality between two integer division results of different proved ranges checks, emits and is admitted by the independent reader, its equality decision's two `Source` witnesses both carrying the builtin `Integer` node (each operand's lowered node type, as FR-495-AC-24 states for one division operand), never the two checked intervals `[0, 2]` and `[0, 1]`: `n mod 3 = n mod 2` and `n mod 3 != n mod 2` over `n: Int[0, 100]`, and `n mod a = n mod 2` over `n: Int[0, 100]`, `a: Int[1, 3]`. Evaluated at `n = 4` the first is false and the second true. | Test (TC-2873) |
| FR-495-AC-27 | Under `CheckMode::Linked` and `CheckMode::Kernel`, a Rational arithmetic operand takes its peer's domain as a hint only when it is a literal (`rational(n, d)`); a non-literal operand keeps the domain it is checked at, so the typing of a nested expression does not depend on its parenthesisation. Over `a: Rational[-20, 20; 1, 9]` and `c: Rational[-20, 20; 1, 9]` and a result type that contains every result, `a + (a + c)`, `a * (a + c)`, `a + (a * c)`, `(a + a) + c` and `(a + c) * a` all check, the nested operand `a + c` never being narrowed to `a`'s domain, and `a + rational(1, 2)` still checks with the literal typed at `a`'s domain. | Test (TC-3214) |


## Dependencies

- FSpec FR-147 and TC-192 own the division laws and value outcomes; FR-286
  owns the common bounded-execution stop record, and FR-255 owns the caller
  value and storage bounds. This requirement owns the division rows; FSpec
  FR-140 and TC-185 own the decimal D rows; FSpec FR-142 and TC-187 own U27.
  FR-044 owns the proof obligation.
- FR-100 and FR-096 own the kernel outcome mapping and define the Kernel check
  mode for `sum`; this requirement extends that definition to the division
  operators named above.
- FR-107 is the S6a consumer of the clause outcomes.
- FR-110 and FSpec `state-core.md` own the layer's admitted forms.
- Rows that need a source spelling for a Decimal- or Integer-domain quantity
  target (TC-187 U07, U08, U16 to U18, U29) are specified by FR-497
  (`Quantity<u, C>`, its lowering and its kernel conversion, TC-1287); the
  bounded-`Int` result-refusal rows (DIV-05, DIV-06, DIV-12, DIV-15, DIV-16)
  are FR-495-AC-1 and AC-2 here (QSL-1389).
