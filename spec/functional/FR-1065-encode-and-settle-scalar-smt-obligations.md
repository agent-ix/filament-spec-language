---
id: FR-1065
title: "Encode and settle an identity-bound scalar SMT obligation"
type: FR
relationships:
  - target: ix://agent-ix/filament-spec-language/US-029
    type: traces_to
  - target: ix://agent-ix/filament-spec-language/FR-950
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/FR-098
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/FR-495
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/FR-314
    type: references
  - target: ix://agent-ix/filament-spec-language/FR-315
    type: references
  - target: ix://agent-ix/filament-spec-language/FR-1052
    type: depends_on
  - target: ix://agent-ix/filament-specification/FR-349
    type: depends_on
  - target: ix://agent-ix/filament-specification/FR-346
    type: depends_on
  - target: ix://agent-ix/filament-contract-ir/FR-380
    type: references
  - target: ix://agent-ix/filament-contract-codegen/FR-058
    type: references
---
# FR-1065: Encode and settle an identity-bound scalar SMT obligation

## Description

When a negotiated mathematical-integer scalar item is submitted to the linked
SMT provider, FSL SHALL derive its canonical query and settlement from the
actual checked target of that item. FSL owns encoding, exact model decoding,
native counterexample replay and final settlement. CG executes the supplied
query and retains authenticated process evidence; IR admits typed inputs.

This scalar requirement complements [FR-315](./FR-315-encode-the-smt-lib-transition-relation.md),
whose temporal, hyper and refinement encodings retain their existing scope.
This scalar slice admits the exact unbounded universal fragment specified
below. General quantification, induction, composition and the full
SMT/runtime differential corpus have their own admission requirements.

## Inputs

The [FR-950](./FR-950-build-the-complete-provider-request-in-analyze-and-transport-it-unchanged.md)
request's admitted package and dependency closure, exact request item and
paired `ValueTarget`, registry descriptor, caller cancellation and limits;
then CG's authenticated execution evidence for the selected query. These are
existing owning values, not caller-authored copies of checked semantics.

## Outputs

An FSL-owned canonical query and its binding to the selected target, or a typed
located refusal with no executable query; then an existing provider result,
native replay evidence and certification classification. No new provider wire
member or independent package/claim identity is introduced.

## Behavior

### Selection and admitted fragment

FSL SHALL bind the query to the original admitted package and dependencies,
request item index, requirement occurrence (node, role and ordinal), claim
form, target function/application, result-bound type and optional conversion
occurrence, ordered path conditions, profile and selected definition closure.
Parameter identities and types are those of the target in declaration order.
Binding uses the existing package, occurrence and definition contracts, not a
display name, raw cross-package index or a new private digest. Two items sharing
an expression but differing in occurrence or path remain distinct.

The declared first scalar slice SHALL be `ValueTarget`'s scalar-operation
claim at an authentic `div`, `rem` or `mod` occurrence with unbounded `Integer`
result. Parameters are Boolean or mathematical Integer (including declared
bounded integer subdomains). Operands and reachability guards SHALL be total
linear terms: literals, parameter reads, nonrecursive local `let`, integer
negation/addition/subtraction, multiplication by an integer literal, integer
equality/inequality/order, Boolean equality/not/and/or/implies and lazy `if`.
Nested division in either operand or any guard, nonliteral multiplication,
and bounded result obligations are outside this definedness slice. Bounded
integer parameters retain their declared inclusive bounds as
assumptions; `Integer` has no finite bound.

The reachability conditions SHALL account for native evaluation order up to
the selected occurrence, including lazy branches and any preceding operands.
If reaching the occurrence requires evaluating an earlier partial operation,
call or other prefix outside the total linear fragment, FSL SHALL refuse the
whole query. A syntactically plausible branch guard alone cannot establish
reachability past an unencoded failing prefix.

For this scalar application claim the goal is that, whenever its checked path
reaches that exact occurrence, the application is defined. The authentic
unbounded result adds no range restriction. FSL SHALL encode exactly the
existence of an admitted parameter assignment satisfying the checked
reachability conditions and `divisor = 0`. A nonzero divisor is not an extra
assumption unless actually required by that path. The query therefore needs
no quotient/remainder expansion and is independent of the selected law, while
the package/definition binding and native replay retain that law. An
unreachable occurrence supplies no refuting witness. `sat` is a candidate
counterexample and `unsat` is proof evidence for this definedness claim only.

### Universal over integer sets

FSL SHALL admit a source-checked value-validity clause whose entire Boolean
body is an unguarded universal over its only parameter, a set of mathematical
integers. The body of the universal SHALL be a total Boolean combination of
integer equality and order over linear expressions of its single element
binder and integer literals. A declared inclusive element interval SHALL
remain an exact assumption; the set's cardinality MAY be unbounded or an
inclusive interval admitting singleton sets. The binding SHALL retain the
original set parameter and clause occurrence.

FSL SHALL use the same scalar query encoding with one integer constant `p0`
for the checked element, the exact element-domain assumptions and the
negation of the checked predicate. Every false universal has a falsifying
element. A falsifying element gives an admitted singleton whose universal is
false. An empty set makes the universal true. No collection is enumerated,
truncated or replaced by a guessed bound.

FSL SHALL decode `p0` from the authenticated model and construct the singleton
with the existing typed set value constructor, within the existing output
and native evaluation limits. It SHALL confirm the violation at the original
clause with the existing value replay and persist the singleton argument in
the ordinary witness assignment. An exact `unsat` answer SHALL establish
native demand by evaluating that clause with an admitted singleton containing
zero, or an element at the declared lower bound if zero is excluded. The
singleton SHALL reproduce `holds` under the owning case and execution limits.
A violation retains the replay-parity cause. The singleton confirms demand,
while the solver query supplies full-domain proof evidence.

FSL SHALL refuse a form outside the two declared fragments, including
other quantifiers and collections, recursive/user function calls,
rational/decimal/float/text, options, object/state/history access and temporal constructs,
with typed unsupported-form and offending occurrence before execution. A
missing or incompatible checked profile/definition, mismatched item/target or
foreign parameter retains its typed invalid-input cause. Dead syntax outside
the declared fragment is also refused; laziness controls definedness within
the fragment, not admission. Refusal produces no substitute formula or verdict.

### Exact arithmetic and definedness

All integer terms SHALL denote SMT mathematical `Int`, without bit-vector
replacement, host integer conversion, guessed interval or finite enumeration.
For nonzero divisor `b`, FSL SHALL preserve the native unique `q,r` with `a=b*q+r` and
the checked law: Euclidean `0 <= r < abs(b)`; floor `q=floor(a/b)` with `r`
zero or of `b`'s sign and `abs(r)<abs(b)`; truncating `q` rounded toward zero
with `r` zero or of `a`'s sign and `abs(r)<abs(b)`. `div` exposes only `q` and
`rem` only `r`; only that exposed member is tested against its checked result
domain. `mod` always exposes the Euclidean remainder, independent of the
selected `div`/`rem` law. `/` is never interpreted as integer division.

Division by zero is undefined, never SMT's unconstrained zero-divisor value. `if` requires the
condition and only the selected branch to be defined; Boolean short-circuit
forms follow the native evaluation order. The total-linear operand/guard
restriction is checked before query generation, so an unencoded partial
subterm cannot be removed from the counterexample domain. Missing division
selection and conflicting/foreign definitions refuse before query generation.

### Canonical query and response binding

FSL SHALL expose scalar encoding through the public replay facade, retaining
semantic encoding in the existing evaluation layer. It SHALL print SMT-LIB 2
as UTF-8 ASCII with LF endings, one command per line and one final LF; print exact integer
numerals in decimal (`0`, positive digits without leading zero, negative
values as `(- N)`); and recursively print fully parenthesized prefix terms
in checked operand order with single separating spaces. It SHALL print
`(set-logic QF_LIA)`, declarations, one assertion and `(check-sat)` in that
order. A definedness query declares the target's parameters as `p0`, `p1`,
... in target declaration order and asserts the parameter-domain and
checked-path assumptions conjoined with the zero-divisor condition. A
universal query declares `p0` for its checked integer element binder and
asserts its element-domain assumptions conjoined with predicate negation.
The universal keeps the original set parameter's identity in the target
binding and assignment. Empty conjunction is `true`. Definition selection and local
bindings SHALL follow checked traversal order, with no solver-selected
rewrite or host iteration order. The scalar translation SHALL be
shared by encoding and core query reconstruction. Successful encoding of the
same selection SHALL yield identical bytes regardless of accommodating limits.

The initial query SHALL contain no SMT division/modulus term or auxiliary
quotient/remainder variable. Its total linear operands and guards SHALL be
printed directly, and local bindings SHALL retain lexical binding and
operand-order traversal without capture. Model/proof capture is selected through the solver invocation;
CG SHALL NOT append commands or replace this query.

Before interpreting a response, FSL SHALL compare its original selection,
exact query bytes and authenticated process-attempt association with the
expected invocation. Stale, swapped, missing or changed evidence yields an
association failure and no proved/refuted result, even if its status or model
would suit another target. Source/package names alone cannot authorize it.

For `sat`, FSL SHALL decode exactly one value for every declared SMT constant
from the same invocation's model. Boolean values and integer numerals,
including unary-minus integer numerals, are decoded exactly. The definedness
assignment follows parameter declaration order. The universal assignment
restores the original set parameter with the singleton of the decoded
element. Missing, duplicate or unknown model entries, ill-sorted or
non-integral values and values outside declared domains return typed model
failures. An incomplete model cannot supply a replay assignment.

### Replay, proof trust and resource ownership

FSL SHALL replay a complete decoded assignment at the original target through
the existing native value executor and [FR-098](./FR-098-execute-a-replay-request.md)
counterexample route with the original check mode, profile, definitions,
parameter binding and result context. Only reproduced violation yields
`refuted`. Holds, an unreached application, incompatible assignment or changed
observation yields `inconclusive` with the owning replay-parity/invalid-witness
cause. Native incomplete, cancellation and fault retain their own outcomes.
Replay of saved evidence SHALL make no live solver call and SHALL require no
solver executable or provider registration.

A successful `unsat` invocation supplies solver-asserted proof evidence.
The arm SHALL check demand under the original execution bounds and the
item's case limit, using the descriptor default when none is supplied.
The definedness check uses one reached native assignment. Exhausting its
finite admitted domain without reaching the site settles `inconclusive`
with FSpec FR-483's vacuity cause `kani_vacuous_proof`. For a mathematical
Integer parameter that search probes -1, 0 and 1 and up to eight direct
integer comparison literals from the checked path prefixes with their
immediate neighbors. Exhausting this subset with demand unestablished
settles `inconclusive`, `solver-inconclusive`. The universal check evaluates
the typed singleton described above at the original clause. Demand stops
and refusals preserve the owning cause. An accepted demand observation
leaves the exact canonical query and its authenticated `unsat` unchanged.
The first-party result is `proved, uncertified` when demand is established.
Third-party proof trust remains `trusted`.
This initial slice offers no scalar
certificate basis and SHALL NOT settle certified. A later scalar certification
extension requires the owning core-checker contract to accept an exact scalar
basis, reconstruct these bytes and check every required Alethe rule. The
existing [FR-314](./FR-314-check-an-smt-proof-certificate.md) temporal/refinement
bases SHALL NOT be repurposed by a fabricated depth or subject. An absent
scalar certificate basis or unchecked rule leaves the proof uncertified;
a rejected certificate yields the existing `certificate-rejected` result.
[FR-1052](./FR-1052-settle-a-proof-that-is-not-certified-inconclusive-when-the-request-requires-certified-proofs.md)
applies to all proof settlements. Z3 cannot upgrade certification or override
certificate rejection or native replay mismatch; the full FSpec
[FR-349](ix://agent-ix/filament-specification/FR-349) table remains authoritative.

The originating analysis request's same mutable `OutputAdmission` SHALL pass
from `analyze_items_with_context` through `settle_items` into an explicit
mutable-owner argument of `ExternalProvider::settle`, and onward through scalar
encoding, model decoding and result preparation. The provider handoff SHALL be
fallible: `ExternalProvider::settle` returns
`Result<Vec<ProviderAnswer>, OutputAdmissionFailure>`, and `settle_items`
propagates failure to the existing `AnalyzeRefusal` boundary. Every existing
provider implementation SHALL migrate to that fallible owning seam; a default
method, compatibility fallback, cloned/reset counters or fresh provider-local
owner SHALL NOT replace the original request's remaining funding. This is an
in-process interface requirement, not a provider wire extension.

Before model parsing or retention, FSL SHALL check the caller's finite model
byte, integer-digit, node and nesting-depth bounds. A bounded scan SHALL admit
its work before traversing the corresponding bytes/nodes and SHALL refuse
before descending beyond its depth ceiling. FSL SHALL precharge the original
owner for parsing work and each allocation/reservation, integer-limb or payload
initialization, assignment storage and retained model/result bytes before the
corresponding operation. Native materialization SHALL use the existing
`admit_output_materialization`/value-funding path, and canonical output bytes
SHALL use the same owner's output-byte admission. Parsing an unbounded model
into an allocated tree or arbitrary-precision integer and charging afterward
is forbidden. A size/work arithmetic overflow SHALL retain the existing
typed funding failure, without a narrowed integer, partial assignment or
fallback budget.

On funding failure, the handoff SHALL preserve the original
`OutputAdmissionFailure` variant and its `limit`, `consumed` and `requested`
fields through `AnalyzeRefusal`; it SHALL NOT convert that failure into an
unanswered item, `Unknown`, solver failure or semantic unsupported. Existing
model-bound refusals retain their original typed cause and locus. Encoding and
model decoding SHALL honor cancellation before the corresponding charged
operation and before exposing a complete result.
Native replay retains its own meter and case/scalar limits. CG enforces
solver input and capture budgets, the enforceable decimal 16 GB ceiling on
production launches, and the shared FR-315 solver run limits. Both tools
observe `smt.max_solver_time` per query; cvc5 also observes
`smt.max_solver_steps`. The common stop record carries the original named
setting, bound and observed needed amount when supplied. Caller cancellation,
backend timeout and named stops follow FR-315's precedence. The outer caller
deadline remains absolute across probes and solving. FR-462 process-plugin
transport limits retain their transport ownership. Limit and cancellation
settlements retain the original owner, cause and locus.
Solver `unknown` is inconclusive; missing provider retains ordinary pending
or unsupported negotiation, and missing solver retains typed unavailable
execution. No non-response proves a claim.

## Acceptance Criteria

| ID | Criteria | Verification |
| --- | --- | --- |
| FR-1065-AC-1 | Two source-checked DIV-14 obligations, holding and mutated divisor-domain violation, produce queries derived from their actual distinct targets; real cvc5 returns unsat and sat respectively, and the latter settles refuted only after native replay. Changing the target changes the relevant assertion; a fixed contradiction or asserted desired model cannot satisfy the criterion. Negotiation alone supplies neither verdict. | Test |
| FR-1065-AC-2 | Each selected division law retains its authentic identity through query selection and native replay, including the four sign quadrants of FSpec TC-192, law-independent mod and exact MIN/-1 beyond signed-64. The initial query asserts only reachable zero divisor, contains no division/modulus terms and makes no quotient/range proof claim. Bounded result obligations and division-dependent operands/guards return typed unsupported before any solver call. | Test |
| FR-1065-AC-3 | A demanded zero divisor yields a replayable violation of definedness; a guarded nonzero division and a false reachability guard yield unsat. A source guard requiring a parameter above 2^100 remains in the actual query and any returned witness. Removing/changing the guard changes the query; adding an unconditional nonzero assumption fails the zero case. | Test |
| FR-1065-AC-4 | Identical target selections under two sufficient encoding limits produce byte-identical scripts, ordered parameter declarations and exact signed decimal numerals. Distinct occurrences, selected laws, path polarities, result contexts and dependency selections retain distinct binding even when printed terms coincide. Each out-of-fragment form returns its typed located refusal and launches no solver. | Test |
| FR-1065-AC-5 | A model listing parameters in reverse order, including positive and negative magnitudes above 2^100, decodes to the original declaration-order exact assignment and replays. Missing, duplicate, foreign, nonintegral, ill-sorted and out-of-domain parameter values each return typed model failure with no partial assignment or fabricated default. | Test |
| FR-1065-AC-6 | Swapping a model, query, result or attempt between items/packages/occurrences, or changing profile, definition, parameter identity or guard binding, fails association before a terminal verdict. A model reproducing holds or failing to reach the selected application settles replay-parity inconclusive, never refuted. | Test |
| FR-1065-AC-7 | Saved genuine counterexample evidence replays identically with solver launch forbidden and both solver binaries/provider registration absent. A deliberately wrong assignment produces replay mismatch in that same offline control. | Test |
| FR-1065-AC-8 | Unsat in the initial scalar slice is uncertified, never certified; third-party trust remains trusted. RequireCertified makes either inconclusive. A temporal/refinement certificate shape cannot certify the scalar claim; malformed/rejected evidence retains the existing rejection cause and unchecked proof evidence cannot upgrade trust despite Z3 agreement. | Test |
| FR-1065-AC-9 | Unknown, provider absent, solver absent, deadline/cancellation, encoding/model/replay exhaustion and CG process stops retain their owning typed non-success and no proved/refuted result. An already-partially-consumed OutputAdmission reaches settle_items and ExternalProvider::settle as the same mutable owner: a request fitting fresh limits but exceeding its actual remainder returns the original OutputAdmissionFailure variant and exact limit/consumed/requested fields through AnalyzeRefusal, including through the CG adapter, without an Unknown answer or partial assignment. Exact pre-allocation model funding succeeds; one-below funding for parsing work, allocation/reservation, integer initialization, assignment/model retention or canonical result bytes fails before the corresponding operation. Oversized/deep/digit-heavy models refuse before unbounded parsing/allocation; an allocate-then-charge implementation fails these controls. One-below phase limits do not narrow Integer, reset counters or extend the caller deadline. Z3 absence warns and leaves the primary settlement under FSpec FR-349. | Test |
| FR-1065-AC-10 | Authenticated `unsat` for a division reached by no assignment in a finite domain settles `inconclusive`, `kani_vacuous_proof`. Authenticated `unsat` for a reachable division with nonzero divisor keeps its proof settlement and certification. Over mathematical Integer, a contradictory path with no demand witness settles `inconclusive`, `solver-inconclusive`. Guards `b != 0` and `b > C` for an authored `C` above 2^100 retain a proof when the native search reaches their division. A reached fixture with the item limit `max_cases` 1 stops `incomplete` with `limit-reached` naming `value_check.max_cases` and value 1. | Test |
| FR-1065-AC-11 | Two unbounded integer-set universals with respectively holding and violated total linear element predicates yield exact distinct queries. Real `unsat` and one native holding singleton observation settle the holding universal `proved, uncertified`. Real `sat` settles `refuted` only after the singleton assignment reproduces the original violation. The saved singleton replays through the existing native value path without a provider or solver. A bounded set variant whose domain admits a singleton carries its inclusive element interval into the same encoder. A wrong occurrence, an incompatible assignment or an unsupported predicate cannot admit a proof or counterexample. | Test |

## Dependencies

IR [FR-380](ix://agent-ix/filament-contract-ir/FR-380) owns typed admission and
refusal facts. CG [FR-058](ix://agent-ix/filament-contract-codegen/FR-058) owns
the linked execution handoff. FSpec FR-147/TC-192 own arithmetic; FR-349 owns
provider/cross-check semantics. These criteria specify required future
evidence; this document makes no runtime or DIV-14 qualification claim.
