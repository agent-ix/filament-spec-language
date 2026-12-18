---
id: FR-096
title: "S-5b: stage limits, refusal records and the I2 reader name their locus"
type: FR
relationships:
  - target: ix://agent-ix/filament-spec-language/FR-090
    type: depends_on
  - target: ix://agent-ix/filament-exact/FR-369
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/US-001
    type: traces_to
  - target: ix://agent-ix/filament-spec-language/US-005
    type: traces_to
  - target: ix://agent-ix/filament-spec-language/US-013
    type: implements
  - target: ix://agent-ix/filament-spec-language/ADR-013
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/FR-001
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/FR-095
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/FR-090
    type: traces_to
---
# FR-096: S-5b: stage limits, refusal records and the I2 reader name their locus

## Description

ADR-013 §7 slice **S-5b** has no owning FR before this one.
It carries T-4's `LimitExceeded` and its limit-kind enum, O-17's
`RefusalRecord`, and O-22's FSL readers, each naming its position by T-5's
`Locus`. This requirement states where each producer's locus comes from,
which producers cannot know one and why, and how a refusal record gets the
structured fields the catalog requires.

The types are layer F's, in `fsl_foundation::diagnostic` (ADR-011 §6.1).

The key table has no row for the other `ModelQueryRefusal` causes
(including `type-mismatch`; the walk ceilings and the intake byte limit have
the rows below) or for `fsl-route`'s `BoundRefusal`; they build
no record.

## Inputs

- ADR-013 T-4, T-5, O-12, O-16, O-17, O-18 and O-22.
- `filament.native.diagnostics/v1`
  (`ix://agent-ix/filament-specification`,
  `proposals/filament-v1/definitions/native-diagnostics.md`, cited by
  reference): the common structured context ("original source region and
  typed input location where known"; "Unavailable context is explicitly
  unavailable; byte zero, an empty path or a name-search match cannot
  masquerade as a located failure"); the `stage_limit_exceeded`,
  `unknown_wire`, `invalid_runtime_input` and `wrong_snapshot` rows; the ten
  value-refusal rows (`inexact_decimal`,
  `decimal_out_of_domain`, `division_out_of_domain`,
  `modulo_out_of_domain`, `text_length_out_of_domain`,
  `integer_out_of_domain`, `rational_out_of_domain`, `ieee_not_exact`,
  `ieee_nan_payload_not_representable`, `ieee_rational_out_of_domain`); and
  its payload value spellings.
- FSpec FR-044 (a bounded integer or `Rational[..]` arithmetic result's
  membership at evaluation), FR-140, FR-141, FR-142 (an integer-target unit
  conversion), FR-145 (`sum` as a fold whose every running total lies in
  `N`'s domain), FR-147, FR-148 and `filament.value.accounting/v1`.
- [FR-001](FR-001-read-exact-source.md): the unit's `RawSourceRef`.
- [FR-091](FR-091-produce-value-forms-and-assemble-package-declarations.md)
  AC-1 and AC-10: every `Value` parsed form carries its declaration's span,
  and every `Expression` node the span of its CST node.
- [FR-095](FR-095-occurrence-keyed-source-map-and-locus.md): `Locus`,
  `SourceRegion` and `JsonPointer`.

## Outputs

- `LimitKind` and `LimitExceeded` in F `diagnostic`.
- `RefusalRecord` in F `diagnostic`, and a second `CatalogCoded` method,
  `catalog_fields`.
- The resolution of a check-stage `filament_semantic_value::location::ExpressionLocation` to a `SourceRegion`.
- The I2 reader's refusals and limits, each with its locus.
- The kernel value refusals' target domains and widths, carried in their
  `filament-exact` variants, and the kernel undefined reason
  `Undefined::SumOutOfDomain`.

## Behavior

### A check location resolves to a region of the unit it was read from

One set of package declarations holds the declarations of every source unit
of one package (FR-480). Each declaration SHALL be checked under its own
unit's `RawSourceRef` (FR-001), its source owner is that reference's
`SourceOwner{authority, identity}`, and every location and span it gives
names that unit's source.

A `filament_semantic_value::location::ExpressionLocation` names a declaration origin and a child-index path. The
path SHALL be a parent chain shared with the location it was taken from, so
taking a child costs the same at any depth and a location at depth `d` holds
no copy of the `d` steps above it (ADR-030 D-1, FR-258). The index sequence is
built only on output: the FR-269 cause wire writes a location as its
declaration and the child-index array, built from the chain, and reads that
array back into a chain. Resolving every location of one checked unit to a
region SHALL remember the node each chain link reaches, so the work is the
size of the unit, not its size times its depth. Clone, equality, ordering,
hash, debug and drop of a location SHALL NOT recurse with its depth. For a
declaration the assembler built from the unit, it SHALL resolve to a
`SourceRegion` under the unit's `RawSourceRef`, as follows:

- `Origin::Body{index}` starts at the body of function `index`, and
  `Origin::Measure{index}` at its `decreases` measure.
- Each path step `i` moves to child `i` of the current node, numbered as
  `Expression::children` numbers them.
- The region is the span the node reached carries (FR-091-AC-10). When the
  unit is a body embedded in a document, that span is mapped to the
  document region by C-21, under the document's `RawSourceRef`.

A declaration as a whole SHALL be located at its form's span (FR-091-AC-1),
mapped the same way.

A function the unit compile synthesizes for FR-151 dispatch (FR-302) from the
unit's own declarations SHALL be located at them. The body function of an
operation carries the spans of the `operation-body` it was built from, so a
position in it resolves as in any body. A precondition function (an
operation's unit `pre` clause or clauses, or the disjunction with a redefined
operation's) has no tree of spans of its own shape, so every position in it
resolves to the form span of the first unit `pre` clause of its operation.
Each such function has one `generated` occurrence, at its own body.

A location SHALL resolve to no region in exactly four cases. In the first
three, the tree holding the position was not read from the unit, so no
region of the unit names it; in the fourth, the position was read from the
unit, but its span does not map to a single region of the document it is
embedded in:

1. A position in a function that the `model` bridge synthesized for FR-151
   dispatch (a function not callable by name) from a domain-package
   declaration, when the bridge's caller supplied no unit declaration for it.
   The unit compile supplies one (FR-302), so none of its functions is in
   this case.
2. A position with `Origin::Expression`. This is a standalone expression
   handed to `check`, a tree `check` builds itself (the FR-094
   field-refinement guards), or a position `check` names for a table the
   caller built (dispatch tables and model selections).
3. A position in the expression checker's type environment built from a
   domain package's object types (FR-082). Those types were read from the
   domain package, not the unit.
4. A position in a body embedded in a document (C-21), whose mapped span
   spans more than one document region (a layout deletion the C-21 map
   admits splits it). No single region of the document names it.

The checked package SHALL resolve a `filament_semantic_value::location::ExpressionLocation` of its own
declarations by the same rule, so a consumer holding an S6a `Evaluation`
resolves `Evaluation.location` without the forms.

### A stage limit names its kind, bound, counter and locus

`LimitKind` SHALL have eight variants: input bytes, token count, node
count, edge count, occurrence count, diagnostic count, work budget and
rational bits. Its
`catalog_code()` SHALL be `stage_limit_exceeded` with cause
`input-bytes-exceeded`, `token-count-exceeded`, `node-count-exceeded`,
`edge-count-exceeded`, `occurrence-count-exceeded`,
`diagnostic-count-exceeded`, `work-budget-exceeded` or
`rational-bits-exceeded` respectively
(ADR-030 D-1).

`LimitExceeded` SHALL carry its `LimitKind`, the configured bound, the
actual counter at the failed charge, the limit's setting name
([FR-255](FR-255-name-the-setting-that-raises-a-reached-limit.md)), and an
optional `Locus`. Its catalog code is its kind's.

Every ceiling of a stage's own limits type in compiler stages S2 to S4, the
I2 reader and a family `check`'s own per-declaration precheck (the row
"S3, a family `check`, for a declaration as a whole" below, including a
declaration's preimage input bytes) is a stage limit and SHALL be reported
as `LimitExceeded`, never as `resource_exhausted`. `PackageDeclarations::
check` re-reports that same `LimitExceeded` as a `SemanticCheckRefusal` with code
`stage_limit_exceeded` for its own caller -- one producer, one path, not a
second ceiling. A package-level `CheckingLimits` stop with no `LimitExceeded`
producer of its own -- `Typer`'s package-wide node count, a `choice`'s
partition-proof charge (FR-218), and lowering's own work charge (the other
S3 rows below) -- is a stage limit
by the same rule, but is reported directly as a `SemanticCheckRefusal` with code
`stage_limit_exceeded`, carrying the locus this FR gives its row; it is
never `resource_exhausted`. A ceiling of an
accounting-contract limits type (`ModelNormalizationLimitsV1`,
`PopulationAdmissionLimitsV1`, filament-specification FR-150) is the caller's
meter wherever it is read and keeps `resource_exhausted`
([ADR-014](../decisions/ADR-014-temporal-trace-and-boundedness-architecture.md)
§1). The `filament.native.diagnostics/v1`
`stage_limit_exceeded` row names these surfaces,
together with S1, `replay` and `route`, and the catalog keeps `resource_exhausted` for the caller's
work-budget meter, adding that a maximum fixed by the language is not a caller work
budget. The check stage's `CheckingLimits` ceilings (node count, declaration
input bytes and work, NFR-011) and the decimal literal scale and total carried
in the assembly limits (FR-093 "Decimal constructors") are therefore stage
limits. S1's syntax budgets (`SyntaxLimit`, FR-035) report
`stage_limit_exceeded` with their kind's cause, the token budget as
`token-count-exceeded`; S1 names its position by its diagnostic's region.
The `replay` envelope readers' encoded-byte bound (`BoundExceeded`) is
`input-bytes-exceeded`. This requirement does not rule on the complete-V1
package-graph resolution limits
(`ResolutionCause::InsufficientNextCharge`). The native-v1 parser's
budgets (FR-002-AC-4) report through the lane-private native-v1 `Code`
(ADR-013 §6 Diagnostics row). S4 and the `route` module have no stage limit
yet; their owners specify one with its locus when they add it.

Each producer's locus is the position at which its charge failed:

| Producer | Limits | Locus |
| --- | --- | --- |
| S3, a family `check`, for a declaration as a whole | the declaration's preimage input bytes and work charge | `Locus::Region` over that declaration's span |
| S3, `Typer` and lowering, under `CheckingLimits` | the package-wide node count (NFR-011) | `Locus::Region` over the node whose entry failed the charge, resolved from its `filament_semantic_value::location::ExpressionLocation`. For the package-wide node count this is the node of whichever declaration was being checked when the running count passed the bound |
| S3, `Typer`, under the assembly limits' decimal literal limits carried onto the package declarations | the written scale of one `decimal(c, s)` literal (`s3.decimal_literal_scale`) and the running total over the checked package's literals (`s3.decimal_literal_scale_total`), both limit kind work budget (FR-093 "Decimal constructors") | `Locus::Region` over the literal whose scale failed the charge, resolved from its `filament_semantic_value::location::ExpressionLocation` |
| S3, a `choice`'s partition proof (FR-218), under `CheckingLimits` | the shared work meter, one unit per valuation, charged after the declaration's precheck and before its lowering | `Locus::Region` over the `choice`'s span |
| S3, lowering's own work charge, under `CheckingLimits` (NFR-011) | the shared work meter lowering charges per node past a declaration's own precheck | `Locus::Region` over the node whose lowering charge crossed the bound, resolved from its `filament_semantic_value::location::ExpressionLocation` |
| I2 reader, IR's reported limits | IR's `Bytes`, `Nodes`, `Edges`, `Occurrences`, `Diagnostics` and `Work` as input bytes, node count, edge count, occurrence count, diagnostic count and work budget | `Locus::Artifact` with the RFC 6901 pointer IR reports for the value at which the charge failed |

`LimitExceeded`'s locus SHALL be absent in exactly these cases:

1. The position resolves to no region (the four cases above).
2. The I2 reader's own artifact byte ceiling. The reader refuses without
   reading the oversized bytes, which is the ceiling's purpose, and the
   artifact has no other name to locate it by.
3. An IR limit for which IR reports no pointer: IR's byte budget, which it
   charges against the whole input rather than at a value.

`ValueFunctionFamily::check` SHALL return `Typer`'s node-count stop as
`StageFailure::Limit` with kind node count, the configured `CheckingLimits`
node limit as bound, the actual count, setting `s3.nodes`, and the locus of
the node whose entry failed. `CheckContext` is not threaded through `Typer`: the
family maps `Typer`'s own stop. This backs FR-062-AC-7.

### A refusal record carries the code, category, locus and catalog fields

`CatalogCoded` SHALL have a second required method, `catalog_fields`. It
returns the structured payload the catalog row requires for the cause that
`catalog_code()` names, with the same map shape as `UndefinedRecord.fields`:
one entry for each required payload item other than a location, valued by
the item's rendering. A location item of a row, such as the `lookup` locus
or the call locus, is the record's locus and not a field.

A cause type SHALL carry every payload item the catalog requires for each of
its causes in the cause's own variant. `catalog_fields` reads them from the
variant and never from a message.

The keys of the family and kernel causes S6a raises are these. Each key
names the catalog payload item beside it (`filament.native.diagnostics/v1`):

| Cause type | Code / cause | Key: catalog payload item |
| --- | --- | --- |
| `ProtocolClauseSnapshot` | `wrong_snapshot` / `wrong-anchor` | `required`: the required anchor selection; `supplied`: the supplied anchor selection |
| `ProtocolClauseSnapshot` | `wrong_snapshot` / `forbidden-pre-read` | `read`: the exact prohibited read |
| `ModelQueryRefusal` | `invalid_runtime_input` / `absent-key` | `binding`: the population binding; `key`: the requested key |
| `ModelQueryRefusal` | `foreign_reference` / `foreign-universe` | `required`: the required object universe (the binding's), as lowercase hex; `supplied`: the supplied object universe, as lowercase hex |
| `ModelQueryRefusal` | `resource_exhausted` / `insufficient-next-charge` (a model walk ceiling, `ancestor_steps` or `family_steps`) | `setting`: the setting that raises the limit; `limit`: the effective limit; `actual`: the limit plus the denied edge; `stage`, `accounting_contract`: the budget's owner; `limit_kind`: the counter (`ancestor_steps` or `family_steps`); `consumed`: the prior usage; `next_charge`: the denied amount (1); `charge_point`: the point that asked |
| `ModelQueryRefusal` | `resource_exhausted` / `intake-limit-exceeded` | `kind`: the exceeded limit kind's cause tag; `bound`: the configured bound; `actual`: the document's length; `setting`: `intake.input_bytes` |
| `LimitExceeded` | `stage_limit_exceeded` / the kind's cause | `kind`: the exceeded limit kind's cause tag; `bound`: the configured bound; `actual`: the actual counter |
| `BoundExceeded` (`replay`) | `stage_limit_exceeded` / `input-bytes-exceeded` | `kind`, `bound`, `actual`, as for `LimitExceeded` |
| kernel `Refusal::CardinalityOutOfBound` | `cardinality_out_of_bound` / `below-minimum` or `above-maximum` | `collection`: the collection kind; `bound`: the inclusive bound `[minimum, maximum]`; `count`: the formed count |
| kernel `Refusal::ForeignReference` | `foreign_reference` / `foreign-universe` | `required`: the universe already in force (an equality's left operand, or membership's collection or already-kept member), as lowercase hex; `supplied`: the universe of the value tested against it, as lowercase hex |
| kernel `Refusal::InexactDecimal` | `inexact_decimal` / `nonzero-discarded-digit` | `expected`: the target type's declared domain, `Decimal[lo, hi; smin, smax]` for a decimal target and `Int[lo, hi]` for an integer target (scale zero) |
| kernel `Refusal::InexactConversion` | `inexact_conversion` / `inexact-conversion` | `expected`: the target carrier type, `Decimal[lo, hi; smin, smax]` or `Int[lo, hi]` of a carried quantity (FR-497) |
| kernel `Refusal::DecimalOutOfDomain` | `decimal_out_of_domain` / `outside-domain` | `expected`: the target `Decimal[lo, hi; smin, smax]` domain |
| kernel `Refusal::DivisionOutOfDomain` | `division_out_of_domain` / `quotient-outside-domain` or `remainder-outside-domain` | `expected`: the bounded consumer's `Int[lo, hi]` domain |
| kernel `Refusal::ModuloOutOfDomain` | `modulo_out_of_domain` / `outside-domain` | `expected`: the bounded consumer's `Int[lo, hi]` domain |
| kernel `Refusal::TextLengthOutOfDomain` | `text_length_out_of_domain` / `outside-domain` | `expected`: the declared `Text[min, max; profile]` bounds and profile |
| kernel `Refusal::IntegerOutOfDomain` | `integer_out_of_domain` / `outside-domain` | `expected`: the target `Int[lo, hi]` domain |
| kernel `Refusal::RationalOutOfDomain` | `rational_out_of_domain` / `outside-domain` | `expected`: the `Rational[lo, hi; dmin, dmax]` result domain |
| kernel `Refusal::IeeeNotExact` | `ieee_not_exact` / `rounding-required` | `expected`: the target IEEE width; `flags`: the would-be flag set, the flags the same operation returns under `nearest-even` (FSpec FR-148) |
| kernel `Refusal::IeeeNanPayloadNotRepresentable` | `ieee_nan_payload_not_representable` / `payload-exceeds-target` | `expected`: the explicit width conversion's target IEEE width; `actual`: its source IEEE width |
| kernel `Refusal::IeeeRationalOutOfDomain` | `ieee_rational_out_of_domain` / `outside-domain` | `expected`: the grammar-named `Rational[lo, hi; dmin, dmax]` conversion target |

A cause another family adds to S6a adds its row here, with the key for each
payload item its catalog row requires. A cause with no row here has no
fields to give: `catalog_fields` returns `None` for it, and no record is
built from it. An empty map is never a stand-in.

### A kernel value refusal carries what its record renders

The ten kernel value refusals above are category refusal: the operation is
defined, and the rounding policy, target width or declared target domain
does not admit its result. None retains the refused value. Each field is
one exact ASCII string, spelled as the catalog spells it:

- A domain is its type name and bounds: `Int[lo, hi]`,
  `Decimal[lo, hi; smin, smax]`, `Rational[lo, hi; dmin, dmax]` or
  `Text[min, max; profile]`. Each bound is written as FSpec FR-038 writes an
  integer: a leading `-` when negative, and no other sign, leading zero or
  exponent. Bounds within a group are separated by `, ` and groups by `; `.
  The text profile is its grammar spelling. No rounding mode is written.
- An IEEE width is `binary32` or `binary64`.
- A flag set is its member flag names in the order `invalid`,
  `divide_by_zero`, `overflow`, `underflow`, `inexact`, joined by `,` with
  no space.

Each of these ten `filament-exact` `Refusal` variants SHALL carry, in the
variant, the target domain or IEEE width its `expected` field renders from,
as `ForeignReference` carries its two universes. `IeeeNotExact`
SHALL also carry the would-be flags, and `IeeeNanPayloadNotRepresentable`
the source width its `actual` field renders from. `kernel_refusal_record`
reads each field from the variant and never from a message or from the
checked tree.

`DivisionOutOfDomain` SHALL take its cause from the member the expression
exposes: `quotient-outside-domain` for `div` and `remainder-outside-domain`
for `rem`. Both members are computed exactly; the kernel raises it only when
the exposed member is outside the consumer's domain.

`Refusal::code()` and `Refusal::cause()` SHALL return, for every kernel
cause other than `CheckedInvariant`, the code and cause the key table gives
it, and `kernel_refusal_record` builds its record with them.

### A `sum` running total outside its domain is undefined, not refused

A `sum<N>` seed or running total outside `N`'s domain is none of the ten
refusals. FSpec FR-145 defines `sum` as a fold whose every running total
lies in `N`'s domain, so a running total outside it leaves the fold with no
value in `N`, even when a later summand would bring the total back inside
(FSpec FR-044, FR-140, FR-145 and `filament.value.accounting/v1`).

When S6a evaluates a `sum<N>` whose seed or running total is not a member
of `N`'s domain, it SHALL return `Outcome::Undefined` with the kernel reason
`Undefined::SumOutOfDomain`, never `Outcome::Refused`, and builds no refusal
record. The outcome is located: `Evaluation.location` is the summand's node
when the seed fails, and the `sum` node when an addition's running total
fails. The sum exposes no total, and makes no charge after the failed
membership decision: for an integer `N`, an addition fails after
`integer-arithmetic.arithmetic` and before `integer-arithmetic.result-retain`.
This holds whatever `N`'s numeric family is. The final total is a running
total, so S6a makes no separate `integer_out_of_domain` decision on it.

`Undefined::SumOutOfDomain` names no catalog undefined reason: the
`filament.native.diagnostics/v1` "Undefined reasons" table admits only the
family reasons `absent-key` and `precondition-false`, so it builds no
`UndefinedRecord`. Like the other kernel undefined reasons, it reaches the
consumer as `FamilyOutcome::Evaluated(Outcome::Undefined(_))` with
`Evaluation.location`. FSL's kernel reason spelling for it is
`sum-out-of-domain`, the row in
[FR-100](FR-100-run-a-named-function-through-the-spine.md)'s kernel
undefined-reason table, which owns the spelling (FR-100-AC-10).

A linked `sum` whose prefixes are not all proved members is refused at
checking (FSpec FR-145, `undefined_expression`/`unproved-range`), so only a
`sum` checked under `CheckMode::Kernel` meets this outcome.

A `count<N>` is proved the same way at checking
([FR-766](FR-766-prove-the-result-range-of-count-at-check.md)), but its S6a
outcome differs: a count has no running total in `N`, only a final count
retained into `N`, so a kernel-mode count outside `N` is the kernel refusal
`IntegerOutOfDomain` (`integer_out_of_domain`/`outside-domain`, AC-8), not an
undefined outcome.

`RefusalRecord` SHALL carry the `CatalogCode`, the O-16 category, an
optional `Locus`, and the catalog fields. It is built from a `CatalogCoded`
cause and a locus. Its code is the cause's `catalog_code()`, its category
is `refusal`, and its fields are the cause's `catalog_fields()`.

At S6a, a consumer SHALL build a record as follows:

- From `FamilyOutcome::FamilyEvaluated(FamilyResult::Refused(cause))`, it
  builds the record from the family cause.
- From `FamilyOutcome::Evaluated(Outcome::Refused(refusal))`, it builds the
  record from the kernel `Refusal` through FSL F's map of the kernel cause
  (O-17), `kernel_refusal_record`. The map gives a record for each of the
  thirteen kernel causes in the key table, and for no other.
  A received kernel `CheckedInvariant { cause }` SHALL become an
  `InternalFault` (`runtime_invariant`) with stage `S6a` and invariant
  `checked-program-invariant`, never a refusal record: a record is always
  category refusal. The fault SHALL retain the original typed
  `CheckedInvariantCause`, including any carried typed payload, as accessible
  fault provenance beside its stage and invariant identifier. This applies to
  every cause admitted by the kernel type, not only causes FSL currently
  expects to receive. The typed cause SHALL survive public-call and replay
  fault propagation unchanged; a display string, default cause or legacy unit
  variant is not a substitute. Kernel `Refusal::code()` and `Refusal::cause()`
  remain absent for this variant.

  FSL's own producers instead follow [FR-090](FR-090-return-a-family-outcome-or-a-typed-family-refusal.md)'s
  classification table and carry no invented kernel provenance. The kernel's
  [FR-369](ix://agent-ix/filament-exact/FR-369) owns its closed typed cause set;
  these FSL producers do not extend that set.

  `CheckedInvariantCause::NativeIntegerCapacityBreach` is the kernel's report
  that an admitted native integer operation (Add, Subtract, Multiply or
  Negate through `evaluate_native_integer_arithmetic`) whose exact result is
  not inside the capacity interval its `NativeIntegerPlan` derived when the
  plan was built ([FR-384](ix://agent-ix/filament-exact/FR-384)). Admission already checks the
  operand domains and the whole result image, so the cause names a broken
  kernel carrier invariant, not a property of the program or its inputs. FSL
  SHALL receive it on the same route as every other cause: an `InternalFault`
  with stage `S6a`, invariant `checked-program-invariant`, catalog code
  `runtime_invariant`, cause `established-invariant-broken`, category
  internal failure, no named fields, no locus and the typed cause retained as
  provenance. It SHALL NOT become a refusal record, and in particular not
  `integer_out_of_domain`: a value outside the plan's separate semantic result
  domain is the kernel's ordinary `IntegerOutOfDomain` refusal, and a
  capacity failure at plan construction or operand admission is a typed
  `NativeIntegerAdmissionError` that never reaches S6a as a `Refusal`. FSL's
  S6a evaluator evaluates integer arithmetic on the general exact route and
  calls no native integer evaluator, so no FSL program or runtime input
  reaches this cause.

In both cases the locus is `Evaluation.location`, resolved by the checked
package. It is absent when the location is `None` or resolves to no region.

### The I2 reader locates its refusals in the artifact

IR's `read_checked_package` decides the version (ADR-013 O-22 Package
schema). When IR refuses the version, the I2 reader SHALL return
`StageFailure::Refused` with code `unknown_wire`/`unsupported-wire`. Its
fields are `actual`, the contract version IR read, and `expected`,
`filament.checked-package/v3`. Its locus is `Locus::Artifact` with the pointer
`/contract_version`.

The I2 reader admits only the current `filament.checked-package/v3` format.
The S4 emitter and every package rekeyer write the current format and bind
the package to the single accounting definition
`filament.value.accounting/v2` in its required root `accounting_identity` member. That member
identifies the accounting definition used by the artifact.
The lock selection vocabulary has no accounting role. The S4 emitter SHALL
omit accounting identities from the lock's definition selections. A package
carrying an accounting identity in an edition, profile, or definition
selection refuses at the selection's `identity` member.
A package carrying an `execution_accounting` lock selection refuses at that role member.
An absent or invalid binding refuses at the offending member. Closure
admission publishes no new package when any selected dependency refuses.

When IR refuses the bytes as not the RFC 8785 bytes of the document they
hold (`noncanonical_wire`), the I2 reader SHALL refuse with the native code
`noncanonical_wire`, not `invalid_package`.

Every other IR refusal that IR reports at a value SHALL be located at
`Locus::Artifact` with the RFC 6901 pointer IR reports. A
refusal IR reports at no value, such as malformed JSON, SHALL carry no
locus: the whole-document pointer would stand in for a position it does not
name.

### A host allocation failure remains a host error

When a package read's budget admits an allocation but the host cannot provide
the requested memory, each FSL consumer of the Contract IR reader in
`fsl-package`, `fsl-replay`, `fsl-analyze` and `fsl-command` SHALL handle
`HostAllocationFailed` explicitly as a host/internal failure. The command's
message SHALL include the failure stage and requested size. It SHALL NOT
report a package refusal or limit, produce a package record, or direct the user
to raise a limit. The reader's `body_incomplete` record remains unchanged.

## Acceptance Criteria

| ID | Criteria | Verification |
| --- | --- | --- |
| FR-096-AC-1 | For function `0` with body `if a then b else c + d` and measure `n`, under a unit reference `r`: location (`Body{0}`, `[]`) resolves to the region of the `If` node's span, (`Body{0}`, `[2]`) to the span of `c + d`, (`Body{0}`, `[2, 1]`) to the span of `d`, and (`Measure{0}`, `[]`) to the span of `n`. Each region is under `r`. The checked package of those declarations resolves the same four locations to the same four regions. When the unit is a body embedded at byte offset `k` of a document with reference `d`, with no layout deletions, the same locations resolve under `d` to the same spans shifted by `k`. When the embedding's map splits one of those spans into more than one document region (a layout deletion), the location resolves to no region. A location in an FR-151 synthesized function and a location with `Origin::Expression` resolve to no region. | Test |
| FR-096-AC-2 | `LimitKind`'s `catalog_code()` gives `stage_limit_exceeded` with causes `input-bytes-exceeded`, `token-count-exceeded`, `node-count-exceeded`, `edge-count-exceeded`, `occurrence-count-exceeded`, `diagnostic-count-exceeded`, `work-budget-exceeded` and `rational-bits-exceeded` for its eight variants, and a `LimitExceeded` gives its kind's code and carries its setting name. | Test |
| FR-096-AC-3 | S1 over a function body of `not`×8 `a`, with `s1.nodes` one below the unit's syntax-node count, returns `stage_limit_exceeded`/`node-count-exceeded` with that bound, the count reached and setting `s1.nodes`, at the region S1's diagnostic names under the unit's `RawSourceRef`; S2 over the same body, parsed at the default S1 limits, builds its form. | Test |
| FR-096-AC-4 | A declaration whose preimage input bytes exceed a configured bound `B` returns `StageFailure::Limit` with kind input bytes, bound `B`, actual equal to the measured bytes, and `Locus::Region` over the declaration's span. The same limit reached for an FR-151 synthesized function carries no locus. | Test |
| FR-096-AC-5 | A declaration whose work charge is denied by a work budget `W` returns `StageFailure::Limit` with kind work budget, bound `W`, actual equal to the spend the denied charge would have reached, and `Locus::Region` over the declaration's span. | Test |
| FR-096-AC-6 | A family refusal of `lookup<T>(p, r) absent refused` with no member for `r` builds a `RefusalRecord` with code `invalid_runtime_input`/`absent-key`, category refusal, fields `binding` and `key` naming the population binding and the requested key, and `Locus::Region` over the span of the `lookup` expression. An `Evaluation` whose `location` is `None` builds a record with no locus. | Test |
| FR-096-AC-7 | For each `CatalogCoded` cause in the key table (every row but the thirteen kernel `Refusal` rows, which `kernel_refusal_record` maps and AC-8 checks), `catalog_fields()` holds exactly the keys the table lists for it. | Test |
| FR-096-AC-8 | For each of the thirteen kernel causes in the key table, a `RefusalRecord` built from an S6a `Evaluation` whose outcome is that kernel `Refused` carries the table's code and cause, category refusal, exactly the table's field keys and the evaluation's resolved locus, and `Refusal::code()` and `Refusal::cause()` return the same code and cause. The fields are spelled exactly: `IntegerOutOfDomain` for target `Int[-5, 9]` gives `expected` `Int[-5, 9]`; `DecimalOutOfDomain` for `Decimal[-100, 100; 0, 2]` gives `expected` `Decimal[-100, 100; 0, 2]`; `RationalOutOfDomain` for `Rational[-9, 9; 1, 9]` gives `expected` `Rational[-9, 9; 1, 9]`; `TextLengthOutOfDomain` for `Text[1, 8; nfc]` gives `expected` `Text[1, 8; nfc]`; `InexactDecimal` for an integer target `Int[0, 9]` gives `expected` `Int[0, 9]`; `IeeeNotExact` for a `binary32` result whose `nearest-even` flags are inexact and overflow gives `expected` `binary32` and `flags` `overflow,inexact`; `IeeeNanPayloadNotRepresentable` for a `binary64` to `binary32` conversion gives `expected` `binary32` and `actual` `binary64`. A kernel `CheckedInvariant` builds no record. | Test |
| FR-096-AC-9 | The I2 reader, given bytes whose `contract_version` is `filament.checked-package/v2`, returns `StageFailure::Refused` with code `unknown_wire`/`unsupported-wire`, `actual` `filament.checked-package/v2`, `expected` `filament.checked-package/v3`, and `Locus::Artifact` whose pointer is `/contract_version`. Given bytes that are not JSON, it refuses with no locus. A refusal IR reports at a value, such as a `package_id` of the wrong domain, is located at `Locus::Artifact` with the pointer of that value. | Test |
| FR-096-AC-10 | The I2 reader, given a v3 wire whose graph has more nodes than its node bound `B`, returns `StageFailure::Limit` with kind node count, bound `B`, IR's consumed counter as actual, and `Locus::Artifact` with the pointer IR reports. The same holds for IR's edge, occurrence, diagnostic and work limits, each with its own kind. Given bytes longer than its artifact byte ceiling, it returns kind input bytes with no locus. | Test |
| FR-096-AC-11 | A function whose body is the source text `not not not true` (four expression nodes), parsed under a unit reference so its forms carry spans and checked through `ValueFunctionFamily::check` with `CheckingLimits` node limit 3, returns `StageFailure::Limit` with kind node count, bound 3, actual 4, setting `s3.nodes`, and `Locus::Region` over the span of the node whose entry failed, reported as `stage_limit_exceeded`/`node-count-exceeded`. With node limit 4 and nothing else changed, it returns no limit. The same stop inside an FR-151 synthesized function carries no locus. | Test |
| FR-096-AC-12 | Exactly `Code::RuntimeInvariant`, the code of `InternalFault` (T-4), and `Code::OutputFailure` ([FR-286-AC-23](FR-286-serialize-every-outcome-as-one-json-outcome-document.md)) have the O-16 internal-failure category and resolve to FR-301 exit status 30 (tool failure) through the category's FR-285 exit code; every other `Code` resolves to 20, 21 or 22. A native `run` whose evaluation refuses with `runtime_invariant` exits 30. A report holding a `runtime_invariant` or `output-failure` diagnostic beside invalid, unsupported or incomplete ones exits 30. | Test |
| FR-096-AC-13 | A kernel `DivisionOutOfDomain` for consumer domain `Int[0, 9]` builds a record with `expected` `Int[0, 9]` and cause `quotient-outside-domain` when the exposed member is the quotient and `remainder-outside-domain` when it is the remainder. | Test |
| FR-096-AC-14 | With `type Small = Int[0, 3]` checked under `CheckMode::Kernel`, S6a evaluation of `sum<Small>(x in q: x)` for `q` of `Sequence<Int[0, 3]>[0, 2]` holding `2, 2` returns `FamilyOutcome::Evaluated(Outcome::Undefined(Undefined::SumOutOfDomain))`, located at the `sum` node, with no refusal record and no charge after `integer-arithmetic.arithmetic`; it is not `Outcome::Refused(Refusal::IntegerOutOfDomain)`. The same `sum` for `q` holding `1, 2` completes with `3`. `sum<Small>(x in q: x)` for `q` of `Sequence<Int[0, 9]>[0, 2]` holding `5, 0` returns the same undefined outcome, located at the summand node, with no addition. | Test |
| FR-096-AC-15 | An S6a evaluation of `not x` for `x: Boolean`, called through `fsl_semantics::check::ValueFunctionFamily::evaluate` with an Integer argument that admission would have refused, returns `Err(InternalFault)` naming stage `S6a` and invariant `boolean-value-expected` (category internal failure, code `runtime_invariant`), with no synthetic kernel cause, Evaluation or refusal record. | Test |
| FR-096-AC-16 | A lowering work-budget stop -- the shared work meter denying a per-node charge past a declaration's own precheck -- is a `SemanticCheckRefusal`/`stage_limit_exceeded` with kind work budget, `region: None` on its `StageLimitCause`, and `DeclarationRegions::refusal_region` resolving to the specific node whose lowering charge crossed the bound, not the declaration span. | Test |
| FR-096-AC-17 | Two declarations `g1`, `g2`, each with an individually-under-bound node count, checked together under a package-wide node bound one past `g1`'s own count: `g1` types fully, and `Typer`'s package-wide counter, seeded from `g1`'s final count, crosses the bound partway through `g2`'s own body walk -- a `SemanticCheckRefusal`/`stage_limit_exceeded` with kind node count located at the specific node of `g2` where the running count passed the bound, never at either declaration's span. | Test |
| FR-096-AC-18 | The I2 reader, given a v3 wire whose bytes are valid JSON for a valid envelope but carry one space after the opening brace, refuses with the native code `noncanonical_wire`, not `invalid_package`. | Test |
| FR-096-AC-19 | For each typed kernel CheckedInvariantCause, a received CheckedInvariant at S6a returns an InternalFault with stage `S6a`, invariant `checked-program-invariant` and the identical typed cause payload as accessible provenance through public call, public evaluate and replay fault mappings; kernel code and cause accessors remain absent. | Test |
| FR-096-AC-20 | A unit compiled with `body sizeA ... { 11 }`, `body sizeB ... { 22 }` and `pre preA`, `pre preB` on `A.size` and `B.size` (`B` redefining `A`), and a `pre` clause calling `size`: the body function of `A.size` resolves to the text `11` and that of `B.size` to `22`; the precondition function of `A.size` and of `B.size`, and the disjunction `B.size` takes with `A.size`, resolve to the text of `preA`, `preB` and `preB`; each of the five functions has one `generated` occurrence resolving to the same region as its body; and `compile_package` emits the unit. | Test (TC-1018) |
| FR-096-AC-21 | A received `Refusal::CheckedInvariant { cause: NativeIntegerCapacityBreach }` at S6a, located or unlocated, returns `Err(InternalFault)` with stage `S6a`, invariant `checked-program-invariant`, code `runtime_invariant`, cause `established-invariant-broken`, category internal failure, no named fields and `kernel_cause()` equal to `NativeIntegerCapacityBreach`; building a kernel refusal record from it yields none, and the paired kernel `IntegerOutOfDomain { target: Int[-5, 9] }` stop still yields the `integer_out_of_domain` record with `expected` `Int[-5, 9]`. | Test |
| FR-096-AC-22 | A partition-proof work-budget stop (FR-218-AC-30's 24-atom `choice` under the default `s3.work_units`) is a `SemanticCheckRefusal`/`stage_limit_exceeded` with kind work budget, `region: None` on its `StageLimitCause`, and `DeclarationRegions::refusal_region` resolving to the `choice`'s span, not the declaration span and not a lowering node. | Test (TC-1172) |
| FR-096-AC-23 | For a call that `CheckedPackage::call` admits over a checked function of integer, rational, decimal or collection type, every completed outcome carries a value inside the checked type of the call node, and no outcome is an `InternalFault` with code `runtime_invariant`; each outcome is completed, undefined or a typed refusal. | Test (TC-3207) |
| FR-096-AC-24 | For each package-read consumer in `fsl-package`, `fsl-replay`, `fsl-analyze` and `fsl-command`, an injected `HostAllocationFailed` after the reader admits the requested allocation ends as a host/internal failure whose message includes the stage and requested size; it produces no package refusal or package record and does not tell the user to raise a limit. The existing `body_incomplete` outcome and its closed record shape are unchanged. | Test |
| FR-096-AC-25 | For each otherwise-unused source `record`, `tuple` or `union` declaration whose member type closure contains `Float32[...]` or `Float64[...]`, lowering and package emission succeed, and every generated occurrence required to emit its declared type metadata has a non-empty source-map region covering that declaration's name. The generated occurrence does not refuse as `UnlocatedOccurrence`. | Test (TC-1091) |
| FR-096-AC-26 | A package written by S4 has the current contract version and `accounting_identity: filament.value.accounting/v2`. | Test |
| FR-096-AC-27 | Rekeying an admitted package preserves its current contract version, fixed accounting identity and lock. | Test |
| FR-096-AC-28 | Contract IR and I2 admit the same artifact with the same lock and graph. | Test |
| FR-096-AC-29 | The I2 reader refuses an absent, malformed or different root accounting identity at `/accounting_identity`. | Test |
| FR-096-AC-30 | A closure with a foreign-version or invalidly bound dependency refuses before any new package is published. | Test |
| FR-096-AC-31 | Given a current emitted package with the fixed root accounting identity, adding an `execution_accounting` row to its lock's `profile_selections` causes an I2 refusal retaining Contract IR's `MalformedWire` code at `/lock/profile_selections/{i}/role`. | Test |
| FR-096-AC-32 | Given a current emitted package with its fixed root accounting identity, adding an `accounting_policy` member causes an I2 refusal retaining Contract IR's `MalformedWire`/`InvalidValue` at `/accounting_policy`. | Test |
| FR-096-AC-33 | A package emitted by S4 contains no accounting identity in its lock's definition selections. | Test |
| FR-096-AC-34 | Given a current emitted package with the fixed root accounting identity, adding a definition selection for either `filament.value.accounting/v1` or `filament.value.accounting/v2` causes an I2 refusal retaining Contract IR's `MalformedWire`/`InvalidValue` at `/lock/definition_selections/{i}/identity`. | Test |
| FR-096-AC-35 | Given a current emitted package with the fixed root accounting identity, selecting an identity in the `filament.value.accounting/` namespace in a profile or assurance-profile definition causes an I2 refusal retaining Contract IR's `MalformedWire`/`InvalidValue` at `/lock/profile_selections/{i}/definition/identity`. | Test |
| FR-096-AC-36 | Given a current emitted package with the fixed root accounting identity, selecting an identity in the `filament.value.accounting/` namespace as the edition definition causes an I2 refusal retaining Contract IR's `MalformedWire`/`InvalidValue` at `/lock/edition/definition/identity`. | Test |

The fourth
no-region case (a span the map splits) is backed directly against the
resolver; no production caller builds a multi-segment C-21 map today, so
that path is untested by any end-to-end flow. No production caller sets
`embedding` yet either: `fsl-source`'s own document map
(`fsl-source/src/lib.rs` ~304-344) does not reach the FR-091 assembler, so
a real Markdown-embedded unit still resolves under its own body reference
until that wiring lands.

## Dependencies

- [ADR-013](../decisions/ADR-013-canonical-type-package-conversion-ownership.md)
  T-4, T-5, O-12, O-16, O-17 and O-22 (whose Implementing ticket row names
  the I2 reader as S-5b's one FSL reader); C-21; §7 slices S-4b and S-5b;
  §8 QC-28.
- [FR-001](FR-001-read-exact-source.md) AC-5 to AC-7 (slice S-4b): the
  unit's `RawSourceRef`.
- [FR-091](FR-091-produce-value-forms-and-assemble-package-declarations.md)
  AC-1, AC-9 and AC-10: the declaration and expression spans every
  check-stage locus resolves through. AC-1, AC-3 to AC-6 need them.
- [FR-062](FR-062-implement-checked-family-contract.md) AC-5 and AC-11: the
  per-declaration limits and the package node budget.
- [FR-090](FR-090-return-a-family-outcome-or-a-typed-family-refusal.md):
  `CatalogCoded`, `UndefinedCoded`, `Evaluation` and `FamilyResult`.
- The FSpec diagnostics catalog (FSpec STD-95, STD-110): its
  `token-count-exceeded`, `edge-count-exceeded`, `occurrence-count-exceeded`
  and `diagnostic-count-exceeded` causes, the ten kernel value-refusal codes
  and the `invalid_source_identity` causes `blank-label` and `empty-path`
  ([FR-001](FR-001-read-exact-source.md)).
- [NFR-011](../non-functional/NFR-011-bound-value-checking-work.md): the
  `CheckingLimits` ceilings.
- IR (`agent-ix/filament-contract-ir`, `filament-contract-model`'s
  `checked_package`, IR-281): `CheckedPackageRefusal.path` is the RFC 6901
  pointer of the value the refusal concerns, absent for a refusal at no
  value; the `UnknownContractVersion` refusal carries the contract version
  it read; and `CheckedPackageIncomplete` carries the pointer of the value
  at which the charge failed, for every limit other than `Bytes`.

## Open Questions

- **FR-096-OQ-1 (answered):** IR's `Edges`, `Occurrences` and `Diagnostics`
  limits carry `edge-count-exceeded`, `occurrence-count-exceeded` and
  `diagnostic-count-exceeded`, which `filament.native.diagnostics/v1` carries (ADR-013 QC-28, STD-95).
- **FR-096-OQ-2 (open):** `inexact_decimal`'s `expected` is the target's
  declared domain. The catalog spells a domain only with both
  bounds, so it gives no spelling for an unbounded `Integer` target of a
  unit conversion under strict `exact`. FSpec owns the ruling. FSL cannot
  reach that case today: `QuantityTarget::Integer` always carries a
  two-bounded `IntegerInterval` (`fsl-semantics/src/value/quantity.rs`,
  `convert_quantity`), and the kernel's `InexactDecimal` raise sites place
  into a `DecimalType` target, which has both bounds. An integer target is
  placed as a temporary `DecimalType` `Decimal[lo, hi; 0, 0]`; its record
  SHALL still render the declared `Int[lo, hi]`, not that placement, which
  FR-096-AC-8's `InexactDecimal` example checks.
