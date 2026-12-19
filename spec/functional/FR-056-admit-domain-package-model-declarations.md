---
id: FR-056
title: "Admit domain packages as Quire model declarations"
type: FR
relationships:
  - { target: ix://agent-ix/filament-spec-language/US-002, type: implements }
  - { target: ix://agent-ix/filament-spec-language/FR-036, type: traces_to }
  - { target: ix://agent-ix/filament-specification/AD-006, type: depends_on }
  - { target: ix://agent-ix/filament-specification/FR-149, type: depends_on }
  - { target: ix://agent-ix/filament-specification/FR-148, type: depends_on }
  - { target: ix://agent-ix/filament-specification/FR-181, type: depends_on }
  - { target: ix://agent-ix/filament-spec-language/FR-397, type: depends_on }
  - { target: ix://agent-ix/filament-specification/FR-150, type: depends_on }
  - { target: ix://agent-ix/filament-specification/FR-151, type: depends_on }
  - { target: ix://agent-ix/filament-specification/FR-152, type: depends_on }
  - { target: ix://agent-ix/filament-specification/FR-153, type: depends_on }
  - { target: ix://agent-ix/filament-specification/FR-154, type: depends_on }
  - { target: ix://agent-ix/filament-specification/FR-208, type: depends_on }
  - { target: ix://agent-ix/filament-specification/FR-322, type: depends_on }
  - { target: ix://agent-ix/filament-spec-language/FR-359, type: depends_on }
  - { target: ix://agent-ix/filament-spec-language/FR-360, type: depends_on }
  - { target: ix://agent-ix/filament-specification/FR-272, type: depends_on }
  - { target: ix://agent-ix/filament-core-data/FR-142, type: depends_on }
  - { target: ix://agent-ix/filament-core-data/FR-143, type: depends_on }
  - { target: ix://agent-ix/filament-specification/FR-140, type: depends_on }
  - { target: ix://agent-ix/filament-core-data/FR-144, type: depends_on }
---
# FR-056: Admit domain packages as Quire model declarations

## Description

When a native package imports a domain package, the compiler SHALL admit that
one domain package under Quire specification FR-154 and SHALL build one Quire
model declaration for each IR node of its Semantic IR 2.0.0 document.

The domain model is declared in spec artifacts (AD-006). Each domain object is
one artifact whose object type, such as `entity`, comes from a module. Intake is
one path:

```text
spec artifact bundle
  -> quire_rs::semantic::extract_semantic with the modules' real manifests
  -> agent-ix-extraction-frontend lift (RFC 8785 JCS bytes)
  -> domain package bytes
  -> intake seam: agent-ix-semantic-ir read, FR-154 admission, declarations
  -> model linker (FR-036)
```

quire-rs is the only artifact parser, filament-core-data owns the lowering and
the IR reader, and the Quire specification owns model meaning and the Quire meaning
ids (FR-208). Generated Rust, TypeScript and Python types and Quire model
declarations come from one lowering of the same artifacts.

## Inputs

- One ModelSelection (Quire specification FR-321): the source `model`
  declaration's domain package identity. The selection carries no
  version; the model is recorded by its `model_root` node. Each selection names exactly one domain package.
- The package input: a map from domain package identity to domain package
  bytes.
- The selected `filament.model.complete/v1` definition and the Quire meaning ids
  of Quire specification FR-208.
- The caller's `ModelNormalizationLimitsV1` for model-normalization record
  and discrete visit bounds.
- For the bundle entry point: the explicit artifact inventory (paths and bytes)
  and the exact module manifests that type it, selected by module identity.
  No filesystem discovery, network retrieval or installed module
  supplies an omitted artifact.

## Outputs

The original declarations of the one ModelSelection, each keyed by (domain
package identity, IR node identity), with its
bound Quire meaning, its export records or FR-152 systems kind, and the source
artifact id and span it came from; or the located refusals and incomplete
result that FR-154 defines. The model linker
([FR-036](FR-036-link-composed-native-packages.md)) consumes only this result.

## Behavior

### Entry points

The compiler SHALL expose an intake seam that takes one ModelSelection, the
package input and limits, and SHALL read the selected bytes only through
`agent-ix-semantic-ir`.

The compiler SHALL expose a bundle entry point that runs
`quire_rs::semantic::extract_semantic` with the selected manifests, lifts the
result with `agent-ix-extraction-frontend`, and passes the lifted bytes to the
intake seam.

### Package document

The compiler SHALL parse the selected bytes once, with `filament-canonical`'s
reader. A document does not parse when its bytes are not UTF-8 or not JSON,
begin with a byte order mark, carry a lone UTF-16 surrogate escape (a
`\uD800`-`\uDFFF` escape that is not a high surrogate followed by a low
surrogate), or repeat a member name within one object (RFC 8785 requires
I-JSON, RFC 7493). A package that does not parse is refused
`invalid_model_binding`/`malformed-declaration` with no declaration admitted,
and no package identity is read from it. No digest of the document is
computed, selected, compared or recorded: the package is selected by identity
alone (FR-154).

A number with no finite IEEE 754 double value (such as `1e400`) is refused by
the reader with its RFC 6901 pointer and exact source text, and the compiler
classifies it from that text under the two cases below: `1e400`, `-1e400` and
every other whole value beyond ±2^53 refuse `inexact-integer`; `1e-400`, which
has a finite double (zero) and is not whole, refuses `inexact-number`. When the
bytes carry several reader faults, the refusal is the first one
`filament-canonical`'s read returns. `{"a":1,"a":2,"n":1e400}` refuses
`noncanonical_wire`/`inexact-integer` at `/n`, and `[1e400` refuses it at `/0`,
while `{"a":1,"a":2,"n":1e-400}` has a repeated name the reader refuses first,
so it is refused `malformed-declaration`.

A document that parses can still carry a number with no exact RFC 8785
spelling. RFC 8785 writes every number as the shortest round-trip text of
its nearest IEEE 754 double, ties to even, so a declaration reading such a
number would read a different value than the one written. A number has no exact spelling in two
cases, and the compiler SHALL decide both on the number's text, by exact
decimal reasoning over its sign, integer digits, fraction digits and
exponent, in time linear in the text's length:

- It denotes a whole value whose magnitude exceeds 2^53 (9007199254740992),
  however it is spelled: an integer past the 64-bit range such as
  `18446744073709551616`, an exponent form such as `1e20`, or a decimal form
  such as `9.007199254740993e15` (2^53 + 1). This is decided from the text
  alone, never from a parsed double or integer. 9007199254740992 and
  -9007199254740992 are not refused for it, and 9007199254740993 and
  -9007199254740993 are.
- Otherwise, the exact decimal value of its text differs from the exact
  decimal value of the text RFC 8785 writes for its nearest double: the
  shortest round-trip text, which is ECMAScript `Number::toString`'s, and
  where two shortest texts are equally close to the double, the one with the
  even last digit. That is the text filament-canonical writes for the number;
  the compiler takes it from there, not from any other formatter. The two
  texts are compared by their digits and scale, never as doubles. `0.1`,
  `1.0`, `-0` (zero has no sign) and `5e-324` are exact;
  `9007199254740993.5`, `0.1000000000000000000001` and `1e-400`, which
  underflows to zero, are not.

If the selected bytes carry such a number, then the compiler SHALL refuse
the read with `noncanonical_wire`, with cause `inexact-integer` for the first case and
`inexact-number` for the second. A number that fits both cases, as
9007199254740993 does, refuses `inexact-integer`; `inexact-number` covers
every other inexact number, and a whole number within ±2^53 is refused
under neither. The refusal carries `document_pointer`: the RFC 6901 pointer
of the first such number in document order, except that a number with no
finite double is named when the reader reaches it, before any tree exists, so
it can be named ahead of an earlier inexact number. Each member name is
escaped (`~` as `~0`, `/` as `~1`) and each array element named by its decimal
index.
The rule covers every number of the document, at any depth. The code is
FSpec FR-271's `noncanonical_wire` (its `## Values` row), and the causes and
`document_pointer` are FSpec FR-272's (the `noncanonical_wire` row of
`## Closed cause variants by code family`, and `document_pointer` in
`## Canonical cause payload contract`). This refusal comes where the
byte-limit refusal does, after
FR-154's check 2: admission refuses such bytes
`noncanonical_wire` with the same cause and pointer, never
`wrong-model-selection`, as
filament-contract-ir FR-038-AC-93 refuses a selected model document.

Declarations read an integer exactly as written.

If the selected bytes exceed the intake byte limit (`intake.input_bytes`),
then the compiler SHALL refuse the package with
`resource_exhausted`/`intake-limit-exceeded`, naming the limit, its bound and
its setting. A document of any nesting depth is read through
`filament-canonical`'s shared reader and judged on its content
([FR-260](FR-260-admit-semantic-ir-documents-at-any-depth.md)).
This refusal comes after FR-154's check 2.

If reading the selected bytes cannot reserve
memory, then the compiler SHALL refuse the package with
`resource_exhausted`/`allocation-failed`, carrying the size in bytes of the
reservation that failed
([FR-259](FR-259-encode-identities-and-read-json-through-filament-canonical-at-any-depth.md)
B6). It names no limit and no setting, and comes where the byte-limit
refusal does.

### Admission

The compiler SHALL apply FR-154's admission checks in FR-154's order before
reading any declaration: `missing_import`/`missing-selection` (no package is
supplied for the selection's identity) and
`invalid_model_binding`/`wrong-model-selection` (the package's own identity
differs from the selection's). The compiler compares no version and no
document content.

If `agent-ix-semantic-ir` refuses the selected bytes, then the compiler SHALL end
intake with no declaration and SHALL retain every reader diagnostic with its IR
node, artifact id and span.

The compiler SHALL keep the refusals of one intake as one ordered list, the
**intake order**: for a document the reader refuses, one refusal for each
retained reader diagnostic in the order the reader reports them; for a
document the reader admits, the compiler's own intake refusals in FR-154's
declaration refusal order (node order, and within one node FR-154's table
order). The two never mix, because a reader refusal ends intake before any
intake check runs. Each retained reader diagnostic uses the refusal mapping
in FR-154: an
unresolved package reference is `missing_declaration`/`missing-name`, an
unsupported declaration form is `unsupported_construct`/`declaration-form`,
and a malformed schema or declaration is
`invalid_model_binding`/`malformed-declaration`. A `DUPLICATE_IDENTITY`
diagnostic is `invalid_model_binding`/`conflicting-binding` (FR-512). A
further reader diagnostic on the member a `DUPLICATE_IDENTITY`
covers, such as `DUPLICATE_PARAM`, is reader detail of that refusal and not a
refusal of its own (FR-056-AC-19): it is not a list entry, and its text is a
further line of that refusal's message.

Every report built from the list SHALL carry each entry: FR-286's outcome
document writes each kept refusal as its own entry of `diagnostics`, in
intake order, and the refusal's human message joins the entries' messages one
per line in the same order, as a source refusal's message joins its source
diagnostics. Each entry's `locus` is the region of the unit's `model`
declaration that selected the package, the one source position a package
refusal has, and its message names the reader diagnostic code or the intake
check, the IR node identity and the JSON pointer into the package document,
so entries on different members differ by their message; its `details` is
`null` (FR-286 "Diagnostic details"). No rendering of an intake or assembly
refusal SHALL keep only the first entry and count the rest (", and N more"),
because an author who fixes the first violation should not have to recompile
to learn of the second, and a tool reading the document should see every
violation. The list needs no cut marker: its length is bounded by the package
document, which intake reads under its byte limit.

The complete domain-model vocabulary is not limited to the native type
spellings of FSL source grammar. The compiler SHALL retain the distinct native
types `UUID`, `Integer`, `String`, `Boolean` and `Timestamp` required by FSpec
[TC-235](ix://agent-ix/filament-specification/TC-235)'s K2 domain package.
These natives are not IR type-definition nodes. A value type `Instant`
bound to `Timestamp` SHALL resolve to that native type; binding it to `Integer`
does not satisfy an event's `Timestamp` occurrence-field requirement under
[FR-208](ix://agent-ix/filament-specification/FR-208).
The compiler SHALL NOT replace `UUID`, `String` or `Timestamp` with a local
alias or a Boolean stand-in.

### Value types bound to a native by `target`

A value type (FSpec FR-208 `filament.meaning.model.value-type/v1`) binds its
native either by `scalar` and constraints (the Integer, Text, Rational and
Decimal value types below) or by a `target` naming `ix://filament/native/<Name>`. A
value type bound by `target` is that native under its own name, exactly as an
alias whose `target` is the native is (FSpec FR-154): for every `<Name>` of
FSpec FR-154's native set, a field, an operation parameter, an operation
result, a tuple position, a variant case payload, a sequence `items`, a map
`keys` or `values`, an option `inner` and a `reference` `target` typed by the
value type SHALL have the type, the admission and the refusals that the same
position typed `ix://filament/native/<Name>` has. In particular:

- `Boolean`, `Integer`, `String`, `UUID`, `Timestamp`, `Bytes` and
  `JsonObject` give the native type of FSpec FR-322 "Model-owned members", and
  `Float32` and `Float64` give the strict `exact` float type of "Float model
  members" below. The value type and its native are one type: a value of one
  fills a slot of the other and the two compare under the native's equality.
- `Text`, `Rational` and `Decimal` give no checked type: the member is
  admitted and every use of it refuses `ill_typed`/`operator-ineligible`, as
  for a member typed by the bare native (FR-056-AC-43), naming the member's
  node and typed member path. Bounds and a profile come only from the
  `scalar`-and-constraints form, so a `target` adds none. A Decimal is typed
  only through a filament-core-data decimal policy ("Decimal value types"
  below). filament-core-data FR-144 admits that policy on a field, an
  operation parameter, a type of kind `alias` or a value type whose `scalar`
  is `decimal`, never on a `target`-bound value type. Its decimal walk also
  does not pass through a `target`-bound value type. So a `target`-bound
  Decimal value type stays without a type, and an alias of
  `ix://filament/native/Decimal` carrying a policy is the typed spelling.
- `Clock` makes the value type an alias of the clock type. It builds no type
  declaration and holds no data value. A member typed by it is a clock member
  with FSpec FR-154's clock member shape and FR-230's clock place semantics
  (presence `optional` is a guarded `Option<Clock>` place, a multiplicity
  other than `[1, 1]` a clock collection), a tuple position or variant payload
  typed by it is a clock position or clock payload (FR-056-AC-25), a
  `reference` whose `target` is it is `Reference<Clock>`, and an option
  `inner` or a map `keys` naming it refuses as one naming
  `ix://filament/native/Clock` does (FSpec FR-154-AC-40, FSpec FR-154 "Map
  types"). A `max` or `min` constraint whose `appliesTo` is the value type is
  a clock constraint on that type (FR-230 "Clock constraints on a type"):
  `max` bounds every clock place the value type types and `min` refuses
  `invalid_timed_model`/`time-invariant-shape`. Any other constraint keyword
  on it refuses `invalid_model_binding`/`malformed-declaration` at the
  constraint.

Apart from the clock constraints above, a value type bound by `target` carries
no constraint. The reason for the
rule: a model has two spellings of a named native, the alias and the
`target`-bound value type, and the same native SHALL NOT get two meanings from
them. A clock-bound value type is admitted as a clock
alias rather than refused because timed models already declare clock places
through an alias of `Clock` (FR-230-AC-16), and refusing the second spelling
would refuse a model the first one checks.

### K2 canonical native String, UUID and Timestamp payloads

The following representation choices define the K2 String, UUID and Timestamp
capabilities. They are selected here, not inferred from earlier native-name
admission or from a JSON string's shape. Each is a distinct native type and
value kind in the shared kernel. A caller supplies the canonical payload;
the kernel validates it before constructing a typed value. Every Unicode
scalar sequence is a valid String payload; unlike UUID and Timestamp, String
has no narrower canonical payload grammar.

| Native | Payload and single accepted text form | Closed wire object |
| --- | --- | --- |
| `String` | Any Unicode scalar sequence, with no normalization or case folding. Its single accepted text form is a JSON string under RFC 8259 encoded as UTF-8; lone surrogate code points are not Unicode scalar values and are refused. The empty string is valid. | `{"kind":"string","text":"..."}` |
| `UUID` | Exactly 128 opaque bits, rendered as 32 lowercase ASCII hexadecimal digits in groups `8-4-4-4-12`, with four ASCII hyphens. The bits are decoded left to right, most-significant octet first. | `{"kind":"uuid","text":"00112233-4455-6677-8899-aabbccddeeff"}` |
| `Timestamp` | An exact signed count of nanoseconds on the POSIX epoch scale, epoch `1970-01-01T00:00:00Z`, one unit = one billionth of a POSIX second, inclusive domain `-170141183460469231731687303715884105728` through `170141183460469231731687303715884105727` (signed 128-bit). Its text is ASCII `0` or an optional `-` followed by a nonzero digit and zero or more digits. | `{"kind":"timestamp","nanoseconds":"0"}` |

UUID admission SHALL accept every 128-bit payload, including Nil (all zero)
and Max (all one); version and variant bits are retained, not restricted,
rewritten or interpreted. This is an opaque identifier capability, not a UUID
generator or a claim that the bits were generated by a particular algorithm.
[RFC 9562 §4](https://www.rfc-editor.org/rfc/rfc9562.html#section-4) supplies
the 128-bit layout and hex-and-hyphen text structure and permits mixed case;
lowercase-only admission and the opaque bit policy are this contract's
choices, consistent with its
[§6.12 opacity guidance](https://www.rfc-editor.org/rfc/rfc9562.html#section-6.12).

Timestamp `0`, `1` and `-1` denote the epoch, one nanosecond after it and one
nanosecond before it. Negative counts are an explicit extension of the epoch
coordinate to earlier values. The scale counts each day as 86400 seconds,
without leap-second coordinates, following the
[POSIX seconds-since-epoch basis](https://pubs.opengroup.org/onlinepubs/9799919799/basedefs/V1_chap04.html).
Nanosecond resolution and the signed-128 domain are this contract's choices;
they grant no arithmetic, chronological ordering, clock accuracy, calendar
conversion or timezone capability. The payload has no offset, timezone,
calendar fields or precision selector. Calendar text, including RFC 3339
timestamps, is not an alternative accepted form.

Native String equality compares the exact Unicode scalar sequence; it does
not normalize or case-fold. Its type-owned key is the UTF-8 encoding of that
sequence, ordered bytewise with a proper prefix first. The sequence's UTF-8
bytes are the variable portion of its typed result size; it uses the
existing value-size path and adds no separate limit. An empty String
has zero variable payload bytes. The closed String wire object has exactly
`kind` and `text`; `text` is the decoded scalar sequence, and the selected
canonical JSON serializer determines member order and JSON escape spelling.
String equality and key ordering do not authorize arithmetic, concatenation,
or general relational operators.

The wire objects have exactly the displayed members and tags. Object-member
order is determined by the enclosing selected canonical JSON serializer,
not by these examples. For UUID and Timestamp, each payload string's decoded
ASCII content is the single literal form. For String, the decoded Unicode
scalar sequence is the payload. JSON escape choices belong to the enclosing
serializer, not to kernel payload admission. FSL owns decoding and validation
of the closed JSON envelope and passes only the decoded canonical-payload
text to filament-exact; the kernel owns no JSON parser or envelope-member checks.

Kernel admission SHALL return its `ConstructionRefusal` at `Component::Value`
with one of three distinct typed `ConstructionCause` classes: noncanonical
UUID payload, noncanonical Timestamp payload, or canonical Timestamp payload
outside the signed-128 domain. These correspond to `noncanonical-payload`
for the first two classes and `payload-out-of-domain` for the third in the
controls below. IR-704 owns the Rust variant spellings. They extend
filament-exact's own construction cause type, not the separate declaration-aware
construction cause type of filament-semantic-value. A refusal produces no value;
noncanonical text takes precedence over the range check.

The FSL runtime-input adapter SHALL map malformed JSON, missing, duplicate or
unknown envelope members to the existing `invalid_runtime_input` causes
`malformed-json`, `missing-member`, `duplicate-member` or `unknown-member`.
It SHALL map a non-string payload or wrong native value kind to
`invalid_runtime_input`/`wrong-value-kind`, and an invalid tag or any of the
three kernel payload refusals to `invalid_runtime_input`/`invalid-value`.
Every diagnostic retains the actual input path under
[FR-272](ix://agent-ix/filament-specification/FR-272)'s runtime-input cause row.
The adapter matches the typed kernel cause exhaustively, as
[ADR-012](../decisions/ADR-012-semantic-family-extension-contracts.md)'s
structured outcome boundary requires; kernel construction classes are not
new FSL catalog codes or causes. In particular, `noncanonical_wire`'s
`inexact-integer` and `inexact-number` cover JSON numbers, not these payloads.
Envelope failures refuse before kernel payload admission, with no repaired
value. No path normalizes alternate spellings, truncates, rounds, wraps or
uses a floating-point intermediate.

UUID uppercase or mixed-case hex, absent or misplaced hyphens, braces, a URN
prefix, whitespace, non-ASCII digits, invalid hex and wrong length are
noncanonical. Timestamp `-0`, `+1`, `01`, `-01`, empty text, whitespace,
non-ASCII digits, fractional or exponent forms and calendar/offset text are
noncanonical. A bare JSON number is not a payload, even for zero.

Within one native kind, equality SHALL compare the canonical payload content.
Its type-owned key is that same content, compared bytewise with a proper
prefix first, extending
[FR-144](ix://agent-ix/filament-specification/FR-144)'s equality/key invariant.
For String the key bytes are UTF-8; for UUID and Timestamp this key order is
deliberately a representation order, not chronological order. String, UUID
and Timestamp have distinct type identities; cross-kind equality, including
a String and a UUID with identical-looking text, refuses without a Boolean or
coercion.
[FR-149](ix://agent-ix/filament-specification/FR-149) owns the typed equality
matrix and schedule. A key does not authorize `<`, `<=`, `>` or `>=`.

filament-exact owns distinct native type/value identity, caller-text admission,
typed invalid-payload refusal, equality and keys. FSL owns the JSON envelope
and its diagnostic mapping, and binding K2's
`Instant` to `Timestamp` and refusing its substitution by `Integer` under the
event occurrence-field rule. Payload admission grants no model admission,
source identity or package authority. Record subtype conformance remains the
shared-value/FSL integration obligation stated below.

### Checked native String and UUID leaves

At the complete-V1 model-assembly boundary, a field typed by native `String`
SHALL have the distinct checked value type `String`, and a field typed by
native `UUID` SHALL have the distinct checked value type `UUID`. Both are
first-class value leaves, not `Reference` types. The `UUID` leaf uses the
canonical 128-bit payload and lowercase text form defined above. Native
`String` is a Unicode scalar sequence with no `TextProfile`, length bound,
normalization or case folding; it is not `Text[min, max; profile]` and does
not inherit any `Text` comparison rule. Two `String` values are equal exactly
when their Unicode scalar sequences are identical, so canonically equivalent
but differently normalized sequences remain unequal. A `UUID` value is equal
exactly when its 128 payload bits are equal, as already defined for the
canonical UUID leaf. Cross-type `String`/`UUID` equality is ill-typed and
does not coerce either operand.

Checked type display SHALL identify these leaves as `String` and `UUID`,
distinct from `Text` and `Reference`. A UUID value display SHALL use its
canonical lowercase `8-4-4-4-12` text. A String value display SHALL preserve
its exact scalar sequence using the existing value-display escaping; it
SHALL NOT normalize, case-fold or truncate it. These checked leaves add no
FSL source type constructor and change none of this requirement's intake
native-name rules; the unit-language names for them are under "Unit-language
equality on native String, UUID and Timestamp" below.

The binding is exercised by FSpec
[TC-235](ix://agent-ix/filament-specification/TC-235)'s native fields:
`Money.currency` is `String`, and `Order.order_id`,
`OrderPlaced.order_id` and `Fulfilment.correlation_id` are `UUID`. A native
field of either type therefore has a checked leaf rather than refusing as an
unsupported model member. A separate profile-bounded `Text` field remains a
`Text` value type.

### Unit-language equality on native String, UUID and Timestamp

A field typed by native `Timestamp` SHALL have the distinct checked value type
`Timestamp`, as `String` and `UUID` do above. In the unit language, `=` and
`!=` SHALL admit two operands of the same one native type `String`, `UUID` or
`Timestamp`, whether each operand is a parameter, a field read, a call result
or a `let` binding, and the application SHALL have the result type `Boolean`.
`!=` is the negation of `=`. Equality is reflexive, symmetric and transitive.
The rule is equality only: it adds no ordering and no arithmetic. A literal of
these types (FR-091, "Native scalar literals") is an operand like any other,
with the type its form fixes, so `x = "abc"` compares by the rows below.

| Native | `=` is true exactly when | Source |
| --- | --- | --- |
| `String` | the two Unicode scalar sequences are identical; no normalization, case folding or truncation applies, and `Text` profiles do not apply | the payload table and String paragraph above |
| `UUID` | the two 128-bit payloads are equal. Text spelling never reaches the operator: a case variant, hyphenless, braced or `urn:uuid:` spelling is refused before any value exists, as `invalid_runtime_input`/`invalid-value` at a unit input by the runtime-input adapter above, over the kernel's `noncanonical-payload` class | the payload table above; FSpec FR-149-AC-14 |
| `Timestamp` | the two signed 128-bit nanosecond counts are equal. No timezone, calendar, offset or precision conversion applies, and counts `0` and `1` are unequal | the payload table above; FSpec FR-149-AC-14 |

Comparing operands of two different types refuses
`ill_typed`/`type-mismatch` at the comparison (FSpec FR-149-AC-15) and yields no
Boolean and no coercion. This covers `String` against `UUID` or `Timestamp`, `UUID`
against `Timestamp`, and each native against `Text`, `Integer`, `Reference`
or any other type, including a `String` that holds a UUID's canonical text.
The operators `<`, `<=`, `>` and `>=` over two operands of one of these types
refuse `ill_typed`/`operator-ineligible` before operator evaluation (FSpec
FR-149-AC-16);
a key order is a representation order and creates no ordering capability.
Structural equality over an option, record, tuple, union or collection that
holds these types compares each leaf by the rows above and adds no `Text`
leaf.

The checked package lowers each admitted comparison to the native-scalar
equality identities of FSpec FR-322, as FR-093 states. FSpec FR-322 and
FR-149 own the identities, the canonical equality and the refusal causes
named here; this requirement states only that the unit language admits them.

### The explicit Text constructor

A `Text` value is written in source only as `Text("...")` (FR-091, "Native
scalar literals"); there is no implicit conversion from `String` to `Text`, and
FR-056-AC-41 stands: a quoted literal never changes type to fit its slot. The
constructor takes one quoted text literal and has the type `Text[min, max;
profile]` that its position expects: the declared type of the position it
fills, namely the declared result type of the function whose body it is, a
declared parameter or record field type, or the type of the other operand of
`=` or `!=`. It has no type of its own, so a position with no declared
`Text[..]` type refuses it.

The value is the retained sequence of the argument under the slot's profile, as
the Text paragraph above states it: the decoded scalar sequence itself under
`unicode-scalars`, its normalization under `nfc`, `nfd`, `nfkc` and `nfkd`
(FSpec FR-141), and its UTF-8 bytes under `binary-utf8`. Normalization is
total, so it is applied and never refused: `Text("\u00e9")` and
`Text("e\u0301")` over a `Text[..; nfc]` slot are one value, the single scalar
U+00E9, and compare equal there, while over a `unicode-scalars` slot they are
two values. The domain is decided on the retained sequence and never repairs
it: a retained length outside `[min, max]` (the scalar count, or the byte count
under `binary-utf8`) refuses at check time with the typed cause
`TextLiteralOutsideBounds`, code `ill_typed`/`type-mismatch`, naming the
argument as written, the slot's bounds and profile, the retained length and the
span of the call. A
value that the kernel produces outside the domain stays `text_length_out_of_domain`
(FR-100); the constructor's check-time refusal is the static case of the same
domain.

### K2 admission and composite boundary

This vocabulary requirement does not bypass the reader or change FR-154's
admission order. A reader refusal ends intake before declaration binding or
normalization, and a declaration refusal ends intake before later phases.
K2 retains its package version `1`, its unused `population` construct and its
`Instant` binding to `Timestamp`; changing these inputs is not evidence of
K2 admission. Reader contract alignment belongs to filament-core-data;
distinct UUID and Timestamp kernel capabilities belong to filament-exact.

When a record value type specializes another record value type, the compiler
SHALL preserve FR-208's effective fields, inherited invariants and ancestor
conformance. A subtype value is accepted wherever its ancestor is the declared
field, parameter or result type. Equality compares the most-specific type and
every effective field, so a subtype value is unequal to a value of a proper
ancestor. FR-359 states how check, evaluation and replay type, read, compare
and store that value, including as an `Option` payload and a collection
element. Cross-meaning supertypes and specialization cycles retain FR-208's
named refusals. An object reference or a Boolean stand-in is not a record value.

The reader owns resolution of each module-qualified
`kind` through the document's embedded `constructs` table.

If the reader reports an IR node whose `kind` names no entry of the `constructs`
table, then the compiler SHALL refuse that node with
`invalid_model_binding`/`malformed-declaration`, retaining the IR node identity,
the artifact id and the span, reported in FR-154's declaration refusal order:
node order, and within one node every failing check in FR-154's table order,
the object id check first.

### Meaning binding

The compiler SHALL bind each IR type definition and population node to a Quire
meaning by the exact `meaning` id of its construct, as Quire specification
FR-208 lists, and SHALL NOT
select a meaning by kind name, module, shape or members.

If a construct has no `meaning`, or a `meaning` that is not an FR-208 value, then
the compiler SHALL refuse each IR node of that kind with
`invalid_model_binding`/`malformed-declaration` (FR-154-AC-7), retaining the
meaning id when present, the module-qualified kind, the IR node identity, the
artifact id and the span.

If an IR node is not valid for its construct's meaning under FR-154's construct
validity rule, then the compiler SHALL refuse it with
`invalid_model_binding`/`malformed-declaration`.

The compiler SHALL derive type export records from the bound meaning as this
table fixes:

| Construct meaning | Export records |
| --- | --- |
| `filament.meaning.model.object-type/v1` | one `object` |
| `filament.meaning.model.value-type/v1` | one `scalar` naming the value type and its bound native value type |
| `filament.meaning.model.record-value-type/v1` | one `record` naming the most-specific record value type and its effective fields; no object identity or reference export |
| `filament.meaning.model.variant-type/v1` | one `enum` naming the type and its cases, one `variant` per case ("Variant types" below) |
| `filament.meaning.model.population/v1` | one `population` |
| `filament.meaning.systems.interface/v1`, `filament.meaning.systems.part/v1`, `filament.meaning.systems.port/v1`, `filament.meaning.systems.connection/v1`, `filament.meaning.systems.allocation/v1` | none; the node binds to its FR-152 kind |

The compiler SHALL derive member export records from each type's members, which
carry no meaning id: one `field` per field member, one `reference` per field
member whose type is an object type, one `operation` per operation member and
one `relationship` per relationship member.

Intake SHALL retain each record value type's declaration key, supertypes,
effective fields, presence, multiplicity and invariant clauses in the type
environment. A field, operation parameter or result whose `typeRef` names a
record value type SHALL use that record's value type directly, applying its
declared presence and multiplicity in the same order as FSpec FR-322's
"Model-owned members" step 4. The record keeps its most-specific type at
runtime; a subtype conforms to its record ancestors under FR-208. A record
value, and any member whose `typeRef` names a record value type, carries that
value directly without object identity or a `Reference<T>` wrapper. A record's
field whose `typeRef` names an object type retains its object-reference type.
Intake SHALL reject a `typeRef` to another business-model meaning
under FR-154 before assembly, retaining that named refusal.

A clause, field, operation parameter or operation result may name a declaration
bound to `filament.meaning.model.variant-type/v1`; FR-360 states its admission,
typing, equality and replay. Intake admits and exports the declaration under
"Variant types" whether or not anything names it.

The compiler SHALL key each `relationship` export by its owner's declaration
identity and its declared name, with its `sourceSpan` as the export locus. For
an admitted inline relationship whose canonical identity is
`ix://<package>/relationship/<Owner>-<name>-<Target>`, the declared name is the
part obtained by removing the known declaring owner prefix and target suffix.
The compiler SHALL use those complete known names, never split the identity
on hyphens. End roles are independent navigation names and SHALL remain
unchanged. Only a name that is a valid source identifier contributes a
source-selectable export; another name is unselectable and a lookup follows
the unknown-name rule. Neither an end role nor the full canonical identity
suffix supplies an alternate relationship spelling.

If a relationship member has no declared name or no source span, then the
compiler SHALL refuse it with `invalid_model_binding`/`malformed-declaration`.

A model source span here means the original line/column position metadata.
Required-position checks SHALL inspect those original fields; they do not
require unavailable original-artifact bytes. The original declaration retains
that metadata. An API whose `LocatedSpan` requires byte offsets SHALL leave it
absent when the model supplies only line/column, never invent byte zero.

When a construct's meaning id is one of the five `filament.meaning.systems.*`
values, the compiler SHALL bind the IR node to its FR-152 kind (Interface, Part,
Port, Connection or Allocation) and SHALL apply FR-152's kind mapping,
connection and allocation rules to it.

When an IR node binds as a Port, the compiler SHALL retain its owning part,
direction, interface type and typed multiplicity.

#### Variant types

A variant type is a closed set of named cases (FR-208). In Semantic IR it is a
type definition whose construct has shape `enumeration`, with a `variants`
list (filament-core-data `semantic-ir.schema.json`, `$defs.variant`, line 715:
required `identity`, `name` of at least one character and `origin`, optional
`payloadType`). The `variants` list is read in the member order the document
gives it, and that order carries no meaning.

When a type definition binds to `filament.meaning.model.variant-type/v1`, intake
SHALL admit it as one original declaration and the compiler SHALL derive these
export records:

- one `enum`, keyed by the type's declaration identity, carrying `name` (the
  type's artifact id), `sourceSpan`, and `members`, the declared case names in
  ascending UTF-8 byte order of the name;
- one `variant` per case, keyed by the owner's declaration identity and the
  case's declared name (as FR-056 keys a `relationship`), carrying `case` (the
  case name), the owner `enum` key, and the case's `sourceSpan` as export
  locus.

The export field names follow FSpec FR-141's enum identity, which calls the
case list `members` and the case `case`. FSL defines no other export
vocabulary for these records.

The compiler SHALL compare case names as exact UTF-8 byte sequences; letter
case is kept, so `Gold` and `gold` are distinct cases. A resolving, admitted
`payloadType` makes the variant type a union composite whose members are these
cases; a case with no `payloadType` has no payload positions. A payload type
that does not resolve, or resolves to a type outside the admitted value-type
family, retains FR-154's `unsupported_construct`/`declaration-form` refusal at
the case's `Variant.payloadType` member. The declaration identity
of a case node is FR-154's variant slot,
`ix://<package identity>/variant/<Name>-<value>`, and the compiler SHALL NOT
use it as the `variant` export key. Two variant types may declare the same case
name, because their owners differ. A case has no value or ordinal; when it
declares a payload, the intake record retains its resolved type for union
assembly. The compiler SHALL derive the order of `members` from the names
alone, so reordering the `variants` list changes no key, export or ordering.

For the case node identity, FSL SHALL slug the case name by retaining each
ASCII alphanumeric character with its original case, replacing each nonempty
run of other characters between retained characters with one `-`, and
omitting leading/trailing separators. A name with no ASCII alphanumeric
character has no slug and is refused. The identity is
`ix://<package identity>/variant/<type artifact id>-<slug>`. FSL computes this
rule from the authored name; producer-supplied expected identities are not
accepted as evidence. This rule is independently checked against FCD's slug
function by the conformance test.

FSL implements FSpec FR-154's variant-type rows (FR-154-AC-11) and
FR-208-AC-15 for cause, node, member path and report order.

Two cases of one variant type that share one case node identity, whatever
their names, are refused first by the lift (filament-core-data FR-095:
DUPLICATE_IDENTITY, and UNSLUGGABLE_NAME for names that slug alike) or the
reader (`duplicate_identities`, semantic-ir `rules.rs:1133`). The reader
refuses the second case in `variants` order, whichever of the two is minted
correctly: with `[Gold, Silver]`, where `Silver` carries `Gold`'s identity, it
names `Silver`; with `[Silver, Gold]` it names `Gold`, the correctly minted
case, and `Silver` is not named. Either way the compiler SHALL refuse it
`invalid_model_binding`/`conflicting-binding` (FSpec FR-154: two nodes share
one identity) at the shared identity `.../variant/Tier-Gold`, path `TypeDefinition.variants[i]` for `i` the
second case's position. Intake's other checks do not run for it.

Every same-identity collision of one owner is that refusal, whatever the
member kind: two fields, two operations, a field and an operation, two
parameters of one operation, and two variant cases. Each refuses
`invalid_model_binding`/`conflicting-binding` at the shared identity, with
the later member's path (`TypeDefinition.fields[j]`,
`TypeDefinition.operations[k]`, `TypeDefinition.operations[k].params[s]`,
`TypeDefinition.variants[i]`), as a clause, state, transition or step is
(FR-208-AC-5, FR-208-AC-6).

A member's `typeRef` may name a declaration bound to
`filament.meaning.model.variant-type/v1`: FR-360 states how intake admits it and
how the assembler types it. A `typeRef` that names a variant type whose own
declaration is refused raises no refusal of its own; the package is unadmitted
with the variant type's refusals. FR-208-AC-9 and FR-154's construct validity
row keep `malformed-declaration` for a reference that names a node of any other
meaning a field may not name.

An operation parameter or result whose `typeRef` is refused as a signature value
type SHALL refuse at the operation node, never without a node. This covers every
cause: a `typeRef` naming a meaning a signature may not name (an event, state
machine, process, persistence interface, namespace or interface-featured object
type) refuses `invalid_model_binding`/`malformed-declaration`;
a `typeRef` naming no declared type, in a package that reaches normalization
without the reader, refuses `dangling_reference`/`unknown-value-type`. Each
retains the operation's node identity, its FCD origin (source artifact and
position, when the node has a source origin) and the typed member path
`Operation.params[i].typeRef` for the parameter at zero-based position `i`, or
`Operation.returns.typeRef` for the result. A `typeRef` naming a variant type is not a
cause: FR-360 admits it, and the refusal path for the other meanings is
unchanged.

A field, operation parameter or operation result `typeRef` of the form
`ix://filament/unit/<name>` names a unit of the compiling unit (FSpec FR-322
"Model-owned members" step 4; FR-322-AC-80). Intake SHALL admit it unresolved
and carry it on the member. The assembler SHALL resolve `<name>`, the unit's
qualified name, in the unit namespace of the compiling unit (FR-091). A name
that matches no unit SHALL refuse `missing_declaration`/`missing-name`, naming
the member and its typed member path. Admitting the form depends on the
semantic-IR reader accepting it (FSpec FR-208 "Field types").

The same rule holds for the other `malformed-declaration` refusals the compiler
raises at normalization on a node it holds: a relationship end naming a record
value type refuses at the relationship node, path `Relationship.source` or
`Relationship.target`; a namespace member that is itself a namespace refuses at
the namespace node, path `TypeDefinition.members[i]`; a population member type
that names a declaration of any other meaning than an object type (a record
value type, an event type, a scalar, a persistence interface and so on)
refuses at the population node, path `PopulationDefinition.members[i]`; a
member type that names no declaration stays `missing_declaration`/`missing-name`.

Every `malformed-declaration` refusal on a node, at intake and at normalization
alike, retains that node's FCD `origin` as FR-154 requires: the refusal's
artifact is the origin's source artifact. Its returned span retains original
line/column as byte-free `SourceCoordinates`; a missing complete end repeats
the start. No `LocatedSpan` or invented byte offset substitutes for those
coordinates. Both artifact and coordinates are absent when the node
has no source origin: a `generated` origin, or a package built without the
reader. The refusal keeps the origin of
the node it names, so an operation an event type declares is located at the
operation and a scalar type's bad `constraints` at the scalar type. Two
refusals carry no declaration origin by design, because no IR node exists to
name: a model selection with an empty identity (the selection is a
field of the package reference, not a declaration) and a declaration key with an
empty package or node component (the key names no node). The refusals intake
raises about the package document itself, at node `$`, likewise have no
declaration origin to retain.

##### Effective identity of a variant type

FSpec FR-208 says normalization admits a variant type as an effective type.
FR-081 states the effective-identity contract; this section applies it. For each
variant type the compiler SHALL derive, from the original declarations above:

- one effective type for the `enum` export: `owner_effective_type` null,
  `original` the type's declaration key, and one phase-2 `qualify` fact with
  inputs `[declaration]`;
- one effective member of that type per case: `owner_effective_type` the
  variant type's effective identity, `original` the case node's declaration key
  (`ix://<package identity>/variant/<Name>-<value>`, FR-154's variant slot, and
  never the `variant` export key), and one `qualify` fact with inputs
  `[declaration]`.

A variant type declares no supertype, so it has no `inherit` fact, and it has no
object universe. Its effective identity and each case's follow FR-081: the
identity depends on the keys alone, so reordering the `variants` list changes no
effective identity, entry or position; `Tier`'s `Gold` and `Level`'s `Gold`, and
`Gold` and `gold`, are distinct effective members; and no presentation field
enters any of them. The effective view lists the type among its effective types
(`type_identities`) and each case among its members, and a package with a
refused variant type has no effective view.

The assembler SHALL declare each variant type of an admitted package in the
package's type environment as `M::<artifact id>`, keyed by its effective
identity, with its cases in ascending UTF-8 byte order of their names, each
carrying its own effective identity. The declaration adds no object type to the
unit's scope; FR-360 states how source names the type and its cases.

A field, parameter or result typed by a variant type needs only this
declaration, found by the effective identity of its `typeRef` target in the
view's type identities; it needs no further record or identity. FR-360 owns
that typing. This section adds no refusal of its own: every refusal of a
variant type is typed under "Variant types" above, with its cause and
`MemberPath`.

### Declarations

The compiler SHALL build declarations under FR-154: one original declaration per
IR node, ascending by declaration key, with FR-154's declaration refusals
`invalid_model_binding`/`malformed-declaration`,
`missing_declaration`/`missing-name`, `invalid_model_binding`/`conflicting-binding`
and `invalid_model_binding`/`unpreserved-model-meaning`.

Each IR type definition, including every Part, Port, Interface, Connection and
Allocation, has identity `ix://<package identity>/<artifact id>`; the owner of a
Part or Port and the ends of a Connection or Allocation are references and
never part of identity.

A field, operation or operation-parameter member's identity is its owner's
identity, `/` and the member name (Quire specification FR-154). A relationship
member follows FR-154's relationship slot identity: it is rooted at the
package's `relationship` slot and has the form
`ix://<package identity>/relationship/<Name>-<verb>-<TargetName>` (FR-154:117-126,
FR-154-AC-9; the same canonical relationship key is retained by FR-322:665).
The relationship form is therefore not the owner/member form used by fields,
operations and operation parameters.

The artifact id of each artifact that declares a type definition or population
node is an object id under Quire specification FR-154's id rule. If an IR type definition or
population node carries an artifact id that does not match FR-154's rule, the
compiler SHALL refuse it with
`invalid_model_binding`/`malformed-declaration` under FR-154, retaining the IR
node identity, the artifact id and the span. The admitted id and identity form
are defined by FR-154; this requirement does not restate that grammar.

The compiler SHALL NOT use `title` or `displayName` in any identity, key,
ordering or resolution decision.

If any declaration refusal occurs, then the compiler SHALL report every
declaration refusal in node order and SHALL admit no declaration of the package.

The compiler SHALL count each declaration record against
`ModelNormalizationLimitsV1`'s `declaration_records` bound, in ascending
declaration-key order, after all admission checks. This is a stage-local
record count; it does not debit an evaluator or kernel work budget.

If the record-count bound is reached, the compiler SHALL return the common
stop naming `model.declaration_records`, its bound and the first attempted
record count beyond it, and SHALL admit no declaration.

The compiler SHALL produce byte-identical results for the same selection,
package input, definition and limits, whether it starts at the intake seam or
at the bundle entry point that lifts those bytes.

### Complete-V1 units (spine I1)

When a complete-V1 (`1-draft`) unit declares `model M = "<identity>";`
(identity only; FSpec shared grammar, filament-specification#510), spine intake (ADR-011 §2.1 I1) SHALL
admit that selection against the package input under this requirement, read its
records and normalize them, in the unit's declaration order, before the FR-091
assembler runs. The assembler SHALL declare each object type of the admitted
package in the package's type environment as `M::<artifact id>`, with its
declared supertypes and fields, and SHALL resolve `M::<artifact id>` and
`Reference<M::<artifact id>>` to that object type. A field is named by its
member name. A native `Boolean` or `Integer` value type, a native `Float32` or
`Float64` (strict `exact` `ValueType::Float`, "Float model members" below), an
object type (as `Reference`) and a scalar type (as its `Int[lower, upper]` or its
`Text[min, max; profile]`) are its value type.
Multiplicity `[1, 1]` gives the value type outright, and any other
multiplicity gives the collection its `ordered` and `unique` flags name,
bounded by it unless the lower bound is `0` and the upper is unbounded, in
which case the collection is unbounded too; an unbounded upper bound with a
lower bound above `0` has no kernel type (FSpec FR-322's "Model-owned
members" step 4). The field's own declared
`presence` -- never a multiplicity lower bound of `0` -- decides whether it
is optional (FSpec's `model-complete.md` Presence row): a lower bound of `0`
makes an empty collection legal, and an `optional` presence wraps the
multiplicity's own value type in `Option`. A `redefines` names the redefined
field by its owner and name.

An operation parameter carries presence as a field does. Each
`Operation.params[i]` entry has the semantic IR field shape, and intake reads
its required `presence` member under FSpec FR-154 "Operation parameter
presence": `required` and `optional` map one to one to the admitted
parameter's presence, and any other value refuses
`invalid_model_binding`/`malformed-declaration` at the operation node, path
`Operation.params[i].presence`, naming the value. The type environment gives an
`optional` parameter `Option<X>`, `X` the type its `typeRef` and multiplicity
give, so `present(p)` checks and `value(p)` carries the presence obligation
inside the operation's clauses and body; a `required` parameter is `X`. A
parameter of option value type with presence `optional` and multiplicity
`[1, 1]` is the refused `Option<Option<..>>`, at
`Operation.params[i].presence`. The model states presence on every parameter,
so intake never drops it: a call may omit only an `optional` parameter (FSpec
FR-151 "Dispatch rules"), and an invocation likewise (FR-106 check 10).

A `typeRef` under `ix://filament/native/` names a domain native value type,
including K2's natives above and the FSpec shared-grammar spellings
`Boolean`, `Integer`, `Rational`, `Decimal`, `Float32`, `Float64` and `Text`.
Admission of a domain native does not add an FSL source-grammar production.
Text is the FSpec grammar's `Text[min, max; profile]`. The model document
declares one as a **Text value type**, the form FSpec's checked-package
vectors write: a value-type definition (meaning
`filament.meaning.model.value-type/v1`) whose `scalar` is `string` and whose
`constraints` hold a `minLength`, a `maxLength` and a `format`, each once, in
any order. Each constraint's `appliesTo` is the value type itself. A bound's
`operands.value` is a non-negative JSON integer, and the `format`'s
`operands.name` is `text-profile:<profile>`. A value type is bound as `Text`
by these constraints, never by a `target` alias: a `target` alias of
`ix://filament/native/String` stays a `String`, and a `target` alias carries no
constraint. A field, parameter or result typed by a Text value type has the
value type `Text[min, max; profile]`. The profile is one of the six FSpec
FR-141 defines (`unicode-scalars`, `nfc`, `nfd`, `nfkc`, `nfkd` and
`binary-utf8`), and it selects how the text is compared, measured and
bounded, as FR-141's "Text and enumeration profiles" states.

Every row that admits or reads a Text value type depends on a change to the
semantic-IR validator: a `minLength`, `maxLength` or `format` constraint whose
`appliesTo` is a value type whose `scalar` is `string` must count as
applicable. The validator resolves that `appliesTo` to a construct
node, finds no applicable keyword and refuses `CONSTRAINT_NOT_APPLICABLE`,
which intake reports as `invalid_model_binding`/`malformed-declaration` at the
value type, so at that validator no Text value type is admitted. FSL does not
name a native type in `appliesTo` to avoid the refusal. The refusal rows that
the validator itself decides (below, and the ones that need no applicable
constraint) are reachable today.

The semantic-IR validator decides the document first and refuses a
malformed constraint as `invalid_model_binding`/`malformed-declaration` at
the value type, so a negative or non-integer bound, a `format` name that does
not match the semantic-IR pattern and a `textProfile` member on the value type (the schema admits
it only on the core `string` scalar, not on a value-type construct) and a
`textProfile` outside the six never reach the Text reader. The Text reader then refuses the first
defect in this order, each at the value type and naming what the row names:

1. a constraint whose keyword is not `minLength`, `maxLength` or `format`, or
   a `format` whose name does not begin `text-profile:`, in constraint order:
   `unsupported_construct`/`declaration-form`, naming the keyword or `format`;
2. a keyword given twice, in constraint order:
   `invalid_model_binding`/`malformed-declaration`, naming the keyword;
3. no `format`: `unsupported_construct`/`declaration-form`, naming `profile`;
4. no `minLength`, then no `maxLength`:
   `invalid_model_binding`/`malformed-declaration`, naming the keyword;
5. a profile name outside the six, or bounds outside `0 <= min <= max`: the
   document reads and no refusal is drawn here (FSpec FR-322-AC-44, TC-280
   MA-14 and MA-15). The value type is admitted with no checked type, so a
   field, parameter or result it types has no type and refuses
   `ill_typed`/`operator-ineligible` at field typing, naming the owner, the
   member and the member's `typeRef`: `Field.typeRef` for a field,
   `Operation.params[<n>].typeRef` for a parameter and
   `Operation.returns.typeRef` for a result.

A field or parameter whose `typeRef` is a native `String` and which carries a
`textProfile` member passes the validator and refuses
`unsupported_construct`/`declaration-form` at that member, naming
`textProfile`: a profile belongs to the Text value type, and FSL reads no second
spelling of it.

The Text value type's domain is every Unicode scalar sequence whose retained
length lies in `[min, max]`. The retained sequence is the scalar sequence
itself under `unicode-scalars`, its normalization under `nfc`, `nfd`, `nfkc`
and `nfkd`, and its UTF-8 bytes under `binary-utf8`; the length is the scalar
count, or the byte count under `binary-utf8`. Every surface that supplies a
value to a Text slot decides that domain on the retained sequence and never
repairs, truncates or case-folds it: a snapshot or invocation value refuses
`invalid_runtime_input`/`invalid-value` (FR-106); a replayed call argument,
`Input` assignment or `Witness` entry refuses before the call with
`WrongValueKind` (`invalid_runtime_input`) naming the parameter's position
(FR-098); a Text value that a function produces outside the domain is the
kernel's `text_length_out_of_domain`/`outside-domain` (FR-100). A state clause
compares two Text values under the profile of their declared type and builds
none. A String never enters a Text slot and a Text never enters a String slot.

A field, operation parameter or operation result whose `typeRef` is
`ix://filament/native/Text` or `ix://filament/native/Rational` names a native
that exists, and a `typeRef`
carries no parameters (FSpec FR-154). Intake SHALL admit it as it admits any
other native name, and neither intake nor the assembler raises a refusal for
it at the member or at the unit's `model` declaration. Such a member has no
checked type: its declared type is outside FSpec FR-322 "Model-owned members"
step 4's declared-type table, because `Text` needs the bounds and profile of
`Text[min, max; profile]`, which only a Text value type of the package
supplies, and `Rational` needs the bounds its FSL type form
carries, which no `typeRef` and no semantic-IR constraint carries. This holds at
every multiplicity: a collection-valued field over one of these natives has no
element type and so no collection type, and an `optional` presence gives no
`Option` type. Admitting these two `typeRef`s depends on the semantic-IR
validator's native vocabulary naming `Text` and `Rational` (FSpec
FR-208 "Field types"); a validator whose native set lacks one refuses it
first, as `invalid_model_binding`/`malformed-declaration` at the member, as it
does an undeclared native name.

A member whose `typeRef` is `ix://filament/native/Decimal` is not such a
member. Its type is read through the filament-core-data decimal policy on its
resolution walk, never through the `typeRef` name: the walk carries exactly
one policy in every document the semantic-IR validator admits, and that
policy and its bounds give the member the Decimal value type of "Decimal
value types" below. A walk with no policy never reaches the type environment,
because the validator refuses it first.

Whether such a member can be used is decided where it is used. Every
application that resolves to it SHALL refuse `ill_typed`/`operator-ineligible`
at that application, in the clause or function body that holds it, naming the
node that declares the member and its typed member path: the owning type's
node and `Field.typeRef` for a field, the operation's node and
`Operation.params[i].typeRef` or `Operation.returns.typeRef` for a parameter
or a result (as FSpec FR-154 names them). The applications are a `field`
projection of the field in any clause, including a post-state read in a
postcondition, and a call of an operation whose parameter or result is such a
member. A call refuses when its operation resolves, before any argument is
checked against a parameter; an argument is typed on its own first, as every
call argument is. A unit whose clauses make no such application is admitted
with the member present and raises nothing for it. A `modifies` entry that
names such a field is not an application and raises nothing.

Snapshot and invocation admission (FR-106) reads no value into such a member
and requires none. An object of a snapshot may omit a field that is such a
member, whatever its presence and multiplicity: admission reports no
`missing-member` for it and admits the object, which the unit's clauses can
then check, since none of them reads the field. A value supplied for such a
field, for such a parameter in an invocation's `parameters`, or as a non-null
`result` of an operation whose result is such a member, is a use: admission
SHALL refuse it `ill_typed`/`operator-ineligible` at its value path
(`populations[i].objects[j].fields.<name>`, `parameters.<name>` or `result`),
naming the member as above, before the value is read. An invocation that
omits such a parameter refuses `invalid_runtime_input`/`missing-member` as for
any other parameter. In particular an FR-106 Text value never
fills a member typed by bare `ix://filament/native/Text`: the slots a Text
value fills are a Text value type of the package. The slots an FR-106 Decimal
value fills are a Decimal value type of the package (below) and an FSL source
`Decimal[lo, hi; smin, smax; mode]` type (FR-106 "Decimal value").

If a `typeRef` names an undeclared native name, then intake SHALL refuse it with
`invalid_model_binding`/`malformed-declaration` at the member, naming the
`typeRef`.

Semantic IR numeric value sites SHALL use the encoding of filament-core-data
[FR-144](ix://agent-ix/filament-core-data/FR-144)'s Canonical spellings and
Value sites rules: every `Integer` bound operand (`min`, `max`,
`exclusiveMin`, `exclusiveMax`), default and `enumValues` item is a canonical
integer string at every magnitude, never a JSON number; every `Decimal`
value site is a canonical decimal string within its declared decimal policy,
never a JSON number. This is an IR encoding rule, not a grant of FSL support
for enumeration semantics; the Decimal semantics FSL gives a decimal subject
are those of "Decimal value types" below. A reader refusal SHALL end intake
before any declaration, retaining its diagnostics as stated above.

A scalar type bound to `Integer` gives the value type `Int[lower, upper]`
from its bounds. Each bound's operand value is an exact integer in
`i128::MIN..=i128::MAX`, the ceiling FR-091 fixes, written as a canonical
integer string (`0`, or an optional `-` followed by a nonzero digit and
zero or more digits; no leading zero, `+`, whitespace, fraction or exponent).
The small operands `"0"` and `"1000"` use the same encoding as a full
`u64`'s `"18446744073709551615"`. A JSON-number operand such as `0` or
`1000` refuses `invalid_model_binding`/`malformed-declaration` with the
reader's `agent-ix.semantic-ir.INVALID_OPERAND` diagnostic at the operand.
A whole JSON number beyond ±2^53 still refuses earlier with
`noncanonical_wire`/`inexact-integer` at its document pointer, before the
Semantic IR operand check. No absent encoding or safe-magnitude exception
authorizes JSON-number integer operands.
Intake SHALL NOT narrow a bound to a smaller width. If a bound's string is
not canonical, or its value lies outside `i128::MIN..=i128::MAX`, then
intake SHALL refuse it with `invalid_model_binding`/`malformed-declaration`
at the scalar type, naming the constraint and the written value.

This rule SHALL NOT change independently specified instance encodings,
JSON-integer counters (including multiplicities, length operands, source
positions and decimal-policy precision/scale), or `Float32`/`Float64` IR
value sites, which remain JSON numbers subject to the number rules above.
In particular, the generated safe-integer instance-wire number encoding in
filament-core-data FR-144 is distinct from its integer IR value-site encoding.

### Decimal value types

A **Decimal value type** is the checked type a filament-core-data
[FR-144](ix://agent-ix/filament-core-data/FR-144) resolution walk that
reaches decimal gives its subject. The walk starts at a field, an operation
parameter or result, a tuple position, a variant case payload, a sequence
`items`, a map `keys` or `values`, an option `inner` or a `reference` target,
follows its `typeRef` and every alias `target` (never a `target`-bound value
type), and reaches
decimal when it ends at a value type whose `scalar` is `decimal` or at
`ix://filament/native/Decimal`. Every such walk in a document the semantic-IR
validator admits passes exactly one node carrying the decimal policy
`decimal: {precision, scale}`. That node is one of:

- a value type whose `scalar` is `decimal` (the form of FSpec's planning
  fixtures, such as a state-of-charge `Soc`);
- a type of kind `alias` whose `target` chain ends at
  `ix://filament/native/Decimal` (the form filament-core-data FR-034-AC-5
  mints for a constrained Decimal field: an alias carrying the policy and the
  bounds);
- the field, operation parameter or operation `returns` itself, whose
  `typeRef` is `ix://filament/native/Decimal` (the form filament-core-data
  writes for an unconstrained Decimal field).

No other node carries a policy. filament-core-data's schema closes the member
lists of a tuple position (`identity`, `typeRef`, `origin`) and of a variant
case (`identity`, `name`, `payloadType`, `origin`), so a `decimal` member on
either is the validator's `SCHEMA_VIOLATION`. A position or payload typed
`ix://filament/native/Decimal` therefore always refuses
`DECIMAL_POLICY_MISSING`. A Decimal tuple position or variant case payload is
typed only through its `typeRef` naming a `scalar` `decimal` value type, or an
alias that carries the policy (or reaches one). The validator's walk follows a
position's or payload's `typeRef` through aliases to that policy, as it
follows a field's.

The bounds are every `min`, `max`, `exclusiveMin` and `exclusiveMax`
constraint that applies to a node of the walk (filament-core-data FR-144
"Instance wire"), whichever node holds it: the policy-carrying type, an alias
further along the walk, or the field. A member typed by `Soc` that adds its
own bound is written as an alias over `Soc` carrying the constraint and no
policy (a second policy is a conflict), and that alias's bound narrows the
range like any other. A `target`-bound value type is not on a decimal walk
and carries no policy, so it gives no Decimal value type (above).

Intake SHALL give the subject the FSpec
[FR-140](ix://agent-ix/filament-specification/FR-140) type
`Decimal[lo, hi; s, s; exact]` for policy precision `p` and scale `s`:

1. The scale bounds `smin` and `smax` are both `s`. Under FR-140 membership,
   `smin = s` lifts every value with at most `s` fraction digits to its
   coefficient at scale `s`, so `lo` and `hi` bound that coefficient, and
   `smax = s` refuses a value with more fraction digits. FR-140 also makes
   `smax` the target scale of a result, so a value computed into the slot is
   held at the policy's scale.
2. The mode is `exact`. The decimal policy has no rounding spelling, and
   FR-140 selects strict `exact` for a wire or semantic form that omits one.
   A computation that rounds into the slot therefore refuses
   `inexact_decimal`/`nonzero-discarded-digit`; a unit that needs rounding
   writes a source `convert` to a `Decimal[..]` type with that mode.
3. With no bound, `lo` is `-(10^p - 1)` and `hi` is `10^p - 1`. The policy
   admits values with at most `p - s` integer digits and at most `s` fraction
   digits, which is exactly the set whose coefficient at scale `s` has at
   most `p` digits. `p` is at most 38, so both bounds lie in the i128 range.
4. Each bound narrows its side by an exact shift to scale `s`: `min m` makes
   `lo` the larger of `lo` and `m × 10^s`; `exclusiveMin e` the larger of
   `lo` and `e × 10^s + 1`; `max M` makes `hi` the smaller of `hi` and
   `M × 10^s`; and `exclusiveMax E` the smaller of `hi` and `E × 10^s - 1`.
   The validator guarantees every bound is a value of the policy
   (filament-core-data FR-144 "Value sites"), so each shift is an exact
   integer. Intake never rounds, clamps or widens a bound, and never drops
   one. Every bound on every node of the walk applies, and on each side the
   tighter wins, so a `min` and an `exclusiveMin` on one type, or a `max` on
   the policy type and another on an alias over it, both narrow. A side with
   no bound keeps the policy's limit from step 3.

So `Soc` with policy `(5, 2)`, `min` `"0"` and `max` `"1"` is
`Decimal[0, 100; 2, 2; exact]`, and a policy `(4, 1)` with `exclusiveMin`
`"-1"` and `exclusiveMax` `"1"` is `Decimal[-9, 9; 1, 1; exact]`. An alias
`Half` over `Soc` carrying `max` `"0.5"` is `Decimal[0, 50; 2, 2; exact]`.

The subject has that type everywhere a checked type is used: in clauses and
function bodies, in FR-106 snapshot and invocation admission, which admits a
Decimal value by FR-140 membership by value, and in lowering. It is the same
type as the source form `Decimal[lo, hi; s, s; exact]` with those numbers.
In the checked package the subject lowers by FSpec FR-322 step 4's decimal
subject row (FSpec FR-322-AC-478): its type is the
`bounded_domain`/`decimal_range` node over the `scalar_type`/`decimal` node with
coefficient bounds `lo` and `hi`, `scale_min` and `scale_max` `s` and rounding
`exact`. A source annotation `Decimal[lo, hi; s, s; exact]` of the same numbers
names that same node, and a model member introduces no node of its own. A tuple
position and a variant case payload that are decimal subjects are admitted by
that row, as FSpec FR-322 "Admitted payload and position types" states. Members
whose walks give equal numbers share one type and one node.

The semantic-IR validator decides the document first. Intake SHALL report
each of the following validator refusals as
`invalid_model_binding`/`malformed-declaration` at the node the validator
names, retaining its diagnostic:

- `agent-ix.semantic-ir.DECIMAL_POLICY_MISSING`: a walk that reaches decimal
  with no policy, including a bare `ix://filament/native/Decimal` field or
  an alias of it with no policy. A `target`-bound Decimal value type is not
  such a walk: the validator admits it and its member has no type (above);
- `agent-ix.semantic-ir.DECIMAL_POLICY_CONFLICT`: a walk with two policies,
  such as a field typed `Soc` that adds its own `decimal`;
- `SCHEMA_VIOLATION`: a `precision` outside `1..=38`, a negative `scale`, or a
  `scale` above `precision`;
- a policy on a node whose walk does not reach decimal, such as a
  `target`-bound value type. filament-core-data FR-144 names this
  `SCHEMA_VIOLATION`, while its pinned validator reports
  `DECIMAL_POLICY_CONFLICT` ("a decimal policy applies only to a decimal
  subject"). The divergence is filament-core-data's, and intake reports
  whichever diagnostic the validator emits, under the same code and cause;
- `agent-ix.semantic-ir.INVALID_OPERAND`: a bound that is not a canonical
  decimal string, or not a value of the policy (`"0.001"` or `"1000"` under
  `(5, 2)`), or a JSON number. A whole JSON number beyond 2^53 refuses even
  earlier, with `noncanonical_wire`/`inexact-integer` at its pointer.

The validator's schema also refuses a `unit` member on a value type, a
`SCHEMA_VIOLATION` at that member. Intake already sets that diagnostic aside
for a value type whose `scalar` is `rational` so that the Rational reader
decides it (FR-505). Intake SHALL set it aside the same way for a value type
whose `scalar` is `decimal`, so that FSL's own refusal below decides a
decimal `unit`. The Decimal reader then refuses the first defect in this
order, at the type definition that carries the policy:

1. a `unit` member: `invalid_model_binding`/`malformed-declaration`, naming
   `unit`, because a unit-bearing exact number is a Rational value type with
   a `unit` (FR-505);
2. a constraint keyword other than `min`, `max`, `exclusiveMin` and
   `exclusiveMax`, in constraint order: `unsupported_construct`/
   `declaration-form`, naming the keyword. This includes `enumValues`.
   filament-core-data FR-144 admits `enumValues` on a decimal subject, but
   FSL refuses it, as it refuses `enumValues` on an Integer scalar type,
   because a Decimal type form has no enumerated domain;
3. a keyword given twice on one node, in constraint order (the same keyword
   on two nodes of the walk is two bounds, the tighter winning):
   `invalid_model_binding`/`malformed-declaration`, naming the keyword;
4. `lo > hi` after step 4: `invalid_model_binding`/`malformed-declaration`,
   naming `constraints` and the two coefficient bounds, because FR-140 makes
   a Decimal type with `lo > hi` ill formed. `min` `"1.5"` with `max` `"1"`
   under `(5, 2)` gives `150 > 100` and refuses. So do `exclusiveMin` `"0.99"`
   and `exclusiveMax` `"1"`, which give `100 > 99`.

No refusal admits the type or leaves a partial declaration.

A systems part, port or allocation record is model structure, not a value
type: the assembler admits it into the selected model view and adds no
type-environment declaration for it, as FR-103 states, and FR-086 classifies
and admits it.

If an admitted package declares a record the type environment does not
represent (a field whose value type or multiplicity has no kernel type, other than a member
typed by bare `Text` or `Rational`, which the paragraph on those
natives above governs), then the
assembler SHALL refuse it with
`unknown_required_feature`/`unsupported-feature` at the `model` declaration.
The assembler SHALL declare each operation of an object type, with its
parameters, result and frame effect, as [FR-103](FR-103-admit-model-operations-and-frames-on-the-spine.md)
states (as amended; operations were previously refused here).
Record value types required by K2 SHALL be represented with the native and
subtype distinctions above. Until the shared kernel and value environment
represent a required type, the assembler's explicit
`unknown_required_feature`/`unsupported-feature` result remains an unmet
capability requirement; it does not establish K2 conformance.

If a unit's `model` declaration carries any clause after its identity, then
the parser refuses it `invalid_syntax`/`unexpected-token` at that token: the
grammar admits nothing after the identity. If a selection does not
admit, spine intake SHALL refuse with the FR-154 refusal's code at the
declaration. If a type name names no object type of an admitted package, then
the assembler SHALL refuse it with `missing_declaration` at the name.

### Float model members

A field, an operation parameter, an operation result, a tuple position or a
variant case `payloadType` whose `typeRef` is `ix://filament/native/Float32` or
`ix://filament/native/Float64`, directly or through an alias, SHALL be admitted,
and the assembler SHALL give it `ValueType::Float` of that width (IEEE 754-2019
binary32 or binary64, FSpec FR-148) with the strict `exact` rounding mode. A
model document spells no rounding mode, so the type is strict `exact` (FSpec
FR-322 "Model-owned members"), and a bare `Float32` or `Float64` in a function
signature is strict `exact` too (FR-091). A float model member and a bare float
parameter therefore have one type and combine without a conversion.
Multiplicity and presence wrap the float type as they wrap any other value
type. No float member is narrowed, widened or replaced by an exact type.

A unit whose selected model declares a float member admits the IEEE profile
`filament.value.ieee754-2019-default/v1` under the role `ieee_profile` as a
float form in its own source does (FR-397), so a rule over the member needs
no float form of its own. Each IEEE node over the member carries that law.

Arithmetic over a strict `exact` member computes the exact result and
succeeds only when the width represents it. Otherwise it refuses
`ieee_not_exact`/`rounding-required` with its `nearest-even` would-be flags and
no rounded bits (FSpec FR-148). A rule that needs a rounding direction states
it with `convert<Float64[m]>(self.f)`: the conversion retypes the value and
changes no bit (FR-397). The language has no implicit rounding mode, because
a mode the model did not write would change results the model's author never
chose.

**Equality and comparison.** Over two operands of one float type (one width
and one rounding mode), `=` is FSpec FR-148 `numericEqual`, which is false when
either operand is a NaN and true for `+0` against `-0`, and `!=` is its
negation. `<`, `<=`, `>` and `>=` are the IEEE quiet comparisons FR-148
composes: false when either operand is a NaN, `-0 < +0` false and `-0 <= +0`
true. No comparison sets a flag. `=` over a record, tuple, option, union or
sequence holding a float member compares that leaf by `numericEqual`, and a
set, bag or ordered set, a collection key and a state key compare it by its
bits (FSpec FR-149 "IEEE relations", FR-144, FR-181). `totalOrder` and
`bitIdentical` are reached only by their intrinsic calls. These are the rules
a float parameter of a function already follows.

A float member compared or combined with an exact type (`Integer`, `Int[..]`,
`Rational[..]`, `Decimal[..]` or a quantity), with a float of the other width
or with a float of another rounding mode SHALL refuse `ill_typed`/`type-mismatch`
at the operator, before value evaluation, naming both operand types. An exact
literal such as `0` never becomes a float to fit the comparison (FR-764); a
float constant is a bit constructor (FR-397).

**Values on the wire.** A float member's value is its exact bits everywhere it
crosses a boundary. In a snapshot, an invocation argument or a run result it is
FR-106's `{"kind": "float32" or "float64", "bits": H}` (FR-650); in the
typed canonical value and the state key it is FSpec FR-181's
`{"type": "float32" or "float64", "bits": H}`; and in the checked package a
constant is an FSpec FR-322 literal of `value_kind` `float32_bits` or
`float64_bits`. `H` is 8 or 16 lowercase hexadecimal digits, so every sign of
zero, infinity and NaN payload is kept.

**Engines.** Every engine reads the float member as IEEE bits under the
selected profile, or refuses it by name. No engine rounds a float to an exact
value or substitutes decimal, rational or host floating point (FSpec FR-148).

| Engine | Float model member |
| --- | --- |
| Simulation evaluator (FR-120, FR-181) | Admitted. It evaluates under the IEEE profile and the member's rounding mode, keys states by the member's bits (two states differing only in `+0` and `-0`, or in a NaN payload, are two states) and lists the member's domain as every bit pattern of its width. |
| Explicit-state model checker (FR-101) | Admitted. The width's bit patterns form a finite domain under the ADR-014 §4 extent rule, so a float member never makes an item `RequiresBound`. An equation `self.f = e` over a bare float field is solved by `numericEqual` (FR-120 "Float fields"); an application that writes the member and has no solved equation enumerates its candidates under the candidate budget, and stops at `MaxCandidates` when the budget is smaller than the width's domain. It never samples or rounds the domain. |
| SMT route (FR-315) | Not encoded: its scripts are `QF_LIA`, which has no exact IEEE sort. Negotiation settles the item per item `unsupported` (FR-290; FSpec FR-148 I13), with `unknown_required_feature`/`unsupported-feature` naming the float width, and package admission is unchanged. A direct encoder call refuses `field-sort` naming the object and field, or `parameter-domain` naming the operation and parameter, and writes no script. |
| Export (FR-756) | Admitted. The member exports through FSpec FR-812's binary floating point mapping, a tagged value and generated operators that round an exact rational result by the member's rounding mode. Under strict `exact` the generated operator is defined only where the result is exact, as in FSL. A NaN exports as the `nan` tag carrying its exact bits, so states FSL keys apart by a NaN payload stay apart. |

### Constants at a unit-bounded slot

A record value type's field and a tuple position that a unit bound covers
(FSpec FR-154 "Unit bounds") SHALL NOT be built from a constant that violates
the bound. Where a source record literal or tuple constructor writes an exact
constant quantity expression into such a slot, as the value itself, an element
of a collection literal, a `some` payload, a conditional branch, a `case` arm or a `let`
body, the checker SHALL refuse `ill_typed`/`type-mismatch` at the outermost
constant expression, naming the member, the constraint, its keyword and its
bound. A constant is a quantity literal under negation, addition, subtraction
and scaling by a literal factor. A value that is not constant is not refused
here. The same refusal, naming the alias as the bounded member, applies where
such a constant is written into a source position typed by the model alias
itself (FSpec FR-154-AC-31): the value of a `let` annotated with the alias, an
argument to a source parameter typed by it, and the body of a source function
whose result is typed by it, each also where the type is a `Sequence`, `Set`,
`Bag`, `OrderedSet` or `Option` of the alias (the element or payload is the
constant, so `sequence[5 ms, 11 ms]` refuses at `11 ms`); an alias of the alias
carries the bounds of both. A conjunct `self.f = c` of a postcondition whose
operation modifies the bounded field `f` is the same position: the constant `c`
is refused there, and `self.f = c` anywhere else is a comparison and is not. The
refusal carries `expected`, the bounded type the position takes, spelled
as FR-088 spells a BoundedQuantity, `Quantity<u>[min, max]` with each bound a
quantity literal (`Quantity<ms>[0 ms, 10 ms]`), the tightest bound of each
keyword, and `*` for an absent one (`Quantity<ms>[*, 3 ms]`). No position is
typed `Quantity<u>[min, max]` beyond these.

## Constraints

| ID | Constraint | Type | Validation |
| --- | --- | --- | --- |
| FR-056-CON-1 | Intake SHALL depend on `agent-ix-extraction-frontend` and `agent-ix-semantic-ir`, with `publish = false` preserved. | Dependency | Inspection |
| FR-056-CON-2 | Compiler source SHALL contain no IR reader, IR schema copy, construct rule, module registry or installed-manifest lookup. | Maintainability | Inspection |
| FR-056-CON-3 | Compiler source SHALL select meaning, exports and checks without branching on a kind `name`, a module identity or a string literal equal to a module object-type name. | Maintainability | Inspection |
| FR-056-CON-4 | **RETIRED (domain package digest removed).** There is no domain package digest slot, so there is nothing to confine to a digest domain; the rule protected only a hash that is no longer written, computed or compared. | Security | Test, retired |

## Acceptance Criteria

| ID | Criteria | Verification |
| --- | --- | --- |
| FR-056-AC-1 | Lifted bytes of a valid domain package passed to the intake seam are read by `agent-ix-semantic-ir` and yield exactly one original declaration per IR node, ascending by (domain package identity, IR node identity), each with its bound meaning, export records and artifact id and span. | Test (TC-145) |
| FR-056-AC-2 | A missing package refuses with FR-154's named cause, in FR-154's order, before any declaration; a reader-refused document retains every reader diagnostic and admits no declaration. The one parse refuses a lone high or low surrogate escape, a reversed pair, a lone surrogate in a member name. It refuses `1e400` and `-1e400` `noncanonical_wire`/`inexact-integer` and `1e-400` `noncanonical_wire`/`inexact-number`, each with `document_pointer` naming it, at any depth, through intake and through admission. A lone-surrogate document, and unparseable bytes, refuse `invalid_model_binding`/`malformed-declaration`; bytes intake refuses at one of its limits refuse `resource_exhausted`/`intake-limit-exceeded`, naming that limit and its bound. | Test (TC-145) |
| FR-056-AC-3 | An IR node whose kind names no `constructs` entry refuses `invalid_model_binding`/`malformed-declaration`, reported in FR-154's declaration refusal order; a construct with no meaning id or one outside FR-208 refuses each IR node of its kind with `invalid_model_binding`/`malformed-declaration`, naming meaning id, kind, node, artifact and span; a node not valid for its construct's meaning under FR-154 refuses `invalid_model_binding`/`malformed-declaration`; renaming a kind while keeping its meaning id changes no meaning or export. | Test (TC-146) |
| FR-056-AC-4 | A type's key is its artifact id: changing only `title` or `displayName` leaves every key, export, ordering and binding unchanged, and two artifacts with equal titles stay distinct declarations; the valid artifact id `sys-pump` is admitted with type key `ix://<package identity>/sys-pump`, while an id outside FR-154's rule refuses `invalid_model_binding`/`malformed-declaration` with node, artifact and span, a reference to that node reports no `missing_declaration`/`missing-name`, and a second failing check on that node reports after the id refusal (FR-154-AC-8). | Test (TC-145) |
| FR-056-AC-5 | Each relationship member uses FR-154's canonical relationship-slot identity and yields one `relationship` export with its name and span; a relationship member missing either identity or source span refuses `invalid_model_binding`/`malformed-declaration`; a relationship member or reference to a node absent from the package refuses `missing_declaration`/`missing-name`; any declaration refusal leaves the whole package unadmitted with every refusal reported in node order. | Test (TC-145) |
| FR-056-AC-76 | An admitted relationship with canonical identity `ix://<domain>/relationship/Node-owns-Node`, source role `owner` and target role `owned` is selected from source as `M::owns`, retaining its canonical key, ordered end types and both roles. The equivalent native model-unit relationship resolves through the same export rule, retaining its own declared ends and roles. Known hyphenated owner and target names are removed whole, preserving the correct name between them. An unknown name, an end role offered as the relationship name, and a nonidentifier canonical name segment contribute no matching source export and refuse `missing_declaration`/`missing-name`, without an alternate spelling. Two distinct canonical relationships with the same selectable name refuse `ambiguous_declaration`/`ambiguous-name`, retaining all candidate keys in canonical-key order independently of declaration order. The full hyphenated identity suffix is not a source spelling. | Test |
| FR-056-AC-6 | Intake at its exact `model.declaration_records` bound completes; the one-less run stops with the common record naming that setting and attempted count, with no declaration; admission refusals are decided before any record visit. | Test (TC-147) |
| FR-056-AC-7 | The same selection, package input, definition and limits yield byte-identical results from the intake seam and from the bundle entry point,. | Test (TC-145, TC-147) |
| FR-056-AC-9 | A `1-draft` unit selecting a domain package by its identity assembles with each of the package's object types declared as `M::<artifact id>` with its declared supertypes and fields, a subtype conforming to its declared supertype, and checks with functions over `M::T` and `Reference<M::T>`; inherited field access checks (`deref(g).code` over a `Gadget` whose supertype `Widget` declares `code`), while an absent field such as `deref(g).nope` or the generated model read `deref(book).copy` over `Library::Book` refuses `missing_declaration`/`missing-name` at check and retains its owner, field and field-token span. The unrelated-reference comparison `g = r` over an unrelated `Rock` and a genuine expression mismatch such as `1 + "a"` remain `ill_typed`/`type-mismatch`. A `model` declaration with no admitted package refuses at the assembler as `missing_import`. `Reference<M::Nope>` refuses at the assembler as `missing_declaration` at `M::Nope`; with no package supplied the declaration refuses at intake as `missing_import`, and a clause after the model identity refuses at parse as `invalid_syntax`, each at the `model` declaration. Past the I2 read, a package holding the field access resolves the model member through the domain package selected by identity (IR-285, FSpec STD-100) and returns Verified exporting `code`; one holding `g = w` over conforming references returns Verified exporting `same`, admitted by IR-285's QVC checked-operation catalog (STD-101/102) for `filament.op.reference.eq`. Code that still parses `version ... digest ...` on a `model` line is CODE-LANE QSL-1260 (PR #1852, draft); this Test goes red on current code until #1852 lands. | Test |
| FR-056-AC-10 | A field's multiplicity `[1, 1]` gives its declared value type outright; any other multiplicity gives the `ordered`/`unique`-selected collection (`Set`, `Bag`, `Sequence` or `OrderedSet`) bounded by it, unbounded only at a lower bound of `0`, and an unbounded upper bound with a lower bound above `0` has no kernel type (FSpec FR-322's "Model-owned members" step 4). The field's own declared `presence` -- never a multiplicity lower bound of `0` -- decides whether it is optional (FSpec's `model-complete.md` Presence row): `required`/`optional` map to the assembled declaration's own presence one to one, and any other value refuses `invalid_model_binding`/`malformed-declaration` at intake, naming the offending value. | Test |
| FR-056-AC-11 | A domain package whose field `label` is typed by a Text value type `Label` (the form of FR-056-AC-37) with bounds `0` and `64` and profile `nfc` is admitted, and `label`'s value type is `Text[0, 64; nfc]`; each of the other five FSpec FR-141 profiles is admitted the same way. Bounds satisfy `0 <= min <= max` for a checked type: with `Label`'s bounds `65` and `64`, the package is admitted and `Label` has no checked type (FSpec FR-322-AC-44, TC-280 MA-14), so a field typed by `Label` refuses `ill_typed`/`operator-ineligible`; with `minLength` `-1`, the semantic-IR validator refuses `invalid_model_binding`/`malformed-declaration` at `Label` before the Text reader runs. With `Label`'s profile `nfx`, the package is admitted and `Label` has no checked type (TC-280 MA-15), so a field typed by `Label` refuses `ill_typed`/`operator-ineligible`. With `label`'s `typeRef` `ix://filament/native/Text`, intake admits the package and `label` has no checked type (FR-056-AC-43); the admitted row and the `nfx` and `65`/`64` rows depend on the applicability change the Text paragraph states; with undeclared `ix://filament/native/UnknownText`, it refuses `invalid_model_binding`/`malformed-declaration` at `label`, naming `ix://filament/native/UnknownText`. K2's declared native `String` is not this unknown-name case and is not substituted by a parameterized `Text` alias. The same outcomes hold for an operation parameter and an operation result. | Test |
| FR-056-AC-12 | The one parse refuses a document that repeats a member name within one object, at the repeated name's byte offset, and a document that begins with a byte order mark, at byte 0. A document repeating a member name refuses `invalid_model_binding`/`malformed-declaration`. | Test (TC-145) |
| FR-056-AC-13 | The one parse refuses a document holding `18446744073709551616`, `-18446744073709551616`, `1e20`, `9.007199254740993e15`, `9007199254740993` or `-9007199254740993` at `/package/count` with `noncanonical_wire`/`inexact-integer` and `document_pointer` `/package/count`; one holding `1e20` at member `c~d` of the first element of member `a/b` names `/a~1b/0/c~0d`, and one holding such numbers at `/b` and then `/a/0` names `/b`. The same document holding `9007199254740992` or `-9007199254740992` at `/package/count` is admitted. A document holding `18446744073709551615` or `18446744073709551616` at `/package/count` refuses `noncanonical_wire`/`inexact-integer` at `/package/count`; a field whose multiplicity `upper` is 2^60 + 1 refuses the same way at that bound's pointer. | Test (TC-145) |
| FR-056-AC-14 | The one parse refuses a document holding `9007199254740993.5`, `0.1000000000000000000001`, `1e-400`, `-1e-400` or `4.9e-324` at `/package/count` with `noncanonical_wire`/`inexact-number` and `document_pointer` `/package/count`; the same document holding `9007199254740993`, which fits both cases, refuses `inexact-integer`, as does `1e20`; and a document holding `0.5` at `/a/0` and `1e-400` at `/a/1` names `/a/1`. The same document holding `0.1`, `1.0`, `-0`, `-0.0`, `5e-324`, `1e15` or `9007199254740991` at `/package/count` is admitted. The double nearest `1125899906842624.25` has two equally close shortest texts: a document holding `1125899906842624.2` (the even digit, RFC 8785's text) at `/package/count` is admitted, as are `1500000000000000.2` and `2.9802322387695312e-8`, and one holding `1125899906842624.3`, `1500000000000000.3` or `2.9802322387695313e-8` refuses `noncanonical_wire`/`inexact-number`. | Test (TC-145) |
| FR-056-AC-15 | The derived view of an admitted document holds, for each non-whole number, the correctly rounded double of its text, the double RFC 8785 would write: a document holding `1.5e-300` admits, and its tree holds the double `1.5e-300` reads as, whatever `serde_json`'s own float parse reads. | Test (TC-145) |
| FR-056-AC-16 | A domain package whose scalar type `Wide` is bound to `Integer` with `min` the canonical string `"0"` and `max` the canonical string `"18446744073709551615"` is admitted, and `Wide` resolves to `Int[0, 18446744073709551615]` exactly. With `max` the string `"9223372036854775808"` it resolves to `Int[0, 9223372036854775808]`; with `max` the string `"1000"` it resolves to `Int[0, 1000]`. With `min` the JSON number `0` or `max` the JSON number `1000`, intake refuses `invalid_model_binding`/`malformed-declaration`, retaining the reader's `agent-ix.semantic-ir.INVALID_OPERAND` diagnostic at that operand and admitting no declaration. With `max` the JSON number `18446744073709551615` the read refuses `noncanonical_wire`/`inexact-integer` at that number's pointer; with `max` the string `"170141183460469231731687303715884105728"` (`i128::MAX + 1`) or the noncanonical string `"0018"`, intake refuses `invalid_model_binding`/`malformed-declaration` at the scalar type, naming the constraint and the value. | Test (TC-911) |
| FR-056-AC-17 | The canonical native controls below admit exactly the stated UUID and Timestamp payloads, retain their distinct native identities and refuse the stated alternatives without normalization. K2's `Instant` resolves to `Timestamp`; changing that binding to `Integer` gives TC-235 M04 run 5's `invalid_model_binding`/`malformed-declaration` at `OrderPlaced`'s `TypeDefinition.occurrenceField`, rather than an admitted substitute. | Test |
| FR-056-AC-18 | TC-235 M17 run 1 retains `TaxedMoney`'s inherited `amount_minor`, `currency` and invariant `NonNegative`, its own `tax_minor`, and conformance to `Money`: its stated value is admitted at `Order/total` and wherever a parameter or result names `Money`, yet is unequal to the stated `Money` value because their most-specific types differ. M17 runs 2 and 3 retain the exact wrong-meaning and specialization-cycle refusals, including the cycle list, rather than object-reference or Boolean substitutes. | Test |
| FR-056-AC-19 | Offering bytes for a domain package that the Semantic IR reader refuses retains every reader diagnostic with its FR-154 cause mapping and exposes no declaration, effective view or normalization record visit. A package document that is not JSON is refused at intake as `invalid_model_binding`/`malformed-declaration` at node `$`, with no source artifact or span. No downstream native binding repairs a reader refusal. An intake diagnostic on the same member as a retained reader diagnostic is subsumed by it. A reader `DUPLICATE_IDENTITY` diagnostic is reported as `invalid_model_binding`/`conflicting-binding`, and a further reader diagnostic on the same member, such as `DUPLICATE_PARAM`, is retained beside it as reader detail, not as a second refusal; in the outcome document that detail is a further line of the `conflicting-binding` entry's message and has no `diagnostics` entry of its own (intake order). Once the reader contract admits an input, K2's version `1`, unused `population` construct and Timestamp binding remain unchanged. Each TC-235 vector settles at the phase its package bytes reach: a reader refusal ends intake before normalization, while an admitted package may proceed to its separately specified checks; native payload admission alone establishes no declaration counts, later refusals, normalization or runtime results. | Test (TC-145, TC-1005) |
| FR-056-AC-73 | A domain package whose bytes the Semantic IR reader refuses with three `DUPLICATE_PARAM` diagnostics, one in each of three operations at `/ir/types/0/operations/k/params/1/name` for `k` 0, 1 and 2, gives a refused outcome document whose `diagnostics` holds exactly three entries, in that reader order, each `invalid_model_binding`/`malformed-declaration` with `details` `null`, each with the locus of the unit's `model` declaration, and each message naming `DUPLICATE_PARAM` and its own pointer, so the three messages differ. The refusal's human message (its `Display`) holds the three messages on three lines in the same order with no ", and N more" suffix. A package whose two operations each repeat one parameter identity under one name gives two `conflicting-binding` entries, each message holding a second line for its `DUPLICATE_PARAM` detail, and no third or fourth entry. An assembly refusal with two errors writes two entries and a two-line message. A package with one reader diagnostic writes one entry and a one-line message. | Test (TC-3044) |
| FR-056-AC-74 | With `Delay` an alias of `ms` under `max` `3`, a record `Span { d: Delay }` and a tuple `Pair(Integer, Delay)`, a function body that writes `3 ms`, `4 ms - 2 ms` or a parameter into `d` or position 1 checks; one that writes `4 ms`, `2 ms + 2 ms`, `2 ms * 2` or `4 ms` as a conditional branch, `case` arm, `some` payload or collection element of a bounded slot, or writes such a record literal inside a conditional, refuses `ill_typed`/`type-mismatch` at the constant, naming the member, `ix://acme/orders/Delay/max`, `max` and `3`. | Test (TC-1702) |
| FR-056-AC-75 | For variant type `Tier` in package `acme/orders`, FSL derives case identities from authored names using the specified ASCII slug rule: `Gold` yields `ix://acme/orders/variant/Tier-Gold`, `gold` yields `.../Tier-gold`, `A  B` yields `.../Tier-A-B`, and `é` has no slug and refuses as malformed declaration. For the same inputs, the derived identities agree with the FCD slug function. | Test (TC-994) |
| FR-056-AC-20 | A selected domain package whose object type `Gauge` has a `[1, 1]` field `reading` typed `ix://filament/native/Float64` is admitted and assembles, and `reading`'s value type is `ValueType::Float` of width binary64 with rounding mode `exact`. The unit admits the IEEE profile with no float form of its own, and a `[0, 3]` field of the same type is a `Set<Float64>[0, 3]`. | Test (TC-405, TC-3004) |
| FR-056-AC-21 | An admitted package containing record value type `Address { street: Text[0, 64; nfc] }`, object field `Account.address: Address` and a record subtype `PostalAddress` retains one `record` export per record, all effective fields and invariants, and subtype conformance. The type environment gives `Account.address` the record value type, an optional `Address` field `Option<Address>`, and an ordered non-unique `[0, 3]` field `Sequence<Address>[0, 3]`, never `Reference<Address>`; an operation parameter or result naming `Address` has the same value type. | Test |
| FR-056-AC-22 | A record value type with an identity field or an operation refuses with FR-208's named cause before assembly; an object or record field whose `typeRef` names an event type, state machine, process, persistence interface or namespace refuses `invalid_model_binding`/`malformed-declaration` at intake. A valid finite recursive record field, such as `Node { next?: Node }`, retains its record type and optional edge in the type environment; it is not refused solely because the declaration graph is recursive. | Test |
| FR-056-AC-23 | K2's native String value retains any Unicode scalar sequence exactly, including empty, ASCII, multibyte and UUID-looking text; equality is exact-sequence equality, its key is UTF-8 byte order, and Text normalization does not apply. The closed String object accepts exactly `kind: string` and `text`; an extra member and a lone surrogate refuse, and the typed result wire round trip preserves each value and its UTF-8 byte contribution to result sizing. Existing Text, UUID and Timestamp kind encodings remain unchanged. String gains no arithmetic, concatenation or general relational operator; its unit-language `=` and `!=` are FR-056-AC-35's. | Test |
| FR-056-AC-24 | An admitted package containing variant type `Tier` with cases `Standard` and `Gold`, listed in the document as `Gold` then `Standard`, retains one declaration for `Tier` and one for each case node (`ix://<package identity>/variant/Tier-Gold`, `.../Tier-Standard`), one `enum` keyed by `Tier`'s declaration identity with `name` `Tier` and `members` `[Gold, Standard]`, and one `variant` per case keyed by (`Tier`'s identity, case name) carrying `case`, the owner `enum` key and span. Listing the cases `Standard` then `Gold` changes no key, export or ordering. A second variant type `Level` with a case `Gold` is admitted beside it with a distinct `variant` key, and a case `gold` beside `Gold` is a distinct case. | Test (TC-994) |
| FR-056-AC-25 | A case with a resolving admitted value `payloadType` is admitted as a union member with that one typed payload position; a case without `payloadType` is admitted as a nullary member. Refusals for unresolved or unsupported payloads follow FSpec FR-154's intake code. A case whose `payloadType` is `ix://filament/native/Clock` is admitted as a clock payload: the member has payload arity 0 in every data read and a guarded clock place (FSpec FR-154-AC-25, FSpec FR-322 "Clock positions and payloads", FR-230). | Test (TC-995, TC-1860) |
| FR-056-AC-26 | A variant type with no case, a case with no source span, and a type bound to the variant-type meaning whose construct shape is not `enumeration` each refuse `invalid_model_binding`/`malformed-declaration`. Two cases named `Gold` with one identity refuse `invalid_model_binding`/`conflicting-binding` at node `.../variant/Tier-Gold`, path `TypeDefinition.variants[1]`, with no declaration; two cases named `Gold` with distinct identities, in a document the reader admits, refuse `invalid_model_binding`/`conflicting-binding` at node `.../Tier`, path `TypeDefinition.variants[1]`. A case with no name is refused by the reader's schema. Cause, node and path for the intake refusals are FR-154-AC-11's and FR-208-AC-15's. | Test (TC-996) |
| FR-056-AC-27 | The package, `Tier`'s declaration and its `enum` and `variant` exports are admitted and equal whether or not a clause names `Tier`; a clause naming `Tier` raises no intake refusal (FR-360 states its checking). | Test (TC-997) |
| FR-056-AC-28 | A field whose `typeRef` names `Tier` is admitted with one `field` export and no `reference` export (FR-360-AC-1). A field whose `typeRef` names a variant type whose own declaration is refused raises no refusal of its own. | Test (TC-997) |
| FR-056-AC-29 | The TC-994 package normalizes to an effective view with one effective type for `Tier` and one for `Level` (owner null, `original` its declaration key, one `qualify` fact `[declaration]`), and one effective member per case (owner the variant type's effective identity, `original` the case node's key such as `.../variant/Tier-Gold`, one `qualify` fact). `type_identities` lists the two variant types and nothing else. `Tier`'s `Gold`, `Level`'s `Gold` and `Tier`'s `gold` have three distinct effective identities, and listing the cases `Standard` then `Gold` changes no effective identity, entry or position. | Test (TC-1003) |
| FR-056-AC-30 | Two cases named `Gold` with distinct identities leave no effective view and refuse `invalid_model_binding`/`conflicting-binding` at node `.../Tier`, path `TypeDefinition.variants[1]`, even beside a valid variant type. Two cases that share one identity (`Gold` and a `Silver` carrying `.../variant/Tier-Gold`), listed in either order, refuse once, `invalid_model_binding`/`conflicting-binding` at node `.../variant/Tier-Gold`, path `TypeDefinition.variants[1]`. Two fields, two operations, a field and an operation, or two parameters of one operation that share one identity refuse the same cause at that shared identity, paths `TypeDefinition.fields[j]`, `TypeDefinition.operations[k]` and `TypeDefinition.operations[k].params[s]`. | Test (TC-1003) |
| FR-056-AC-31 | The unit assembled over the TC-994 package declares `Config::Tier` with cases `Gold`, `Standard` and `Config::Level` with case `Gold` in the type environment, ascending by effective identity; each declaration's key is the effective identity the view gives the type, and each case's key is the view's effective identity for the case node. A unit that names no variant type assembles. | Test (TC-1004) |
| FR-056-AC-32 | An operation parameter or result whose `typeRef` names `Tier` is admitted (FR-360-AC-8). A parameter or result naming an event type, state machine, process, persistence interface, namespace or interface-featured object type refuses `invalid_model_binding`/`malformed-declaration` at the operation node, path `Operation.params[i].typeRef` for the parameter at position `i` (position 1 for the second parameter) or `Operation.returns.typeRef`, retaining the operation's artifact and source position; one naming an undeclared type, in a package built without the reader, does so under `dangling_reference`/`unknown-value-type`. A relationship end, namespace member or population member type naming the wrong meaning refuses at its own node with the paths `Relationship.source`/`Relationship.target`, `TypeDefinition.members[i]` and `PopulationDefinition.members[i]`. | Test (TC-997) |
| FR-056-AC-33 | A normalization `malformed-declaration` retains the artifact and source position of the refused node's source origin: a record value type or event type with identity fields, an event occurrence that is not a Timestamp, an operation an event type declares (located at the operation), a state machine missing required members or emitting a non-event, a process with an empty `identityFields` list and a supertype of another meaning (the identity and supertype refusals are ordered), a relationship source or target of another meaning, and a population member of another meaning at `PopulationDefinition.members[i]`. A refused node with a `generated` origin leaves both artifact and source span absent. A normalization refusal with no IR node, such as an empty model selection or empty declaration key, likewise has no artifact or source span. | Test (TC-1005) |
| FR-056-AC-34 | The complete-V1 type environment maps native `String` and `UUID` fields to distinct first-class value leaves, never to `Text` or `Reference`; it maps TC-235's `Money.currency` to `String`, `Order.order_id` and `Fulfilment.correlation_id` (the two identity slots) to `UUID`, and `OrderPlaced.order_id` (an ordinary event payload field) to `UUID`. String equality compares the exact Unicode scalar sequence without normalization (NFC `é` differs from `e` plus combining acute), UUID equality compares the canonical 128 bits, and mixed String/UUID equality is `ill_typed` during static checking with no Boolean result. Supplying a runtime value of the wrong native kind to either typed member is refused as `invalid_runtime_input`/`wrong-value-kind` at its member input path, with no value produced. Checked type display distinguishes `String`, `UUID`, `Text` and `Reference`; UUID value display is canonical lowercase text and String value display preserves its scalar sequence. Existing parameterized Text bounds/profile and UUID canonical-payload controls remain unchanged. | Test |
| FR-056-AC-35 | In the unit language, `=` and `!=` over two `String`, two `UUID` or two `Timestamp` operands check to `Boolean`, with operand values supplied as parameters, fields, call results or `let` bindings; literal operands are FR-056-AC-40's. String: any String value equals itself, the empty String equals only the empty String, NFC `é` (U+00E9) differs from `e` plus U+0301, and `A` differs from `a`. UUID: `00112233-4455-6677-8899-aabbccddeeff` equals itself and differs from `00112233-4455-6677-8899-aabbccddeefe`; the uppercase spelling of the first is refused at a unit input by FR-056's runtime-input adapter as `invalid_runtime_input`/`invalid-value`, over the kernel's `noncanonical-payload` class, so no value of it reaches `=`. Timestamp: `0` equals `0`, differs from `1` and from `-1`, and both signed-128 endpoints equal themselves and differ from each other. `!=` gives the negation of each result. | Test (TC-1028) |
| FR-056-AC-36 | `=` or `!=` over `String` and `UUID`, `UUID` and `Timestamp`, `String` and `Timestamp`, `String` and `Text[0, 8; nfc]`, `Timestamp` and `Integer`, or `UUID` and `Reference<T>` refuses `ill_typed`/`type-mismatch` at the comparison, with no Boolean result and no coercion, including a `String` that holds a UUID's canonical text. `<`, `<=`, `>` and `>=` over two `String`, two `UUID` or two `Timestamp` operands each refuse `ill_typed`/`operator-ineligible`. | Test (TC-1028) |
| FR-056-AC-37 | A domain package declaring the value type `Title`, `scalar` `string`, with constraints `minLength` `1`, `maxLength` `8` and `format` `text-profile:nfc`, each `appliesTo` `Title`, is admitted, and a field, an operation parameter and an operation result typed `Title` have the value type `Text[1, 8; nfc]`. The same value type with its three constraints in any order, with each of the other five profiles, with bounds `0` and `0`, and with bounds `3` and `3` is admitted with the matching `Text[min, max; profile]`. A value type `Tag` with `target` `ix://filament/native/String` stays `String`, and a `String` field is no `Text[..]`. Depends on the validator applicability change of the Text paragraph; the `Tag` alias row does not. | Test (TC-1044) |
| FR-056-AC-38 | Over `Title`, the Text reader refuses the first defect in the order of the Text paragraph, each at `Title` with `invalid_model_binding`/`malformed-declaration` or `unsupported_construct`/`declaration-form` as that paragraph lists. A `textProfile` member `nfc` on `Title` is refused by the validator as `malformed-declaration` at `Title`. A `pattern` constraint (with its `regex` and `dialect`) refuses `declaration-form` naming `pattern`, and a `format` named `email:rfc` refuses `declaration-form` naming `format`. A second `minLength` refuses `malformed-declaration` naming `minLength`. No `format` refuses `declaration-form` naming `profile`; no `minLength` refuses `malformed-declaration` naming `minLength`, and no `maxLength` the same naming `maxLength`. `text-profile:nfx` and `text-profile:NFC` refuse `declaration-form` naming the profile; bounds `5` and `2` refuse `declaration-form` naming the bounds; bounds `5` and `2` with `nfx` name the profile. A `minLength` of `-1`, a `maxLength` of `1.5` and a `format` named `text-profile:` are refused by the validator as `malformed-declaration` at `Title`. A field with native `String` `typeRef` carrying `textProfile` refuses `declaration-form` at the field naming `textProfile`. Rows that reach the Text reader (the `pattern`, `email:rfc`, duplicate, missing, `nfx`, `NFC` and bounds rows) depend on the validator applicability change of the Text paragraph; the validator rows and the field row do not. No refusal admits the type or leaves a partial declaration. | Test (TC-1044) |
| FR-056-AC-39 | A Text slot admits the retained sequence whose profile length is in `[min, max]` by every surface: over `Title` (`Text[1, 8; nfc]`), a snapshot value, a replayed call argument and a `Witness` entry holding U+0065 U+0301 eight times (eight retained scalars) admit; the same holding nine, or an empty text, refuse by the surface's own code (`invalid-value` for a snapshot value; `WrongValueKind` for a replayed argument, `Input` assignment or `Witness` entry) before any value, call or clause runs; under `binary-utf8` the length is bytes. A String in a Text slot and a Text in a String slot refuse as FR-106 states. Depends on the validator applicability change of the Text paragraph. | Test (TC-1044) |
| FR-056-AC-40 | Over `function s using v(x: String): Boolean pure { x = "abc" }`, `x` = `abc` gives `true`, and `ABC`, `abc ` and the empty String give `false`. `"a" = "a"` and `"\u00e9" = "é"` are `true`; `"\u00e9" = "e\u0301"` and `"A" = "a"` are `false`. Over `u: UUID`, `u = UUID("00112233-4455-6677-8899-aabbccddeeff")` is `true` for that value and `u != UUID("00112233-4455-6677-8899-aabbccddeefe")` is `true`. Over `t: Timestamp`, `t = Timestamp(5)` is `true` for `5` and `false` for `6`; `Timestamp(0) = Timestamp(-0)` is `true`, `Timestamp(0) = Timestamp(1)` is `false`, and `Timestamp(-170141183460469231731687303715884105728) = Timestamp(170141183460469231731687303715884105727)` is `false`. A literal compares in a call argument, a `let` binding and a field-read comparison (`x.label = "a"`) by the same rules. The String functions `s` and its `!=` counterpart replay through the real spine (FR-098) with the evaluated value and settlement of the Boolean in the `abc`, `ABC` and empty-text rows; the other rows check and evaluate without replay. | Test (TC-1052) |
| FR-056-AC-41 | A literal never changes type to fit its slot. `x = "abc"` over `x: Text[0, 8; nfc]`, `u = "00112233-4455-6677-8899-aabbccddeeff"` over `u: UUID`, `x = UUID("00112233-4455-6677-8899-aabbccddeeff")` over `x: String`, `t = 5` over `t: Timestamp`, `n = Timestamp(5)` over `n: Integer`, and `r = "abc"` over `r: Reference<T>` each refuse `ill_typed`/`type-mismatch` at the comparison; the bodies `5` of a function whose result is `Timestamp`, `UUID("00112233-4455-6677-8899-aabbccddeeff")` of one whose result is `String` and `"abc"` of one whose result is `Text[0, 8; nfc]` refuse the same way at the literal. `"abc" < "abd"`, `UUID("00112233-4455-6677-8899-aabbccddeeff") <= UUID("00112233-4455-6677-8899-aabbccddeefe")` and `Timestamp(1) > Timestamp(2)` each refuse `ill_typed`/`operator-ineligible`. | Test (TC-1052) |
| FR-056-AC-42 | A domain package whose operation parameter has `typeRef` `ix://filament/unit/ms` is admitted by intake with the `typeRef` unresolved; the assembler resolves it to the unit `ms` of a compiling unit that declares `ms`, and refuses it `missing_declaration`/`missing-name` naming `Operation.params[0].typeRef` when the unit declares no `ms`. A `typeRef` of the form `ix://filament/unit/<name>` on a field and on a result behave the same. | Test (TC-147) |
| FR-056-AC-43 | A domain package whose object type `Note` declares fields `memo` typed `ix://filament/native/Text`, `ratio` typed `ix://filament/native/Rational`, `amount` typed `ix://filament/native/Decimal`, `amounts` typed `ix://filament/native/Decimal` with multiplicity `[0, 3]` (each carrying the field decimal policy `{precision: 5, scale: 2}`, without which the validator refuses them `DECIMAL_POLICY_MISSING`) and `count` typed `ix://filament/native/Integer`, an operation `scale(by)` whose parameter `by` is typed `ix://filament/native/Rational` and whose result is typed `ix://filament/native/Integer`, and an operation `peek()` whose result is typed `ix://filament/native/Text`, is admitted by intake and by the assembler with no refusal, and a unit selecting it whose clauses name none of these members is admitted. Adding, one at a time: the invariants `self.memo = self.memo` and `self.ratio = self.ratio` each refuse `ill_typed`/`operator-ineligible` at the projection naming `Note` and `Field.typeRef`, while `self.amount = self.amount` and `self.amounts = self.amounts` check, because `amount` and the elements of `amounts` are Decimal value types `Decimal[-99999, 99999; 2, 2; exact]` (FR-056-AC-66); an invariant comparing a call of `scale` with argument `self.count` to `1` refuses the same at the call naming `scale` and `Operation.params[0].typeRef`, with no refusal for the argument; an invariant comparing a call of `peek()` to itself refuses at the call naming `peek` and `Operation.returns.typeRef`; an operation `touch()` with `modifies memo` and the postcondition `self.memo = pre(self.memo)` refuses at the post-state projection `self.memo` naming `Note` and `Field.typeRef`, while `touch()` with `modifies memo` and no postcondition is admitted. Over the admitted unit, an FR-106 snapshot whose `Note` object supplies `count`, `amount` `{"kind": "decimal", "coefficient": "1", "scale": "0"}` and an empty `amounts` and omits `memo` and `ratio` is admitted and an invariant over `count` is checked against it; the same snapshot supplying `{"kind": "text", "text": "a"}` for `memo` refuses `ill_typed`/`operator-ineligible` at `fields.memo` naming `Note` and `Field.typeRef`, the value unread. An invocation of `scale` supplying `by` refuses the same at `parameters.by` naming `scale` and `Operation.params[0].typeRef`, one omitting `by` refuses `invalid_runtime_input`/`missing-member`, and an invocation of `peek` with a non-null `result` refuses `ill_typed`/`operator-ineligible` at `result` naming `peek` and `Operation.returns.typeRef`. | Test (TC-897) |
| FR-056-AC-8 | End to end, the filament-core-data#173 architecture fixture runs bundle → quire-rs → lift → intake seam; its ports resolve with owning part, direction, interface type and multiplicity, a connection between them is admitted under FR-152, and the model linker binds a native package's references to those declarations. | Test (TC-148) |
| FR-056-AC-44 | A business bundle with model-declaring artifacts `FR-001` and `OP-001`, including the underscore member names and references in TC-145, passes the real FCD bundle-to-lift path and FSL's intake/read path. The admitted declarations retain keys `ix://<package identity>/FR-001` and `ix://<package identity>/OP-001`; field and operation member identities retain their authored names and references resolve to those declarations, with no refusal caused by the artifact ids' spelling. | Test (TC-145) |
| FR-056-AC-51 | Over `function a1 using v(x: Text[0, 8; nfc]): Boolean pure { x = Text("\u00e9") }` and `function a2 using v(x: Text[0, 8; nfc]): Boolean pure { x = Text("e\u0301") }`, `x` holding U+00E9 gives `true` for both, and `x` holding the empty text gives `false` for both; the two bodies hold the one retained sequence U+00E9. Over `Text[0, 8; unicode-scalars]` the same bodies are `true` for U+00E9 and U+0065 U+0301 respectively and `false` for the other. `function r1 using v(): Text[1, 1; nfc] pure { Text("e\u0301") }` checks (the retained length is one) and returns the text U+00E9; `Text[0, 1; binary-utf8]` with `Text("\u00e9")` refuses `TextLiteralOutsideBounds` (two bytes) and `Text[0, 2; binary-utf8]` admits it. | Test (TC-1052) |
| FR-056-AC-52 | `function b1 using v(): Text[0, 2; nfc] pure { Text("abc") }` refuses `ill_typed`/`type-mismatch` with the cause `TextLiteralOutsideBounds` naming `abc`, the bounds `0` and `2`, the profile `nfc`, the retained length `3` and the span of the call, and `Text[2, 2; nfc]` with `Text("e\u0301")` refuses it with retained length `1`; `Text[1, 8; nfc]` with `Text("")` refuses it with retained length `0`. A `Text("abc")` in the body of a function whose result is `String`, `Integer` or `UUID`, and as an operand of `=` against a `String` operand, each refuse `ill_typed`/`type-mismatch` at the call, and `r = Text("abc")` over `r: String` and `x = "abc"` over `x: Text[0, 8; nfc]` still refuse (FR-056-AC-41); no refusal yields a value or a coercion. | Test (TC-1052) |
| FR-056-AC-53 | The AC-20 package with `reading` typed `ix://filament/native/Float32` is admitted and assembles, and `reading`'s value type is `ValueType::Float` of width binary32 with rounding mode `exact`. | Test (TC-3004) |
| FR-056-AC-54 | An operation `calibrate` of the object type `ConfigVersion` whose parameter `offset` and whose result are typed `ix://filament/native/Float64` is admitted and assembles, and the parameter and the result each have `ValueType::Float` of width binary64 with rounding mode `exact`. | Test (TC-3004) |
| FR-056-AC-55 | A tuple type `Pair` whose position 0 is typed `ix://filament/native/Float64` and whose position 1 is typed `ix://filament/native/Integer`, and a `ConfigVersion` field `pair` typed `Pair`, are admitted and assemble; `pair`'s position 0 is `ValueType::Float` of width binary64 with rounding mode `exact`. | Test (TC-3004) |
| FR-056-AC-56 | A variant type `Sample` with a case `Read` whose `payloadType` is `ix://filament/native/Float32` and a nullary case `Missing`, and a `ConfigVersion` field `sample` typed `Sample`, are admitted and assemble; `Read`'s payload is `ValueType::Float` of width binary32 with rounding mode `exact`, and `Missing` has no payload. | Test (TC-3004) |
| FR-056-AC-57 | Over `ConfigVersion` with Float64 fields `reading` and `limit`, the invariants `self.reading <= self.limit`, `self.reading + self.limit = self.limit` and `convert<Float64[nearest-even]>(self.reading) + convert<Float64[nearest-even]>(self.limit) <= convert<Float64[nearest-even]>(self.limit)` check. Each IEEE node carries the law `ieee_profile`, whose definition is `filament.value.ieee754-2019-default/v1`; the bare `+` has rounding mode `exact` and the converted `+` `nearest-even`. Evaluated with `reading` `3ff0000000000000` (1.0) and `limit` `3ca0000000000000` (2^-53), the bare `+` refuses `ieee_not_exact`/`rounding-required` with the flag `inexact` and no bits, and the converted `+` gives `3ff0000000000000` with `inexact`. | Test (TC-3005) |
| FR-056-AC-58 | Over Float64 fields `a` and `b`, `self.a = self.b`, `self.a != self.b`, `self.a < self.b`, `self.a <= self.b` and `self.a = float64(bits: 0x0000000000000000)` check to `Boolean`. With `a` and `b` both `7ff8000000000000` (NaN), `=` is false, `!=` true and `<=` false; with `a` `0000000000000000` (+0) and `b` `8000000000000000` (-0), `=` is true, `<` false and `<=` true. A `Set<Float64>` holding +0 and -0 has two members, and two states differing only in `a` being +0 or -0 have distinct state keys. | Test (TC-3005) |
| FR-056-AC-59 | Over a Float64 field `a`, each of `self.a = 0`, `self.a = self.versionNumber` (`Int[0, 1000]`), `self.a < self.count` (`Integer`), `self.a = self.f32` (a Float32 field), `self.a + 1 = self.a` and `self.a = convert<Float64[nearest-even]>(self.a)` refuses `ill_typed`/`type-mismatch` at the operator, naming both operand types, and the unit yields no checked graph. | Test (TC-3005) |
| FR-056-AC-60 | Over a model whose `Gauge` has a Float64 field `a` and an operation `flip()` with frame `modifies a` and `post F { self.a = -pre(self.a) }`, the explicit-state checker returns no `RequiresBound`. From initial `a` `3ff0000000000000` (1.0) it reaches exactly the states 1.0 and `bff0000000000000` (-1.0), with one candidate per application. From initial `a` `0000000000000000` (+0) it reaches exactly +0 and `8000000000000000` (-0), two states with distinct keys, and each application has two candidates, because both zeros are `numericEqual` to the solved value (FR-120-AC-34). A simulation run applying `flip()` twice from 1.0 ends at 1.0 with no flag. | Test (TC-3006) |
| FR-056-AC-61 | Over the AC-60 model, negotiation of an SMT item settles it `unsupported` with `unknown_required_feature`/`unsupported-feature` naming the width `float64`, and admission of the package is unchanged; a direct `encode_smt_query` call refuses `SmtEncodingRefusal` `field-sort` naming the object and `a`, and writes no script. No script holds a `Real` or `Int` constant for `a`. | Test (TC-3006) |
| FR-056-AC-62 | Exporting the AC-60 model writes `a` through FSpec FR-812's binary floating point mapping, a tagged value with its sign, integer significand and exponent, and its `-` as the generated negation; the invariant `self.a != float64(bits: 0x7ff8000000000001)` exports its constant as `[tag \|-> "nan", bits \|-> "7ff8000000000001"]` (FSpec FR-812-AC-8); the export never holds `a` as a rational or decimal value. | Test (TC-3006) |
| FR-056-AC-63 | A domain package `test/bound` declaring value types `Flag`, `Count`, `Name`, `Reading` and `Sample`, each with `target` `ix://filament/native/Boolean`, `Integer`, `String`, `Float64` and `Float32` respectively, and an object type `Holder` with one field typed by each, is admitted and assembles with no `UnsupportedModelMember` refusal, and the fields' value types are `Boolean`, `Integer`, `String`, `Float64` (binary64, `exact`) and `Float32` (binary32, `exact`); `self.count = 1` and `self.flag = true` check. Value types `Memo` and `Ratio` with `target` `ix://filament/native/Text` and `Rational`, a value type `Cash` with `target` `ix://filament/native/Decimal` and no policy (FCD admits no policy on it), the alias `Amount` (kind `alias`, `target` `ix://filament/native/Decimal`, carrying the decimal policy `{precision: 5, scale: 2}`, as `Rate` of FR-056-AC-66 does), and fields `memo`, `ratio`, `cash` and `amount` typed by them are admitted with the unit; the clauses `self.memo = self.memo` and `self.cash = self.cash` each refuse `ill_typed`/`operator-ineligible` at the `field` projection, naming `Holder` and `Field.typeRef`, and `amount` has the Decimal value type `Decimal[-99999, 99999; 2, 2; exact]`, so `self.amount = self.amount` checks. With `Amount`'s policy removed, the validator refuses `DECIMAL_POLICY_MISSING` and intake refuses `invalid_model_binding`/`malformed-declaration`. | Test (TC-3031) |
| FR-056-AC-64 | A timed unit whose domain package declares a value type `Watch` with `target` `ix://filament/native/Clock` and a constraint `max` `5` whose `appliesTo` is `Watch`, and an object type `Call` with a field `w` typed `Watch` and an optional field `v` typed `Watch`, checks under `Dense` to the clock places `Call.w` and `Call.v` (guarded by `v`'s presence) with the time invariant `x <= 5` on each, and raises no `UnsupportedModelMember` or `malformed-declaration` refusal. The same package with `Watch`'s constraint keyword `min` refuses `invalid_timed_model`/`time-invariant-shape`; with keyword `maxLength` it refuses `invalid_model_binding`/`malformed-declaration` at the constraint; and an option value type whose `inner` is `Watch` refuses `invalid_model_binding`/`malformed-declaration` at `TypeDefinition.inner`. | Test (TC-3031) |
| FR-056-AC-65 | Over FSpec TC-2054's `test/refunds` package, intake admits `Order/note` with `firstApprover` `required` and `secondApprover` `optional`, and the type environment gives `firstApprover` `Reference<R::Staff>` and `secondApprover` `Option<Reference<R::Staff>>`. With `secondApprover`'s `presence` `"maybe"`, `null` or absent, intake refuses `invalid_model_binding`/`malformed-declaration` at `Order/note`, path `Operation.params[1].presence`; with `secondApprover` typed by the option value type `OptStaff` and presence `optional` it refuses the same pair at the same path; with `OptStaff` and presence `required` it admits `secondApprover` as `Option<Reference<R::Staff>>`. | Test (TC-3040) |
| FR-056-AC-66 | Admitting and assembling the golden package `tests/fixtures/decimal-value-types.semantic-ir.json` gives each member exactly the type `tests/fixtures/decimal-value-types.expected.json` lists, compared as `DecimalType` bounds, scales and mode: `Meter.soc` (`Soc`, `scalar` `decimal`, policy `(5, 2)`, `min` `"0"`, `max` `"1"`) is `Decimal[0, 100; 2, 2; exact]`; `Meter.price` (`(10, 2)`, no bound) is `Decimal[-9999999999, 9999999999; 2, 2; exact]`; `Meter.margin` (`(4, 1)`, `exclusiveMin` `"-1"`, `exclusiveMax` `"1"`) is `Decimal[-9, 9; 1, 1; exact]`; `Meter.tax` (`(3, 3)`, `min` `"0.125"`) is `Decimal[125, 999; 3, 3; exact]`; `Meter.whole` (`(38, 0)`) has bounds of 38 nines on each side at scale `0`; `Meter.fee` (`typeRef` `ix://filament/native/Decimal` with the field policy `(6, 2)`) is `Decimal[-999999, 999999; 2, 2; exact]`; `Meter.rate` (alias `Rate` of `ix://filament/native/Decimal` carrying `(7, 4)`, `min` `"0.0001"`, `max` `"1"`) is `Decimal[1, 10000; 4, 4; exact]`; `Meter.half` (alias `Half` over `Soc` with `max` `"0.5"`) is `Decimal[0, 50; 2, 2; exact]` (FR-056-AC-67); the parameter `adjust.by` (native Decimal, field policy `(5, 2)`) is `Decimal[-99999, 99999; 2, 2; exact]` and the result of `adjust` (`Soc`) is `Decimal[0, 100; 2, 2; exact]`. No member has `smin` different from `smax`, a mode other than `exact`, or no checked type. In the checked package, `Meter.soc`, the result of `adjust` and a source annotation `Decimal[0, 100; 2, 2; exact]` name one `bounded_domain`/`decimal_range` node (FSpec FR-322-AC-478). | Test (TC-3042) |
| FR-056-AC-67 | Bounds on every node of the walk narrow the range, and on each side the tighter bound wins. In the AC-66 package, `Meter.half` is typed by the alias `Half` over `Soc`, which carries only `max` `"0.5"` and no policy. It is `Decimal[0, 50; 2, 2; exact]`. The bound on `Half` is never dropped, and `Soc`'s `max` `"1"` does not widen it. With `Half`'s `max` replaced, in turn: `"2"` gives `Decimal[0, 100; 2, 2; exact]` (`Soc`'s `max` is tighter); `exclusiveMin` `"0.1"` gives `Decimal[11, 100; 2, 2; exact]`; `min` `"0.6"` gives `Decimal[60, 100; 2, 2; exact]`; `min` `"1.5"` gives `150 > 100` and refuses `invalid_model_binding`/`malformed-declaration`, naming `constraints` and the two coefficient bounds. `Meter.soc` stays `Decimal[0, 100; 2, 2; exact]` in every case. | Test (TC-3042) |
| FR-056-AC-68 | Over the AC-66 package, the invariants `self.soc >= 0.20`, `self.soc = self.soc`, `self.fee = self.fee` and `self.rate <= 1.0` check (an Integer literal `1` against a Decimal member is `ill_typed`/`type-mismatch`, so the bound is written `1.0`) with no refusal. The FSpec planning fixture `o2-battery-dispatch` model (golden copy `tests/fixtures/o2-battery-dispatch.semantic-ir.json`) (its `Soc` is `scalar` `decimal`, policy `(5, 2)`, `min` `"0"`, `max` `"1"`) is admitted with no `unsupported_construct` refusal naming `scalar=decimal`, and its `SocFloor` invariant `self.soc >= 0.20` checks. | Test (TC-3042) |
| FR-056-AC-71 | Over the AC-66 package, an FR-106 snapshot whose `Meter` supplies `soc` as `{"kind": "decimal", "coefficient": "50", "scale": "2"}`, `{"coefficient": "5", "scale": "1"}`, `{"coefficient": "1", "scale": "0"}` or `{"coefficient": "0", "scale": "0"}` admits it; `{"coefficient": "101", "scale": "2"}`, `{"coefficient": "-1", "scale": "2"}` and `{"coefficient": "5", "scale": "3"}` (`0.005`, finer than scale `2`) each refuse `invalid_runtime_input`/`invalid-value` at `fields.soc`, naming `Decimal[0, 100; 2, 2; exact]` and the supplied coefficient and scale. `margin` admits `0.9` and refuses `1` and `-1` the same way; `tax` admits `0.125` and refuses `0.124`. | Test (TC-3042) |
| FR-056-AC-72 | Each single defect of the AC-66 package refuses once, admits no declaration and leaves no partial one. Intake refuses each of these `invalid_model_binding`/`malformed-declaration` with the diagnostic code named: `Soc` without `decimal` (`DECIMAL_POLICY_MISSING`); `fee` without its field policy (`DECIMAL_POLICY_MISSING` at `fee`); `soc` adding the field policy `(5, 2)` (`DECIMAL_POLICY_CONFLICT`); an `Amount` value type with `target` `ix://filament/native/Decimal` carrying a policy (`DECIMAL_POLICY_CONFLICT`: a policy on a `target`-bound value type); `Soc` with `precision` `39`, `precision` `0` or `scale` `3` over `precision` `2` (`SCHEMA_VIOLATION`); `Soc`'s `min` as `"0.001"`, `"1000"`, `"00"` or the JSON number `0` (`INVALID_OPERAND`). Intake refuses each of these at `Soc` with no schema diagnostic code (it sets aside the schema's `unit` diagnostic on a decimal value type as it does on a Rational one): a `unit` member `invalid_model_binding`/`malformed-declaration` naming `unit`; an `enumValues` constraint `unsupported_construct`/`declaration-form` naming `enumValues`; a second `min` `invalid_model_binding`/`malformed-declaration` naming `min`; `min` `"1.5"` with `max` `"1"` (`150 > 100`), and `Margin` with `exclusiveMin` `"0.9"` and `exclusiveMax` `"1"` (`10 > 9`), each `invalid_model_binding`/`malformed-declaration` naming `constraints` and the two coefficient bounds. With both a `unit` and an `enumValues`, only `unit` is reported. Each added constraint carries an identity of its own, so no row is decided by a duplicate identity. Every row reports its named item, and no `Soc`, `Meter` or other declaration is built. `enumValues` stays an FSL `declaration-form` refusal even though filament-core-data admits it on a decimal subject. | Test (TC-3042) |

### FR-056-AC-17

Execute payload controls through the shared kernel's public admission APIs,
then bind the independently admitted types at FSL's domain-model boundary.
Use independent fixed expected text, not the encoder's output as its own oracle.

- Admit UUID `00112233-4455-6677-8899-aabbccddeeff`, Nil
  `00000000-0000-0000-0000-000000000000` and Max
  `ffffffff-ffff-ffff-ffff-ffffffffffff`. Retain their exact 128-bit content.
  The canonical version/variant pattern is not restricted: for example,
  `00112233-4455-f677-0899-aabbccddeeff` is admitted unchanged too.
- Refuse uppercase and mixed-case versions of the first UUID, its hyphenless,
  braced and `urn:uuid:`-prefixed forms, a moved hyphen, invalid hex, a missing
  digit, added whitespace and a non-ASCII digit as `noncanonical-payload`.
- Admit Timestamp `0`, `1`, `-1` and both signed-128 endpoints. Refuse `-0`,
  `+1`, `01`, `-01`, empty text, whitespace, non-ASCII digits, `1.0`, `1e0`,
  `1970-01-01T00:00:00Z`, an offset calendar form and a leap-second calendar
  form as `noncanonical-payload`. Refuse each endpoint's adjacent exterior
  integer as `payload-out-of-domain`. A leading-zero exterior value still
  refuses `noncanonical-payload` first.
- Refuse each closed wire object's missing, duplicate or unknown member,
  wrong tag and non-string payload, including the bare JSON number `0`,
  before payload admission. No rejected input produces a repaired value.
- Same-kind equal payloads give true and equal canonical keys; changing one
  UUID digit or Timestamp `0` to `1` gives false. Mixed UUID/Timestamp/Integer
  pairs give a typed refusal, not false, under FR-149. These controls do not
  select an ordering or arithmetic operation.

## Open Questions

| Question | Owner | Blocked criteria |
| --- | --- | --- |
| Whether the unit-language type names `String`, `UUID` and `Timestamp` resolve as predeclared names (FR-091's resolution list, recommended) or become reserved type keywords of FSpec's shared grammar, which would also change FSL's lexer and CST grammar. | Architect decision | FR-091-AC-40 |
| Component, endpoint, participant contract and configuration constructs have no FR-208 meaning id, so a construct naming one is refused under FR-154-AC-7 until FR-208 adds ids for them. | Architect decision | None in this requirement; FR-048 positive component, endpoint and participant cases |

## Dependencies

- **Upstream:** [US-002](../usecase/US-002-link-exact-models.md); Quire
  specification AD-006 and FR-150–154 own model intake, normalization,
  conformance, systems kinds and closed lookup; FR-208 and FR-154
  own the Quire meaning ids and artifact-id identity; filament-core-data
  FR-142/FR-143 and agent-ix/filament-core-data#172 own Semantic IR 2.0.0, the
  embedded `constructs` table and the reader; quire-rs owns artifact extraction.
- **Downstream:** [FR-036](FR-036-link-composed-native-packages.md) links native
  declarations against the admitted declarations;
  [FR-042](FR-042-publish-compiled-protocol-artifacts.md) names the domain
  package in the compiled-protocol `Model`;
  [IT-012](../integration/IT-012-domain-package-model-intake.md) exercises the
  real crates end to end on the agent-ix/filament-core-data#173 fixture.
- Implementation: agent-ix/filament-spec-language#131. Compiled-protocol `Model`
  wire change: agent-ix/filament-spec-language#132.

## References

- Linear QSL-290 (AC-11: a `Text` scalar type is admitted with its FSpec FR-141 profile).
- Linear QSL-219 (AC-13, AC-14: a number with no exact RFC 8785 spelling refuses `noncanonical_wire`); FSpec FR-271 and FR-272 catalog the code, its causes and `document_pointer` (filament-specification#180).
- FSpec FR-141, "Text and enumeration profiles": the six text profiles.
- [TC-897](../test-cases/TC-897-text-is-the-native-text-name.md) retains the
  parameterized Text and unknown-native controls and adds canonical K2 payload
  controls; [FSpec TC-235](ix://agent-ix/filament-specification/TC-235) owns the
  complete K2 fixture, M04's Timestamp requirement and M17's subtype vectors.
- IR-704 owns filament-exact's UUID/Timestamp implementation against the canonical
  payload contract above. Reader alignment and FSL/shared-value integration
  remain separate dependencies; accepting this spec does not deliver them.
- [TC-3042](../test-cases/TC-3042-decimal-value-types-from-the-decimal-policy.md)
  verifies the Decimal value types read from the filament-core-data decimal policy.
- [TC-1052](../test-cases/TC-1052-native-string-uuid-and-timestamp-literals.md)
  verifies the String, UUID and Timestamp literals in `=` and `!=` and the explicit `Text("...")` constructor.
- [TC-1028](../test-cases/TC-1028-unit-equality-on-native-string-uuid-and-timestamp.md)
  verifies unit-language `=` and `!=` over native String, UUID and Timestamp.
- [TC-992](../test-cases/TC-992-native-string-and-uuid-checked-leaves.md)
  verifies checked leaf mapping, exact String equality, UUID identity and
  display. FSpec TC-235 owns the K2 source declarations.
