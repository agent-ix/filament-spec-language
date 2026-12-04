---
id: TC-897
title: "Domain natives retain Text profiles and canonical K2 payloads"
type: TC
relationships:
  - target: ix://agent-ix/filament-spec-language/FR-056
    type: verifies
---
# TC-897: Domain natives retain Text profiles and canonical K2 payloads

## Description

Verify that model intake admits a scalar type bound to `Text` with each of
FSpec FR-141's six profiles as `Text[min, max; profile]`, refuses bounds
outside `0 <= min <= max`, refuses a profile
FR-141 does not define, admits bare `ix://filament/native/Text` and
`ix://filament/native/Rational` members with no checked type and refuses each
use of them, types `ix://filament/native/Decimal` members through their decimal
policy (FR-056 "Decimal value types"), and refuses an undeclared native name,
`ix://filament/native/UnknownText`. K2's `String` remains a declared native;
it is neither this unknown-name case nor a parameterized Text alias.
Verify the exact native-payload controls of
[FR-056](../functional/FR-056-admit-domain-package-model-declarations.md#fr-056-ac-17).
Scope: FR-056-AC-11, FR-056-AC-43 and the canonical-payload part of FR-056-AC-17;
FSpec TC-235 retains K2's model binding and complete business vectors.

## Test Procedure

Steps 1, 2 and 5 declare `Label` as a Text value type in the form of
FR-056-AC-37 and depend on the amended semantic-IR validator that FR-056's
Text paragraph states (a length or format constraint applied to a value type
of `scalar` `string` is applicable). Steps 3 and 8 depend on the validator's
native vocabulary naming `Text`, `Rational` and `Decimal`: a validator whose
native set lacks one refuses that `typeRef` `invalid_model_binding`/
`malformed-declaration` at the member, as step 4 does.

Start from a domain package whose object type `Note` declares a field
`label` and an operation `rename(to): Boolean` that intake admits.

1. Add a scalar type `Label` bound to `Text` with bounds `0` and `64` and
   profile `nfc`, set `label`'s `typeRef` to `Label` and admit. Repeat with
   each of `unicode-scalars`, `nfd`, `nfkc`, `nfkd` and `binary-utf8`.
2. Set `Label`'s profile to `nfx` and admit. Then restore `nfc` and admit
   with `Label`'s bounds `-1` and `64`, then `65` and `64`.
3. Set `label`'s `typeRef` to `ix://filament/native/Text` and admit.
4. Set `label`'s `typeRef` to `ix://filament/native/UnknownText` and admit.
5. Repeat steps 1 to 4 with `label` restored and the `typeRef` set on
   `rename`'s parameter `to`, then on `rename`'s result.
6. Through the actual shared kernel's public admission APIs, execute every
   FR-056-AC-17 canonical-payload control: UUID bit patterns and invalid
   spellings; Timestamp zero, signs, endpoints, exterior values and invalid
   spellings; malformed closed wire objects at the wire adapter boundary.
   Compare independently written expected payload text and type identity.
   Run the concrete adapter vectors below with their retained input origins;
   compare the complete code, cause, location kind, document and path steps,
   the typed kernel construction cause where reached, and absence of outputs.
7. Compare independently admitted equal UUID payloads, then one differing
   digit; independently admitted Timestamp `0` values, then `0` versus `1`.
   Compare their same-kind canonical keys. Try UUID against Timestamp and
   each against `Int`, retaining the typed refusal and no Boolean.
8. Build FR-056-AC-43's package: `Note` with `memo` (`Text`), `ratio`
   (`Rational`), `amount` (`Decimal`), `amounts` (`Decimal`, `[0, 3]`), the two Decimal
   fields each carrying the field decimal policy `{precision: 5, scale: 2}`,
   `count` (`Integer`), `scale(by: Rational): Integer` and `peek(): Text`,
   every `typeRef` under `ix://filament/native/`. Compile a unit selecting it
   with no clause naming these members. Then, one at a time, add the
   invariants `self.memo = self.memo`, `self.ratio = self.ratio`,
   `self.amount = self.amount` and `self.amounts = self.amounts`, an
   invariant comparing a call of `scale` with argument `self.count` to `1`,
   an invariant comparing a call of `peek()` to itself, and an operation
   `touch()` with `modifies memo` and postcondition `self.memo =
   pre(self.memo)`; then `touch()` with `modifies memo` and no postcondition.
9. Over step 8's admitted unit with an invariant over `count`, admit an
   FR-106 snapshot whose `Note` object supplies `count`, `amount` `{"kind":
   "decimal", "coefficient": "1", "scale": "0"}` and an empty `amounts` and
   omits `memo` and `ratio`, then the same snapshot supplying `{"kind": "text",
   "text": "a"}` for `memo`. Admit an invocation of `scale` supplying `by`,
   one omitting `by`, and an invocation of `peek` with a non-null `result`.
   Over the same package with an operation `tint(shade?: Text): Integer`,
   whose parameter presence is `optional`, admit an invocation and a
   `PreCall` selection omitting `shade`, then an invocation supplying it.

## Expected Results

- Step 1: admitted each time; `label`'s value type is `Text[0, 64; p]` for
  the profile `p` set.
- Step 2: `nfx` and the bounds `65` and `64` are admitted with `Label` having
  no checked type, and a member typed by it refuses `ill_typed`/
  `operator-ineligible` at field typing (FSpec FR-322-AC-44, TC-280 MA-14/15);
  the bounds `-1` and `64` are refused `invalid_model_binding`/
  `malformed-declaration` at `Label` by the semantic-IR validator.
- Step 3: admitted, `label` with no checked type and no refusal.
- Step 4: refused `invalid_model_binding`/`malformed-declaration` at
  `label`, naming `ix://filament/native/UnknownText`.
- Step 5: the same outcomes at the parameter and at the result.
- Step 6: exactly FR-056-AC-17's admissions and typed payload failures, with
  noncanonical text decided before Timestamp range. Every adapter vector below
  has exactly its stated `invalid_runtime_input` cause and typed JSON input
  path. Envelope failures precede kernel construction; kernel failures retain
  their native-specific construction class. No failure produces an admitted
  native value, repaired payload or Boolean. Generic `invalid-value` for a
  missing/duplicate/unknown member, or a lost path, fails this oracle.
- Step 7: equal same-kind payloads give true and equal keys; changed payloads
  give false and unequal keys. Mixed kinds refuse under FSpec FR-149, never
  give false or convert. Each native key orders canonical payload content
  unsigned ASCII bytewise with a proper prefix first; it grants no ordering
  operator. Payload/codec success alone is no claim that K2 was admitted.
- Step 8: the unit with no such clause is admitted with no refusal at intake,
  at the members or at the `model` declaration. The `memo` and `ratio`
  invariants each refuse
  `ill_typed`/`operator-ineligible` at its projection, naming `Note` and
  `Field.typeRef`, and the `amount` and `amounts` invariants check, `amount` being
  `Decimal[-99999, 99999; 2, 2; exact]` and `amounts` a collection of it; the `scale` call refuses at the call naming `scale` and
  `Operation.params[0].typeRef`, with no refusal for `self.count`; the `peek`
  call refuses at the call naming `peek` and `Operation.returns.typeRef`; the
  `touch()` postcondition refuses at the post-state projection naming `Note`
  and `Field.typeRef`; `touch()` with no postcondition is admitted.
- Step 9: the snapshot omitting `memo` and `ratio` is admitted, with no
  `missing-member`, and the `count` invariant is checked against it; the
  snapshot supplying `memo` refuses `ill_typed`/`operator-ineligible` at
  `fields.memo` with the value unread; the `scale` invocation supplying `by`
  refuses the same at `parameters.by` naming `scale`; omitting `by` refuses
  `invalid_runtime_input`/`missing-member`; the `peek` invocation refuses at
  `result` naming `peek` and `Operation.returns.typeRef`. Both selections
  omitting `shade` are admitted with nothing bound for it (FR-106 check 10);
  the invocation supplying it refuses `ill_typed`/`operator-ineligible` at
  `parameters.shade` naming `tint`.

### Step 6 adapter vectors

Use the FSL canonical-native adapter boundary, not a fabricated new document
format or a direct kernel call pretending to decode JSON. The nested origins
come from the existing
[FR-106](../functional/FR-106-admit-snapshots-and-invocations.md)
snapshot shape: `populations[0].objects[1].fields.order_id` for a declared
UUID field and `populations[0].objects[1].fields.occurred_at` for a declared
Timestamp field. Supply the actual selected snapshot's document identity `D`
unchanged. This isolates the newly specified native envelopes at those field
slots; it does not assert that the current whole-document reader or its schema
already admits them.

The expected locations use
[FR-274](ix://agent-ix/filament-specification/FR-274)'s existing `json_path`
kind, document identity and tagged field/index steps. Define fixed expected
step sequences independently of the adapter result:

- `U` = `[field populations, index 0, field objects, index 1, field fields,
  field order_id]`.
- `T` = `[field populations, index 0, field objects, index 1, field fields,
  field occurred_at]`.
- `U.text`, `U.kind`, `U.extra` and `T.nanoseconds` append exactly one
  `field` step with that member's spelling. These abbreviations describe
  typed steps; they are not display strings or RFC 6901 pointers.

For example, `U.text` means a complete typed location whose kind is
`json_path`, document is exactly `D`, and steps are exactly
`[field populations, index 0, field objects, index 1, field fields,
field order_id, field text]`, using the published FR-274 discriminators,
not a newly defined location encoding. An empty path, a path lacking its enclosing
array indices, an absent document, a runtime-value path or a human display
path is not equal to this expected location.

The `Input` column contains exact envelope bytes presented at the indicated
origin. In rows that omit the unchanged UUID payload, `u` denotes exactly
the string `00112233-4455-6677-8899-aabbccddeeff`; expand it before execution.
All rows expect code `invalid_runtime_input` and the exact cause and location
listed. Kernel classes below refer to filament-exact's `ConstructionCause`
classes at `Component::Value`, not new diagnostic-catalog causes.

| Vector | Origin / expected native | Input | Exact cause | Exact JSON path | Deciding boundary / kernel construction result |
| --- | --- | --- | --- | --- | --- |
| A01 | `U` / UUID | `{"kind":"uuid","text":` (truncated at the payload) | `malformed-json` | `U` | Envelope read; kernel admission not called. The independently supplied origin remains known even though the envelope has no parsed tree. |
| A02 | `U` / UUID | `{"kind":"uuid"}` | `missing-member` | `U.text` | Envelope member validation; kernel admission not called. |
| A03 | `U` / UUID | `{"kind":"uuid","text":"u","text":"u"}` | `duplicate-member` | `U.text` | Original-byte envelope read detects the second `text`; kernel admission not called. No last-wins parse. |
| A04 | `U` / UUID | `{"kind":"uuid","text":"u","extra":true}` | `unknown-member` | `U.extra` | Envelope member validation; kernel admission not called. |
| A05 | `U` / UUID | `{"kind":"unknown","text":"u"}` | `invalid-value` | `U.kind` | Envelope tag validation; kernel admission not called. |
| A06 | `U` / UUID | `{"kind":"uuid","text":0}` | `wrong-value-kind` | `U.text` | Envelope payload-kind validation; kernel admission not called, even though zero fits a number domain. |
| A07 | `U` / UUID | `{"kind":"timestamp","nanoseconds":"0"}` | `wrong-value-kind` | `U.kind` | The native kind differs from the selected field's UUID type; no UUID value, retagging or coercion. |
| A08 | `U` / UUID | `{"kind":"uuid","text":"00112233-4455-6677-8899-AABBCCDDEEFF"}` | `invalid-value` | `U.text` | Kernel admission returns the noncanonical UUID construction class at `Component::Value`. |
| A09 | `T` / Timestamp | `{"kind":"timestamp","nanoseconds":"-0"}` | `invalid-value` | `T.nanoseconds` | Kernel admission returns the noncanonical Timestamp construction class at `Component::Value`. |
| A10 | `T` / Timestamp | `{"kind":"timestamp","nanoseconds":"170141183460469231731687303715884105728"}` | `invalid-value` | `T.nanoseconds` | Kernel admission returns the Timestamp out-of-domain construction class at `Component::Value`. |
| A11 | `T` / Timestamp | `{"kind":"timestamp","nanoseconds":"0170141183460469231731687303715884105728"}` | `invalid-value` | `T.nanoseconds` | Kernel admission returns the noncanonical Timestamp class, not out-of-domain; text admission precedes range. |
| A12 | `U` / UUID | `{"kind":"uuid","text":"INVALID","extra":true}` | `unknown-member` | `U.extra` | Envelope failure precedes the invalid payload; kernel admission not called. |

Each failed row exposes no constructed native value, normalized replacement,
effective model view or truth value. Retain the selected expected native kind
and original envelope bytes as inputs; neither is overwritten with a fallback
kind or a repaired spelling. A07's wrong-kind result is decided before any
attempt to treat the Timestamp payload as UUID. A08–A11 preserve the three
typed kernel failure classes while projecting their existing FSL code/cause
and retaining the full nested origin. The original positive and negative
canonical-payload controls remain required; this table adds diagnostic and
boundary assertions, not weaker admission alternatives.
