---
id: FR-260
title: "Admit semantic-IR package documents at any depth under the intake byte limit"
type: FR
relationships:
  - target: ix://agent-ix/filament-spec-language/US-027
    type: implements
  - target: ix://agent-ix/filament-spec-language/ADR-030
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/FR-056
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/FR-259
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/FR-255
    type: depends_on
---
# FR-260: Admit semantic-IR package documents at any depth under the intake byte limit

## Description


The `fsl-model-intake` adapter SHALL parse and validate caller bytes with FCD
and preserve FCD validation diagnostics at the adapter boundary.
The `fsl-model-intake` adapter SHALL convert a valid document to a neutral
`serde_json::Value` document for `fsl-semantics`.
`fsl-semantics` SHALL make its own admission and model-reading decisions from
that neutral value, whatever its JSON nesting, bounded by the intake byte limit
(ADR-030 D-4.6).
No FCD type or validation decision crosses into `fsl-semantics`.



## Behavior

1. **Adapter byte intake.** `fsl-model-intake` SHALL read caller bytes once through FCD's
   duplicate-rejecting parser under `intake.input_bytes`.
2. **Adapter validation and conversion.** The adapter SHALL validate the parsed document with
   FCD and convert it to one neutral `ModelPackageDocument` containing a
   `serde_json::Value`, identity and source-byte count. The adapter SHALL NOT
   supply FSL semantic-index or variant-identity decisions. `fsl-semantics`
   SHALL build its own read index and perform its own selection and reader
   checks from the value. The dependency edge is adapter to core only.
3. **Retired (document digest removed).** No digest of the document is
   computed; the package is selected by identity and version (FR-154).
4. **Adapter malformed input.** When FCD's parser refuses the document, adapter parsing
   (`fsl_model_intake::parse_document`) SHALL refuse it
   `invalid_model_binding`/`malformed-declaration` at the document root `$`,
   carrying the reader's byte offset. A lone surrogate escape is one such
   refusal.
5. **Adapter validation refusal.** When FCD validation reports one or more
   errors, `parse_document` SHALL refuse the bytes without creating a neutral
   package input. Its refusal SHALL retain every error diagnostic and map the
   first diagnostic to FR-154's typed `malformed-declaration` cause, including
   the owning node, member path and any source artifact and span.
6. **Adapter byte limit.** When the document is longer than `intake.input_bytes`,
   intake SHALL refuse it as `resource_exhausted`/`intake-limit-exceeded`
   naming the input-bytes limit, its bound, the document's length and
   setting `intake.input_bytes` (FR-255). `intake.input_bytes` has a
   published default of 67108864 bytes, has no ceiling, and is set through
   the intake limits' builder.
   When the read cannot reserve memory, intake SHALL refuse
   the document `resource_exhausted`/`allocation-failed`, carrying the bytes
   requested (FR-259 B6).
7. **FSL cycle reading.** When a neutral document's composite types form a
   cycle, the FSL reader SHALL report the cycle naming its types, whatever
   the cycle's length.
8. **Adapter conversion depth.** The adapter SHALL convert FCD's parsed tree
   to `serde_json::Value` with native stack use that does not grow with
   document depth.
9. **FSL neutral-value depth.** FSL SHALL traverse and drop a neutral value
   without native stack growth.

## Acceptance Criteria

| ID | Criteria | Verification |
| --- | --- | --- |
| FR-260-AC-1 | On a thread with a 512 KiB stack, `fsl-semantics` receives a neutral `ModelPackageDocument` whose `fields` member contains an array nested 100,000 deep. The FSL reader refuses the malformed field with its typed malformed-declaration cause, without a `resource_exhausted` cause or an outcome naming depth. | Test (TC-730) |
| FR-260-AC-2 | `fsl_model_intake::parse_document` refuses a package document holding the escape `"\udc00"` in a string as `invalid_model_binding`/`malformed-declaration` at `$`, retaining the parser's byte location. | Test (TC-730) |
| FR-260-AC-3 | On a thread with a 512 KiB stack, `fsl-semantics` refuses neutral documents whose composite types form cycles of 300 and 100,000 types with its own typed cycle cause naming the relationship that closes each cycle. | Test (TC-731) |
| FR-260-AC-4 | A document one byte longer than `intake.input_bytes` at bound `B` is refused `resource_exhausted`/`intake-limit-exceeded` naming the input-bytes limit, bound `B`, actual `B + 1` and setting `intake.input_bytes`. With the setting raised to `B + 1` through the intake limits' builder and through FR-255's settings operation given `intake.input_bytes=<B + 1>` (FR-255), which the driver CLI exposes as `--limit` (ADR-029 CB-1), the same document is judged on its content. | Test (TC-732) |
| FR-260-AC-5 | On a thread with a 512 KiB stack, the adapter converts FCD's reader tree nested 100,000 deep (arrays and objects) into `serde_json::Value`. A shallow document preserves the `serde_json` value semantics of the same text. | Test (TC-730) |
| FR-260-AC-6 | When FCD validation reports multiple errors for byte input, `parse_document` refuses with FR-154's `IntakeMalformedDeclaration` cause mapped from the first error diagnostic's node, member, source artifact and span, and the refusal detail retains every diagnostic. | Test (TC-730) |
| FR-260-AC-7 | On a thread with a 512 KiB stack, a neutral `ModelPackageDocument` holding a 100,000-deep value drops without stack overflow. | Test (TC-730) |

## Dependencies

- [ADR-030](../decisions/ADR-030-arbitrary-nesting-depth-no-fixed-caps.md)
  D-4.6 and D-8 overlap item O-4.
- [FR-056](FR-056-admit-domain-package-model-declarations.md) defines
  intake.
- [FR-259](FR-259-encode-identities-and-read-json-through-filament-canonical-at-any-depth.md)
  defines the shared reader and event API FSL consumes.
- [FR-255](FR-255-name-the-setting-that-raises-a-reached-limit.md) names
  `intake.input_bytes`.

## Overlap

The semantic-IR crate's move onto `filament-canonical`'s reader tree and its
own cycle diagnostics are Filament-owned requirements (ADR-030 D-8 O-4).
FR-260-AC-3 separately tests FSL's neutral-value cycle refusal, without
consuming the adapter's FCD validation decision.

## References

- FSpec FR-460, the ecosystem depth rule (Linear STD-143, which supersedes
  STD-125).
- Linear QSL-381.
