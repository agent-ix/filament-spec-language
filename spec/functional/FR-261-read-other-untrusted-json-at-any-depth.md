---
id: FR-261
title: "Read observation documents at any depth"
type: FR
relationships:
  - target: ix://agent-ix/filament-spec-language/US-027
    type: implements
  - target: ix://agent-ix/filament-spec-language/ADR-030
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/FR-259
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/FR-255
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/FR-106
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/FR-111
    type: traces_to
---
# FR-261: Read observation documents at any depth

## Description

Every FSL read of untrusted JSON that has no typed reader SHALL go through
`filament-canonical`'s shared reader and its arena tree (FR-259), under the
calling stage's input byte limit, and SHALL report the document on its
content whatever its nesting (ADR-030 D-4.10). The site is the observation
document reader (FR-106), under `observation.input_bytes`,
`observation.objects` and `observation.values`. A library package has no
identity document to read: it is identified by its `LibraryName` alone
(FR-087).

## Behavior

1. **Shared reader.** The site SHALL read its document through
   `filament-canonical`'s shared reader into its arena tree.
2. **Malformed versus limit.** When the reader refuses the bytes as
   malformed, the site SHALL return its malformed-input refusal carrying the
   reader's byte offset; observation admission refuses those bytes as
   FR-106 check 1.3 defines. When the bytes exceed the
   site's input byte limit, the site SHALL return its limit outcome naming
   the limit, its bound, the length and the setting (FR-255). When the read
   or an encoding cannot reserve memory, the site SHALL return
   `resource_exhausted`/`allocation-failed` carrying the bytes requested
   (FR-259 B6). A site SHALL NOT report any of these as a document that is
   not an object.
3. **Content.** When the reader admits the document, the site SHALL judge it
   by its members and values, through the checks its own requirement
   defines.
4. **Observation counts.** The observation document reader SHALL bound a
   document by `observation.objects` and `observation.values`, each charged
   as the reader's tree is walked over an explicit heap stack. Each is a
   stage limit under FR-255 Behavior 1: a count past its bound refuses
   `stage_limit_exceeded`/`node-count-exceeded` naming the setting.

## Acceptance Criteria

| ID | Criteria | Verification |
| --- | --- | --- |
| FR-261-AC-1 | **RETIRED (the library package identity read is deleted).** A package is identified by its `LibraryName` alone (FR-087-AC-3); there is no package identity preimage to read and no `PreimageDefect`. | Test (TC-733), retired |
| FR-261-AC-2 | On a thread with a 512 KiB stack, observation admission over a snapshot document holding a field value nested 100,000 deep, within `observation.input_bytes`, reads the document and proceeds to FR-106's later checks; the same document past `observation.input_bytes` refuses `stage_limit_exceeded`/`input-bytes-exceeded`. | Test (TC-733) |
| FR-261-AC-3 | On a thread with a 512 KiB stack, the observation document reader reads a snapshot whose population's field holds a value nested 100,000 levels deep, counts it as `observation.values` and judges it on its content. With `observation.input_bytes` and `observation.values` raised to fit, it refuses `invalid_runtime_input`/`wrong-value-kind` at that field, because the field's declared type does not admit that value. With `observation.values` at 50,000, which the nested value alone crosses, it refuses `stage_limit_exceeded`/`node-count-exceeded` naming `observation.values`, bound 50,000 and the count reached, 50,001. | Test (TC-733) |

## Dependencies

- [ADR-030](../decisions/ADR-030-arbitrary-nesting-depth-no-fixed-caps.md)
  D-4.10.
- [FR-259](FR-259-encode-identities-and-read-json-through-filament-canonical-at-any-depth.md)
  defines the shared reader FSL consumes.
- [FR-106](FR-106-admit-snapshots-and-invocations.md) defines observation
  admission and its checks.
- [FR-111](FR-111-link-a-complete-v1-definition-bundle.md) defines the
  library limits.
- [FR-255](FR-255-name-the-setting-that-raises-a-reached-limit.md) names
  each setting.

## References

- FSpec FR-460, the ecosystem depth rule (Linear STD-143, which supersedes
  STD-125).
- Linear QSL-381.
