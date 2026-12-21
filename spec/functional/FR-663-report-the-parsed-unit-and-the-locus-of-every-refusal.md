---
id: FR-663
title: "Report the parsed unit and the locus of every refusal"
type: FR
relationships:
  - target: ix://agent-ix/filament-spec-language/US-001
    type: traces_to
  - target: ix://agent-ix/filament-spec-language/FR-002
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/FR-255
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/FR-286
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/FR-095
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/FR-106
    type: references
  - target: ix://agent-ix/filament-spec-language/FR-267
    type: references
---
# FR-663: Report the parsed unit and the locus of every refusal

## Description

A user who parses a unit needs to see what was parsed and how close it came
to the S1 limits, and a user whose input is refused needs to see where.
The `parse` outcome document (FR-002, FR-286) SHALL therefore carry a
`result` for a completed parse, and every refusal record of every outcome
document SHALL carry a `locus` member.

### Parse result

For a parse whose S1 and S2 complete, whether the unit is admissible or
not, `result` is:

```json
{"kind": "parsed",
 "source": {"authority": "agent-ix", "identity": "test:parent"},
 "path": "tests/fixtures/spine-compile.native",
 "bytes": "412",
 "usage": [
   {"setting": "s1.input_bytes", "bound": "...", "used": "412"},
   {"setting": "s1.tokens", "bound": "...", "used": "..."},
   {"setting": "s1.nodes", "bound": "...", "used": "..."},
   {"setting": "s1.work_units", "bound": "...", "used": "..."}
 ]}
```

`source` holds the unit's two FR-001 labels exactly; `path` is the path
label the caller gave; `bytes` is the exact count of source bytes read;
`usage` lists the four FR-255 S1 resource settings in this order (the diagnostic bound `s1.diagnostics` bounds the report, not the parse, and is not listed: FR-762), each with the
bound the parse ran under and the count the parse reached. The `s1.work_units`
row is a stage-local parser-dispatch count, not a share of kernel execution
charges. Its `used` is parser interpreter steps taken and its `bound` is the
sum of the parser-run count allowances, each summed over every parser engine
run the parse made (the selection prelude, the main parse and each recovery
retry; FR-255 sets each run's count allowance as `s1.work_units` per
significant token plus one token). Lexer
leaves are counted under `s1.tokens`, not in that row, so `used` never exceeds
`bound` for a parse that completes. Counts are ASCII
decimal strings in FR-038's integer spelling. The unit's identity is the
pair of labels the caller gave; the report adds no other identity of the
bytes. A parse refused before S1 completes (an identity, read or limit
refusal, or cancellation) has `result` `null`, and its refusal record is a
diagnostic.

### Refusal locus

Every refusal record, a diagnostic of the document and the refusal record
an item carries alike, SHALL hold `code`, `kind` and `locus`. `locus` is
always present and is exactly one of:

- a source locus (FR-095) for a refusal located in a source unit;
- the `located` imported-source form of [FR-267](FR-267-write-run-results-as-native-run-result-2.md#refusal-locus-wire)
  for a refusal located at an imported declaration's retained FCD source origin,
  preserving its exact `sourceIdentity` URI, authored path and line/column
  without inventing native source labels or byte offsets;
- an artifact locus (FR-095) for a refusal located in an identified
  artifact;
- a document locus for a refusal located in a JSON input document (a
  request, snapshot, invocation or model document):
  `{"kind": "document", "document": {"authority", "identity"} | null,
  "path": P | null, "pointer": "<RFC 6901 pointer>",
  "object": {"population", "key"} | null, "member": "<member name>" | null}`,
  where `object` names the snapshot object whose member failed and `member`
  the failing member's name;
- an input locus (FR-095 `Locus::Input`) for a refusal located in a
  caller-named input that is not an FR-001 artifact or a JSON input
  document, such as a member file of a handoff directory (FR-665);
- `null` when the refusal has no position, such as an unreadable request or
  input document file, whose path stays in the cause.

A snapshot or invocation admission refusal (FR-106 checks 1 to 11) SHALL
carry the document locus of the first failing member: the snapshot's
labels, the pointer to the member, the object's population and key, and
the member name. For a missing declared object field, a missing context
field or a missing required operation parameter the pointer names the
absent member, so the pointer says what is missing (FR-106-AC-82,
FR-663-AC-6, FR-106-AC-71); for a member missing inside a value, it stops
at the containing object.

The member name is that of the field, parameter or `result` whose value
was refused or, where the refusal names a member inside that value, that
member's. An `ill_typed` refusal of a member of no checked type
(FR-056-AC-43) names the model declaration in its own `member`, which for
a parameter or a result is the operation; its locus names the field,
parameter or `result` of the document.

Every non-null locus is one of the six tagged forms of FR-267's
**Refusal locus wire** (`region`, `located`, `occurrence`, `artifact`,
`document`, `input`), with the members that table lists, in an outcome document and
in a `native-run-result/2` document alike, so the strict reader of either
document reads every locus its producer writes.

This imported-source projection applies to both compilation and compilation
reached through native `run`. For the S3 unbounded-extent planning refusal at
an operation parameter ([FR-806](ix://agent-ix/filament-specification/FR-806)),
the adapter SHALL use that parameter's retained origin rather than the PLAN
declaration's or program's source region. The refusal carries `unsupported_projection`, so it exits with that
code's category exit, 21 (FR-285, one category per code; FSpec FR-806-AC-1),
not a route-specific exit. Imported-source locations retain the
imported form even when their native producer and its native source-label
pair are known; neither that pair nor the program's pair is projected for
the imported origin. Ordinary native byte spans retain actual native
provenance; an imported URI's scheme does not select that form. FR-267 owns the two conditional `located`
forms and their readback/refusal rules, including the exact flat imported
command-error `details`. If the parameter has no retained source origin, the
adapter SHALL use its existing `document` locus only when it directly retains
the actual input document and JSON pointer to that parameter. If neither is
available, the diagnostic's `locus` SHALL be present and `null`. It SHALL NOT
borrow the operation's origin, the program location or a byte-zero point.
FR-056 continues to own signature-type admission refusals and their operation
node origins; this rule governs the planning finite-domain refusal.

## Acceptance Criteria

| ID | Criteria | Verification |
| --- | --- | --- |
| FR-663-AC-1 | `OutcomeDocument::from_parse` over the `parse` operation's result for `tests/fixtures/spine-compile.native` with identity `agent-ix`/`test:parent` has `result` of kind `parsed` whose `source` is those labels, `path` the fixture path, `bytes` the fixture's byte count, and `usage` the four S1 settings in order with the `s1.input_bytes`, `s1.tokens` and `s1.nodes` rows each `bound` the default and each `used` the count the parse reached, `s1.input_bytes` used equal to `bytes`, and the `s1.work_units` row as AC-7 states. A unit holding `a < b < c` has a `parsed` result beside its `invalid_syntax` diagnostic. A parse with a blank label has `result` `null`. | Test (TC-1745) |
| FR-663-AC-2 | Parsing the fixture twice gives equal `result` members; parsing it with `s1.tokens` set to its token count reports `used` equal to `bound` for `s1.tokens`. | Test (TC-1745) |
| FR-663-AC-3 | A clause run over a current snapshot whose object `child` of population `config_history` lacks a required field `parent` refuses `invalid_runtime_input`/`missing-member` with a document locus naming the snapshot's labels, pointer `/populations/0/objects/1/fields/parent` (the absent member, not its containing object), `object` `{config_history, child}` and `member` `parent`; an unknown member `extra` on that object gives `unknown-member` with `member` `extra` and the pointer to it; a run whose request file is absent gives a refusal record whose `locus` is present and `null`. | Test (TC-1746) |
| FR-663-AC-4 | For TC-1746's operation-parameter planning refusal with an imported FCD origin, both the compile adapter and the native-run compile adapter write the imported `located` form and the exact flat command-error `details`, retaining URI, path and coordinates without bytes or a native source-label pair. A complete end-coordinate pair is preserved; an incomplete pair projects the start point while its partial original remains retained. Changing program labels preserves the projections. Removing the parameter origin without supplying a direct JSON document locus gives a present `locus: null`, even when the operation has an origin. An `ix://` URI remains imported, including when the imported declaration's native producer and its native pair are known separately. | Test |
| FR-663-AC-5 | A clause run over a current snapshot whose object `root` of population `config_history` holds `versionNumber` as a Boolean refuses `invalid_runtime_input`/`wrong-value-kind`, and one holding `{"integer": "1001"}` refuses `invalid-value`, each with a document locus naming the snapshot's labels, pointer `/populations/0/objects/0/fields/versionNumber`, `object` `{config_history, root}` and `member` `versionNumber`; a snapshot listing `root` again as its third object refuses `conflicting-identity` with pointer `/populations/0/objects/2/key`, the same `object` and `member` `key`. | Test (TC-1746) |
| FR-663-AC-6 | Over TC-1045's `pre` snapshot, a context without `cancelled` refuses `invalid_runtime_input`/`missing-member` with `member` `cancelled` and pointer `/contexts/0/fields/cancelled`, the absent member; one with an unknown field `extra` refuses `unknown-member` with `member` `extra` and pointer `/contexts/0/fields/extra`; and one holding `placed` as an integer refuses `wrong-value-kind` with pointer `/contexts/0/fields/placed`. | Test (TC-1045) |
| FR-663-AC-7 | `OutcomeDocument::from_parse` over the `parse` operation's result for `tests/fixtures/spine-compile.native` under the default limits reports an `s1.work_units` usage row whose `used` is no greater than its `bound`, and whose `bound` is the sum of the stage-local parser-dispatch count allowances across parser engine runs, not the per-token `s1.work_units` setting. | Test |

## Dependencies

- [FR-002](FR-002-parse-native-units.md): the `parse` operation.
- [FR-255](FR-255-name-the-setting-that-raises-a-reached-limit.md): the S1 settings.
- [FR-286](FR-286-serialize-every-outcome-as-one-json-outcome-document.md): the outcome document.
- [FR-095](FR-095-occurrence-keyed-source-map-and-locus.md): the source locus.
- [FR-106](FR-106-admit-snapshots-and-invocations.md): the admission checks whose refusals carry a document locus.
