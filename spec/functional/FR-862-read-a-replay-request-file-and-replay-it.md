---
id: FR-862
title: "Read a replay request file and replay it"
type: FR
relationships:
  - target: ix://agent-ix/filament-spec-language/US-033
    type: implements
  - target: ix://agent-ix/filament-spec-language/FR-071
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/FR-072
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/FR-098
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/FR-640
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/FR-644
    type: references
  - target: ix://agent-ix/filament-spec-language/FR-285
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/FR-620
    type: references
  - target: ix://agent-ix/filament-specification/FR-715
    type: implements
  - target: ix://agent-ix/filament-specification/FR-301
    type: implements
  - target: ix://agent-ix/filament-specification/FR-336
    type: references
  - target: ix://agent-ix/filament-spec-language/FR-1047
    type: references
---
# FR-862: Read a replay request file and replay it

## Description

`fsl_command::command::run` SHALL read a `native-replay/1` request file and
replay it through `fsl_replay::replay` (FR-098), as it reads a
`native-monitor/1` file and runs its record stream (FR-644). The driver's
`fsl replay <request-file> [--format]` verb (FSpec FR-301) calls this entry;
argument parsing and stream writes stay in the driver (ADR-011), and the
request reader, its refusals and the result are the language's.

### Decision: one request encoding, read by `command::run`

The replay request already has one JSON encoding of every
`ReplayRequestWire` field: FSpec FR-336 "Replay request file", which the
conformance corpus uses (FR-350). The product request file is a `native-replay/1` file `{format, request}`
whose `request` carries that same mapping (FSpec FR-715, FR-336), not an
FSpec FR-323 envelope, so a corpus vector's
request and a user's request are read by one reader, and no second encoding
of the replay request is defined. `command::run` dispatches on the
envelope's `format`, so every request file kind is read by one entry, as
`native-monitor/1` already is.

A replay request carries no `clocks` member: the replay recompile reads the
clock configurations from the proving package (FR-640), so a replay always
runs under the configuration the proof ran under (FSpec FR-715).

## Inputs

A request file `{"format": "native-replay/1", "request": R}`, where `R` is a
closed object whose members are exactly FSpec FR-336's "Replay request file"
top-level members (`profile_selections`, `package`, `dependencies`,
`replay_target`, `source`, `obligation_identity`, `backend`,
`state_environment`, `accounting_limits`, `stage_limits`,
`supplied_limits`, `object_environment`, `declared_domains`,
`byte_provision`), each with that mapping's value. Each `byte_provision` row's
`bytes_path` is resolved against the request file's directory, under the
file-count and byte ceilings `command::run` applies to a `native-run/1`
request's files (`RunLimits`).

## Outputs

The outcome document for operation `replay`, holding FR-072's typed replay
result. When a successfully encoded FR-323 row belongs to an `Input` arm
settled `reproduced-without-witness`, its outer category is `success` and the
row retains its FR-323 category. Both `OutcomeDocument::from_replay` and
`OutcomeDocument::from_replay_with_row` produce this outcome. The exit code is
FR-285's for the outcome document's category.

## Behavior

- `command::run` SHALL read a request whose `format` is `native-replay/1`
  as a replay request, decode `R` into `ReplayRequestWire` by FSpec FR-336's
  mapping, construct the request by FR-071 and replay it by FR-098.
- The reader SHALL refuse at stage `request`, `invalid-request`, naming the
  member, before any replay: a `clocks` member of `R` (FR-640: replay reads
  its clocks from the proving package), any other member outside the list
  above, and missing members the mapping requires, which are listed at once
  as [FR-1047](FR-1047-name-every-request-defect-and-return-a-request-example.md)
  states, in the order of the list above. A `byte_provision` file that is missing or exceeds the ceilings is
  refused at stage `request` naming its `bytes_path`.
- A request that decodes but that FR-071 refuses at construction SHALL be
  reported with FR-071's code and cause at stage `request`; a request that
  FR-098 refuses is reported with FR-098's refusal, and a replay that runs
  is reported with FR-072's result. None of them is reported as a format
  error.
- For a function-target `Witness` or `Input`, the command SHALL select the
  invocation document and pre-snapshot document from loaded `byte_provision`
  rows by the request's independent invocation and observation identities,
  pass those documents to FR-071, and retain each row as byte provision. The
  command SHALL NOT infer either identity from the source, package, object
  environment or function target. A missing selected row leaves that document absent for
  FR-071's typed `SourceUnavailable` refusal. Other source or target kinds
  receive no source documents.
- The analyze reader does not read a `native-replay/1` file; it is refused as
  FR-1047 refuses a format an entry does not read.
- If a row of the replay's FSpec FR-323 `results` document cannot be
  serialized, the replay verb SHALL report FR-301 internal-failure, exit 30,
  from S8's output step: the outcome document carries one diagnostic with
  code `output-failure` naming the row's zero-based position, `last_stage`
  `null` because no stage refused, and no `results` document, partial or
  whole, is written, so a caller never reads a results document missing a
  row.

### Bounded public corpus leaves

The existing `fsl_command::replay_request` owner SHALL expose these documented
entries for consumers of lexical corpus witness and domain leaves:

```rust
pub fn read_corpus_witness_value(
    raw: &[u8], pointer: &str, proved_graph: &WireGraph,
    limits: ReplayLimits, cancel: &Cancel,
) -> Result<WitnessValue, ReplayLeafReadError>;
pub fn read_corpus_declared_domain(
    raw: &[u8], pointer: &str, proved_graph: &WireGraph,
    limits: ReplayLimits, cancel: &Cancel,
) -> Result<DeclaredDomain, ReplayLeafReadError>;
```

The caller SHALL supply the actual lexical leaf bytes and the original
request's proved graph; these readers SHALL NOT substitute request values for
expected-value leaves. Each reader SHALL check raw bytes against
`limits.input_bytes` and poll the supplied `Cancel` before the existing
duplicate-free JSON reader and original corpus mapping. The existing
`witness`/`witness_json`/`witness_leaf` and `declared_domain` traversals SHALL
poll that same token through tasks and rows.

Witness conversion SHALL preserve all original scalar, exact, reference,
quantity, optional, record-slot, tuple, union and collection forms, original
graph lookup and tuple/union declaration-before-child refusal order. Record
declarations and quantity units SHALL retain their existing resolution at
`Finish`, after their children. For complex forms,
the native converted bytes SHALL be bounded by the passed replay byte ceiling
before native witness admission; native read/write SHALL use that ceiling
rather than `u64::MAX`. Native canonical collection checks SHALL remain
authoritative. Runtime `type`/declaration-text wire SHALL NOT replace corpus
`kind`/structural-node mapping. Domain conversion SHALL preserve ordered
node/population keys, nested paths, domain kinds and the original finite-bound
constructors.

`ReplayLeafReadError` SHALL retain the exact caller pointer and one original
typed payload: `RequestDefect`, `BoundExceeded` naming `replay.input_bytes`,
or `CancelCause`. The original task traversal SHALL carry a nested JSON path
through `Read`, `Parsed` and `Finish` to each defect construction, extending
member/index paths with JSON Pointer escaping. The outer error SHALL retain the
exact caller pointer while its `RequestDefect` names the failing nested
position. For caller pointer `/assignments/2/value`, a valid tuple declaration
and valid first component followed by a second component with unknown `kind`
SHALL produce inner pointer `/assignments/2/value/components/1`. A tuple/union
with both a bad declaration and a malformed child SHALL report the declaration
lookup defect at its `/declaration` pointer before inspecting the child. The
readers SHALL return no partial native value and
perform no message parsing, default-fault substitution, request accounting
replacement or new budget-family admission.

## Acceptance Criteria

| ID | Criteria | Verification |
|----|----------|--------------|
| FR-862-AC-1 | Through `command::run`, a `native-replay/1` request whose `R` is a complete FSpec FR-336 replay request with an added member `clocks` refuses at stage `request`, `invalid-request`, exit 20, naming `clocks`, with no result on stdout; the same request with an added member `extra` refuses naming `extra`; a `native-replay/1` request with an empty `R` refuses with `details.missing` holding the pointers of all fourteen members from `/request/profile_selections` to `/request/byte_provision` in the order of the list above (FR-1047). None is refused as an unknown request format. | Test (TC-2443) |
| FR-862-AC-2 | Through `command::run`, the `native-replay/1` request carrying FR-640-AC-11's replay of the function `entry` (its package with `test/plant` as its one `dependencies` entry and its sources in `byte_provision` files) settles `reproduced-without-witness` with the value the in-process `fsl_replay::replay` gives, exit 0; the same request with the package's `lib-ms` `dependency_clock_selections` entry removed refuses `missing-clock-selection` as FR-640-AC-11 states. | Test (TC-2443) |
| FR-862-AC-3 | A replay whose results row at position 0 fails to encode writes an outcome document with `category` `internal-failure`, exit 30, `last_stage` `null` and one `output-failure` diagnostic naming position 0, and writes no `results` document. | Test (TC-2443) |
| FR-862-AC-4 | Through `command` on a 2 MiB stack, a `native-replay/1` request carrying all fourteen members, one of which holds an array nested 1,000, 16,000 or 100,000 levels at a position the mapping reads or copies, refuses at stage `request`, `invalid-request`, exit 20, naming that position, and a request whose only member is an unknown one holding such an array refuses listing all fourteen members as missing; neither overflows the stack (ADR-030 D-1). | Test (TC-2443) |
| FR-862-AC-5 | Through `command::run`, TC-3242's replay request carrying the checked package with the left-associated 10,000-term sum settles `reproduced-without-witness` to the same value as in-process `fsl_replay::replay`, exit 0. If the encoded replay envelope exceeds `replay.input_bytes`, the reader returns `StageFailure::Limit` with `stage_limit_exceeded` naming `replay.input_bytes`; this is distinct from FR-862-AC-4's nested-member `invalid-request`. | Test (TC-3242) |
| FR-862-AC-6 | Through `command::run`, TC-3242's replay request carrying the checked package with exactly 1,000 enum declarations settles `reproduced-without-witness` to the same value as in-process `fsl_replay::replay`, exit 0; an envelope exceeding `replay.input_bytes` returns `StageFailure::Limit`/`stage_limit_exceeded` naming `replay.input_bytes`. | Test (TC-3242) |
| FR-862-AC-7 | Through `command::run`, TC-3242's replay request carrying the checked inheritance package and the checked operation-redefinition package settles each `reproduced-without-witness` to the same value as in-process `fsl_replay::replay`, exit 0. An envelope over `replay.input_bytes` returns its reader's `StageFailure::Limit`/`stage_limit_exceeded` result, not FR-862-AC-4's structural invalid-request. | Test (TC-3242) |
| FR-862-AC-8 | Through `command::run`, TC-3242's replay request carrying the 100,000-value checked collection settles `reproduced-without-witness` to the same value as in-process `fsl_replay::replay`, exit 0; an envelope exceeding `replay.input_bytes` returns `StageFailure::Limit`/`stage_limit_exceeded` naming `replay.input_bytes`. Canonical identity-key byte limits remain governed by `identity.input_bytes` only when an identity is encoded (FR-259-AC-6/7). | Test (TC-3242) |
| FR-862-AC-9 | Through `command::run`, each `byte_provision` row is read under the existing file and byte ceilings and retained as a source entry. For a function-target `Witness` or `Input` replay, the request's `invocation` and `source.invocation` references must match on all four labels. The command also supplies the rows selected by `source.invocation` and `observation` as FR-071 documents. The invocation document's `identity` object contains exactly the `authority` and `identity` of `source.invocation`. Its `pre` names the selected observation. A missing top-level `observation` member is refused by this request reader as `invalid-request` at `/observation`. With a valid observation selection, the command preserves FR-071-AC-33's refusals at `/replay/observation` before recompilation or evaluation. A missing selected document gives `invalid_runtime_input` with `SourceUnavailable`, a malformed document gives `invalid_runtime_input` with `Invalid`, and different bytes for the same selected key give `identity_content_conflict`. All three carry the cause `invalid-value`. Non-function and `ClaimFree` requests receive no source documents. | Test (TC-2443) |
| FR-862-AC-10 | Each public raw leaf reader accepts the exact raw byte ceiling and refuses one byte below with its original `BoundExceeded` naming `replay.input_bytes` and exact caller pointer, before duplicate-free parsing or conversion. A pre-cancelled token returns its original cause and no value. | Test |
| FR-862-AC-11 | A complex corpus witness whose converted native encoding fits exactly is admitted; one byte below its converted encoding size refuses with the original replay byte-bound payload, even when raw bytes fit. Native conversion/read/write use the passed ceiling. | Test |
| FR-862-AC-12 | Cancellation deterministically triggered during nested witness tasks or domain rows returns the same token's original cause and exact caller pointer, with no partial witness or domain. | Test |
| FR-862-AC-13 | At caller pointer `/assignments/2/value`, a tuple with valid declaration and valid first component but unknown `kind` in component 1 returns outer pointer `/assignments/2/value` and inner `RequestDefect.pointer()` `/assignments/2/value/components/1`. The original task traversal carries escaped member/index paths to defect construction. A tuple or union with both an invalid declaration reference and malformed child reports the declaration lookup defect first at the owning value's `/declaration` pointer. Record declarations and quantity units still resolve at Finish after children. Duplicate JSON members retain the original reader defect. | Test |
| FR-862-AC-14 | The public witness reader preserves scalar/exact/reference, quantity/optional, record-slot, tuple, union and collection representations from lexical corpus bytes against the supplied proved graph; noncanonical collections retain native admission refusals. Runtime value-wire spelling is not accepted as a replacement corpus mapping. | Test |
| FR-862-AC-15 | The public domain reader preserves complete ordered node/population keys and nested paths and uses the original domain-kind and finite-bound constructors, including their malformed-key and invalid-bound refusals. Outside-crate callers can use both documented leaves and distinguish original defect, byte-bound and cancellation payloads. | Test |
| FR-862-AC-16 | Through `command::run`, replay the declaration occurrence of a supplied Boolean function `entry` whose body is `false`, using self-consistent supplied invocation and pre-state documents. This typed `Input` fixture has value `false`, settles `reproduced-without-witness` and has a successfully encoded FR-323 results row with category `violation`. `OutcomeDocument::from_replay` and `OutcomeDocument::from_replay_with_row` each produce an outcome document with category `success` and FR-285 exit 0. The command's `results[0]` and the outcome document's JSON results row are the same FR-323 row. `render_outcome` with `RenderForm::Text` writes header `replay: success (exit 0) at stage replay` and line `result 0: input reproduced-without-witness` (FR-865-AC-6). Controls cover all six `ReplayResult` arms (`Witness`, `Input`, `ObservedTemporal`, `ModelGraph`, `ProtocolAnalysis` and `Hybrid`) and the other settlements. Only this settlement overrides the arm category. All other settlements use their arm category and FR-285 exit, including a `Witness` violation at exit 10. Request refusals and FR-862-AC-3's result-row encoding failure retain their specified refusal and internal-failure outcomes. | Test (TC-2443) |

## Dependencies

- [FR-071](FR-071-implement-typed-replay-request.md),
  [FR-072](FR-072-implement-typed-replay-result.md),
  [FR-098](FR-098-execute-a-replay-request.md): the request, the result and
  the replay.
- [FR-640](FR-640-select-clock-configurations-in-compile-and-run-requests.md):
  replay reads its clocks from the package.
- [FR-644](FR-644-stream-observations-through-the-monitor-command.md): the
  `native-monitor/1` dispatch this follows.
- FSpec FR-715 (no clock configuration on a replay request), FR-301 (the
  `replay` verb), FR-336 (the replay request encoding).
