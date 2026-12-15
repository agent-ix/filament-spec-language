---
id: FR-001
title: "Read bounded immutable native source"
type: FR
relationships:
  - target: "ix://agent-ix/filament-spec-language/US-001"
    type: traces_to
  - target: "ix://agent-ix/filament-spec-language/US-005"
    type: traces_to
  - target: "ix://agent-ix/filament-spec-language/ADR-013"
    type: depends_on
---
# FR-001: Read bounded immutable native source

## Description

When source is admitted, the compiler shall retain its exact bytes and the
source reference that names them.

`SourceIdentity` carries only authority and identity, as AC-6, AC-7,
AC-8, AC-10 and AC-11 state. These source labels are distinct from an
authoring document's opaque revision token. The authoring owner issues a
fresh token for each immutable source snapshot and compares that token at
receipt and application; it never adds a revision or content digest to the
source labels. Low-level edits still validate the exact source predecessor.

## Inputs

The source's authority and identity, a path, UTF-8 bytes and caller
ceilings.

## Outputs

Immutable source with its source reference and indexed
locations, or a diagnostic.

## Behavior

The input ceiling is the caller's, used as given; it defaults to 1 MiB and may be set above or below that. Invalid UTF-8, BOM and NUL refuse. Byte spans remain original and half open; line/scalar-column coordinates are derived without changing source text.

### The caller names the source it hands FSL

This section governs every source admission, on the spine and in the
native-v1 lane alike. Both admit source through the one F type
`fsl_foundation::SourceIdentity` and the one F `Source`, which ADR-011 names
as S0's input; the native-v1 parser reads through them and through the
spine's lexer (ADR-013 §6 Spans row).

A source FSL reads itself is named by the caller, never by FSL. The caller
supplies two labels with the bytes: the **authority** that issues the
source's identity, and the **identity** within that authority. The source's
identity is that document identity (authority and identity). FSL does not default either label and does not derive one
from the path, the bytes or the other label: a path is a locator, not an
identity (FSpec FR-004).

A label is blank when it is empty or consists only of Unicode `White_Space`
scalars. Admission checks the labels first, in the order `authority`,
`identity`:

- When a label is blank, the source shall refuse with
  `invalid_source_identity`, cause `blank-label`, and field `label` naming
  the first blank label in that order, spelled exactly `authority` or
  `identity`.
- When every label is non-blank and the path is empty, the source shall
  refuse with `invalid_source_identity`, cause `empty-path`, and no field.

These are the two causes `filament.native.diagnostics/v1`
(FSpec STD-110) closes `invalid_source_identity` to. Neither names a source
region.

### Edit and binding refusals are not source-identity refusals

An incremental edit that changes the authority or identity of a source
already admitted (`EditPredecessor`) SHALL refuse with
`invalid_source_map`, the retained host code for an invalid correspondence,
source binding or queried range, and keep its host cause. It SHALL name no
region: byte 0 cannot stand in for a location (the catalog's common
structured context). It never uses `invalid_source_identity`, whose causes
are the two above.
(FSL team-lead ruling, 2026-09-26, on the review of PR #487.)

### Where an S0 refusal is located

An S0 refusal names its position by a `SourceRegion` when one exists, and by
no region otherwise (`filament.native.diagnostics/v1` common structured
context: "Unavailable context is explicitly unavailable; byte zero, an empty
path or a name-search match cannot masquerade as a located failure"):

- Invalid UTF-8, a BOM and NUL refuse at a region under a `RawSourceRef`
  minted for the refusal: the two labels. Only these refusals
  mint a reference for bytes that were not admitted. Invalid UTF-8 is the
  empty region at the end of the longest valid prefix; a BOM is the region
  of its three bytes at 0; NUL is the one-byte region of the first NUL.
- A blank label or an empty path and input beyond the byte ceiling refuse
  with no region. The first has
  no complete, non-blank label set to name the source by, and an empty path
  names no location. The second is
  refused without reading the offered bytes.

This changes current behaviour, which places the unnamed-source and byte-budget
refusals at byte 0. The native-v1 `Diagnostic` hosted in
F requires a span. For a refusal with no region it keeps rendering byte 0.
That is retained lane-private debt (ADR-013 §6), recorded here so no
implementer mistakes it for this requirement's behaviour; this requirement
neither fixes nor extends it.

### Public complete-diagnostic projection of a source refusal

When a caller supplies a `fsl_foundation::SourceReadRefusal`, CST shall
project it through the public function
`fsl_cst::diagnostic::source_refusal(refusal: SourceReadRefusal, byte_limit: usize) -> Box<CompleteDiagnostic>`.
This consumes the existing owned refusal without requiring offered bytes,
an admitted `Source`, a parser or filesystem access. A caller can therefore
use `SourceIdentity::first_blank_label` and the public refusal fields to
report the first blank label before reading a file, using the existing
predicate and `SourceReadCause`; this introduces no second label validator.

The projection shall retain `error.source`, `error.path`, `error.region` and
`error.message` exactly, set phase to `Source`, and leave related regions
empty. In particular, `None` remains `None`, never a region at byte zero.
The path remains a locator; the projection does not derive source identity
from it or mint a source reference.

The projection shall use the existing `read_source` mapping:

| SourceReadCause | CompleteCode | CompleteCause |
| --- | --- | --- |
| `BlankLabel { label }` | `InvalidSourceIdentity` | `Host(BlankLabel { label })` |
| `EmptyPath` | `InvalidSourceIdentity` | `Host(EmptyPath)` |
| `ReferenceInvariant` | `RuntimeInvariant` | `EstablishedInvariantBroken` |
| `ByteBudget` | `StageLimitExceeded` | `StageLimit(InputBytes)` |
| `InvalidUtf8` | `InvalidUtf8` | `Host(InvalidUtf8)` |
| `Bom` or `Nul` | `InvalidSyntax` | `InvalidToken` |

For `ByteBudget`, the projection shall carry
`SyntaxLimit::SourceBytes { bound: byte_limit }`, using the ceiling supplied
for the refused read. For every other cause it shall carry no syntax limit.
`read_source` shall use this same projection for its typed source refusals,
rather than maintaining a second conversion. The retained identity cause's
`identity_fields()` shall continue to expose `blank-label` with the exact
label, or `empty-path` without a label.

This is a CST library projection, not an extension to diagnostic wire
members or a replacement for native-v1's retained span requirement above.

### Borrowed native-diagnostic projection of the same refusal

When a caller needs both the retained native diagnostic and the complete
diagnostic above, Foundation shall expose its existing conversion as
`fsl_foundation::diagnostic::source_refusal(refusal: &SourceReadRefusal, bytes: &[u8], byte_limit: usize) -> Box<Diagnostic>`.
The projection borrows the existing typed refusal and offered bytes. It
shall neither admit a source nor repeat label, encoding or byte-budget
validation. The caller can project the native diagnostic, then pass the
same owned refusal to CST without constructing a second refusal or a
dummy source.

The native projection shall retain the source identity, path and message,
set phase `Source`, and use the existing native code mapping: blank-label
and empty-path to `InvalidSourceIdentity`, reference-invariant to
`RuntimeInvariant`, byte-budget to `StageLimitExceeded`, invalid UTF-8 to
`InvalidUtf8`, and BOM or NUL to `InvalidSyntax`. Its `identity_cause()`
shall retain the exact blank label or empty-path cause and shall be absent
for the other causes. Only byte-budget carries
`SyntaxLimit::SourceBytes { bound: byte_limit }`.

The native span shall render the refusal's original region over the
offered bytes with the existing offered-byte coordinate renderer. If
there is no region or it cannot be rendered, the native span retains the
existing zero-width origin fallback: byte 0, line 1, column 1. This
fallback belongs only to the retained native diagnostic; the borrowed
refusal's region is unchanged and CST still preserves `None` as `None`.
`Source::read` shall use this same borrowed projection for its typed
refusals, with no second conversion.

### Line and column are derived when rendered

A `SourceRegion` holds bytes only. A renderer derives the one-based line and
Unicode scalar column of each end from the admitted source bytes the
region's `RawSourceRef` names, as FR-010's "original byte and scalar
coordinates" require. No region stores them. A refusal region over offered
bytes that were not admitted (invalid UTF-8, BOM, NUL) renders over the
longest valid UTF-8 prefix of those bytes, which contains the region.

### Admission mints the source reference

On admission the source shall carry its `RawSourceRef` (ADR-013 O-07,
FSpec FR-322): the two labels exactly as supplied.
The source reference
is the one value every later stage names this source by:

- A region in this source is a `SourceRegion` under this `RawSourceRef`
  (ADR-013 O-12).
- The checked package's `sources` list this `RawSourceRef` (FSpec FR-322).
- A declaration of this source is owned by
  `SourceOwner{authority, identity}`, taken from this `RawSourceRef`
  ([FR-091](FR-091-produce-value-forms-and-assemble-package-declarations.md),
  [FR-092](FR-092-key-type-parameter-and-declared-nodes.md)).

A declaration's node key does not depend on the source content: two contents of one
source keep the keys of their unchanged declarations
(FSpec `proposals/checked-package-v2/README.md`). A different authority or
identity gives every source-owned declaration a different key.

### Who supplies the labels

- The command line supplies them as operands of `parse` and `format`
  ([FR-010](FR-010-report-native-outcomes.md)). `parse` reads native-v1
  source and `format` complete-V1 source, under the same two-label grammar.
- A native-v1 request supplies them in each source's wire identity: the
  run and compile requests
  ([FR-026](FR-026-run-standalone-native-workflow.md),
  [FR-027](FR-027-export-compiled-native-package.md)), which share one
  identity definition.
- A library caller supplies them in the source identity it passes to the
  source reader and to S1's `parse`.
- A supplied library's source carries its own two labels in the
  dependency input (FR-099, ADR-015 D-1): the library caller sets them, the
  native-compile/1 `libraries` member carries them in each library's source
  selection, and the replay executor takes them from the dependency entry's
  source reference, exactly as it does for the proved source below. Those
  labels give the library's declarations their `SourceOwner`; the library
  package is identified by its package name, which the labels do not enter.
- The replay executor recompiles each source under the `RawSourceRef` the
  replay request's package reference names (FSpec FR-323 `package`, ADR-013
  O-26). It passes that reference's two labels as the source identity, the
  reference's identity as the path, and the provided bytes as the source. A
  reference whose label is only whitespace, which FSpec's `Nonempty` admits,
  refuses the replay with `invalid_source_identity`/`blank-label`, naming
  that label, at S1, before any form is built. The recompiled package therefore names each source
  exactly as the proving run did, which keeps its declaration keys and its
  `SourceOwner`s; the package keeps its package name (US-005). The executor is ADR-013 TK-01, `fsl_replay::replay`
  ([FR-098](FR-098-execute-a-replay-request.md)), and this is the
  replay module's recompilation path, the S8 row of ADR-011 §2. TC-444
  checks the whitespace-only label.

### Code still carrying four labels

The text of this requirement and of every requirement that names a source or
document identity is two labels. The code lags it, and the following is an
explicit follow-up that carries no behavior change beyond dropping the two
labels:

- `fsl_foundation::SourceIdentity` and `SourceLabel` carry four labels
  (authority, identity, revision namespace, revision) and `SourceIdentity::new`
  takes four; they become the two-label identity of this requirement, and every
  caller that passes a revision label stops passing it.
- `fsl-replay`'s `object_environment` reader (`LABELS`) and invocation
  `DocumentRef` carry four labels; they become the closed two-member
  `{authority, identity}` of FR-071's `object_environment` and FR-106's
  `invocation` (FSpec FR-336-AC-10).
- `fsl-replay`'s `DefinitionSourceRef` and `SourceRefWire` carry four labels;
  FR-071 "Source integrity" gives the replacement.

### Runtime artifacts are not sources

A snapshot or an invocation is not a source read under this requirement.
[FR-106](FR-106-admit-snapshots-and-invocations.md) admits it; its caller
names it with the same two labels (FSpec FR-004).

## Acceptance Criteria

| ID | Criteria | Verification |
| --- | --- | --- |
| FR-001-AC-1 | Admitting bytes `b` as authority `agent-ix`, identity `specs/a.quire` gives a `RawSourceRef` containing exactly those two labels; admitting different bytes `b'` under the same labels gives an equal reference. | Test (TC-424) |
| FR-001-AC-2 | **RETIRED (verified intake removed).** There is no verified intake and no content-mismatch refusal. | Test (TC-011), retired |
| FR-001-AC-3 | Invalid UTF-8 receives a source diagnostic. | Test (TC-011) |
| FR-001-AC-4 | Input beyond the selected byte ceiling receives `stage_limit_exceeded` (FR-255) naming that ceiling and its setting `s1.input_bytes`, whether the ceiling is below or above the 1 MiB default. | Test (TC-011) |
| FR-001-AC-5 | Source admitted with authority `agent-ix`, identity `specs/a.quire` and bytes `b` carries a `RawSourceRef` whose authority and identity read exactly those labels, and no other member. Admitting bytes `b'` under the same labels gives an equal `RawSourceRef`. | Test (TC-424) |
| FR-001-AC-6 | Admission refuses with `invalid_source_identity`, cause `blank-label`, and admits nothing, when exactly one of the authority or identity is empty, again when it is a single space, and again when it is U+3000 IDEOGRAPHIC SPACE; field `label` is `authority` or `identity` respectively. A label that is U+200B ZERO WIDTH SPACE, which is not `White_Space`, is not blank. | Test (TC-424) |
| FR-001-AC-11 | With both the identity and the authority blank, admission refuses `invalid_source_identity`/`blank-label` with `label` `authority`. With the identity blank and the path empty, it refuses `blank-label` with `label` `identity`, not `empty-path`. With both labels non-blank and the path empty, it refuses `invalid_source_identity`/`empty-path` with no field. | Test (TC-424) |
| FR-001-AC-12 | A low-level incremental edit whose expected source identity differs refuses with `invalid_source_map`/`EditPredecessor`. An authoring edit presenting its current issued revision with different source labels refuses with `invalid_source_map`/`RequestRevision`. Both name no region, and neither refuses with `invalid_source_identity`. An authoring answer or edit for an older issued revision returns typed `Stale`, retains its full requested source/revision/profile binding and the current revision, and exposes no applicable payload. | Test (TC-424) |
| FR-001-AC-7 | Package declarations holding one record `Point` with field `x: Int[0, 9]`, checked under the source reference of bytes `b` admitted as authority `a`, identity `u`, under the reference of bytes `b'` admitted as `a`, `u`, under the reference of `b` admitted as authority `c`, identity `u`, and under the reference of `b` admitted as authority `a`, identity `v`, give `Point` the same node key `{package, path: ["Point"], ordinal: 0}` each time: the source reference is no part of a node key. | Test (TC-424) |
| FR-001-AC-8 | Bytes `a\xffb` admitted as (`a`, `u`) refuse with the region `[1, 1)` under the `RawSourceRef` (`a`, `u`), and bytes `ab\0c` with the region `[2, 3)` under it. | Test (TC-424) |
| FR-001-AC-10 | Admission with an empty identity, and admission of five bytes under a four-byte ceiling each refuse with no region, not a region at byte 0. | Test (TC-424) |
| FR-001-AC-9 | A renderer given the region `[4, 7)` of admitted source `ab\ncdéf` reports start line 2, column 2 and end line 2, column 4, derived from the admitted bytes; the region itself holds only its `RawSourceRef`, 4 and 7. | Test (TC-424) |
| FR-001-AC-13 | A caller outside CST constructs a typed blank-label refusal using `first_blank_label` and the existing public refusal fields, then calls `source_refusal` without bytes or an admitted source. For empty, space-only and U+3000 labels, including both labels blank, the projected identity cause retains the first blank label in authority-then-identity order; U+200B is not blank. An empty-path refusal retains `empty-path` with no label. | Test |
| FR-001-AC-14 | For every `SourceReadCause`, public projection gives the code and complete cause in the mapping above, retains source identity, path, message and optional region exactly, sets phase `Source` and has no related regions. Cases with no region retain `None`; located UTF-8, BOM and NUL cases retain their original reference and endpoints. | Test |
| FR-001-AC-15 | Projecting `ByteBudget` under ceilings below and above 1 MiB retains exactly the supplied bound as `SyntaxLimit::SourceBytes`; projecting every other cause under either ceiling has no syntax limit. Source refusals returned through `read_source` have the same projected fields as direct public projection of the corresponding `Source::read_typed` refusal with the same ceiling. | Test |
| FR-001-AC-16 | A caller outside Foundation borrows each `SourceReadCause` refusal through the public native projection, then consumes that same refusal through CST's projection. The native code, phase, offered identity, path, message and identity cause match the native mapping above; only byte-budget carries precisely the supplied ceiling, below or above 1 MiB. Located invalid-UTF-8, BOM and NUL cases retain their offered-byte coordinates; an absent or unrenderable region uses the unchanged native origin fallback while the original typed region and CST projection remain unchanged. For every refusal reachable through `Source::read_typed`, direct borrowed native projection and `Source::read` agree on every native diagnostic field. | Test |

The cause and `label` reach the native `Diagnostic`,
the `parse`/`format` refusal line, the native-run output, the
native-state-input construction error and the replay recompile refusal, each
tested for `blank-label` with its label. `empty-path` is tested at the reader
and the native `Diagnostic`; the other outputs cannot reach it: `parse` and
`format` and the run request open the file before any source is admitted (an
empty file operand is a file error), a native-state-input artifact has no
path, and the replay path is the reference's identity, which a non-blank
label set makes non-empty. `EditPredecessor`
refuses with `invalid_source_map` and no region
(`fsl-cst/src/diagnostic.rs` `HostCause::code`, `error_without_region`).

## Dependencies

- [US-001](../usecase/US-001-author-native-source.md) supplies the user need.
- [US-005](../usecase/US-005-trust-checked-identity-across-packaging.md):
  the same identity and source location on both sides of the checked-package
  boundary, which the replay executor's recompilation needs.
- ADR-013 O-07 and O-12: `RawSourceRef` and `SourceRegion`. §7 slice S-4b
  builds this requirement's source reference.
- FSpec FR-004: a path or display label is a locator. FSpec FR-322
  `RawSourceRef`, `SourceOwner` and `PackageLock.sources`.
- FSpec STD-150 defines `RawSourceRef` with an extra content member; this requirement's
  `RawSourceRef` is the authority and the identity only (FSpec must follow before the wire matches).
- `filament.native.diagnostics/v1` (FSpec STD-110,
  `proposals/filament-v1/definitions/native-diagnostics.md`, cited by
  reference): the `invalid_source_identity` row, its causes `blank-label`
  and `empty-path`, and the `label` payload spelling; FSpec FR-272-AC-12.
- [Detailed contract or implementation evidence](../../fsl-foundation/src/source.rs) supplies the scoped context.
