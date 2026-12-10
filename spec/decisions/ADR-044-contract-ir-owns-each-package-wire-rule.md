---
id: ADR-044
title: "Contract IR owns each package wire rule; FSL produces and consumes it"
type: ADR
relationships:
  - target: ix://agent-ix/filament-spec-language/ADR-011
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/ADR-013
    type: depends_on
---
# ADR-044: Contract IR owns each package wire rule; FSL produces and consumes it

## Status

Accepted, 2026-12-08. Applies to the `filament.checked-package/v2` wire
between FSL, Contract IR (`filament-contract-model`) and FSpec. Works with
ADR-043, which splits `fsl-package` into reader and writer crates.

## Context

Measured on `main` of each repository: FSL `b60f2eba5c`, Contract IR
`15dd4b2d`, FSpec `87233b73d`. Reference counts come from text search over
production code, not from compilation, so they are estimates.

A package wire rule (a node shape, a spelling, a walk order, a derived row, a
refusal) is written today in up to four places:

1. FSpec prose and vectors: FR-322 is 7,833 lines; 99 vector files sit under
   `proposals/checked-package-v2/`, published through
   `filament_specification::published_file`. FSL reads them in 87 files and
   Contract IR in 15.
2. Contract IR's strict reader: `checked_package/` has 159 files. Its
   `v2/vocabulary.rs` (947 lines) writes each closed spelling once, in a
   `closed_vocabulary!` row with `as_wire` and `from_wire`; the encoder that
   writes canonical bytes is Contract IR's too
   (`encode_checked_package_v2`, called by FSL's emitter).
3. FSL's emitter (`fsl-package/src/emit.rs` and `emit/`, 27,000 production
   lines). It spells some node tags through Contract IR's `as_wire` (19 sites)
   and some as string literals (for example `"claim".into()`).
4. FSL's readers. `fsl-package/src/wire_form.rs` (232 lines) repeats 36
   node-tag and form spellings that Contract IR's vocabulary already decodes,
   and the readers classify nodes by those strings: about 190 production
   references in `fsl-package` outside the emitter (`reader_protocol_projection`
   62, `checked_v2` 32, `protocol_view` 16, `bare_term` 13 and others), plus 5 in
   `fsl-replay`, 2 in `fsl-eval` and 8 in `fsl-command` that read
   `node_tag` or `semantic_form` directly.

The copies have already drifted. FR-322-AC-659 (FSpec, 2026-12-01) adds
`map_value` nodes and says body walks visit their entries. Contract IR's
`is_walk_node` (`v2/body_locations.rs:86`) includes `ValueForm::MapValue`;
FSL's `is_walk_node` (`fsl-package/src/emit/body_locations.rs:46`), which the
emitter and `reader_protocol_projection.rs:4033` both call, does not. FSL's
emitter writes no `map_value` node today, so the difference is latent, but
FSL's reader already projects `map_value` nodes
(`reader_protocol_projection.rs:3904`) while classifying them as not walked.
This was found by reading; no test was run.

In the 14 days to 2026-11-22 FSL moved its Contract IR pin 26 times and its
FSpec pin 19 times (11-22 audit, section 4.2).

FSL's emitter is a producer and Contract IR's strict reader is the checker that
admits its bytes. FSL's own readers are consumers of admitted packages; they
do not decide admission.

## Decision

### The owner

Contract IR's `filament-contract-model` is the one code owner of every
`filament.checked-package/v2` wire rule. FSpec is the normative text and the
vectors that test the owner; it holds no code that decides a rule. FSL holds a
producer and consumers of the rule, and no reader copy of it.

### Three kinds of rule, three ways to get it

| Kind | Examples | Who writes it | How FSL gets it |
| --- | --- | --- | --- |
| Vocabulary | node tags and forms, selection roles, occurrence roles, limit kinds, refusal codes | Contract IR only, once, in `closed_vocabulary!` | Shared types. The emitter writes `CheckedNodeKind::as_wire()`; the readers match `CheckedPackageV2::node_kind()` exhaustively. FSL writes no wire spelling |
| Derived row | body walk and `body_locations`, dependency sets, structural paths, ordinals, identities | Contract IR's reader checks it; FSL's emitter computes it | The emitter keeps its own producer implementation, held to FSpec's vectors. FSL's readers never recompute it: they call a public Contract IR accessor (for example `CheckedPackageV2::is_body_walk_node`) |
| Meaning | what a node means to FSL evaluation: protocol projections, bare views, evaluator terms | FSL readers | Not a wire rule; FSL owns it |

The derived-row split keeps the producer and the checker independent
(ADR-026 CF-6, ADR-028 CE-7, FR-1051): Contract IR's reader admits each
emission, so a shared implementation would make that admission check nothing.
FSL's readers are not checkers, so they take Contract IR's result rather than
keep a third copy.

### What FSL's readers keep

- FSL meaning over admitted nodes (`reader_protocol_projection`, `bare*`,
  `checked_views`, `protocol_view`, `analysis_view`).
- One mapping from Contract IR refusal codes to FSL diagnostic codes
  (`checked_package_refusal_code`, `checked_v2.rs:791`) and one mapping from
  Contract IR limit kinds to FSL settings (`limit_setting`, `:853`). These
  translate to FSL's vocabulary and are FSL's to own.
- Nothing that compares a wire string or re-derives a row Contract IR admits.
  `wire_form.rs` is deleted; `role_spelling` and `occurrence_role`
  (`checked_v2.rs:478`, `:500`) are replaced by `as_wire` and `from_wire` on
  Contract IR's `CheckedOccurrenceRole`, which Contract IR adds (today the
  role is decoded only by serde).

### Behaviour change

Switching FSL's readers to Contract IR's walk test changes reader output: a
`map_value` node becomes a walk node (`body_walk_node` is true for it in
`reader_protocol_projection`), as FR-322-AC-659 requires. The pull request
that switches the readers tests the reader's walk adapter with the admitted
`map_value` kind and tags the assertion `FSpec-FR-322-AC-659`; it names the
change as following that criterion. The emitter's output does not change,
because it writes no `map_value`.

No admitted FSpec vector package carries a `map_value` (at the pinned revision
only the `checked-package-v2` schema names the form), and FSL's emitter writes
none. Therefore this change cannot yet exercise a complete package read with
that node. The reader-side test supplies `CheckedNodeKind::Value(MapValue)` to
the same `reader_body_walk_node` adapter used while reconstructing admitted
body locations and asserts that Contract IR classifies it as walked. This
checks the reader's rule boundary, but leaves full package projection of a
`map_value` pending an admitted FSpec fixture; do not claim that full route is
covered until such a fixture is available.

### Order of pull requests

Across the refinement records the order is: QSL-4377, QSL-4412, the
fsl-semantics cuts (QSL-4438, ADR-041), then the fsl-eval kernel cuts
(QSL-4439, ADR-042). The fsl-package inversions (QSL-4441) do not depend on
those, but follow ADR-039's stop rule: a cut that needs a file another open
pull request changes waits for that pull request.

Within this record (QSL-4444, one pull request per repository):

1. Contract IR: make the body-walk test public (`is_walk_node`,
   `v2/body_locations.rs:86`, is `pub(super)` today) as a
   `CheckedPackageV2` or `CheckedNodeKind` accessor tagged with the criteria
   it implements, and add `as_wire` and `from_wire` on
   `CheckedOccurrenceRole`. Contract IR releases a tag.
2. FSL pin move to that release, following the dependency-version-move rule:
   both revisions, the changed items, the FSL references to them, and the
   focused tests that name them.
3. FSL: the readers call the accessor (with the AC-659 test above), the role
   spellings and `wire_form.rs` are deleted, the emitter writes spellings
   through `as_wire`, the no-wire-spelling ratchet lands, and the producer
   vector test lands.

ADR-043's in-place inversions (its step 3) come after step 3 here, because
their ratchet only reaches 0 once the reader calls Contract IR's accessor, and
`wire_form.rs` is then gone rather than moved.

### A rule change after this decision

- Vocabulary: FSpec text and vectors, then Contract IR. FSL's exhaustive
  matches fail to compile where a new member needs a decision; nothing else
  in FSL changes.
- Derived row: FSpec text and vectors, Contract IR's reader, FSL's emitter.
  FSL's readers do not change.
- Today both kinds need FSL reader edits as well.

### Guards

| Rule | Guard |
| --- | --- |
| FSL readers write no wire spelling | `arch-lint package-wire-rules --fsl <path>` scans the production code of `fsl-package`, `fsl-replay`, `fsl-eval`, `fsl-command` and `fsl-analyze`: no string literal compared with or assigned to checked-package `node_tag`, `semantic_form`, operation identity or role fields. It checks direct expressions, `.as_str()`/`.to_string()` chains, and common comparison macros. `CheckedOccurrenceRole::from_wire` is permitted only at the ten named reader call sites in a fixed-count data table; every other `CheckedOccurrenceRole::from_wire` call in FSL production code fails. Producer code does not call `from_wire` and retains its independent mapping. The guard ignores source-semantic-graph form checks, which do not read checked-package wire. Ratchet the reader spelling count from its measured value to 0 |
| FSL's readers re-derive no row | `arch-lint crate-split spec/architecture/package-split.toml` (QSL-4435) over the ADR-043 split map: `fsl-package-read` may not name `emit::body_locations` or any producer module; Cargo enforces it after extraction |
| The producer follows the standard | FSL test target that runs the emitter over every FSpec `checked-package-v2` vector with a producer side and compares its rows; it carries the vectors' trace tags |
| The checker follows the standard | Contract IR's existing vector tests; an accessor added for FSL readers carries the criterion it implements |
| Vocabulary is closed | Contract IR's exhaustive enums; FSL matches without a catch-all arm |

## Consequences

- A vocabulary change is two edits in two repositories; a derived-row change
  is three; neither touches FSL's readers.
- The map-value walk drift is fixed by deleting FSL's reader copy, which
  changes reader output for `map_value` nodes (see Behaviour change). The
  emitter's copy is caught by the producer vector test when FSL first emits a
  `map_value`.
- Contract IR gains public accessors for derived facts FSL readers use today
  (first: the body-walk node test). FB-05 still holds: Contract IR names no FSL
  type.
- Contract IR keeps two test-only routes to FSL. Its producer conformance
  lane (`tests/conformance_fsl_exact_producer/`) spawns cargo on a helper
  crate that names `fsl-package` and declares no Cargo dependency. The FSL
  edge Cargo does declare is `tests/conformance_fsl_ir1384/Cargo.toml`
  (`fsl-analyze`, `fsl-replay`, `fsl-semantics`, `fsl-foundation`, `branch =
  "main"`), a lane the ordinary workspace gate does not build. Both stay; the
  producer vector test in FSL is the primary guard.

## Alternatives Considered

- FSpec owns the rule as a machine-readable schema, and code is generated
  for both sides. Rejected: FR-322 is prose with 99 vector files, not a
  grammar; a generator would be a new compiler to maintain, and the generated
  producer and checker would share their decisions.
- One shared reader used by the FSL emitter as well. Rejected: the producer
  and its checker would share decision code, and admission would check
  nothing.
- Move FSL's readers into Contract IR. Rejected: they hold FSL meaning and
  name FSL types; Contract IR names no FSL type (ADR-011 FB-05).
- FSL owns the rule and Contract IR follows. Rejected: Contract IR is the
  admission authority for every producer, not only FSL, and already holds the
  closed vocabulary and the encoder.
- Keep FSL's `wire_form.rs` as a convenience layer over Contract IR. Rejected:
  it is a second spelling table and a compatibility layer.
