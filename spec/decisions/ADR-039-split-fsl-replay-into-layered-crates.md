---
id: ADR-039
title: "Split fsl-replay into layered crates behind one facade"
type: ADR
relationships:
  - target: ix://agent-ix/filament-spec-language/ADR-011
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/ADR-010
    type: depends_on
---
# ADR-039: Split fsl-replay into layered crates behind one facade

## Status

Proposed, 2026-12-04. Refines the layer-6 row of ADR-011 section
6.1: `fsl-replay` stays the one crate that consumers name, and its body moves
into the crates below.

## Context

`fsl-replay` holds 59 top-level modules and about 442,000 lines. One cycle of
36 modules holds 417,000 of those lines, so no part of it can be built, tested
or reviewed alone, and a change to any module rebuilds all of it. The cycle
exists because result and envelope types name the engines that fill them, and
the engines name each other. `spec/architecture/replay-split.toml` maps every
module to one planned crate and `arch-lint replay-split` counts the references
that point upward or sideways across a planned boundary. The current counts
are the `[ratchet]` table in that file.

## Decision

### Crates and ranks

A crate may refer only to crates of a lower rank. The planned crates, lowest
first:

| Rank | Crate | Holds |
| --- | --- | --- |
| 0 | `fsl-replay-base` | The envelopes: result, witness, proof-result, request-independent limits and identity types, wire shapes, canonical atoms |
| 1 | `fsl-replay-spine` | Compile and request admission, the spine stages, call sites, object environments |
| 2 | `fsl-replay-certificate-check` | The independent certificate checkers: `certificate`, `hybrid`, `hybrid_replay`, `probability_certificate*` |
| 3 | `fsl-replay-engine` | The producers: `execute`, `model_check`, `refinement`, `composite`, `statistical`, `protocol_analysis`, `scalar` and the other analyses |
| 4 | `fsl-replay-clause`, `fsl-replay-settle`, `fsl-replay-planner` | The clause runner; settlement of results; the planner. Equal rank, no reference between them |
| top | `fsl-replay` | The facade: re-exports only |

The checker sits below the engine because the engine calls it: the producer
hands its run to the checker, which shares nothing with the producer's
internals (CE-7, CF-3 and CF-6 of the independent-checker design). Behaviour
submodules of a result type (`proof_result::plugin*`, `witness::derivation`,
`result::wire`, `outcome::accounting`) belong to settle and are mapped by path
in `replay-split.toml`, so the type stays in the base crate and its behaviour
goes up with no code change.

### Criteria for placing a boundary

1. A reference from a lower crate to a higher or equal one is a violation. A
   cut is made by moving the item down, by remapping the referencing
   submodule up, or by inversion: the higher crate keeps its type and the
   lower one carries a payload that belongs to the lower crate.
2. A type moves down only if the types of its fields stay in its own crate or
   below. A type that would carry more than 20 field types along, or whose
   fields reach a higher crate, is inverted instead.
3. A move changes no behaviour: bodies are identical apart from paths, no
   visibility widens, and the old path keeps working through `pub use`.
4. The root surface (`replay-root-surface.txt`) and the
   path-consumer list (`replay-path-consumers.txt`) do not change;
   the facade re-exports every public path.

### Targets

- `lib.rs` of the facade has at most 20 `pub use` lines.
- Zero upward and zero sideways references across crate boundaries.
- Every crate is at most 100,000 lines, except `fsl-replay-certificate-check`.

### Ratchet and stop rule

`[ratchet]` in `replay-split.toml` is the count reached so far and may only
fall. `arch-lint replay-split` fails when a count rises above the ratchet, when a
crossing item has no class in `replay-split-items.toml`, when a class
contradicts the item's fields, when `replay-path-consumers.txt` is wrong, or
when the root surface differs from `replay-root-surface.txt`. A cut series stops, and is reported
instead of continued, when two consecutive commits each lower `items_upward`
by fewer than 5, or when a cut needs a file that another open pull request
changes.

### Known tool limits

- Functions and constants are classed by name only. The tool does not read
  their bodies, so a function that looks like `move-down` may carry a call
  into a higher crate; the cut reads the body.
- Macro bodies are not read. A reference inside a `macro_rules!` expansion is
  neither counted nor classed.
- A glob re-export (`pub use module::*`) is not followed, so a path through one is
  attributed to the module that holds the glob.
- Field types resolve through the file's `use` bindings or the same module. A
  prelude type, an external type or a glob import is not followed.
- A name that two modules both define can be reported against the wrong one
  (for example `ModelCheckLimit`); the class table marks such rows.

## Consequences

- A crate is built and tested alone, and a checker change no longer rebuilds
  the producers.
- Consumers see no change: they name `fsl_replay` paths, which the facade
  re-exports.
- Layering policy (`layering.toml`) gains one row per crate in the same change
  that creates the crate. The workspace check refuses a policy row for a
  package that does not exist, so the rows land with the crates.

## Alternatives Considered

- Leave one crate and enforce module layering by lint only. Rejected: the
  cycle stays, and build and review cost stay with it.
- Split by feature (`certificate`, `model_check`, ...) without ranks.
  Rejected: the engines and result types refer to each other, so the crates
  would form a cycle that Cargo refuses.
