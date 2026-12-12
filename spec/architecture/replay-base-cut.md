# Replay base extraction

Prepared against `49bbd27ff6f30c7e2d0cf9e15f063ef446be58e8` for ADR-039's
rank-0 cut. The source boundary is the longest-prefix `envelopes` ownership
in `replay-split.toml`, including its item-level outcome rows. This document
is an execution checklist, not a new boundary rule or a readiness count.

## Prepared files

- `fsl-replay-base/Cargo.toml` contains the initial dependency and feature
  declarations. It has no empty library and is not a workspace member yet.
  The manifest is not independently buildable before the source move.
- `replay-base-layering.toml` is an inactive table fragment for insertion
  into `layering.toml` with that registration. Its layer is the existing
  ADR-011 `6`; rank 0 is enforced by the split plans, not a new layer name.
- `replay-base-split.toml` is an inactive source-root plan for the extracted
  base. It gives mixed parents only base children. Its direction ceilings
  are zero. The inactive cycle value 19 is a placeholder within the existing
  combined budget, not a new allowance. At activation measure both source
  roots and split the pre-cut cycle budget between their plans: the two
  `scc_modules` ceilings must sum to no more than the then-current pre-cut
  ceiling (19 at this preparation revision). Never activate this plan at
  19 while retaining the facade's 19.

The manifest's lower dependencies are justified by existing base source:
front-end refusals retain CST/forms values; limits use evaluator and semantics
limits; reference codecs retain checked packages and model systems;
proof-result/witness types retain checked/semantic/exact values; codecs use
foundation/canonical/walk, base64, serde and JSON Schema. The schema assertion
in base unit tests uses the published specification through a dev dependency.
No source adapter, route registry,
planner or engine dependency is added. The actual standalone compile must
confirm this initial set; additions require a real moved-source reference.

## Execute the cut

1. Re-read the four measured readiness lines and active claims on QSL-4421
   and QSL-4419. Move only the current rank-0 definitions; token and checker
   ownership restrictions still apply even if a name appears in an engine
   inventory. Do not move ReadDocument or ReproducedContractViolation to
   make a counter fall.
2. Move whole base leaves with their original subpaths. For a mixed parent
   (`proof_result`, `result::wire`, `outcome`, `model_check`, `refinement`,
   `certificate`, `statistical`, and other vocabulary families), the base
   root registers only the owned children. The facade registers the retained
   higher children and explicitly re-exports the existing public base names.
   Item-owned outcome declarations move with their defining bodies. Preserve
   tags, borrowed owners, codec bytes and work accounting.
3. Add `fsl-replay-base` to workspace members and workspace dependencies,
   then add the facade's dependency. Keep ordinary external consumers on
   `fsl-replay`. Insert the prepared layering tables, add the base edge to
   the facade's `normal` and `exact_normal`, and reconcile both exact lists
   against their final manifests. Register the base's zero-direction rule.
4. Preserve `replay-root-surface.txt` and `replay-path-consumers.txt` exactly.
   Keep the facade plan for remaining higher source; remove only ownership
   rows whose definitions actually left it and lower measured ratchets.
   Assign each measured cycle count its share of the existing combined
   cycle budget; the new base and retained facade ceilings together must
   not exceed the pre-cut ceiling. Do not duplicate that allowance.
   Activate the base plan for the new source root. Update mirrored-module
   owners with their real source roots where a parent now exists in both
   crates. Do not disguise the original source tree as a new rank.
5. Compile the base and facade separately. Compiler privacy errors identify
   the exact private base items used by higher code. Widen only those items
   to `#[doc(hidden)] pub`, retain unused items as crate-private, and state
   the number in the PR. Preserve evidence-token construction restrictions:
   retain higher constructors and use the already-decided lower payload or
   settling-kit boundary. Add truthful `widened` rows for each actual caller.
   Do not invent a pre-cut visibility inventory.
6. Use explicit facade export lists. A `pub use fsl_replay_base::*`, or an
   unrestricted export of a base module containing hidden public items,
   would expose widened implementation items. Only ADR-039's facade paths
   are preserved; add no aliases or compatibility wrappers elsewhere.
7. Forward `fsl-replay/test-support` to `fsl-replay-base/test-support`.
   Base unit-test fixtures stay in base; pure helpers needed by higher unit
   tests become feature-gated base test support, not normal public API.
   Preserve the existing no-shipped-test-support guard. Rehome the cfg(test)
   `extern crate self as fsl_replay` where moved tests require it, without a
   base dev-dependency on the facade. The `test_support_public!` macro stays
   in the facade: its three uses are checker-owned probability code.
8. Adjust relative `#[path]`, `include_str!`, and fixture paths for the moved
   files. In particular `outcome/label.rs`'s outcome-schema include cannot
   resolve unchanged from a new crate. Keep one canonical schema owner and
   update only the forced source/fixture paths. Re-read base test modules
   after registration rather than relying on the shipped-code census.
9. Move FR-1051 file patterns, trusted codec/service paths, public-surface
   moved rows, and any other guard paths with the definitions. Preserve
   producer/checker classifications and frozen public-surface origin. List
   moved-item representation exceptions on their owning ticket under the
   standing ruling; do not alter guard semantics to hide them.

## Widened-item guard prerequisite

The first cut leaves higher code in the facade. The current
`tools/arch-lint/widened_items.rs` keeps its scan separately as `facade_scan`,
but checks a widened row's caller only with `scans.get(&row.caller)`;
`scans` contains split crates, not the facade. Ranks likewise come from the
planned split packages. Therefore a truthful widened row whose actual
caller remains in `fsl-replay` cannot currently pass.

The actual cut needs a confined, reviewed representation of that caller.
It must resolve the real facade module against the existing split plan and
require that module's rank to exceed the base rank. Treating the whole facade
as a permissive high rank would lose that check. Tests should accept a real
higher module caller and reject a base-ranked facade caller, an unused
widening, a facade re-export leak, and a dependency from an external consumer.
Keep the existing split-crate caller cases. This preparation changes no
guard rule and creates no fabricated future-caller rows.

## Path-only size-ratchet re-pin

The authorized extraction re-pin changes only the path column of existing
rows and the two compiled fingerprints in `tools/arch-lint/size_baseline.rs`.
At the preparation revision, the complete affected rows are:

| Old path below `fsl-replay/src/` | New path below `fsl-replay-base/src/` | Kind / identity | Origin ceiling | Active ceiling |
| --- | --- | --- | ---: | ---: |
| `outcome/counterexample.rs` | `outcome/counterexample.rs` | file / `-` | 5472 | 5472 |
| `outcome/counterexample.rs` | `outcome/counterexample.rs` | function / `read_document_with#1` | 470 | 470 |
| `proof_result.rs` | `proof_result.rs` | file / `-` | 7593 | 7593 |
| `reference_codec.rs` | `reference_codec.rs` | file / `-` | 4692 | absent |

This is four origin rows and three active rows, with the same kinds,
identities and ceilings. Their respective ceiling sums remain 18,227 and
13,535. Do not restore the removed active reference-codec row. The mixed
`outcome.rs` file and its `terminal_item_with_basis#1` origin row remain in
the facade; do not move their allowances with one child. All other rows stay
byte-identical. Re-read this map at the actual cut in case an intervening
merged move changes it.

Apply these path edits only when the corresponding files move. Obtain the
origin and active fingerprints from the existing Rust size-ratchet
diagnostics/tests, pin both, and verify the focused size guard. Do not use
`baseline_snapshot` to reset the inventory, a private hasher, a raised
ceiling, or a size-only source split.

## Validation for the actual extraction PR

Use ix-build with requested `-j 4` and `--test-threads=4`. Check the new base,
facade and each other changed crate separately with `--all-targets`, then
the workspace with `--all-targets`. Run both source-root split plans,
layering, widened-item tests and the focused size-ratchet tests. Select the
moved and edited tests by their original names and criteria; preserve the
existing integration and doctest evidence where bodies are unchanged.
Check root surface/path consumers and FR-1051 paths. One independent review
covers this coherent cut; its record stays on the ticket. Existing main-red
findings require exact ownership/equality evidence, not unrelated repairs.

No Cargo command has been run for the inactive preparation files. No source
has moved, no private item has widened, no ceiling has risen, and the four
readiness counts are measured separately on the ticket.
