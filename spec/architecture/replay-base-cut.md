# Replay base extraction

ADR-039 extracts the base and spine in two commits in one PR.
The source boundaries are the longest-prefix
`envelopes` and `spine` ownership in `replay-split.toml`, including its
item-level outcome rows. This document is an execution checklist, not a new
boundary rule or a readiness count.

## Prepared files

- `fsl-replay-base/Cargo.toml` contains the initial dependency and feature
  declarations. Its library root registers the actual base-owned modules,
  with declaration-only containers for mixed parents. Implementation leaves
  and owned parent definitions have not moved, so it is not independently
  buildable or registered with the workspace yet.
- `fsl-replay-spine/Cargo.toml` and `src/lib.rs` register rank-1 modules,
  their lower dependencies and extraction/test-support features. The spine
  containers omit the higher clause, protocol-premise/structure and
  clause-report children. They have no copied implementation bodies or
  facade root export list.
- `replay-base-layering.toml` is an inactive table fragment for insertion
  into `layering.toml` with that registration. Its layer is the existing
  ADR-011 `6`; rank 0 is enforced by the split plans, not a new layer name.
- `replay-base-split.toml` is an inactive source-root plan for the extracted
  base. It gives mixed parents only base children. Its direction ceilings
  are zero. Both inactive cycle shares start unassigned. At activation
  measure all three source roots and split the pre-cut cycle budget. The three
  `scc_modules` ceilings for base, spine and the retained facade must sum to
  no more than the then-current pre-cut ceiling (19 at this preparation
  revision). Never duplicate an allowance between the active plans.
- `replay-spine-split.toml` is the corresponding inactive rank-1 plan. Its
  cycle allowance is unassigned until measurement at the physical cut.

Reconcile the following mixed parents with the landed source before registration.

- Move `request.rs` and its `package` subtree to base. Keep the decoder,
  its test module and the test-only omitted-stage oracle together above base.
  Replace the decoder's parent glob with explicit imports. The call-site
  and call-requirement prefixes have no source children in the prepared
  request tree. Register only actual rank-1 children at the cut.
- Retain `hybrid_replay::{record,trace,vocabulary}` with their data peers
  in base. Keep the stack helper test-only. Keep byte accounting in
  `result.rs` and the exact and static checkers in the facade. Move
  `proof_result::{bound_dimension,vocabulary}` with their parent.
- For F, keep the clause exports and the three protocol exports
  (`arena_names`, `replay_protocol_analysis`, `ProtocolReplayRefusal`) in
  the facade. Resolve the remaining refinement exports independently.
- Retain the higher tests in `application` (executor counts and division),
  `spine::call_site` (request decoding), `spine::bind` (executor fixtures)
  and `spine::lifecycle` (recompile refusals) at their caller boundary.
  Keep the timed, shared-world and refinement fixtures with the facade.
  They name higher APIs and have no rank-1 callers. Check doctest imports
  separately, including the refusal and compile-fail controls.

The base's `statistical::witness::vocabulary` registration includes the
landed `WitnessReader` interface and its input-independent timed refusal
default. Its module visibility follows the defining source. Witness replay
and claim-reading implementations stay above base; the interface adds no
new dependency to the prepared manifest.

The manifest's lower dependencies are justified by existing base source:
front-end refusals retain CST/forms values; limits use evaluator and semantics
limits; reference codecs retain checked packages and model systems;
proof-result/witness types retain checked/semantic/exact values; codecs use
foundation/canonical/walk, base64, serde and JSON Schema. The schema assertion
in base unit tests uses the published specification through a dev dependency.
The graph evidence envelope and zone outcome in `model_check/state_graph.rs`
and `outcome/engine/zone.rs` both store `fsl_route::deadlock::ItemObligation`.
The registry lookup in `build_inventory.rs` remains at spine rank.
No source adapter, planner or engine dependency is added. The standalone compile must
confirm this initial set; additions require a real moved-source reference.

## Execute the cut

1. Re-read the four measured readiness lines and active claims on QSL-4421
   and QSL-4419. All four lines must be zero and affected source holds must
   be released before the physical move. Move only current owned definitions;
   token and checker
   ownership restrictions still apply even if a name appears in an engine
   inventory. Do not move ReadDocument or ReproducedContractViolation to
   make a counter fall.
2. Move whole base leaves with their original subpaths. For a mixed parent
   (`proof_result`, `result::wire`, `outcome`, `model_check`, `refinement`,
   `certificate`, `statistical`, and other vocabulary families), the base
   root registers only the owned children. The facade registers the retained
   higher children and explicitly re-exports the existing public base names.
   Item-owned outcome declarations move with their defining bodies. Preserve
   tags, borrowed owners, codec bytes and work accounting. In the single PR,
   finish E11 in an independently compiling base/facade commit first, then
   move rank 1 for F. Keep higher clause/protocol exports in the permitted
   facade; the new lower roots use defining modules, not compatibility aliases.
3. Add `fsl-replay-base` to workspace members and workspace dependencies,
   then add the facade's dependency. Keep ordinary external consumers on
   `fsl-replay`. Insert the prepared layering tables, add the base edge to
   the facade's `normal` and `exact_normal`, and reconcile both exact lists
   against their final manifests. Register the base's zero-direction rule.
   Add each new source root to `tools/arch-lint/workspace.rs` in the commit
   that registers its package. Check `every_workspace_member_is_a_scan_root`.
   The panic ratchet counts all three replay trees against the original
   replay ceiling and keeps their test-only module paths separate.
4. Review the facade's actual exports and consumer references in the PR
   diff. Do not create or preserve a second copy of its root item list.
   Use surviving consumer checks only where their data is needed to decide
   an architectural property; add no old-path or file-relocation ledger.
   Keep the facade plan for remaining higher source; remove only ownership
   rows whose definitions actually left it and lower measured ratchets.
   Assign each measured cycle count its share of the existing combined
   cycle budget; the base, spine and retained facade ceilings together must
   not exceed the pre-cut ceiling. Do not duplicate that allowance.
   Activate the base plan for the new source root. Update mirrored-module
   owners with their real source roots where a parent now exists in both
   crates. Do not disguise the original source tree as a new rank.
5. Compile the base and facade separately. Compiler privacy errors identify
   the exact private base items used by higher code. Widen only those items
   to `#[doc(hidden)] pub`, retain unused items as crate-private, and state
   the number in the PR. Generate one machine-readable list from that compiler
   evidence for both the guard rows and PR evidence, naming each actual higher
   caller. Regenerate it rather than editing rows by hand. Preserve
   evidence-token construction restrictions:
   retain higher constructors and use the already-decided lower payload or
   settling-kit boundary. Derive truthful `widened` rows for each actual caller.
   Do not invent a pre-cut visibility inventory.
6. Use explicit facade export lists. A `pub use fsl_replay_base::*`, or an
   unrestricted export of a base module containing hidden public items,
   would expose widened implementation items. Only ADR-039's facade paths
   are preserved; add no aliases or compatibility wrappers elsewhere.
7. Forward `fsl-replay/test-support` to `fsl-replay-base/test-support`.
   For F, forward the facade's `test-support` and `filament-extraction`
   features to the spine's corresponding features. Keep defaults empty and
   ordinary normal/build dependency edges free of enabled test support.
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
   moved rows, and any other guard inputs with the definitions. Preserve
   producer/checker classifications and the ratchet rows' limits. List
   moved-item representation exceptions on their owning ticket under the
   standing ruling; do not alter guard semantics to hide them. No guard-file
   fingerprint constant, footer, or root-surface snapshot is part of this
   cut. Those removals belong to their existing owner, not this preparation.

## Widened-item guard prerequisite

The first cut leaves higher code in the facade. The prepared guard change
passes the selected plan's existing prefix/rank map to widened-item checking.
A row names its actual physical caller, `fsl-replay`; each actual reference
is checked against its lexical module/item's longest ownership prefix. Its
rank must exceed the defining split crate's rank. Imports alone do not count
as facade callers, and an unclassified caller is rejected. Inline modules
and base-item prefixes inside higher parents are included. Hidden definitions
remain physical split-crate definitions; no rank is assigned to the facade
as a whole and no future-caller row is fabricated.

The source preparation includes tagged tests for these cases, an actual call
through a renamed import, unused widening, re-export leakage, outside
dependencies, and unchanged bare-name member matching. Existing physical
split-package caller tests remain in place. The facade plan invokes the
widened-item guard for all packages; the base source-root plan has no
`consumer_crate` and does not duplicate that check. The guard change must be
compiled, tested and independently reviewed with the actual crate cut. Its
earlier isolated preparation checks do not qualify the future extraction
head, unmoved source or inactive plans.

## Path-only size-ratchet transfer

Edit the actual `tools/arch-lint/size-ratchet.baseline` rows in the source
move, changing only the path column for a moved site. Keep every existing
kind, item identity and ceiling; the sum of allowances must not rise. A
mixed parent that remains in the facade keeps its own allowance. Do not
restore a previously removed active row, add an allowance for a new item,
or transfer a whole parent's allowance with only one child.

The baseline rows remain guard inputs. Do not create a separate relocation
map, copy of the inventory, fingerprint or pin over them. Git's source and
baseline diff is the record of the move. Do not reset the inventory from a
snapshot, raise a ceiling, or split source merely to satisfy a size number.

## Validation for the actual extraction PR

Use ix-build with `--units 4 --memory 14GiB`, Cargo `-j 4` and
`--test-threads=4`. Use `--units 2` for arch-lint. Check the new base,
spine, facade, each other touched crate and every consumer of a moved item
separately with default features and `--all-targets`. Run focused tests for the affected
behavior and criteria, including the widened-item guard and loader cases; preserve
valid existing evidence when bodies are unchanged. Do not add tests merely
to pin a file move, rename or former path. Review the actual facade diff,
consumer source references and FR-1051 classifications. Obtain one fresh
independent combined-boundary review; its record stays on the ticket.

Before READY, compare crate-split, layering, trusted-base and the size and
panic ratchets with current main. Resolve new findings in source. Record
the main SHA, standalone pass count and focused filters on QSL-4540.
The train owns the batch's
workspace all-target compile and final architecture/ratchet guards against
the batch's recorded base. Its focused union includes applicable high-risk
source/package parity, false-claim and negative controls, bytes, work and
cancellation, moved-test discovery and independent package visibility checks.
Feature configurations beyond defaults require a changed-path reason, not
a blanket full-suite or all-feature sweep. READY queues the combined astra
review; high-risk integration requires REVIEWED PASS at that same head.
Leave integration to the train. Integrate main only for a real conflict or the
train's integration step. Keep unrelated pre-existing defects with their
owning tickets and fix forward any breakage caused by this cut.

No Cargo command has been run for the inactive preparation files. No source
has moved, no private item has widened, no ceiling has risen, and the four
readiness counts are measured separately on the ticket.
