---
id: TC-484
title: "The legacy mapped and root extraction surface is absent while replay extraction remains"
type: TC
relationships:
  - target: ix://agent-ix/filament-spec-language/FR-490
    type: verifies
---
# TC-484: The legacy mapped and root extraction surface is absent while replay extraction remains

## Description

Rust compile-fail probes, Cargo metadata checks, and the retained `fsl-replay`
extraction integration suite. This case verifies the exact public retirement
boundary in FR-490 without duplicating FR-030/FR-031's extraction behavior
cases.

## Test Procedure

1. Compile a downstream crate that attempts to import the root package's
   `mapped` module and `command::extraction` module and output types; confirm
   each import fails to compile because that item is absent.
2. Read the root package record from `cargo metadata --no-deps --format-version 1`.
   Confirm it declares no `filament-extraction` feature and no direct `fsl-source`
   dependency. Confirm the workspace still contains `fsl-source` and
   `fsl-replay` declares its own `filament-extraction` feature.
3. Before removing the root feature, run
   `cargo test -p filament-spec-language --features filament-extraction,fsl-replay/filament-extraction --test it -- spine`
   to exercise the current root-owned cases. The root crate has one integration
   target named `it`; the `spine` name filter selects both the
   `config_version_spine` and `spine_run` modules. The code change moves those
   cases from `tests/it/config_version_spine.rs` and `tests/it/spine_run.rs`
   into `fsl-replay` or `fsl-source` tests before deleting their former
   locations. In the resulting test sources, locate passing tests whose
   trace tags include each of `FR-030-AC-1`, `FR-030-AC-2` and
   `FR-031-AC-2`. Confirm the existing `fsl-source` tests tagged
   `FR-030-AC-3`, `FR-030-AC-4` and `FR-030-AC-5` remain. Run
   `cargo test -p fsl-replay --features filament-extraction` and
   `cargo test -p fsl-source --features filament-extraction` for the
   post-retirement owning-crate suites.

## Expected Results

- Steps 1 and 2 show that the root Rust API, root feature and direct root
  dependency are absent, while the `fsl-source` crate and replay-owned feature
  remain present.
- Step 3 shows each named acceptance criterion has a tagged, passing test
  under `fsl-replay` or `fsl-source`, with the proper owning feature enabled.
  Extraction identity, source-map, limit, refusal and clause-run behavior
  remains as specified by those requirements.
