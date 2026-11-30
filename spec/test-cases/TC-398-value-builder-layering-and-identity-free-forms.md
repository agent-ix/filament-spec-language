---
id: TC-398
title: "The Value form builder depends only on layer 2, layer 1, F and K, and its forms hold no ValueType or NodeKey"
type: TC
relationships:
  - target: ix://agent-ix/filament-spec-language/FR-091
    type: verifies
---
# TC-398: The Value form builder depends only on layer 2, layer 1, F and K, and its forms hold no ValueType or NodeKey

## Description

Verify the layering of the `Value` family form builder against ADR-011
§6.1's layer-2 allow-list ("1, F, K"), and that `Value` parsed forms hold no
typed or identity-bearing field (ADR-011 §2.2 E2 row). Also verify
FR-091-CON-2: there is no `_` arm at the three matches.

Use the resolved-import and definition-scan approach of TC-256, TC-170 and
TC-390.

Scope: FR-091-AC-11.

## Test Procedure

Every fixture unit below starts with the complete-V1 header
(`language "ix:native" edition "1-draft";`) and one profile selection whose
alias is `v`.

1. Resolve every `use` edge and inline path in the `Value` builder module
   under `fsl-forms/src/`, and read `fsl-forms`'s normal and dev
   dependencies from `cargo metadata`.
2. Scan every shipped item under `fsl-forms/src/`, including the field types
   of every `Value` parsed form type, of the type form, and of every
   `Expression` variant in FR-091's mapping table, for a path or `use` that
   names `ValueType` or `NodeKey`.
3. With `syn`, parse the dispatch function, the `Value` expression-mapping
   function and the assembler's type-form resolution function, and list
   each `match`'s arm patterns.

Tag the test `#[trace("FR-091-AC-11", "TC-398")]`.

## Expected Results

- Step 1 resolves only to the `forms` core, `fsl_cst`, `fsl_foundation`,
  `filament_exact` and the `ix_trace_rs` marker macros (`implements`, `trace`,
  `string_edge`), and to nothing under another family module,
  `crate::check`, `crate::value` or `crate::model`.
- Step 1's normal workspace-crate dependencies are exactly `fsl-cst`,
  `fsl-foundation`, `filament-exact`, `filament-semantic-value` and
  `filament-walk`, with the external `ix-trace-rs`, and its dev dependencies
  name no other workspace crate.
- Step 2 finds no field of type `ValueType` or `NodeKey`, including
  `Expression::Convert`'s target and `FunctionDeclaration`'s parameters and
  result.
- Step 3 finds no `_` or catch-all arm.

## Crate boundary

`forms` is the `fsl-forms` crate (ADR-011 §7.3 X-5). A path in it that
leaves the crate resolves into one of its dependencies. The root crate
depends on `fsl-forms`, so Cargo refuses a normal-dependency edge from
`fsl-forms` back to it. Cargo accepts a dev-dependency cycle, so the step 1
dependency check covers `[dev-dependencies]` too:
`tests/it/family_outcome_layering.rs::no_crate_below_layer_three_depends_on_the_check_core`
requires `[dependencies]` to be exactly `ix-trace-rs`, `fsl-cst`,
`fsl-foundation`, `filament-exact`, `filament-semantic-value` and
`filament-walk`, and refuses any other workspace crate in
`[dev-dependencies]`.
