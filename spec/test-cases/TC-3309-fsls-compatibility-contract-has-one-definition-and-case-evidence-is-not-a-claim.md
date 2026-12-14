---
id: TC-3309
title: "FSL's compatibility contract has one definition and case evidence is not a claim"
type: TC
relationships:
  - target: ix://agent-ix/filament-spec-language/FR-1069
    type: verifies
---
# TC-3309: FSL's compatibility contract has one definition and case evidence is not a claim

## Description

Verify FR-1069: gate reports are evidence over listed cases only, and the
certification default has one definition.

Catches a gate report that omits its scope or names `proved`, a gate type
that converts into a claim record, and a second copy of the default rule.

## Test Procedure

1. Run a versioning gate pair and a layering gate case and read each report.
2. Check at compile time that no `refinement` report type converts into a
   terminal record or proof result.
3. Call the policy functions for each selection set and compare with the
   `fsl-command` routes' policy.

## Expected Results

Each report ends with `scope` `listed-cases` and holds no `proved`. The
conversion probe does not compile into a claim type. Every route gives the
policy the library function gives.
