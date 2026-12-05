---
id: TC-730
title: "Intake judges a deep package document on its content"
type: TC
relationships:
  - target: ix://agent-ix/filament-spec-language/FR-260
    type: verifies
  - target: ix://agent-ix/filament-spec-language/FR-259
    type: verifies
---
# TC-730: Intake judges a deep package document on its content

## Description

Verify that the adapter handles FCD bytes and the FSL reader handles neutral
values on their own obligations, with outcomes determined by content rather
than document depth.

Scope: FR-259-AC-8; FR-260-AC-1, FR-260-AC-2, FR-260-AC-5,
FR-260-AC-6 and FR-260-AC-7.

## Test Procedure

Run the deep-value steps 1, 3 and 4 on a thread spawned with a 512 KiB stack.
Run the parser and diagnostic steps on the normal test thread.

1. On a thread with a 512 KiB stack, build a neutral `ModelPackageDocument`
   whose `fields` member contains an array nested 100,000 deep and pass it to
   the FSL reader.
2. Read a package document holding `"\udc00"` in a string through
   `fsl_model_intake::parse_document`, the adapter's one read. FR-154 admission takes
   such bytes raw (FR-056) and does not reach this refusal.
3. Convert an FCD reader tree nested 100,000 deep, as arrays and as objects,
   to the neutral Value on a 512 KiB stack. For a shallow document, compare
   the Value with the equivalent `serde_json` parse.
4. Drop a neutral `ModelPackageDocument` holding a 100,000-deep Value on a
   512 KiB stack.
5. Pass byte input with two independent FCD validation errors to
   `parse_document` and inspect the returned FR-154 refusal.

Tag the tests `#[trace("TC-730", "FR-260-AC-1")]`,
`#[trace("TC-730", "FR-260-AC-2")]`, `#[trace("TC-730", "FR-260-AC-5")]`,
`#[trace("TC-730", "FR-260-AC-6")]` and
`#[trace("TC-730", "FR-260-AC-7")]`.

## Expected Results

- Step 1: the FSL reader refuses with its typed malformed-declaration cause;
  no `resource_exhausted` cause or outcome names a depth.
- Step 2: refused `invalid_model_binding`/`malformed-declaration` at `$`,
  carrying the escape's byte offset.
- Step 3: both views build and the shallow views equal the expected trees,
  members in document order and numbers by lexeme.
- Step 4: the neutral document drops without stack overflow.
- Step 5: refusal has FR-154's typed `IntakeMalformedDeclaration` cause from
  the first error's node, member and source locus; its detail retains both
  diagnostics.
