---
id: TC-3315
title: "Split candidate expansion at every boundary and continue within a parent"
type: TC
relationships:
  - target: ix://agent-ix/filament-spec-language/FR-1070-AC-10
    type: verifies
---
# TC-3315: Split candidate expansion at every boundary and continue within a parent

## Description

Verify that pre-evaluation candidate ranges preserve the reference walk when
they split rejected candidates and a high-fanout parent, including continuation
inside that same parent.

## Test Procedure

Run the serial reference fixture as one range. Repeat it with a split before and
after every candidate position, then with every candidate in its own range.
Include at least two parents, a rejected candidate, a parent with more
candidates than one segment can hold, and candidates after that parent.

## Expected Results

Concatenated `StepEventV1` records have byte-identical wire values and the same
order as the unsplit run. No candidate is omitted or duplicated, and the
high-fanout parent continues at its next candidate without starting a new
parent or changing its ordinal. A partial parent receipt commits no parent;
only a validated complete parent expansion crosses the commit barrier.
