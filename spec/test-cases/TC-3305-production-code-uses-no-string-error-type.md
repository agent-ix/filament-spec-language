---
id: TC-3305
title: "Production code uses no string error type"
type: TC
relationships:
  - target: ix://agent-ix/filament-spec-language/FR-1066
    type: verifies
---
# TC-3305: Production code uses no string error type

## Description

Verify FR-1066 with the `arch-lint string-errors` check over fixture workspaces
and over this workspace.

Catches a string error that a text search misses (an alias, a rename, an
associated type, a tuple), a string success value reported as an error, and a
scan that passes because it read nothing.

## Test Procedure

1. Run the check over one fixture per rejected form of FR-1066-AC-2.
2. Run the check over one fixture per accepted form of FR-1066-AC-2.
3. Run the check over each broken input of FR-1066-AC-3.
4. Run the check over this workspace.

## Expected Results

Each rejected form gives a finding naming its file, line and type. Accepted
forms give none. Each broken input fails without a clean result. This workspace
gives no finding.
