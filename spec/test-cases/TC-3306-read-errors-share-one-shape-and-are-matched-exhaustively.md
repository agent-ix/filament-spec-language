---
id: TC-3306
title: "Read errors share one shape and are matched exhaustively"
type: TC
relationships:
  - target: ix://agent-ix/filament-spec-language/FR-1067
    type: verifies
---
# TC-3306: Read errors share one shape and are matched exhaustively

## Description

Verify FR-1067 with the `arch-lint read-errors` check over fixture workspaces
and over this workspace.

Catches a new type that is only a location and a reason, a catch-all arm that
maps a new read-error variant to a default, a baseline that gains an allowance,
a folded refusal whose text changed, and a scan that passes because it read
nothing.

## Test Procedure

1. Run the check over one fixture per rejected form of FR-1067-AC-2 and
   FR-1067-AC-4.
2. Run the check over one fixture per accepted form of FR-1067-AC-2 and
   FR-1067-AC-4.
3. Judge a scan against a baseline that omits a site, one that holds a stale
   entry, one that adds an entry the origin section lacks and one whose origin
   section changed.
4. Run the check over each broken input of FR-1067-AC-5.
5. Render each folded refusal and compare it with its former text.
6. Run the check over this workspace.

## Expected Results

Each rejected form gives a finding naming its file and line. Accepted forms give
none. Each broken input fails without a clean result. This workspace gives no
finding.
