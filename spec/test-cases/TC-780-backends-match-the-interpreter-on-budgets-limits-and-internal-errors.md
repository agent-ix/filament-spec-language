---
id: TC-780
title: "Backends preserve completed semantics and deterministic limit outcomes"
type: TC
---
# TC-780: Backends preserve completed semantics and deterministic limit outcomes

## Description

Verify FR-294 and FR-295: each execution backend preserves completed
semantics and agrees with the interpreter on value-limit and search-limit
outcomes. Backend parity does not include deadline or cancellation outcomes,
step counts, internal work, storage layout, or implementation details.

## Test Procedure

1. Run the fixed scalar, collection, call, and model cases from the backend
   conformance corpus on the interpreter and every backend that supports the
   selected entry.
2. Run cases whose mathematical result exceeds a named value limit, including
   integer size, decimal scale, text size, collection occurrences, and unit
   path length. Use identical package, inputs, and limits on every backend.
3. Run cases that reach a named search limit, including state, transition,
   candidate, and iteration bounds. Use identical package, inputs, and limits
   on every backend.
4. Include a control where one backend cannot execute a selected construct;
   it reports the specified typed unsupported result without silently falling
   back to another backend.

## Expected Results

- Step 1: all completed values and completed model results are semantically
  equal across the interpreter and each supporting backend.
- Step 2: each backend reports the same value-limit setting, bound, needed
  amount and source location for the same refused operation.
- Step 3: each backend reports the same search-limit setting, bound, needed
  count and route position for the same bounded search.
- Step 4: unsupported execution is explicit and identifies the backend and
  unsupported construct; no backend claims a completed result.
- No assertion compares diagnostic steps or deadline/cancellation stops
  across backends; parity covers completed semantics and deterministic
  value/search-limit outcomes.
