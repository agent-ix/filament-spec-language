---
id: TC-3321
title: "Compare artifact owner lifetimes and independent replay"
type: TC
relationships:
  - target: ix://agent-ix/filament-spec-language/NFR-160
    type: verifies
---
# TC-3321: Compare artifact owner lifetimes and independent replay

## Description

Exercise canonical emission, full package admission, evaluation-view
construction and independent replay on the candidate revision. Check
ownership isolation and the first refusal at each boundary.

## Test Procedure

1. Use the 10- and 500-model timed package fixtures in NFR-160, one clock,
   integer field and operation per model, and the source clauses for each
   selected model. Hold the same original source, sidecars, model documents,
   limits and dependencies for all timing rounds. Collect owner memory,
   RSS and wall measurements under
   NFR-160 for emission, strict read, then evaluation view. For replay, use
   the corresponding valid replay requests, reconstruct the original
   evidence independently, and record decode and execution separately. Use
   the timed function's worker envelope for transport I/O and wire-request
   reconstruction at the same workload size. Include an ordered writer input
   and a group requiring sorting, with duplicate or tied input rows where the wire rules exercise
   their treatment.
2. Mutate an unused package row that strict admission checks and combine it
   with another malformed row. Verify the selected refusal is identical.
   Separately cause an evaluation-view-only fault after a successful I2
   read. Exercise cancellation during the build and on an eligible cache
   hit. Test one below, at, and one above each applicable deterministic
   emission, read and replay limit for the operations that execute. Compare
   admission at each boundary, the ordered logical charge points and reported charges, last published
   output, and each stop's stage, code, cause, locus, setting, bound and
   attempted count. Measure physical allocations separately. Inject
   allocator failure at a buffer growth on each route that performs it,
   after deterministic admission succeeds. Check the existing typed
   allocator stop at that allocation and release of unfinished buffers.
   A stopped attempt leaves no newly admitted result or reusable partial
   cache entry.
3. Resolve two claim occurrences of one checked node through the same
   reader. Repeat the same occurrence to exercise a metadata hit. Read the
   same bytes independently and attempt to reuse the first owner's node
   range, witness and cached root on the second owner. Swap the occurrence
   role or ordinal and change a bound import/source witness independently.
   Verify foreign-owner rejection and distinct results for legitimately
   distinct occurrences. Seed an entry, then repeat the lookup with a fresh
   caller allowance too small to perform the cold reconstruction. Check that
   the lookup returns the same answer and first witness without another full
   graph build or replayed charges. Check cancellation on a hit and an actual
   allocation denial on a miss. Either stop leaves the seeded entry unchanged.
   Replay a recorded witness after the
   producer and its cache have been dropped. Mutate a clock, capture
   binding and trace authentication input one at a time on the repeated-step
   path. Compare each outcome with the uncached reference.
4. Check repeated-step monitor events, settlements and authenticated
   replay against their expected results under the existing progress and
   rollback contracts. Record occurrence-lookup and allocation counters
   only for the candidate endpoint workloads.
5. If the NFR-160 transport gate is met, pass the same original replay bytes
   through the private worker's framed attachment. Compare the decoded
   request, canonical artifact and replay output with JSON transport.
   Reject missing, substituted, truncated and length-mismatched
   attachments before replay, and preserve the existing request limits.

## Expected Results

Accepted fixtures produce the same canonical artifact, result and replay
evidence. Independent replay reconstructs authority after producer release.
Refusal fixtures produce the expected checked stage, first witness and
resource record, including faults in unused rows. Same-owner reuse
preserves per-step authentication and typed decisions. Stale handles cannot
join a new owner, and cancelled attempts leave no partial result. The
timed and ownership controls pass, and the qualified workload meets the
NFR-160 thresholds.
