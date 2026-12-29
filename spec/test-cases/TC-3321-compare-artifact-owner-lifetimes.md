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
construction and independent replay before measuring the same work on two
revisions. Check ownership isolation and the first refusal at each boundary.

## Test Procedure

1. Use the timed package fixture with 10, 100, 250 and 500 models, one clock,
   integer field and operation per model, and the source clauses for each
   selected model. Use deep sums at 2,500, 5,000 and 10,000 additions, and
   nested lets at 2,500 and 5,000 bindings. Use matched held inputs for each
   side, including the original source, sidecars, model documents, limits
   and dependencies. Collect owner memory, RSS and wall measurements under
   NFR-160 for emission, strict read, then evaluation view. For replay, use
   the corresponding valid replay requests, reconstruct the original
   evidence independently, and record worker transport, decode and execution
   separately. Include an ordered writer input and a group requiring
   sorting, with duplicate or tied input rows where the wire rules exercise
   their treatment.
2. Mutate an unused package row that strict admission checks and combine it
   with another malformed row. Verify the selected refusal is identical.
   Separately cause an evaluation-view-only fault after a successful I2
   read. Exercise cancellation during the build and on an eligible cache
   hit. Test one below, at, and one above each applicable deterministic
   emission, read and replay limit. Compare admission at each boundary, the
   ordered logical charge points and reported charges, last published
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
   distinct occurrences. Seed an entry with sufficient bounds, then replay
   the lookup with a fresh caller allowance. Match the caller's live usage
   and limits to the cold reference, including the storage bound one short
   of the reference demand at a root or capture lookup check and a bound
   that admits it. Compare the first typed denial's original locus, bound
   and attempted count, then check that the warm lookup succeeds under the
   admitting bound and has incurred no full graph rebuild. A denied hit
   leaves the seeded entry unchanged. Replay a recorded witness after the
   producer and its cache have been dropped. Mutate a clock, capture
   binding and trace authentication input one at a time on the repeated-step
   path. Compare each outcome with the uncached reference.
4. Retain the 1,000- and 4,000-function breadth controls, the 100,000-step
   small-stack Debug controls for sum, else-if and let, and the existing
   deep comparison and protocol location controls. Retain the depth-500
   and depth-1,000 option, sequence and map descriptor accounting controls,
   including equal descriptors with independent owners. Run the existing
   12,000-record timed two-clause monitor with its three injected breaches
   per clause on the same input and session behavior. Compare all events,
   end status, and authenticated replay before comparing occurrence-lookup
   and allocation counters. Import the progress and rollback behavior
   from the existing monitor contracts.
5. If the NFR-160 transport gate is met, pass the same original replay bytes
   through the private worker's framed attachment. Compare the decoded
   request, canonical artifact and replay output with JSON transport.
   Reject missing, substituted, truncated and length-mismatched
   attachments before replay, and preserve the existing request limits.

## Expected Results

Accepted fixtures produce the same canonical artifact, result and replay
evidence. Independent replay reconstructs authority after producer release.
Both sides refuse at the same checked stage with the same first witness
and resource record, including faults in unused rows. Same-owner reuse
preserves per-step authentication and typed decisions. Stale handles cannot
join a new owner, and cancelled attempts leave no partial result. The
timed, depth and ownership controls pass, and the qualified workload meets
the NFR-160 thresholds.
