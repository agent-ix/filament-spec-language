---
id: TC-1169
title: "Bound native candidate tiles while preserving canonical prefixes"
type: TC
relationships:
  - target: ix://agent-ix/filament-spec-language/FR-1070
    type: verifies
  - target: ix://agent-ix/filament-specification/FR-390
    type: verifies
---
# TC-1162: Bound native candidate tiles while preserving canonical prefixes

## Description

Exercise candidate preparation and ordered edge admission with independent
resident bounds. Compare each run against the one-worker reference at the
canonical semantic boundary and preserve exact charges, stop records, graph
prefixes, and evidence.

Scope: FR-1070-AC-14, FR-1070-AC-15, FSpec-FR-390-AC-11.

## Test Procedure

1. Prepare deterministic models for a single heavy parent, increasing counts
   of empty parents with fixed nonempty work, a reversed diamond, and later
   parents that finish physically before the canonical head. Vary parent
   fanout and empty-parent count independently.
2. Set independent limits for candidate-tile rows and bytes, staged-output
   slots and bytes, merge workspace, and parent/task descriptors. Instrument
   high-water resident ownership, including pinned parent bytes, keys,
   diagnostics, staged findings, and continuation data. Confirm every owner
   remains within its own limit while later output is full and the canonical
   head continues with its reserved next resource. Empty parents do not
   retain one descriptor each.
3. With candidate spill unavailable and each minimum tile, page, merge, and
   descriptor step available, run a parent whose fanout exceeds one tile and
   total staged-output capacity. Drain and resume bounded pages until the
   parent preparation barrier completes and ordered admission proceeds. Record
   physical execution work, logical charges, and event/finding/discovery
   publications. Confirm no successor set, parent level, or candidate page
   exceeds its resident bounds.
4. Run same-budget parity controls against the one-worker reference. Compare
   stop records, charge deltas, first parent, candidate and edge positions,
   ordered frontier, node open/closed state, canonical result bytes, evidence,
   replay result, and certificate bytes. Confirm bounded page production or
   processing does not repeat a logical charge or publish a duplicate event,
   finding, edge, or discovery.
5. For each resource independently, run a zero-demand case, an exact minimum
   case, and a one-below minimum case. The zero-demand case does not stop; the
   exact minimum admits the first required use; one below stops before
   retention with the corresponding setting, cause, unit, bound, nullable
   needed amount, and canonical boundary. At fixed preflight, make two fields
   simultaneously insufficient and confirm the earlier
   `NativeExecutionLimitsV1` field wins. At one candidate, make a logical
   charge and a value-dependent output-capacity denial coincide and confirm
   the logical charge denial wins. At another candidate where both staged
   output slots and bytes are insufficient, confirm slot denial wins.
6. Cancel at each tile checkpoint during preparation, during private bounded
   page work, and during ordered admission. Compare against the corresponding
   canonical checkpoint in the one-worker reference. A preparation stop
   discards staged edges and parent-local findings while preserving settled
   state findings and leaving the parent open. An admission stop retains
   exactly its admitted edge prefix and leaves the parent open. After global
   stop selection, already-started work may finish privately but publishes no
   later effects.

Tag tests `#[trace("TC-1169", "FR-1070-AC-14")]`,
`#[trace("TC-1169", "FR-1070-AC-15")]`, and
`#[trace("TC-1169", "FSpec-FR-390-AC-11")]`.

## Expected Results

- Steps 1–3: fanout, empty-parent count, and physical completion order vary
  independently. Every resident owner stays within its configured bound; a
  sufficient-capacity run completes without candidate spill even when fanout
  exceeds a tile and total staged output. Physical work is reported.
- Step 4: bounded and one-worker runs preserve identical semantic charges,
  stop and prefix observations, result/evidence bytes, replay output, and
  certificate bytes. No event, finding, discovery, edge, or logical charge is
  duplicated.
- Step 5: the first required use determines the typed capacity stop. A fixed
  preflight follows `NativeExecutionLimitsV1` field order, logical charge
  denial wins over a value-dependent denial at its owner point, and
  simultaneous staged-output slot/byte denial chooses the slot setting.
  StopRecord members and the coordinator's full canonical boundary are read
  separately.
- Step 6: cancellation preserves the matching canonical prefix. Preparation
  and admission stops keep their distinct edge/findings behavior, and work
  after stop selection has no published effects.
