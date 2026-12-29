---
id: TC-1169
title: "Bound native candidate tiles while preserving canonical prefixes"
type: TC
relationships:
  - target: ix://agent-ix/filament-spec-language/FR-1070
    type: verifies
---
# TC-1169: Bound native candidate tiles while preserving canonical prefixes

## Description

Exercise candidate preparation and ordered edge admission with independent
resident bounds. Confirm the native route stays within its own capacity limits
and preserves native result order and graph semantics.

Scope: FR-1070-AC-14, FR-1070-AC-15.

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
   physical execution work only when explicitly requested. Confirm no
   successor set, parent level, or candidate page exceeds its resident bounds.
4. Check the native route's values, findings, verdicts, canonical result order,
   value-size refusals, and search-bound stops. Do not compare route-local
   charges, dispatch counts, poll positions, or time, cancellation, memory, or
   capacity stop points with another route.
5. For each resource independently, run a zero-demand case, an exact minimum
   case, and a one-below minimum case. The zero-demand case does not stop; the
   exact minimum admits the first required use; one below stops before
   retention with the corresponding setting, cause, unit, bound, nullable
   needed amount, and canonical boundary. Exercise each resource limit
   independently so each route-local typed refusal is covered.
6. Cancel at representative tile checkpoints during preparation, during
   private bounded page work, and during ordered admission. A preparation stop
   discards staged edges and parent-local findings while preserving settled
   state findings and leaving the parent open. An admission stop retains
   exactly its admitted edge prefix and leaves the parent open. After global
   stop selection, already-started work may finish privately but publishes no
   later effects.

Tag tests `#[trace("TC-1169", "FR-1070-AC-14")]` and
`#[trace("TC-1169", "FR-1070-AC-15")]`.

## Expected Results

- Steps 1–3: fanout, empty-parent count, and physical completion order vary
  independently. Every resident owner stays within its configured bound; a
  sufficient-capacity run completes without candidate spill even when fanout
  exceeds a tile and total staged output. Physical work is reported only
  when explicitly requested.
- Step 4: native results preserve the semantic outcomes and canonical order;
  route-local execution counts and resource stop details are not compared.
- Step 5: each first required use determines its native route's typed capacity
  stop. StopRecord members and the coordinator's full canonical boundary are
  read separately.
- Step 6: cancellation preserves the native route's own committed prefix. Preparation
  and admission stops keep their distinct edge/findings behavior, and work
  after stop selection has no published effects.
