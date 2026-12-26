---
id: FR-1056
org: agent-ix
title: "Run recursive JIT groups on EntryFrame activations"
type: FR
relationships:
  - { target: ix://agent-ix/filament-spec-language/US-030, type: traces_to }
  - { target: ix://agent-ix/filament-spec-language/FR-295, type: depends_on }
  - { target: ix://agent-ix/filament-spec-language/FR-262, type: depends_on }
  - { target: ix://agent-ix/filament-spec-language/FR-568, type: depends_on }
  - { target: ix://agent-ix/filament-spec-language/NFR-130, type: references }
---
# FR-1056: Run recursive JIT groups on EntryFrame activations

## Description

The JIT SHALL represent every recursive group's live activations on a
growable heap frame stack owned by the call's `EntryFrame`. A recursive
group is the checker's strongly connected call group, including a singleton
with a self-call. Recursive source calls need not be in tail position.

## Inputs

The checked call graph, selected entries, evaluation limits and cancellation.

## Outputs

Prepared entries with a finite bound on native call depth and the ordinary
FR-295 evaluation or typed failure.

## Behavior

- Calls within a recursive group SHALL use Cranelift `return_call` under
  `CallConv::Tail`, with continuation and return-value state in the heap
  activations for non-tail source calls. The backend SHALL NOT implement
  recursion with a trampoline dispatch loop or native-stack recursion.
- Returning from a recursive activation SHALL release that activation's
  live resources before resuming its saved continuation. A caller-bound stop
  or cancellation SHALL release all call-owned activations.
- When preparing an entry, the backend SHALL compute each function's call height in
  the acyclic graph obtained by collapsing recursive groups. A call to a
  function of height 64 or more SHALL use the same heap activation
  mechanism as an intra-group call. Other calls between groups SHALL use
  native calls. Repeated traversal within a group SHALL NOT grow the
  native call stack.
- Frame storage SHALL obey the value and live-frame bounds of NFR-130. The
  backend SHALL account for frame and bound-value live occurrences as NFR-130
  defines, including frames reached through registered host calls. It SHALL
  NOT add a runtime byte limit, physical-layout bound or frame-depth quota.
  The backend SHALL check allocation arithmetic and reserve storage before
  growing it. When a caller bound stops growth, the backend SHALL return the
  common stop record before installing the frame.

## Acceptance Criteria

| ID | Criteria | Verification |
| --- | --- | --- |
| FR-1056-AC-1 | Self-recursive count and two mutually recursive functions at depths 10, 10000 and 1000000 return the interpreter's value on a 512 KiB caller stack with sufficient value and live-frame bounds. A non-tail recursive sum at the same depths returns the same result through saved continuations. | Test |
| FR-1056-AC-2 | Generated IR for every intra-group edge and every call to a callee of height 64 or more uses `return_call` and `CallConv::Tail`. A 15,000-function acyclic chain on a 512 KiB caller stack returns the interpreter's value or a typed limit without aborting. | Test and Inspection |
| FR-1056-AC-3 | A recursive call with sufficient value and live-frame bounds completes; a live-frame or storage bound that is too small returns the common stop record before installing the denied frame. Pre-cancelled and mid-growth-cancelled calls retain cancellation. After completion or any stop all activations are released and a later call on the same prepared value succeeds without prior-frame state. | Test |

## Dependencies

FR-568 retains the single unsafe entry module and callable lifetime rules.
This requirement does not authorize unsafe code outside that module.
