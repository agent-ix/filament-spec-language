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
  live resources before resuming its saved continuation. Stopping for a
  denied charge or cancellation SHALL release all call-owned activations.
- Other calls SHALL use native calls. During prepare the backend SHALL
  compute a worst-case native call depth from the acyclic graph obtained
  by collapsing recursive groups, including bounded wrapper and shim
  frames. Repeated traversal within a recursive group SHALL NOT increase
  this bound.
- Native frames SHALL be sized and admitted before entry so the computed
  bound fits the run's stack allocation. A longer acyclic call chain SHALL
  receive sufficient stack storage rather than a fixed depth refusal.
- Frame storage SHALL obey the evaluation memory policy of NFR-130 and
  charge at the same semantic call points as the interpreter. The backend
  SHALL count frame and bound-value live occurrences as NFR-130 defines,
  including frames reached through registered host calls. It SHALL NOT add
  a runtime byte limit, physical-layout charge or frame-depth quota.
  The backend SHALL check allocation arithmetic before growing storage.
  When a semantic charge is denied, the backend SHALL stop before installing
  the frame.

## Acceptance Criteria

| ID | Criteria | Verification |
| --- | --- | --- |
| FR-1056-AC-1 | Self-recursive count and two mutually recursive functions at depths 10, 10000 and 1000000 return the interpreter's value and charge trace on a 512 KiB caller stack with sufficient limits. A non-tail recursive sum at the same depths reproduces the interpreter's result through saved continuations. | Test |
| FR-1056-AC-2 | Generated IR for every intra-group edge has return_call and CallConv::Tail; no recursive edge is a native call and no trampoline dispatch loop exists. The computed native-depth bound is unchanged between depth-10 and depth-1000000 calls, and grows with a longer acyclic call chain. | Inspection |
| FR-1056-AC-3 | For a recursive call whose interpreter-measured work cost is W, with sufficient other limits, work_units W completes with the interpreter's result; W−1 returns Incomplete at the interpreter's first unpaid charge, before performing its work or installing its frame. Pre-cancelled and mid-growth-cancelled calls retain cancellation. After completion or any stop all activations are released and a later call on the same prepared value succeeds without prior-frame state. | Test |

## Dependencies

FR-568 retains the single unsafe entry module and callable lifetime rules.
This requirement does not authorize unsafe code outside that module.
