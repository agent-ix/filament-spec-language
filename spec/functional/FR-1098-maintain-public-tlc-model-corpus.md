---
id: FR-1098
title: "Maintain the public finite-state TLC comparison corpus"
type: FR
relationships:
  - target: ix://agent-ix/filament-spec-language/FR-1018
    type: references
---
# FR-1098: Maintain the public finite-state TLC comparison corpus

## Description

FSL SHALL maintain a finite public comparison corpus pairing authored FSL
model inputs with TLA+ models and checked finite configurations for Tower of
Hanoi, Die Hard, Coffee Can, Dining Philosophers, Dijkstra mutual exclusion,
EWD426 token stabilization, PaxosCommit, Resource Allocator, German cache
coherence, Blocking Queue, Paxos and Raft. Each corpus entry names its FSL
input, TLA+ module, configuration and selected property. Hanoi has a standalone
FSL source derived from the legacy QSL-1907 builder semantics and reuses only
the existing TLA+ module with a new finite configuration. It does not use the
legacy family dispatch or count oracle. The corpus does not change an FSL
engine or imply that all language constructs in an input are supported by
every route.

The results table records each selected configuration and property, the TLC
release and runtime, the options, the property result and the completed
distinct-state count when available. Generated and distinct state totals are
separate observations. A count is a reference closure count only when TLC
completed exploration. When a property check stops early, a separate TLC run
with identical initial states, transition relation and bounds, and only the
property-check selection changed as needed to permit closure, supplies the
reference count. If that run does not complete, the reference count is
unavailable. The early property result and partial counts remain separate from
closure evidence. Counts are observed from TLC output, never inferred from a
formula or copied from another tool.

## Behavior

- The finite configurations preserve the selected initial states, transition
  relation and property of their paired FSL models. Flattening is permitted
  only for finite instances that the corpus plan identifies as such.
- If a comparison reports edges or deadlock behavior, an explicit FSL no-op
  remains a labeled action and is not identified with TLC's implicit stutter.
- FSL public-route observations are recorded separately from TLC results. An
  unavailable or unsupported FSL route is named as such and is never recorded
  as a passing comparison.

## Acceptance Criteria

| ID | Criteria | Verification |
| --- | --- | --- |
| FR-1098-AC-1 | The corpus has one explicit entry for each of the twelve named families. Each entry identifies an FSL model input, a TLA+ module, a finite TLC configuration and a selected property. For each pair, the documented finite bounds, initial-state set, enabled transition relation and selected property semantically correspond between the FSL and TLA+ inputs. Hanoi uses a standalone FSL source derived from the legacy builder semantics, reuses only its existing TLA+ module with a new configuration, and does not use QSL-1907's legacy family dispatch or formula-based count oracle. | Corpus inspection and semantic correspondence review |
| FR-1098-AC-2 | The results table records the actual TLC release, runtime, options, configuration, selected property, property result, and separate generated and distinct state totals. A distinct-state count is labeled as a completed closure reference only after TLC completes. For an early property stop, the table records the partial result separately and includes a same-initial-state, same-transition, same-bound closure run with property checking adjusted only as needed; a non-completing closure run is labeled unavailable. | TLC output and table review |
| FR-1098-AC-3 | Every FSL route result is listed separately with its actual route and result. Unsupported or unavailable routes are explicit and do not satisfy a successful comparison. Where edge or deadlock behavior is reported, an explicit no-op action remains distinct from implicit TLC stutter. | Public-route output and table review |

## Dependencies

- FR-1018 (golden model exports and optional independent TLC oracles)
