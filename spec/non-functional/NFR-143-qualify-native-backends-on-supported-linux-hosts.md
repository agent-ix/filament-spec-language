---
id: NFR-143
org: agent-ix
title: "Qualify native backends on supported Linux hosts"
type: NFR
quality_attribute: reliability
relationships:
  - { target: ix://agent-ix/filament-spec-language/FR-295, type: constrains }
  - { target: ix://agent-ix/filament-spec-language/FR-563, type: constrains }
  - { target: ix://agent-ix/filament-spec-language/FR-568, type: constrains }
  - { target: ix://agent-ix/filament-spec-language/FR-567, type: references }
  - { target: ix://agent-ix/filament-spec-language/ADR-035, type: depends_on }
  - { target: ix://agent-ix/filament-specification/FR-272, type: references }
---
# NFR-143: Qualify native backends on supported Linux hosts

## Statement

Qualification of a shipped JIT or AOT backend SHALL include interpreter
differential evidence on Linux x86_64 and aarch64, host-refusal evidence and
an audit of its unsafe and dependency boundary.

## Scope

Targets are x86_64-unknown-linux-gnu and aarch64-unknown-linux-gnu. The
evidence qualifies the actual candidate assembled by the Driver host under
FR-567, with corpus, lifecycle-matrix and parity run together. Native
analysis uses the Driver's sole public analysis operation through FSL's
production typed execution port; a required absent host retains FR-353's
preflight refusal before any part runs. The version binding remains
FR-567-AC-5's same-build equality and scratch-version control;
 a standalone library or fixture-generator run qualifies only its
own component. FSL owns no Driver/CG compile edge or subprocess substitute.
Qualification remains locally invoked under NFR-002; this requirement adds
no automatic CI trigger.

## Measurement and Evaluation

| Metric | Target | Threshold | Method |
| --- | --- | --- | --- |
| Supported Linux targets with complete candidate parity evidence | 2 | 2 | Test |
| Differential findings over the default 10000 generated units and applicable corpus | 0 | 0 | Test |
| Unsafe sites outside FR-568's admitted module or unaudited unsafe boundary invariants | 0 | 0 | Inspection |
| Resolved native-backend dependencies without an explicit licence disposition | 0 | 0 | Inspection |

## Verification

The candidate's evidence names the source revision, target, toolchain and
backend, the generator seed and compared scope, and existing FR-563 finding
totals. Its audit reads FR-568's confinement check and the current exec
safety contract, including recursive activations, caller-bound and cancellation
state lifetime,
immutable pools, signature conversion and code lifetime. The dependency
record is derived from the locked candidate graph and records sources,
versions, licences and their AGPL-3.0-or-later compatibility disposition;
it adds no second package-lock authority.

## Acceptance Criteria

| ID | Criteria | Verification |
| --- | --- | --- |
| NFR-143-AC-1 | Each target has a parity result over the default generated scope, recursive units, clause entries and extended coverage with zero findings and nonzero comparisons for every shipped backend. Driver-host real-generator AOT evidence is identified separately from FSL fixture-generator harness evidence; neither substitutes for the other or claims the complete candidate was qualified alone. | Test |
| NFR-143-AC-2 | On a hardened Linux host denying executable memory, JIT preparation retains the existing FR-294/FR-560 EnvironmentRefused behavior and the owner FR-272 diagnostic mapping; increasing prepare limits does not turn that host refusal into success. An allowing-host control executes the same entries. This criterion defines no new cause or payload. | Test |
| NFR-143-AC-3 | The candidate audit records every exec unsafe site and why its current invariants hold, and all resolved native-backend third-party licence dispositions. An unlisted unsafe site, unsafe code outside exec or an incompatible dependency fails qualification; prior evaluator-leaf-only evidence is not treated as coverage of Cranelift or AOT build dependencies. | Inspection |
| NFR-143-AC-4 | A deterministic differential fuzz campaign on each target runs checked recursive units, clauses, quantifiers, union cases, sequences and model access under varied limits and cancellation. Any mismatch, backend panic or invalid generated status fails the campaign and retains a reproducer with source, seed, entry, inputs, limits and both outcomes; reducing the reproducer preserves the difference. The recorded executed-case count is nonzero for every listed family, and a seeded deliberate backend defect is detected. | Test |

## Dependencies

FR-567 owns final host assembly and evidence binding. ADR-035 CG-2 and CG-3
own performance measurements and reopening the generator choice; passing
this requirement does not invent or replace those measurements.
