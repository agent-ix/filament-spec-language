---
id: FR-1062
title: "Stage plan-authority fixture constructor inputs"
type: FR
relationships:
  - target: "ix://agent-ix/filament-spec-language/FR-1060"
    type: "depends_on"
---
# FR-1062: Stage plan-authority fixture constructor inputs

## Description

When an FR-1060 corpus fixture selects plan authority, the consumer SHALL read
one closed constructor-input object and stage its complete listed byte closure
before invoking an owner. This fixture transport grants no authority and adds
no native-run operation.

## Inputs

The object has exactly these required members:

| Member | Constructor input |
| --- | --- |
| `fixture` | Literal `plan-authority`; this selects the bounded fixture, not a native operation. |
| `authority_limits` | Thirteen unsigned owner ceilings in the order input bytes, output bytes, depth, string bytes, population entries, positions, capture bindings, required sources, bundle components, replacements, conflicts, lineage children, visited fields. |
| `read_limits` | Six unsigned owner ceilings in the order bytes, nodes, edges, occurrences, diagnostics, work. |
| `order_bytes` | Canonical model-step order byte bound. |
| `budget` | Original work, logical storage and strict-read storage ceilings. |
| `locus` | Original reached-row index and literal `fsl_authority_selection` form for this bounded fixture. |
| `program` | Relative source-file path. |
| `models` | Array of relative complete SemanticIR document paths. |
| `progress` | Relative owner-defined progress-admission request path. |
| `events` | Relative event-lines path or explicit null. |
| `source` | Pair of original source authority and identity strings. |
| `checked_source` | Independent pair of checked source authority and identity strings. |
| `package` | Package library name for root emission. |
| `clause` | Authored temporal clause name for root emission. |
| `checked_claim` | Tuple of independent package name, existing structural NodeId object, existing CheckedOccurrence object, and clause name. |
| `target` | Tuple of counter name, unit name, width bits, existing ExactRational uncertainty, optional ExactRational maximum event rate, maximum reading gap, and activation capacity. |
| `agreement_horizon` | Unsigned event horizon for the existing timing-obligation settings; timestamp parameters are empty in this bounded fixture. |

Existing owner codecs govern structural nodes, occurrence roles and ordinals,
and exact rationals. Their domains and canonical spelling remain unchanged.
Compilation limits and cancellation are supplied by the executing caller.
The descriptor supplies explicit constructor arguments for observation limits,
validation caps, native budget and original reached-row locus. Every ceiling
is required, including zero; no owner maximum is silently substituted. The
consumer passes these original native values unchanged and does not replenish
the ledger. Mixed native-run/native-analyze requests, call input, or multiple
plan-authority descriptors are ingress failures.

## Behavior

The consumer SHALL reject duplicate JSON members and unknown members before
constructor decoding. The consumer SHALL supply every program, model, progress and optional event
path to the existing listed-input staging operation. That operation
owns duplicate-path, missing-provision and path-confinement checks.

The consumer SHALL construct the independent checked source and claim from
`checked_source` and `checked_claim`, without reading them back from the emitted
root. It SHALL admit the original model documents, emit the actual plan root
from original program bytes, target and timing settings, and invoke the actual
FR-1060 composition with the staged raw progress and event bytes. Model, root,
progress and authority refusals retain their owning typed payloads. This input
transport does not define an alternative semantic result or diagnostic schema.

## Outputs

A staged input closure and native constructor arguments for FR-1060. Completion
of staging is not semantic admission or successful qualification.

The consumer SHALL compare a complete fixture-owned observation while retaining
the actual typed owner result. This observation is not a native result or error
wire contract. Its required members are `owner` (`plan-authority`), the exact
native `variant`, its complete `payload`, and the caller's original `budget`.
The corpus expected disposition is the existing complete `value` disposition;
partial catalog-refusal selectors do not apply to this observation.

An admitted payload retains `original_source`, `package_bytes`, `order_bytes`,
`progress_bytes`, `association_bytes`, `checked_tick_period`, and
`checked_time_source`. Each byte provision is the unchanged original UTF-8
string, including canonical spelling and whitespace. The complete package
contains the emitted native plan and implementation graph. The checked tick
is explicit null or the original numerator and denominator decimal strings.
The time source retains the original model and structural model node, complete
dense/tick source including operation and period, unit and structural unit
node, time dimension, optional tick-operation key/span/anchor, original source
span and declared source, and every nominal unit-graph node. Each nominal node
retains complete key, form, source/model origin, dependencies and complete
native nominal payload, including owner, exact terms or conversion values. Existing node and
exact rational codecs govern these fields; no display label replaces identity.
Constructor-private package and progress capabilities remain typed until
comparison and are never serialized into trusted tokens.

The budget records every public ledger observation: `work_limit`,
`storage_limit`, `read_storage_limit`, `consumed` work/storage,
`read_storage_consumed`, nullable `last_success_delta` work/storage,
nullable `last_success_read_storage_delta`, nullable `first_unpaid` kind/amount,
nullable `first_unpaid_read_storage`, and nullable `first_unpaid_locus` complete
source variant/index/stage and form. Amounts whose native domain is u128 use
canonical decimal strings. Null is material and cannot be omitted.

For a supported negative, the consumer SHALL match the actual native variant
and retain every native payload field. Unit plan-authority refusals have null
payload; selection refusals retain their exact native selection condition.
Observation-authority errors retain native code, detail and every usage
counter; progress-admission errors additionally retain their exact native
stage, including an event line, and exact cause family. Strict-reader refusals
retain their complete existing native serialized payload. Native clock errors
retain code, node, occurrence, paid/attempted work and denial metadata. Budget
errors retain the actual complete denial, configured bound, consumption,
locus and pending outcome, as present on their original variant.

An owner payload without a complete supported comparison remains a comparison
tool failure; it cannot pass by matching a code, rendered debug text or outer
status. Catalog unavailability, host allocation failure and preparation failure
do not establish plan-authority admission. The report preserves the actual
observation and independent expected value, and the original typed result
remains alive until the completed comparison determines pass or fail.

## Acceptance Criteria

| ID | Criteria | Verification |
| --- | --- | --- |
| FR-1062-AC-1 | Unknown or duplicate members, omitted nullable events, malformed owner node/occurrence/rational values, missing or unlisted provisions and escaping paths fail before owner invocation. Every selected byte path reaches shared staging. | Test |
| FR-1062-AC-2 | Independent checked source and full claim node, role, ordinal and name are constructed from their original inputs. Root emission receives original source/program/models/target/settings and the caller's unchanged limits and cancellation handle. Changing the checked selection does not change root emission. | Test |
| FR-1062-AC-3 | Complete independent expected observations compare all original artifact bytes, source/time identity, optional fields and every budget counter. Mutating any nested expected field fails with the outer variant unchanged. Typed negative variant, phase, cause and complete payload mutations fail independently; an unmapped payload cannot qualify. | Test |
| FR-1062-AC-4 | The recognized owner fixture is outside function-entry parity and records NotSelected without an admitted function call. A neighboring genuine function remains admitted and compared; mixed or duplicate input provisions retain ingress refusal. This classification does not admit the fixture or qualify its corpus vector. | Test |

## Dependencies

- [FR-1060](FR-1060-qualify-admitted-runtime-authority-and-query-results.md):
  original owning admissions and native result preservation.
