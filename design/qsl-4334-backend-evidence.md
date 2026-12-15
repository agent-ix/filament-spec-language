# Backend replay and binding-export evidence

## Existing authorities

Binding decisions remain `fsl_package::export_bindings` (FR-307). The
checker identifies the elements each item references; the exporter returns
all missing keys with their model owners and keeps sibling results. A
partial abstraction declaration remains valid. Neither qualification nor
generation gains another relation checker.

Replay remains `fsl_command::replay_request::read` followed by
`fsl_replay::decode_replay_request` and `fsl_replay::replay` (FR-862,
FR-071, FR-098). Only an agreeing Witness replay is backend evidence.
Input replay, transcript parser controls and scripted providers are never
credited as an authentic backend run.

## Executable binding-export corpus seam

Add `tool/export-bindings` to the existing qualification subject table.
Its inputs are one listed source, listed Semantic IR model documents, and
one listed `input` file containing an ordered JSON array of the existing
`fsl_foundation::runtime_value_path_wire::OccurrenceWire` type. Source
identity and package naming follow the ordinary source-backed corpus
compiler (`agent-ix`, source path, package name `qualification`). Unknown,
duplicate and malformed input members and unsafe or unlisted paths use the
existing corpus intake refusals. The selection file is an array, not a new
native command request format.

The adapter uses the public spine parse/select/check/package sequence
already used by the runtime corpus adapter, with the caller's original
stage limits and cancellation. It decodes the shared occurrence wires and
calls the production exporter once for the complete ordered selection.
It does not route a backend, evaluate a claim or generate implementation
code. Source/check/emission failures retain their existing typed outcome.

The compared value is `{items: [...]}`. Each item retains its occurrence
through `OccurrenceWire`; a bound row contains `status: bound` and every
binding in exporter order, while a refused row contains `status: refused`,
the original catalog code, `missing-name`, and every missing element with
its model identity. Binding projections retain lexical Rust paths, fields,
receiver and parameters; declaration keys retain their original package
and node, and frame keys retain declaring type plus operation. Unknown-item
refusals retain their requested occurrence. Internal faults remain tool
failures. The projection serializes existing decisions; it computes no
binding decision. Expected values remain independently authored corpus
data, compared in full.

## Controls

The ConfigVersion construction reuses the existing source/domain fixture
and adds `bump`. Select its value-validity occurrence and ParentOrder's
claim occurrence together. With object and population bindings both are
bound. With the object-only relation bump retains the same object binding,
while ParentOrder names exactly `config_history` and
`example/config-version`, with no bindings. Reordering or repeating
selectors preserves corresponding ordered results; an unknown occurrence
does not change siblings. A pure item with no referenced model element
remains bound with an empty set. Full-output expected mutations must fail
qualification even when the outer row status remains unchanged.

Replay controls reuse the existing request-file fixture and Witness reader,
checking malformed transcript, verdict disagreement and substituted
source/subject identity without replacing the replay executor. Authentic
Kani frame playback must come from the existing Codegen Twin producer;
no handcrafted harness or copied producer is added to FSL.

## Delivery boundary

The FSL PR is reviewed on explicitly labelled current-source library and
qualification controls. Public command captures and their standard vectors
follow on the first Driver cohort containing the landed FSL change; the
ticket remains open for that capture. No Driver pin or separate Driver
artifact is changed here. Verus implementation emission and its own
unmapped-element guard remain owned by IR-32 in the codegen lane.
