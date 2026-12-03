# QSL-4140 native-generate lifecycle design

## Boundary

The driver owns the public `generate` operation, request-document and CLI
handling, package lowering, FR-290 candidate selection, and the Codegen call.
FSL owns a reusable lifecycle adapter in `fsl-command`. The adapter admits the
native-generate request, preserves request order and per-item typed
settlements, applies the FSL request limits and cancellation rules, builds the
FR-331 artifact/outcome document, writes it canonically, and strict-reads it
through the FR-286 outcome reader. The driver implements an executor trait
defined by FSL. FSL has no production dependency on Codegen or the driver.
The optional `output` directory belongs to this language lifecycle too: the
driver CLI passes the path but writes no artifact files.

The driver prepares the complete ordered selection plan before the adapter
dispatches any generation call. For each item it applies FR-290 to the
requested kind/backend first; only after FR-290 selects exactly one backend
does the driver test whether that backend can generate the requested target.
The plan preserves the request index, resolved claim identity and source
locus, requested kind and target, required flag, selected backend (or the
typed selection settlement), and request order. FSL does not reselect or
retry a backend.

## FSL executor seam

The lifecycle API is FSL-owned and uses no Codegen or driver types. Its
executor has two phases so the driver's lowering and FR-290 selection for all
items finish before target dispatch begins:

```rust,ignore
pub trait GenerateExecutor {
    type Prepared;

    fn prepare(
        &mut self,
        request: &GenerateRequest,
        cancel: &Cancel,
    ) -> Result<(Self::Prepared, Vec<GenerateSelection>, Vec<Value>), GenerateSettlement>;

    fn generate_item(
        &mut self,
        prepared: &mut Self::Prepared,
        request_index: usize,
        item: &GenerateRequestItem,
        backend: &str,
    ) -> GenerateExecution;
}

pub fn generate<E: GenerateExecutor>(
    document: Value,
    executor: &mut E,
    limits: GenerateLimits,
    output: Option<&Path>,
    cancel: &Cancel,
) -> Result<GenerateResult, GenerateRunFailure>;
```

`GenerateRequest`, `GenerateSelection`, `GenerateRequestItem`,
`GenerateArtifact`, `GenerateExecution`, and all settlement types are FSL-owned.
FSL reads and admits the request, then calls `prepare` once; the driver handles
source/package reading and lowering and returns the complete ordered FR-290
selection dispositions with its prepared state. Artifact records carry the
FR-331 kind, identity, exact bytes and source-map entries; FSL supplies the
`request_index` and writes the `filament-outcome/1` wire shape. The driver
returns artifacts only to the callback; it does not write the outcome document
or target directory itself. `generate_bytes` is the byte-slice entry point and
uses the same admission path.
The driver polls the same cancellation token wherever source admission,
lowering or FR-290 selection charges its own work budget.

## Limits, cancellation and atomicity

FR-834 does not assign a finer unit to generation work. One dispatched
item-target executor call is therefore one `generate.work_units` unit. The
adapter charges that unit and polls cancellation immediately before dispatch,
then polls again when the callback returns and immediately before the separate
output-byte charge. A denied work-unit charge or
cancellation settles the current item incomplete, with no artifacts from
that item. The callback's returned bytes remain private until the post-call
cancellation check, a cancellation poll immediately before the separate
`generate.output_bytes` charge, and the exact aggregate output-byte charge pass.
Only then may the adapter include those artifacts in the result. A denied
output-byte charge likewise settles the current item incomplete without any
artifact from it. Completed earlier item settlements and artifacts remain in
the outcome, as FR-834 requires, but an `--output` directory is staged and
committed only after the entire run and strict outcome readback are ready. An
existing file, directory or symlink at the target is refused before generation
and left untouched. The lifecycle writes each artifact once under its
request-index/artifact-index path, then atomically renames its sibling staging
directory into place with no-replace semantics. A write failure returns a
strict internal-failure outcome, exit 30 and an `output-failure` diagnostic.
It removes staging on refusal, incomplete, cancellation or write failure; a
partial target directory is never exposed. The CLI only passes `--output` and
prints the outcome.

## FR-280 clarification

FR-280 keeps ownership of the public operation with the driver and names the
FSL adapter as the reusable lifecycle boundary. Its new AC-12 checks the
FSL-owned trait/type boundary, ordered pre-dispatch selection, one charged
unit per item-target call, pre/post cancellation polling, exact output-byte
accounting before publication, no artifacts for the stopped item, and the
absence of a Codegen/driver dependency in the FSL crate graph.
