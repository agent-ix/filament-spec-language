// SPDX-License-Identifier: AGPL-3.0-or-later
//! Source admission, package equality and private resumption for FR-282.

use crate::certificate::source::SourcePhase;
use filament_exact::node_wire::node_key_from_text;
use filament_exact::Cancel;
use filament_exact::{Bounds, Stop, StorageBudget};
use fsl_eval::simulation::model::PopulationUniverse;
use fsl_foundation::node_wire::node_key_to_json;
use fsl_foundation::source::Source;
use fsl_foundation::SourceIdentity;
use fsl_package_base::ObligationIdentity;
use fsl_replay_base::{
    identity::DefinitionSourceRef,
    request::{ByteProvision, ByteProvisionExt as _, ReplayPackage},
};
use fsl_replay_certificate_check::probability_certificate::{
    bind_claim, poll_cancel, refuse_foreign_claim, CertificateRole,
    ExactProbabilityCertificateCheck, ProbabilityCheckSubject, ProbabilityDocumentError,
    ProbabilityPackageRequest, ProbabilitySourceError, ProbabilitySourceLimits,
    ProbabilitySourceRequest, ProbabilitySubjectInput,
};
use fsl_replay_spine::spine::{self, ParseRequest, SourceComponent};
use fsl_semantics::model::{intake::ModelPackageInput, observation::DocumentRef};
use ix_trace_rs::implements;
use serde_json::value::RawValue;
use std::collections::BTreeMap;
use std::ops::ControlFlow;

#[derive(Clone, Copy, PartialEq, Eq)]
pub(crate) enum ProbabilityRoute {
    Source,
    Package,
    Wire,
}

pub(crate) struct ProbabilityInputs<'a> {
    pub(crate) route: ProbabilityRoute,
    pub(crate) provision: &'a ByteProvision,
    pub(crate) packages: &'a ModelPackageInput,
    pub(crate) item: ObligationIdentity,
    pub(crate) initial: Vec<DocumentRef>,
    pub(crate) universes: Vec<PopulationUniverse>,
    pub(crate) certificate: &'a [u8],
    pub(crate) role: CertificateRole,
}

/// Original source and subject inputs retained across compilation.
///
/// A frontend cannot select a writer, including one that fills the first
/// output slot with a different, genuinely emitted package (FR-282-AC-20).
///
/// ```compile_fail,E0624
/// use fsl_replay_engine::probability_certificate::{
///     check_probability_certificate_package, ProbabilityPreparation, SourcePhase,
/// };
/// use fsl_replay_certificate_check::probability_certificate::ProbabilitySourceError;
/// use fsl_replay_spine::spine::SourceWriter;
/// fn substitute<W: SourceWriter>(request: ProbabilityPreparation<'_>) -> Result<(), ProbabilitySourceError> {
///     let compiled = request.compile::<W>()?;
///     let _ = check_probability_certificate_package(SourcePhase::Compiled(compiled))?;
///     Ok(())
/// }
/// ```
pub struct ProbabilityPreparation<'a> {
    pub(crate) checked_for_emission: Option<spine::CheckedUnit>,
    pub(crate) parsed: spine::ParsedUnitSource,
    pub(crate) models: spine::AdmittedModels,
    pub(crate) package_name: String,
    pub(crate) limits: ProbabilitySourceLimits,
    pub(crate) cancel: &'a Cancel,
    pub(crate) emitted: Option<&'a [u8]>,
    inputs: ProbabilityInputs<'a>,
    held: Option<HeldCertificate>,
    resolved: Option<Vec<u8>>,
}

/// Source compilation retained with the exact inputs the checker admitted.
pub struct CompiledProbability<'a> {
    pub(crate) request: ProbabilityPreparation<'a>,
    pub(crate) checked: spine::CheckedUnit,
    pub(crate) emission: Option<spine::EmittedUnit>,
}

impl ProbabilityPreparation<'_> {
    fn check_owner(&self, checked: &spine::CheckedUnit) -> Result<(), ProbabilitySourceError> {
        if let (Some(_), Some(model)) = (&self.held, self.inputs.item.model()) {
            let graph = checked.package().checker_record();
            if graph.owning_model(self.inputs.item.node()) != Some(model.as_str()) {
                return Err(ProbabilityDocumentError::IdentityMismatch.into());
            }
        }
        Ok(())
    }
}

/// A probability verdict or a request for the next source operation.
pub type ProbabilityVerdict<'a> = Result<
    ControlFlow<ExactProbabilityCertificateCheck, ProbabilityPreparation<'a>>,
    ProbabilitySourceError,
>;

/// Admit the source identity and check the certificate against its compilation.
#[implements("FR-282-AC-11")]
pub fn check_probability_certificate_source<'a>(
    step: SourcePhase<
        (
            &fsl_cst::ParserContext,
            ProbabilitySourceRequest<'a>,
            ProbabilitySourceLimits,
            &'a Cancel,
        ),
        CompiledProbability<'a>,
    >,
) -> ProbabilityVerdict<'a> {
    match step {
        SourcePhase::Input((parser, request, limits, cancel)) => {
            prepare_probability_source(parser, request, limits, cancel).map(ControlFlow::Continue)
        }
        SourcePhase::Compiled(compiled) => check_recompiled(compiled, ProbabilityRoute::Source),
    }
}

/// Reconstruct the named package and require its exact bytes before checking.
#[implements("FR-282-AC-1")]
pub fn check_probability_certificate_package<'a>(
    step: SourcePhase<
        (
            &fsl_cst::ParserContext,
            ProbabilityPackageRequest<'a>,
            ProbabilitySourceLimits,
            &'a Cancel,
        ),
        CompiledProbability<'a>,
    >,
) -> ProbabilityVerdict<'a> {
    match step {
        SourcePhase::Input((parser, request, limits, cancel)) => {
            prepare_probability_package(parser, request, limits, cancel).map(ControlFlow::Continue)
        }
        SourcePhase::Compiled(compiled) => check_recompiled(compiled, ProbabilityRoute::Package),
    }
}

/// Admit source and select domain models before the producer prepares the graph.
#[implements("FR-282-AC-11")]
fn prepare_probability_source<'a>(
    parser_context: &fsl_cst::ParserContext,
    request: ProbabilitySourceRequest<'a>,
    limits: ProbabilitySourceLimits,
    cancel: &'a Cancel,
) -> Result<ProbabilityPreparation<'a>, ProbabilitySourceError> {
    prepare_source(
        ProbabilitySourceEvidence {
            parser_context,
            source_ref: request.source,
            expected_source: request.expected_source,
            package_name: request.package_name,
        },
        ProbabilityInputs {
            route: ProbabilityRoute::Source,
            provision: request.provision,
            packages: request.packages,
            item: request.item.clone(),
            initial: request.initial,
            universes: request.universes,
            certificate: request.certificate,
            role: request.role,
        },
        None,
        limits,
        cancel,
    )
}

/// Read the source identity from the supplied package before compilation.
#[implements("FR-282-AC-1")]
fn prepare_probability_package<'a>(
    parser_context: &fsl_cst::ParserContext,
    request: ProbabilityPackageRequest<'a>,
    limits: ProbabilitySourceLimits,
    cancel: &'a Cancel,
) -> Result<ProbabilityPreparation<'a>, ProbabilitySourceError> {
    prepare_package(
        parser_context,
        request.package,
        request.package_name,
        ProbabilityInputs {
            route: ProbabilityRoute::Package,
            provision: request.provision,
            packages: request.packages,
            item: request.item.clone(),
            initial: request.initial,
            universes: request.universes,
            certificate: request.certificate,
            role: request.role,
        },
        limits,
        cancel,
    )
}

#[implements("FR-282-AC-1", "FR-282-AC-12")]
pub(crate) fn prepare_package<'a>(
    parser_context: &fsl_cst::ParserContext,
    bytes: &'a [u8],
    package_name: Option<&str>,
    request: ProbabilityInputs<'a>,
    limits: ProbabilitySourceLimits,
    cancel: &'a Cancel,
) -> Result<ProbabilityPreparation<'a>, ProbabilitySourceError> {
    let ceiling = limits
        .spine
        .model
        .intake
        .input_bytes
        .max(limits.observation.document_bytes);
    let package =
        ReplayPackage::read(bytes, ceiling).map_err(ProbabilitySourceError::PackageRead)?;
    let (name, sources) = package
        .name_and_sources()
        .map_err(|error| ProbabilitySourceError::Package(Box::new(error)))?;
    if let Some(requested) = package_name.filter(|requested| *requested != name) {
        return Err(ProbabilitySourceError::PackageName {
            requested: requested.to_owned(),
            actual: name,
        });
    }
    let [source] = sources.as_slice() else {
        return Err(ProbabilitySourceError::PackageSources(sources.len()));
    };
    let source_bytes = request
        .provision
        .get(source)
        .ok_or(ProbabilitySourceError::SourceMismatch)?;
    let identity = SourceIdentity::new(source.authority(), source.identity());
    let text = Source::read_typed(
        identity.clone(),
        source.identity(),
        source_bytes,
        limits.spine.source.source_bytes,
    )
    .map_err(|refusal| ProbabilitySourceError::Source {
        cause: refusal.cause,
        error: Box::new(refusal.error),
        byte_bound: limits.spine.source.source_bytes,
        byte_length: source_bytes.len(),
    })?;
    let expected = SourceComponent {
        authority: identity.authority,
        identity: identity.identity,
        content: text.text().to_owned(),
    };
    prepare_source(
        ProbabilitySourceEvidence {
            parser_context,
            source_ref: source,
            expected_source: &expected,
            package_name: &name,
        },
        request,
        Some(bytes),
        limits,
        cancel,
    )
}

/// Borrowed source identity and spelling checked before certificate compilation.
struct ProbabilitySourceEvidence<'parser, 'source, 'expected, 'name> {
    parser_context: &'parser fsl_cst::ParserContext,
    source_ref: &'source DefinitionSourceRef,
    expected_source: &'expected SourceComponent,
    package_name: &'name str,
}

#[implements("FR-282-AC-11", "FR-282-AC-12")]
fn prepare_source<'a>(
    evidence: ProbabilitySourceEvidence<'_, '_, '_, '_>,
    request: ProbabilityInputs<'a>,
    emitted: Option<&'a [u8]>,
    limits: ProbabilitySourceLimits,
    cancel: &'a Cancel,
) -> Result<ProbabilityPreparation<'a>, ProbabilitySourceError> {
    let ProbabilitySourceEvidence {
        parser_context,
        source_ref,
        expected_source,
        package_name,
    } = evidence;
    // A certificate an analyze result carries holds its node ids as index
    // segments of the emitted package (FSpec FR-322); it resolves against the
    // graph of the package the request names, or, for a source request, of the
    // package the byte provision recompiles to.
    let held = HeldCertificate::read(request.certificate);
    let mut resolved = None;
    if let (Some(held), Some(emitted)) = (&held, emitted) {
        let bounds = fsl_replay_spine::route::route_bounds(limits.scalar, cancel);
        let ctx =
            fsl_replay_spine::route::route_ctx(&bounds, filament_eval::StorageLimits::default());
        resolved = Some(held.resolve(emitted, &request.item, limits, &bounds, ctx.builder())?);
    }
    let document = resolved.as_deref().unwrap_or(request.certificate);
    // Refuse a foreign claim before compiler/model work as well as enumeration.
    if held.is_none() || resolved.is_some() {
        refuse_foreign_claim(
            document,
            &claimed(&request.item, held.is_some()),
            limits,
            cancel,
        )?;
    }
    // The profile admits one initial state, but only for a subject with an
    // initial state and an instance (FR-201 "Instancing outcomes"): several
    // are refused once the subject is admitted and found to have both.

    let bytes = request
        .provision
        .get(source_ref)
        .ok_or(ProbabilitySourceError::SourceMismatch)?;
    let identity = SourceIdentity::new(source_ref.authority(), source_ref.identity());
    let source = Source::read_typed(
        identity.clone(),
        source_ref.identity(),
        bytes,
        limits.spine.source.source_bytes,
    )
    .map_err(|refusal| ProbabilitySourceError::Source {
        cause: refusal.cause,
        error: Box::new(refusal.error),
        byte_bound: limits.spine.source.source_bytes,
        byte_length: bytes.len(),
    })?;
    let actual = SourceComponent {
        authority: identity.authority.clone(),
        identity: identity.identity.clone(),
        content: source.text().to_owned(),
    };
    if actual != *expected_source {
        return Err(ProbabilitySourceError::SourceMismatch);
    }
    let document_ceiling = limits
        .spine
        .model
        .intake
        .input_bytes
        .max(limits.observation.document_bytes);
    for bytes in request.provision.documents() {
        let actual = u64::try_from(bytes.len()).unwrap_or(u64::MAX);
        if actual > document_ceiling {
            return Err(ProbabilitySourceError::ProvisionLimit {
                setting: "provision.input_bytes",
                bound: document_ceiling,
                actual,
            });
        }
    }
    for (identity, _) in request.packages.iter() {
        let actual = request.packages.source_bytes(identity).unwrap_or_default();
        if actual > limits.spine.model.intake.input_bytes {
            return Err(ProbabilitySourceError::ProvisionLimit {
                setting: "intake.input_bytes",
                bound: limits.spine.model.intake.input_bytes,
                actual,
            });
        }
    }
    let packages = request.packages;
    let parsed = spine::parse_with_context(
        &ParseRequest {
            source: &identity,
            path: source_ref.identity(),
            bytes,
        },
        limits.spine.source,
        cancel,
        parser_context,
    )
    .map_err(|failure| ProbabilitySourceError::Compile(Box::new(failure)))?
    .into_value();
    if !parsed.unit().selections().imports.is_empty() {
        return Err(ProbabilityDocumentError::Unsupported.into());
    }
    let bounds = fsl_replay_spine::route::route_bounds(limits.scalar, cancel);
    let ctx = fsl_replay_spine::route::route_ctx(&bounds, filament_eval::StorageLimits::default());
    let models = spine::select(
        &parsed,
        packages,
        limits.spine.model,
        &bounds,
        ctx.builder(),
    )
    .map_err(|failure| ProbabilitySourceError::Compile(Box::new(failure)))?
    .into_value();
    Ok(ProbabilityPreparation {
        checked_for_emission: None,
        parsed,
        models,
        package_name: package_name.to_owned(),
        limits,
        cancel,
        emitted,
        inputs: request,
        held,
        resolved,
    })
}

/// Confirm package bytes and claim ownership, then admit and check the document.
#[implements("FR-282-AC-1", "FR-282-AC-11")]
#[implements("FR-282-AC-20")]
pub(crate) fn check_recompiled<'a>(
    compiled: CompiledProbability<'a>,
    route: ProbabilityRoute,
) -> ProbabilityVerdict<'a> {
    // A source-only admission cannot stand in for package byte comparison
    // or for the identity selected by the replay wire.
    if compiled.request.inputs.route != route {
        return Err(ProbabilitySourceError::PackageMismatch);
    }
    let CompiledProbability {
        mut request,
        checked,
        emission,
    } = compiled;
    if let Some(emitted) = request.emitted {
        let recompiled = emission
            .as_ref()
            .ok_or(ProbabilitySourceError::PackageMismatch)?;
        if recompiled.package().bytes() != emitted {
            return Err(ProbabilitySourceError::PackageMismatch);
        }
        request.check_owner(&checked)?;
    } else if emission.is_none() {
        request.check_owner(&checked)?;
        if request.held.is_some() {
            // Source identities must match before requesting the held package bytes.
            request.checked_for_emission = Some(checked);
            return Ok(ControlFlow::Continue(request));
        }
    }
    check_document(request, checked, emission).map(ControlFlow::Break)
}

#[implements("FR-282-AC-1", "FR-282-AC-11", "FR-201-AC-85", "FR-201-AC-86")]
fn check_document(
    request: ProbabilityPreparation<'_>,
    checked: spine::CheckedUnit,
    emission: Option<spine::EmittedUnit>,
) -> Result<ExactProbabilityCertificateCheck, ProbabilitySourceError> {
    let limits = request.limits;
    let cancel = request.cancel;
    let ProbabilityPreparation {
        inputs: request,
        held,
        mut resolved,
        emitted,
        ..
    } = request;
    let several_initial = request.initial.len() > 1;
    let bounds = fsl_replay_spine::route::route_bounds(limits.scalar, cancel);
    let mut ctx =
        fsl_replay_spine::route::route_ctx(&bounds, filament_eval::StorageLimits::default());
    if let (Some(held), None, None) = (&held, emitted, &resolved) {
        let recompiled = emission
            .as_ref()
            .ok_or(ProbabilitySourceError::PackageMismatch)?;
        resolved = Some(held.resolve(
            recompiled.package().bytes(),
            &request.item,
            limits,
            &bounds,
            ctx.builder(),
        )?);
        refuse_foreign_claim(
            resolved.as_deref().unwrap_or_default(),
            &claimed(&request.item, true),
            limits,
            cancel,
        )?;
    }
    let certificate = resolved.as_deref().unwrap_or(request.certificate);
    let claims = checked.package().checked().probabilistic_model().claims();
    bind_claim(claims, &claimed(&request.item, held.is_some()), cancel)
        .map_err(ProbabilityDocumentError::from)?;
    let snapshots = request.provision.snapshots();
    let subject = ProbabilityCheckSubject::from_checked(
        checked.package(),
        ProbabilitySubjectInput {
            packages: request.packages,
            snapshots: &snapshots,
            initial: request.initial,
            universes: request.universes,
            limits: fsl_eval::simulation::model::SubjectRunLimits {
                normalization: limits.spine.model,
                observation: limits.observation,
                expansion: limits.expansion,
                emit: limits.spine.package.emit(),
            },
        },
        &mut ctx,
    );
    poll_cancel(cancel).map_err(ProbabilityDocumentError::from)?;
    let subject = subject.map_err(ProbabilitySourceError::Subject)?;
    if several_initial {
        let check_bounds =
            fsl_replay_certificate_check::probability_certificate::ProbabilityBounds::new(
                &limits.document,
                cancel,
            );
        let work = fsl_replay_certificate_check::probability_certificate::ProbabilityCheck::start(
            &check_bounds,
        );
        if let Some(outcome) = subject.instancing(
            claims,
            &claimed(&request.item, held.is_some()),
            cancel,
            &work,
        )? {
            return Ok(outcome);
        }
        return Err(ProbabilityDocumentError::Unsupported.into());
    }
    subject
        .check_document_as(
            claims,
            &claimed(&request.item, held.is_some()),
            certificate,
            request.role,
            limits.document,
            cancel,
        )
        .map_err(Into::into)
}

/// A certificate document in the form an analyze result writes: its identity
/// names the owning model, and its node ids are index segments of an emitted
/// package (FSpec FR-322 "Operand index segments"), except each identity's
/// `node_id`, which is the structural id (FSpec FR-412).
struct HeldCertificate {
    /// The document without its identities' `node_id` members.
    document: serde_json::Value,
    /// Each identity's JSON pointer and written `node_id`.
    node_ids: Vec<(String, Box<RawValue>)>,
}

/// `written`, a certificate object, as JSON with the `node_id` of its
/// identity moved to `node_ids`. That id nests as deeply as the claim's term,
/// past serde_json's recursion limit, so it stays text until the iterative
/// node reader reads it. `parts` is how many levels of conditional members
/// below `written` hold identities of their own.
#[ix_trace_rs::string_edge]
fn detach_node_ids(
    written: &RawValue,
    at: &str,
    parts: u8,
    node_ids: &mut Vec<(String, Box<RawValue>)>,
) -> Option<serde_json::Value> {
    type Members = BTreeMap<String, Box<RawValue>>;
    let members: Members = serde_json::from_str(written.get()).ok()?;
    let mut object = serde_json::Map::new();
    for (name, member) in members {
        let value = match name.as_str() {
            "identity" => {
                let mut identity: Members = serde_json::from_str(member.get()).ok()?;
                if let Some(node_id) = identity.remove("node_id") {
                    node_ids.push((format!("{at}/identity"), node_id));
                }
                serde_json::to_value(identity).ok()?
            }
            "conditional" | "numerator" | "denominator" | "post" | "reset"
                if parts > 0 && member.get().starts_with('{') =>
            {
                detach_node_ids(&member, &format!("{at}/{name}"), parts - 1, node_ids)?
            }
            _ => serde_json::from_str(member.get()).ok()?,
        };
        object.insert(name, value);
    }
    Some(serde_json::Value::Object(object))
}

impl HeldCertificate {
    /// The document, when an index segment `{"node": i}` appears anywhere in it
    /// or its identity names a model: the form an analyze result writes.
    fn read(bytes: &[u8]) -> Option<Self> {
        let mut node_ids = Vec::new();
        // Two levels: `conditional`, then the part it names.
        let value = detach_node_ids(serde_json::from_slice(bytes).ok()?, "", 2, &mut node_ids)?;
        let mut held = !value["identity"]["model"].is_null();
        let mut pending = vec![&value];
        while let Some(current) = pending.pop() {
            match current {
                serde_json::Value::Object(object) => {
                    held |=
                        object.len() == 1 && object.get("node").is_some_and(|node| node.is_u64());
                    pending.extend(object.values());
                }
                serde_json::Value::Array(items) => pending.extend(items.iter()),
                _ => {}
            }
        }
        held.then_some(Self {
            document: value,
            node_ids,
        })
    }

    /// The document with every held node id resolved against `package`'s
    /// graph, written as canonical structural bytes. An identity's `node_id`
    /// is read as the structural id it is, so a held one is refused.
    /// Every identity, a conditional part's included, must name the model
    /// the request names; the checker derives the claim itself and its
    /// document names no model, so the resolved bytes carry none.
    fn resolve(
        &self,
        package: &[u8],
        item: &ObligationIdentity,
        limits: ProbabilitySourceLimits,
        bounds: &Bounds,
        storage: &StorageBudget,
    ) -> Result<Vec<u8>, ProbabilityDocumentError> {
        let native = limits
            .spine
            .imports
            .native_join_budget(bounds)
            .with_execution(bounds, storage);
        let identity = filament_semantic_value::identity_limits::IdentityLimits::default();
        let graph = fsl_package_base::wire_id::WireGraph::read_package_bytes_accounted(
            package,
            &native,
            identity,
            bounds.cancel(),
        )
        .map_err(graph_error)?;
        let mut structural = graph
            .structural_value_accounted(&self.document, &native, identity, bounds.cancel())
            .map_err(graph_error)?;
        // An identity nests as deeply as its text says, so the value that
        // holds it is encoded and released without recursion.
        let written = self
            .restore_identities(&mut structural, item, bounds, storage)
            .and_then(|()| {
                filament_canonical::to_vec(&structural, filament_canonical::Limits::new(u64::MAX))
                    .map_err(|_| ProbabilityDocumentError::Malformed)
            });
        filament_canonical::drop_value(structural);
        written
    }

    /// Put each identity's `node_id` back into `structural`, and replace the
    /// model it names, which must be `item`'s, with null.
    fn restore_identities(
        &self,
        structural: &mut serde_json::Value,
        item: &ObligationIdentity,
        bounds: &Bounds,
        storage: &StorageBudget,
    ) -> Result<(), ProbabilityDocumentError> {
        let model = item.model().map(|model| model.as_str());
        let model = model.map_or(serde_json::Value::Null, serde_json::Value::from);
        for (at, written) in &self.node_ids {
            let identity = structural
                .pointer_mut(at)
                .and_then(serde_json::Value::as_object_mut)
                .ok_or(ProbabilityDocumentError::Malformed)?;
            if identity.get("model") != Some(&model) {
                return Err(ProbabilityDocumentError::IdentityMismatch);
            }
            identity.insert("model".to_owned(), serde_json::Value::Null);
            let node_id = node_key_from_text(written.get(), bounds, storage)
                .and_then(|key| node_key_to_json(&key, bounds, storage))
                .map_err(stop_error)?;
            identity.insert("node_id".to_owned(), node_id);
        }
        Ok(())
    }
}

/// A held document whose text is not a node identity is malformed; a limit,
/// cancellation or physical stop is carried as the kernel stop it is.
fn stop_error(stop: Stop) -> ProbabilityDocumentError {
    match stop {
        Stop::Semantic(_) => ProbabilityDocumentError::Malformed,
        stop => ProbabilityDocumentError::Kernel(Box::new(stop)),
    }
}

/// A graph read of the held package: its cancellation and kernel stops are
/// carried, any other refusal leaves the held document malformed.
fn graph_error(error: fsl_package_base::wire_id::WireGraphError) -> ProbabilityDocumentError {
    use fsl_package_base::wire_id::{
        StructuralKeyMaterializationError as Materialization, WireGraphError,
        WireGraphPreparationError as Preparation, WireIdError,
    };
    match error {
        WireGraphError::Cancelled(cause) => ProbabilityDocumentError::Cancelled(cause),
        WireGraphError::Materialization(Materialization::Stopped { stop, .. })
        | WireGraphError::Materialization(Materialization::Wire(WireIdError::Stopped(stop)))
        | WireGraphError::Preparation(Preparation::Stopped(stop)) => stop_error(stop),
        _ => ProbabilityDocumentError::Malformed,
    }
}

/// The identity the checker derives for the claim: the requested node and
/// ordinal, and no model when the certificate is a resolved held document.
fn claimed(item: &ObligationIdentity, held: bool) -> ObligationIdentity {
    if held {
        ObligationIdentity::new(item.node().clone(), None, item.ordinal())
    } else {
        item.clone()
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use ix_trace_rs::trace;

    const PACKAGE: &[u8] = br#"{"semantic_graph":{"nodes":[
        {"node_id":{"package":"own","path":["leaf"],"ordinal":0}},
        {"node_id":{"package":"own","path":["wrap"],"ordinal":0}}]}}"#;

    /// Operands nested far past what a small stack can recurse over.
    const HOSTILE_DEPTH: usize = 50_000;

    /// A structural id, `depth` operands nested, in canonical member order.
    fn nested(depth: usize) -> String {
        let open = r#"{"ordinal":0,"package":"own","path":["application","#.repeat(depth);
        let leaf = r#"{"ordinal":0,"package":"own","path":["leaf"]}"#;
        format!("{open}{leaf}{}", "]}".repeat(depth))
    }

    /// The written form of a certificate under model `m` and one conditional
    /// part under `part_model`, both naming the claim `node_id`, with one held
    /// operand elsewhere.
    fn written(node_id: &str, part_model: &str) -> String {
        let identity = |model| format!(r#"{{"model":"{model}","node_id":{node_id},"ordinal":0}}"#);
        let (top, part) = (identity("m"), identity(part_model));
        format!(
            r#"{{"conditional":{{"mode":"ratio","numerator":{{"identity":{part}}}}},"identity":{top},"reward":{{"ordinal":0,"package":"own","path":["wrap",{{"node":0}}]}}}}"#
        )
    }

    fn item(node_id: &str) -> ObligationIdentity {
        ObligationIdentity::new(
            node_key_from_text(
                node_id,
                fsl_replay_base::test_support::fixture_bounds(),
                fsl_replay_base::test_support::fixture_storage(),
            )
            .expect("a structural id"),
            Some(fsl_package_base::obligation_identity::ModelIdentity::new(
                "m".to_owned(),
            )),
            0,
        )
    }

    fn resolve(
        document: &str,
        item: &ObligationIdentity,
    ) -> Result<String, ProbabilityDocumentError> {
        let held = HeldCertificate::read(document.as_bytes()).expect("the held form");
        let limits = ProbabilitySourceLimits {
            spine: fsl_replay_base::limits::spine_limits::SpineLimits::default(),
            observation: fsl_semantics::model::observation::ObservationLimits {
                document_bytes: u64::MAX,
                objects_per_document: u64::MAX,
                values_per_document: u64::MAX,
                post_state: Default::default(),
            },
            expansion: fsl_eval::simulation::model::ExpansionLimits {
                max_candidates: u64::MAX,
            },
            scalar: fsl_replay_base::test_support::scalar_limits(),
            document: fsl_replay_base::probability_certificate::document::vocabulary::ProbabilityDocumentLimits {
                bytes: u64::MAX,
                storage_bytes: u64::MAX,
                states: usize::MAX,
                edges: usize::MAX,
                scalar_bits: u64::MAX,
                state_edge_visits: u64::MAX,
            },
        };
        held.resolve(
            PACKAGE,
            item,
            limits,
            fsl_replay_base::test_support::fixture_bounds(),
            fsl_replay_base::test_support::fixture_storage(),
        )
            .map(|bytes| String::from_utf8(bytes).expect("UTF-8"))
    }

    /// FR-621-AC-16: a written certificate whose structural identity nests
    /// past serde_json's recursion limit is read as the held form and
    /// resolved without recursing once per level: its held ids resolve, each
    /// identity's node id is kept as written and each model is null.
    #[trace("TC-3154", "FR-621-AC-16")]
    #[test]
    fn a_deeply_nested_certificate_identity_resolves() {
        let check = || {
            let node_id = nested(HOSTILE_DEPTH);
            let document = written(&node_id, "m");
            assert!(serde_json::from_str::<serde_json::Value>(&document).is_err());
            let resolved = resolve(&document, &item(&node_id)).expect("the document resolves");
            let identity = format!(r#"{{"model":null,"node_id":{node_id},"ordinal":0}}"#);
            assert!(resolved.contains(&format!(r#","identity":{identity},"#)));
            assert!(resolved.contains(&format!(r#""numerator":{{"identity":{identity}}}"#)));
            assert!(resolved.contains(&format!(
                r#""reward":{{"ordinal":0,"package":"own","path":["wrap",{}]}}"#,
                nested(0)
            )));
        };
        std::thread::Builder::new()
            .stack_size(512 * 1024)
            .spawn(check)
            .expect("a thread starts")
            .join()
            .expect("the check passes");
    }

    /// FR-621-AC-16: a conditional part names the request's model too.
    #[trace("TC-3154", "FR-621-AC-16")]
    #[test]
    fn a_conditional_part_naming_another_model_is_refused() {
        let node_id = nested(0);
        assert!(matches!(
            resolve(&written(&node_id, "other"), &item(&node_id)),
            Err(ProbabilityDocumentError::IdentityMismatch)
        ));
    }

    /// FR-621-AC-16: a certificate identity is the structural id, so one
    /// written with an index segment is refused.
    #[trace("TC-3154", "FR-621-AC-16")]
    #[test]
    fn a_held_certificate_identity_is_refused() {
        let held = r#"{"ordinal":0,"package":"own","path":["wrap",{"node":0}]}"#;
        assert!(matches!(
            resolve(&written(held, "m"), &item(&nested(0))),
            Err(ProbabilityDocumentError::Malformed)
        ));
    }
}
