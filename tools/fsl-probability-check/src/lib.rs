// SPDX-License-Identifier: AGPL-3.0-or-later
//! A separate process boundary around the qualified source-backed checker.
#![forbid(unsafe_code)]

use ix_trace_rs::implements;
use std::collections::BTreeMap;
use std::io::{Read, Write};
use std::ops::ControlFlow;
use std::process::{ExitCode, Termination};

use filament_checked::key::DeclarationKey;
use filament_checked::model::probabilistic::{Bound, CheckedProbabilisticClaim, ProbForm};
use filament_exact::{Cancel, CancelCause, Rational};
use fsl_cst::ParserContext;
use fsl_eval::simulation::model::{
    ExpansionLimits, ModelCheckInput, ModelSimulationRequest, ModelSystem, PopulationUniverse,
};
use fsl_package_base::ObligationIdentity;
use fsl_replay::probability_compilation::{
    check_probability_certificate_package, check_probability_certificate_source,
    CompiledProbability, ProbabilityPreparation, ProbabilityWork, SourcePhase,
};
use fsl_replay::shared_wire::{ProbabilisticBound, RationalObject};
use fsl_replay::spine::{self, DependencyInput, ParseRequest, SourceComponent};
use fsl_replay::{
    ByteProvision, CallerLimits, DefinitionSourceRef, ExactProbLimits,
    ExactProbabilityCertificateCheck, OnEachOutcome, ProbabilityCheckSubject,
    ProbabilityDocumentError, ProbabilityDocumentLimits, ProbabilityPackageRequest,
    ProbabilitySourceError, ProbabilitySourceLimits, ProbabilitySourceRequest,
    ProbabilitySubjectInput,
};
use fsl_semantics::model::intake::ModelPackageInput;
use fsl_semantics::model::normalize::{ModelRefusal, ModelRefusalCause};
use fsl_semantics::model::observation::{AdmissionFailure, DocumentRef};
use serde::{Deserialize, Serialize};
use serde_json::{json, Value};

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Identity {
    node_id: Box<serde_json::value::RawValue>,
    model: Option<String>,
    ordinal: u32,
}
#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Source {
    authority: String,
    identity: String,
    content: String,
}
#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Document {
    authority: String,
    identity: String,
}
#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Population {
    package: String,
    node: String,
}
#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Universe {
    population: Population,
    keys: Vec<String>,
}
#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct ProbabilityCheckLimits {
    bytes: u64,
    storage_bytes: u64,
    states: usize,
    edges: usize,
    scalar_bits: u64,
    expansion: u64,
    stages: BTreeMap<String, u64>,
}
#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Request {
    /// The authored source to recompile. Exactly one of `source` and
    /// `package` is named.
    source: Option<Source>,
    /// The emitted checked package whose lock names the source in the byte
    /// provision; its own name is the package name.
    package: Option<Vec<u8>>,
    package_name: Option<String>,
    item: Identity,
    byte_provision: Vec<(String, String, Vec<u8>)>,
    documents: Vec<Vec<u8>>,
    initial: Vec<Document>,
    universes: Vec<Universe>,
    certificate: String,
    /// Rebuild an `on each` undefined-path witness and replay it in this
    /// separate checker process instead of checking a certificate.
    #[serde(default)]
    undefined_witness: bool,
    /// The analyzer's unchecked counterexample wire, admitted only after it
    /// matches the checker process's independently rebuilt witness.
    #[serde(default)]
    expected_counterexample: Option<Value>,
    /// Whether `certificate` is the document the claim rests on, rather than
    /// the counterpart of a value-bounds proof (FR-1042).
    claim_side: bool,
    limits: ProbabilityCheckLimits,
}

#[implements("FR-056-AC-13", "FR-056-AC-14")]
fn checker_package_input<'a>(
    documents: impl IntoIterator<Item = &'a [u8]>,
) -> Result<ModelPackageInput, Box<ModelRefusal>> {
    let mut input = ModelPackageInput::new();
    for bytes in documents {
        if fsl_semantics::model::observation::document_reference(bytes).is_some() {
            continue;
        }
        let document = fsl_model_intake::parse_neutral_document(bytes)?;
        document.check_collection_maxima(u32::MAX)?;
        let source_bytes = u64::try_from(bytes.len()).map_err(|_| ModelRefusal {
            code: fsl_foundation::Code::InvalidModelBinding,
            cause: ModelRefusalCause::MalformedDeclaration,
            detail: "package document byte length exceeds the native count type".to_owned(),
        })?;
        let identity = document
            .tree()
            .get("package")
            .and_then(|package| package.get("identity"))
            .and_then(Value::as_str)
            .ok_or_else(|| ModelRefusal {
                code: fsl_foundation::Code::InvalidModelBinding,
                cause: ModelRefusalCause::MalformedDeclaration,
                detail: "package document has no package.identity".to_owned(),
            })?
            .to_owned();
        input
            .insert(identity.clone(), document, source_bytes)
            .map_err(|_| ModelRefusal {
                code: fsl_foundation::Code::InvalidPackage,
                cause: ModelRefusalCause::ConflictingPackage { identity },
                detail: "two supplied domain packages declare the same identity".to_owned(),
            })?;
    }
    Ok(input)
}

/// The executable provides only the binding for source compilation.
/// The checker owns both the request and the one-use reply slot.
pub trait Compiler {
    /// Service exactly the requested compilation. No verdict is returned.
    fn compile(work: ProbabilityWork<'_, '_>);
}

/// CLI execution and exit status belong to the checker.
pub struct Command<C>(pub C);

type CertificatePhaseCheck<'a, I> = fn(
    SourcePhase<I, CompiledProbability<'a>>,
) -> Result<
    ControlFlow<ExactProbabilityCertificateCheck, ProbabilityPreparation<'a>>,
    ProbabilitySourceError,
>;

#[implements("FR-282-AC-1", "FR-282-AC-11")]
fn certificate<'a, C: Compiler, I>(
    input: I,
    check: CertificatePhaseCheck<'a, I>,
) -> Result<ExactProbabilityCertificateCheck, ProbabilitySourceError> {
    let mut phase = SourcePhase::Input(input);
    loop {
        match check(phase)? {
            ControlFlow::Break(verdict) => return Ok(verdict),
            ControlFlow::Continue(request) => {
                let mut reply = None;
                C::compile(ProbabilityWork::certificate(request, &mut reply));
                phase =
                    SourcePhase::Compiled(reply.ok_or(ProbabilitySourceError::PackageMismatch)??);
            }
        }
    }
}

#[implements("FR-201-AC-90")]
fn check<C: Compiler>(request: Request, cancel: &Cancel) -> Result<Value, String> {
    if request.undefined_witness {
        return check_undefined::<C>(request, cancel);
    }
    let parser_context = ParserContext::new();
    let named = request.source.as_ref().map(|source| {
        DefinitionSourceRef::from_wire((source.authority.clone(), source.identity.clone()))
    });
    let model_packages = checker_package_input(request.documents.iter().map(Vec::as_slice))
        .map_err(|refusal| fsl_replay::ReplayRefusal::DomainPackages(refusal).to_string())?;
    let provision = ByteProvision::admit(
        request.byte_provision,
        request.documents,
        named.iter().map(|source| ("source".to_owned(), source)),
    )
    .map_err(|error| error.to_string())?;
    let operands = request
        .limits
        .stages
        .iter()
        .map(|(name, bound)| format!("{name}={bound}"))
        .collect::<Vec<_>>();
    let caller = fsl_replay::CallerLimits::from_operands(operands.iter().map(String::as_str))
        .map_err(|error| error.to_string())?;
    let bounds = fsl_replay_spine::route::route_bounds(caller.value, cancel);
    let ctx = fsl_replay_spine::route::route_ctx(
        &bounds,
        filament_eval::StorageLimits {
            pending_bytes: request.limits.storage_bytes,
            builder_bytes: request.limits.storage_bytes,
        },
    );
    let node = match fsl_foundation::node_wire::node_key_from_text(
        request.item.node_id.get(),
        &bounds,
        ctx.pending(),
    ) {
        Ok(node) => node,
        Err(stop) => return kernel_stop(stop),
    };
    let item = ObligationIdentity::new(
        node,
        request
            .item
            .model
            .map(fsl_package_base::obligation_identity::ModelIdentity::new),
        request.item.ordinal,
    );
    let initial: Vec<DocumentRef> = request
        .initial
        .into_iter()
        .map(|document| DocumentRef {
            authority: document.authority,
            identity: document.identity,
        })
        .collect();
    let universes: Vec<PopulationUniverse> = request
        .universes
        .into_iter()
        .map(|universe| PopulationUniverse {
            population: DeclarationKey {
                package: universe.population.package,
                node: universe.population.node,
            },
            keys: universe.keys,
        })
        .collect();
    let limits = ProbabilitySourceLimits {
        spine: caller.spine,
        observation: caller.observation,
        expansion: ExpansionLimits {
            max_candidates: request.limits.expansion,
        },
        scalar: caller.value,
        document: ProbabilityDocumentLimits {
            bytes: request.limits.bytes,
            storage_bytes: request.limits.storage_bytes,
            states: request.limits.states,
            edges: request.limits.edges,
            scalar_bits: request.limits.scalar_bits,
            state_edge_visits: caller.engines.exact_prob.max_state_edge_visits,
        },
    };
    let role = if request.claim_side {
        fsl_replay::CertificateRole::Claim
    } else {
        fsl_replay::CertificateRole::Counterpart
    };
    let result = match (request.source, request.package, named.as_ref()) {
        (Some(source), None, Some(reference)) => {
            let package_name = request
                .package_name
                .ok_or("a source request names its package_name")?;
            let expected = SourceComponent {
                authority: source.authority,
                identity: source.identity,
                content: source.content,
            };
            certificate::<C, _>(
                (
                    &parser_context,
                    ProbabilitySourceRequest {
                        source: reference,
                        expected_source: &expected,
                        package_name: &package_name,
                        provision: &provision,
                        packages: &model_packages,
                        item: &item,
                        initial,
                        universes,
                        certificate: request.certificate.as_bytes(),
                        role,
                    },
                    limits,
                    cancel,
                ),
                check_probability_certificate_source,
            )
        }
        (None, Some(package), None) => certificate::<C, _>(
            (
                &parser_context,
                ProbabilityPackageRequest {
                    package: &package,
                    package_name: request.package_name.as_deref(),
                    provision: &provision,
                    packages: &model_packages,
                    item: &item,
                    initial,
                    universes,
                    certificate: request.certificate.as_bytes(),
                    role,
                },
                limits,
                cancel,
            ),
            check_probability_certificate_package,
        ),
        _ => return Err("a request names exactly one of source and package".to_owned()),
    };
    let result = match result {
        Ok(result) => result,
        Err(error) => return source_failure(error),
    };
    Ok(match result {
        ExactProbabilityCertificateCheck::Accepted(accepted) => {
            let numerator = accepted
                .value()
                .numerator()
                .to_decimal_text(&bounds, ctx.pending())
                .map_err(|stop| format!("{stop:?}"))?;
            let denominator = accepted
                .value()
                .denominator()
                .to_decimal_text(&bounds, ctx.pending())
                .map_err(|stop| format!("{stop:?}"))?;
            let mut output = json!({"status":"accepted", "value": {
                "numerator": numerator.as_str(), "denominator": denominator.as_str(),
            }});
            if !accepted.policy().is_empty() {
                output["policy"] = Value::Array(policy_rows(accepted.policy())?);
            }
            output
        }
        ExactProbabilityCertificateCheck::AcceptedVacuous(accepted) => {
            json!({"status":"accepted","basis":"exhaustive","vacuous":true,"side":match accepted.side() { fsl_replay::ProbabilityBoundSide::AtLeast=>"at-least",fsl_replay::ProbabilityBoundSide::AtMost=>"at-most" }})
        }
        ExactProbabilityCertificateCheck::NoInitialState => json!({"status":"no-initial-state"}),
        ExactProbabilityCertificateCheck::NoInstance => json!({"status":"no-instance"}),
        ExactProbabilityCertificateCheck::AcceptedInfinite(accepted) => {
            json!({"status":"accepted","basis":"exhaustive","infinite":true,"side":match accepted.side() { fsl_replay::ProbabilityBoundSide::AtLeast=>"at-least",fsl_replay::ProbabilityBoundSide::AtMost=>"at-most" }})
        }
        ExactProbabilityCertificateCheck::Rejected(rejection) => {
            let rule = match rejection.rule {
                fsl_replay::ProbabilityCertificateRule::InequalityFails => {
                    fsl_replay::CertificateRule::InequalityFails
                }
                fsl_replay::ProbabilityCertificateRule::ThresholdMissed => {
                    fsl_replay::CertificateRule::ThresholdMissed
                }
                fsl_replay::ProbabilityCertificateRule::Malformed => {
                    fsl_replay::CertificateRule::Malformed
                }
                fsl_replay::ProbabilityCertificateRule::RankMissing => {
                    fsl_replay::CertificateRule::RankMissing
                }
                fsl_replay::ProbabilityCertificateRule::RankBroken => {
                    fsl_replay::CertificateRule::RankBroken
                }
            };
            let at = match rejection.at {
                fsl_replay::ProbabilityCertificateLocus::ProductState(key) => {
                    serde_json::to_value(fsl_replay::CertificateLocus::ProbabilityProductState(key))
                        .map_err(|error| error.to_string())?
                }
                fsl_replay::ProbabilityCertificateLocus::ProductPart { key, part } => {
                    serde_json::to_value(fsl_replay::CertificateLocus::ProbabilityProductPart {
                        key,
                        part,
                    })
                    .map_err(|error| error.to_string())?
                }
                fsl_replay::ProbabilityCertificateLocus::Member(member) => json!({"member":member}),
            };
            json!({"status":"rejected", "rule":rule, "at":at})
        }
    })
}

/// Rebuild and replay the first undefined `on each` read in an isolated
/// checker process. This request deliberately accepts source, snapshots and
/// identities as inputs; the producer's model graph and verdict are never
/// trusted.
#[implements("FR-875-AC-9", "FR-875-AC-10")]
fn check_undefined<C: Compiler>(request: Request, cancel: &Cancel) -> Result<Value, String> {
    let Some(source) = request.source else {
        return Err("an undefined-witness request names source".to_owned());
    };
    if request.package.is_some() {
        return Err("an undefined-witness request names source, not package".to_owned());
    }
    let source_ref =
        DefinitionSourceRef::from_wire((source.authority.clone(), source.identity.clone()));
    let document_bytes = request.documents.clone();
    let provision = ByteProvision::admit(
        request.byte_provision,
        request.documents,
        [("source".to_owned(), &source_ref)],
    )
    .map_err(|error| error.to_string())?;
    let source_bytes = provision
        .get(&source_ref)
        .ok_or_else(|| "the source is absent from the byte provision".to_owned())?;
    if source_bytes != source.content.as_bytes() {
        return Err("conflicting_identity: probability source".to_owned());
    }

    let identity = fsl_foundation::SourceIdentity::new(source.authority, source.identity);
    let stage_operands = request
        .limits
        .stages
        .iter()
        .map(|(name, bound)| format!("{name}={bound}"))
        .collect::<Vec<_>>();
    let caller = CallerLimits::from_operands(stage_operands.iter().map(String::as_str))
        .map_err(|error| error.to_string())?;
    let bounds = fsl_replay_spine::route::route_bounds(caller.value, cancel);
    let mut ctx = fsl_replay_spine::route::route_ctx(
        &bounds,
        filament_eval::StorageLimits {
            pending_bytes: request.limits.storage_bytes,
            builder_bytes: request.limits.storage_bytes,
        },
    );
    let spine_limits = caller.spine;
    let source_input = ParseRequest {
        source: &identity,
        path: "bounded.native",
        bytes: source_bytes,
    };
    let parser_context = ParserContext::new();
    let parsed =
        spine::parse_with_context(&source_input, spine_limits.source, cancel, &parser_context)
            .map_err(|error| format!("source parse refused: {error:?}"))?
            .into_value();
    let packages = checker_package_input(document_bytes.iter().map(Vec::as_slice))
        .map_err(|error| format!("domain package refused: {error:?}"))?;
    let models = spine::select(
        &parsed,
        &packages,
        spine_limits.model,
        &bounds,
        ctx.pending(),
    )
    .map_err(|error| format!("model selection refused: {error:?}"))?
    .into_value();
    let mut reply = None;
    C::compile(ProbabilityWork::kernel(
        fsl_replay::spine::CheckSubject {
            parsed: &parsed,
            execution_points: Some(&spine::StateClauseExecutionPoints::default()),
        },
        fsl_replay::spine::UnitCheckOptions {
            package_name: request
                .package_name
                .ok_or_else(|| "a source request names package_name".to_owned())?,
            models: &models,
            dependencies: &DependencyInput::default(),
            limits: spine_limits,
            bounds: &bounds,
            storage: ctx.pending(),
            integer_division: None,
            temporal_selections: &[],
            clocks: None,
            refinement_internals: None,
            check_mode: Some(filament_semantic_value::checking::CheckMode::Kernel),
        },
        &mut reply,
    ));
    let checked = reply
        .ok_or_else(|| "kernel checking returned no result".to_owned())?
        .map_err(|error| format!("kernel checking refused: {error:?}"))?;

    let node = match fsl_foundation::node_wire::node_key_from_text(
        request.item.node_id.get(),
        &bounds,
        ctx.pending(),
    ) {
        Ok(node) => node,
        Err(stop) => return kernel_stop(stop),
    };
    let item = ObligationIdentity::new(
        node,
        request
            .item
            .model
            .map(fsl_package_base::obligation_identity::ModelIdentity::new),
        request.item.ordinal,
    );
    let initial: Vec<DocumentRef> = request
        .initial
        .into_iter()
        .map(|document| DocumentRef {
            authority: document.authority,
            identity: document.identity,
        })
        .collect();
    let universes: Vec<PopulationUniverse> = request
        .universes
        .into_iter()
        .map(|universe| PopulationUniverse {
            population: DeclarationKey {
                package: universe.population.package,
                node: universe.population.node,
            },
            keys: universe.keys,
        })
        .collect();
    let snapshots = document_bytes
        .iter()
        .filter_map(|bytes| {
            fsl_semantics::model::observation::document_reference(bytes)
                .map(|reference| (reference, bytes.clone()))
        })
        .collect();
    let simulation = ModelSimulationRequest {
        input: ModelCheckInput::source(checked.package()),
        packages: &packages,
        snapshots: &snapshots,
        initial: initial.clone(),
        universes: universes.clone(),
        limits: fsl_eval::simulation::model::SubjectRunLimits {
            normalization: spine_limits.model,
            observation: caller.observation,
            expansion: ExpansionLimits {
                max_candidates: request.limits.expansion,
            },
            emit: spine_limits.package.emit(),
        },
    };
    let checker_input = ProbabilitySubjectInput {
        packages: &packages,
        snapshots: &snapshots,
        initial: initial.clone(),
        universes: universes.clone(),
        limits: fsl_eval::simulation::model::SubjectRunLimits {
            normalization: spine_limits.model,
            observation: caller.observation,
            expansion: ExpansionLimits {
                max_candidates: request.limits.expansion,
            },
            emit: spine_limits.package.emit(),
        },
    };
    let checker = ProbabilityCheckSubject::from_checked(checked.package(), checker_input, &mut ctx)
        .map_err(|error| format!("probability checker subject refused: {error:?}"))?;
    let system = ModelSystem::new(simulation, &mut ctx)
        .map_err(|error| format!("probability subject refused: {error:?}"))?;
    let graph = checked.package().checker_record();
    let claims = graph.checked().probabilistic_model().claims();
    let document_limits = ProbabilityDocumentLimits {
        bytes: request.limits.bytes,
        storage_bytes: request.limits.storage_bytes,
        states: request.limits.states,
        edges: request.limits.edges,
        scalar_bits: request.limits.scalar_bits,
        state_edge_visits: caller.engines.exact_prob.max_state_edge_visits,
    };
    let outcome = checker
        .on_each_outcome(
            claims,
            &item,
            document_limits,
            ExactProbLimits::default().max_witness_paths,
            cancel,
        )
        .map_err(|error| format!("undefined witness construction refused: {error:?}"))?;
    let OnEachOutcome::Undefined { evidence } = outcome else {
        return Err("the independently rebuilt subject has no undefined on-each read".to_owned());
    };
    let expected = request.expected_counterexample.as_ref().ok_or_else(|| {
        "an undefined-witness request supplies expected_counterexample".to_owned()
    })?;
    let claim = claims
        .iter()
        .find(|claim| checker_claim_identity(claim).is_some_and(|identity| identity == item))
        .ok_or_else(|| "claim identity refused".to_owned())?;
    let bound = checker_claim_bound(claim.form(), &bounds, ctx.pending())
        .map_err(|stop| format!("{stop:?}"))?
        .ok_or_else(|| "the checked claim has no probabilistic bound".to_owned())?;
    let occurrence = claim
        .occurrence()
        .ok_or_else(|| "the checked claim has no occurrence identity".to_owned())?;
    let input = system.input();
    let value_schema =
        fsl_replay::ProbabilisticValueSchema::new(input.types, input.variant_types, input.enums);
    let value_schema = match input.enum_members {
        Some(enum_members) => value_schema.with_enum_members(enum_members),
        None => value_schema,
    };
    let generated = fsl_replay::probabilistic_undefined_wire(
        &evidence,
        occurrence,
        &bound,
        &value_schema,
        &|state| {
            system
                .state_key(
                    state,
                    filament_semantic_value::identity_limits::IdentityLimits::default(),
                    &ctx,
                )
                .ok()
                .map(|(_, key)| key)
        },
        &[],
    )
    .map_err(|error| format!("undefined witness wire refused: {error:?}"))?;
    if &generated != expected {
        return Ok(json!({"status":"rejected", "reason":"undefined witness mismatch"}));
    }
    match checker
        .replay_undefined(&item, &evidence, &ExactProbLimits::default(), cancel)
        .map_err(|error| format!("undefined witness replay refused: {error:?}"))?
    {
        fsl_replay::ProbabilityWitnessReplay::Reproduced(reproduced)
            if reproduced.mass().is_none() =>
        {
            Ok(json!({
                "status": "reproduced",
                "evidence": "undefined-path",
                "instance": evidence.path.instance.as_ref().map(|instance| instance.object().as_str()),
                "position": evidence.evaluation.site.position,
            }))
        }
        fsl_replay::ProbabilityWitnessReplay::Reproduced(_) => {
            Err("an undefined-path reproduction has no path-set mass".to_owned())
        }
        fsl_replay::ProbabilityWitnessReplay::Parity => {
            Err("the independently rebuilt undefined witness did not replay".to_owned())
        }
    }
}

/// Derive the claim occurrence identity independently in the checker process.
#[implements("FR-201-AC-87")]
fn checker_claim_identity(claim: &CheckedProbabilisticClaim) -> Option<ObligationIdentity> {
    let occurrence = claim.occurrence()?;
    let ordinal = u32::try_from(occurrence.origin().ordinal()).ok()?;
    Some(ObligationIdentity::new(
        occurrence.node().clone(),
        None,
        ordinal,
    ))
}

/// Independently derive the exact claim-bound object expected by the checker.
#[implements("FSpec-FR-413-AC-17")]
fn checker_claim_bound(
    form: &ProbForm,
    bounds: &filament_exact::Bounds,
    storage: &filament_exact::StorageBudget,
) -> Result<Option<ProbabilisticBound>, filament_exact::Stop> {
    let (form, bound, level) = match form {
        ProbForm::Reach { bound, .. } | ProbForm::Probability { bound, .. } => {
            ("probability", bound, None)
        }
        ProbForm::Quantile { q, threshold, .. } => ("quantile", threshold, Some(q)),
        ProbForm::MeanOfFraction { bound, .. } => ("mean-of-fraction", bound, None),
        ProbForm::LongRunFraction { bound, .. } => ("long-run-fraction", bound, None),
        ProbForm::ExpectedReward { bound, .. } => ("expected-total", bound, None),
        ProbForm::MeanTime { bound, .. } => ("expected-elapsed", bound, None),
    };
    checker_bound_from_parts(form, bound, level, bounds, storage)
}

/// Build the checker-side bound spelling from the claim's typed components.
#[implements("FSpec-FR-413-AC-17")]
fn checker_bound_from_parts(
    form: &str,
    bound: &Bound,
    level: Option<&Rational>,
    bounds: &filament_exact::Bounds,
    storage: &filament_exact::StorageBudget,
) -> Result<Option<ProbabilisticBound>, filament_exact::Stop> {
    let (comparison, threshold) = match bound {
        Bound::AtLeast(threshold) => ("greater-or-equal", threshold),
        Bound::AtMost(threshold) => ("less-or-equal", threshold),
    };
    let mut wire = json!({
        "type": form,
        "comparison": comparison,
        "threshold": RationalObject::value(threshold, bounds, storage)?,
    });
    if let Some(level) = level {
        wire["level"] = RationalObject::value(level, bounds, storage)?;
    }
    Ok(ProbabilisticBound::read(&wire).ok())
}

/// The checker-selected policy as `{state, action}` rows: the state's
/// complete product key and the FR-196 action body selected there.
fn policy_rows(
    policy: &[(fsl_replay::ProbabilityProductKey, fsl_replay::ProductAction)],
) -> Result<Vec<Value>, String> {
    policy
        .iter()
        .map(|(key, action)| {
            let state = serde_json::to_value(
                fsl_replay::CertificateLocus::ProbabilityProductState(key.clone()),
            )
            .map_err(|error| error.to_string())?;
            let body = action.to_bytes().map_err(|error| error.to_string())?;
            let action: Value = serde_json::from_slice(&body).map_err(|error| error.to_string())?;
            Ok(json!({"state": state["product_key"], "action": action}))
        })
        .collect()
}

#[derive(Serialize)]
struct SourceFailure {
    status: &'static str,
    reason: String,
    limit: Option<Value>,
    #[serde(skip_serializing_if = "Option::is_none")]
    at: Option<fsl_replay::CertificateLocus>,
}

/// The stop record of a failure that stopped at a kernel or route bound.
#[implements("FR-201-AC-86", "FR-286-AC-5")]
fn source_stop(error: &ProbabilitySourceError) -> Option<fsl_foundation::stop_record::StopRecord> {
    use fsl_foundation::stop_record::{storage_setting, StopRecord};
    let kernel = |stop: &filament_exact::Stop| {
        let filament_exact::Stop::Physical(filament_exact::PhysicalStop::WorkspaceLimit {
            class,
            ..
        }) = stop
        else {
            return None;
        };
        StopRecord::from_kernel(stop.clone(), storage_setting(*class)).ok()
    };
    match error {
        ProbabilitySourceError::Document(ProbabilityDocumentError::Stopped(record)) => {
            Some((**record).clone())
        }
        ProbabilitySourceError::Document(ProbabilityDocumentError::Kernel(stop)) => kernel(stop),
        ProbabilitySourceError::Document(ProbabilityDocumentError::Subject(failure)) => {
            failure.stop_record()
        }
        ProbabilitySourceError::Subject(failure) => failure.stop_record(),
        ProbabilitySourceError::Compile(compile) => match compile.as_ref() {
            fsl_foundation::diagnostic::StageFailure::Stopped(stop) => kernel(stop),
            _ => None,
        },
        _ => None,
    }
}

/// The `limit` member of a stop. This tool's caller bounds every storage
/// budget with `storage_bytes`, the certificate check's working bytes.
#[implements("FR-201-AC-86")]
fn stop_limit(record: &fsl_foundation::stop_record::StopRecord) -> Value {
    let setting = record.setting.map(|setting| {
        if setting.starts_with("storage.") {
            fsl_replay::ModelCheckLimit::CertificateMaxWorkingBytes.setting()
        } else {
            setting
        }
    });
    let actual = record.needed.and_then(|needed| match needed.amount {
        filament_exact::Needed::Exact(amount) => Some(amount),
        _ => None,
    });
    json!({"setting":setting, "bound":record.bound, "actual":actual})
}

/// The stopped output of a kernel stop the checker's own reads reached, with
/// the reached bound named as the source route names it.
#[implements("FR-201-AC-86")]
fn kernel_stop(stop: filament_exact::Stop) -> Result<Value, String> {
    let reason = format!("{stop:?}");
    let mut output = source_failure(ProbabilitySourceError::Document(
        ProbabilityDocumentError::Kernel(Box::new(stop)),
    ))?;
    output["reason"] = Value::String(reason);
    Ok(output)
}

#[implements("FR-201-AC-86")]
#[implements("FR-201-AC-90")]
fn source_failure(error: ProbabilitySourceError) -> Result<Value, String> {
    use fsl_replay::ExactProbabilityGraphError as Graph;
    use ProbabilityDocumentError as Document;
    let status = match &error {
        ProbabilitySourceError::Document(Document::Subject(failure)) => match failure.as_ref() {
            AdmissionFailure::Refused(_) => "refused",
            AdmissionFailure::Incomplete(_)
            | AdmissionFailure::Stopped(_)
            | AdmissionFailure::Recorded(_)
            | AdmissionFailure::Fault(_) => "stopped",
        },
        // FR-201 "Instancing outcomes": refusals of the entry, not stops.
        ProbabilitySourceError::Document(Document::Graph(
            Graph::RequiresBound | Graph::ConflictingIdentity,
        )) => "refused",
        ProbabilitySourceError::Document(
            Document::Build(issue) | Document::BuildOutput { issue, .. },
        ) if matches!(
            issue.as_ref(),
            fsl_replay::ExactProbBuildIssue::NotMarkov(_)
                | fsl_replay::ExactProbBuildIssue::Unsupported(_)
        ) =>
        {
            "unsupported"
        }
        ProbabilitySourceError::Document(Document::ReferenceOutput(error)) => {
            match fsl_foundation::Code::from_code(error.catalog_code().code()) {
                Some(code) if code.is_unsupported() => "unsupported",
                Some(code)
                    if !code.is_incomplete()
                        && !matches!(
                            code,
                            fsl_foundation::Code::RuntimeInvariant
                                | fsl_foundation::Code::OutputFailure
                        ) =>
                {
                    "refused"
                }
                _ => "stopped",
            }
        }
        ProbabilitySourceError::Compile(compile)
            if matches!(
                compile.as_ref(),
                fsl_foundation::diagnostic::StageFailure::Refused(_)
                    | fsl_foundation::diagnostic::StageFailure::RefusedWithPayload(_, _)
            ) =>
        {
            "refused"
        }
        ProbabilitySourceError::Document(
            Document::Unsupported
            | Document::MixedInfiniteCoverage
            | Document::ZeroWeightComponent { .. }
            | Document::WorkloadFreeDelays(_),
        ) => "unsupported",
        ProbabilitySourceError::Document(
            Document::KeyEncoding(fsl_foundation::diagnostic::EncodingRefusal::NoEncoding(_))
            | Document::UndefinedPredicate(_)
            | Document::MalformedMember(_)
            | Document::Malformed
            | Document::MissingMember(_)
            | Document::MissingMemberAt { .. }
            | Document::UnknownMember { .. }
            | Document::Noncanonical
            | Document::IdentityMismatch
            | Document::ObjectiveMismatch
            | Document::OptimizationMismatch
            | Document::Chain(_),
        )
        | ProbabilitySourceError::SourceMismatch
        | ProbabilitySourceError::Source { .. }
        | ProbabilitySourceError::PackageRead(_)
        | ProbabilitySourceError::Package(_)
        | ProbabilitySourceError::PackageSources(_)
        | ProbabilitySourceError::PackageName { .. }
        | ProbabilitySourceError::PackageMismatch
        | ProbabilitySourceError::Packages(_) => "refused",
        ProbabilitySourceError::Document(
            Document::KeyEncoding(
                fsl_foundation::diagnostic::EncodingRefusal::Limit(_)
                | fsl_foundation::diagnostic::EncodingRefusal::Allocation { .. },
            )
            | Document::KeySizeOverflow
            | Document::KeyDenied
            | Document::Limit { .. }
            | Document::Cancelled(_)
            | Document::Stopped(_)
            | Document::Kernel(_)
            | Document::IntegerText { .. }
            | Document::Graph(_)
            | Document::Build(_)
            | Document::BuildOutput { .. },
        )
        | ProbabilitySourceError::ProvisionLimit { .. }
        | ProbabilitySourceError::Compile(_)
        | ProbabilitySourceError::Subject(_) => "stopped",
    };
    let limit = match &error {
        ProbabilitySourceError::Document(Document::KeyEncoding(
            fsl_foundation::diagnostic::EncodingRefusal::Limit(limit),
        )) => Some(
            json!({"setting":limit.setting().name(),"bound":limit.configured_bound(),"actual":limit.actual().to_string()}),
        ),
        ProbabilitySourceError::Compile(compile) => match compile.as_ref() {
            fsl_foundation::diagnostic::StageFailure::Limit(limit)
            | fsl_foundation::diagnostic::StageFailure::LimitWithPayload(limit, _) => {
                let actual = serde_json::Number::from_u128(limit.actual())
                    .map(Value::Number)
                    .unwrap_or_else(|| Value::String(limit.actual().to_string()));
                Some(
                    json!({"setting":limit.setting().name(), "bound":limit.configured_bound(), "actual":actual}),
                )
            }
            _ => None,
        },
        ProbabilitySourceError::Document(Document::Limit {
            limit,
            bound,
            actual,
        }) => Some(json!({"setting":limit.setting(), "bound":bound, "actual":actual})),
        ProbabilitySourceError::ProvisionLimit {
            setting,
            bound,
            actual,
        } => Some(json!({"setting":setting, "bound":bound, "actual":actual})),
        ProbabilitySourceError::Source {
            cause: fsl_foundation::source::SourceReadCause::ByteBudget,
            byte_bound,
            byte_length,
            ..
        } => Some(json!({"setting":"s1.input_bytes", "bound":byte_bound, "actual":byte_length})),
        ProbabilitySourceError::Document(Document::IntegerText {
            bit_bound,
            decimal_digits,
        }) => Some(
            json!({"setting":"exact_prob.max_rational_bits", "bound":bit_bound, "decimal_digits":decimal_digits}),
        ),
        // An interruption names no bound, so it reports no limit.
        _ => source_stop(&error)
            .filter(|record| record.setting.is_some() || record.bound.is_some())
            .as_ref()
            .map(stop_limit),
    };
    let at = match &error {
        ProbabilitySourceError::Document(Document::ZeroWeightComponent { state }) => Some(
            fsl_replay::CertificateLocus::ProbabilityProductState(state.clone()),
        ),
        _ => None,
    };
    let reason = match &error {
        ProbabilitySourceError::Document(Document::Graph(Graph::ConflictingIdentity)) => {
            "invalid_runtime_input/conflicting-identity".to_owned()
        }
        _ => error.to_string(),
    };
    serde_json::to_value(SourceFailure {
        status,
        reason,
        limit,
        at,
    })
    .map_err(|error| error.to_string())
}

#[ix_trace_rs::string_edge]
#[implements("FR-282-AC-12")]
fn run<C: Compiler>(
    arguments: impl Iterator<Item = String>,
    stdin: impl Read,
) -> Result<Value, String> {
    let mut input = None;
    let mut bound = 16_777_216_u64;
    let cancel = Cancel::new();
    let mut arguments = arguments;
    while let Some(argument) = arguments.next() {
        match argument.as_str() {
            "--max-input-bytes" => {
                bound = arguments
                    .next()
                    .ok_or("missing input byte ceiling")?
                    .parse()
                    .map_err(|_| "invalid input byte ceiling")?
            }
            "--cancel" => cancel.cancel(CancelCause::Requested),
            "-" => {}
            _ if !argument.starts_with('-') && input.is_none() => input = Some(argument),
            _ => return Err(format!("unsupported argument: {argument}")),
        }
    }
    let reader: Box<dyn Read> = match input {
        Some(path) => Box::new(std::fs::File::open(path).map_err(|error| error.to_string())?),
        None => Box::new(stdin),
    };
    let mut bytes = Vec::new();
    reader
        .take(bound.checked_add(1).ok_or("input byte ceiling overflow")?)
        .read_to_end(&mut bytes)
        .map_err(|error| error.to_string())?;
    if u64::try_from(bytes.len()).unwrap_or(u64::MAX) > bound {
        return Err("checker input byte limit reached".to_owned());
    }
    let request = serde_json::from_slice(&bytes).map_err(|error| error.to_string())?;
    check::<C>(request, &cancel)
}

impl<C: Compiler> Command<C> {
    /// Run the same checker over the supplied process arguments and streams.
    #[implements("FR-282-AC-20")]
    pub fn execute(
        self,
        arguments: impl Iterator<Item = String>,
        stdin: impl Read,
        mut output: impl Write,
    ) -> ExitCode {
        let (value, code) = match run::<C>(arguments, stdin) {
            Ok(value) => {
                let code = match value.get("status").and_then(Value::as_str) {
                    Some("accepted" | "reproduced") => 0,
                    Some("rejected") => 1,
                    _ => 2,
                };
                (value, code)
            }
            Err(error) => (json!({"status":"stopped", "reason":error}), 2),
        };
        if serde_json::to_writer(&mut output, &value).is_err() || output.write_all(b"\n").is_err() {
            return ExitCode::from(3);
        }
        ExitCode::from(code)
    }
}

impl<C: Compiler> Termination for Command<C> {
    fn report(self) -> ExitCode {
        self.execute(
            std::env::args().skip(1),
            std::io::stdin(),
            std::io::stdout().lock(),
        )
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use filament_exact::Integer;
    use fsl_replay::test_support::prelude::*;
    use fsl_replay::{ProbabilityDocumentPathSegment, ProbabilityDocumentWireLocus};
    use ix_trace_rs::trace;

    #[test]
    #[trace("FR-056-AC-13")]
    fn checker_package_input_refuses_a_model_unit_source_as_malformed() {
        let source = include_bytes!("../tests/fixtures/link.native");
        assert!(
            checker_package_input([source.as_slice()]).is_err(),
            "a model-unit source is not a neutral package document"
        );
    }

    #[test]
    #[trace("FR-056-AC-13", "FR-056-AC-14", "FR-121-AC-41")]
    fn probability_neutral_adapter_keeps_source_number_order_and_exact_controls() {
        for (bytes, expected) in [
            (br#"{"package":{"identity":"test/order"},"b":9007199254740993,"a":[9007199254740993]}"#.as_slice(), "/b"),
            (br#"{"package":{"identity":"test/order"},"a/b":[{"c~d":0.1000000000000000000001}]}"#.as_slice(), "/a~1b/0/c~0d"),
            (br#"{"package":{"identity":"test/order"},"b":9007199254740993,"a":[1e400]}"#.as_slice(), "/a/0"),
        ] {
            let error = checker_package_input([bytes]).unwrap_err();
            assert!(matches!(error.cause, ModelRefusalCause::NoncanonicalNumber { document_pointer, .. }
                if document_pointer.as_str() == expected));
        }
        let input = checker_package_input([
            br#"{"package":{"identity":"test/order"},"n":[9007199254740992,0.1,0.5]}"#.as_slice(),
        ])
        .unwrap();
        let document = input.get("test/order").unwrap();
        assert_eq!(document.tree()["n"][0], 9007199254740992_u64);
        assert_eq!(document.tree()["n"][2], 0.5);
    }

    #[test]
    #[trace("FR-056-AC-13")]
    fn neutral_package_reader_preserves_numeric_and_fsl_semantic_refusals() {
        let inexact = serde_json::json!({
            "package": {"identity": "test/link", "count": 9007199254740993_u64}
        });
        let bytes = serde_json::to_vec(&inexact).unwrap();
        let refusal = match fsl_model_intake::parse_neutral_document(&bytes) {
            Ok(_) => panic!("the inexact integer must be refused"),
            Err(refusal) => refusal,
        };
        assert!(matches!(
            refusal.cause,
            ModelRefusalCause::NoncanonicalNumber {
                inexact: fsl_semantics::model::refusal::Inexact::Integer,
                ref document_pointer,
            } if document_pointer.as_str() == "/package/count"
        ));

        let mut domain: Value =
            serde_json::from_slice(include_bytes!("../tests/fixtures/link.semantic-ir.json"))
                .unwrap();
        domain["package"]["identity"] = Value::String("not a valid identity".to_owned());
        let domain_bytes = serde_json::to_vec(&domain).unwrap();
        let packages = checker_package_input([domain_bytes.as_slice()]).unwrap();
        assert!(packages.get("not a valid identity").is_some());

        let identity = fsl_foundation::SourceIdentity::new("test", "checker-package-input");
        let cancel = Cancel::new();
        let limits = fsl_replay::SpineLimits::default();
        let parser_context = ParserContext::new();
        let source = include_bytes!("../tests/fixtures/link.native");
        let parsed = fsl_replay::spine::parse_with_context(
            &fsl_replay::spine::ParseRequest {
                source: &identity,
                path: "checker-package-input.native",
                bytes: source,
            },
            limits.source,
            &cancel,
            &parser_context,
        )
        .unwrap()
        .into_value();
        let context = FixtureContext::new();
        assert!(
            fsl_replay::spine::select(
                &parsed,
                &packages,
                limits.model,
                context.bounds(),
                context.storage(),
            )
            .is_err(),
            "FSL package selection must reject the semantically inconsistent neutral input"
        );
    }

    #[test]
    #[trace("FR-201-AC-86")]
    fn reference_output_failures_keep_the_original_boundary_classification() {
        use fsl_replay::{
            ReferenceCodecError, ReferenceFailure, ReferenceHelper, ReferenceOutputError,
        };
        for (error, status, reason) in [
            (
                ReferenceOutputError::Codec(ReferenceCodecError::HelperUnavailable {
                    helper: ReferenceHelper::RationalConstruction,
                    tracking: "QSL-3916",
                    pointer: "/certificate/rate".to_owned(),
                }),
                "unsupported",
                "QSL-3916",
            ),
            (
                ReferenceOutputError::Codec(ReferenceCodecError::Refused {
                    reason: ReferenceFailure::MalformedWire,
                    pointer: "/certificate/receiver".to_owned(),
                }),
                "refused",
                "/certificate/receiver",
            ),
        ] {
            let value = source_failure(ProbabilitySourceError::Document(
                ProbabilityDocumentError::ReferenceOutput(Box::new(error)),
            ))
            .unwrap();
            assert_eq!(value["status"], status, "{value}");
            assert!(
                value["reason"].as_str().unwrap().contains(reason),
                "{value}"
            );
            assert!(value["limit"].is_null());
            assert!(value.get("at").is_none());
        }
    }

    #[trace("FR-201-AC-90")]
    #[test]
    fn original_subject_admission_preserves_native_outcomes() {
        use filament_semantic_value::catalog::{CatalogCode, InternalFault};
        use fsl_semantics::model::observation::{AdmissionRecord, PathStep};

        let record = |code, cause| AdmissionRecord {
            catalog: CatalogCode::new(code, cause),
            fields: BTreeMap::from([("document", "snapshot.native".to_owned())]),
            path: vec![PathStep::Field("samples".to_owned()), PathStep::Index(2)],
            kernel: None,
        };
        for (failure, status) in [
            (
                AdmissionFailure::Refused(Box::new(record(
                    "invalid_runtime_input",
                    "invalid-value",
                ))),
                "refused",
            ),
            (
                AdmissionFailure::Incomplete(Box::new(record(
                    "incomplete_population",
                    "incomplete-scope",
                ))),
                "stopped",
            ),
            (
                AdmissionFailure::Fault(InternalFault::new(
                    "observation-admission",
                    "missing-authority",
                )),
                "stopped",
            ),
            (
                AdmissionFailure::Recorded(fsl_foundation::stop_record::StopRecord::interruption(
                    CancelCause::Requested,
                )),
                "stopped",
            ),
        ] {
            let error = ProbabilitySourceError::Document(ProbabilityDocumentError::Subject(
                Box::new(failure),
            ));
            let reason = error.to_string();
            let output = source_failure(error).expect("native admission diagnostics serialize");
            assert_eq!(output["status"], status, "{output}");
            assert_eq!(
                output["reason"], reason,
                "the original diagnostic is retained"
            );
            assert!(output["limit"].is_null(), "{output}");
            assert!(output.get("at").is_none(), "{output}");
        }
    }

    /// A compiler's raw kernel Stop remains a stopped source result and keeps
    /// its physical cause in the diagnostic reason.
    #[trace("FR-201-AC-86", "FR-277-AC-4")]
    #[test]
    fn a_raw_compile_stop_is_not_classified_as_refused_or_faulted() {
        let stop = filament_exact::Stop::Physical(filament_exact::PhysicalStop::Allocation {
            requested_bytes: 37,
        });
        let output = source_failure(ProbabilitySourceError::Compile(Box::new(
            fsl_foundation::diagnostic::StageFailure::Stopped(stop),
        )))
        .expect("the raw stop diagnostic serializes");
        assert_eq!(output["status"], "stopped", "{output}");
        assert!(
            output["reason"]
                .as_str()
                .expect("the reason is text")
                .contains("requested_bytes: 37"),
            "{output}"
        );
        assert!(output["limit"].is_null(), "{output}");
    }

    fn locus(member: &str) -> ProbabilityDocumentWireLocus {
        ProbabilityDocumentWireLocus {
            path: vec![ProbabilityDocumentPathSegment::Member(member.into())],
        }
    }

    #[trace("FSpec-FR-413-AC-17")]
    #[test]
    fn checker_derives_the_written_quantile_bound_from_its_typed_parts() {
        let context = FixtureContext::new();
        let threshold = Rational::from_parts(
            &Integer::from(3_i64),
            &Integer::from(4_i64),
            context.bounds(),
            context.storage(),
        )
        .expect("the bounded threshold fixture is admitted");
        let level = Rational::from_parts(
            &Integer::from(1_i64),
            &Integer::from(2_i64),
            context.bounds(),
            context.storage(),
        )
        .expect("the bounded level fixture is admitted");
        let bound = checker_bound_from_parts(
            "quantile",
            &Bound::AtMost(threshold),
            Some(&level),
            context.bounds(),
            context.storage(),
        )
        .expect("fixture values fit the context")
        .expect("typed quantile bound has a wire form");

        assert_eq!(
            serde_json::to_value(bound).expect("serializes"),
            json!({
                "type": "quantile",
                "comparison": "less-or-equal",
                "threshold": {"numerator": "3", "denominator": "4"},
                "level": {"numerator": "1", "denominator": "2"}
            })
        );
    }

    /// A closed-profile wire defect refuses with no accepted evidence, like
    /// `MissingMember`, and the reason carries the structured locus.
    #[test]
    fn a_missing_member_at_a_locus_is_refused_with_its_locus() {
        let value = source_failure(ProbabilitySourceError::Document(
            ProbabilityDocumentError::MissingMemberAt {
                locus: locus("objective"),
            },
        ))
        .unwrap();
        assert_eq!(value["status"], "refused");
        assert!(value["reason"].as_str().unwrap().contains("objective"));
        assert!(value["reason"].as_str().unwrap().contains("missing"));
        assert!(value["limit"].is_null());
        assert!(value.get("at").is_none());
    }

    #[test]
    fn an_unknown_member_at_a_locus_is_refused_with_its_locus() {
        let value = source_failure(ProbabilitySourceError::Document(
            ProbabilityDocumentError::UnknownMember {
                locus: locus("unexpected"),
            },
        ))
        .unwrap();
        assert_eq!(value["status"], "refused");
        assert!(value["reason"].as_str().unwrap().contains("unexpected"));
        assert!(value["reason"].as_str().unwrap().contains("unknown"));
        assert!(value["limit"].is_null());
        assert!(value.get("at").is_none());
    }

    /// A refuting chain the checker refuses is a refused document, like
    /// `ObjectiveMismatch`, with no limit and no locus.
    #[test]
    fn a_refused_chain_is_a_refused_document() {
        let value = source_failure(ProbabilitySourceError::Document(
            ProbabilityDocumentError::Chain(fsl_replay::ChainRefusal::DoesNotRefute),
        ))
        .unwrap();
        assert_eq!(value["status"], "refused");
        assert!(value["limit"].is_null());
        assert!(value.get("at").is_none());
    }
}
