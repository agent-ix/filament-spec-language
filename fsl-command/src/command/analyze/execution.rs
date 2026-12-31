// SPDX-License-Identifier: AGPL-3.0-or-later
//! Admitted operation meaning borrowed from the original analyze owners.

use ix_trace_rs::implements;
use std::collections::BTreeMap;

use filament_canonical::{Encode, Error, FixedShape, Limits, Sink, Writer};
use filament_contract_model::{CheckedPackageV2, ContractSourceV1};
use fsl_analyze::analyze::document::{AnalyzeSelection, ItemSelection, SubjectSelection};
use fsl_analyze::analyze::{AnalyzeLimits, DeadlineSupply};
use fsl_analyze::provider::ProviderOptions;
use fsl_foundation::native_execution_limits::NativeExecutionLimit;
use fsl_foundation::{Setting, SettingLimits};
use fsl_package::CheckedPackage;
use fsl_replay::{CertificationPolicy, HandoffSupply};
use fsl_replay_base::limits::ValueLimitsExt as _;
use fsl_semantics::model::observation::DocumentProvision;
use serde::Serialize;

use super::RoutedItems;

#[implements("FSpec-FR-833-AC-20")]
pub(super) fn normalize(
    mut run: fsl_analyze::analyze::document::SettledRun,
) -> Result<
    fsl_analyze::analyze::document::SettledRun,
    fsl_analyze::analyze::document::AnalyzeDocumentError,
> {
    let bytes = crate::outcome_format::settled_run_bytes(&run)
        .map_err(|_| fsl_analyze::analyze::document::AnalyzeDocumentError::Fault)?;
    run.document = run
        .read_outcome(&bytes)
        .map_err(outcome_read_error)?
        .as_json();
    Ok(run)
}

#[implements("FSpec-FR-833-AC-20")]
fn outcome_read_error(
    error: fsl_replay::OutcomeReadError,
) -> fsl_analyze::analyze::document::AnalyzeDocumentError {
    fsl_analyze::analyze::document::AnalyzeDocumentError::OutcomeRead(error)
}

#[implements("FSpec-FR-833-AC-20", "FR-1046-AC-4")]
pub(super) fn normalize_then_bind(
    mut run: fsl_analyze::analyze::document::SettledRun,
    operation: fsl_replay::Operation,
    items: &Option<Vec<ItemSelection>>,
    documents: &DocumentProvision,
    request: &[u8],
    route_ctx: &fsl_eval::context::EvalContext<'_>,
) -> Result<
    fsl_analyze::analyze::document::SettledRun,
    fsl_analyze::analyze::document::AnalyzeDocumentError,
> {
    if operation == fsl_replay::Operation::Prove {
        run = normalize(run)?;
    }
    run.bind_effect_decisions(items.as_deref().unwrap_or_default(), documents, route_ctx)?;
    run.bind_run(request)?;
    Ok(run)
}

#[cfg(all(test, feature = "test-support"))]
mod composition_authoring_tests;

#[cfg(test)]
pub(super) mod outcome_read_tests {
    use super::*;
    use fsl_foundation::RequestIndex;
    use fsl_replay::{DiagnosticReadError, OutcomeReadError};
    use ix_trace_rs::trace;

    struct NativeOnly;

    impl fsl_analyze::analyze::document::Negotiate for NativeOnly {
        fn negotiate(
            &mut self,
            item: &fsl_analyze::analyze::ClaimItem,
            candidates: &fsl_route::CandidateOutcome,
            _bounds: &filament_exact::Bounds,
            _storage: &filament_exact::StorageBudget,
            _cancel: &filament_exact::Cancel,
        ) -> Result<
            (
                fsl_route::routing::RouteDisposition,
                Option<fsl_analyze::analyze::DispositionDiagnostic>,
            ),
            filament_exact::Stop,
        > {
            if item.kind != filament_checked::model::capability::Capability::TemporalSatisfaction {
                return Ok((fsl_route::routing::RouteDisposition::InvalidRequest, None));
            }
            let fsl_route::CandidateOutcome::Candidates(set) = candidates else {
                panic!("the native temporal claim has a candidate");
            };
            let [candidate] = set.candidates() else {
                panic!("the native temporal claim has one candidate");
            };
            Ok((
                fsl_route::routing::RouteDisposition::Supported(candidate.clone()),
                None,
            ))
        }
    }

    pub(crate) fn actual_missing_stream_run() -> fsl_analyze::analyze::document::SettledRun {
        use fsl_analyze::provider::ProviderOptions;
        use fsl_foundation::budget::DiagnosticGrant;
        use serde_json::json;
        use std::fs;

        const SOURCE: &str = "language \"ix:native\" edition \"1-draft\";\n\
            profile values = \"filament.value.complete/v1\";\n\
            profile paths = \"filament.temporal.infinite-trace/v1\";\n\
            profile protocols = \"filament.protocol.finite-global/v1\";\n\
            model Queue = \"test/counter\";\n\
            protocol P using protocols over (q: Queue::Counter) on origin {\n\
              role c on Queue::Counter;\n\
              run parallel Both {\n\
                branch left sequence Left { }\n\
                branch right sequence Right { }\n\
              } join all [left, right];\n\
              finish Done as (d: Boolean) { d };\n\
            }\n\
            temporal WithinCapacity using paths over (q: Queue::Counter) clock \"model-steps\" on origin {\n\
              always holds(q.value <= 3)\n\
            }\n";
        let directory = tempfile::tempdir().expect("temporary prove workspace");
        fs::write(directory.path().join("workflow.fsl"), SOURCE).unwrap();
        fs::write(
            directory.path().join("counter.json"),
            include_bytes!("../../../tests/fixtures/cli-contract/counter.semantic-ir.json"),
        )
        .unwrap();
        let model = json!({"format":"semantic-ir/2.0.0","source":{"file":"counter.json",
            "authority":"contracts","identity":"counter-reference",
            "document":"CounterInput","formal_revision":1}});
        let source = json!({"file":"workflow.fsl","authority":"contracts","identity":"qsl-4546-run",
            "document":"ProveWorkflow","formal_revision":1});
        let snapshot = json!({"format":"filament.state.snapshot/v1",
            "identity":{"authority":"contracts","identity":"queue-start"},
            "observation":"current","model":{"identity":"test/counter"},
            "anchor":{"kind":"initialization","name":"queue-start"},
            "populations":[{"population":"ix://test/counter/counters","complete":true,
                "objects":[{"key":"queue-east","type":"ix://test/counter/Counter",
                    "fields":{"value":{"integer":"0"}}}]}]});
        fs::write(directory.path().join("start.json"), snapshot.to_string()).unwrap();
        let grant = DiagnosticGrant {
            retained_bytes: 1_000_000,
            scalar_limits: fsl_replay_base::limits::default_value_limits(),
            max_candidates: 1_000_000,
        };
        let request = json!({"format":"native-prove/1","request":{
            "models":[model],"documents":[{"file":"start.json"}],
            "program":{"source":source},
            "subject":{"protocol":{"protocol":"P",
                "over":{"reference":{"population":"ix://test/counter/counters","key":"queue-east"}},
                "roles":{"c":{"type":"model-binding","selection":"test/counter"}}}},
            "memory":[{"parallel":"P::Both","model":"ra"}],
            "items":[{"claim":"WithinCapacity"}],
            "diagnostics":{"load_buffering":grant}
        }});
        let path = directory.path().join("prove.json");
        fs::write(&path, request.to_string()).unwrap();
        let (run, _) = super::super::run_prove(
            &path,
            crate::command::RunLimits::default(),
            &crate::command::CommandLimits::prove(),
            &mut NativeOnly,
            Vec::new(),
            &ProviderOptions::default(),
            &filament_exact::Cancel::new(),
            None,
            None,
        )
        .expect("the source Prove request settles through production intake");
        run
    }

    #[test]
    #[trace("FSpec-FR-833-AC-20")]
    fn normalize_keeps_the_typed_missing_stream_from_an_applicable_result() {
        let mut run = actual_missing_stream_run();
        assert_eq!(
            run.document["items"][0]["result"], "proved",
            "{}",
            run.document
        );
        assert!(run.document["items"][0]
            .get("load_buffering_diagnostics")
            .is_some());
        run.document["items"][0]
            .as_object_mut()
            .unwrap()
            .remove("load_buffering_diagnostics");
        let error = match normalize(run) {
            Err(error) => error,
            Ok(_) => panic!("the real applicable run lost its stream"),
        };
        assert!(matches!(
            error,
            fsl_analyze::analyze::document::AnalyzeDocumentError::OutcomeRead(
                OutcomeReadError::Diagnostics(DiagnosticReadError::MissingStream(index))
            ) if index == RequestIndex::new(0)
        ));
    }
}

impl super::AnalyzeExecution<'_> {
    /// Read and settle one original effective composition with its retained owners.
    ///
    /// # Errors
    /// Returns original typed declaration, request and planner refusals. No caller
    /// premise supplies binding authority or replenishes native work allowances.
    #[implements("FSpec-FR-492-AC-17", "FSpec-FR-492-AC-19")]
    #[implements("FSpec-FR-492-AC-19", "FR-620-AC-21")]
    #[implements("FR-287-AC-15")]
    pub fn settle_composition(
        &self,
        request_index: u64,
        bytes: &[u8],
        limits: &fsl_replay::planner::ReadLimits,
        budget: fsl_replay::planner::Budget,
    ) -> Result<fsl_replay::planner::PlannerResult, Box<crate::command::RunError>> {
        let dependencies = self.composition_dependency_graphs(request_index)?;
        let fail = |refusal| {
            Box::new(crate::command::RunError::new(
                fsl_replay::Operation::Analyze,
                crate::command::RunCause::AnalyzeComposition(Box::new(refusal)),
                self.sources.clone(),
            ))
        };
        match &self.inputs.package {
            Package::Source(package) => self
                .admitted
                .settle_composition_bound(
                    request_index,
                    package,
                    &dependencies,
                    bytes,
                    limits,
                    budget,
                )
                .map_err(fail),
            Package::Admitted(_, _, _, package) => self
                .admitted
                .settle_composition_bound_admitted(
                    request_index,
                    package,
                    &dependencies,
                    bytes,
                    limits,
                    budget,
                )
                .map_err(fail),
        }
    }

    #[implements("FSpec-FR-492-AC-17", "FSpec-FR-492-AC-19")]
    #[implements("FSpec-FR-492-AC-19", "FR-620-AC-21")]
    #[implements("FR-287-AC-15")]
    fn composition_dependency_graphs(
        &self,
        request_index: u64,
    ) -> Result<fsl_replay::planner::DependencyGraphs, Box<crate::command::RunError>> {
        let result = match &self.inputs.package {
            Package::Source(package) => self
                .admitted
                .source_composition_dependency_graphs(request_index, package),
            Package::Admitted(_, bytes, supply, package) => {
                self.admitted.admitted_composition_dependency_graphs(
                    request_index,
                    package,
                    bytes,
                    supply.dependencies,
                )
            }
        };
        result.map_err(|refusal| {
            Box::new(crate::command::RunError::new(
                fsl_replay::Operation::Analyze,
                crate::command::RunCause::AnalyzeComposition(Box::new(refusal)),
                self.sources.clone(),
            ))
        })
    }
}

/// Why an admitted operation could not supply bounded canonical meaning.
#[derive(Debug, thiserror::Error)]
pub enum AnalyzeMeaningError {
    /// This operation has no complete native package/item meaning projection.
    #[error("the admitted operation has no complete canonical meaning projection")]
    Unavailable,
    /// The canonical encoder retained its original refusal.
    #[error(transparent)]
    Canonical(#[from] filament_canonical::Error),
    /// A canonical projection did not yield UTF-8.
    #[error(transparent)]
    Utf8(#[from] std::string::FromUtf8Error),
}

pub(super) enum Package<'a> {
    Source(&'a CheckedPackage),
    Admitted(
        &'a CheckedPackageV2,
        &'a [u8],
        HandoffSupply<'a>,
        &'a fsl_package::BarePackage<'a>,
    ),
}

/// The original strict package view and its raw handoff files, borrowed together.
pub(super) type AuthoredInductionHandoff<'a> =
    (&'a fsl_package::BarePackage<'a>, HandoffSupply<'a>);

pub(super) struct AnalyzeInputs<'a> {
    pub(super) evidence_mode: fsl_foundation::evidence::EvidenceMode,
    pub(super) package: Package<'a>,
    pub(super) documents: &'a DocumentProvision,
    pub(super) limits: AnalyzeLimits,
    pub(super) effective_certification: CertificationPolicy,
    pub(super) selections: &'a [ItemSelection],
    pub(super) subject: &'a SubjectSelection,
    pub(super) invocation: Option<&'a filament_semantic_value::value_path::InvocationDocumentRef>,
    pub(super) provider_options: &'a ProviderOptions,
    pub(super) frontend_deadline_ms: Option<u64>,
}

impl<'a> AnalyzeInputs<'a> {
    #[implements("FR-620-AC-19")]
    pub(super) fn source(
        package: &'a CheckedPackage,
        routed: &'a RoutedItems,
        provider_options: &'a ProviderOptions,
    ) -> Self {
        Self {
            evidence_mode: routed.evidence_mode,
            package: Package::Source(package),
            documents: &routed.documents,
            limits: routed.limits,
            effective_certification: CertificationPolicy::for_profile_selected(
                routed.certification,
                package.checker_record().assurance_profile_selected(),
            ),
            selections: routed.items.as_deref().unwrap_or_default(),
            subject: &routed.subject,
            invocation: routed.invocation.as_ref(),
            provider_options,
            frontend_deadline_ms: routed.deadline_ms,
        }
    }

    /// Read an original handoff supplied as package input to this request.
    /// A cold source request has no original handoff files to read.
    #[implements("FR-621-AC-51")]
    pub(super) fn authored_induction_handoff(&self) -> Option<AuthoredInductionHandoff<'a>> {
        match self.package {
            Package::Source(_) => None,
            Package::Admitted(_, _, supply, package) => Some((package, supply)),
        }
    }

    #[implements("FR-621-AC-34")]
    #[implements("FR-620-AC-19")]
    pub(super) fn required(&self, selected: &AnalyzeSelection<'_>, index: u64) -> bool {
        usize::try_from(index)
            .ok()
            .and_then(|index| selected.required(fsl_foundation::RequestIndex::new(index)))
            .unwrap_or(true)
    }

    #[ix_trace_rs::string_edge]
    #[implements("FR-621-AC-34")]
    #[implements("FSpec-FR-331-AC-77")]
    pub(super) fn validate_reached_limit(
        &self,
        request: &serde_json::Value,
        reached: &fsl_foundation::stop_record::StopRecord,
        provider: &fsl_route::BackendDescriptor,
        search: bool,
    ) -> Result<(), super::persisted::AnalyzeReadError> {
        if reached.setting == Some(Setting::ModelCheckSpillMemoryCeilingBytes.name()) {
            return validate_spill_ceiling(&self.limits, search, reached.bound.unwrap_or(0));
        }
        if let Some(setting) = reached
            .setting
            .and_then(Setting::from_name)
            .filter(|setting| NativeExecutionLimit::SETTINGS.contains(setting))
        {
            return validate_native_execution_limit(&self.limits, search, setting, reached.bound);
        }
        // A request's `limits` member is keyed by the limit's short name, the
        // last segment of its setting.
        let limit = reached
            .setting
            .and_then(|setting| setting.rsplit('.').next());
        let expected = ["check", "temporal", "hybrid", "probabilistic"]
            .iter()
            .find_map(|family| {
                request
                    .get(*family)?
                    .get("limits")?
                    .get(limit?)?
                    .as_u64()
            })
            .or_else(|| {
                meaning_settings(&self.limits)
                    .get(reached.setting?)
                    .copied()
            })
            .or_else(|| {
                (limit == Some("max_cases"))
                    .then(|| provider.max_cases().map(std::num::NonZeroU64::get))
                    .flatten()
            });
        if expected.is_some_and(|expected| Some(expected) != reached.bound) {
            return Err(super::persisted::AnalyzeReadError::Context(
                "/items/record/cause/value",
            ));
        }
        Ok(())
    }

    #[implements("FR-621-AC-34")]
    pub(super) fn wire_graph(
        &self,
        selected: &AnalyzeSelection<'_>,
        ctx: &fsl_eval::context::EvalContext<'_>,
    ) -> Result<fsl_package_base::wire_id::WireGraph, super::persisted::AnalyzeReadError> {
        let bytes = match &self.package {
            Package::Source(_) => {
                let emission = selected.source_emission().ok_or_else(|| {
                    super::persisted::AnalyzeReadError::Identity("no complete emission".to_owned())
                })?;
                emission.package().bytes()
            }
            Package::Admitted(_, bytes, _, _) => bytes,
        };
        Ok(
            fsl_package_base::wire_id::WireGraph::read_package_bytes_bounded(
                bytes,
                ctx.bounds(),
                ctx.builder(),
            )?,
        )
    }

    #[implements("FR-620-AC-19")]
    pub(super) fn package_identity(
        &self,
        selected: &AnalyzeSelection<'_>,
        max_bytes: u64,
    ) -> Result<String, AnalyzeMeaningError> {
        let identity = match &self.package {
            Package::Source(_) => selected
                .source_emission()
                .ok_or(AnalyzeMeaningError::Unavailable)?
                .package()
                .identity()
                .clone(),
            Package::Admitted(package, _, _, _) => ContractSourceV1 {
                name: package.name().into(),
                lock: package.lock().clone(),
            },
        };
        Ok(String::from_utf8(filament_canonical::to_vec(
            &identity,
            Limits::new(max_bytes),
        )?)?)
    }

    #[implements("FR-620-AC-19")]
    pub(super) fn canonical_request(
        &self,
        selected: &AnalyzeSelection<'_>,
        sources: &crate::Sources,
        max_bytes: u64,
    ) -> Result<Vec<u8>, AnalyzeMeaningError> {
        self.with_request_meaning(selected, sources, max_bytes, |meaning| {
            filament_canonical::to_vec(meaning, Limits::new(max_bytes))
        })
    }

    pub(super) fn recovery_meaning_digest(
        &self,
        selected: &AnalyzeSelection<'_>,
        sources: &crate::Sources,
        max_bytes: u64,
        storage: &mut dyn filament_canonical::Reservation,
    ) -> Result<[u8; 32], AnalyzeMeaningError> {
        use sha2::{Digest, Sha256};
        self.with_request_meaning(selected, sources, max_bytes, |meaning| {
            let mut digest = Sha256::new();
            filament_canonical::encode_with_reservation(
                &mut digest,
                meaning,
                Limits::new(max_bytes),
                storage,
            )?;
            Ok(digest.finalize().into())
        })
    }

    fn with_request_meaning<T>(
        &self,
        selected: &AnalyzeSelection<'_>,
        sources: &crate::Sources,
        max_bytes: u64,
        encode: impl FnOnce(&Meaning<'_>) -> Result<T, filament_canonical::Error>,
    ) -> Result<T, AnalyzeMeaningError> {
        if self
            .selections
            .iter()
            .any(|selection| selection.simulation.is_some())
        {
            return Err(AnalyzeMeaningError::Unavailable);
        }
        let emission = match self.package {
            Package::Source(_) => Some(
                selected
                    .source_emission()
                    .ok_or(AnalyzeMeaningError::Unavailable)?,
            ),
            Package::Admitted(_, _, _, _) => None,
        };
        let (package, dependencies) = match &self.package {
            Package::Source(package) => (
                emission
                    .as_ref()
                    .ok_or(AnalyzeMeaningError::Unavailable)?
                    .package()
                    .bytes(),
                package
                    .dependencies()
                    .keys()
                    .map(|identity| {
                        let emission = fsl_package::dependency_emission(package, identity)
                            .ok_or(AnalyzeMeaningError::Unavailable)?;
                        Ok((identity.as_str(), emission))
                    })
                    .collect::<Result<Vec<_>, AnalyzeMeaningError>>()?,
            ),
            Package::Admitted(_, bytes, _, _) => (*bytes, Vec::new()),
        };
        let dependency_content = match &self.package {
            Package::Source(_) => dependencies
                .iter()
                .map(|(identity, emission)| Content {
                    authority: "",
                    identity,
                    bytes: emission.package().bytes(),
                })
                .collect(),
            Package::Admitted(_, _, supply, _) => supply
                .dependencies
                .iter()
                .map(|dependency| Content {
                    authority: "",
                    identity: &dependency.identity,
                    bytes: &dependency.bytes,
                })
                .collect(),
        };
        let sources = sources
            .as_slice()
            .iter()
            .map(|source| Content {
                authority: source.reference().authority(),
                identity: source.reference().identity(),
                bytes: source.text().as_bytes(),
            })
            .collect();
        let documents = self
            .documents
            .iter()
            .map(|(identity, bytes)| Content {
                authority: &identity.authority,
                identity: &identity.identity,
                bytes,
            })
            .collect();
        // Both the typed search option and its caller override use the
        // original dedicated field. Equal effective searches have one key.
        let mut settings = meaning_settings(&self.limits);
        let spill = settings
            .remove(Setting::ModelCheckSpillMemoryCeilingBytes.name())
            .map(|bytes| bytes.to_string());
        let settings = settings
            .into_iter()
            .map(|(name, value)| (name, value.to_string()))
            .collect();
        let required = selected
            .requests()
            .iter()
            .map(|request| {
                request["request_index"]
                    .as_u64()
                    .and_then(|index| usize::try_from(index).ok())
                    .and_then(|index| selected.required(fsl_foundation::RequestIndex::new(index)))
                    .unwrap_or(true)
            })
            .collect();
        let declared = self
            .selections
            .iter()
            .map(DeclaredMeaning::selected)
            .collect();
        let fingerprint =
            self.limits
                .effective_model_check_search()
                .fingerprint
                .map(|fingerprint| Fingerprint {
                    bits: fingerprint.bits.get(),
                    seed: fingerprint.seed.to_hex(),
                });
        let subject = self.subject.canonical_subject(max_bytes)?;
        let memory = self
            .subject
            .memory
            .iter()
            .map(|selection| Memory {
                parallel: selection.parallel.as_str(),
                model: selection.model.label(),
            })
            .collect();
        let invocation = self.invocation.map(|invocation| {
            vec![
                invocation.authority.as_str(),
                invocation.identity.as_str(),
                invocation.revision_namespace.as_str(),
                invocation.revision.as_str(),
            ]
        });
        let diagnostics = self.limits.diagnostics.map(|grant| DiagnosticMeaning {
            retained_bytes: grant.retained_bytes.to_string(),
            max_candidates: grant.max_candidates.to_string(),
            scalar: grant
                .scalar_limits
                .bounds()
                .into_iter()
                .map(|(setting, bound)| (setting.name(), bound.to_string()))
                .collect(),
        });
        let meaning = Meaning {
            package,
            dependencies: dependency_content,
            sources,
            documents,
            requests: selected.requests(),
            settings,
            required,
            require_certified: self.effective_certification
                == CertificationPolicy::RequireCertified,
            checked_evidence: self.evidence_mode.is_checked(),
            fingerprint,
            spill,
            subject: &subject,
            memory,
            invocation,
            diagnostics,
            declared,
            selected: selected
                .indexed_providers()
                .map(|(index, provider)| ProviderMeaning {
                    request_index: index.get().to_string(),
                    backend: provider.id().as_str(),
                    origin: match provider.origin() {
                        fsl_route::ProviderOrigin::Linked => "linked",
                        fsl_route::ProviderOrigin::Process => "process",
                    },
                    defaults: provider.option_defaults(),
                    max_cases: provider.max_cases().map(|value| value.get().to_string()),
                    solver_steps: provider
                        .solver_bounds()
                        .and_then(|bounds| bounds.max_solver_steps)
                        .map(|value| value.to_string()),
                    solver_time: provider
                        .solver_bounds()
                        .and_then(|bounds| bounds.max_solver_time)
                        .map(|value| value.to_string()),
                })
                .collect(),
            routes: selected
                .requests()
                .iter()
                .map(|request| {
                    request["request_index"]
                        .as_u64()
                        .and_then(|index| {
                            usize::try_from(index).ok().and_then(|index| {
                                selected.route(fsl_foundation::RequestIndex::new(index))
                            })
                        })
                        .map(|route| match route {
                            fsl_analyze::analyze::ItemRoute::InProcess => "in-process",
                            fsl_analyze::analyze::ItemRoute::Negotiated => "negotiated",
                        })
                })
                .collect(),
            operation_deadline_ms: match self.limits.deadline {
                DeadlineSupply::Unbounded => None,
                DeadlineSupply::Milliseconds(value) => Some(value.to_string()),
            },
            frontend_deadline_ms: self.frontend_deadline_ms.map(|value| value.to_string()),
            provider_limits: {
                let limits = self.provider_options.provider_limits;
                [
                    limits.max_frame_bytes,
                    limits.max_total_bytes,
                    limits.deadline_ms,
                    limits.grace_ms,
                    limits.max_stderr_bytes,
                    limits.max_memory_bytes,
                    limits.max_cpu_ms,
                ]
                .map(|value| value.to_string())
            },
        };
        Ok(encode(&meaning)?)
    }
}

/// Check that a persisted native capacity stop records the effective bound.
#[implements("FR-255-AC-83")]
fn validate_native_execution_limit(
    limits: &AnalyzeLimits,
    search: bool,
    setting: Setting,
    bound: Option<u64>,
) -> Result<(), super::persisted::AnalyzeReadError> {
    use super::persisted::AnalyzeReadError;

    if !search {
        return Err(AnalyzeReadError::Unsupported("/items/request"));
    }
    let expected = limits
        .engines
        .get(setting)
        .or_else(|| setting.default_bound());
    if bound != expected {
        return Err(AnalyzeReadError::Context("/items/record/cause/value"));
    }
    Ok(())
}

#[derive(Serialize, FixedShape)]
struct Content<'a> {
    authority: &'a str,
    identity: &'a str,
    bytes: &'a [u8],
}

#[derive(Serialize, FixedShape)]
struct Fingerprint {
    bits: u8,
    seed: String,
}

#[derive(Serialize, FixedShape)]
struct Memory<'a> {
    parallel: &'a str,
    model: &'a str,
}

#[derive(Serialize, FixedShape)]
struct DiagnosticMeaning {
    retained_bytes: String,
    max_candidates: String,
    scalar: BTreeMap<&'static str, String>,
}

#[derive(Serialize, FixedShape)]
struct ProviderMeaning<'a> {
    request_index: String,
    backend: &'a str,
    origin: &'static str,
    defaults: &'a BTreeMap<String, String>,
    max_cases: Option<String>,
    solver_steps: Option<String>,
    solver_time: Option<String>,
}

struct DeclaredMeaning<'a> {
    claim: Option<&'a str>,
    kind: Option<&'a str>,
    backend: Option<&'a str>,
    options: Option<&'a BTreeMap<String, String>>,
    correspondence: Option<&'a serde_json::Value>,
    premises: Option<&'a serde_json::Value>,
    assessed_root: Option<&'a serde_json::Value>,
    effect_decisions: Option<&'a serde_json::Value>,
    population: Option<&'a serde_json::Value>,
    assessment: Option<&'a str>,
    execution_instance: Option<&'a fsl_foundation::WorkflowInstanceKey>,
    workflow_bindings: Option<
        &'a fsl_analyze::protocol_analysis::recording_workflow_bindings::RecordingWorkflowBindings,
    >,
}

impl<'a> DeclaredMeaning<'a> {
    #[implements("FSpec-FR-520-AC-22", "FSpec-FR-520-AC-23")]
    fn selected(selection: &'a ItemSelection) -> Self {
        Self {
            claim: selection.claim.as_deref(),
            kind: selection.kind.as_deref(),
            backend: selection.backend.as_deref(),
            options: selection.options.as_ref(),
            correspondence: selection.correspondence.as_ref(),
            premises: selection.premises.as_ref(),
            assessed_root: selection.assessed_root.as_ref(),
            effect_decisions: selection.effect_decisions.as_ref(),
            population: selection.population.as_ref(),
            execution_instance: selection.execution_instance.as_ref(),
            workflow_bindings: selection.workflow_bindings.as_ref(),
            assessment: selection.assessment.map(|mode| mode.word()),
        }
    }
}

struct Meaning<'a> {
    selected: Vec<ProviderMeaning<'a>>,
    routes: Vec<Option<&'static str>>,
    operation_deadline_ms: Option<String>,
    frontend_deadline_ms: Option<String>,
    provider_limits: [String; 7],
    package: &'a [u8],
    dependencies: Vec<Content<'a>>,
    sources: Vec<Content<'a>>,
    documents: Vec<Content<'a>>,
    requests: &'a [serde_json::Value],
    settings: BTreeMap<&'static str, String>,
    required: Vec<bool>,
    require_certified: bool,
    checked_evidence: bool,
    fingerprint: Option<Fingerprint>,
    spill: Option<String>,
    subject: &'a [u8],
    memory: Vec<Memory<'a>>,
    invocation: Option<Vec<&'a str>>,
    diagnostics: Option<DiagnosticMeaning>,
    declared: Vec<DeclaredMeaning<'a>>,
}

#[implements("FR-620-AC-19")]
#[implements("FR-621-AC-34")]
#[implements("FR-255-AC-82")]
fn meaning_settings(limits: &AnalyzeLimits) -> BTreeMap<&'static str, u64> {
    let mut settings: BTreeMap<_, _> = limits
        .value
        .bounds()
        .into_iter()
        .map(|(setting, bound)| (setting.name(), bound))
        .collect();
    for group in [
        limits.subject.observation.bounds(),
        limits.subject.normalization.bounds(),
        limits.subject.emit.bounds(),
        limits.read.bounds(),
        limits.replay.bounds(),
    ] {
        settings.extend(
            group
                .into_iter()
                .map(|(setting, bound)| (setting.name(), bound)),
        );
    }
    settings.extend([
        (
            "expansion.max_candidates",
            limits.subject.expansion.max_candidates,
        ),
        ("explore.states", limits.simulation.max_states),
        ("explore.transitions", limits.simulation.max_transitions),
        ("simulation.max_steps", limits.simulation.max_steps),
        ("position_limit", limits.position_limit),
        (
            "observation.post_state_witness",
            u64::from(matches!(
                limits.subject.observation.post_state,
                fsl_semantics::model::observation::PostStateRange::Witness
            )),
        ),
    ]);
    for setting in fsl_analyze::analyze::ENGINE_SETTINGS {
        let bound = match setting {
            Setting::AnalysisPackingWorkspaceBytes => continue,
            Setting::ModelCheckSpillMemoryCeilingBytes => {
                limits
                    .effective_model_check_search()
                    .spill_memory_ceiling_bytes
            }
            _ => limits.engines.get(setting),
        };
        if let Some(bound) = bound {
            settings.insert(setting.name(), bound);
        }
    }
    settings
}

/// Only the original declaration and route establish an applicable search.
#[implements("FR-621-AC-34", "FSpec-FR-331-AC-77")]
fn validate_spill_ceiling(
    limits: &AnalyzeLimits,
    search: bool,
    reached: u64,
) -> Result<(), super::persisted::AnalyzeReadError> {
    use super::persisted::AnalyzeReadError;
    if !search {
        return Err(AnalyzeReadError::Unsupported("/items/request"));
    }
    // Spill is caller-owned. In-memory search cannot reach a spill ceiling.
    if limits
        .effective_model_check_search()
        .spill_memory_ceiling_bytes
        != Some(reached)
    {
        return Err(AnalyzeReadError::Context("/items/record/cause/value"));
    }
    Ok(())
}

impl Encode for DeclaredMeaning<'_> {
    #[implements("FR-620-AC-19", "FSpec-FR-520-AC-22", "FSpec-FR-520-AC-23")]
    fn encode_into<S: Sink + ?Sized>(&self, writer: &mut Writer<'_, S>) -> Result<(), Error> {
        writer.begin_object()?;
        macro_rules! field { ($($name:ident),+ $(,)?) => { $(
            writer.name(stringify!($name))?;
            writer.serialize(&self.$name)?;
        )+ }; }
        field!(
            claim,
            kind,
            backend,
            options,
            assessment,
            execution_instance,
            workflow_bindings
        );
        for (name, value) in [
            ("correspondence", self.correspondence),
            ("premises", self.premises),
            ("assessed_root", self.assessed_root),
            ("effect_decisions", self.effect_decisions),
            ("population", self.population),
        ] {
            writer.name(name)?;
            match value {
                Some(value) => value.encode_into(writer)?,
                None => writer.null()?,
            }
        }
        writer.end_object()
    }
}

impl Encode for Meaning<'_> {
    #[implements("FR-620-AC-19")]
    fn encode_into<S: Sink + ?Sized>(&self, writer: &mut Writer<'_, S>) -> Result<(), Error> {
        writer.begin_object()?;
        macro_rules! field { ($($name:ident),+ $(,)?) => { $(
            writer.name(stringify!($name))?;
            writer.serialize(&self.$name)?;
        )+ }; }
        field!(
            package,
            dependencies,
            sources,
            documents,
            settings,
            required,
            require_certified,
            checked_evidence,
            fingerprint,
            spill,
            subject,
            memory,
            invocation,
            diagnostics,
            selected,
            routes,
            operation_deadline_ms,
            frontend_deadline_ms,
            provider_limits
        );
        writer.name("requests")?;
        writer.begin_array()?;
        for request in self.requests {
            request.encode_into(writer)?;
        }
        writer.end_array()?;
        writer.name("declared")?;
        writer.begin_array()?;
        for selection in &self.declared {
            selection.encode_into(writer)?;
        }
        writer.end_array()?;
        writer.end_object()
    }
}

#[cfg(test)]
mod spill_ceiling_tests {
    use super::super::persisted::AnalyzeReadError;
    use super::*;
    use ix_trace_rs::trace;

    #[test]
    #[trace("FR-255-AC-83")]
    fn native_execution_limits_read_back_the_effective_bound() {
        let mut limits = AnalyzeLimits::published(DeadlineSupply::Unbounded);
        for setting in NativeExecutionLimit::SETTINGS {
            let default = setting.default_bound().expect("published capacity");
            validate_native_execution_limit(&limits, true, setting, Some(default)).unwrap();
            assert!(validate_native_execution_limit(&limits, false, setting, Some(default)).is_err());
            assert!(validate_native_execution_limit(&limits, true, setting, None).is_err());
            assert!(limits.engines.set(setting, 7));
            assert!(validate_native_execution_limit(&limits, true, setting, Some(default)).is_err());
            validate_native_execution_limit(&limits, true, setting, Some(7)).unwrap();
        }
    }

    #[test]
    #[trace("FR-621-AC-34")]
    fn spill_ceiling_must_match_the_effective_search_even_when_absent() {
        let mut limits = AnalyzeLimits::published(DeadlineSupply::Unbounded);
        let check = |limits: &AnalyzeLimits, value| validate_spill_ceiling(limits, true, value);
        assert!(matches!(
            check(&limits, 37),
            Err(AnalyzeReadError::Context("/items/record/cause/value"))
        ));
        limits.model_check_search.spill_memory_ceiling_bytes = Some(37);
        check(&limits, 37).unwrap();
        assert!(limits
            .engines
            .set(Setting::ModelCheckSpillMemoryCeilingBytes, 1024));
        assert!(matches!(
            check(&limits, 37),
            Err(AnalyzeReadError::Context("/items/record/cause/value"))
        ));
        check(&limits, 1024).unwrap();
    }

    #[test]
    #[trace("FR-621-AC-34", "FSpec-FR-331-AC-77")]
    fn spill_ceiling_requires_an_admitted_state_search() {
        let mut limits = AnalyzeLimits::published(DeadlineSupply::Unbounded);
        limits.model_check_search.spill_memory_ceiling_bytes = Some(37);
        assert!(matches!(
            validate_spill_ceiling(&limits, false, 37),
            Err(AnalyzeReadError::Unsupported("/items/request"))
        ));
    }
}

#[cfg(test)]
mod recording_selection_meaning_tests {
    use super::*;
    use ix_trace_rs::trace;
    use serde_json::{json, Value};

    #[trace("TC-721", "FR-255-AC-82")]
    #[test]
    fn packing_workspace_does_not_change_recorded_execution_meaning() {
        let mut limits = AnalyzeLimits::published(DeadlineSupply::Unbounded);
        let meaning = meaning_settings(&limits);
        let stage_limits = limits.replay_stage_limits();
        let packing = Setting::AnalysisPackingWorkspaceBytes;
        for bytes in [0, 4096] {
            assert!(limits.engines.set(packing, bytes));
            assert_eq!(limits.engines.packing_workspace_bytes(), Some(bytes));
            assert_eq!(meaning_settings(&limits), meaning);
            assert_eq!(limits.replay_stage_limits(), stage_limits);
        }
    }

    fn meaning(value: &Value) -> Vec<u8> {
        let selection = super::super::super::wire::decode_item_selection(value.clone()).unwrap();
        filament_canonical::to_vec(&DeclaredMeaning::selected(&selection), Limits::new(1 << 20))
            .unwrap()
    }

    #[test]
    #[trace("FSpec-FR-520-AC-23")]
    fn selected_workflow_authority_keys_and_both_selectors_change_declared_meaning() {
        let selected = json!({"claim":"Flow","kind":"global-conformance",
        "recording":{"authority":"test","identity":"recording"},
        "workflow_bindings":{"authority":"runtime-B","entries":[
            {"observation":3,"activation":1,"instance":{"authority":"runtime-B",
                "kind":"workflow-instance","identity":[0,255,128]}},
            {"observation":0,"activation":4,"instance":{"authority":"runtime-B",
                "kind":"workflow-instance","identity":[0,255,129]}}
        ]}});
        let original = meaning(&selected);
        let encoded: Value = serde_json::from_slice(&original).unwrap();
        assert_eq!(encoded["workflow_bindings"], selected["workflow_bindings"]);
        for (pointer, replacement) in [
            ("/workflow_bindings/authority", json!("runtime-C")),
            (
                "/workflow_bindings/entries/0/instance/authority",
                json!("runtime-C"),
            ),
            (
                "/workflow_bindings/entries/0/instance/identity/2",
                json!(129),
            ),
            ("/workflow_bindings/entries/0/observation", json!(2)),
            ("/workflow_bindings/entries/0/activation", json!(2)),
        ] {
            let mut changed = selected.clone();
            *changed.pointer_mut(pointer).unwrap() = replacement;
            assert_ne!(meaning(&changed), original, "{pointer}");
        }
        let mut reordered = selected;
        reordered["workflow_bindings"]["entries"]
            .as_array_mut()
            .unwrap()
            .reverse();
        assert_ne!(
            meaning(&reordered),
            original,
            "supplied entry order is retained"
        );
    }

    #[test]
    #[trace("FSpec-FR-520-AC-22")]
    fn selected_origin_opaque_key_changes_declared_meaning() {
        let mut selected = json!({"execution_instance":{"authority":"runtime-B",
            "kind":"workflow-instance","identity":[0,255,128]}});
        let original = meaning(&selected);
        let encoded: Value = serde_json::from_slice(&original).unwrap();
        assert_eq!(
            encoded["execution_instance"],
            selected["execution_instance"]
        );
        selected["execution_instance"]["identity"][2] = json!(129);
        assert_ne!(meaning(&selected), original);
    }
}
