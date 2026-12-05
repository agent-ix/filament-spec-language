// SPDX-License-Identifier: AGPL-3.0-or-later
//! Admitted operation meaning borrowed from the original analyze owners.

use ix_trace_rs::implements;
use std::collections::BTreeMap;

use filament_canonical::{Encode, Error, FixedShape, Limits, Sink, Writer};
use filament_contract_model::{CheckedPackageV2, ContractSourceV1};
use fsl_analyze::analyze::document::{AnalyzeSelection, ItemSelection, SubjectSelection};
use fsl_analyze::analyze::{AnalyzeLimits, DeadlineSupply};
use fsl_analyze::provider::ProviderOptions;
use fsl_foundation::SettingLimits;
use fsl_package::{CheckedPackage, DependencyArtifact};
use fsl_replay::CertificationPolicy;
use fsl_semantics::model::observation::DocumentProvision;
use serde::Serialize;

use super::RoutedItems;

#[cfg(all(test, feature = "test-support"))]
mod composition_authoring_tests;

impl super::AnalyzeExecution<'_> {
    /// Read and settle one original effective composition with its retained owners.
    ///
    /// # Errors
    /// Returns original typed declaration, request and planner refusals. No caller
    /// premise supplies binding authority or replenishes native work allowances.
    #[implements("FSpec-FR-492-AC-17", "FSpec-FR-492-AC-19")]
    pub fn settle_composition(
        &self,
        request_index: u64,
        bytes: &[u8],
        limits: &fsl_replay::planner::ReadLimits,
        budget: fsl_replay::planner::Budget,
    ) -> Result<fsl_replay::planner::PlannerResult, Box<crate::command::RunError>> {
        let dependencies = self.composition_dependency_graphs()?;
        let fail = |refusal| {
            Box::new(crate::command::RunError {
                cause: crate::command::RunCause::AnalyzeComposition(Box::new(refusal)),
                sources: self.sources.clone(),
            })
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
    fn composition_dependency_graphs(
        &self,
    ) -> Result<fsl_replay::planner::DependencyGraphs, Box<crate::command::RunError>> {
        let fail = || {
            Box::new(crate::command::RunError {
                cause: crate::command::RunCause::AnalyzeComposition(Box::new(
                    fsl_analyze::analyze::document::CompositionSettlementRefusal::Selection,
                )),
                sources: self.sources.clone(),
            })
        };
        let graph_error = |_| fail();
        let mut dependencies = fsl_replay::planner::DependencyGraphs::new();
        match &self.inputs.package {
            Package::Source(package) => {
                for identity in package.dependencies().keys() {
                    let emission = package.dependency_emission(identity).ok_or_else(&fail)?;
                    let graph = fsl_semantics::check::wire_id::WireGraph::of_package_bytes(
                        emission.package().bytes(),
                    )
                    .map_err(graph_error)?;
                    dependencies.insert(identity.as_str().to_owned(), graph);
                }
            }
            Package::Admitted(_, original, artifacts, package) => {
                dependencies.insert(
                    package.package().name().to_owned(),
                    fsl_semantics::check::wire_id::WireGraph::of_package_bytes(original)
                        .map_err(graph_error)?,
                );
                for artifact in *artifacts {
                    dependencies.insert(
                        artifact.identity.clone(),
                        fsl_semantics::check::wire_id::WireGraph::of_package_bytes(&artifact.bytes)
                            .map_err(graph_error)?,
                    );
                }
            }
        }
        Ok(dependencies)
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
        &'a [DependencyArtifact],
        &'a fsl_package::BarePackage<'a>,
    ),
}

pub(super) struct AnalyzeInputs<'a> {
    pub(super) package: Package<'a>,
    pub(super) documents: &'a DocumentProvision,
    pub(super) limits: AnalyzeLimits,
    pub(super) certification: Option<CertificationPolicy>,
    pub(super) effective_certification: CertificationPolicy,
    pub(super) selections: &'a [ItemSelection],
    pub(super) subject: &'a SubjectSelection,
    pub(super) invocation: Option<&'a fsl_foundation::witness::InvocationDocumentRef>,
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
            package: Package::Source(package),
            documents: &routed.documents,
            limits: routed.limits,
            certification: routed.certification,
            effective_certification: super::certification_for_profile(
                routed.certification,
                package.graph().assurance_profile_selected(),
            ),
            selections: routed.items.as_deref().unwrap_or_default(),
            subject: &routed.subject,
            invocation: routed.invocation.as_ref(),
            provider_options,
            frontend_deadline_ms: routed.deadline_ms,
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
    pub(super) fn validate_reached_limit(
        &self,
        request: &serde_json::Value,
        reached: &fsl_replay::planner::LimitFacts,
        provider: &fsl_route::BackendDescriptor,
    ) -> Result<(), super::persisted::AnalyzeReadError> {
        let expected = ["check", "temporal", "hybrid", "probabilistic"]
            .iter()
            .find_map(|family| {
                request
                    .get(*family)?
                    .get("limits")?
                    .get(&reached.limit)?
                    .as_u64()
            })
            .or_else(|| {
                meaning_settings(&self.limits)
                    .get(reached.setting.as_str())
                    .copied()
            })
            .or_else(|| {
                (reached.limit == "max_cases")
                    .then(|| provider.max_cases().map(std::num::NonZeroU64::get))
                    .flatten()
            });
        if expected.is_some_and(|expected| expected != reached.value) {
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
    ) -> Result<fsl_semantics::check::wire_id::WireGraph, String> {
        match &self.package {
            Package::Source(_) => {
                let emission = selected
                    .source_emission()
                    .ok_or_else(|| "no complete emission".to_owned())?;
                fsl_semantics::check::wire_id::WireGraph::of_package_bytes(
                    emission.package().bytes(),
                )
            }
            Package::Admitted(_, bytes, _, _) => {
                fsl_semantics::check::wire_id::WireGraph::of_package_bytes(bytes)
            }
        }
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
                        let emission = package
                            .dependency_emission(identity)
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
            Package::Admitted(_, _, dependencies, _) => dependencies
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
        let settings = meaning_settings(&self.limits)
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
            .map(|selection| DeclaredMeaning {
                claim: selection.claim.as_deref(),
                kind: selection.kind.as_deref(),
                backend: selection.backend.as_deref(),
                options: selection.options.as_ref(),
                correspondence: selection.correspondence.as_ref(),
                premises: selection.premises.as_ref(),
                assessed_root: selection.assessed_root.as_ref(),
                effect_decisions: selection.effect_decisions.as_ref(),
                population: selection.population.as_ref(),
                assessment: selection.assessment.map(|mode| mode.word()),
            })
            .collect();
        let fingerprint = self
            .limits
            .model_check_search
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
            scalar: fsl_replay::AccountingLimits(grant.scalar_limits)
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
            fingerprint,
            spill: self
                .limits
                .model_check_search
                .spill_memory_ceiling_bytes
                .map(|bytes| bytes.to_string()),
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
        Ok(filament_canonical::to_vec(
            &meaning,
            Limits::new(max_bytes),
        )?)
    }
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
    fingerprint: Option<Fingerprint>,
    spill: Option<String>,
    subject: &'a [u8],
    memory: Vec<Memory<'a>>,
    invocation: Option<Vec<&'a str>>,
    diagnostics: Option<DiagnosticMeaning>,
    declared: Vec<DeclaredMeaning<'a>>,
}

#[implements("FR-620-AC-19")]
fn meaning_settings(limits: &AnalyzeLimits) -> BTreeMap<&'static str, u64> {
    let mut settings: BTreeMap<_, _> = fsl_replay::AccountingLimits(limits.accounting)
        .bounds()
        .into_iter()
        .map(|(setting, bound)| (setting.name(), bound))
        .collect();
    for group in [
        limits.observation.bounds(),
        limits.normalization.bounds(),
        limits.emit.bounds(),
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
        ("expansion.max_candidates", limits.expansion.max_candidates),
        ("explore.states", limits.simulation.max_states),
        ("explore.transitions", limits.simulation.max_transitions),
        ("simulation.max_steps", limits.simulation.max_steps),
        ("position_limit", limits.position_limit),
        (
            "observation.post_state_witness",
            u64::from(matches!(
                limits.observation.post_state,
                fsl_semantics::model::observation::PostStateRange::Witness
            )),
        ),
    ]);
    for setting in fsl_analyze::analyze::ENGINE_SETTINGS {
        if let Some(bound) = limits.engines.get(setting) {
            settings.insert(setting.name(), bound);
        }
    }
    settings
}

impl Encode for DeclaredMeaning<'_> {
    #[implements("FR-620-AC-19")]
    fn encode_into<S: Sink + ?Sized>(&self, writer: &mut Writer<'_, S>) -> Result<(), Error> {
        writer.begin_object()?;
        macro_rules! field { ($($name:ident),+ $(,)?) => { $(
            writer.name(stringify!($name))?;
            writer.serialize(&self.$name)?;
        )+ }; }
        field!(claim, kind, backend, options, assessment);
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
