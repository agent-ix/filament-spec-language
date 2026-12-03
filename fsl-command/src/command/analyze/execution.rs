// SPDX-License-Identifier: AGPL-3.0-or-later
//! Admitted operation meaning borrowed from the original analyze owners.

use ix_trace_rs::implements;
use std::collections::BTreeMap;

use filament_contract_model::{CheckedPackageV2, ContractSourceV1};
use fsl_analyze::analyze::document::{AnalyzeSelection, ItemSelection, SubjectSelection};
use fsl_analyze::analyze::AnalyzeLimits;
use fsl_foundation::SettingLimits;
use fsl_package::{CheckedPackage, DependencyArtifact};
use fsl_replay::CertificationPolicy;
use fsl_semantics::model::observation::DocumentProvision;
use quire_canonical::{Encode, Error, FixedShape, Limits, Sink, Writer};
use serde::Serialize;

use super::RoutedItems;

/// Why an admitted operation could not supply bounded canonical meaning.
#[derive(Debug, thiserror::Error)]
pub enum AnalyzeMeaningError {
    /// This operation has no complete admitted emission available.
    #[error("the admitted operation has no complete package emission")]
    Unavailable,
    /// The canonical encoder retained its original refusal.
    #[error(transparent)]
    Canonical(#[from] quire_canonical::Error),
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
    documents: &'a DocumentProvision,
    pub(super) limits: AnalyzeLimits,
    certification: Option<CertificationPolicy>,
    selections: &'a [ItemSelection],
    subject: &'a SubjectSelection,
    invocation: Option<&'a fsl_foundation::witness::InvocationDocumentRef>,
}

impl<'a> AnalyzeInputs<'a> {
    #[implements("FR-620-AC-19")]
    pub(super) fn source(package: &'a CheckedPackage, routed: &'a RoutedItems) -> Self {
        Self {
            package: Package::Source(package),
            documents: &routed.documents,
            limits: routed.limits,
            certification: routed.certification,
            selections: routed.items.as_deref().unwrap_or_default(),
            subject: &routed.subject,
            invocation: routed.invocation.as_ref(),
        }
    }

    #[implements("FR-620-AC-19")]
    pub(super) fn package(
        package: &'a CheckedPackageV2,
        native: &'a fsl_package::BarePackage<'a>,
        bytes: &'a [u8],
        dependencies: &'a [DependencyArtifact],
        documents: &'a DocumentProvision,
        limits: AnalyzeLimits,
        certification: Option<CertificationPolicy>,
        selections: &'a [ItemSelection],
        subject: &'a SubjectSelection,
        invocation: Option<&'a fsl_foundation::witness::InvocationDocumentRef>,
    ) -> Self {
        Self {
            package: Package::Admitted(package, bytes, dependencies, native),
            documents,
            limits,
            certification,
            selections,
            subject,
            invocation,
        }
    }

    #[implements("FR-621-AC-34")]
    pub(super) fn required(&self, index: u64) -> bool {
        usize::try_from(index)
            .ok()
            .and_then(|index| self.selections.get(index))
            .and_then(|selection| selection.required)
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
        Ok(String::from_utf8(quire_canonical::to_vec(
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
            || (!self.selections.is_empty() && selected.requests().len() != self.selections.len())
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
                    .iter()
                    .map(|(identity, _)| {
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
                    .and_then(|index| self.selections.get(index))
                    .and_then(|selection| selection.required)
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
            require_certified: self.certification == Some(CertificationPolicy::RequireCertified),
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
        };
        Ok(quire_canonical::to_vec(&meaning, Limits::new(max_bytes))?)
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
            diagnostics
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
