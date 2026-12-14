// SPDX-License-Identifier: AGPL-3.0-or-later
//! Probabilistic satisfaction dispatched over the package's own claim forms.

use filament_checked::model::capability::Capability;
use filament_semantic_value::provenance::OccurrenceKey;
use fsl_foundation::{BackendId, RequestIndex};
use fsl_package::CheckedNodeId;
use fsl_route::request::ExtentClassification;
use fsl_route::{EvidenceKind, ItemEvidence};
use fsl_semantics::check::{capability_applies_to_declaration, capability_from_wire};
use ix_trace_rs::implements;

use super::super::{candidate_list, invalid_kind, unknown_option, ItemSelection, ResolvedClaim};
use super::{ClaimReads, PackageRunError, Resolution};

impl<'r, 'a: 'r> ClaimReads<'r, 'a> {
    #[implements("FR-940-AC-39")]
    pub(super) fn probability(
        &self,
        index: RequestIndex,
        name: &str,
        declaration: &CheckedNodeId,
        ordinal: u64,
        selection: &ItemSelection,
    ) -> Result<Resolution<()>, PackageRunError> {
        let fault = || PackageRunError::Document(super::AnalyzeDocumentError::Fault);
        let input = self.input.ok_or_else(fault)?;
        let node = input.prepare_node_key(declaration).map_err(|failure| {
            super::input_refusal(
                fsl_eval::simulation::model::PendingPackageForm::Preparation(failure),
            )
        })?;
        let occurrence = OccurrenceKey::new(
            node,
            filament_exact::Origin::new(filament_exact::Role::new("claim"), ordinal),
        );
        let kind = match selection.kind.as_deref() {
            Some(label) => match capability_from_wire(label) {
                Ok(kind) => kind,
                Err(_) => {
                    return Ok(Resolution::Settled(invalid_kind(
                        index,
                        Some(name),
                        "unknown-kind",
                    )));
                }
            },
            None => Capability::ProbabilisticSatisfaction,
        };
        let decoded = match package_probabilistic_input(index, name, selection) {
            Ok(decoded) => decoded,
            Err(settled) => return Ok(settled),
        };
        if decoded.is_some() && kind != Capability::ProbabilisticSatisfaction {
            return Ok(Resolution::Settled(super::super::invalid_value(
                index,
                name,
                "probabilistic",
            )));
        }
        let default = super::super::ProbabilisticSelectionInput {
            selection: Ok(super::super::ProbabilisticSelection::default()),
            stated_limits: Vec::new(),
        };
        let probabilistic_input = decoded.unwrap_or(&default);
        let probability =
            match super::super::probabilistic_item(probabilistic_input, EvidenceKind::Exact, false)
            {
                Ok(settings) => settings,
                Err(()) => {
                    return Ok(Resolution::Settled(super::super::invalid_value(
                        index,
                        name,
                        "probabilistic",
                    )));
                }
            };
        if probability.evidence == EvidenceKind::Statistical {
            return Err(PackageRunError::Pending(super::PendingPackageFamily {
                request_index: Some(index),
                family: super::PendingFamily::ProbabilityForm("missing-claim-profile"),
                node: Some(declaration.clone()),
                note: None,
            }));
        }
        let form = input
            .probability_claim_form(&occurrence)
            .map_err(|failure| match failure {
                fsl_package::ProbabilityReadFailure::Form(
                    fsl_package::BareClauseRefusal::Pending { fact, node },
                ) => PackageRunError::Pending(super::PendingPackageFamily {
                    request_index: Some(index),
                    family: super::PendingFamily::ProbabilityForm(fact),
                    node: Some(node),
                    note: None,
                }),
                fsl_package::ProbabilityReadFailure::Form(
                    fsl_package::BareClauseRefusal::Stopped(original),
                ) => super::input_refusal(
                    fsl_eval::simulation::model::PendingPackageForm::Preparation(original.into()),
                ),
                fsl_package::ProbabilityReadFailure::Form(
                    fsl_package::BareClauseRefusal::Selection(_),
                ) => fault(),
                fsl_package::ProbabilityReadFailure::Preparation(original) => super::input_refusal(
                    fsl_eval::simulation::model::PendingPackageForm::Preparation(original),
                ),
            })?;
        let named = selection.backend.as_deref().map(BackendId::new);
        let backend_options = selection.options.clone().unwrap_or_default();
        if capability_applies_to_declaration(
            kind,
            filament_checked::model::capability::DeclarationFamily::Probabilistic,
        ) {
            if let Some(refused) = unknown_option(
                index,
                Some(name),
                self.registry,
                named.as_ref(),
                &backend_options,
            ) {
                return Ok(Resolution::Settled(refused));
            }
        }
        let candidates = self.registry.candidates_for_evidence(
            kind,
            &ItemEvidence::Kind(probability.evidence),
            named.as_ref(),
        );
        let own_subject = self.own_subject(index, selection)?;
        let item = super::ClaimItem {
            request_index: index,
            claim: form.occurrence,
            kind,
            extent: ExtentClassification::Unbounded {
                finite_bound_available: false,
            },
            backend: named,
            candidates: candidate_list(&candidates),
            options: super::options(selection, backend_options),
            form: (kind == Capability::ProbabilisticSatisfaction)
                .then_some(super::ItemForm::Probabilistic(probability)),
        };
        Ok(Resolution::Claim(
            Box::new(ResolvedClaim {
                item,
                claim_name: name.to_owned(),
                candidates,
                subject: own_subject.clone(),
                unrouted: selection.unrouted_beyond_sampling()
                    || !own_subject.same_model(self.subject),
            }),
            (),
        ))
    }
}

fn package_probabilistic_input<'a>(
    index: RequestIndex,
    name: &str,
    selection: &'a ItemSelection,
) -> Result<Option<&'a super::super::ProbabilisticSelectionInput>, Resolution<()>> {
    super::super::decoded_probabilistic_input(index, name, selection).map_err(Resolution::Settled)
}

pub(super) fn item<'a>(
    input: &'a fsl_eval::simulation::model::PackageModelInput<'a>,
    binding: &super::SubjectBinding<'a>,
    limits: &super::AnalyzeLimits,
    item: &super::ClaimItem,
    form: &super::super::super::ProbabilisticItem,
) -> super::AnalyzeItem<'a> {
    let (EvidenceKind::Exact, super::super::super::ProbabilisticLimits::Exact(exact)) =
        (form.evidence, form.limits.under(&limits.engines))
    else {
        return super::AnalyzeItem::unadapted(
            item.request_index,
            item.kind,
            Some(filament_checked::model::capability::DeclarationFamily::Probabilistic),
        );
    };
    let binding = binding.clone();
    let limits = *limits;
    let occurrence = item.claim.clone();
    let index = item.request_index;
    super::AnalyzeItem::new(
        item.request_index,
        Capability::ProbabilisticSatisfaction,
        Some(filament_checked::model::capability::DeclarationFamily::Probabilistic),
        fsl_route::Mode::Unbounded,
        crate::exact_probabilistic::manifest::BACKEND_ID,
        move |cancel| {
            let model = input.input();
            let Some(probabilistic) = model.source_probabilistic else {
                return super::super::super::EngineReport::Refused(
                    super::super::super::Refusal::Failed(super::super::super::items::BROKEN),
                );
            };
            // The facts beside the claim are the checker's, built from the
            // same admitted form the input built the claim from.
            let facts = match input.probability_claim_form(&occurrence) {
                Ok(form) => Some(fsl_semantics::check::package_claim(form).1),
                Err(fsl_package::ProbabilityReadFailure::Form(
                    fsl_package::BareClauseRefusal::Stopped(original),
                )) => {
                    return super::super::super::EngineReport::Refused(
                        super::super::super::items::preparation_refusal(&original.into()),
                    )
                }
                Err(fsl_package::ProbabilityReadFailure::Form(
                    fsl_package::BareClauseRefusal::Selection(_)
                    | fsl_package::BareClauseRefusal::Pending { .. },
                )) => None,
                Err(fsl_package::ProbabilityReadFailure::Preparation(original)) => {
                    return super::super::super::EngineReport::Refused(
                        super::super::super::items::preparation_refusal(&original),
                    )
                }
            };
            let Some(claim) = probabilistic
                .claims()
                .iter()
                .find(|claim| claim.occurrence() == Some(&occurrence))
                .zip(facts.as_ref())
                .map(|(claim, facts)| fsl_replay::ClaimRef::new(claim, facts))
            else {
                return super::super::super::EngineReport::Refused(
                    super::super::super::Refusal::Failed(super::super::super::items::BROKEN),
                );
            };
            let simulation =
                super::super::super::request::probability_simulation(&model, &binding, &limits);
            super::super::super::exact::run_package_exact(
                index,
                crate::exact_probabilistic::ProductRequest {
                    subject: fsl_eval::model_subject::ModelSubject {
                        simulation,
                        proof_bounds: Vec::new(),
                    },
                    claim,
                    limits: exact,
                },
                cancel,
            )
        },
    )
}

#[cfg(test)]
mod tests {
    use super::super::super::{AnalyzeLimits, ItemSelection, ResolvedItem, SubjectSelection};
    use super::super::ClaimReads;
    use super::Resolution;
    use crate::analyze::{DeadlineSupply, SubjectBinding};
    use fsl_foundation::RequestIndex;
    use fsl_semantics::model::observation::DocumentProvision;

    // No trace tag: no declared criterion covers this programmatic-only
    // mismatch between raw and edge-decoded input.
    #[test]
    fn package_probability_route_settles_raw_only_input_as_invalid() {
        let checked = crate::analyze::document::probabilistic_input_tests::checked_package();
        let packages = fsl_model_intake::package_input(std::iter::empty::<&[u8]>())
            .expect("empty model package input");
        let emission = fsl_package::emit(
            &checked,
            &fsl_package::EmitRequest::new(fsl_package::EmitLimits::fixture()),
        )
        .expect("the checked fixture emits");
        let read_limits = fsl_package::V2ReadLimits::bounded(1 << 24);
        let admitted =
            fsl_package::admit_checked_package(emission.package().bytes(), &packages, read_limits)
                .expect("the emitted fixture admits");
        let mut budget = read_limits.native_join_limits().budget();
        let identities = fsl_package::identity_rows(&emission, &admitted, &mut budget)
            .expect("identity rows join");
        let equality = fsl_package::equality_witness(&emission, &admitted, &mut budget)
            .expect("equality rows join");
        let bare = fsl_package::BarePackage::new(&admitted)
            .with_supply(
                fsl_package::BareSupply {
                    identities: &identities,
                    equality: Some(&equality),
                },
                &mut budget,
            )
            .expect("the package supply joins");
        let input = fsl_eval::simulation::model::PackageModelInput::of(
            &bare,
            &packages,
            fsl_semantics::model::accounting::ModelNormalizationLimits::default(),
        )
        .expect("the package model input admits");
        let declaration = admitted
            .structural_key_at(0)
            .expect("the fixture has a checked node")
            .clone();
        assert!(bare.node_key(&declaration).is_some());
        let snapshots = DocumentProvision::new();
        let binding = SubjectBinding {
            universe_selectors: Vec::new(),
            packages: &packages,
            snapshots: &snapshots,
            initial: Vec::new(),
            universes: Vec::new(),
        };
        let limits = AnalyzeLimits::published(DeadlineSupply::Unbounded);
        let subject = SubjectSelection::default();
        let registry = fsl_route::Registry::new();
        let catalog = fsl_semantics::library::bundle::DefinitionCatalog::default();
        let supply = fsl_replay::HandoffSupply {
            dependencies: &[],
            identities: &[],
            equality: None,
            definition_catalog: &catalog,
        };
        let reads = ClaimReads {
            package: &bare,
            input: Some(&input),
            package_bytes: emission.package().bytes(),
            supply,
            binding: &binding,
            limits,
            subject: &subject,
            registry: &registry,
            explicit_items: true,
            invocation: None,
            source_observation: None,
        };
        let selection = ItemSelection {
            probabilistic: Some(serde_json::json!({"evidence": "exact"})),
            ..ItemSelection::default()
        };
        let result = reads.probability(RequestIndex::new(2), "P", &declaration, 0, &selection);
        let record = match result {
            Ok(Resolution::Settled(ResolvedItem::Settled { record, .. })) => record,
            Ok(Resolution::Settled(_)) => {
                panic!("the package probability route must settle an invalid item")
            }
            Ok(Resolution::Claim(_, _)) => {
                panic!("raw-only package probability input must settle as a refusal")
            }
            Err(_) => panic!("raw-only package probability input must settle as a refusal"),
        };
        assert_eq!(
            record.value().category(),
            filament_semantic_value::catalog::Category::Refusal
        );
    }
}
