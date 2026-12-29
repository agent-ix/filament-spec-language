// SPDX-License-Identifier: AGPL-3.0-or-later
//! Probabilistic satisfaction dispatched over the package's own claim forms.

use filament_checked::model::capability::Capability;
use fsl_foundation::{BackendId, RequestIndex};
use fsl_package::CheckedNodeId;
use fsl_route::request::ExtentClassification;
use fsl_route::{EvidenceKind, ItemEvidence};
use fsl_semantics::check::{capability_applies_to_declaration, capability_from_wire};
use ix_trace_rs::implements;

use super::super::{candidate_list, invalid_kind, unknown_option, ItemSelection, ResolvedClaim};
use super::{ClaimReads, PackageRunError, Resolution};

impl<'r, 'a: 'r> ClaimReads<'_, 'r, 'a> {
    #[implements("FR-940-AC-39", "FR-940-AC-67", "FR-254-AC-16", "FR-254-AC-17")]
    pub(super) fn probability(
        &self,
        index: RequestIndex,
        name: &str,
        declaration: &CheckedNodeId,
        ordinal: u64,
        selection: &ItemSelection,
    ) -> Result<Resolution<()>, PackageRunError> {
        let fault = || PackageRunError::from(super::AnalyzeDocumentError::Fault);
        let input = self.input.ok_or_else(fault)?;
        let node = input
            .prepare_node_key(
                self.package,
                declaration,
                self.exec.bounds(),
                self.exec.builder(),
            )
            .map_err(super::input_refusal)?;
        let occurrence = self.occurrence_key(node, "claim", ordinal)?;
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
        let read_failure = |failure| match failure {
            fsl_package::ProbabilityReadFailure::Policy(policy) => PackageRunError::Policy(policy),
            fsl_package::ProbabilityReadFailure::Form(
                fsl_package::BareClauseRefusal::Pending { fact, node },
            ) => PackageRunError::Pending(Box::new(super::PendingPackageFamily {
                item: Some(super::PendingPackageItem::new(index, name, kind)),
                family: super::PendingFamily::ProbabilityForm(fact),
                node: Some(node),
                note: None,
            })),
            fsl_package::ProbabilityReadFailure::Form(
                fsl_package::BareClauseRefusal::Selection(_),
            ) => fault(),
            fsl_package::ProbabilityReadFailure::Form(fsl_package::BareClauseRefusal::Stopped(
                stop,
            )) => self.stopped(stop),
            fsl_package::ProbabilityReadFailure::Preparation(original) => super::input_refusal(
                fsl_eval::simulation::model::PendingPackageForm::Preparation(Box::new(original)),
            ),
        };
        if kind == Capability::ProbabilisticSatisfaction {
            if let Some(options) = selection.options.as_ref().filter(|options| {
                use crate::exact_probabilistic::manifest::{
                    EXACT_CHECK, EXACT_EVIDENCE, EXACT_ROUTE,
                };
                [EXACT_ROUTE, EXACT_EVIDENCE, EXACT_CHECK]
                    .iter()
                    .any(|name| options.contains_key(*name))
            }) {
                let named = selection.backend.as_deref().map(BackendId::new);
                if let Some(refused) = unknown_option(
                    index,
                    Some(name),
                    self.registry,
                    named.as_ref(),
                    options,
                    selection.prove_pointer_index,
                )
                .or_else(|| {
                    super::super::exact_route_refusal(index, name, selection, self.registry)
                }) {
                    return Ok(Resolution::Settled(refused));
                }
            }
        }
        if probability.evidence == EvidenceKind::Statistical {
            input
                .probability_claim_policy(&occurrence, self.exec.bounds(), self.exec.builder())
                .map_err(read_failure)?;
            return Err(PackageRunError::Pending(Box::new(
                super::PendingPackageFamily {
                    item: Some(super::PendingPackageItem::new(index, name, kind)),
                    family: super::PendingFamily::ProbabilityForm("missing-claim-profile"),
                    node: Some(declaration.clone()),
                    note: None,
                },
            )));
        }
        let prepared = input
            .prepared_probability_claim(&occurrence, self.exec.bounds(), self.exec.builder())
            .map_err(|original| {
                super::input_refusal(
                    fsl_eval::simulation::model::PendingPackageForm::Preparation(Box::new(
                        original,
                    )),
                )
            })?;
        if prepared.is_none() {
            input
                .probability_claim_form(&occurrence, self.exec.bounds(), self.exec.builder())
                .map_err(read_failure)?;
            // A readable form must already have its original prepared pair.
            // Pending forms above keep their existing typed refusal.
            return Err(fault());
        }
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
                selection.options.as_ref().unwrap_or(&backend_options),
                selection.prove_pointer_index,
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
            claim: occurrence,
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

#[implements("FR-940-AC-39", "FR-940-AC-67")]
pub(super) fn item<'a: 'e, 'e>(
    input: &'a fsl_eval::simulation::model::PackageModelInput<'a>,
    binding: &super::SubjectBinding<'a>,
    limits: &super::AnalyzeLimits,
    item: &super::ClaimItem,
    form: &super::super::super::ProbabilisticItem,
    exec: &'e fsl_eval::context::EvalContext<'e>,
) -> super::AnalyzeItem<'e> {
    let (EvidenceKind::Exact, super::super::super::ProbabilisticLimits::Exact(exact)) =
        (form.evidence, form.limits.under(&limits.engines))
    else {
        return super::AnalyzeItem::unadapted(
            item.request_index,
            item.kind,
            Some(filament_checked::model::capability::DeclarationFamily::Probabilistic),
        );
    };
    use crate::exact_probabilistic::manifest::ExactSelection;
    let Some(selection) = ExactSelection::read(&item.options.backend_options) else {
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
    let bounds = exec.bounds();
    let storage = exec.builder();
    super::AnalyzeItem::new_with_observed_work(
        item.request_index,
        Capability::ProbabilisticSatisfaction,
        Some(filament_checked::model::capability::DeclarationFamily::Probabilistic),
        fsl_route::Mode::Unbounded,
        crate::exact_probabilistic::manifest::BACKEND_ID,
        move |cancel, _, _, _, _, phases| {
            let model = input.input();
            // Borrow the original claim and the checker facts prepared beside
            // it, without repeating the admitted-form projection.
            let claim = match input.prepared_probability_claim(&occurrence, bounds, storage) {
                Ok(claim) => claim,
                Err(original) => {
                    return Ok(super::super::super::EngineReport::Refused(
                        super::super::super::items::preparation_refusal(&original),
                    ))
                }
            };
            let Some(claim) = claim else {
                return Ok(super::super::super::EngineReport::Refused(
                    super::super::super::Refusal::Failed(super::super::super::items::BROKEN),
                ));
            };
            let simulation =
                super::super::super::request::probability_simulation(&model, &binding, &limits);
            Ok(super::super::super::exact::run_package_exact(
                selection.clone(),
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
                limits.value,
                phases,
            ))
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
        let root = crate::test_context::TestRoot::new();
        let exec = root.exec();
        let packages = fsl_model_intake::package_input(
            std::iter::empty::<&[u8]>(),
            exec.bounds(),
            exec.builder(),
        )
        .unwrap_or_else(|error| std::panic::panic_any(error));
        let emission = fsl_package::emit(
            &checked,
            &fsl_package::EmitRequest::new(fsl_package::EmitLimits::fixture()),
        )
        .unwrap_or_else(|error| std::panic::panic_any(error));
        let read_limits = fsl_package::V2ReadLimits::bounded(1 << 24);
        let admitted =
            fsl_package::admit_checked_package(emission.package().bytes(), &packages, read_limits)
                .unwrap_or_else(|error| std::panic::panic_any(error));
        let identities =
            fsl_package::identity_rows(&emission, &admitted, exec.bounds(), exec.builder())
                .unwrap_or_else(|error| std::panic::panic_any(error));
        let equality =
            fsl_package::equality_witness(&emission, &admitted, exec.bounds(), exec.builder())
                .unwrap_or_else(|error| std::panic::panic_any(error));
        let bare = fsl_package::BarePackage::new(&admitted)
            .with_supply(
                fsl_package::BareSupply {
                    identities: &identities,
                    equality: Some(&equality),
                },
                exec.bounds(),
                exec.builder(),
            )
            .unwrap_or_else(|error| std::panic::panic_any(error));
        let input = fsl_eval::simulation::model::PackageModelInput::of_bounded(
            &bare,
            &packages,
            fsl_semantics::model::accounting::ModelNormalizationLimits::default(),
            exec.bounds(),
            exec.builder(),
        )
        .unwrap_or_else(|error| std::panic::panic_any(error));
        let declaration = admitted
            .structural_key_at(0)
            .expect("the fixture has a checked node")
            .clone();
        let limits = AnalyzeLimits::published(DeadlineSupply::Unbounded);
        assert!(bare
            .node_key(&declaration, exec.bounds(), exec.builder())
            .unwrap_or_else(|error| std::panic::panic_any(error))
            .is_some());
        let snapshots = DocumentProvision::new();
        let binding = SubjectBinding {
            universe_selectors: Vec::new(),
            packages: &packages,
            snapshots: &snapshots,
            initial: Vec::new(),
            universes: Vec::new(),
        };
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
            exec: &exec,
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
