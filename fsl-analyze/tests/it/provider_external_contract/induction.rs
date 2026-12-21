// SPDX-License-Identifier: AGPL-3.0-or-later
//! Bound induction evidence across repeated occurrences and provider invocations.

use super::*;
use filament_exact::ValueType;
use fsl_route::ProviderParty;

const EXTENT: ExtentClassification = ExtentClassification::Unbounded {
    finite_bound_available: false,
};

fn induction_fixture(property: bool, base: bool) -> Fixture {
    let property = if property { "x = x" } else { "x != x" };
    let (package, source) = crate::value_validity_support::package_with_source(&format!(
        "predicate P using v(x: Integer): Boolean {{ {property} }}
         predicate B using v(x: Integer): Boolean {{ {base} }}
         predicate S using v(x: Integer, y: Integer): Boolean {{ false }}
         function O using v(x: Integer): Integer pure {{ 0 }}
         induction I of P {{ base B; step S; order O; }}"
    ));
    let property = package.checked().functions().callable("P").unwrap();
    let body = package
        .checker_record()
        .semantic_graph()
        .node(property.identity().clone())
        .and_then(|node| node.function_body())
        .unwrap();
    let (_, origin, _) = package
        .checker_record()
        .occurrences(fixture_bounds(), fixture_storage())
        .expect("the fixture occurrences fit")
        .find(|(node, origin, _)| *node == body && origin.role().as_str() == "declaration")
        .expect("the selected property has a declaration occurrence");
    let claim = OccurrenceKey::new(body, origin);
    Fixture {
        package,
        source,
        claim,
    }
}

#[derive(Debug, Default)]
struct InductionProvider {
    previous: Mutex<Vec<ProviderAnswer>>,
}

impl ExternalProvider for InductionProvider {
    fn settle(
        &self,
        request: &ProviderRequest<'_>,
        cancel: &Cancel,
        output: &mut fsl_foundation::budget::OutputAdmission,
    ) -> Result<Vec<ProviderAnswer>, fsl_foundation::budget::OutputAdmissionFailure> {
        let mut previous = self.previous.lock().unwrap();
        let mut answers = Vec::new();
        for item in request.items() {
            let index = item.index();
            let selection = request.induction_selection(index).unwrap();
            assert_eq!(selection.request_index(), index);
            assert_eq!(
                selection.original_index(),
                RequestIndex::new(index.get() + 7)
            );
            assert_eq!(selection.target().claim(), selection.item().occurrence());
            let obligation = selection.obligation();
            assert_eq!(obligation.domain(), &ValueType::Integer);
            assert_eq!(
                [
                    obligation.identity(),
                    obligation.property(),
                    obligation.base(),
                    obligation.step(),
                    obligation.order()
                ]
                .into_iter()
                .collect::<std::collections::HashSet<_>>()
                .len(),
                5
            );
            answers.push(match index.get() {
                0 => selection.proof_answer().unwrap(),
                // Rebind the provider-local record to this response index,
                // leaving the induction proof owned by its sibling item.
                1 => request
                    .induction_selection(RequestIndex::new(0))
                    .unwrap()
                    .proof_answer()
                    .unwrap()
                    .with_accounting(
                        fsl_replay::outcome::accounting::AccountingRecord::new(
                            index,
                            fsl_replay::outcome::accounting::AccountingSettlement::Result,
                        )
                        .unwrap(),
                    ),
                2 => ProviderAnswer::new(index, item.kind(), ProviderVerdict::Proved).unwrap(),
                3 => ProviderAnswer::new(
                    index,
                    item.kind(),
                    ProviderVerdict::Refuted {
                        counterexample: vec![Value::Integer(fixture_integer_value(0))],
                    },
                )
                .unwrap(),
                4 if previous.len() < 2 => {
                    previous.push(selection.proof_answer().unwrap());
                    selection.proof_answer().unwrap()
                }
                4 => {
                    previous.push(selection.proof_answer().unwrap());
                    previous.remove(0)
                }
                5..=8 => {
                    use fsl_replay::SolverStatus;
                    let status = match index.get() {
                        5 => SolverStatus::Unknown,
                        6 => SolverStatus::MissingTool,
                        7 => SolverStatus::StoppedAtOutputLimit,
                        _ => SolverStatus::Cancelled,
                    };
                    ProviderAnswer::new(index, item.kind(), ProviderVerdict::Unknown)
                        .unwrap()
                        .with_plugin_input(ProviderPluginInput::ScalarSmtInconclusive(
                            provider::ScalarQueryInconclusiveCause::Solver(status),
                        ))
                }
                9 => {
                    let scalar = request.scalar_query_selection(index).unwrap();
                    let root = crate::route::TestRoot::with_cancel(cancel);
                    let context = root.exec();
                    let Err(refusal) = provider::encode_scalar_smt_query(
                        &scalar,
                        &fsl_replay::SmtEncodingLimits::default(),
                        output,
                        &context,
                    ) else {
                        panic!("an induction cannot be encoded as a division query")
                    };
                    provider::scalar_smt_encoding_refusal_answer(&scalar, refusal, &context)
                        .expect("the bounded encoding refusal becomes the typed provider answer")
                }
                _ => unreachable!(),
            });
        }
        Ok(answers)
    }
}

fn induction_engines() -> Engines {
    let descriptor = fsl_route::descriptor_from_manifest(
        Candidate::new(BackendId::new(EXTERNAL)),
        ProviderOrigin::Linked,
        ProviderParty::ThirdParty,
        vec![(
            Some(capability_wire(Capability::ValueValidity)),
            Some(Mode::Unbounded.to_wire()),
        )],
        fsl_route::ManifestMembers {
            domains: Some(&[fsl_foundation::bound::DomainKind::Integer.to_wire()]),
            fairness_kinds: None,
            evidence_kinds: None,
            memory_models: None,
            reductions: None,
        },
    )
    .unwrap()
    .with_induction();
    let mut engines = Engines::fsl().unwrap();
    engines
        .with(
            Engine::external(
                descriptor,
                fsl_analyze::analyze::BackendTool::new("induction-provider", "1").unwrap(),
                Box::new(InductionProvider::default()),
            )
            .unwrap(),
        )
        .unwrap();
    engines
}

#[test]
#[trace("FSpec-FR-347-AC-2", "FSpec-FR-347-AC-3", "FR-968-AC-6")]
fn induction_evidence_cannot_move_between_repeated_items_or_invocations() {
    let engines = induction_engines();
    let fixture = induction_fixture(true, true);
    let run = || {
        both_entries_with_items(
            &fixture,
            &engines,
            EXTENT,
            false,
            (7..17)
                .map(|index| fixture.item_at(&engines, EXTENT, RequestIndex::new(index)))
                .collect(),
        )
        .0
    };
    let result = run();
    assert!(matches!(
        result.records[0].value(),
        TerminalValue::Proved {
            certification: Certification::Trusted,
            ..
        }
    ));
    assert!(matches!(
        result.records[1].value(),
        TerminalValue::ToolFailed(ToolFailure::UnroutedItem)
    ));
    assert!(matches!(
        result.records[2].value(),
        TerminalValue::Inconclusive(InconclusiveCause::SolverInconclusive { .. })
    ));
    assert!(matches!(
        result.records[3].value(),
        TerminalValue::Inconclusive(InconclusiveCause::ReplayParity(_))
    ));
    assert!(matches!(
        result.records[4].value(),
        TerminalValue::Proved { .. }
    ));
    assert!(matches!(
        result.records[5].value(),
        TerminalValue::Inconclusive(InconclusiveCause::SolverInconclusive { .. })
    ));
    assert!(matches!(
        result.records[6].value(),
        TerminalValue::Unsupported(fsl_replay::UnavailabilityCause::SolverAbsent)
    ));
    assert!(matches!(
        result.records[7].value(),
        TerminalValue::Incomplete(IncompleteCause::ResourceExhausted)
    ));
    assert!(matches!(
        result.records[8].value(),
        TerminalValue::Incomplete(IncompleteCause::Cancelled {
            source: CancelCause::Requested
        })
    ));
    assert!(matches!(
        result.records[9].value(),
        TerminalValue::Unsupported(fsl_replay::UnavailabilityCause::ValueCheck { .. })
    ));
    assert!(matches!(
        run().records[4].value(),
        TerminalValue::ToolFailed(ToolFailure::UnroutedItem)
    ));
}

#[test]
#[trace("FSpec-FR-347-AC-3")]
fn an_empty_base_and_step_do_not_prove_a_false_induction() {
    let result = both_entries(
        &induction_fixture(false, false),
        &induction_engines(),
        EXTENT,
        false,
    )
    .0;
    assert!(matches!(
        result.records[0].value(),
        TerminalValue::Inconclusive(InconclusiveCause::SolverInconclusive { .. })
    ));
}
