// SPDX-License-Identifier: AGPL-3.0-or-later
//! Admission order, original native custody and canonical proof-basis parity.
//!
//! These QSL-3899 controls have no confirmed criterion mapping. They must not
//! inflate FR-331-AC-87's unrelated semantic-incomplete diagnostic evidence.

use super::*;
use filament_exact::{Integer, Rational};
use fsl_foundation::budget::{OutputAdmissionFailure, OutputAdmissionLimits};
use fsl_foundation::RequestIndex;
use fsl_replay_base::model_check::outcome::{AppliedReduction, Proviso};
use fsl_replay_base::proof_result::TerminalRecord;
use fsl_replay_base::proof_result::TerminalValue;
use fsl_replay_base::proof_result::{
    BoundsExploration, BoundsMethod, Certification, InconclusiveCause,
};

fn owner(work_units: u64, output_bytes: u64) -> OutputAdmission {
    OutputAdmission::new(OutputAdmissionLimits {
        work_units,
        output_bytes,
    })
}

fn number() -> ExactRational {
    ExactRational::new(
        Rational::new(
            "12345678901234567890123456789012345678901"
                .parse::<Integer>()
                .unwrap(),
            Integer::from(7_i64),
        )
        .unwrap(),
    )
}

fn dynamic_basis() -> ProofBasis {
    ProofBasis::ExactValue {
        value: number(),
        entries: vec![ExactEntry {
            initial: 3,
            binding: Some(ObjectReference::new(
                fsl_replay_base::test_support::fixture_universe(1),
                fsl_replay_base::test_support::fixture_effective(2),
                filament_exact::ObjectId::new("bound").unwrap(),
            )),
            instance: None,
            value: ExactOrBounds::Bounds {
                lower: number(),
                upper: ExactBound::Infinity,
            },
            extremum: None,
        }],
        reductions: vec![AppliedReduction::CopySwap {
            classes: vec![vec!["left".repeat(32), "right".to_owned()]],
        }],
    }
}

fn entries_pointer(basis: &ProofBasis) -> *const ExactEntry {
    let ProofBasis::ExactValue { entries, .. } = basis else {
        panic!("dynamic fixture")
    };
    entries.as_ptr()
}

fn original_basis(record: &TerminalRecord) -> &ProofBasis {
    match record.value() {
        TerminalValue::Proved { basis, .. } => basis,
        TerminalValue::Inconclusive(InconclusiveCause::ProofNotCertified {
            basis: Some(basis),
            ..
        }) => basis,
        _ => panic!("original proof basis"),
    }
}

#[test]
fn basis_projection_zero_denial_precedes_copy_on_both_public_owned_routes() {
    for value in [
        TerminalValue::Proved {
            basis: dynamic_basis(),
            certification: Certification::Certified,
        },
        TerminalValue::Inconclusive(InconclusiveCause::ProofNotCertified {
            basis: Some(Box::new(dynamic_basis())),
            certification: Certification::Uncertified,
        }),
    ] {
        let mut record = TerminalRecord::from_value(RequestIndex::new(0), value);
        let identity = entries_pointer(original_basis(&record));
        let mut output = owner(0, 1_000_000);
        assert!(matches!(
            OutcomeItem::from_terminal_using(&mut record, &mut output),
            Err(fsl_replay_base::result::CauseCodecError::OutputAdmission(
                OutputAdmissionFailure::Work {
                    limit: 0,
                    consumed: 0,
                    requested: 1
                }
            ))
        ));
        assert_eq!(entries_pointer(original_basis(&record)), identity);
        assert_eq!(output.output_bytes(), 0);
        let mut output = owner(1_000_000, 0);
        assert!(
            matches!(OutcomeItem::wire_from_terminal_using(&record, &mut output),
            Err(fsl_replay_base::result::CauseCodecError::OutputAdmission(OutputAdmissionFailure::OutputBytes { limit: 0, consumed: 0, requested })) if requested > 0)
        );
        assert_eq!(entries_pointer(original_basis(&record)), identity);
        assert_eq!(output.output_bytes(), 0);
        assert!(!matches!(record.storage_value(), TerminalValue::Shared(_)));
    }
}

#[test]
fn basis_projection_exact_and_one_byte_short_preserve_original_and_same_wire() {
    let source = dynamic_basis();
    let identity = entries_pointer(&source);
    let mut measured = owner(1_000_000, 1_000_000);
    measured.admit_work(3).unwrap();
    measured.admit_output_materialization(7).unwrap();
    let projected = project(&source, &mut measured).unwrap();
    let bytes = measured.output_bytes();
    let units = measured.work_units();
    let expected = serde_json::to_value(&source).unwrap();
    assert_eq!(serde_json::to_value(&projected).unwrap(), expected);
    assert_eq!(entries_pointer(&source), identity);

    let mut exact = owner(units, bytes);
    exact.admit_work(3).unwrap();
    exact.admit_output_materialization(7).unwrap();
    let exact_copy = project(&source, &mut exact).unwrap();
    assert_eq!(exact.output_bytes(), bytes);
    assert_eq!(exact.work_units(), units);
    assert_eq!(serde_json::to_value(exact_copy).unwrap(), expected);

    let mut short = owner(units, bytes - 1);
    short.admit_work(3).unwrap();
    short.admit_output_materialization(7).unwrap();
    assert!(
        matches!(project(&source, &mut short), Err(fsl_replay_base::result::CauseCodecError::OutputAdmission(OutputAdmissionFailure::OutputBytes { limit, .. })) if limit == bytes - 1)
    );
    assert_eq!(entries_pointer(&source), identity);
    assert!(short.output_bytes() >= 7);
    drop(source);
    assert_eq!(serde_json::to_value(projected).unwrap(), expected);
}

#[test]
fn linked_verus_projection_funds_basis_and_retains_scope_at_the_exact_limit() {
    use fsl_replay_base::proof_result::VerusProofTool;
    use serde_json::json;
    use std::sync::Arc;

    let scope = Arc::new(json!([{
        "kind": "effective-range",
        "locus": {"node": {"package": "fixture", "path": ["operation", "parameter"], "ordinal": 0},
                  "occurrence": {"role": "parameter", "ordinal": 0}},
        "lower": "0", "upper": "1000000000000000000000"
    }]));
    let verus = ProofBasis::Verus {
        function: vec!["fixture".to_owned(), "checked_operation".to_owned()],
        tool: VerusProofTool {
            name: "verus".to_owned(),
            version: "2026.12.17".to_owned(),
            options: vec![
                "--rlimit".to_owned(),
                "400".to_owned(),
                "--rlimit".to_owned(),
            ],
        },
    };
    let expected = serde_json::to_value(&verus).unwrap();
    let record = || {
        Box::new(TerminalRecord::from_value(
            RequestIndex::new(0),
            TerminalValue::Proved {
                basis: ProofBasis::Linked {
                    basis: Box::new(verus.clone()),
                    scope: Arc::clone(&scope),
                },
                certification: Certification::Uncertified,
            },
        ))
    };
    let project = |withheld, output: &mut OutputAdmission| {
        let mut record = record();
        if withheld {
            record = record.require_certified(output).map_err(|(_, failure)| {
                fsl_replay_base::result::CauseCodecError::OutputAdmission(failure)
            })?;
        }
        OutcomeItem::from_terminal_using(&mut record, output)
    };
    for withheld in [false, true] {
        let mut measured = owner(1_000_000, 1_000_000);
        project(withheld, &mut measured).unwrap();
        let (units, bytes) = (measured.work_units(), measured.output_bytes());
        assert!(bytes > 0);
        let mut exact = owner(units, bytes);
        let item = project(withheld, &mut exact).unwrap();
        assert!(std::ptr::eq(item.scope().unwrap(), scope.as_ref()));
        assert_eq!((exact.work_units(), exact.output_bytes()), (units, bytes));
        let wire = serde_json::to_value(&item).unwrap();
        assert_eq!(&wire["scope"], scope.as_ref());
        let basis = if withheld {
            &wire["cause"]["basis"]
        } else {
            &wire["basis"]
        };
        assert_eq!(basis, &expected);
        let mut short = owner(units, bytes - 1);
        assert!(matches!(
            project(withheld, &mut short),
            Err(fsl_replay_base::result::CauseCodecError::OutputAdmission(
                OutputAdmissionFailure::OutputBytes { limit, .. }
            )) if limit == bytes - 1
        ));
    }
}

#[test]
fn basis_projection_canonical_frame_preserves_every_variant_and_bounded_dimensions() {
    use fsl_replay_base::model_check::state_graph::WitnessSource;
    let cases = [
        ("bounded-proof", ProofBasis::Checks { success_checks: 9 }),
        ("exhaustive", ProofBasis::Exhaustive),
        ("bounded-complete", ProofBasis::BoundedComplete { depth: 7 }),
        ("zone-certified", ProofBasis::ZoneCertified),
        ("exact-value", dynamic_basis()),
        (
            "value-bounds",
            ProofBasis::ValueBounds {
                lower: number(),
                upper: ExactBound::Finite(number()),
                method: BoundsMethod::IntervalIteration {
                    precision_bits: 29,
                    sweeps: 31,
                },
                exploration: BoundsExploration::Partial,
                entries: Vec::new(),
                reductions: vec![AppliedReduction::Symmetry {
                    groups: vec![SymmetryClass {
                        population: filament_checked::key::DeclarationKey {
                            package: "p".to_owned(),
                            node: "Root".to_owned(),
                        },
                        keys: vec!["a".to_owned(), "b".to_owned()],
                    }],
                    orbit: vec!["a".to_owned()],
                    stabiliser: Vec::new(),
                }],
            },
        ),
        ("inductive", ProofBasis::Inductive { depth: 11 }),
        (
            "closed-form",
            ProofBasis::ClosedForm {
                analysis:
                    fsl_replay_base::proof_result::claim_forms::ClosedFormAnalysis::FixedPriorityRta,
            },
        ),
        (
            "bounded-solver",
            ProofBasis::BoundedSolver {
                method: fsl_replay_base::proof_result::solver_basis::SolverMethod::DeltaComplete,
                horizon: fsl_replay_base::proof_result::solver_basis::SolverHorizon::new(
                    Rational::new(Integer::from(13_i64), Integer::from(17_i64)).unwrap(),
                )
                .unwrap(),
                jumps: 19,
                exhaustive: [
                    fsl_replay_base::proof_result::bound_dimension::BoundDimension::Jumps,
                    fsl_replay_base::proof_result::bound_dimension::BoundDimension::Time,
                ]
                .into_iter()
                .collect(),
            },
        ),
        (
            "inductive-solver",
            ProofBasis::InductiveSolver {
                method:
                    fsl_replay_base::proof_result::solver_basis::SolverMethod::InductiveEnclosure,
            },
        ),
        (
            "witnessed",
            ProofBasis::Witness {
                sources: vec![
                    WitnessSource::Sampled(SampleProvenance {
                        seed: 23,
                        trace: 29,
                        sampler: filament_semantic_value::selection::DefinitionRef::new(
                            "authority",
                            "sampler",
                        )
                        .unwrap(),
                        stopped: fsl_eval::simulation::StopReason::Reached,
                    }),
                    WitnessSource::Explored,
                    WitnessSource::Unrolled { depth: 31 },
                ],
            },
        ),
        (
            "reduced",
            ProofBasis::Reduced {
                reductions: vec![AppliedReduction::PartialOrder {
                    proviso: Proviso::BreadthFirstRevisit,
                }],
            },
        ),
    ];
    let mut output = owner(1_000_000, 1_000_000);
    for (kind, source) in cases {
        let copied = project(&source, &mut output).unwrap();
        let wire = serde_json::to_value(&copied).unwrap();
        assert_eq!(wire, serde_json::to_value(&source).unwrap());
        assert_eq!(wire["type"], kind);
        if kind == "bounded-proof" {
            assert_eq!(wire["checks"], 9);
            assert!(wire.get("success_checks").is_none());
        }
        if kind == "bounded-solver" {
            assert_eq!(wire["exhaustive"], serde_json::json!(["time", "jumps"]));
            assert_eq!(wire["jumps"], 19);
        }
        if let ProofBasisOutput::Funded(source) = copied {
            if let FundedBasis::Native(ProofBasis::Witness { sources }) = source.as_ref() {
                let WitnessSource::Sampled(sample) = &sources[0] else {
                    unreachable!()
                };
                assert_eq!(sample.sampler.authority(), "authority");
                assert_eq!(sample.sampler.identity(), "sampler");
                assert!(matches!(
                    sample.stopped,
                    fsl_eval::simulation::StopReason::Reached
                ));
            }
        } else {
            panic!("funded projection source")
        }
    }
}

#[test]
fn basis_projection_existing_shared_source_does_not_copy_owned_basis() {
    let mut output = owner(1_000_000, 1_000_000);
    let (shared, sibling) = TerminalValue::Proved {
        basis: dynamic_basis(),
        certification: Certification::Certified,
    }
    .try_split_for_retention(&mut output)
    .unwrap();
    let record = TerminalRecord::from_value(RequestIndex::new(0), shared);
    let used = output.output_bytes();
    let item = OutcomeItem::terminal_item_using(&record, &mut output).unwrap();
    assert_eq!(output.output_bytes(), used);
    let Some(ProofBasisOutput::SharedSource(source)) = item.basis else {
        panic!("existing native source view")
    };
    assert!(std::ptr::eq(source.native_value(), sibling.native_value()));
}
