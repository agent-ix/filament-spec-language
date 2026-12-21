// SPDX-License-Identifier: AGPL-3.0-or-later
//! Admission order, original native custody and canonical proof-basis parity.
//!
//! These QSL-3899 controls have no confirmed criterion mapping. They must not
//! inflate FR-331-AC-87's unrelated semantic-incomplete diagnostic evidence.

use super::*;
use filament_exact::{PhysicalStop, Rational, Stop, StorageBudget, StorageClass};
use fsl_foundation::budget::OutputAdmissionLimits;
use fsl_foundation::RequestIndex;
use fsl_replay_base::model_check::outcome::{AppliedReduction, Proviso};
use fsl_replay_base::proof_result::TerminalRecord;
use fsl_replay_base::proof_result::TerminalValue;
use fsl_replay_base::proof_result::{
    BoundsExploration, BoundsMethod, Certification, InconclusiveCause,
};
use fsl_replay_base::test_support::{
    fixture_bounds, fixture_integer, fixture_object_reference, fixture_rational, fixture_storage,
};

fn owner() -> OutputAdmission {
    OutputAdmission::new(OutputAdmissionLimits {
        projected_nodes: 1_000_000,
    })
}

fn storage(bytes: u64) -> StorageBudget {
    StorageBudget::new(StorageClass::Retained, bytes)
}

fn storage_denial(error: &CauseCodecError, limit: u64) -> bool {
    matches!(
        error.stop(),
        Some(Stop::Physical(PhysicalStop::WorkspaceLimit {
            class: StorageClass::Retained,
            bound,
            ..
        })) if *bound == limit
    )
}

fn number() -> ExactRational {
    let value = Rational::from_parts(
        &fixture_integer("12345678901234567890123456789012345678901"),
        &fixture_integer("7"),
        fixture_bounds(),
        fixture_storage(),
    )
    .unwrap_or_else(|stop| std::panic::panic_any(stop));
    ExactRational::new(value, fixture_bounds(), fixture_storage())
        .unwrap_or_else(|stop| std::panic::panic_any(stop))
}

fn dynamic_basis() -> ProofBasis {
    ProofBasis::ExactValue {
        value: number(),
        entries: vec![ExactEntry {
            initial: 3,
            binding: Some(fixture_object_reference(
                fsl_replay_base::test_support::fixture_universe(1),
                fsl_replay_base::test_support::fixture_effective(2),
                "bound",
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
        let mut output = owner();
        let storage = storage(0);
        let limits = WireLimits::new(fixture_bounds(), &storage);
        assert!(matches!(
            OutcomeItem::from_terminal_using(&mut record, &mut output, &limits),
            Err(error) if storage_denial(&error, 0)
        ));
        assert_eq!(entries_pointer(original_basis(&record)), identity);
        assert_eq!(storage.live(), 0);
        assert!(matches!(
            OutcomeItem::wire_from_terminal_using(&record, &mut output, &limits),
            Err(error) if storage_denial(&error, 0)
        ));
        assert_eq!(entries_pointer(original_basis(&record)), identity);
        assert_eq!(storage.live(), 0);
        assert!(!matches!(
            fsl_replay_base::proof_result::settling::storage_value(&record),
            TerminalValue::Shared(_)
        ));
    }
}

#[test]
fn basis_projection_exact_and_one_byte_short_preserve_original_and_same_wire() {
    let source = dynamic_basis();
    let identity = entries_pointer(&source);
    let measured = storage(1_000_000);
    let seed = measured
        .reserve(7)
        .unwrap_or_else(|stop| std::panic::panic_any(stop));
    let projected = project(&source, &WireLimits::new(fixture_bounds(), &measured))
        .unwrap_or_else(|stop| std::panic::panic_any(stop));
    let retained = measured.live();
    let expected = serde_json::to_value(&source).unwrap();
    assert_eq!(serde_json::to_value(&projected).unwrap(), expected);
    assert_eq!(entries_pointer(&source), identity);

    // Checked copies may need temporary storage in addition to the retained bytes.
    let (mut lower, mut upper) = (retained, measured.bound());
    while lower < upper {
        let bound = lower + (upper - lower) / 2;
        let trial = storage(bound);
        let _seed = trial
            .reserve(seed.bytes())
            .unwrap_or_else(|stop| std::panic::panic_any(stop));
        match project(&source, &WireLimits::new(fixture_bounds(), &trial)) {
            Ok(_) => upper = bound,
            Err(error) => {
                assert!(storage_denial(&error, bound));
                assert_eq!(trial.live(), seed.bytes());
                lower = bound + 1;
            }
        }
    }
    let exact = storage(lower);
    let _exact_seed = exact
        .reserve(seed.bytes())
        .unwrap_or_else(|stop| std::panic::panic_any(stop));
    let exact_copy = project(&source, &WireLimits::new(fixture_bounds(), &exact))
        .unwrap_or_else(|stop| std::panic::panic_any(stop));
    assert_eq!(exact.live(), retained);
    assert_eq!(serde_json::to_value(exact_copy).unwrap(), expected);

    let short = storage(lower - 1);
    let _short_seed = short
        .reserve(seed.bytes())
        .unwrap_or_else(|stop| std::panic::panic_any(stop));
    assert!(matches!(
        project(&source, &WireLimits::new(fixture_bounds(), &short)),
        Err(error) if storage_denial(&error, short.bound())
    ));
    assert_eq!(entries_pointer(&source), identity);
    assert_eq!(short.live(), seed.bytes());
    drop(source);
    assert_eq!(serde_json::to_value(projected).unwrap(), expected);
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
                    fixture_rational(13, 17),
                    fixture_bounds(),
                    fixture_storage(),
                )
                .unwrap_or_else(|stop| std::panic::panic_any(stop)),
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
    let storage = storage(1_000_000);
    let limits = WireLimits::new(fixture_bounds(), &storage);
    for (kind, source) in cases {
        let copied = project(&source, &limits).unwrap_or_else(|stop| std::panic::panic_any(stop));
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
            if let FundedBasis::Native(ProofBasis::Witness { sources }) = &**source {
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
    let mut output = owner();
    let storage = storage(1_000_000);
    let limits = WireLimits::new(fixture_bounds(), &storage);
    let (shared, sibling) = TerminalValue::Proved {
        basis: dynamic_basis(),
        certification: Certification::Certified,
    }
    .try_split_for_retention(limits.bounds, limits.storage)
    .unwrap_or_else(|stop| std::panic::panic_any(stop));
    let record = TerminalRecord::from_value(RequestIndex::new(0), shared);
    let used = storage.live();
    let item = OutcomeItem::terminal_item_using(&record, &mut output, &limits)
        .unwrap_or_else(|stop| std::panic::panic_any(stop));
    assert_eq!(storage.live(), used);
    let Some(ProofBasisOutput::SharedSource(source)) = item.basis else {
        panic!("existing native source view")
    };
    assert!(std::ptr::eq(source.native_value(), sibling.native_value()));
}
