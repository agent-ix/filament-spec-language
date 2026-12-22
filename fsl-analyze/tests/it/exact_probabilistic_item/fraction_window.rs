// SPDX-License-Identifier: AGPL-3.0-or-later
//! The exact mean of a fraction over a long window on a two-state model
//! settles under the default limits: the independent product check expands
//! each model state once, however many (remaining, count) product states
//! stand over it.
use super::*;
use fsl_analyze::analyze::claim_identity;

const WINDOW: u64 = 10;

fn mean(window: u64) -> prob_world::Model {
    prob_world::health(
        "self.healthy = not fault",
        "true: 1, false: 9999",
        false,
        &format!(
            "probabilistic Up using ev on M over (n: M::Node) under every scheduler on origin \
             {{ mean of (fraction holds(n.healthy) over [0, {window}]) >= 0.9 }}\n"
        ),
    )
}

fn settle(world: &World) -> fsl_analyze::analyze::AnalyzeRecord {
    let engines = Engines::fsl().unwrap();
    let request = world.request("Up", ModelCheckLimits::default());
    let output_limits = fsl_analyze::analyze::AnalyzeLimits::published(
        fsl_analyze::analyze::DeadlineSupply::Unbounded,
    );
    let item =
        exact_probabilistic_item(RequestIndex::new(0), request, crate::route::value_limits());
    {
        let mut output_admission =
            crate::analyze_cli_support::output_admission_for_limits(&output_limits);
        let analysis_root = crate::route::TestRoot::new();
        analyze_items(
            &engines,
            vec![item],
            analysis_root.bounds().cancel(),
            &analysis_root.exec(),
            fsl_replay::CertificationPolicy::AdmitAny,
            &mut output_admission,
        )
        .expect("the declared analysis output allowance admits this request")
    }
    .remove(0)
}

#[trace("TC-3152", "FR-1043-AC-5")]
#[test]
fn a_ten_step_fraction_mean_on_two_states_proves_under_the_default_limits() {
    let world = World::new(&mean(WINDOW));
    let record = settle(&world);
    assert!(
        matches!(
            record.terminal().expect("a terminal record").value(),
            TerminalValue::Proved { .. }
        ),
        "{record:?}"
    );
    // One start position up, then ten steps that each stay up with 9999/10000.
    assert_eq!(
        record.exact_probabilistic.as_ref().unwrap().value,
        ratio(10_999, 11_000)
    );
}

/// The checker's reading of a value-free `fraction` document under an edge
/// ceiling: its product enumeration runs before any value is compared.
fn build_document(world: &World, edges: usize) -> Result<(), fsl_replay::ProbabilityDocumentError> {
    let root = crate::route::TestRoot::new();
    let system = ModelSystem::new(world.subject().simulation, &mut root.exec()).unwrap();
    let claim = world.claim("Up");
    let item = claim_identity(claim).unwrap();
    let wide = fsl_replay::ProbabilityDocumentLimits {
        bytes: 1_000_000,
        storage_bytes: 8_000_000,
        states: 128,
        edges: 1024,
        scalar_bits: 128,
        state_edge_visits: fsl_analyze::exact_probabilistic::ExactProbLimits::default()
            .max_state_edge_visits,
    };
    let cancel = Cancel::new();
    let objective =
        fsl_analyze::analyze::measure_objective(
            &system,
            claim,
            fsl_replay::MeasurePayoffKind::Fraction,
            wide,
            &cancel,
            &crate::prob_world::item_exec(
                &fsl_analyze::exact_probabilistic::ExactProbLimits::default(),
            ),
            &mut 0,
        )?
        .objective;
    let document = fsl_replay::assemble_measure_probability_document(
        item.clone(),
        fsl_replay::MeasurePayoffKind::Fraction,
        Vec::new(),
        Vec::new(),
        objective,
        false,
    );
    let bytes = fsl_replay::write_measure_probability_certificate(&document, wide, &cancel)?;
    world
        .checker()
        .check_document(
            world.package.checked().probabilistic_model().claims(),
            &item,
            &bytes,
            fsl_replay::ProbabilityDocumentLimits { edges, ..wide },
            &cancel,
        )
        .map(|_| ())
}

/// A transition ceiling that the second edge exceeds is reported as the edge
/// limit.
#[trace("TC-3152", "FR-1043-AC-7")]
#[test]
fn the_edge_ceiling_is_reported_when_the_second_edge_exceeds_it() {
    let world = World::new(&mean(0));
    let stopped = build_document(&world, 1);
    assert!(
        matches!(
            stopped,
            Err(fsl_replay::ProbabilityDocumentError::Stopped(ref record))
                if record.cause == fsl_foundation::stop_record::StopCause::SearchLimit
                    && record.setting == Some("exact_prob.max_transitions")
                    && record.bound == Some(1)
                    && record.position == Some(fsl_foundation::stop_record::RoutePosition {
                        kind: "edge",
                        index: 1,
                    })
                    && record.needed.as_ref().is_some_and(|needed|
                        needed.unit == fsl_foundation::stop_record::StopUnit::Count
                            && needed.amount == filament_exact::Needed::Exact(2))
        ),
        "{stopped:?}"
    );
}

/// FR-1042-AC-31: a mean ceiling settled by bounds takes the `upper` document
/// as the claim side. The exact mean is 10999/11000, below 0.99999.
#[trace("TC-3212", "FR-1042-AC-31")]
#[test]
fn a_mean_ceiling_certified_by_bounds_takes_the_upper_document_as_the_claim() {
    let model = prob_world::health(
        "self.healthy = not fault",
        "true: 1, false: 9999",
        false,
        &format!(
            "probabilistic Up using ev on M over (n: M::Node) under every scheduler on origin \
             {{ mean of (fraction holds(n.healthy) over [0, {WINDOW}]) <= 0.99999 }}\n"
        ),
    );
    let world = World::new(&model);
    let engines = Engines::fsl().unwrap();
    let mut request = world.request("Up", ModelCheckLimits::default());
    request.limits.max_rational_bits = 1;
    let output_limits = fsl_analyze::analyze::AnalyzeLimits::published(
        fsl_analyze::analyze::DeadlineSupply::Unbounded,
    );
    let item =
        exact_probabilistic_item(RequestIndex::new(0), request, crate::route::value_limits());
    let record = {
        let mut output_admission =
            crate::analyze_cli_support::output_admission_for_limits(&output_limits);
        let analysis_root = crate::route::TestRoot::new();
        analyze_items(
            &engines,
            vec![item],
            analysis_root.bounds().cancel(),
            &analysis_root.exec(),
            fsl_replay::CertificationPolicy::AdmitAny,
            &mut output_admission,
        )
        .expect("the declared analysis output allowance admits this request")
    }
    .remove(0);
    let TerminalValue::Proved {
        basis: ProofBasis::ValueBounds { lower, upper, .. },
        ..
    } = record.terminal().expect("a terminal record").value()
    else {
        panic!("{record:?}");
    };
    let exact = ratio(10_999, 11_000);
    assert!(!fixture_less(&exact, lower.value()), "{lower:?}");
    let fsl_replay::ExactBound::Finite(upper) = upper else {
        panic!("{upper:?}");
    };
    assert!(!fixture_less(upper.value(), &exact), "{upper:?}");
    assert!(
        !fixture_less(&ratio(99_999, 100_000), upper.value()),
        "{upper:?}"
    );
}
