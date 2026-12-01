// SPDX-License-Identifier: AGPL-3.0-or-later
//! The two legs of the probabilistic cases that need no tool: analysis
//! against the hand value, and the export against its reviewed golden.

use std::collections::BTreeSet;

use filament_exact::{Integer, Value};
use fsl_definitional_reference::{
    export_prism, ReferenceFiniteState, ReferenceObject, ReferenceOperation, ReferencePrismExport,
    ReferenceRefusal,
};
use fsl_replay::TerminalValue;
use ix_trace_rs::trace;

use super::super::probability_forgery_support::{proof, settled};
use super::cases::{self, Case};
use crate::prob_world::World;

/// The export of claim `claim` of `case` as built in `world`.
fn export(
    world: &World,
    case: &Case,
    claim: &str,
) -> Result<ReferencePrismExport, ReferenceRefusal> {
    let model = case.model();
    let reference = Value::Reference(world.reference(&model, model.key));
    let objects = [ReferenceObject {
        id: model.key.to_owned(),
        type_name: model.object.to_owned(),
        reference: reference.clone(),
    }];
    let operations: Vec<_> = case
        .operations
        .iter()
        .map(|operation| ReferenceOperation {
            operation: (*operation).to_owned(),
            receiver: model.key.to_owned(),
        })
        .collect();
    let initial = ReferenceFiniteState::new(case.start().into_iter().map(|(field, value)| {
        (
            model.key.to_owned(),
            field.to_owned(),
            Value::Integer(Integer::from(value)),
        )
    }))
    .expect("the hand-written start is a finite valuation");
    export_prism(
        world.package.graph(),
        world.claim(claim),
        &objects,
        &operations,
        &initial,
        &reference,
    )
}

#[trace("FR-1051-AC-27")]
#[test]
fn every_storm_row_has_a_case() {
    let found: BTreeSet<String> = cases::probabilistic()
        .iter()
        .map(|case| case.route.to_owned())
        .collect();
    assert_eq!(
        found,
        crate::external_oracle_rows::routes("Storm"),
        "the cases are the Storm rows of FR-1051 Named cases"
    );
}

#[trace("FR-1051-AC-27")]
#[test]
fn analysis_settles_each_hand_value_proved_and_just_past_it_refuted() {
    for case in cases::probabilistic() {
        let world = World::new(&case.model());
        for quantity in &case.quantities {
            let at = quantity.at();
            if quantity.value.is_none() {
                assert_eq!(
                    settled(&world, &at),
                    TerminalValue::Refuted,
                    "{} {at}: an infinite value exceeds every upper bound",
                    case.route
                );
                continue;
            }
            let value = settled(&world, &at);
            assert!(
                matches!(value, TerminalValue::Proved { .. }),
                "{} {at}: {value:?}",
                case.route
            );
            assert_eq!(
                proof(&world, &at)["objective"]["profile"],
                case.profile,
                "{} {at}: another route settled it",
                case.route
            );
            let past = quantity.past();
            assert_eq!(
                settled(&world, &past),
                TerminalValue::Refuted,
                "{} {past}",
                case.route
            );
        }
    }
}

/// Where the reviewed export of each case is kept.
fn golden(case: &Case) -> std::path::PathBuf {
    std::path::Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("tests/it/external_oracle/golden")
        .join(format!("{}.prism", case.name))
}

/// The golden text of a case: the model, then each quantity's property as a
/// comment of the quantity's name.
fn rendered(world: &World, case: &Case) -> String {
    let exports: Vec<_> = case
        .quantities
        .iter()
        .map(|quantity| {
            let export = export(world, case, &quantity.at()).unwrap_or_else(|refusal| {
                panic!("{} {}: {}", case.route, quantity.name, refusal.construct)
            });
            assert_eq!(
                (export.states, export.choices, export.transitions),
                case.counts,
                "{}: the counts differ from the hand count",
                case.route
            );
            (quantity.name, export)
        })
        .collect();
    let (_, first) = &exports[0];
    let mut text = first.model.clone();
    for (name, export) in &exports {
        assert_eq!(export.model, first.model, "one model serves every claim");
        text.push_str(&format!("\n// property {name}: {}", export.property));
    }
    text.push('\n');
    text
}

#[trace("FR-1051-AC-29")]
#[test]
fn each_case_exports_its_reviewed_golden() {
    for case in cases::probabilistic() {
        let world = World::new(&case.model());
        let expected = std::fs::read_to_string(golden(&case))
            .unwrap_or_else(|error| panic!("{}: {error}", golden(&case).display()));
        assert_eq!(rendered(&world, &case), expected, "{}", case.name);
    }
}

/// The construct the export of `case`'s first claim is refused for.
fn refused(case: Case) -> String {
    let world = World::new(&case.model());
    let claim = case.quantities[0].at();
    export(&world, &case, &claim)
        .expect_err("the export is refused")
        .construct
}

const FIRST_POST: &str = "post First using v on M::Node::first { self.at = dest }";

#[trace("FR-1051-AC-29")]
#[test]
fn several_post_states_for_one_draw_are_refused_by_name() {
    let case = cases::named("r05-cyclic-chain").edited(
        FIRST_POST,
        "post First using v on M::Node::first { self.at >= dest }",
    );
    assert_eq!(refused(case), "several post-states for one draw");
}

#[trace("FR-1051-AC-29")]
#[test]
fn an_operation_parameter_that_is_not_random_is_refused_by_name() {
    let case = cases::named("r05-cyclic-chain").edited(
        "random Node::first(dest) ~ { 1: 1, 2: 1 };\n",
        "// random Node::first(dest) is not declared\n",
    );
    assert_eq!(refused(case), "operation parameter that is not random");
}

#[trace("FR-1051-AC-29")]
#[test]
fn an_on_each_claim_is_refused_by_name() {
    let case = cases::named("r05-cyclic-chain").claimed(
        "using inf on M under Coins on each (n: M::Node) when (true) \
         { probability {} [ eventually holds(n.at = 2) ] }",
    );
    assert_eq!(refused(case), "on each activation");
}

#[cfg(feature = "external-oracle")]
#[trace("FR-1051-AC-28")]
#[test]
fn storm_agrees_with_each_exported_hand_value() {
    use std::path::Path;
    use std::time::Duration;

    use super::runner::{self, parse_storm_output, storm};

    let found: BTreeSet<String> = cases::probabilistic()
        .iter()
        .map(|case| case.route.to_owned())
        .collect();
    assert_eq!(
        found,
        crate::external_oracle_rows::routes("Storm"),
        "the external cross-check has a case for every Storm row"
    );
    let pins = runner::pins();
    let docker = std::env::var_os("STORM_DOCKER").unwrap_or_else(|| "docker".into());
    let models = Path::new(env!("CARGO_TARGET_TMPDIR"));
    let version = storm(
        &pins.storm,
        Path::new(&docker),
        models,
        &format!("fsl-oracle-version-{}", std::process::id()),
        &["--version"],
    )
    .expect("Storm invocation is configured");
    let version = runner::run(version, Duration::from_secs(30)).expect("pinned Storm starts");
    let version = String::from_utf8(version).expect("Storm version output is UTF-8");
    assert!(
        version.contains(&pins.storm.version),
        "storm: expected version {}, got {version}",
        pins.storm.version
    );

    for case in cases::probabilistic() {
        let world = World::new(&case.model());
        for quantity in &case.quantities {
            let export = export(&world, &case, &quantity.at()).unwrap_or_else(|refusal| {
                panic!("{} {}: {}", case.route, quantity.name, refusal.construct)
            });
            let file = models.join(format!("{}-{}.pm", case.name, quantity.name));
            std::fs::write(&file, &export.model)
                .unwrap_or_else(|error| panic!("{}: {error}", file.display()));
            let container = format!(
                "fsl-oracle-{}-{}-{}",
                case.name,
                quantity.name,
                std::process::id()
            );
            let arguments = [
                "--prism",
                &format!("/model/{}", file.file_name().unwrap().to_string_lossy()),
                "--prop",
                &export.property,
                "--exact",
            ];
            let output = runner::run(
                storm(
                    &pins.storm,
                    Path::new(&docker),
                    models,
                    &container,
                    &arguments,
                )
                .unwrap_or_else(|failure| panic!("{}: {failure}", case.route)),
                Duration::from_secs(180),
            )
            .unwrap_or_else(|failure| panic!("{}: {failure}", case.route));
            let parsed = parse_storm_output(&output)
                .unwrap_or_else(|failure| panic!("{}: {failure}", case.route));
            let expected = quantity.value.map_or_else(
                || "inf".to_owned(),
                |(numerator, denominator)| {
                    if denominator == 1 {
                        numerator.to_string()
                    } else {
                        format!("{numerator}/{denominator}")
                    }
                },
            );
            assert_eq!(parsed.value, expected, "{} {}", case.route, quantity.name);
            assert_eq!(parsed.states, export.states, "{} states", case.route);
            assert_eq!(
                parsed.transitions, export.transitions,
                "{} transitions",
                case.route
            );
        }
    }
}

#[trace("FR-1051-AC-29")]
#[test]
fn a_model_of_one_state_is_refused_by_name() {
    let case = cases::named("r05-cyclic-chain").edited(
        "pre AtZero using v on M::Node::first { self.at = 0 }",
        "pre AtZero using v on M::Node::first { self.at = 3 }",
    );
    assert_eq!(refused(case), "model of one state");
}

#[trace("FR-1051-AC-29")]
#[test]
fn a_window_other_than_from_zero_is_refused_by_name() {
    let case = cases::named("r01-step-bounded").claimed(
        "using ev on M over (n: M::Node) under Even on origin \
         { probability {} [ eventually[1,2] holds(n.at = 1) ] }",
    );
    assert_eq!(refused(case), "window other than eventually[0, h] holds(P)");
}

#[trace("FR-1051-AC-29")]
#[test]
fn a_target_that_no_state_carries_is_refused_by_name() {
    let case = cases::named("r05-cyclic-chain").claimed(
        "using inf on M over (n: M::Node) under Coins on origin \
         { probability {} [ eventually holds(n.at = 2 and n.at = 3) ] }",
    );
    assert_eq!(refused(case), "target label on no state");
}

#[trace("FR-1051-AC-29")]
#[trace("FR-1051-AC-27")]
#[test]
fn the_infinite_reward_case_keeps_its_finite_sibling() {
    let rewards: Vec<_> = cases::probabilistic()
        .into_iter()
        .filter(|case| case.route == "R-9")
        .map(|case| case.quantities[0].value)
        .collect();
    assert!(rewards.contains(&None), "an infinite value");
    assert!(
        rewards.iter().any(Option::is_some),
        "a finite value of the same route"
    );
}

#[trace("FR-1051-AC-29")]
#[test]
fn a_fairness_set_is_refused_by_name() {
    let case = cases::named("r06-decision-reach").claimed(
        "using inf on M over (n: M::Node) under every scheduler fair weak Node::safe on origin \
         { probability {} [ eventually holds(n.at = 2) ] }",
    );
    assert_eq!(refused(case), "fairness set");
}
