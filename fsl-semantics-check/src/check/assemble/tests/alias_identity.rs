// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-480 "Selections and imports" (QSL-1663): unit `a` and unit `b` bind
//! one alias `N` to two packages that declare the same names
//! (`ConfigVersion`, `attemptUpdate`, `config_history`). Every join through
//! `N` reads the package its own unit binds. Each case runs with the two
//! bindings in both assignments, so the package admitted or listed first is
//! once unit `a`'s and once unit `b`'s.

use filament_checked::key::DeclarationKey;
use filament_semantic_value::checking::{CheckMode, CheckingLimits};
use ix_trace_rs::trace;

use super::assemble_model_units_with;
use crate::check::test_exact::effective_id_text;
use crate::check::SourceCheckedGraph;
use filament_checked::model::terminal::TerminalDeclaration;

const ORIGINAL: &str = "example/config-version";
const ALTERNATE: &str = "example/alternate-config-version";

/// The two assignments of the two packages to units `a` and `b`.
const ASSIGNMENTS: [[&str; 2]; 2] = [[ORIGINAL, ALTERNATE], [ALTERNATE, ORIGINAL]];

const PROFILES: &str = "profile s = \"filament.model.complete/v1\";\n\
     profile v = \"filament.value.complete/v1\";\n\
     profile ev = \"filament.temporal.event-position.false-extension/v1\";\n\
     profile t = \"filament.temporal.complete/v1\";\n";

/// Units `a` and `b`, binding `N` to `packages[0]` and `packages[1]`, with
/// the declarations `a` and `b`, checked as one package.
fn checked(packages: [&str; 2], a: &str, b: &str) -> SourceCheckedGraph {
    let a = format!("model N = {:?};\n{a}", packages[0]);
    let b = format!("model N = {:?};\n{b}", packages[1]);
    assemble_model_units_with(PROFILES, &[("a", &a), ("b", &b)])
        .unwrap_or_else(|refusal| panic!("{packages:?}: the units assemble: {refusal:?}"))
        .check(
            CheckMode::Linked,
            CheckingLimits::default(),
            &crate::check::test_support::ZeroRewardEvaluator,
        )
        .unwrap_or_else(|refusals| panic!("{packages:?}: the units check: {refusals:?}"))
}

/// A workload, a reward and an expected-reward claim of the unit `unit`,
/// each through the alias `N`.
fn probabilistic(unit: &str) -> String {
    format!(
        "workload W{unit} on N {{ weight N::ConfigVersion::attemptUpdate = 1; }}\n\
         reward cost on N::ConfigVersion::attemptUpdate = 1;\n\
         probabilistic C{unit} using ev on N over (s: N::ConfigVersion) under W{unit} on origin \
         {{ expected accumulate cost until holds(s.versionNumber >= 1) <= 3 }}\n"
    )
}

fn contains(bytes: &[u8], needle: &str) -> bool {
    bytes
        .windows(needle.len())
        .any(|window| window == needle.as_bytes())
}

/// FR-480-AC-20: a workload weight and a reward on `N::T::op` name the
/// `T::op` of the writing unit's package.
#[trace("FR-480-AC-20")]
#[test]
fn an_operation_through_a_shared_alias_is_its_own_units_packages_operation() {
    for packages in ASSIGNMENTS {
        let graph = checked(packages, &probabilistic("a"), &probabilistic("b"));
        let model = graph.checked().probabilistic_model();
        for (unit, package) in ["a", "b"].into_iter().zip(packages) {
            let workload = model.workload(&format!("W{unit}")).expect("the workload");
            let weighted: Vec<&str> = workload
                .operations()
                .iter()
                .map(|(operation, _)| operation.key().package.as_str())
                .collect();
            assert_eq!(weighted, [package], "{packages:?}: W{unit}");
        }
        let rewarded: Vec<&str> = model
            .rewards()
            .iter()
            .map(|reward| reward.operation().key().package.as_str())
            .collect();
        assert_eq!(rewarded, packages, "{packages:?}: rewards in unit order");
    }
}

/// FR-480-AC-20, FR-186-AC-4: a claim over the reward `cost` states the
/// operations of its own package only, in its normal form's reward and
/// workload content.
#[trace("FR-480-AC-20", "FR-186-AC-4")]
#[test]
fn a_claims_normal_form_names_its_own_packages_operations_only() {
    for packages in ASSIGNMENTS {
        let graph = checked(packages, &probabilistic("a"), &probabilistic("b"));
        for (unit, [own, other]) in ["a", "b"]
            .into_iter()
            .zip([packages, [packages[1], packages[0]]])
        {
            let position = graph
                .checked()
                .probabilistic_model()
                .claims()
                .iter()
                .position(|claim| claim.name() == format!("C{unit}"))
                .expect("the claim");
            let claim = &graph.checked().probabilistic_model().claims()[position];
            let facts = &graph.probabilistic_facts().claims()[position];
            assert_eq!(claim.subject().package.identity, own);
            let bytes = facts.normal_form().expect("a source claim").as_bytes();
            assert!(contains(bytes, &format!("{own}/")), "{packages:?}: C{unit}");
            assert!(
                !contains(bytes, other),
                "{packages:?}: C{unit} names {other}"
            );
        }
    }
}

/// FR-480-AC-21: a verification-plan domain `N::T` is the `T` of the plan's
/// own unit's package.
#[trace("FR-480-AC-21")]
#[test]
fn a_plan_domain_through_a_shared_alias_is_its_own_units_package() {
    let plan = |unit: &str| {
        format!(
            "invariant I{unit} using s on N::ConfigVersion at current \
             {{ self.versionNumber >= 0 }}\n\
             verify P{unit} using s {{ check one claim I{unit} method model_check \
             domain N::ConfigVersion; }}\n"
        )
    };
    for packages in ASSIGNMENTS {
        let graph = checked(packages, &plan("a"), &plan("b"));
        let keys: Vec<Option<&str>> = (0..graph.verification_plans().len())
            .map(|index| {
                graph
                    .verification_plan_domain_key(index, 0)
                    .map(|key: &DeclarationKey| key.package.as_str())
            })
            .collect();
        let expected: Vec<Option<&str>> = graph
            .verification_plans()
            .iter()
            .map(|plan| {
                let unit = usize::from(plan.name.name == "Pb");
                Some(packages[unit])
            })
            .collect();
        assert_eq!(keys.len(), 2);
        assert_eq!(keys, expected, "{packages:?}");
    }
}

/// FR-480-AC-21, FR-391: `N::config_history` is the population of the
/// writing unit's package, so its members are `N::ConfigVersion`.
#[trace("FR-480-AC-21")]
#[test]
fn a_population_through_a_shared_alias_is_its_own_units_package() {
    let invariant = |unit: &str| {
        format!(
            "invariant I{unit} using s on N::ConfigVersion at current \
             {{ exists(c in N::config_history : c = self) }}\n"
        )
    };
    for packages in ASSIGNMENTS {
        checked(packages, &invariant("a"), &invariant("b"));
    }
}

/// FR-480-AC-22, FR-124: each package under a shared alias has its own
/// terminal record: the declared one on the declaring unit's package, and
/// one with no declaration on the other. A `terminal` declaration in each
/// unit is one for each package, not a second declaration for the alias.
#[trace("FR-480-AC-22")]
#[test]
fn each_package_under_a_shared_alias_has_its_own_terminal_record() {
    let declared = |name: &str| {
        format!("terminal {name} using s on N when {{ self.versionNumber = 1000 }};\n")
    };
    let records = |graph: &SourceCheckedGraph| {
        let mut records: Vec<(String, bool)> = graph
            .checked()
            .terminals()
            .iter()
            .map(|terminal| {
                (
                    terminal.package().to_owned(),
                    matches!(terminal.declaration(), TerminalDeclaration::None),
                )
            })
            .collect();
        records.sort();
        records
    };
    let expected = |declaring: &[&str]| {
        let mut expected: Vec<(String, bool)> = [ORIGINAL, ALTERNATE]
            .into_iter()
            .map(|package| (package.to_owned(), !declaring.contains(&package)))
            .collect();
        expected.sort();
        expected
    };
    for packages in ASSIGNMENTS {
        let graph = checked(packages, "type Pa = Integer;", "type Pb = Integer;");
        assert_eq!(
            records(&graph),
            expected(&[]),
            "{packages:?}: neither declares"
        );
        let graph = checked(packages, &declared("DoneA"), "type Pb = Integer;");
        assert_eq!(
            records(&graph),
            expected(&[packages[0]]),
            "{packages:?}: a declares"
        );
        let graph = checked(packages, &declared("DoneA"), &declared("DoneB"));
        assert_eq!(
            records(&graph),
            expected(&packages),
            "{packages:?}: each declares"
        );
        for package in packages {
            let found = graph
                .terminal_in("N", package)
                .expect("the package's record");
            assert_eq!(found.package(), package, "{packages:?}");
        }
        assert!(
            graph.terminal("N").is_none(),
            "{packages:?}: the alias alone names none"
        );
    }
}

/// FR-480-AC-22, FR-230: each unit's `time N` makes the timed model of its
/// own package.
#[trace("FR-480-AC-22")]
#[test]
fn each_units_timed_model_through_a_shared_alias_is_its_own_package() {
    let a = "dimension Time;\nunit ms : Time = rational(1, 1);\ntime N dense unit ms;\n";
    let b = "time N dense unit ms;\n";
    for packages in ASSIGNMENTS {
        let graph = checked(packages, a, b);
        assert_eq!(graph.checked().timed_models().len(), 2, "{packages:?}");
        for package in packages {
            assert!(
                graph
                    .checked()
                    .timed_models()
                    .iter()
                    .any(|timed| timed.model_node().package() == package),
                "{packages:?}: {package}"
            );
            let found = graph
                .timed_model_in("N", package)
                .expect("the package's model");
            assert_eq!(found.model_node().package(), package, "{packages:?}");
        }
        assert!(
            graph.timed_model("N").is_none(),
            "{packages:?}: the alias alone names none"
        );
    }
}

/// control: two units binding `N` to one package still share one
/// model, so their workloads and rewards merge on that one package.
#[trace("FR-480-AC-23")]
#[test]
fn two_units_binding_one_package_still_share_one_model() {
    // One model has one reward `cost`, so the second unit names its own.
    let second = probabilistic("b").replace("cost", "costb");
    for package in [ORIGINAL, ALTERNATE] {
        let graph = checked([package, package], &probabilistic("a"), &second);
        let model = graph.checked().probabilistic_model();
        let rewarded: Vec<&str> = model
            .rewards()
            .iter()
            .map(|reward| reward.operation().key().package.as_str())
            .collect();
        assert_eq!(rewarded, [package, package]);
        for unit in ["a", "b"] {
            let claim = model
                .claims()
                .iter()
                .find(|claim| claim.name() == format!("C{unit}"))
                .expect("the claim");
            assert_eq!(claim.subject().package.identity, package);
        }
    }
}

/// FR-480-AC-21: a plan synthesis grammar `N::ConfigVersion` collects the
/// populations and operations of the package its own unit binds `N` to, and
/// of no other package bound to `N` by another unit.
#[trace("FR-480-AC-21")]
#[test]
fn a_plan_synthesis_through_a_shared_alias_reads_its_own_units_package() {
    let synthesis = |unit: &str| {
        format!(
            "type Lengths{unit} = Int[0,2];\n\
             synthesis R{unit} using t grammar N::ConfigVersion domain Lengths{unit} \
             satisfies {{ true }};\n"
        )
    };
    for packages in ASSIGNMENTS {
        let graph = checked(packages, &synthesis("a"), &synthesis("b"));
        for (unit, package) in ["a", "b"].into_iter().zip(packages) {
            let name = format!("R{unit}");
            let plan = graph
                .syntheses()
                .iter()
                .find(|synthesis| synthesis.name() == name)
                .and_then(|synthesis| synthesis.plan())
                .expect("the plan synthesis");
            let shape = plan.shape();
            assert!(!shape.populations().is_empty(), "{packages:?}: {name}");
            for population in shape.populations() {
                assert_eq!(
                    population.key().package,
                    package,
                    "{packages:?}: {name} population {}",
                    population.field()
                );
            }
            assert!(!shape.operations().is_empty(), "{packages:?}: {name}");
            let declaring: Vec<String> = shape
                .operations()
                .iter()
                .map(|operation| effective_id_text(operation.declaring()))
                .collect();
            let all = shape.operations().len();
            assert_eq!(
                declaring
                    .iter()
                    .filter(|declaring| declaring.contains(package))
                    .count(),
                all,
                "{packages:?}: {name} operations {declaring:?}"
            );
        }
    }
}

/// the source object types of two units are one model under the
/// source alias, so each resolves its operations, whichever unit declares it
/// and whatever packages the units bind `N` to.
#[test]
fn source_objects_of_several_units_resolve_their_operations() {
    let object = |name: &str| {
        format!(
            "object {name} identity (total) {{\n  total: Int[0, 9];\n  population {name}s;\n  \
             operation bump(): Boolean modifies self.total;\n}}\n"
        )
    };
    let exec = crate::check::stage_exec::StageExec::roomy();
    let identifier = |name: &str| {
        filament_exact::Identifier::construct(name.to_owned(), exec.bounds(), exec.storage())
            .expect("an identifier")
    };
    for packages in ASSIGNMENTS {
        let graph = checked(packages, &object("OrderA"), &object("OrderB"));
        for name in ["OrderA", "OrderB"] {
            let found = graph.resolve_source_operation(&identifier(name), &identifier("bump"));
            assert!(found.is_some(), "{packages:?}: {name}");
        }
    }
}

/// FR-135-AC-12: a refinement's abstract and concrete aliases resolve in
/// the source unit that declares it, even when another unit binds the same
/// spelling to a different package.
#[trace("FR-135-AC-12")]
#[test]
fn refinement_rows_keep_the_declaring_units_model_package_identities() {
    let profiles = format!("{PROFILES}profile inf = \"filament.temporal.infinite-trace/v1\";\n");
    let refinement = |package: &str, name: &str| {
        format!(
            "model N = {package:?};\n\
             refinement {name} using inf abstract N concrete N {{\n\
               population N::config_history from N::config_history;\n\
               object N::ConfigVersion from N::ConfigVersion {{\n\
                 versionNumber = self.versionNumber;\n\
                 parent = self.parent;\n\
               }}\n\
               step N::ConfigVersion::attemptUpdate -> stutter;\n\
             }}"
        )
    };
    let first = refinement(ORIGINAL, "RefA");
    let second = refinement(ALTERNATE, "RefB");
    let graph = assemble_model_units_with(&profiles, &[("a", &first), ("b", &second)])
        .unwrap_or_else(|refusal| panic!("both refinement units assemble: {refusal:?}"))
        .check(
            CheckMode::Linked,
            CheckingLimits::default(),
            &crate::check::test_support::ZeroRewardEvaluator,
        )
        .unwrap_or_else(|refusals| panic!("both refinement units check: {refusals:?}"));

    for (name, package) in [("RefA", ORIGINAL), ("RefB", ALTERNATE)] {
        let position = graph
            .checked()
            .refinements()
            .iter()
            .position(|refinement| refinement.name() == name)
            .expect("the unit's checked refinement");
        let refinement = &graph.checked().refinements()[position];
        let facts = &graph.refinement_facts()[position];
        assert_eq!(
            facts.abstract_model_selection().identity,
            package,
            "{name}: abstract model selection"
        );
        assert_eq!(
            facts.concrete_model_selection().identity,
            package,
            "{name}: concrete model selection"
        );
        let [population] = refinement.populations() else {
            panic!("{name}: one population row: {:?}", refinement.populations());
        };
        assert_eq!(population.abstract_population().package, package, "{name}");
        assert_eq!(population.concrete_population().package, package, "{name}");
        let [object] = refinement.objects() else {
            panic!("{name}: one object row: {:?}", refinement.objects());
        };
        assert_eq!(object.abstract_type().package, package, "{name}");
        assert_eq!(object.concrete_type().package, package, "{name}");
    }
}
