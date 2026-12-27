//! Controls that retain both source-checked loans through one Kani invocation.

use std::{fmt::Write, path::PathBuf, time::Instant};

use filament_contract_model::{
    CheckedOccurrenceRole, CheckedPackageReadLimits, CheckedPackageV2, CheckedPackageV2ReadResult,
    CheckedTerm,
};
use filament_exact::{Bounds, Cancel};
use filament_semantic_value::checking::{CheckMode, CheckingLimits};
use fsl_foundation::{BackendId, RequestIndex, SourceIdentity};
use fsl_package::{
    function_helper_name, AnalysisView, BarePackage, CheckedPackage, ContractArtifact,
    ContractCallSite, ContractProofSelection, ContractSiteProperty, EmitLimits, EmitRequest,
    EmittedKaniProperties, EmittedKaniProperty, EmittedMemberScope, PreparedProof, ProofMember,
    ProofSource, ProofTarget,
};
use fsl_semantics::check::{test_support::ZeroRewardEvaluator, PackageDeclarations};
use ix_trace_rs::trace;
use serde_json::{json, Value};

use super::*;
use crate::{settle_linked_proof, tool_launch::RegisteredProofTool, LinkedInvocation};

const SOURCE: &[u8] = br#"
language "ix:native" edition "1-draft";
profile v = "filament.value.complete/v1";
function Eligible using v(flag: Boolean): Boolean pure { flag }
function Submit using v(flag: Boolean): Boolean pure { Eligible(flag) or not Eligible(flag) }
"#;
const SELECTORS: [&str; 2] = ["submit", "eligible"];

#[derive(Clone, Copy, Debug)]
enum Case {
    Healthy,
    CallerDomain,
    CalleePreconditions,
    WrongTarget,
    Split,
}

fn with_members(
    case: Case,
    check: impl FnOnce(LinkedInvocation<'_>, Vec<LinkedMemberLaunch<'_>>, &str, &ProofBudget),
) {
    let cancel = Cancel::new();
    let budget = ProofBudget::new(Instant::now(), Default::default(), None, None, &cancel);
    let bounds = Bounds::new(fsl_replay_base::test_support::scalar_limits(), cancel);
    let storage = budget.memory();
    let context = fsl_cst::ParserContext::new();
    let parsed = fsl_cst::parse(
        &context,
        SourceIdentity::new("agent-ix", "test:joint-kani"),
        "joint.native",
        SOURCE,
        fsl_cst::SyntaxLimits::default(),
    )
    .unwrap();
    assert!(
        parsed.diagnostics().is_empty(),
        "{:?}",
        parsed.diagnostics()
    );
    let original = parsed.source().reference().clone();
    let built = fsl_forms::build_unit(&parsed).unwrap();
    let packages = fsl_model_intake::package_input([], &bounds, storage).unwrap();
    let models = fsl_semantics::model::intake::admit_unit(
        &built.selections().models,
        &packages,
        Default::default(),
        &bounds,
        storage,
    )
    .unwrap();
    let declarations = PackageDeclarations::assemble(
        original,
        "joint".to_owned(),
        built,
        models,
        Vec::new(),
        &bounds,
        storage,
    )
    .unwrap()
    .check(
        CheckMode::Linked,
        CheckingLimits::default(),
        &ZeroRewardEvaluator,
    )
    .unwrap();
    let emission = fsl_package::emit(
        &CheckedPackage::link(declarations),
        &EmitRequest::new(EmitLimits::new(1 << 23)),
    )
    .unwrap();
    let checked = match CheckedPackageV2::read(
        emission.package().bytes(),
        CheckedPackageReadLimits::bounded(),
        emission.evidence(),
    ) {
        CheckedPackageV2ReadResult::Admitted(checked) => checked,
        refusal => panic!("checked contract package refused: {refusal:?}"),
    };
    let bare = BarePackage::new(&checked);
    let body = |name| {
        let function = bare.value_function(name).unwrap();
        bare.value_function_clause(&function, &bounds, storage)
            .unwrap()
            .unwrap()
    };
    let caller_body = body("Submit");
    let callee_body = body("Eligible");
    let select = |name, occurrence| {
        PreparedProof::select_boolean_function(
            &checked,
            occurrence,
            name,
            ProofSource::Emitted(&emission),
            &bounds,
            storage,
        )
        .unwrap()
    };
    let callee = select("Eligible", &callee_body.occurrences[0]);
    let ProofTarget::Value { declaration, .. } = callee.job().target() else {
        panic!("the checked callee is a value function");
    };
    let helper = function_helper_name("Eligible", declaration.ordinal);
    let contract = format!(
        "#[kani::requires(true)]\n#[kani::ensures(|result| *result == flag)]\nfn {helper}(flag: bool) -> bool {{ flag }}\n"
    );
    let artifact = ContractArtifact {
        path: "contract.rs",
        bytes: contract.as_bytes(),
    };
    let mut sites: Vec<_> = checked
        .resolved_graph()
        .nodes
        .iter()
        .filter(|node| {
            matches!(&node.body, CheckedTerm::Application { operation, .. }
            if operation.identity() == Some("filament.op.function.call"))
        })
        .flat_map(|node| {
            node.occurrences
                .iter()
                .filter(|occurrence| occurrence.role == CheckedOccurrenceRole::Expression)
                .map(|occurrence| ContractCallSite {
                    node: &node.node_id,
                    occurrence,
                })
        })
        .collect();
    sites.sort_unstable_by_key(|site| {
        checked
            .source_map()
            .iter()
            .find(|row| {
                &row.node_id == site.node
                    && row.role == site.occurrence.role
                    && row.ordinal == site.occurrence.ordinal
            })
            .unwrap()
            .regions[0]
            .start
    });
    assert_eq!(sites.len(), 2);
    let caller = select("Submit", &caller_body.occurrences[0])
        .with_contract_proofs(
            vec![ContractProofSelection {
                caller_position: 0,
                sites: &sites,
                callee: &callee,
                caller_harness: "submit.rs",
                proof_harness: "eligible.rs",
                contract: artifact,
            }],
            &bounds,
            storage,
        )
        .unwrap();
    let job = caller.job();
    let Some(ProofMember::Contract(proof)) = job.member(1) else {
        panic!("the selected invocation has a checked callee");
    };
    let target = if matches!(case, Case::WrongTarget) {
        "wrong"
    } else {
        &helper
    };
    let mut caller_rust = format!(
        "#[kani::proof]\n#[kani::stub_verified(crate::{target})]\nfn submit() {{\n    let flag: bool = kani::any();\n"
    );
    let mut caller_statements = Vec::new();
    for (index, &site) in sites.iter().enumerate() {
        for (property, role, macro_name, condition) in [
            (
                ContractSiteProperty::CallerDomain,
                LinkedPropertyRole::CallerDomain(site),
                "assert",
                if index == 0 && matches!(case, Case::CallerDomain) {
                    "flag"
                } else {
                    "u8::from(flag) <= 1"
                },
            ),
            (
                ContractSiteProperty::CalleePreconditions,
                LinkedPropertyRole::CalleePreconditions(site),
                "assert",
                if index == 0 && matches!(case, Case::CalleePreconditions) {
                    "flag"
                } else {
                    "u8::from(!flag) <= 1"
                },
            ),
            (
                ContractSiteProperty::Reachability,
                LinkedPropertyRole::CallReachability(site),
                "kani::cover",
                "true",
            ),
        ] {
            let label = proof.property_label(site, property).unwrap();
            let statement = format!("{macro_name}!({condition}, \"{label}\");");
            writeln!(&mut caller_rust, "    {statement}").unwrap();
            caller_statements.push((role, statement));
        }
        if index == 0 {
            writeln!(
                &mut caller_rust,
                "    let result = if {helper}(flag) {{ true }} else {{"
            )
            .unwrap();
        } else {
            writeln!(&mut caller_rust, "        !{helper}(flag)\n    }};").unwrap();
        }
    }
    let caller_goal = "assert!(result, \"checked caller\");";
    let caller_cover = "kani::cover!(true, \"caller reached\");";
    let callee_goal = "assert!(result == flag, \"checked callee\");";
    let callee_cover = "kani::cover!(true, \"callee reached\");";
    writeln!(
        &mut caller_rust,
        "    {caller_goal}\n    {caller_cover}\n}}"
    )
    .unwrap();
    let callee_rust = format!(
        "#[kani::proof_for_contract(crate::{helper})]\nfn eligible() {{\n    let flag: bool = kani::any();\n    let result = {helper}(flag);\n    {callee_goal}\n    {callee_cover}\n}}\n"
    );
    let library = format!("{contract}{caller_rust}{callee_rust}");
    let artifacts = [artifact];
    let mut caller_properties = vec![
        EmittedKaniProperty {
            role: LinkedPropertyRole::Goal,
            statement: caller_goal,
        },
        EmittedKaniProperty {
            role: LinkedPropertyRole::Cover,
            statement: caller_cover,
        },
    ];
    caller_properties.extend(caller_statements.iter().map(|(role, statement)| {
        EmittedKaniProperty {
            role: *role,
            statement,
        }
    }));
    let callee_properties = [
        EmittedKaniProperty {
            role: LinkedPropertyRole::Goal,
            statement: callee_goal,
        },
        EmittedKaniProperty {
            role: LinkedPropertyRole::Cover,
            statement: callee_cover,
        },
    ];
    let first_domain_goal = &caller_statements[0].1;
    let (_, label) = first_domain_goal.rsplit_once(", ").unwrap();
    let substituted_goal = format!("assert!(false, {label}");
    let mutated_source = caller_rust.replacen(first_domain_goal, &substituted_goal, 1);
    let mut members = [
        EmittedMemberScope {
            anchor: None,
            artifact: "submit.rs",
            artifact_source: &caller_rust,
            contracts: &artifacts,
            kani: Some(EmittedKaniProperties {
                selector: SELECTORS[0],
                properties: &caller_properties,
            }),
            entries: &[],
        },
        EmittedMemberScope {
            anchor: None,
            artifact: "eligible.rs",
            artifact_source: &callee_rust,
            contracts: &artifacts,
            kani: Some(EmittedKaniProperties {
                selector: SELECTORS[1],
                properties: &callee_properties,
            }),
            entries: &[],
        },
    ];
    let backend = BackendId::new("kani");
    let request = RequestIndex::new(0);
    members[0].artifact_source = &mutated_source;
    assert!(job
        .admit_emitted_scope(request, &backend, &members, &bounds, storage)
        .is_err());
    members[0].artifact_source = &caller_rust;
    let scope = job
        .admit_emitted_scope(request, &backend, &members, &bounds, storage)
        .unwrap();
    let mut invocation = LinkedInvocation::start(scope, &bounds, storage).unwrap();
    let authorized = SELECTORS
        .iter()
        .map(|_| invocation.next_member().unwrap())
        .collect();
    check(invocation, authorized, &library, &budget);
}

fn mocked_report(entries: &[KaniLaunchMember<'_>], case: Case) -> Vec<u8> {
    let mut rejected = false;
    let results: Vec<_> = entries.iter().map(|entry| {
        let checks: Vec<Value> = entry.sites.iter().enumerate().map(|(index, (line, role))| {
            let cover = matches!(role, LinkedPropertyRole::Cover | LinkedPropertyRole::CallReachability(_));
            let mutant = !rejected && matches!((case, role),
                (Case::CallerDomain, LinkedPropertyRole::CallerDomain(_))
                    | (Case::CalleePreconditions, LinkedPropertyRole::CalleePreconditions(_)));
            rejected |= mutant;
            json!({
                "id": index + 1,
                "status": if cover { "Satisfied" } else if mutant { "Failure" } else { "Success" },
                "category": if cover { "cover" } else { "assertion" },
                "location": { "file": "src/lib.rs", "line": line.to_string(), "column": "1" },
            })
        }).collect();
        json!({"harness_id": entry.selector, "status": "Success", "checks": checks})
    }).collect();
    serde_json::to_vec(&json!({
        "metadata": {"version": "1.0"}, "verification_results": {"results": results},
    }))
    .unwrap()
}

#[test]
#[trace("FSpec-FR-196-AC-12", "FSpec-FR-331-AC-91")]
fn checked_joint_contract_joins_both_members_and_every_call_site() {
    for case in [
        Case::Healthy,
        Case::CallerDomain,
        Case::CalleePreconditions,
        Case::WrongTarget,
    ] {
        with_members(case, |invocation, mut entries, source, budget| {
            assert!(whole_invocation(&entries));
            assert!(!whole_invocation(&entries[..1]));
            assert!(!whole_invocation(&entries[1..]));
            entries.swap(0, 1);
            assert!(!whole_invocation(&entries));
            entries.swap(0, 1);
            let entries: Vec<_> = entries
                .into_iter()
                .map(|member| bind_emission(source, member).unwrap())
                .collect();
            if matches!(case, Case::WrongTarget) {
                assert!(!targets::match_all(source, &entries));
                return;
            }
            assert!(targets::match_all(source, &entries));
            let selected = SELECTORS.map(str::to_owned);
            let observed = mocked_report(&entries, case);
            let evidence =
                certify_report(entries, &selected, &observed, budget).unwrap_or_default();
            assert_eq!(
                settle_linked_proof(invocation, evidence).is_ok(),
                matches!(case, Case::Healthy)
            );
        });
    }
}

#[test]
#[ignore = "requires the registered Kani toolchain and delegated process memory ceilings"]
#[trace("FSpec-FR-196-AC-12", "FSpec-FR-331-AC-91", "FSpec-FR-833-AC-27")]
fn checked_joint_contract_monitors_healthy_and_mutant_launches() {
    let launcher = std::env::var_os("FSL_KANI_LAUNCHER").map_or_else(
        || {
            std::env::split_paths(&std::env::var_os("PATH").unwrap_or_default())
                .map(|directory| directory.join("cargo-kani"))
                .find(|path| path.is_file())
                .expect("installed cargo-kani")
        },
        PathBuf::from,
    );
    let owners = LaunchOwners::real();
    let ceiling = NonZeroU64::new(5_000_000_000).unwrap();
    let timeout = Duration::from_secs(60);
    let solver = "cadical";
    let unwind = "4";
    for case in [
        Case::Healthy,
        Case::CallerDomain,
        Case::CalleePreconditions,
        Case::Split,
    ] {
        with_members(case, |invocation, mut entries, source, budget| {
            let intended_failure = match case {
                Case::CallerDomain | Case::CalleePreconditions => {
                    let caller = invocation.scope().member_source(0).unwrap();
                    let offset = source[..source.find(caller).unwrap()].lines().count();
                    let properties = invocation.scope().member_kani(0).unwrap();
                    let (line, _) = properties
                        .sites()
                        .iter()
                        .find(|(_, role)| {
                            matches!(
                                (case, role),
                                (Case::CallerDomain, LinkedPropertyRole::CallerDomain(_))
                                    | (
                                        Case::CalleePreconditions,
                                        LinkedPropertyRole::CalleePreconditions(_)
                                    )
                            )
                        })
                        .unwrap();
                    Some(*line + u32::try_from(offset).unwrap())
                }
                Case::Healthy | Case::WrongTarget | Case::Split => None,
            };
            let project = tempfile::tempdir().unwrap();
            let directory = project.path();
            fs::create_dir(directory.join("src")).unwrap();
            fs::write(
                directory.join("Cargo.toml"),
                "[package]\nname = \"joint-control\"\nversion = \"0.0.0\"\nedition = \"2021\"\n",
            )
            .unwrap();
            fs::write(directory.join("src/lib.rs"), source).unwrap();
            let report_path = directory.join("report.json");
            let register = || {
                let mut tool = RegisteredProofTool::kani(&launcher, budget).unwrap();
                let mut versions = None;
                for _ in 0..2 {
                    let observed = tool.observe_kani(timeout, ceiling, &owners).unwrap();
                    assert!(
                        observed.started,
                        "the registered version observation must start: {:?}",
                        observed.outcome
                    );
                    let LaunchOutcome::Completed {
                        exited_successfully: true,
                        streams,
                        ..
                    } = &observed.outcome
                    else {
                        panic!(
                            "the registered version observation failed: {:?}",
                            observed.outcome
                        );
                    };
                    assert!(
                        observed.memory.enforcement_error.is_none(),
                        "version observation cleanup: {:?}",
                        observed.memory.enforcement_error
                    );
                    versions = super::super::versions::parse_kani_versions(&streams.merged_text());
                    assert!(
                        versions.is_some(),
                        "unrecognized versions: {:?}",
                        streams.merged_text()
                    );
                }
                assert!(
                    tool.permits_kani(&launcher),
                    "both observations must qualify the same launcher"
                );
                (tool, versions)
            };
            let command = |selectors: &[&str], witness| {
                let mut command = Command::new(&launcher);
                command
                    .current_dir(directory)
                    .env("CARGO_TARGET_DIR", directory.join("target"))
                    .args(["kani", "--lib"]);
                for selector in selectors {
                    command.args(["--harness", *selector, "--exact"]);
                }
                command
                    .args([
                        "-Z",
                        "function-contracts",
                        "-Z",
                        "stubbing",
                        "-Z",
                        "unstable-options",
                        "--solver",
                        solver,
                        "--unwind",
                        unwind,
                        "--export-json",
                    ])
                    .arg(&report_path);
                if witness {
                    command.args(["-Z", "concrete-playback", "--concrete-playback", "print"]);
                }
                command
            };
            if matches!(case, Case::Split) {
                entries.truncate(1);
            }
            let selectors: Vec<_> = entries
                .iter()
                .map(|member| member.kani_selector().unwrap())
                .collect();
            let (tool, versions) = register();
            let started_at = Instant::now();
            let launched = run_kani_members(
                command(&selectors, false),
                timeout,
                ceiling,
                tool,
                &owners,
                KaniLaunchSelection {
                    library: source,
                    report_path: &report_path,
                    members: KaniLaunchMembers::Proof(entries),
                },
            );
            let elapsed = started_at.elapsed();
            if matches!(case, Case::Split) {
                assert!(
                    matches!(launched, Err(error) if error.kind() == io::ErrorKind::InvalidInput)
                );
                assert!(!report_path.exists());
                return;
            }
            let launched = launched.unwrap();
            assert!(launched.launch.started, "{:?}", launched.launch.outcome);
            assert_eq!(launched.observations.len(), SELECTORS.len());
            for (position, observation) in launched.observations.iter().enumerate() {
                assert!(invocation.observed_member(position, observation));
                assert!(!invocation.candidate_member(position, observation));
                assert!(!invocation.observed_member(1 - position, observation));
            }
            let expected_witnesses = if intended_failure.is_some() { 1 } else { 0 };
            assert_eq!(launched.witnesses.len(), expected_witnesses);
            with_members(case, |other, _, _, _| {
                for (position, observation) in launched.observations.iter().enumerate() {
                    assert!(!other.observed_member(position, observation));
                }
            });
            let confirmed = launched
                .launch
                .memory
                .proof_ceiling
                .expect("the launched proof must confirm its memory ceiling");
            assert_eq!(confirmed.requested_bytes(), ceiling);
            assert!(confirmed.effective_bytes() < ceiling);
            assert_eq!(launched.memory_bytes, confirmed.effective_bytes());
            let (_, report) = launched
                .report
                .unwrap()
                .unwrap_or_else(|| {
                    panic!(
                        "Kani did not export a report: {:?}",
                        launched.launch.outcome
                    )
                })
                .into_parts();
            let report = report.expect("the actual report parses for both original selectors");
            assert_eq!(report.len(), SELECTORS.len());
            let caller = &report[0].report;
            if let Some(line) = intended_failure {
                assert_eq!(caller.status, KaniHarnessStatus::Failure);
                let failures: Vec<_> = caller.checks.iter().filter(|check| {
                    check.status == KaniCheckStatus::Failure
                        && matches!(&check.class, KaniCheckClass::Other(class) if class.as_str() == "assertion")
                }).collect();
                assert_eq!(failures.len(), 1);
                assert_eq!(failures[0].location.file, "src/lib.rs");
                assert_eq!(failures[0].location.line, Some(line));
            } else {
                assert_eq!(caller.status, KaniHarnessStatus::Success);
            }
            assert_eq!(report[1].report.status, KaniHarnessStatus::Success);
            if let Some(line) = intended_failure {
                let (tool, _) = register();
                let witnessed = run_kani_members(
                    command(&SELECTORS[..1], true),
                    timeout,
                    ceiling,
                    tool,
                    &owners,
                    KaniLaunchSelection {
                        library: source,
                        report_path: &report_path,
                        members: KaniLaunchMembers::Witness(launched.witnesses),
                    },
                )
                .unwrap();
                assert!(witnessed.proofs.is_empty());
                assert!(witnessed.witnesses.is_empty());
                let [observation] = witnessed.observations.as_slice() else {
                    panic!("the original failing member has one completed playback report");
                };
                assert!(invocation.candidate_member(0, observation));
                assert!(!invocation.candidate_member(1, observation));
                let (_, observed) = witnessed.report.unwrap().unwrap().into_parts();
                let observed = observed.unwrap();
                assert_eq!(observed[0].report.status, KaniHarnessStatus::Failure);
                assert!(observed[0].report.checks.iter().any(|check| {
                    check.status == KaniCheckStatus::Failure && check.location.line == Some(line)
                }));
            }
            let settled = settle_linked_proof(invocation, launched.proofs).is_ok();
            assert_eq!(
                settled,
                matches!(case, Case::Healthy),
                "{:?}",
                launched.launch.outcome
            );
            eprintln!(
                "{}",
                json!({
                    "case": format!("{case:?}"),
                    "selectors": SELECTORS,
                    "admitted_inputs": [false, true],
                    "tool_versions": versions,
                    "solver": solver,
                    "unwind": unwind,
                    "requested_bytes": confirmed.requested_bytes().get(),
                    "effective_bytes": confirmed.effective_bytes().get(),
                    "wall_limit_seconds": timeout.as_secs(),
                    "monitored_invocation_seconds": elapsed.as_secs_f64(),
                    "peak_group_bytes": launched.launch.memory.peak_resident_bytes,
                    "peak_memory_source": launched.launch.memory.source,
                    "reached_failing_line": intended_failure,
                    "settled_proof": settled,
                })
            );
        });
    }
}
