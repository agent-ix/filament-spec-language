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
    EmittedMemberScope, PreparedProof, ProofMember, ProofSource, ProofTarget,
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

#[derive(Clone, Copy)]
enum Case {
    Healthy,
    CallerDomain,
    CalleePreconditions,
    WrongTarget,
}

fn with_members(
    case: Case,
    check: impl FnOnce(LinkedInvocation<'_>, Vec<KaniLaunchMember<'_>>, &str, &ProofBudget),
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
    let offset = u32::try_from(contract.lines().count() + 1).unwrap();
    let mut caller_sites = Vec::new();
    for (index, &site) in sites.iter().enumerate() {
        for (property, role, macro_name, condition) in [
            (
                ContractSiteProperty::CallerDomain,
                LinkedPropertyRole::CallerDomain(site),
                "assert",
                if index == 0 && matches!(case, Case::CallerDomain) {
                    "flag"
                } else {
                    "true"
                },
            ),
            (
                ContractSiteProperty::CalleePreconditions,
                LinkedPropertyRole::CalleePreconditions(site),
                "assert",
                if index == 0 && matches!(case, Case::CalleePreconditions) {
                    "flag"
                } else {
                    "true"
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
            let line = offset + u32::try_from(caller_rust.lines().count()).unwrap();
            caller_sites.push((line, role));
            writeln!(
                &mut caller_rust,
                "    {macro_name}!({condition}, \"{label}\");"
            )
            .unwrap();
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
    let goal = offset + u32::try_from(caller_rust.lines().count()).unwrap();
    caller_sites.insert(0, (goal, LinkedPropertyRole::Goal));
    caller_sites.insert(1, (goal + 1, LinkedPropertyRole::Cover));
    caller_rust.push_str("    assert!(result, \"checked caller\");\n    kani::cover!(true, \"caller reached\");\n}\n");
    let callee_rust = format!(
        "#[kani::proof_for_contract(crate::{helper})]\nfn eligible() {{\n    let flag: bool = kani::any();\n    let result = {helper}(flag);\n    assert!(result == flag, \"checked callee\");\n    kani::cover!(true, \"callee reached\");\n}}\n"
    );
    let callee_goal = offset + u32::try_from(caller_rust.lines().count()).unwrap() + 4;
    let library = format!("{contract}{caller_rust}{callee_rust}");
    let artifacts = [artifact];
    let members = [
        EmittedMemberScope {
            anchor: None,
            artifact: "submit.rs",
            artifact_source: &caller_rust,
            contracts: &artifacts,
            entries: &[],
        },
        EmittedMemberScope {
            anchor: None,
            artifact: "eligible.rs",
            artifact_source: &callee_rust,
            contracts: &artifacts,
            entries: &[],
        },
    ];
    let scope = job
        .admit_emitted_scope(
            RequestIndex::new(0),
            &BackendId::new("kani"),
            &members,
            &bounds,
            storage,
        )
        .unwrap();
    let mut invocation = LinkedInvocation::start(scope, &bounds, storage).unwrap();
    let expected = [
        caller_sites,
        vec![
            (callee_goal, LinkedPropertyRole::Goal),
            (callee_goal + 1, LinkedPropertyRole::Cover),
        ],
    ];
    let authorized = SELECTORS
        .into_iter()
        .zip(expected)
        .map(|(selector, sites)| KaniLaunchMember {
            member: invocation.next_member().unwrap(),
            selector: selector.to_owned(),
            sites,
        })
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
            if matches!(case, Case::WrongTarget) {
                assert!(!targets::match_all(source, &entries));
                return;
            }
            assert!(targets::match_all(source, &entries));
            assert!(entries.iter().all(|entry| contains_emission(source, entry)));
            entries.swap(0, 1);
            assert!(!whole_invocation(&entries));
            entries.swap(0, 1);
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
    for case in [Case::Healthy, Case::CallerDomain, Case::CalleePreconditions] {
        with_members(case, |invocation, entries, source, budget| {
            let project = tempfile::tempdir().unwrap();
            let directory = project.path();
            fs::create_dir(directory.join("src")).unwrap();
            fs::write(
                directory.join("Cargo.toml"),
                "[package]\nname = \"joint-control\"\nversion = \"0.0.0\"\nedition = \"2021\"\n",
            )
            .unwrap();
            fs::write(directory.join("src/lib.rs"), source).unwrap();
            let report = directory.join("report.json");
            let mut tool = RegisteredProofTool::kani(&launcher, budget).unwrap();
            for _ in 0..2 {
                tool.observe_kani(timeout, ceiling, &owners).unwrap();
            }
            let mut command = Command::new(&launcher);
            command
                .current_dir(directory)
                .env("CARGO_TARGET_DIR", directory.join("target"))
                .arg("kani");
            for selector in SELECTORS {
                command.args(["--harness", selector, "--exact"]);
            }
            command
                .args([
                    "-Z",
                    "function-contracts",
                    "-Z",
                    "unstable-options",
                    "--export-json",
                ])
                .arg(&report);
            let launched = run_kani_members(
                command,
                timeout,
                ceiling,
                tool,
                &owners,
                KaniLaunchSelection {
                    library: source,
                    report_path: &report,
                    members: entries,
                },
            )
            .unwrap();
            assert!(launched.launch.started, "{:?}", launched.launch.outcome);
            assert!(
                launched.report.is_ok_and(|report| report.is_some()),
                "{:?}",
                launched.launch.outcome
            );
            assert_eq!(
                settle_linked_proof(invocation, launched.proofs).is_ok(),
                matches!(case, Case::Healthy),
                "{:?}",
                launched.launch.outcome
            );
        });
    }
}
