//! Kani proof evidence from the report exported by the original selected process.

use std::{
    ffi::OsStr,
    fs, io,
    num::{NonZeroU64, NonZeroUsize},
    path::Path,
    process::Command,
    time::Duration,
};

use filament_process_runner::{
    launch::{BoundedLaunch, LaunchOutcome, ProofLaunchOptions},
    owners::LaunchOwners,
    proof::ProofBudget,
};
use ix_trace_rs::implements;

use super::{
    kani_report::{
        members_in_request_order, KaniCheckClass, KaniCheckResult, KaniCheckStatus,
        KaniHarnessReport, KaniHarnessStatus, KaniMemberReport, KaniReportRefusal,
        KaniSuccessSummary,
    },
    matches_source,
};
use crate::settling::{
    LinkedMemberLaunch, LinkedMemberReport, LinkedProperty, LinkedPropertyRole,
    LinkedPropertyStatus,
};

#[cfg(test)]
mod joint_controls;
mod targets;

/// The checked selector, exact harness name and source-attributed sites of one member.
pub struct KaniLaunchMember<'a> {
    /// The original member's single-use authorization.
    pub member: LinkedMemberLaunch<'a>,
    /// The exact Kani selection in this proof command.
    pub selector: String,
    /// Physical lines of the emitted roles in the selected library.
    pub sites: Vec<(u32, LinkedPropertyRole<'a>)>,
}

/// Inputs retained by the selected group before its monitored launch.
pub struct KaniLaunchSelection<'a, 'site> {
    /// The exact source library loaded by the compiler for these members.
    pub library: &'a str,
    /// The unique report path used by this one process.
    pub report_path: &'a Path,
    /// Single-use original members in the launch's selection order.
    pub members: Vec<KaniLaunchMember<'site>>,
}

/// What the existing proof launch yielded under its assigned permit.
pub struct KaniLaunchResult {
    /// Actual monitored launcher result including stops and diagnostics.
    pub launch: BoundedLaunch,
    /// Child memory applied to this launch.
    pub memory_bytes: NonZeroU64,
    /// The bytes and sole parse of this launch's actual report.
    pub report: Result<Option<KaniCapturedReport>, KaniReportRefusal>,
    /// Successful members only when the whole selected group's evidence joins.
    pub proofs: Vec<LinkedMemberReport>,
}

/// The report obtained after a monitored Kani launch.
pub struct KaniCapturedReport {
    bytes: Vec<u8>,
    members: Result<Vec<KaniMemberReport>, KaniReportRefusal>,
}

impl KaniCapturedReport {
    /// Transfer the original capture and its one typed parse to the classifier.
    pub fn into_parts(self) -> (Vec<u8>, Result<Vec<KaniMemberReport>, KaniReportRefusal>) {
        (self.bytes, self.members)
    }
}

/// Run the selected group and seal its positive evidence from its own actual Kani report.
#[implements("FSpec-FR-196-AC-12", "FSpec-FR-331-AC-91", "FSpec-FR-833-AC-27")]
pub fn run_kani_members(
    command: Command,
    phase_limit: Duration,
    memory_ceiling: NonZeroU64,
    tool: super::RegisteredProofTool<'_>,
    owners: &LaunchOwners,
    selection: KaniLaunchSelection<'_, '_>,
) -> io::Result<KaniLaunchResult> {
    let invalid = || {
        io::Error::new(
            io::ErrorKind::InvalidInput,
            "Kani command does not match its selected proof group",
        )
    };
    let budget = tool.budget();
    if !tool.permits_kani(Path::new(command.get_program())) {
        return Err(invalid());
    }
    let count = NonZeroUsize::new(selection.members.len()).ok_or_else(invalid)?;
    let library_path = command
        .get_current_dir()
        .ok_or_else(invalid)?
        .join("src/lib.rs");
    let selected: Vec<_> = selection
        .members
        .iter()
        .map(|entry| entry.selector.clone())
        .collect();
    let joint = selection
        .members
        .iter()
        .any(|member| !member.member.contract_proofs.is_empty());
    if (joint && !whole_invocation(&selection.members))
        || !command_matches(&command, &selected, selection.report_path)
        || !matches_source(&library_path, selection.library.as_bytes(), budget)
        || !selection.members.iter().all(|member| {
            member.member.uses_original_budget(budget.memory())
                && contains_emission(selection.library, member)
        })
        || !targets::match_all(selection.library, &selection.members)
    {
        return Err(invalid());
    }
    match fs::remove_file(selection.report_path) {
        Ok(()) => {}
        Err(error) if error.kind() == io::ErrorKind::NotFound => {}
        Err(error) => return Err(error),
    }
    let child = budget
        .child(Some(memory_ceiling))
        .map_err(|_| io::Error::from(io::ErrorKind::Interrupted))?;
    let memory_bytes = child.memory_bytes();
    let launch = child.launch(
        command,
        phase_limit,
        count,
        ProofLaunchOptions::default(),
        owners,
    )?;
    let report = if launch.started
        && launch.memory_stop.is_none()
        && matches!(launch.outcome, LaunchOutcome::Completed { .. })
    {
        super::kani_report::read_report(selection.report_path).map(|bytes| {
            bytes.map(|bytes| {
                let members = KaniHarnessReport::parse_batch(&bytes)
                    .and_then(|members| members_in_request_order(&selected, &members));
                KaniCapturedReport { bytes, members }
            })
        })
    } else {
        Ok(None)
    };
    let _ = fs::remove_file(selection.report_path);
    let proofs = if launch.started
        && launch.memory_stop.is_none()
        && launch.memory.enforcement_error.is_none()
        && matches!(
            launch.outcome,
            LaunchOutcome::Completed {
                exited_successfully: true,
                ..
            }
        )
        && budget.poll().is_ok()
        && matches_source(&library_path, selection.library.as_bytes(), budget)
    {
        report
            .as_ref()
            .ok()
            .and_then(Option::as_ref)
            .and_then(|capture| capture.members.as_ref().ok())
            .and_then(|members| certify_members(selection.members, members, budget))
            .unwrap_or_default()
    } else {
        Vec::new()
    };
    Ok(KaniLaunchResult {
        launch,
        memory_bytes,
        report,
        proofs,
    })
}

fn whole_invocation(members: &[KaniLaunchMember<'_>]) -> bool {
    let Some(first) = members.first() else {
        return false;
    };
    first.member.member_count == members.len()
        && members.iter().enumerate().all(|(position, member)| {
            member.member.position == position
                && std::sync::Arc::ptr_eq(&member.member.identity, &first.member.identity)
        })
}

fn command_matches(command: &Command, selectors: &[String], report: &Path) -> bool {
    let arguments: Vec<_> = command.get_args().collect();
    let selected = arguments
        .windows(3)
        .filter_map(|row| (row[0] == "--harness" && row[2] == "--exact").then_some(row[1]));
    if !selected.eq(selectors.iter().map(OsStr::new)) {
        return false;
    }
    let mut reports = arguments.windows(2).filter(|row| row[0] == "--export-json");
    reports
        .next()
        .is_some_and(|row| row[1] == report.as_os_str())
        && reports.next().is_none()
}

fn contains_emission(library: &str, entry: &KaniLaunchMember<'_>) -> bool {
    let unique = |source: &str| {
        let mut matches = library.match_indices(source);
        matches.next().is_some() && matches.next().is_none()
    };
    let mut emitted = library.match_indices(entry.member.source);
    let Some((start, _)) = emitted.next() else {
        return false;
    };
    let offset = library[..start]
        .bytes()
        .filter(|byte| *byte == b'\n')
        .count();
    emitted.next().is_none()
        && entry
            .member
            .contracts
            .iter()
            .all(|contract| str::from_utf8(contract.bytes).is_ok_and(unique))
        && entry.sites.iter().all(|&(line, role)| {
            let Some(line) = usize::try_from(line)
                .ok()
                .and_then(|line| line.checked_sub(offset + 1))
                .and_then(|line| entry.member.source.lines().nth(line))
                .map(str::trim)
            else {
                return false;
            };
            use fsl_package::ContractSiteProperty;
            let (prefix, site, property) = match role {
                LinkedPropertyRole::Goal => return line.starts_with("assert!("),
                LinkedPropertyRole::Cover => return line.starts_with("kani::cover!("),
                LinkedPropertyRole::CallerDomain(site) => {
                    ("assert!(", site, ContractSiteProperty::CallerDomain)
                }
                LinkedPropertyRole::CalleePreconditions(site) => {
                    ("assert!(", site, ContractSiteProperty::CalleePreconditions)
                }
                LinkedPropertyRole::CallReachability(site) => {
                    ("kani::cover!(", site, ContractSiteProperty::Reachability)
                }
            };
            line.starts_with(prefix)
                && line
                    .strip_suffix("\");")
                    .and_then(|line| line.rsplit_once(", \""))
                    .is_some_and(|(_, label)| {
                        let mut expected = entry
                            .member
                            .stub_contracts()
                            .filter_map(|contract| contract.property_label(site, property));
                        expected.next().is_some_and(|expected| expected == label)
                            && expected.next().is_none()
                    })
        })
}

#[cfg(test)]
fn certify_report(
    expected: Vec<KaniLaunchMember<'_>>,
    selected: &[String],
    report: &[u8],
    budget: &ProofBudget,
) -> Option<Vec<LinkedMemberReport>> {
    let members = KaniHarnessReport::parse_batch(report).ok()?;
    let ordered = members_in_request_order(selected, &members).ok()?;
    certify_members(expected, &ordered, budget)
}

fn certify_members(
    expected: Vec<KaniLaunchMember<'_>>,
    ordered: &[KaniMemberReport],
    budget: &ProofBudget,
) -> Option<Vec<LinkedMemberReport>> {
    if expected.len() != ordered.len() {
        return None;
    }
    expected
        .into_iter()
        .zip(ordered)
        .map(|(entry, observed)| {
            budget.poll().ok()?;
            if observed.timed_out
                || observed.report.status != KaniHarnessStatus::Success
                || !matches!(
                    observed.report.success_summary(true),
                    KaniSuccessSummary::Verified
                )
            {
                return None;
            }
            let properties = attributed_properties(&observed.report.checks, &entry.sites)?;
            let contracts = entry.member.contracts;
            entry.member.complete_kani(contracts, &properties).ok()
        })
        .collect()
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{settle_linked_proof, LinkedInvocation};
    use filament_exact::{Bounds, Cancel, NodeKey, PathSegment};
    use filament_process_runner::proof::ProofCeilings;
    use fsl_foundation::{BackendId, RequestIndex};
    use ix_trace_rs::trace;
    use serde_json::json;

    #[test]
    #[trace("FSpec-FR-331-AC-91", "FSpec-FR-331-AC-99")]
    fn linked_kani_requires_the_original_invocation_members_and_covers() {
        let cancel = Cancel::new();
        let proof = ProofBudget::new(
            std::time::Instant::now(),
            ProofCeilings::default(),
            None,
            None,
            &cancel,
        );
        let bounds = Bounds::new(
            *fsl_replay_base::test_support::fixture_bounds().limits(),
            cancel,
        );
        let scope = || {
            let node = NodeKey::construct(
                "proof".to_owned(),
                vec![PathSegment::Text("invariant".to_owned())],
                0,
                &bounds,
                proof.memory(),
            )
            .unwrap();
            let scope = fsl_package::AdmittedProofScope::for_reader_test(
                fsl_package::ObligationIdentity::new(node, None, 0),
                RequestIndex::new(0),
                BackendId::new("kani"),
                filament_contract_model::CapabilityKind::OperationContract,
                None,
                vec!["initial.rs", "preserve.rs"],
                Vec::new(),
            );
            LinkedInvocation::start(scope, &bounds, proof.memory()).unwrap()
        };
        let selectors = [
            "checked::initial".to_owned(),
            "checked::preserve".to_owned(),
        ];
        let authorize = |invocation: &mut LinkedInvocation<'static>| {
            selectors
                .iter()
                .zip(["initial.rs", "preserve.rs"])
                .map(|(selector, path)| {
                    let member = invocation.next_member().unwrap();
                    assert!(member.matches_artifact(path, "fixture"));
                    assert!(!member.matches_artifact(path, "another artifact at the same path"));
                    KaniLaunchMember {
                        member,
                        selector: selector.clone(),
                        sites: vec![
                            (17, LinkedPropertyRole::Goal),
                            (18, LinkedPropertyRole::Cover),
                        ],
                    }
                })
                .collect::<Vec<_>>()
        };
        let report = |selector: &str, cover: &str, goal_line: &str| {
            json!({
                "harness_id": selector, "status": "Success",
                "checks": [
                    {"id": 1, "status": "Success", "category": "assertion", "location": {"file":"src/lib.rs", "line": goal_line, "column":"1"}},
                    {"id": 2, "status": cover, "category": "cover", "location": {"file":"src/lib.rs", "line":"18", "column":"1"}}
                ]
            })
        };
        let report_file = |results: &[serde_json::Value]| {
            serde_json::to_vec(&json!({
                "metadata":{"version":"1.0"}, "verification_results":{"results":results}
            }))
            .unwrap()
        };
        let first = report(&selectors[0], "Satisfied", "17");
        let second = report(&selectors[1], "Satisfied", "17");
        let healthy = report_file(&[first.clone(), second.clone()]);
        let mut original = scope();
        let authorized = authorize(&mut original);
        assert!(whole_invocation(&authorized));
        assert!(!whole_invocation(&authorized[..1]));
        assert!(!whole_invocation(&authorized[1..]));
        let evidence = certify_report(authorized, &selectors, &healthy, &proof).unwrap();
        assert!(settle_linked_proof(original, evidence).is_ok());

        for mutant in [
            report_file(std::slice::from_ref(&first)),
            report_file(&[
                first.clone(),
                report("another::preserve", "Satisfied", "17"),
            ]),
            report_file(&[first.clone(), report(&selectors[1], "Unsatisfiable", "17")]),
            report_file(&[first.clone(), report(&selectors[1], "Satisfied", "22")]),
            report_file(&[first, second.clone(), second]),
        ] {
            assert!(certify_report(authorize(&mut scope()), &selectors, &mutant, &proof).is_none());
        }
        let mut original = scope();
        let mut foreign = scope();
        let mut evidence =
            certify_report(authorize(&mut original), &selectors, &healthy, &proof).unwrap();
        let foreign =
            certify_report(authorize(&mut foreign), &selectors, &healthy, &proof).unwrap();
        evidence[1] = foreign.into_iter().nth(1).unwrap();
        assert!(settle_linked_proof(original, evidence).is_err());
    }
}

fn attributed_properties<'a>(
    checks: &[KaniCheckResult],
    sites: &[(u32, LinkedPropertyRole<'a>)],
) -> Option<Vec<LinkedProperty<'a>>> {
    sites
        .iter()
        .map(|&(line, role)| {
            let cover = matches!(
                role,
                LinkedPropertyRole::Cover | LinkedPropertyRole::CallReachability(_)
            );
            let mut matches = checks.iter().filter(|check| {
                check.location.file == "src/lib.rs"
                    && check.location.line == Some(line)
                    && match &check.class {
                        KaniCheckClass::Cover => cover,
                        KaniCheckClass::Other(class) => !cover && class.as_str() == "assertion",
                        KaniCheckClass::Unwind | KaniCheckClass::RecursionUnwind => false,
                    }
            });
            let check = matches.next()?;
            if matches.next().is_some() {
                return None;
            }
            let status = match check.status {
                KaniCheckStatus::Success => LinkedPropertyStatus::Held,
                KaniCheckStatus::Satisfied => LinkedPropertyStatus::Reached,
                _ => LinkedPropertyStatus::Unproved,
            };
            Some(LinkedProperty {
                report_id: check.id,
                role,
                status,
            })
        })
        .collect()
}
