//! Kani proof evidence from the report exported by the original selected process.

use std::{
    fs, io,
    num::{NonZeroU64, NonZeroUsize},
    path::Path,
    process::Command,
    sync::Arc,
    time::Duration,
};

use filament_process_runner::{
    launch::{BoundedLaunch, LaunchOutcome, ProofLaunchOptions},
    memory::ProofMemoryCeiling,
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
    LinkedMemberLaunch, LinkedMemberObservation, LinkedMemberReport, LinkedProperty,
    LinkedPropertyRole, LinkedPropertyStatus, ObservationKind,
};

#[cfg(test)]
mod joint_controls;
mod source;
mod targets;

struct KaniLaunchMember<'a> {
    member: LinkedMemberLaunch<'a>,
    selector: String,
    sites: Vec<(u32, LinkedPropertyRole<'a>)>,
}

/// Inputs retained by the selected group before its monitored launch.
pub struct KaniLaunchSelection<'a, 'site> {
    /// The exact source library loaded by the compiler for these members.
    pub library: &'a str,
    /// The unique report path used by this one process.
    pub report_path: &'a Path,
    /// Single-use original members in the launch's selection order.
    pub members: KaniLaunchMembers<'site>,
}

/// The original proof members or the failed proof members owing playback.
pub enum KaniLaunchMembers<'a> {
    /// The invocation's checked proof selectors.
    Proof(Vec<LinkedMemberLaunch<'a>>),
    /// The single-use continuations from authenticated proof reports.
    Witness(Vec<KaniWitnessMember<'a>>),
}

/// A failed proof member authorized for its one concrete-playback launch.
pub struct KaniWitnessMember<'a> {
    member: LinkedMemberLaunch<'a>,
    source: Arc<KaniWitnessSource>,
}

struct KaniWitnessSource {
    directory: std::path::PathBuf,
    library: String,
    manifest: source::BoundManifest,
    _storage: filament_exact::StorageLease,
}

impl KaniWitnessMember<'_> {
    /// The member position authenticated by the original proof launch.
    pub const fn position(&self) -> usize {
        self.member.position()
    }
}

/// What the existing proof launch yielded under its assigned permit.
pub struct KaniLaunchResult<'a> {
    /// Actual monitored launcher result including stops and diagnostics.
    pub launch: BoundedLaunch,
    /// Confirmed effective child memory, or the request if startup could not confirm it.
    pub memory_bytes: NonZeroU64,
    /// The bytes and sole parse of this launch's actual report.
    pub report: Result<Option<KaniCapturedReport>, KaniReportRefusal>,
    /// Observed members of this exact launch, including falsified and unproved members.
    pub observations: Vec<LinkedMemberObservation>,
    /// Playback continuations issued only for members with an authentic failed proof report.
    pub witnesses: Vec<KaniWitnessMember<'a>>,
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
pub fn run_kani_members<'a>(
    command: Command,
    phase_limit: Duration,
    memory_ceiling: NonZeroU64,
    tool: super::RegisteredProofTool<'_>,
    owners: &LaunchOwners,
    selection: KaniLaunchSelection<'_, 'a>,
) -> io::Result<KaniLaunchResult<'a>> {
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
    let directory = command.get_current_dir().ok_or_else(invalid)?;
    let (witness, members): (bool, Vec<_>) = match selection.members {
        KaniLaunchMembers::Proof(members) => (false, members),
        KaniLaunchMembers::Witness(members) => {
            let members = members
                .into_iter()
                .map(|continuation| {
                    (continuation.source.directory == directory
                        && continuation.source.library == selection.library
                        && continuation.source.manifest.matches(budget))
                    .then_some(continuation.member)
                })
                .collect::<Option<Vec<_>>>()
                .ok_or_else(invalid)?;
            (true, members)
        }
    };
    let count = NonZeroUsize::new(members.len()).ok_or_else(invalid)?;
    let library_path = directory.join(source::LIBRARY);
    let joint = members
        .iter()
        .any(|member| !member.contract_proofs.is_empty());
    if (joint && !witness && !whole_invocation(&members))
        || !matches_source(&library_path, selection.library.as_bytes(), budget)
    {
        return Err(invalid());
    }
    let members: Vec<_> = members
        .into_iter()
        .map(|member| {
            budget.poll().ok()?;
            member.uses_original_budget(budget.memory()).then_some(())?;
            bind_emission(selection.library, member)
        })
        .collect::<Option<_>>()
        .ok_or_else(invalid)?;
    let selected: Vec<_> = members.iter().map(|entry| entry.selector.clone()).collect();
    if !source::command_matches(&command, &selected, selection.report_path, witness)
        || !targets::match_all(selection.library, &members)
    {
        return Err(invalid());
    }
    let manifest = source::BoundManifest::read(directory, budget).ok_or_else(invalid)?;
    match fs::remove_file(selection.report_path) {
        Ok(()) => {}
        Err(error) if error.kind() == io::ErrorKind::NotFound => {}
        Err(error) => return Err(error),
    }
    let child = budget
        .child(Some(memory_ceiling))
        .map_err(|_| io::Error::from(io::ErrorKind::Interrupted))?;
    let requested_memory = child.memory_bytes();
    let launch = child.launch(
        command,
        phase_limit,
        count,
        ProofLaunchOptions::default(),
        owners,
    )?;
    let memory_bytes = launch
        .memory
        .proof_ceiling
        .map_or(requested_memory, ProofMemoryCeiling::effective_bytes);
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
    let authentic = launch.started
        && launch.memory_stop.is_none()
        && launch.memory.enforcement_error.is_none()
        && matches!(launch.outcome, LaunchOutcome::Completed { .. })
        && budget.poll().is_ok()
        && matches_source(&library_path, selection.library.as_bytes(), budget)
        && manifest.matches(budget);
    let observed = if authentic {
        report
            .as_ref()
            .ok()
            .and_then(Option::as_ref)
            .and_then(|capture| capture.members.as_ref().ok())
            .filter(|observed| observed.len() == members.len())
    } else {
        None
    };
    let kind = if witness {
        ObservationKind::KaniWitness
    } else {
        ObservationKind::KaniProof
    };
    let observations = observed
        .map(|reports| {
            members
                .iter()
                .zip(reports)
                .filter_map(|(entry, report)| {
                    (!witness || failed_member(report)).then(|| entry.member.observed(kind))
                })
                .collect()
        })
        .unwrap_or_default();
    let proofs = if !witness
        && matches!(
            launch.outcome,
            LaunchOutcome::Completed {
                exited_successfully: true,
                ..
            }
        ) {
        observed
            .and_then(|members_report| certify_members(&members, members_report, budget))
            .unwrap_or_default()
    } else {
        Vec::new()
    };
    let witnesses = match observed {
        Some(reports) if !witness && reports.iter().any(failed_member) => {
            let storage = budget
                .retain(selection.library.len() as u64)
                .map_err(|_| io::Error::from(io::ErrorKind::Interrupted))?;
            let source = Arc::new(KaniWitnessSource {
                directory: directory.to_path_buf(),
                library: selection.library.to_owned(),
                manifest,
                _storage: storage,
            });
            members
                .into_iter()
                .zip(reports)
                .filter_map(|(entry, report)| {
                    failed_member(report).then(|| KaniWitnessMember {
                        member: entry.member,
                        source: source.clone(),
                    })
                })
                .collect()
        }
        _ => Vec::new(),
    };
    let (proofs, observations, witnesses) = if budget.poll().is_ok() {
        (proofs, observations, witnesses)
    } else {
        (Vec::new(), Vec::new(), Vec::new())
    };
    Ok(KaniLaunchResult {
        launch,
        memory_bytes,
        report,
        observations,
        witnesses,
        proofs,
    })
}

fn failed_member(member: &KaniMemberReport) -> bool {
    !member.timed_out
        && member.report.status == KaniHarnessStatus::Failure
        && member
            .report
            .checks
            .iter()
            .any(|check| check.status == KaniCheckStatus::Failure)
}

fn whole_invocation(members: &[LinkedMemberLaunch<'_>]) -> bool {
    let Some(first) = members.first() else {
        return false;
    };
    first.member_count == members.len()
        && members.iter().enumerate().all(|(position, member)| {
            member.position == position && std::sync::Arc::ptr_eq(&member.identity, &first.identity)
        })
}

fn bind_emission<'a>(
    library: &str,
    member: LinkedMemberLaunch<'a>,
) -> Option<KaniLaunchMember<'a>> {
    let unique = |source: &str| {
        let mut matches = library.match_indices(source);
        matches.next().is_some() && matches.next().is_none()
    };
    let mut emitted = library.match_indices(member.source);
    let (start, _) = emitted.next()?;
    if emitted.next().is_some()
        || !member
            .contracts
            .iter()
            .all(|contract| str::from_utf8(contract.bytes).is_ok_and(unique))
    {
        return None;
    }
    let properties = member.kani.as_ref()?;
    let offset = u32::try_from(
        library[..start]
            .bytes()
            .filter(|byte| *byte == b'\n')
            .count(),
    )
    .ok()?;
    let sites = properties
        .sites()
        .iter()
        .map(|&(line, role)| Some((offset.checked_add(line)?, role)))
        .collect::<Option<_>>()?;
    Some(KaniLaunchMember {
        selector: properties.selector().to_owned(),
        member,
        sites,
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
    certify_members(&expected, &ordered, budget)
}

fn certify_members(
    expected: &[KaniLaunchMember<'_>],
    ordered: &[KaniMemberReport],
    budget: &ProofBudget,
) -> Option<Vec<LinkedMemberReport>> {
    if expected.len() != ordered.len() {
        return None;
    }
    expected
        .iter()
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
            entry.member.complete_kani(&properties).ok()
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
            let cover = role.is_cover();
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
