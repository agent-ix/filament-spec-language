// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-345 (TC-868) over the real layering corpus, generated at run time by
//! `fsl_qualification::refinement::layering::generate_corpus`: every unit is compiled by
//! the running build through the FR-278 composition. Compile outcomes are
//! substituted only through `compare`'s compile seam and witness
//! dispositions only through a test negotiation function, both defined here.

use std::collections::BTreeSet;
use std::fs;
use std::io::Write;
use std::path::{Path, PathBuf};
use std::process::{Command, Output};

use filament_checked::model::capability::Capability;
use filament_checked::model::state_clause::CheckedStateClause;
use fsl_foundation::bound::DomainKind;
use fsl_foundation::BackendId;
use fsl_qualification::refinement::compare::CaseResult;
use fsl_qualification::refinement::layering::{
    compare, compile_unit, generate_corpus, Compilation, EntryResult, RegistrySnapshot,
    RegistrySnapshotBuilder, UnitInput, CONFIG_VERSION_MODEL,
};
use fsl_qualification::refinement::report::Verdict;
use fsl_replay::spine::RefinementClass;
use fsl_route::routing::RouteDisposition;
use fsl_route::{BackendDescriptor, Candidate, Mode, ProviderOrigin};
use fsl_semantics::value::{HeaderLayer, WitnessKind, WitnessRequest};
use ix_trace_rs::trace;

fn repository() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR"))
        .parent()
        .expect("the xtask manifest has a workspace root")
        .to_path_buf()
}

/// The real corpus as `make refinement-layering` generates it.
fn real_corpus() -> tempfile::TempDir {
    let out = tempfile::tempdir().expect("a temporary directory");
    generate_corpus(CONFIG_VERSION_MODEL, out.path()).expect("the corpus generates");
    out
}

/// A backend named `name` advertising `capabilities` in `bounded` mode.
fn backend(name: &str, capabilities: &[Capability]) -> BackendDescriptor {
    BackendDescriptor::new(
        Candidate::new(BackendId::new(name)),
        ProviderOrigin::Linked,
        fsl_route::ProviderParty::FirstParty,
        capabilities
            .iter()
            .map(|capability| (*capability, Mode::Bounded)),
        Some(BTreeSet::from([DomainKind::Collection])),
        None,
    )
    .expect("a well-formed test backend")
}

fn registry(backends: &[BackendDescriptor]) -> RegistrySnapshot {
    let mut builder = RegistrySnapshotBuilder::new();
    for descriptor in backends {
        builder
            .register(descriptor.clone())
            .expect("the test backend registers");
    }
    builder.build()
}

const BOTH: &[Capability] = &[Capability::OperationContract, Capability::ValueValidity];

/// The unit's identity label's entry directory and side, such as
/// `e1-refused/child`.
fn unit_name(input: &UnitInput) -> String {
    let identity = &input.identity.identity;
    let mut parts = identity.rsplit('/');
    let side = parts.next().unwrap_or_default();
    let entry = parts.next().unwrap_or_default();
    format!("{entry}/{side}")
}

/// The case results by the parent unit's entry directory.
fn cases(results: &[EntryResult]) -> Vec<(String, CaseResult)> {
    let mut cases: Vec<_> = results
        .iter()
        .filter_map(|result| match result {
            EntryResult::Case { name, result, .. } => {
                let identity = name.parent.identity();
                let entry = identity.rsplit('/').nth(1).unwrap_or_default().to_owned();
                Some((entry, *result))
            }
            _ => None,
        })
        .collect();
    cases.sort_by(|left, right| left.0.cmp(&right.0));
    cases
}

fn edges(results: &[EntryResult]) -> Vec<(String, CaseResult)> {
    results
        .iter()
        .filter_map(|result| match result {
            EntryResult::Edge { edge, result, .. } => Some((edge.clone(), *result)),
            _ => None,
        })
        .collect()
}

fn layer<'r>(results: &'r [EntryResult], identity: &str) -> &'r EntryResult {
    results
        .iter()
        .find(|result| matches!(result, EntryResult::Layer { layer, .. } if layer == identity))
        .unwrap_or_else(|| panic!("a layer result for {identity}"))
}

fn tool_failures(results: &[EntryResult]) -> Vec<String> {
    results
        .iter()
        .filter_map(|result| match result {
            EntryResult::ToolFailure { entry, .. } => Some(entry.clone()),
            _ => None,
        })
        .collect()
}

/// Every case of the real corpus as the running build compiles it: each
/// edge's both-refuse case holds and its distinguishing-form case is not
/// applicable.
fn expected_cases() -> Vec<(String, CaseResult)> {
    (1..=6)
        .flat_map(|edge| {
            [
                (format!("e{edge}-form"), CaseResult::NotApplicable),
                (format!("e{edge}-refused"), CaseResult::Holds),
            ]
        })
        .collect()
}

const ALL_EDGES: [&str; 6] = ["E1", "E2", "E3", "E4", "E5", "E6"];

/// The six layers, each of whose witness units the running build admits:
/// the temporal witness's reset, guard and time invariant are written by S4
/// (FR-230), and its request is `operation-contract`/`bounded`
/// (FR-345-AC-6).
const LAYERS: [HeaderLayer; 6] = HeaderLayer::ALL;

/// FR-345-AC-10: a subprocess with libtest capture disabled proves both direct
/// comparison calls leave stdout and stderr empty.
#[trace("TC-868", "FR-345-AC-10")]
#[test]
fn production_comparison_matches_cli_and_negotiates_each_witness() {
    let corpus = real_corpus();

    let probe = run_capture_child("probe", corpus.path());
    assert!(probe.status.success(), "capture probe failed: {:?}", probe);
    assert_eq!(
        stream_region(&probe.stdout, "probe", "stdout"),
        b"probe stdout"
    );
    assert_eq!(
        stream_region(&probe.stderr, "probe", "stderr"),
        b"probe stderr"
    );

    let comparison = run_capture_child("compare", corpus.path());
    assert!(
        comparison.status.success(),
        "comparison subprocess failed:\nstdout: {}\nstderr: {}",
        String::from_utf8_lossy(&comparison.stdout),
        String::from_utf8_lossy(&comparison.stderr)
    );
    for label in ["no-negotiation", "negotiated"] {
        assert!(
            stream_region(&comparison.stdout, label, "stdout").is_empty(),
            "direct compare wrote to stdout for {label}"
        );
        assert!(
            stream_region(&comparison.stderr, label, "stderr").is_empty(),
            "direct compare wrote to stderr for {label}"
        );
    }
}

/// A subprocess target used to observe writes that libtest normally captures.
#[test]
fn compare_capture_child() {
    match std::env::var("FSL_518_CAPTURE_MODE").as_deref() {
        Ok("probe") => mark_streams("probe", || {
            print!("probe stdout");
            eprint!("probe stderr");
        }),
        Ok("compare") => {
            let corpus = PathBuf::from(
                std::env::var_os("FSL_518_CAPTURE_CORPUS")
                    .expect("the parent supplies the generated corpus path"),
            );
            assert_ac10_behavior(&corpus);
        }
        Ok(mode) => panic!("unknown capture mode {mode}"),
        Err(_) => {}
    }
}

fn run_capture_child(mode: &str, corpus: &Path) -> Output {
    Command::new(std::env::current_exe().expect("the test binary path is available"))
        .args(["--exact", "compare_capture_child", "--nocapture"])
        .env("FSL_518_CAPTURE_MODE", mode)
        .env("FSL_518_CAPTURE_CORPUS", corpus)
        .output()
        .expect("the capture child starts")
}

fn stream_region<'a>(output: &'a [u8], label: &str, stream: &str) -> &'a [u8] {
    let begin = format!("FSL-CAPTURE-BEGIN:{stream}:{label}\n");
    let end = format!("FSL-CAPTURE-END:{stream}:{label}\n");
    let start = output
        .windows(begin.len())
        .position(|window| window == begin.as_bytes())
        .unwrap_or_else(|| panic!("missing capture marker {begin:?} in {output:?}"))
        + begin.len();
    let finish = output[start..]
        .windows(end.len())
        .position(|window| window == end.as_bytes())
        .unwrap_or_else(|| panic!("missing capture marker {end:?} in {output:?}"))
        + start;
    &output[start..finish]
}

fn mark_streams<T>(label: &str, call: impl FnOnce() -> T) -> T {
    println!("FSL-CAPTURE-BEGIN:stdout:{label}");
    eprintln!("FSL-CAPTURE-BEGIN:stderr:{label}");
    std::io::stdout().flush().expect("stdout marker flushes");
    std::io::stderr().flush().expect("stderr marker flushes");
    let result = call();
    std::io::stdout().flush().expect("stdout call flushes");
    std::io::stderr().flush().expect("stderr call flushes");
    println!("FSL-CAPTURE-END:stdout:{label}");
    eprintln!("FSL-CAPTURE-END:stderr:{label}");
    std::io::stdout()
        .flush()
        .expect("stdout end marker flushes");
    std::io::stderr()
        .flush()
        .expect("stderr end marker flushes");
    result
}

fn assert_ac10_behavior(corpus: &Path) {
    let registry = RegistrySnapshot::production().expect("FSL's production registry builds");
    let candidates = |kind| match registry.candidates(kind) {
        fsl_route::CandidateOutcome::Candidates(candidates) => candidates,
        fsl_route::CandidateOutcome::UnknownBackend(backend) => {
            panic!("production candidate lookup for {backend:?} is named")
        }
    };

    let cli = Command::new(env!("CARGO_BIN_EXE_xtask"))
        .args(["refinement", "layering"])
        .arg(corpus)
        .output()
        .expect("the no-negotiation CLI runs");
    assert_eq!(cli.status.code(), Some(21), "the CLI reports unsupported");
    assert!(
        cli.stderr.is_empty(),
        "the CLI writes no diagnostic: {:?}",
        cli.stderr
    );
    let cli_report = String::from_utf8(cli.stdout).expect("CLI report is UTF-8");

    let no_negotiation = mark_streams("no-negotiation", || {
        compare(corpus, compile_unit, &registry, None)
    });
    assert_eq!(no_negotiation.verdict, Verdict::Unsupported);
    assert_eq!(no_negotiation.exit, 21);
    assert_eq!(
        no_negotiation.to_json().expect("report serializes"),
        cli_report,
        "the no-negotiation core report is byte-equal to the CLI report"
    );
    assert_eq!(cases(&no_negotiation.results), expected_cases());
    for each_layer in LAYERS {
        let EntryResult::Layer {
            result, witnesses, ..
        } = layer(&no_negotiation.results, each_layer.identity())
        else {
            unreachable!("layer lookup returns a layer")
        };
        assert_eq!(
            *result,
            CaseResult::UnresolvedUnsupported,
            "{}",
            each_layer.identity()
        );
        assert_eq!(
            witnesses.len(),
            1,
            "{} has one witness",
            each_layer.identity()
        );
        assert_eq!(witnesses[0].result, CaseResult::UnresolvedUnsupported);
        assert_eq!(witnesses[0].reason.as_deref(), Some("not-negotiated"));
        assert!(!witnesses[0].candidates.is_empty());
        assert!(witnesses[0]
            .candidates
            .iter()
            .all(|candidate| candidate.disposition == "not-negotiated"));
    }

    let mut requests = Vec::new();
    let negotiated = {
        let mut negotiate =
            |request: WitnessRequest, candidate: &Candidate, _: &CheckedStateClause| {
                requests.push((request.kind, candidate.id().as_str().to_owned()));
                RouteDisposition::Supported(candidate.clone())
            };
        mark_streams("negotiated", || {
            compare(corpus, compile_unit, &registry, Some(&mut negotiate))
        })
    };
    assert_eq!(negotiated.verdict, Verdict::Success);
    assert_eq!(negotiated.exit, 0);
    let non_layer_results = |results: &[EntryResult]| {
        results
            .iter()
            .filter(|result| !matches!(result, EntryResult::Layer { .. }))
            .cloned()
            .collect::<Vec<_>>()
    };
    assert_eq!(
        non_layer_results(&negotiated.results),
        non_layer_results(&no_negotiation.results),
        "case and edge results are unchanged by negotiation"
    );
    assert_eq!(
        edges(&negotiated.results),
        ALL_EDGES.map(|edge| (edge.to_owned(), CaseResult::Holds))
    );
    for each_layer in LAYERS {
        let EntryResult::Layer {
            result: negotiated_result,
            witnesses: negotiated_witnesses,
            ..
        } = layer(&negotiated.results, each_layer.identity())
        else {
            unreachable!("layer lookup returns a layer")
        };
        let EntryResult::Layer {
            result: no_negotiation_result,
            witnesses: no_negotiation_witnesses,
            ..
        } = layer(&no_negotiation.results, each_layer.identity())
        else {
            unreachable!("layer lookup returns a layer")
        };
        assert_eq!(
            *negotiated_result,
            CaseResult::Holds,
            "{}",
            each_layer.identity()
        );
        assert_eq!(*no_negotiation_result, CaseResult::UnresolvedUnsupported);
        assert_eq!(
            negotiated_witnesses.len(),
            1,
            "{} has one witness",
            each_layer.identity()
        );
        let negotiated_witness = &negotiated_witnesses[0];
        let no_negotiation_witness = &no_negotiation_witnesses[0];
        assert_eq!(negotiated_witness.result, CaseResult::Holds);
        assert_eq!(negotiated_witness.class, no_negotiation_witness.class);
        assert_eq!(negotiated_witness.codes, no_negotiation_witness.codes);
        assert_eq!(negotiated_witness.reason, None);
        assert_eq!(
            negotiated_witness
                .candidates
                .iter()
                .map(|candidate| candidate.backend.as_str())
                .collect::<Vec<_>>(),
            no_negotiation_witness
                .candidates
                .iter()
                .map(|candidate| candidate.backend.as_str())
                .collect::<Vec<_>>()
        );
        assert!(negotiated_witness
            .candidates
            .iter()
            .all(|candidate| candidate.disposition == "supported"));
    }

    let mut expected_requests = Vec::new();
    for each_layer in LAYERS {
        let request = each_layer.witness_request();
        let kind = match request.kind {
            WitnessKind::OperationContract => Capability::OperationContract,
            WitnessKind::ValueValidity => Capability::ValueValidity,
        };
        expected_requests.extend(
            candidates(kind)
                .candidates()
                .iter()
                .map(|candidate| (request.kind, candidate.id().as_str().to_owned())),
        );
    }
    assert_eq!(requests.len(), expected_requests.len());
    let order = |request: &(WitnessKind, String)| (format!("{:?}", request.0), request.1.clone());
    requests.sort_by_key(order);
    expected_requests.sort_by_key(order);
    assert_eq!(
        requests, expected_requests,
        "one request per candidate per layer"
    );
}

/// FR-345-AC-4 and AC-7 over the real corpus, with no negotiation function:
/// on each of E1 to E6 the both-refuse case holds reporting both sides'
/// typed refusals, the distinguishing-form case is not applicable, and the
/// edge holds with the parent prohibiting the form by
/// `unsupported_construct` and the child admitting it. Each layer's
/// witness unit compiles `admitted`.
#[trace("TC-868", "FR-345-AC-4", "FR-345-AC-7", "FSpec-FR-453-AC-6")]
#[test]
fn the_generated_corpus_compares_every_edge() {
    let corpus = real_corpus();
    let report = compare(
        corpus.path(),
        compile_unit,
        &registry(&[backend("backend-a", BOTH)]),
        None,
    );
    assert_eq!(cases(&report.results), expected_cases());
    for result in &report.results {
        if let EntryResult::Case {
            name,
            parent,
            child,
            result: CaseResult::Holds,
        } = result
        {
            for side in [parent, child] {
                assert_eq!(side.class, "refused", "{name:?}");
                assert!(!side.codes.is_empty(), "{name:?} reports its codes");
            }
        }
    }
    assert_eq!(
        edges(&report.results),
        ALL_EDGES.map(|edge| (edge.to_owned(), CaseResult::Holds))
    );
    for result in &report.results {
        if let EntryResult::Edge { comparisons, .. } = result {
            let [comparison] = &comparisons[..] else {
                panic!("one distinguishing entry per edge");
            };
            assert_eq!(comparison.parent.class, "prohibited");
            assert!(comparison
                .parent
                .codes
                .iter()
                .all(|code| code.code == "unsupported_construct"));
            assert_eq!(comparison.child.class, "admitted");
        }
    }
    for each in LAYERS {
        let EntryResult::Layer {
            witnesses, result, ..
        } = layer(&report.results, each.identity())
        else {
            unreachable!("layer() finds layer results");
        };
        let [witness] = &witnesses[..] else {
            panic!("one witness for {}", each.identity());
        };
        assert_eq!(witness.class, "admitted", "{}", each.identity());
        assert_eq!(witness.reason.as_deref(), Some("not-negotiated"));
        assert_eq!(*result, CaseResult::UnresolvedUnsupported);
    }
    assert!(tool_failures(&report.results).is_empty());
}

/// FR-345-AC-4 (TC-868 step 3): with a test negotiation function settling
/// every request `supported`, a compile wrapper that admits the child of
/// each edge's both-refuse case gives exactly six regressions, one per edge,
/// each naming its case's two sources, its edge's layers and the parent's
/// codes; the verdict is violation, exit 10.
#[trace("TC-868", "FR-345-AC-4", "FSpec-FR-453-AC-1")]
#[test]
fn a_seeded_regression_on_each_edge_fails_naming_its_case() {
    let corpus = real_corpus();
    let mut supporting_all = |_: WitnessRequest, candidate: &Candidate, _: &CheckedStateClause| {
        RouteDisposition::Supported(candidate.clone())
    };
    let wrapper = |input: &UnitInput| {
        let name = unit_name(input);
        if name.ends_with("-refused/child") {
            Compilation::classified(RefinementClass::Admitted, Vec::new())
        } else {
            compile_unit(input)
        }
    };
    let report = compare(
        corpus.path(),
        wrapper,
        &registry(&[backend("backend-a", BOTH)]),
        Some(&mut supporting_all),
    );
    let rendered = report.to_json().expect("the regression report renders");
    assert_eq!(report.exit, 10, "a seeded regression exits non-zero");
    assert!(matches!(
        xtask::refinement::layering_check::expected_run(Some(10), rendered.as_bytes()),
        Err(xtask::refinement::layering_check::Mismatch::Exit { found: Some(10) })
    ));
    let regressions: Vec<_> = report
        .results
        .iter()
        .filter_map(|result| match result {
            EntryResult::Case {
                name,
                parent,
                result: CaseResult::Regression,
                ..
            } => Some((name, parent)),
            _ => None,
        })
        .collect();
    assert_eq!(regressions.len(), 6);
    let mut layers = BTreeSet::new();
    for (name, parent) in regressions {
        assert!(name.parent.identity().ends_with("-refused/parent"));
        assert!(name.child.identity().ends_with("-refused/child"));
        assert_eq!(parent.class, "refused");
        assert!(!parent.codes.is_empty());
        assert!(HeaderLayer::from_identity(&name.parent_layer).is_some());
        assert!(HeaderLayer::from_identity(&name.child_layer).is_some());
        assert!(rendered.contains(&name.parent_layer));
        assert!(rendered.contains(&name.child_layer));
        layers.insert((name.parent_layer.clone(), name.child_layer.clone()));
    }
    assert_eq!(layers.len(), 6, "one regression per edge");
    assert_eq!(report.verdict, Verdict::Violation);
    assert_eq!(report.exit, 10);
}

/// FR-345-AC-7: with every request settled `supported`, a wrapper admitting
/// E1's distinguishing unit on the parent side gives a regression naming E1; verdict violation, exit 10.
#[trace("TC-868", "FR-345-AC-7")]
#[test]
fn a_parent_admitting_its_distinguishing_unit_is_a_regression_naming_the_edge() {
    let corpus = real_corpus();
    let mut supporting_all = |_: WitnessRequest, candidate: &Candidate, _: &CheckedStateClause| {
        RouteDisposition::Supported(candidate.clone())
    };
    let wrapper = |input: &UnitInput| {
        if unit_name(input) == "e1-distinguishing/parent" {
            Compilation::classified(RefinementClass::Admitted, Vec::new())
        } else {
            compile_unit(input)
        }
    };
    let report = compare(
        corpus.path(),
        wrapper,
        &registry(&[backend("backend-a", BOTH)]),
        Some(&mut supporting_all),
    );
    let mut expected = ALL_EDGES.map(|edge| (edge.to_owned(), CaseResult::Holds));
    expected[0].1 = CaseResult::Regression;
    assert_eq!(edges(&report.results), expected);
    assert_eq!(report.exit, 10);
}

/// One request the test negotiation function received.
type Request = (WitnessKind, String);

/// FR-345-AC-6 for the six layers: with a test negotiation
/// function, each layer's witness item is requested once per candidate by
/// backend name with the layer's `witness_request` kind; with one candidate
/// supporting and one not, the layer holds; with both refusing, the layer is
/// a regression naming both backends' dispositions; with a registry whose
/// one backend advertises only `value-validity`, every `operation-contract`
/// layer is a regression over the empty candidate set while complete value
/// holds.
#[trace("TC-868", "FR-345-AC-6", "FSpec-FR-453-AC-5")]
#[test]
fn negotiated_witnesses_settle_per_candidate() {
    let corpus = real_corpus();
    let run = |backends: &[BackendDescriptor], supporting: &[&str]| {
        let mut requests: Vec<Request> = Vec::new();
        let mut negotiate =
            |request: WitnessRequest, candidate: &Candidate, _: &CheckedStateClause| {
                requests.push((request.kind, candidate.id().as_str().to_owned()));
                if supporting.contains(&candidate.id().as_str()) {
                    RouteDisposition::Supported(candidate.clone())
                } else {
                    RouteDisposition::Unsupported
                }
            };
        let report = compare(
            corpus.path(),
            compile_unit,
            &registry(backends),
            Some(&mut negotiate),
        );
        (report, requests)
    };
    let result_of = |results: &[EntryResult], each: HeaderLayer| {
        let EntryResult::Layer {
            witnesses, result, ..
        } = layer(results, each.identity())
        else {
            unreachable!("layer() finds layer results");
        };
        let candidates: Vec<(String, &str)> = witnesses[0]
            .candidates
            .iter()
            .map(|candidate| (candidate.backend.clone(), candidate.disposition))
            .collect();
        (*result, candidates)
    };

    let two = [backend("backend-a", BOTH), backend("backend-b", BOTH)];
    let (report, requests) = run(&two, &["backend-a"]);
    for each in LAYERS {
        assert_eq!(
            result_of(&report.results, each),
            (
                CaseResult::Holds,
                vec![
                    ("backend-a".to_owned(), "supported"),
                    ("backend-b".to_owned(), "unsupported")
                ]
            ),
            "{}",
            each.identity()
        );
    }
    let mut expected: Vec<Request> = LAYERS
        .iter()
        .flat_map(|each| {
            let kind = if *each == HeaderLayer::ValueComplete {
                WitnessKind::ValueValidity
            } else {
                WitnessKind::OperationContract
            };
            ["backend-a", "backend-b"].map(|name| (kind, name.to_owned()))
        })
        .collect();
    expected.sort_by(|left, right| format!("{left:?}").cmp(&format!("{right:?}")));
    let mut requests = requests;
    requests.sort_by(|left, right| format!("{left:?}").cmp(&format!("{right:?}")));
    assert_eq!(requests, expected, "once per candidate per layer");

    let (report, _) = run(&two, &[]);
    for each in LAYERS {
        assert_eq!(
            result_of(&report.results, each),
            (
                CaseResult::Regression,
                vec![
                    ("backend-a".to_owned(), "unsupported"),
                    ("backend-b".to_owned(), "unsupported")
                ]
            )
        );
    }
    assert_eq!(report.exit, 10);

    let value_only = [backend("backend-v", &[Capability::ValueValidity])];
    let (report, _) = run(&value_only, &["backend-v"]);
    for each in LAYERS {
        let EntryResult::Layer {
            witnesses, result, ..
        } = layer(&report.results, each.identity())
        else {
            unreachable!("layer() finds layer results");
        };
        if each == HeaderLayer::ValueComplete {
            assert_eq!(*result, CaseResult::Holds);
        } else {
            assert_eq!(*result, CaseResult::Regression, "{}", each.identity());
            assert_eq!(witnesses[0].reason.as_deref(), Some("empty candidate set"));
        }
    }
}

/// Remove the entry directories `names` from `corpus`.
fn without(corpus: &Path, names: &[&str]) {
    for name in names {
        fs::remove_dir_all(corpus.join(name)).expect("the entry exists");
    }
}

/// FR-345-AC-11, its E6 entries: E6's both-refuse case holds; its
/// distinguishing unit, a state model writing `time M dense unit ms;`, is
/// prohibited by `filament.model.complete/v1` with
/// `unsupported_construct`/`declaration-form` and admitted under
/// `filament.temporal.complete/v1`; and a corpus without E6's
/// `distinguishing` entry and the temporal `witness` entry gives exactly one
/// tool-failure result for each, verdict tool failure, exit 30.
#[trace("TC-868", "FR-345-AC-11", "FSpec-FR-453-AC-7", "FSpec-FR-453-AC-1")]
#[test]
fn the_temporal_edge_holds_and_its_missing_entries_are_named() {
    let corpus = real_corpus();
    let report = compare(
        corpus.path(),
        compile_unit,
        &registry(&[backend("backend-a", BOTH)]),
        None,
    );
    let cases = cases(&report.results);
    assert!(cases.contains(&("e6-refused".to_owned(), CaseResult::Holds)));
    let e6 = report
        .results
        .iter()
        .find_map(|result| match result {
            EntryResult::Edge {
                edge,
                parent_layer,
                comparisons,
                result,
                ..
            } if edge == "E6" => Some((parent_layer, comparisons, result)),
            _ => None,
        })
        .expect("an E6 edge result");
    assert_eq!(e6.0, "filament.model.complete/v1");
    assert_eq!(*e6.2, CaseResult::Holds);
    let parent = &e6.1[0].parent;
    assert_eq!(parent.class, "prohibited");
    assert!(
        parent
            .codes
            .iter()
            .all(|code| code.code == "unsupported_construct"
                && code.cause == Some("declaration-form"))
    );
    assert_eq!(e6.1[0].child.class, "admitted");

    without(
        corpus.path(),
        &["e6-distinguishing", "witness-temporal-complete"],
    );
    let report = compare(
        corpus.path(),
        compile_unit,
        &registry(&[backend("backend-a", BOTH)]),
        None,
    );
    assert_eq!(
        tool_failures(&report.results),
        ["E6/distinguishing", "filament.temporal.complete/v1/witness"]
    );
    assert_eq!(report.verdict, Verdict::ToolFailure);
    assert_eq!(report.exit, 30);
}

/// The `model M = ...;` statement of every unit in `corpus` that selects
/// the config-version model, and how many entries the corpus holds.
fn config_model_statements(corpus: &Path) -> (BTreeSet<String>, usize) {
    model_statements(corpus, "example/config-version")
}

fn model_statements(corpus: &Path, identity: &str) -> (BTreeSet<String>, usize) {
    let prefix = format!("model M = \"{identity}\"");
    let mut statements = BTreeSet::new();
    let mut entries = 0;
    for entry in fs::read_dir(corpus).expect("the corpus directory") {
        let entry = entry.expect("an entry").path();
        entries += 1;
        for file in fs::read_dir(&entry).expect("the entry directory") {
            let file = file.expect("a file").path();
            if file.extension().and_then(|extension| extension.to_str()) != Some("native") {
                continue;
            }
            let text = fs::read_to_string(&file).expect("a unit");
            statements.extend(
                text.lines()
                    .filter(|line| line.starts_with(&prefix))
                    .map(str::to_owned),
            );
        }
    }
    (statements, entries)
}

/// The `model.semantic-ir.json` copies of a generated corpus, each with the
/// package `version` it states, for the untimed model only.
fn model_versions(corpus: &Path) -> BTreeSet<String> {
    let mut versions = BTreeSet::new();
    for entry in fs::read_dir(corpus).expect("the corpus directory") {
        let entry = entry.expect("an entry").path();
        let file = entry.join("model.semantic-ir.json");
        let Ok(text) = fs::read_to_string(&file) else {
            continue;
        };
        let value: serde_json::Value = serde_json::from_str(&text).expect("a model document");
        if value["package"]["identity"] == "example/config-version" {
            versions.insert(
                value["package"]["version"]
                    .as_str()
                    .expect("a package version")
                    .to_owned(),
            );
        }
    }
    versions
}

/// FR-345-AC-14: from the bytes of the config-version model alone the
/// generator writes the whole corpus (24 entries), every unit over that model
/// naming its package identity; after the model file's package version is
/// edited, `xtask refinement generate-layering` over the edited file gives
/// entries that carry the edited version; bytes that are no model generate
/// nothing. The committed constant is the model file's bytes.
#[trace("TC-868", "FR-345-AC-14")]
#[test]
fn the_corpus_is_generated_from_the_model_bytes_alone() {
    let model = "examples/config-version/model.semantic-ir.json";
    let original = fs::read(repository().join(model)).unwrap();
    assert_eq!(CONFIG_VERSION_MODEL, original.as_slice());

    let out = tempfile::tempdir().unwrap();
    generate_corpus(&original, out.path()).unwrap();
    assert_eq!(
        model_statements(out.path(), "example/config-version"),
        (
            BTreeSet::from(["model M = \"example/config-version\";".to_owned()]),
            24
        )
    );
    assert_eq!(
        model_versions(out.path()),
        BTreeSet::from(["1.0.0".to_owned()])
    );

    // A root holding only the edited model file: nothing else is read.
    let root = tempfile::tempdir().unwrap();
    fs::create_dir_all(root.path().join("examples/config-version")).unwrap();
    let mut edited: serde_json::Value = serde_json::from_slice(&original).unwrap();
    edited["package"]["version"] = serde_json::json!("2.0.0");
    fs::write(root.path().join(model), edited.to_string()).unwrap();
    let regenerated = tempfile::tempdir().unwrap();
    let outcome = xtask::refinement::run(
        root.path(),
        &[
            "generate-layering".into(),
            regenerated.path().as_os_str().to_owned(),
        ],
    )
    .expect("the edited model regenerates through the developer CLI");
    assert_eq!(outcome.code, 0);
    assert_eq!(
        model_statements(regenerated.path(), "example/config-version").1,
        24
    );
    assert_eq!(
        model_versions(regenerated.path()),
        BTreeSet::from(["2.0.0".to_owned()])
    );

    let refused = tempfile::tempdir().unwrap();
    assert!(generate_corpus(b"not json", refused.path()).is_err());
}
/// The probe `Probe::<T, Target>::CONVERTS` is `true` exactly when
/// `T: Into<Target>`.
struct Probe<T, Target>(std::marker::PhantomData<(T, Target)>);

trait NoConversion {
    const CONVERTS: bool = false;
}

impl<T, Target> NoConversion for Probe<T, Target> {}

impl<T: Into<Target>, Target> Probe<T, Target> {
    const CONVERTS: bool = true;
}

/// FR-344-AC-8, FR-1069-AC-1: a layering run's report holds the closed member
/// `scope` `listed-cases` after `exit`, names no proof, and converts into no
/// terminal record, terminal value or outcome document.
#[trace("TC-866", "FR-344-AC-8", "FR-1069-AC-1")]
#[test]
fn a_layering_report_ends_with_its_scope_and_is_no_claim() {
    let corpus = real_corpus();
    let report = compare(
        corpus.path(),
        compile_unit,
        &registry(&[backend("backend-a", BOTH)]),
        None,
    );
    let text = report.to_json().expect("the report serializes");
    let exit = text.find("\"exit\"").expect("the report names its exit");
    let scope = text
        .find("\"scope\": \"listed-cases\"")
        .expect("the report names its scope");
    assert!(exit < scope, "scope follows exit: {text}");
    assert!(
        text.trim_end().ends_with("\"scope\": \"listed-cases\"\n}"),
        "{text}"
    );
    assert!(!text.contains("proved"), "{text}");
    type Layering = fsl_qualification::refinement::layering::Report;
    assert!(!<Probe<Layering, fsl_replay::TerminalRecord>>::CONVERTS);
    assert!(!<Probe<Layering, fsl_replay::TerminalValue>>::CONVERTS);
    assert!(!<Probe<Layering, fsl_replay::OutcomeDocument>>::CONVERTS);
}
