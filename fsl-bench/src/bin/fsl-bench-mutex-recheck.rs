// SPDX-License-Identifier: AGPL-3.0-or-later
//! Finite mutex certificates and a separate parameterized TLAPS ownership proof.

use fsl_analyze::model_check::{check_model, ModelCheckRequest};
use fsl_bench::{
    certificate_check,
    field_fixture::{fixture, Family, Variant},
    route,
    rss::peak_rss_kib,
    world::{World, AMPLE},
};
use fsl_cst::ParserContext;
use fsl_replay::{
    check_closure, checked_subject, CertificateRequest, CertificateRule, CheckItem,
    ClosureCertificate, IncompleteCause, InvariantClause, ModelCheckItem, ModelCheckLimits,
    ModelCheckOutcome, ProofCertificate, TemporalCertificateCheck,
};
use serde_json::{json, Value};
use std::{
    fs,
    io::Write,
    path::{Path, PathBuf},
    process::{Command, ExitCode},
    time::Instant,
};

const SIZES: [usize; 3] = [3, 5, 7];
const PAIRS: usize = 5;
const WALL_SECONDS: u64 = 600;
const MODE: &str = "--finite-child";
const MUTATIONS: &str = "--known-mutations";
const PRODUCT_FIXTURE: &str = "--product-fixture";
const OWNERSHIP_CLAIM: &str = "OwnerAgreement";
const THEOREM: &str = include_str!("../../models/qsl-5084/MutexOwnership.tla");
const MISSING_OWNER_ASSIGNMENT: &str = "owner' = i";
const REFERENCE_ARGS: [&str; 5] = [
    "--threads",
    "1",
    "--nofp",
    "--cleanfp",
    "MutexOwnership.tla",
];

fn ownership_predicate(size: usize, receiver: &str) -> String {
    // pc[i] = "critical" corresponds to phase 2; native participants are
    // zero-indexed field names but their owner identities are one-indexed.
    (0..size)
        .map(|i| {
            format!(
                "({receiver}.participant{i} != 2 or {receiver}.owner = {})",
                i + 1
            )
        })
        .collect::<Vec<_>>()
        .join(" and ")
}

fn finite(size: usize) -> Result<Value, String> {
    let started = Instant::now();
    let mut model = fixture(Family::Mutex, size, Variant::Split);
    let ownership = ownership_predicate(size, "self");
    model.body.push_str(&format!(
        "invariant {OWNERSHIP_CLAIM} using v on M::System at current {{ {ownership} }}\n"
    ));
    let world = World::build_with_context(&model, &ParserContext::new())
        .map_err(|error| format!("mutex fixture: {error:?}"))?;
    let clause = world
        .package
        .checked()
        .state_clauses()
        .iter()
        .find(|clause| clause.name() == OWNERSHIP_CLAIM)
        .map(InvariantClause::of)
        .ok_or("missing checked OwnerAgreement")?;
    let limits = ModelCheckLimits {
        witness_samples: 0,
        ..ModelCheckLimits::default()
    };
    let prepared_s = started.elapsed().as_secs_f64();
    let producer_bounds = route::bounds(AMPLE);
    let mut producer_context = route::root(&producer_bounds);
    let production = Instant::now();
    let outcome = check_model(
        ModelCheckRequest {
            workers: 1,
            temporal_clock_selections: &[],
            subject: world.subject(),
            item: ModelCheckItem::Invariant { clause },
            max_depth: None,
            limits,
            fingerprint: None,
            spill_memory_ceiling_bytes: None,
            reductions: Default::default(),
            smt_encoding: Default::default(),
            smt_run: Default::default(),
        },
        &mut producer_context,
    )
    .map_err(|error| format!("closure producer: {error:?}"))?;
    let produce_s = production.elapsed().as_secs_f64();
    let ModelCheckOutcome::Holds {
        certificate: ProofCertificate::Closure(mut closure),
        stats,
    } = outcome
    else {
        let stop = match &outcome {
            ModelCheckOutcome::Stopped { stop, .. } => json!(stop.wire::<(), _>(|_| ())),
            ModelCheckOutcome::StoppedShared { stop, .. } => json!(stop.wire::<(), _>(|_| ())),
            _ => Value::Null,
        };
        return Ok(json!({
            "size": size, "status": "no_closure", "outcome": format!("{outcome:?}"),
            "proof_strength": "none", "prepare_s": prepared_s, "produce_s": produce_s,
            "peak_rss_kib": peak_rss_kib(), "stop": stop,
        }));
    };
    let request = CertificateRequest {
        subject: checked_subject(&world.simulation(), Vec::new())
            .ok_or("closure checker needs the admitted source package")?,
        package_provision: Ok(None),
        temporal_clock_selections: &[],
        item: CheckItem::Invariant {
            node: clause.node,
            claim: clause.claim,
        },
        smt_encoding: Default::default(),
    };
    let check = |certificate: &ClosureCertificate| {
        let bounds = route::bounds(AMPLE);
        let mut context = route::root(&bounds);
        let started = Instant::now();
        let verdict = check_closure(&request, certificate, &limits, &mut context);
        (verdict, started.elapsed().as_secs_f64())
    };
    let (checked, recheck_s) = check(&closure);
    let expected = Family::Mutex.expected_states(size);
    let expected_actions =
        3 * size as u64 * (1 << (size - 1)) + size as u64 * (size as u64 - 1) * (1 << (size - 2));
    let counted = stats.product_states == expected
        && closure.states.len() as u64 == expected
        && stats.product_edges == expected_actions + expected;
    if !matches!(checked, Ok(TemporalCertificateCheck::Accepted)) || !counted {
        let stop = match &checked {
            Ok(TemporalCertificateCheck::Stopped(IncompleteCause::Stopped { stop })) => {
                json!(stop.wire::<(), _>(|_| ()))
            }
            _ => Value::Null,
        };
        return Ok(json!({
            "size": size, "status": "genuine_certificate_or_count_failed",
            "checker": format!("{checked:?}"), "states": stats.product_states,
            "certificate_states": closure.states.len(), "edges": stats.product_edges,
            "expected_states": expected, "expected_edges": expected_actions + expected,
            "prepare_s": prepared_s, "produce_s": produce_s, "recheck_s": recheck_s,
            "proof_strength": "none", "peak_rss_kib": peak_rss_kib(), "stop": stop,
        }));
    }
    closure.states.pop().ok_or("genuine closure was empty")?;
    let (missing_state, _) = check(&closure);
    closure.states.clear();
    let (missing_initial, _) = check(&closure);
    let rejected_state = matches!(
        &missing_state,
        Ok(TemporalCertificateCheck::Rejected(rejection))
            if matches!(rejection.rule, CertificateRule::InitialMissing | CertificateRule::SuccessorMissing)
    );
    let rejected_initial = matches!(
        &missing_initial,
        Ok(TemporalCertificateCheck::Rejected(rejection))
            if rejection.rule == CertificateRule::InitialMissing
    );
    Ok(json!({
        "size": size, "status": if rejected_state && rejected_initial {
            "accepted_with_mutations_rejected"
        } else { "mutation_control_failed" },
        "proof_strength": "exact_reachable_ownership_for_fixed_size",
        "states": stats.product_states, "edges_with_noops": stats.product_edges,
        "actions": expected_actions, "workers": 1,
        "prepare_s": prepared_s, "produce_s": produce_s, "recheck_s": recheck_s,
        "removed_state": format!("{missing_state:?}"), "empty_closure": format!("{missing_initial:?}"),
        "peak_rss_kib": peak_rss_kib(),
    }))
}

fn limited() -> Command {
    let mut command = Command::new("/usr/bin/timeout");
    command.args(["--kill-after=5s", &format!("{WALL_SECONDS}s")]);
    command
}

fn finite_process(binary: &Path, size: usize) -> Value {
    let started = Instant::now();
    let result = limited()
        .arg(binary)
        .arg(MODE)
        .arg(size.to_string())
        .output();
    let outer_wall_s = started.elapsed().as_secs_f64();
    match result {
        Ok(output) if output.status.success() => {
            let mut row = serde_json::from_slice::<Value>(&output.stdout).unwrap_or_else(
                |error| json!({"size": size, "status": "bad_receipt", "error": error.to_string()}),
            );
            row["outside_wall_s"] = json!(outer_wall_s);
            row
        }
        Ok(output) => json!({
            "size": size, "status": if output.status.code() == Some(124) {
                "wall_time_stop"
            } else { "child_failed" },
            "wall_cap_s": WALL_SECONDS, "outside_wall_s": outer_wall_s,
            "exit": output.status.code(), "output": String::from_utf8_lossy(&output.stdout),
            "diagnostics": String::from_utf8_lossy(&output.stderr),
        }),
        Err(error) => json!({"size": size, "status": "launch_failed", "error": error.to_string()}),
    }
}

fn tlaps_reference(program: &Path, mutant: bool) -> Result<Value, String> {
    let directory = tempfile::tempdir().map_err(|error| error.to_string())?;
    let mut model = Family::Mutex.module_source().to_owned();
    if mutant {
        if model.matches(MISSING_OWNER_ASSIGNMENT).count() != 1 {
            return Err("Enter owner assignment is not unique in the healthy fixture".into());
        }
        model = model.replacen(MISSING_OWNER_ASSIGNMENT, "owner' = 0", 1);
    }
    fs::write(directory.path().join("Mutex.tla"), model).map_err(|error| error.to_string())?;
    fs::write(directory.path().join("MutexOwnership.tla"), THEOREM)
        .map_err(|error| error.to_string())?;
    let started = Instant::now();
    let rss = directory.path().join("rss.txt");
    let output = limited()
        .arg("/usr/bin/time")
        .args(["-f", "%M", "-o"])
        .arg(&rss)
        .arg(program)
        .args(REFERENCE_ARGS)
        .current_dir(directory.path())
        .env_clear()
        .env("PATH", "/usr/bin:/bin")
        .env("HOME", directory.path())
        .env("LC_ALL", "C")
        .output()
        .map_err(|error| format!("launch TLAPS: {error}"))?;
    let wall_s = started.elapsed().as_secs_f64();
    let stdout = String::from_utf8_lossy(&output.stdout);
    let stderr = String::from_utf8_lossy(&output.stderr);
    let peak_rss_kib = fs::read_to_string(rss)
        .ok()
        .and_then(|value| value.lines().last()?.parse::<u64>().ok());
    let transcript = format!("{stdout}\n{stderr}");
    let wanted_receipt = if mutant {
        "[ERROR]: 1/25 obligations failed."
    } else {
        "[INFO]: All 25 obligations proved."
    };
    let correct_module = transcript
        .lines()
        .collect::<Vec<_>>()
        .windows(2)
        .any(|lines| {
            lines[0].starts_with("File \"./MutexOwnership.tla\", line 1,")
                && lines[1] == wanted_receipt
        });
    let status = match (mutant, correct_module, output.status.code()) {
        (false, true, Some(0)) if !transcript.contains("[ERROR]") => "proved",
        (true, true, Some(3))
            if transcript.contains(
                "PROVE  \\A i \\in Participants : Inductive /\\ Enter(i) => Inductive'",
            ) =>
        {
            "rejected"
        }
        (_, _, Some(124)) => "wall_time_stop",
        _ => "failed_or_incomplete",
    };
    Ok(json!({
        "mutant": mutant, "status": status, "process_wall_s": wall_s, "wall_cap_s": WALL_SECONDS,
        "exit": output.status.code(), "stdout": stdout, "stderr": stderr, "workers": 1,
        "peak_rss_kib": peak_rss_kib,
        "arguments": REFERENCE_ARGS, "proof_strength": if status == "proved" {
            "parameterized_inductive_ownership_all_positive_sizes_and_trace_lengths"
        } else { "none" }
    }))
}

fn known_mutations() {
    for (name, bytes) in [
        ("removed_ring_state", [0, 1]),
        ("changed_zone_bound", [1, 1]),
        ("altered_target_probability", [2, 1]),
    ] {
        certificate_check::fuzz(&bytes);
        println!("{name}");
    }
}

fn pin(program: &Path) -> Result<(), String> {
    let root = program
        .parent()
        .and_then(Path::parent)
        .ok_or("expected tlapm under the pinned installation's bin directory")?;
    for (file, expected) in [
        (
            "bin/tlapm",
            "537f46dd857d5a3861705b388798a13cb62bc65115e6c1c5edba1568b5980a08",
        ),
        (
            "lib/tlaps/TLAPS.tla",
            "f5489e9dcb4d7b71e171ea567de2fba42cae984d068054ca0b133bd1dcd68a21",
        ),
        (
            "lib/tlaps/bin/z3",
            "4321b0c0db1574a1e90881d9e097f12b8753d0c3e78b21a0155c77005a631436",
        ),
        (
            "lib/tlaps/bin/ls4",
            "3fcc634f07acb16af836f596af1c6f3ae2f37a69832748210959b9e26a7e2775",
        ),
        (
            "lib/tlaps/bin/ptl_to_trp",
            "cc54862a2d87d03468851243590ae6f67ccb4481d7e30267d323cb6aeb426f2d",
        ),
    ] {
        let result = Command::new("/usr/bin/sha256sum")
            .arg(root.join(file))
            .output()
            .map_err(|error| error.to_string())?;
        if !result.status.success()
            || String::from_utf8_lossy(&result.stdout)
                .split_whitespace()
                .next()
                != Some(expected)
        {
            return Err(format!("TLAPS distribution identity mismatch for {file}"));
        }
    }
    Ok(())
}

fn median(rows: &[Value], arm: &str, metric: &str) -> Option<f64> {
    let mut values = rows
        .iter()
        .map(|row| row[arm][metric].as_f64())
        .collect::<Option<Vec<_>>>()?;
    values.sort_by(f64::total_cmp);
    values.get(values.len() / 2).copied()
}

fn matrix(program: &Path) -> Result<bool, String> {
    let binary = std::env::current_exe().map_err(|error| error.to_string())?;
    let program = program.canonicalize().map_err(|error| error.to_string())?;
    pin(&program)?;
    let mutant = tlaps_reference(&program, true)?;
    let mut sizes = Vec::with_capacity(SIZES.len());
    for size in SIZES {
        let mut pairs = Vec::with_capacity(PAIRS);
        for pair in 0..PAIRS {
            let (finite, tlaps, order) = if pair % 2 == 0 {
                let finite = finite_process(&binary, size);
                (
                    finite,
                    tlaps_reference(&program, false)?,
                    ["finite", "tlaps"],
                )
            } else {
                let tlaps = tlaps_reference(&program, false)?;
                (finite_process(&binary, size), tlaps, ["tlaps", "finite"])
            };
            pairs.push(json!({"pair": pair + 1, "order": order, "finite": finite, "tlaps": tlaps}));
        }
        let matched = pairs.iter().all(|pair| {
            pair["tlaps"]["status"] == "proved"
                && pair["finite"]["status"] == "accepted_with_mutations_rejected"
        });
        sizes.push(json!({
            "size": size, "pairs": pairs, "matched": matched,
            "median_checker_s": median(&pairs, "finite", "recheck_s"),
            "median_finite_process_s": median(&pairs, "finite", "outside_wall_s"),
            "median_tlaps_process_s": median(&pairs, "tlaps", "process_wall_s"),
        }));
    }
    let controls = limited()
        .arg(&binary)
        .arg(MUTATIONS)
        .output()
        .map_err(|error| error.to_string())?;
    let control_output = String::from_utf8_lossy(&controls.stdout);
    let parity = mutant["status"] == "rejected"
        && controls.status.success()
        && control_output.lines().eq([
            "removed_ring_state",
            "changed_zone_bound",
            "altered_target_probability",
        ])
        && sizes.iter().all(|row| row["matched"] == true);
    let ratio = parity
        .then(|| {
            let largest = sizes.last()?;
            Some(
                largest["median_checker_s"].as_f64()?
                    / largest["median_tlaps_process_s"].as_f64()?,
            )
        })
        .flatten();
    println!(
        "{}",
        json!({
        "format": "qsl5084-mutex-ownership/1", "sizes": sizes, "tlaps_version": "1.5.0",
            "tlaps_invalid_enter": mutant, "exact_parity_and_controls": parity,
            "known_certificate_mutations": {
                "completed": controls.status.success(), "output": control_output,
                "exit": controls.status.code(), "stderr": String::from_utf8_lossy(&controls.stderr),
            },
            "largest_finite_recheck_over_clean_tlaps_process_wall": ratio,
            "largest_recheck_target_met": ratio.map(|ratio| ratio <= 1.0),
            "scope": "finite checker-only wall and parameterized reference process wall are separate endpoints",
        })
    );
    Ok(parity)
}

fn write_product_fixture(family: &str, size: usize, directory: &Path) -> Result<bool, String> {
    let (model, claim) = match family {
        "mutex" if SIZES.contains(&size) => {
            let mut model = fixture(Family::Mutex, size, Variant::Split);
            let ownership = ownership_predicate(size, "self");
            model.body.push_str(&format!(
                "invariant {OWNERSHIP_CLAIM} using v on M::System at current {{ {ownership} }}\n"
            ));
            (model, OWNERSHIP_CLAIM)
        }
        "ring" if (2..=4).contains(&size) => (
            fsl_bench::mc::ring(
                size,
                4,
                false,
                "temporal Bounded using t0 over (c: M::Cell) clock \"model-steps\" on origin \
                 { always holds(c.v <= 3) }\n",
            ),
            "Bounded",
        ),
        _ => return Err("expected mutex size 3, 5, or 7, or ring size 2, 3, or 4".into()),
    };
    let source = |file: &str, role: &str, document: &str| {
        json!({
            "file": file,
            "authority": "bench",
            "identity": format!("qsl-5069-{family}-{size}-{role}"),
            "document": document,
            "formal_revision": 1,
        })
    };
    let request = |item| {
        json!({
            "format": "native-analyze/1",
            "request": {
                "engine_set": "linked",
                "program": {"source": source("program.fsl", "source", "ProofSubject")},
                "models": [{"format": "semantic-ir/2.0.0",
                    "source": source("model.json", "model", "ProofModel")}],
                "documents": [{"file": "start.json"}],
                "items": [item],
            }
        })
    };
    let ordinary = request(json!({"claim": claim}));
    let required = request(json!({"claim": claim, "backend": "en-1"}));
    let mut files = vec![
        ("program.fsl", model.unit().into_bytes()),
        ("model.json", model.document()),
        ("start.json", model.snapshot()),
        (
            "analyze.json",
            serde_json::to_vec_pretty(&ordinary).map_err(|error| error.to_string())?,
        ),
        (
            "analyze-en-1.json",
            serde_json::to_vec_pretty(&required).map_err(|error| error.to_string())?,
        ),
    ];
    if family == "mutex" {
        for (mode, file) in [
            ("emit", "closure-emit.json"),
            ("check", "closure-check.json"),
        ] {
            let request = json!({
                "format": "native-analyze-closure/1",
                "request": &required["request"],
                "closure": {
                    "mode": mode,
                    "artifact": {"file": "closure.json"},
                    "checker": "ordinary",
                },
            });
            files.push((
                file,
                serde_json::to_vec_pretty(&request).map_err(|error| error.to_string())?,
            ));
        }
    }
    fs::create_dir(directory).map_err(|error| format!("create {directory:?}: {error}"))?;
    for (name, bytes) in files {
        let path = directory.join(name);
        fs::File::create_new(&path)
            .and_then(|mut file| file.write_all(&bytes))
            .map_err(|error| format!("write {path:?}: {error}"))?;
    }
    println!(
        "{}",
        json!({
            "fixture": family, "size": size, "claim": claim,
            "ordinary": ["fsl", "analyze", directory.join("analyze.json").to_str()
                .ok_or("expected a UTF-8 fixture directory")?, "--format", "json"],
            "required_en_1": ["fsl", "analyze", directory.join("analyze-en-1.json").to_str()
                .ok_or("expected a UTF-8 fixture directory")?, "--format", "json"],
        })
    );
    Ok(true)
}

fn main() -> ExitCode {
    let args = std::env::args_os().skip(1).collect::<Vec<_>>();
    let result = match args.as_slice() {
        [mode, size] if mode == MODE => match size.to_str().and_then(|n| n.parse::<usize>().ok()) {
            Some(size) if SIZES.contains(&size) => finite(size).map(|row| {
                println!("{row}");
                true
            }),
            _ => Err("expected finite mutex size 3, 5, or 7".into()),
        },
        [mode] if mode == MUTATIONS => {
            known_mutations();
            Ok(true)
        }
        [mode, family, size, directory] if mode == PRODUCT_FIXTURE => {
            match (family.to_str(), size.to_str().and_then(|n| n.parse().ok())) {
                (Some(family), Some(size)) if directory.to_str().is_some() => {
                    write_product_fixture(family, size, Path::new(directory))
                }
                _ => Err("expected --product-fixture <mutex|ring> <n> <UTF-8 directory>".into()),
            }
        }
        [binary] => matrix(&PathBuf::from(binary)),
        _ => Err("usage: fsl-bench-mutex-recheck <pinned-tlapm-path> | \
             --product-fixture <mutex|ring> <n> <new-directory>"
            .into()),
    };
    match result {
        Ok(true) => ExitCode::SUCCESS,
        Ok(false) => ExitCode::FAILURE,
        Err(error) => {
            eprintln!("{error}");
            ExitCode::FAILURE
        }
    }
}
