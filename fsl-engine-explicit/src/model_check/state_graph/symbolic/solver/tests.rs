// SPDX-License-Identifier: AGPL-3.0-or-later

use std::io::Read as _;
use std::path::{Path, PathBuf};
use std::time::{Duration, Instant};

use filament_exact::CancelCause;
use fsl_eval::simulation::test_route::with_ctx;
use ix_trace_rs::trace;

use super::{completed_decision, killpg, watchdog, Command, Pid, Signal, Solver};

const CHILD_PATH: &str = "FSL_POSSIBLE_SOLVER_TEST_PATH";

#[test]
#[trace("FR-628-AC-6")]
fn symbolic_possible_requires_the_current_queries_complete_response() {
    let marker = b"\"fsl-query-2\"";
    let complete = b"\"fsl-query-2\"\n";
    assert_eq!(completed_decision(b"sat\n", complete, marker), Some(true));
    assert_eq!(
        completed_decision(b"unsat\n", complete, marker),
        Some(false)
    );
    assert_eq!(completed_decision(b"unknown\n", complete, marker), None);
    assert_eq!(
        completed_decision(b"unsat\n", b"\"fsl-query-1\"\n", marker),
        None
    );
    assert_eq!(completed_decision(b"unsat\n", marker, marker), None);
}

#[test]
#[ignore = "launched by the solver cancellation test"]
fn inherited_solver_child() {
    let directory = std::path::PathBuf::from(std::env::var_os(CHILD_PATH).expect("test directory"));
    let mut descendant = Command::new("/usr/bin/sleep")
        .arg("30")
        .spawn()
        .expect("spawn descendant");
    std::fs::write(directory.join("child"), descendant.id().to_string())
        .expect("record descendant");
    let mut line = String::new();
    std::io::stdin()
        .read_line(&mut line)
        .expect("read solver input");
    assert_eq!(line, "(set-logic QF_BV)\n");
    std::fs::write(directory.join("query"), []).expect("record the pending query");
    let _ = descendant.wait();
}

#[test]
#[trace("FR-628-AC-6", "TC-1588")]
fn symbolic_possible_cancel_reaps_the_inherited_solver_group() {
    let directory = tempfile::tempdir().expect("test directory");
    let mut command = Command::new(std::env::current_exe().expect("test executable"));
    command
        .args(["--ignored", "--exact", "--nocapture"])
        .arg(
            concat!(module_path!(), "::inherited_solver_child")
                .trim_start_matches("fsl_engine_explicit::"),
        )
        .env(CHILD_PATH, directory.path());
    let mut solver = Solver::launch(command).expect("start solver process group");
    let deadline = Instant::now() + Duration::from_secs(3);
    let child = loop {
        if let Ok(child) = std::fs::read_to_string(directory.path().join("child")) {
            break child;
        }
        assert!(
            Instant::now() < deadline,
            "the helper must launch its descendant"
        );
        std::thread::sleep(Duration::from_millis(5));
    };
    // The helper uses libtest, whose startup banner precedes the query.
    let mut banner = [0; 256];
    while solver
        .stream
        .get_mut()
        .read(&mut banner)
        .is_ok_and(|size| size != 0)
    {}
    with_ctx(|ctx| {
        let cancel = ctx.bounds().cancel().clone();
        let query = directory.path().join("query");
        std::thread::scope(|scope| {
            let cancellation = scope.spawn(|| {
                while !query.exists() {
                    assert!(Instant::now() < deadline, "the helper must receive a query");
                    std::thread::sleep(Duration::from_millis(5));
                }
                cancel.cancel(CancelCause::Requested);
            });
            assert_eq!(solver.query("true", ctx), None);
            cancellation.join().expect("cancel the pending query");
            assert!(
                ctx.poll().is_err(),
                "the query must observe request cancellation"
            );
        });
    });
    drop(solver);
    let stat = format!("/proc/{child}/stat");
    loop {
        if std::fs::read_to_string(&stat).map_or(true, |stat| {
            stat.rsplit_once(") ")
                .is_some_and(|(_, status)| status.starts_with('Z'))
        }) {
            break;
        }
        assert!(
            Instant::now() < deadline,
            "the inherited descendant must exit"
        );
        std::thread::sleep(Duration::from_millis(5));
    }
}

fn watchdog_fixture(command: &mut Command, name: &str, directory: &Path) {
    let module = module_path!().trim_start_matches("fsl_engine_explicit::");
    command
        .args(["--ignored", "--exact", "--nocapture"])
        .arg(format!("{module}::{name}"))
        .env(CHILD_PATH, directory);
}

fn watchdog_directory() -> PathBuf {
    PathBuf::from(std::env::var_os(CHILD_PATH).expect("test directory"))
}

#[test]
#[ignore = "launched by the solver watchdog test"]
fn watchdog_primary() {
    std::fs::write(
        watchdog_directory().join("primary"),
        std::process::id().to_string(),
    )
    .expect("record primary process");
    std::thread::sleep(Duration::from_secs(30));
}

#[test]
#[ignore = "launched by the solver watchdog test"]
fn watchdog_owner() {
    let directory = watchdog_directory();
    let mut command = watchdog(Duration::from_secs(2));
    command.arg(std::env::current_exe().expect("test executable"));
    watchdog_fixture(&mut command, "watchdog_primary", &directory);
    let mut solver = Solver::launch(command).expect("start watched solver");
    let child = solver.child.as_mut().expect("watchdog child");
    std::fs::write(directory.join("group"), child.id().to_string()).expect("record watchdog");
    let _ = child.wait();
}

#[test]
#[trace("FR-628-AC-6", "TC-1588")]
fn symbolic_possible_watchdog_survives_owner_sigkill() {
    let directory = tempfile::tempdir().expect("test directory");
    let mut command = Command::new(std::env::current_exe().expect("test executable"));
    watchdog_fixture(&mut command, "watchdog_owner", directory.path());
    let mut owner = command.spawn().expect("start solver owner");
    let deadline = Instant::now() + Duration::from_secs(5);
    let [group, primary] = ["group", "primary"].map(|name| {
        let path = directory.path().join(name);
        loop {
            if let Ok(pid) = std::fs::read_to_string(&path) {
                if let Ok(pid) = pid.parse::<i32>() {
                    break pid;
                }
            }
            assert!(Instant::now() < deadline, "the helper must record {name}");
            std::thread::sleep(Duration::from_millis(5));
        }
    });
    let stat = format!("/proc/{primary}/stat");
    let exited = || {
        std::fs::read_to_string(&stat).map_or(true, |stat| {
            stat.rsplit_once(") ")
                .is_some_and(|(_, status)| status.starts_with('Z'))
        })
    };
    assert!(
        !exited(),
        "primary must be running before the owner is killed"
    );
    owner.kill().expect("hard-kill owner without running Drop");
    owner.wait().expect("reap owner");
    while !exited() {
        if Instant::now() >= deadline {
            let _ = killpg(Pid::from_raw(group), Signal::SIGKILL);
            panic!("watchdog must stop the orphaned primary");
        }
        std::thread::sleep(Duration::from_millis(5));
    }
}
