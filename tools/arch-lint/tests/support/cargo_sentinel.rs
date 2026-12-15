// SPDX-License-Identifier: AGPL-3.0-or-later
//! Test executable used to observe Cargo process launches from guard commands.

use std::{env, fs::OpenOptions, io::Write, path::Path, process::ExitCode};

fn main() -> ExitCode {
    let executable = env::args_os().next().unwrap_or_default();
    let log_variable = if Path::new(&executable)
        .file_name()
        .is_some_and(|name| name == "cargo")
    {
        "ARCH_LINT_PATH_SENTINEL_LOG"
    } else {
        "ARCH_LINT_CARGO_SENTINEL_LOG"
    };
    let Some(log_path) = env::var_os(log_variable) else {
        eprintln!("{log_variable} is not set");
        return ExitCode::FAILURE;
    };
    let mut log = match OpenOptions::new().create(true).append(true).open(log_path) {
        Ok(log) => log,
        Err(error) => {
            eprintln!("cannot record Cargo sentinel invocation: {error}");
            return ExitCode::FAILURE;
        }
    };
    let arguments = env::args().skip(1).collect::<Vec<_>>();
    if writeln!(log, "{}", arguments.join(" ")).is_err() {
        eprintln!("cannot record Cargo sentinel arguments");
        return ExitCode::FAILURE;
    }
    eprintln!("Cargo sentinel recorded an invocation through {log_variable}");
    ExitCode::FAILURE
}
