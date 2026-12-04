// SPDX-License-Identifier: AGPL-3.0-or-later
//! A stand-in for `cargo` that records its arguments and answers `cargo kani`
//! from files that sit next to it: `metadata.json` is what `cargo metadata`
//! prints, `<package>.out` is what a `cargo kani` run prints, `<package>.exit`
//! is its exit code, and `absent` makes the `kani` subcommand not exist.
#![forbid(unsafe_code)]

use std::io::Write;
use std::path::PathBuf;
use std::process::ExitCode;

fn main() -> std::io::Result<ExitCode> {
    let arguments: Vec<String> = std::env::args().skip(1).collect();
    let directory: PathBuf = std::env::current_exe()?
        .parent()
        .expect("the double sits in a directory")
        .to_owned();
    let mut log = std::fs::OpenOptions::new()
        .create(true)
        .append(true)
        .open(directory.join("argv"))?;
    writeln!(log, "{}", arguments.join(" "))?;
    if arguments.first().map(String::as_str) == Some("metadata") {
        std::io::stdout().write_all(&std::fs::read(directory.join("metadata.json"))?)?;
        return Ok(ExitCode::SUCCESS);
    }
    if arguments.first().map(String::as_str) != Some("kani") {
        return Ok(ExitCode::from(101));
    }
    if directory.join("absent").exists() {
        eprintln!("error: no such command: `kani`");
        return Ok(ExitCode::from(101));
    }
    let Some(package) = arguments
        .iter()
        .position(|argument| argument == "--package")
        .and_then(|at| arguments.get(at + 1))
    else {
        return Ok(ExitCode::SUCCESS);
    };
    if let Ok(output) = std::fs::read(directory.join(format!("{package}.out"))) {
        std::io::stdout().write_all(&output)?;
    }
    let code = std::fs::read_to_string(directory.join(format!("{package}.exit")))
        .ok()
        .and_then(|text| text.trim().parse::<u8>().ok())
        .unwrap_or(0);
    Ok(ExitCode::from(code))
}
