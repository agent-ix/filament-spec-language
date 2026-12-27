// SPDX-License-Identifier: AGPL-3.0-or-later
//! Run the installed cvc5 on an exact query from the FSL emitter.

use std::io::Write;
use std::path::{Path, PathBuf};
use std::process::{Command, Stdio};

use fsl_replay_certificate_check::certificate::smt::RefutedQuery;

pub(crate) fn qualified_cvc5() -> PathBuf {
    let executable = PathBuf::from(
        std::env::var_os("FILAMENT_CVC5_BIN")
            .expect("set FILAMENT_CVC5_BIN to installed cvc5 1.4.2"),
    );
    let version = Command::new(&executable)
        .arg("--version")
        .output()
        .expect("run the selected cvc5 version probe");
    assert!(version.status.success());
    assert_eq!(
        std::str::from_utf8(&version.stdout)
            .unwrap()
            .split_whitespace()
            .take(2)
            .collect::<Vec<_>>(),
        ["cvc5", "1.4.2"]
    );
    executable
}

pub(crate) fn refute(executable: &Path, query: Vec<u8>, strict: bool) -> RefutedQuery {
    let mut command = Command::new(executable);
    command.args([
        "--lang=smt2",
        "--tlimit=10000",
        "--dump-proofs",
        "--proof-format-mode=alethe",
    ]);
    if strict {
        command.arg("--proof-granularity=dsl-rewrite-strict");
    }
    let mut process = command
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .expect("launch the installed cvc5");
    process
        .stdin
        .take()
        .expect("cvc5 stdin")
        .write_all(&query)
        .expect("send exact emitted bytes");
    let output = process
        .wait_with_output()
        .expect("read the real cvc5 Alethe output");
    assert!(output.status.success(), "{output:?}");
    let proof = output
        .stdout
        .strip_prefix(b"unsat\n(")
        .and_then(|list| list.strip_suffix(b")\n"))
        .unwrap_or_else(|| panic!("expected UNSAT and its emitted proof: {output:?}"));
    assert!(!proof.is_empty());
    RefutedQuery {
        query,
        proof: proof.to_vec(),
    }
}
