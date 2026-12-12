// SPDX-License-Identifier: AGPL-3.0-or-later
//! Pin the probability checker's process boundary before source compilation.

use ix_trace_rs::trace;
use std::io::Write;
use std::process::{Command, Stdio};

#[trace("FR-282-AC-12")]
#[test]
fn the_input_ceiling_stops_with_the_original_bytes_and_exit_code() {
    let mut child = Command::new(env!("CARGO_BIN_EXE_fsl-probability-check"))
        .args(["--max-input-bytes", "1", "-"])
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .unwrap();
    child.stdin.take().unwrap().write_all(b"{}").unwrap();
    let output = child.wait_with_output().unwrap();
    assert_eq!(output.status.code(), Some(2));
    assert_eq!(
        output.stdout,
        b"{\"reason\":\"checker input byte limit reached\",\"status\":\"stopped\"}\n"
    );
    assert!(output.stderr.is_empty());
}
