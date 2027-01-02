// SPDX-License-Identifier: AGPL-3.0-or-later
//! Early public Run and Monitor controls.

use fsl_bench::guided_suites::write_guided_mutex_case;
use ix_trace_rs::implements;
use serde_json::json;
use std::fs::{self, File};
use std::io::{self, BufWriter, Write};
use std::path::Path;

#[implements("NFR-141-AC-35")]
pub(super) fn write(directory: &Path) -> io::Result<()> {
    fs::create_dir(directory)?;
    for (cases, readings) in [(129, 256), (258, 512)] {
        for (variant, fault) in [("success", false), ("fault", true)] {
            write_sparse_chain(
                &directory.join(format!("sparse-chain-{readings}-{variant}")),
                readings,
                fault,
            )?;
            write_guided_mutex_case(
                &directory.join(format!("guided-{cases}-{variant}")),
                7,
                cases,
                8,
                fault,
            )
            .map_err(io::Error::other)?;
            write_monitor(
                &directory.join(format!("monitor-{readings}-{variant}")),
                readings,
                fault,
                false,
            )?;
            write_monitor(
                &directory.join(format!("monitor-{readings}-{variant}-stride")),
                readings,
                fault,
                true,
            )?;
        }
    }
    Ok(())
}

fn write_sparse_chain(directory: &Path, length: u32, fault: bool) -> io::Result<()> {
    const PROGRAM: &str = include_str!(
        "../../../../fsl-analyze/tests/fixtures/qsl-5100/v1/sparse-chain/model.native"
    );
    const MODEL: &str = include_str!(
        "../../../../fsl-analyze/tests/fixtures/qsl-5100/v1/sparse-chain/model.semantic-ir.json"
    );
    const SNAPSHOT: &str = include_str!(
        "../../../../fsl-analyze/tests/fixtures/qsl-5100/v1/sparse-chain/start.snapshot.json"
    );
    const REQUEST: &str = include_str!(
        "../../../../fsl-analyze/tests/fixtures/qsl-5100/v1/sparse-chain/analyze.json"
    );

    let upper = length - u32::from(fault);
    let program = replace_fixture(PROGRAM, "self.at < 10000", &format!("self.at < {upper}"))?;
    let program = replace_fixture(&program, "n.at = 10000", &format!("n.at = {length}"))?;
    let model = replace_fixture(
        MODEL,
        "\"value\": \"10000\"",
        &format!("\"value\": \"{length}\""),
    )?;
    let revision = length * 2 + u32::from(fault);
    let request = REQUEST.replace(
        "\"formal_revision\": 1",
        &format!("\"formal_revision\": {revision}"),
    );

    fs::create_dir(directory)?;
    fs::write(directory.join("model.native"), program)?;
    fs::write(directory.join("model.semantic-ir.json"), model)?;
    fs::write(directory.join("start.snapshot.json"), SNAPSHOT)?;
    fs::write(directory.join("analyze.json"), request)?;
    Ok(())
}

fn replace_fixture(input: &str, pattern: &str, replacement: &str) -> io::Result<String> {
    if input.matches(pattern).count() != 1 {
        return Err(io::Error::new(
            io::ErrorKind::InvalidData,
            format!("sparse-chain template must contain one {pattern:?}"),
        ));
    }
    Ok(input.replacen(pattern, replacement, 1))
}

fn write_monitor(directory: &Path, readings: u32, fault: bool, stride: bool) -> io::Result<()> {
    const PROGRAM: &str = include_str!("../../../models/qsl-5102/cold-chain/program.fsl");
    const REQUEST: &str = include_str!("../../../models/qsl-5102/cold-chain/monitor.json");

    fs::create_dir(directory)?;
    fs::write(directory.join("program.fsl"), PROGRAM)?;
    fs::write(directory.join("monitor.json"), REQUEST)?;
    let mut output = BufWriter::new(File::create(directory.join("records.jsonl"))?);
    let mut last_stamp = 0;
    for index in 0..readings {
        last_stamp = index * 300_000;
        let temperature = if fault && index == readings - 1 {
            91
        } else {
            35 + (index % 288).abs_diff(144) / 12 + (index * 11) % 7
        };
        writeln!(
            output,
            "{}",
            json!({
                "stamp": last_stamp,
                "observation": {"sample": {
                    "temperature": {"integer": temperature.to_string()}
                }},
            })
        )?;
        if stride && (index + 1) % 128 == 0 && index + 1 < readings {
            write_progress(&mut output, last_stamp, "open")?;
        }
    }
    write_progress(&mut output, last_stamp, "closed")?;
    writeln!(output, "{}", json!({"end": true}))?;
    output.flush()
}

fn write_progress(output: &mut impl Write, through: u32, scope: &str) -> io::Result<()> {
    writeln!(
        output,
        "{}",
        json!({
            "progress": {
                "watermark": through,
                "completeness": {"complete": {"through": through}},
                "scope": scope,
                "execution": scope,
            },
        })
    )
}

#[cfg(test)]
mod tests {
    use super::*;
    use ix_trace_rs::trace;
    use serde_json::Value;

    fn records(directory: &Path) -> Vec<Value> {
        fs::read_to_string(directory.join("records.jsonl"))
            .expect("generated records")
            .lines()
            .map(|line| serde_json::from_str(line).expect("one record per line"))
            .collect()
    }

    #[test]
    #[trace("NFR-141-AC-35")]
    fn early_monitor_control_preserves_observations_and_adds_real_progress() {
        let root = tempfile::tempdir().expect("scratch fixture");
        let end_only = root.path().join("end-only");
        let stride = root.path().join("stride");
        let success = root.path().join("success");
        write_monitor(&end_only, 256, true, false).expect("end-only fixture");
        write_monitor(&stride, 256, true, true).expect("stride fixture");
        write_monitor(&success, 256, false, false).expect("success fixture");

        let end_only = records(&end_only);
        let stride = records(&stride);
        let success = records(&success);
        assert_eq!(end_only.len(), 258);
        assert_eq!(stride.len(), 259);
        assert_eq!(stride[128]["progress"]["scope"], "open");
        assert_eq!(stride[128]["progress"]["watermark"], stride[127]["stamp"]);
        assert_eq!(&stride[..128], &end_only[..128]);
        assert_eq!(&stride[129..], &end_only[128..]);
        assert_eq!(&success[..255], &end_only[..255]);
        assert_ne!(success[255], end_only[255]);
        assert_eq!(
            end_only[255]["observation"]["sample"]["temperature"]["integer"],
            "91"
        );
    }
}
