// SPDX-License-Identifier: AGPL-3.0-or-later
//! Materialize the frozen field requests and their generated input documents.

use std::fs::{self, File};
use std::io::{self, BufWriter, Write};
use std::path::{Path, PathBuf};

const CATALOG: &str = "ix://example/measurement/warehouse-catalog";
const AISLES: u32 = 32;
const READINGS: u32 = 7 * 24 * 12;
const INTERVAL_MS: u32 = 5 * 60 * 1000;

// The workload revision includes these exact public input templates.
const INPUTS: &[(&str, &[(&str, &str)])] = &[
    (
        "warehouse-catalog",
        &[
            (
                "analyze.json",
                include_str!("../../models/qsl-5102/warehouse-catalog/analyze.json"),
            ),
            (
                "run.json",
                include_str!("../../models/qsl-5102/warehouse-catalog/run.json"),
            ),
            (
                "model.fsl",
                include_str!("../../models/qsl-5102/warehouse-catalog/model.fsl"),
            ),
            (
                "program.fsl",
                include_str!("../../models/qsl-5102/warehouse-catalog/program.fsl"),
            ),
        ],
    ),
    (
        "dispatch-frontier",
        &[
            (
                "analyze.json",
                include_str!("../../models/qsl-5102/dispatch-frontier/analyze.json"),
            ),
            (
                "model.fsl",
                include_str!("../../models/qsl-5102/dispatch-frontier/model.fsl"),
            ),
            (
                "program.fsl",
                include_str!("../../models/qsl-5102/dispatch-frontier/program.fsl"),
            ),
            (
                "initial.json",
                include_str!("../../models/qsl-5102/dispatch-frontier/initial.json"),
            ),
        ],
    ),
    (
        "cold-chain",
        &[
            (
                "monitor.json",
                include_str!("../../models/qsl-5102/cold-chain/monitor.json"),
            ),
            (
                "program.fsl",
                include_str!("../../models/qsl-5102/cold-chain/program.fsl"),
            ),
        ],
    ),
];

fn main() -> io::Result<()> {
    let mut args = std::env::args_os().skip(1);
    let root = args
        .next()
        .filter(|_| args.next().is_none())
        .map(PathBuf::from)
        .ok_or_else(|| {
            io::Error::new(
                io::ErrorKind::InvalidInput,
                "usage: fsl-bench-field-inputs <new-directory>",
            )
        })?;

    fs::create_dir(&root)?;
    for (directory, files) in INPUTS {
        let destination = root.join(directory);
        fs::create_dir(&destination)?;
        for (name, text) in *files {
            fs::write(destination.join(name), text)?;
        }
    }
    write_catalog(&root.join("warehouse-catalog/initial.json"))?;
    write_readings(&root.join("cold-chain/records.jsonl"))
}

fn aisle_width(aisle: u32) -> u32 {
    96 + (aisle % 5) * 16
}

fn write_catalog(path: &Path) -> io::Result<()> {
    let mut out = BufWriter::new(File::create(path)?);
    writeln!(
        out,
        r#"{{"format":"filament.state.snapshot/v1","identity":{{"authority":"example","identity":"{CATALOG}/initial"}},"model":{{"identity":"example/measurement/warehouse-catalog"}},"observation":"current","anchor":{{"kind":"initialization","name":"open-day"}},"populations":[{{"population":"{CATALOG}/bins","complete":true,"objects":["#
    )?;
    for aisle in 0..AISLES {
        let width = aisle_width(aisle);
        let overflow_aisle = (aisle + 3) % AISLES;
        for slot in 0..width {
            if (aisle, slot) != (0, 0) {
                writeln!(out, ",")?;
            }
            let next = (slot + 1) % width;
            let overflow = (slot * 7 + aisle) % aisle_width(overflow_aisle);
            let capacity = 1 + (aisle + slot * 3) % 9;
            write!(
                out,
                r#"{{"key":"bin-{aisle:02}-{slot:03}","type":"{CATALOG}/Bin","fields":{{"aisle":{{"integer":"{aisle}"}},"binCapacity":{{"integer":"{capacity}"}},"adjacent":{{"reference":{{"population":"{CATALOG}/bins","key":"bin-{aisle:02}-{next:03}"}}}},"backup":{{"reference":{{"population":"{CATALOG}/bins","key":"bin-{overflow_aisle:02}-{overflow:03}"}}}}}}}}"#
            )?;
        }
    }
    writeln!(
        out,
        r#"]}},{{"population":"{CATALOG}/dispatches","complete":true,"objects":[{{"key":"front-desk","type":"{CATALOG}/Dispatch","fields":{{"front":{{"reference":{{"population":"{CATALOG}/bins","key":"bin-00-000"}}}},"active":{{"boolean":false}}}}}}]}}]}}"#
    )?;
    out.flush()
}

fn write_readings(path: &Path) -> io::Result<()> {
    let mut out = BufWriter::new(File::create(path)?);
    for index in 0..READINGS {
        let stamp = index * INTERVAL_MS;
        // The 09:00 delivery on day six leaves the loading door open for
        // 20 minutes. Regular traffic follows the daily shift cycle.
        let temperature = if (1548..1552).contains(&index) {
            91 - (index - 1548) * 2
        } else {
            35 + (index % 288).abs_diff(144) / 12 + (index * 11) % 7
        };
        write!(
            out,
            r#"{{"stamp":{stamp},"observation":{{"sample":{{"temperature":{{"integer":"{temperature}"}}}}}}"#
        )?;
        if matches!(index, 383 | 384 | 981 | 1620) {
            write!(out, r#", "missing":[{{"position":{index},"atom":1}}]"#)?;
        }
        writeln!(out, "}}")?;
    }
    let through = (READINGS - 1) * INTERVAL_MS;
    writeln!(
        out,
        r#"{{"progress":{{"watermark":{through},"completeness":{{"complete":{{"through":{through}}}}},"scope":"closed","execution":"closed"}}}}"#
    )?;
    writeln!(out, r#"{{"end":true}}"#)?;
    out.flush()
}
