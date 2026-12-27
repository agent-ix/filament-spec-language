// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-563: run the parity gate against every non-interpreter backend linked
//! into the workspace.

use std::ffi::OsString;
use std::path::{Path, PathBuf};

use crate::error::{Error, Result};
use crate::Outcome;
use filament_eval::ExecutionBackendChoice;
use filament_exact::Cancel;
use fsl_qualification::{run_parity, BackendEntry, ParityInputs, ParityLimits, ParityRefusal};

const USAGE: &str = "usage: cargo xtask parity [--corpus <dir>]";

/// Run the parity gate with the pinned complete-V1 fixture unless the caller
/// supplies a corpus directory.
pub fn run(operands: &[OsString]) -> Result<Outcome> {
    let corpus = corpus_arg(operands)?;
    if let Some(corpus) = corpus {
        run_with_corpus(&corpus)
    } else {
        let published = crate::published_fspec::directory("proposals/");
        run_with_corpus(
            &published
                .path()
                .join("proposals/conformance-corpus-v1/fixtures"),
        )
    }
}

/// Run against an explicitly selected complete-V1 corpus directory.
pub fn run_with_corpus(corpus: &Path) -> Result<Outcome> {
    let report = report_with_corpus(corpus)?;
    let code = report.exit_code();
    Ok(Outcome {
        stdout: format!("{report:#?}"),
        code,
    })
}

/// Return the typed parity report for a corpus directory.
pub fn report_with_corpus(corpus: &Path) -> Result<fsl_qualification::ParityReport> {
    report_with_inputs(&ParityInputs::new(corpus))
}

/// Compare the linked backends over `inputs`.
pub(crate) fn report_with_inputs(inputs: &ParityInputs) -> Result<fsl_qualification::ParityReport> {
    let backends: [BackendEntry<'_>; 1] = [(
        ExecutionBackendChoice::Jit,
        &fsl_jit::Jit,
        Some(fsl_jit::coverage()),
    )];
    run_parity(&backends, inputs, &ParityLimits::default(), &Cancel::new()).map_err(|refusal| {
        match refusal {
            ParityRefusal::Stopped(stop) => {
                match fsl_foundation::stop_record::StopRecord::from_kernel(
                    stop,
                    fsl_foundation::Setting::StorageBuilderBytes.name(),
                ) {
                    Ok(record) => Error::QualificationStopped(Box::new(record)),
                    Err(stop) => Error::QualificationRefusal(format!(
                        "parity operation refused outside a stop: {:?}",
                        stop
                    )),
                }
            }
            refusal => Error::QualificationRefusal(refusal_message(refusal)),
        }
    })
}

#[ix_trace_rs::string_edge]
fn corpus_arg(operands: &[OsString]) -> Result<Option<PathBuf>> {
    let mut corpus = None;
    let mut index = 0;
    while index < operands.len() {
        let option = operands[index].to_str().ok_or(Error::Usage(USAGE))?;
        if option != "--corpus" {
            return Err(Error::QualificationRefusal(format!(
                "unknown option {option}"
            )));
        }
        if corpus.is_some() {
            return Err(Error::QualificationRefusal(
                "duplicate option --corpus".to_owned(),
            ));
        }
        index += 1;
        let path = operands.get(index).ok_or(Error::Usage(USAGE))?;
        corpus = Some(PathBuf::from(path));
        index += 1;
    }
    Ok(corpus)
}

fn refusal_message(refusal: ParityRefusal) -> String {
    match refusal {
        ParityRefusal::EmptyScope => "empty-scope".to_owned(),
        ParityRefusal::BackendKindMismatch { .. } | ParityRefusal::InterpreterCandidate => {
            refusal.to_string()
        }
        ParityRefusal::UnreadableCorpus(path) => format!("unreadable-corpus: {}", path.display()),
        ParityRefusal::Cancelled => "cancelled".to_owned(),
        ParityRefusal::Stopped(stop) => format!("bounded comparison stopped: {stop:?}"),
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use ix_trace_rs::trace;

    /// TC-1387 FR-563-AC-8: parity rejects an unknown CLI option by name, and
    /// no option sets a parity limit.
    #[trace("TC-1387", "FR-563-AC-8")]
    #[test]
    fn unknown_option_is_a_named_refusal() {
        for operands in [&["--no-such-option"][..], &["--max-discarded", "1"]] {
            let operands = operands.iter().map(OsString::from).collect::<Vec<_>>();
            let error = match run(&operands) {
                Ok(_) => panic!("unknown option is refused"),
                Err(error) => error,
            };
            assert_eq!(error.exit_code(), 2);
            let option = operands[0].to_str().expect("a UTF-8 option");
            assert!(error.to_string().contains(option), "{error}");
        }
    }
}
