// SPDX-License-Identifier: AGPL-3.0-or-later
//! FSL-authored structural checks over Lean 4 olean data.

use ix_trace_rs::implements;
use olean_export::{Env, Expr, Kind, Summary};
use std::{
    collections::BTreeSet,
    ffi::OsString,
    io::{self, Write},
    path::{Path, PathBuf},
    process::ExitCode,
};

pub(crate) const INSPECTOR_FLAG: &str = "--fsl-internal-lean-inspection";
pub(crate) const INSPECTOR_VERSION: &[u8] = b"fsl-lean-inspection/1\n";
const INSPECTION_ACCEPTED: &[u8] = b"accepted\n";
const ARTIFACT_EXIT: u8 = 20;
const MAPPER_EXIT: u8 = 30;

pub(super) enum InspectionFault<'a> {
    Artifact(&'a str),
    Mapper(&'a str),
    Worker,
}

pub(super) fn inspection_result<'a>(
    code: Option<i32>,
    stdout: &[u8],
    stderr: &'a [u8],
) -> Result<(), InspectionFault<'a>> {
    if code == Some(0) && stdout == INSPECTION_ACCEPTED && stderr.is_empty() {
        return Ok(());
    }
    if stdout.is_empty() {
        if let Ok(reason) = std::str::from_utf8(stderr) {
            let reason = reason.trim_end();
            if !reason.is_empty() {
                match code {
                    Some(code) if code == i32::from(ARTIFACT_EXIT) => {
                        return Err(InspectionFault::Artifact(reason));
                    }
                    Some(code) if code == i32::from(MAPPER_EXIT) => {
                        return Err(InspectionFault::Mapper(reason));
                    }
                    _ => {}
                }
            }
        }
    }
    Err(InspectionFault::Worker)
}

/// Why a copied Lean artifact or the FSL-generated module failed inspection.
#[derive(Debug, thiserror::Error)]
enum StructuralFault {
    /// A caller artifact violates the Lean evidence contract.
    #[error("{0}")]
    Artifact(String),
    /// The generated module violates an FSL mapper invariant.
    #[error("{0}")]
    Mapper(String),
}

/// Dispatch the private evidence worker before parsing any driver request.
#[doc(hidden)]
pub fn dispatch_lean_inspection(mut arguments: impl Iterator<Item = OsString>) -> Option<ExitCode> {
    if arguments.next().as_deref() != Some(std::ffi::OsStr::new(INSPECTOR_FLAG)) {
        return None;
    }
    if std::env::current_dir().ok().as_deref() != Some(Path::new("/work")) {
        return Some(ExitCode::FAILURE);
    }
    let arguments: Vec<_> = arguments.take(4).collect();
    let status = match arguments.as_slice() {
        [probe] if probe == "--version" => write_stdout(INSPECTOR_VERSION),
        [module, obligation, proof] => {
            let names = [module, obligation, proof].map(|name| name.to_str());
            let [Some(module), Some(obligation), Some(proof)] = names else {
                return Some(ExitCode::FAILURE);
            };
            if !valid_name(module, "M_")
                || !valid_name(obligation, "Ob_")
                || !valid_name(proof, "Pf_")
            {
                return Some(ExitCode::FAILURE);
            }
            let artifact = Path::new("/work/checker/FslArtifact.olean");
            let target = Path::new("/work/phase0").join(format!("{module}.olean"));
            match check(
                &olean_export::search_path(),
                artifact,
                &target,
                module,
                obligation,
                proof,
            ) {
                Ok(()) => write_stdout(INSPECTION_ACCEPTED),
                Err(StructuralFault::Artifact(reason)) => write_fault(ARTIFACT_EXIT, &reason),
                Err(StructuralFault::Mapper(reason)) => write_fault(MAPPER_EXIT, &reason),
            }
        }
        _ => ExitCode::FAILURE,
    };
    Some(status)
}

fn valid_name(name: &str, prefix: &str) -> bool {
    name.starts_with(prefix)
        && name.len() > prefix.len()
        && name
            .bytes()
            .all(|byte| byte.is_ascii_alphanumeric() || byte == b'_')
}

fn write_stdout(bytes: &[u8]) -> ExitCode {
    match io::stdout().lock().write_all(bytes) {
        Ok(()) => ExitCode::SUCCESS,
        Err(_) => ExitCode::FAILURE,
    }
}

fn write_fault(code: u8, reason: &str) -> ExitCode {
    match writeln!(io::stderr().lock(), "{reason}") {
        Ok(()) => ExitCode::from(code),
        Err(_) => ExitCode::FAILURE,
    }
}

/// Inspect a copied artifact and the phase-0 module as data; no Lean loader is
/// invoked and no declaration initializer or elaborator code runs here.
#[implements("FR-1022-AC-10", "FR-1022-AC-11", "FR-1022-AC-12")]
fn check(
    search: &[PathBuf],
    artifact_path: &Path,
    obligation_path: &Path,
    obligation_module: &str,
    obligation_name: &str,
    proof_name: &str,
) -> Result<(), StructuralFault> {
    if olean_export::resolve(search, "FslArtifact").ok().as_deref() != Some(artifact_path) {
        return Err(StructuralFault::Artifact(
            "FslArtifact does not resolve to the admitted copy".to_owned(),
        ));
    }
    if olean_export::resolve(search, obligation_module)
        .ok()
        .as_deref()
        != Some(obligation_path)
    {
        return Err(StructuralFault::Mapper(
            "the obligation module does not resolve to the phase-0 olean".to_owned(),
        ));
    }
    let summary = Summary::open(artifact_path).map_err(|error| {
        StructuralFault::Artifact(format!("cannot read artifact olean: {error}"))
    })?;
    let imports = summary
        .imports
        .iter()
        .map(|import| import.module.as_str())
        .collect::<BTreeSet<_>>();
    let expected_imports = BTreeSet::from(["Init", obligation_module]);
    if imports != expected_imports || summary.imports.len() != 2 {
        return Err(StructuralFault::Artifact(format!(
            "artifact imports {:?}; expected exactly Init and {obligation_module}",
            imports
        )));
    }
    for declaration in &summary.consts {
        if !declaration.safety.is_empty() {
            return Err(StructuralFault::Artifact(format!(
                "artifact declaration {} is {} and cannot be structurally admitted",
                declaration.name, declaration.safety
            )));
        }
    }
    drop(imports);
    drop(summary);

    let env = Env::load_with(search, &["FslArtifact", obligation_module], 1, &|_, _| {}).map_err(
        |error| StructuralFault::Artifact(format!("cannot decode artifact olean: {error}")),
    )?;
    let artifact_index = env
        .modules
        .iter()
        .position(|module| module == "FslArtifact")
        .ok_or_else(|| {
            StructuralFault::Artifact(
                "artifact module is absent from its import closure".to_owned(),
            )
        })?;
    let obligation_index = env
        .modules
        .iter()
        .position(|module| module == obligation_module)
        .ok_or_else(|| {
            StructuralFault::Mapper(format!("generated module {obligation_module} is absent"))
        })?;
    let artifact_constants = env.module_consts(artifact_index);
    let obligation_constants = env.module_consts(obligation_index);
    let proof_name = format!("FslArtifact.{proof_name}");
    let proof = env.find_name(&proof_name).ok_or_else(|| {
        StructuralFault::Artifact(format!("artifact theorem {proof_name} is absent"))
    })?;
    if !artifact_constants.contains(&proof) {
        return Err(StructuralFault::Artifact(format!(
            "theorem {proof_name} is not declared by the FslArtifact module"
        )));
    }
    let declaration = env.consts.get(&proof).ok_or_else(|| {
        StructuralFault::Artifact(format!("theorem {proof_name} has no declaration"))
    })?;
    if !declaration.level_params.is_empty() || !matches!(&declaration.kind, Kind::Thm(_)) {
        return Err(StructuralFault::Artifact(format!(
            "{proof_name} must be a theorem without universe parameters"
        )));
    }
    let target_name = format!("{obligation_module}.{obligation_name}");
    let target = env.find_name(&target_name).ok_or_else(|| {
        StructuralFault::Mapper(format!("export proposition {target_name} is absent"))
    })?;
    match &env.exprs[declaration.ty] {
        Expr::Const(name, univs) if *name == target && env.univs[*univs].0.is_empty() => {}
        _ => {
            return Err(StructuralFault::Artifact(format!(
                "{proof_name} is not structurally equal to {target_name}"
            )))
        }
    }

    let closure = env.cone(artifact_constants).map_err(|error| {
        StructuralFault::Artifact(format!("cannot inspect artifact declarations: {error}"))
    })?;
    let allowed_axioms = BTreeSet::from(["propext", "Classical.choice", "Quot.sound"]);
    let forbidden = BTreeSet::from([
        "sorryAx",
        "Lean.reduceBool",
        "Lean.reduceNat",
        "Lean.ofReduceBool",
        "Lean.ofReduceNat",
        "Lean.trustCompiler",
    ]);
    for (_, name) in closure {
        let display = env.display(name);
        if forbidden.contains(display.as_str()) {
            return Err(StructuralFault::Artifact(format!(
                "artifact declaration refers to forbidden constant {display}"
            )));
        }
        if let Some(declaration) = env.consts.get(&name) {
            if matches!(&declaration.kind, Kind::Axiom)
                && !allowed_axioms.contains(display.as_str())
            {
                if obligation_constants.contains(&name) {
                    return Err(StructuralFault::Mapper(format!(
                        "generated module contains undeclared axiom {display}"
                    )));
                }
                return Err(StructuralFault::Artifact(format!(
                    "artifact depends on unapproved axiom {display}"
                )));
            }
        }
    }

    let proof_closure = env.cone(&[proof]).map_err(|error| {
        StructuralFault::Artifact(format!("cannot inspect proof dependencies: {error}"))
    })?;
    for (_, name) in proof_closure {
        let display = env.display(name);
        if let Some(declaration) = env.consts.get(&name) {
            if matches!(&declaration.kind, Kind::Axiom)
                && !allowed_axioms.contains(display.as_str())
            {
                return Err(StructuralFault::Artifact(format!(
                    "proof depends on unapproved axiom {display}"
                )));
            }
        }
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;
    use ix_trace_rs::trace;

    #[test]
    #[trace("FR-1022-AC-19", "FR-1022-AC-20")]
    fn inspection_requires_the_recognized_worker_result() {
        assert!(inspection_result(Some(0), INSPECTION_ACCEPTED, b"").is_ok());
        assert!(matches!(
            inspection_result(Some(20), b"", b"unapproved axiom\n"),
            Err(InspectionFault::Artifact("unapproved axiom")),
        ));
        assert!(matches!(
            inspection_result(Some(30), b"", b"missing exported proposition\n"),
            Err(InspectionFault::Mapper("missing exported proposition")),
        ));
        for (code, stdout, stderr) in [
            (Some(0), &b""[..], &b""[..]),
            (Some(0), INSPECTION_ACCEPTED, &b"unexpected warning"[..]),
            (Some(20), INSPECTION_ACCEPTED, &b""[..]),
            (None, INSPECTION_ACCEPTED, &b""[..]),
        ] {
            assert!(matches!(
                inspection_result(code, stdout, stderr),
                Err(InspectionFault::Worker),
            ));
        }
    }
}
