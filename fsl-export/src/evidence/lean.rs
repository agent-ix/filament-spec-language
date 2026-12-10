// SPDX-License-Identifier: AGPL-3.0-or-later
//! FSL-authored structural checks over Lean 4 olean data.

use ix_trace_rs::implements;
use olean_export::{Env, Expr, Kind, Summary};
use std::{collections::BTreeSet, path::Path};

/// Why a copied Lean artifact or the FSL-generated module failed inspection.
#[derive(Debug, thiserror::Error)]
pub(crate) enum StructuralFault {
    /// A caller artifact violates the Lean evidence contract.
    #[error("{0}")]
    Artifact(String),
    /// The generated module violates an FSL mapper invariant.
    #[error("{0}")]
    Mapper(String),
}

/// Inspect a copied artifact and the phase-0 module as data; no Lean loader is
/// invoked and no declaration initializer or elaborator code runs here.
#[implements("FR-1022-AC-10", "FR-1022-AC-11", "FR-1022-AC-12")]
pub(crate) fn check(
    search: &[std::path::PathBuf],
    artifact_path: &Path,
    obligation_module: &str,
    obligation_name: &str,
    proof_name: &str,
) -> Result<(), StructuralFault> {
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
    if let Some(declaration) = summary
        .consts
        .iter()
        .find(|declaration| !declaration.safety.is_empty())
    {
        return Err(StructuralFault::Artifact(format!(
            "artifact declaration {} is {} and cannot be structurally admitted",
            declaration.name, declaration.safety
        )));
    }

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

    let roots = artifact_constants.to_vec();
    let closure = env.cone(&roots).map_err(|error| {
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
