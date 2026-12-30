// SPDX-License-Identifier: AGPL-3.0-or-later
//! Public QSL-5114 request bundles, including scalable Hanoi instances.

use serde_json::json;
use std::fs;
use std::io;
use std::path::Path;

/// Complete public-request inputs for one finite Hanoi instance.
#[derive(Clone, Debug)]
pub struct HanoiBundle {
    /// Valid two-part FSL domain package identity.
    pub domain_identity: String,
    /// TLA+ module name used by the paired TLC reference.
    pub module_name: String,
    /// Native model-unit source.
    pub model_source: String,
    /// Native rule-program source.
    pub program_source: String,
    /// One all-disks-on-peg-zero state snapshot.
    pub initial_document: String,
    /// Complete `native-analyze/1` request selecting the invariant.
    pub request_document: String,
    /// Scalable TLC state-machine source.
    pub tlc_module: String,
    /// TLC configuration with the selected disk count and invariant.
    pub tlc_config: String,
}

/// Build a complete public FSL request and its equivalent TLC model.
pub fn hanoi_bundle(disks: usize) -> io::Result<HanoiBundle> {
    if !(1..=32).contains(&disks) {
        return Err(io::Error::new(
            io::ErrorKind::InvalidInput,
            "Hanoi disk count must be between 1 and 32",
        ));
    }

    let domain_identity = format!("example/qsl-5114-hanoi-{disks}");
    let module_name = format!("Hanoi{disks}");
    let mut model_source = format!(
        "language \"ix:native\" edition \"1-draft\";\ndomain \"{domain_identity}\";\nobject Hanoi {{\n"
    );
    for disk in 0..disks {
        model_source.push_str(&format!("  disk{disk}: Int[0, 2];\n"));
    }
    for disk in 0..disks {
        model_source.push_str(&format!(
            "  operation move{disk}(destination: Int[0, 2]) modifies self.disk{disk};\n"
        ));
    }
    model_source.push_str("}\npopulation towers: Hanoi;\n");

    let mut program_source = format!(
        "language \"ix:native\" edition \"1-draft\";\nprofile v = \"filament.model.complete/v1\";\nmodel H = \"{domain_identity}\";\n"
    );
    for disk in 0..disks {
        program_source.push_str(&format!(
            "pre Move{disk}Guard using v on H::Hanoi::move{disk} {{\n  self.disk{disk} != destination"
        ));
        for smaller in 0..disk {
            program_source.push_str(&format!(
                " and self.disk{smaller} != self.disk{disk} and self.disk{smaller} != destination"
            ));
        }
        program_source.push_str("\n}\n");
    }
    program_source.push_str("invariant HanoiInvariant using v on H::Hanoi at current {\n");
    for disk in 0..disks {
        program_source.push_str(&format!(
            "  self.disk{disk} >= 0 and self.disk{disk} <= 2{}\n",
            if disk + 1 < disks { " and" } else { "" }
        ));
    }
    program_source.push_str("}\n");
    for disk in 0..disks {
        program_source.push_str(&format!(
            "post Move{disk} using v on H::Hanoi::move{disk} {{ self.disk{disk} = destination }}\n"
        ));
    }

    let identity = format!("ix://{domain_identity}/initial-00");
    let population = format!("ix://{domain_identity}/towers");
    let object_type = format!("ix://{domain_identity}/Hanoi");
    let fields: serde_json::Map<String, serde_json::Value> = (0..disks)
        .map(|disk| (format!("disk{disk}"), json!({"integer":"0"})))
        .collect();
    let initial_document = json!({
        "format":"filament.state.snapshot/v1",
        "identity":{"authority":"example","identity":identity},
        "model":{"identity":domain_identity},
        "observation":"current",
        "anchor":{"kind":"initialization","name":"init-00"},
        "populations":[{"population":population,"complete":true,"objects":[{
            "key":"h1","type":object_type,"fields":fields
        }]}]
    });
    let source = |file: &str, identity: &str, document: &str| {
        json!({
            "file":file,"authority":"agent-ix","identity":identity,
            "document":document,"formal_revision":1
        })
    };
    let request_document = json!({
        "format":"native-analyze/1",
        "request":{
            "program":{"source":source("program.native", &format!("qsl-5114:{module_name}"), &module_name)},
            "models":[{"format":"native-model-unit/1","source":source("model.native", &format!("qsl-5114:{module_name}-model"), &format!("{module_name}Model"))}],
            "documents":[{"file":"initial.json"}],
            "items":[{"claim":"HanoiInvariant"}]
        }
    });
    let request_document = serde_json::to_string_pretty(&request_document)
        .map_err(|error| io::Error::new(io::ErrorKind::InvalidData, error))?;
    let initial_document = serde_json::to_string_pretty(&initial_document)
        .map_err(|error| io::Error::new(io::ErrorKind::InvalidData, error))?;

    let tlc_module = format!(
        "---------------- MODULE {module_name} ----------------\nEXTENDS Naturals, TLC\nCONSTANT N\nVARIABLE disks\nvars == <<disks>>\nInit == disks = [i \\in 0..N-1 |-> 0]\nCanMove(i, dest) ==\n  /\\ dest \\in 0..2\n  /\\ dest # disks[i]\n  /\\ \\A j \\in 0..i-1: disks[j] # disks[i] /\\ disks[j] # dest\nMove(i, dest) == /\\ CanMove(i, dest) /\\ disks' = [disks EXCEPT ![i] = dest]\nNext == \\E i \\in 0..N-1: \\E dest \\in 0..2: Move(i, dest)\nSpec == Init /\\ [][Next]_vars\nTypeOK == disks \\in [0..N-1 -> 0..2]\n========================================================\n"
    );
    let tlc_config = format!("CONSTANT N = {disks}\nSPECIFICATION Spec\nINVARIANT TypeOK\n");

    Ok(HanoiBundle {
        domain_identity,
        module_name,
        model_source,
        program_source,
        initial_document,
        request_document,
        tlc_module,
        tlc_config,
    })
}

/// Write a generated request, model-unit, initial snapshot, and TLC pair.
pub fn write_hanoi_bundle(directory: &Path, disks: usize) -> io::Result<HanoiBundle> {
    let bundle = hanoi_bundle(disks)?;
    fs::create_dir_all(directory)?;
    fs::write(directory.join("model.native"), &bundle.model_source)?;
    fs::write(directory.join("program.native"), &bundle.program_source)?;
    fs::write(directory.join("initial.json"), &bundle.initial_document)?;
    fs::write(directory.join("request.json"), &bundle.request_document)?;
    fs::write(
        directory.join(format!("{}.tla", bundle.module_name)),
        &bundle.tlc_module,
    )?;
    fs::write(
        directory.join(format!("{}.cfg", bundle.module_name)),
        &bundle.tlc_config,
    )?;
    Ok(bundle)
}

#[cfg(test)]
mod tests {
    use super::hanoi_bundle;

    #[test]
    fn larger_hanoi_bundles_keep_public_fsl_and_tlc_domains_aligned() {
        for disks in [8, 10, 12] {
            let bundle = hanoi_bundle(disks).unwrap();
            assert_eq!(
                bundle.domain_identity,
                format!("example/qsl-5114-hanoi-{disks}")
            );
            assert_eq!(bundle.model_source.matches("operation move").count(), disks);
            assert_eq!(bundle.program_source.matches("pre Move").count(), disks);
            assert_eq!(bundle.program_source.matches("post Move").count(), disks);
            assert!(bundle
                .model_source
                .contains(&format!("disk{}: Int[0, 2]", disks - 1)));
            assert!(bundle
                .program_source
                .contains(&format!("self.disk{} <= 2", disks - 1)));
            assert!(bundle.tlc_module.contains("VARIABLE disks"));
            assert!(bundle.tlc_config.contains(&format!("CONSTANT N = {disks}")));
            let request: serde_json::Value =
                serde_json::from_str(&bundle.request_document).unwrap();
            assert_eq!(request["format"], "native-analyze/1");
            assert_eq!(request["request"]["items"][0]["claim"], "HanoiInvariant");
        }
    }
}
