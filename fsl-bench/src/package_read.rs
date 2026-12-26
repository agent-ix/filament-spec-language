// SPDX-License-Identifier: AGPL-3.0-or-later
//! Arbitrary I2 bytes through the production package-file reader and evaluator
//! (FR-096, FR-945). Seed compilation happens once; fuzz iterations retain only
//! emitted bytes and model documents, never a source-side checked graph.

use std::collections::BTreeMap;

use filament_exact::{Cancel, ValueLimits};
use filament_semantic_value::supplied_stop::SuppliedLimits;
use fsl_foundation::{Code, SourceIdentity};
use fsl_package::{
    BarePackage, BareSupply, NativeJoinFailure, PackageAdmissionRefusal, ReadIdentityRows,
    V2ReadLimits,
};
use fsl_replay::spine::{
    self, Call, CallOutcome, DependencyInput, DomainPackages, PackageEmissionLimits, ParseRequest,
    RunRefusal, SpineLimits,
};
use fsl_semantics::library::bundle::DefinitionCatalog;
use fsl_semantics::model::intake::ModelPackageInput;
use fsl_semantics::model::object_environment::ObjectEnvironment;

#[path = "../../examples/config-version/spine_unit.rs"]
mod config_version;

const CALL_LIMITS: ValueLimits = ValueLimits {
    integer_bits: 4096,
    decimal_digits: 4096,
    scale_expansion: 4096,
    text_input_bytes: 16_384,
    text_scalars: 4096,
    normalized_scalars: 4096,
    unit_edges: 4096,
    value_occurrences: 4096,
};

struct Seed {
    name: &'static str,
    function: &'static str,
    bytes: Vec<u8>,
    documents: ModelPackageInput,
}

type JoinedCall = Result<Result<CallOutcome, Box<RunRefusal>>, NativeJoinFailure>;
type ReadRun = Result<JoinedCall, PackageAdmissionRefusal>;

/// A prepared corpus for `fuzz/fuzz_targets/package_read.rs`.
pub struct PackageRead {
    seeds: Vec<Seed>,
}

impl PackageRead {
    /// Emit the scalar spine fixture and two repository examples once.
    ///
    /// # Errors
    /// Returns the actual fixture preparation stage when a seed stops compiling.
    pub fn prepare() -> Result<Self, String> {
        Ok(Self {
            seeds: vec![
                compile_seed(
                    "spine_run",
                    include_str!("../../tests/fixtures/spine-run.native"),
                    &[],
                    "seven",
                )?,
                compile_seed(
                    "config_version",
                    &config_version::unit_text(),
                    &[config_version::DOMAIN_PACKAGE.as_bytes()],
                    "sameIdentity",
                )?,
                compile_seed(
                    "checked_handoff",
                    include_str!("../../examples/checked-handoff/library.native"),
                    &[include_bytes!(
                        "../../examples/checked-handoff/model.semantic-ir.json"
                    )],
                    "Ready",
                )?,
            ],
        })
    }

    /// Mutate a seed or offer raw bytes, then read and call every admitted input.
    ///
    /// # Panics
    /// A reader/evaluator panic propagates to libFuzzer. A runtime-invariant
    /// outcome also panics, so it is a saved crash rather than an allowed refusal.
    pub fn exercise(&self, data: &[u8]) {
        let selector = data.first().copied().unwrap_or(0);
        let seed = &self.seeds[usize::from(data.get(1).copied().unwrap_or(0)) % self.seeds.len()];
        let payload = data.get(2..).unwrap_or_default();
        let bytes = mutate(&seed.bytes, selector % 6, payload);
        let _outcome = self.read_and_run(seed, &bytes);
    }

    fn read_and_run(&self, seed: &Seed, bytes: &[u8]) -> ReadRun {
        // This is the same reader/evidence/catalog entry as package_run's File
        // selection. It needs neither test-support nor an in-process graph.
        let evidence = fsl_package::checked_package_evidence(&seed.documents, &BTreeMap::new())
            .expect("the seed's fixed domain documents are valid");
        let limits = V2ReadLimits::bounded(16_777_216).with_artifact_bytes(1_048_576);
        let bounds = crate::route::bounds(crate::world::AMPLE);
        let storage = crate::route::builder();
        let package = match fsl_package::admit_checked_package_with_catalog(
            bytes,
            &evidence,
            &DefinitionCatalog::default(),
            limits,
            &bounds,
            &storage,
        ) {
            Ok(package) => package,
            Err(refusal) => {
                assert_ne!(
                    refusal.code,
                    Code::RuntimeInvariant,
                    "{}: {refusal:?}",
                    seed.name
                );
                return Err(refusal);
            }
        };
        // A production {file} selection has no handoff witness file: it joins
        // these empty supplied rows with declarations from the admitted nodes.
        let identities =
            ReadIdentityRows::of_rows(&package, Vec::new(), Vec::new(), Vec::new(), Vec::new());
        let bare = match BarePackage::new(&package)
            .with_canonical_bytes(bytes)
            .with_supply(
                BareSupply {
                    identities: &identities,
                    equality: None,
                },
                &bounds,
                &storage,
            ) {
            Ok(bare) => bare,
            Err(stop) => return Ok(Err(stop)),
        };
        let call = Call::new(
            seed.function.to_owned(),
            Vec::new(),
            CALL_LIMITS,
            SuppliedLimits::default(),
        );
        let outcome = spine::run_package(spine::PackageRun::new(
            &bare,
            &call,
            &ObjectEnvironment::default(),
            spine::PackageViews::Domain(DomainPackages {
                packages: &seed.documents,
                limits: SpineLimits::default().model,
            }),
            &Cancel::new(),
        ))
        .outcome;
        if let Err(refusal) = &outcome {
            assert_ne!(
                refusal.code(),
                Code::RuntimeInvariant,
                "{}: {refusal:?}",
                seed.name
            );
        }
        let category = match &outcome {
            Ok(value) => value.category(),
            Err(refusal) => refusal.category(),
        };
        assert_ne!(category.exit_code(), 30, "{}: {outcome:?}", seed.name);
        Ok(Ok(outcome))
    }
}

fn compile_seed(
    name: &'static str,
    source: &str,
    documents: &[&[u8]],
    function: &'static str,
) -> Result<Seed, String> {
    let bounds = crate::route::bounds(crate::world::AMPLE);
    let storage = crate::route::builder();
    let documents = fsl_model_intake::package_input(documents.iter().copied(), &bounds, &storage)
        .map_err(|error| format!("{name}: {error:?}"))?;
    let source_identity = SourceIdentity::new("fsl-bench", name);
    let limits = SpineLimits::default();
    let parsed = spine::parse(
        &ParseRequest {
            source: &source_identity,
            path: name,
            bytes: source.as_bytes(),
        },
        limits.source,
        bounds.cancel(),
    )
    .map_err(|error| format!("{name}: parse {error:?}"))?
    .into_value();
    let models = spine::select(&parsed, &documents, limits.model, &bounds, &storage)
        .map_err(|error| format!("{name}: select {error:?}"))?
        .into_value();
    let checked = spine::check(
        &parsed,
        fsl_replay::spine::UnitCheckOptions::new(
            name.to_owned(),
            &models,
            &DependencyInput::default(),
            limits,
            &bounds,
            &storage,
        ),
    )
    .map_err(|error| format!("{name}: check {error:?}"))?
    .into_value();
    let emitted = spine::package(
        &checked,
        PackageEmissionLimits::default(),
        bounds.cancel(),
    )
    .map_err(|error| format!("{name}: emit {error:?}"))?
    .into_value();
    Ok(Seed {
        name,
        function,
        bytes: emitted.package().bytes().to_vec(),
        documents,
    })
}

fn mutate(seed: &[u8], mode: u8, payload: &[u8]) -> Vec<u8> {
    let choice = usize::from(payload.first().copied().unwrap_or(0));
    match mode {
        0 => payload.to_vec(),
        1 => seed.to_vec(),
        2 => {
            let mut bytes = seed.to_vec();
            let offset = payload
                .iter()
                .take(4)
                .fold(0_usize, |n, b| n * 256 + usize::from(*b));
            let position = offset % bytes.len();
            bytes[position] ^= 1 << (payload.get(4).copied().unwrap_or(0) % 8);
            bytes
        }
        3 => {
            let end = payload
                .iter()
                .take(4)
                .fold(0_usize, |n, b| n * 256 + usize::from(*b));
            seed[..end % seed.len()].to_vec()
        }
        4 | 5 => {
            let mut value: serde_json::Value =
                serde_json::from_slice(seed).expect("emitted JSON seed");
            let fields = value
                .as_object_mut()
                .expect("package envelope is an object");
            let key = fields
                .keys()
                .nth(choice % fields.len())
                .expect("nonempty envelope")
                .clone();
            if mode == 4 {
                fields.remove(&key);
                canonical(&value)
            } else {
                // Keep both occurrences in the offered bytes: a map insertion
                // would overwrite the first and never exercise duplicate input.
                let section = serde_json::to_vec(fields.get(&key).expect("selected section"))
                    .expect("JSON section");
                let mut bytes = seed[..seed.len() - 1].to_vec();
                bytes.push(b',');
                bytes.extend(serde_json::to_vec(&key).expect("JSON key"));
                bytes.push(b':');
                bytes.extend(section);
                bytes.push(b'}');
                bytes
            }
        }
        _ => unreachable!("mode reduced modulo six"),
    }
}

fn canonical(value: &serde_json::Value) -> Vec<u8> {
    let bytes = serde_json::to_vec(value).expect("JSON seed mutation");
    let tree = filament_canonical::read(&bytes, 1_048_576).expect("bounded seed JSON");
    filament_canonical::to_vec(
        &tree,
        filament_semantic_value::semantic_node::IDENTITY_LIMITS,
    )
    .expect("seed mutation has a canonical encoding")
}

#[cfg(test)]
mod tests {
    use super::*;
    use fsl_replay::spine::CallValue;
    use ix_trace_rs::trace;

    #[trace("FR-027-AC-5", "FR-945-AC-1")]
    #[test]
    fn valid_seed_packages_are_read() {
        let reader = PackageRead::prepare().expect("repository seed examples compile");
        for seed in &reader.seeds {
            let outcome = reader
                .read_and_run(seed, &seed.bytes)
                .unwrap_or_else(|refusal| panic!("{}: {refusal:?}", seed.name))
                .unwrap_or_else(|stop| panic!("{}: {stop:?}", seed.name));
            if let Err(refusal) = outcome {
                assert_ne!(refusal.category().exit_code(), 30);
            }
        }
        let seed = &reader.seeds[0];
        let result = reader
            .read_and_run(seed, &seed.bytes)
            .expect("valid package reads")
            .expect("package-owned identities join")
            .expect("seven runs");
        let CallOutcome::Completed(CallValue::Integer(value)) = result else {
            panic!("{result:?}");
        };
        let bounds = crate::route::bounds(crate::world::AMPLE);
        let storage = crate::route::builder();
        let decimal = value
            .to_decimal_text(&bounds, &storage)
            .expect("the small integer renders within the fixture bounds");
        assert_eq!(decimal.as_str(), "7");
    }

    #[trace("FR-096-AC-9")]
    #[test]
    fn a_truncated_package_is_refused_typed() {
        let reader = PackageRead::prepare().expect("repository seed examples compile");
        let seed = &reader.seeds[0];
        let refusal = reader
            .read_and_run(seed, &seed.bytes[..seed.bytes.len() / 2])
            .expect_err("truncated JSON is refused");
        assert_eq!(refusal.code, Code::InvalidPackage);
        assert_eq!(refusal.pointer, None);
        assert_eq!(refusal.reader_failure, None);
    }

    #[trace("FR-096-AC-9", "FR-945-AC-1")]
    #[test]
    fn every_mutation_mode_reaches_the_reader() {
        let reader = PackageRead::prepare().expect("repository seed examples compile");
        for mode in 0..6 {
            for seed in 0..reader.seeds.len() {
                reader.exercise(&[mode, u8::try_from(seed).expect("three seeds"), 17, 3, 2, 1]);
            }
        }
    }
}
