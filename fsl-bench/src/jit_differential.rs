// SPDX-License-Identifier: AGPL-3.0-or-later
//! QSL-1958: bounded generated-unit parity between the interpreter and JIT.

use filament_exact::{
    Bounds, Cancel, Integer, Outcome, StorageBudget, StorageClass, Value, ValueLimits,
};
use filament_semantic_value::checking::{CheckMode, CheckingLimits};
use filament_semantic_value::supplied_stop::{SuppliedLimits, SuppliedRun};
use fsl_eval::context::{EvalContext, StorageSettings};
use fsl_eval::execution::{
    EntrySelection, ExecutionBackend, PrepareLimits, PreparedCall, PreparedEntries,
};
use fsl_eval::value::{CheckedPackageEvaluation, S6aRewardEvaluator};
use fsl_foundation::{QualifiedName, SourceIdentity};
use fsl_jit::Jit;
use fsl_package::CheckedPackage;
use fsl_semantics::check::PackageDeclarations;
use fsl_semantics::model::object_environment::ObjectEnvironment;

const VALUE_LIMITS: ValueLimits = ValueLimits {
    integer_bits: 1 << 16,
    decimal_digits: 1 << 16,
    scale_expansion: 1 << 16,
    text_input_bytes: 1 << 20,
    text_scalars: 1 << 20,
    normalized_scalars: 1 << 20,
    unit_edges: 1 << 20,
    value_occurrences: 1 << 20,
};
const STORAGE_BYTES: u64 = 1 << 31;
const STORAGE_SETTINGS: StorageSettings = StorageSettings {
    builder: "storage.builder_bytes",
    pending: "storage.session_bytes",
};

#[derive(Debug, Eq, PartialEq)]
struct Summary {
    outcome: String,
    value: Option<String>,
    location: Option<String>,
    losses: String,
    peak_live_occurrences: u64,
    stop: Option<String>,
    admission_charge: u64,
    conversion_charge: u64,
}

/// Compare a generated input on the interpreter and JIT. Unsupported JIT
/// entries are excluded; every prepared entry must agree on its typed result,
/// locus, losses, stop record and supplied-value charges.
pub fn fuzz(data: &[u8]) {
    let input = Generated::from_bytes(data);
    let package = checked_package(&input.source);
    let cancel = Cancel::new();
    let name = QualifiedName::unqualified("generated", &input.name_bounds, &input.name_storage)
        .expect("the generated entry name is valid");
    let entries = [EntrySelection::function(name.clone())];
    let prepared = Jit
        .prepare(&package, &entries, &PrepareLimits::default(), &cancel)
        .expect("JIT preparation returns a typed result");
    if !prepared.unsupported().is_empty() {
        return;
    }

    let interpreted = run(&package, None, &name, &input.arguments);
    let jitted = run(&package, Some(&prepared), &name, &input.arguments);
    assert_eq!(interpreted, jitted, "source: {}", input.source);
}

/// Run a deliberately wrong JIT result through the same comparison used by
/// the fuzz target. The unit test uses a fixed seed to prove the oracle finds
/// this controlled mutant.
#[cfg(test)]
fn mutant_is_detected(data: &[u8]) {
    let input = Generated::from_bytes(data);
    let package = checked_package(&input.source);
    let cancel = Cancel::new();
    let name = QualifiedName::unqualified("generated", &input.name_bounds, &input.name_storage)
        .expect("the generated entry name is valid");
    let entries = [EntrySelection::function(name.clone())];
    let prepared = Jit
        .prepare(&package, &entries, &PrepareLimits::default(), &cancel)
        .expect("JIT preparation returns a typed result");
    assert!(
        prepared.unsupported().is_empty(),
        "seed must be JIT supported"
    );
    let expected = run(&package, None, &name, &input.arguments);
    let mut wrong = run(&package, Some(&prepared), &name, &input.arguments);
    wrong.value = Some("deliberately-wrong-backend-value".to_owned());
    assert_ne!(expected, wrong, "the oracle must find the seeded mutant");
}

struct Generated {
    source: String,
    arguments: Vec<Value>,
    name_bounds: Bounds,
    name_storage: StorageBudget,
}

impl Generated {
    fn from_bytes(data: &[u8]) -> Self {
        let signed = |index: usize| {
            let byte = data.get(index).copied().unwrap_or(0);
            i64::from(byte % 63) - 31
        };
        let a = signed(0);
        let b = i64::from(data.get(1).copied().unwrap_or(1) % 31) + 1;
        let selector = data.get(2).copied().unwrap_or(0) % 8;
        let expression = match selector {
            0 => "a + b",
            1 => "a - b",
            2 => "a * b",
            3 => "a div 1",
            4 => "a mod b",
            5 => "-a",
            6 => "if a > 0 then a else -a",
            _ => "helper(a) * b",
        };
        let helper = if selector == 7 {
            "function helper using v(x: Int[-31, 31]): Integer pure { x + 1 }\n"
        } else {
            ""
        };
        let source = format!(
            "language \"ix:native\" edition \"1-draft\";\n\
             profile v = \"filament.value.complete/v1\";\n\
             profile law = \"filament.value.integer-division.euclidean/v1\";\n\
             {helper}function generated using v(a: Int[-31, 31], b: Int[1, 31]): Integer pure {{ {expression} }}\n"
        );
        Self {
            source,
            arguments: vec![
                Value::Integer(Integer::from(a)),
                Value::Integer(Integer::from(b)),
            ],
            name_bounds: Bounds::new(VALUE_LIMITS, Cancel::new()),
            name_storage: StorageBudget::new(StorageClass::Workspace, STORAGE_BYTES),
        }
    }
}

fn checked_package(source: &str) -> CheckedPackage {
    let bounds = Bounds::new(VALUE_LIMITS, Cancel::new());
    let storage = StorageBudget::new(StorageClass::Workspace, STORAGE_BYTES);
    let parser = fsl_cst::ParserContext::new();
    let parsed = fsl_cst::parse(
        &parser,
        SourceIdentity::new("agent-ix", "fsl-jit-differential"),
        "generated.native",
        source.as_bytes(),
        fsl_cst::SyntaxLimits::default()
            .with_tokens(1 << 16)
            .with_nodes(1 << 18)
            .with_source_bytes(1 << 20)
            .with_steps(1 << 24),
    )
    .expect("bounded generated source parses");
    assert!(
        parsed.is_admissible(),
        "{}\n{:?}",
        source,
        parsed.diagnostics()
    );
    let unit = fsl_forms::build_unit(&parsed).expect("generated syntax builds a unit");
    let declarations = PackageDeclarations::assemble(
        parsed.source().reference().clone(),
        "fsl-jit-differential".to_owned(),
        unit,
        fsl_semantics::model::intake::SelectedModels::default(),
        Vec::new(),
        &bounds,
        &storage,
    )
    .expect("generated unit assembles");
    let checked = declarations
        .check(
            CheckMode::Linked,
            CheckingLimits::default()
                .with_nodes(1 << 20)
                .with_input_bytes(1 << 20),
            &S6aRewardEvaluator,
        )
        .expect("generated unit checks");
    CheckedPackage::link(checked)
}

fn run(
    package: &CheckedPackage,
    prepared: Option<&fsl_jit::PreparedJit<'_>>,
    name: &QualifiedName,
    arguments: &[Value],
) -> Summary {
    let bounds = Bounds::new(VALUE_LIMITS, Cancel::new());
    let storage = StorageBudget::new(StorageClass::Workspace, STORAGE_BYTES);
    let copied: Vec<_> = arguments
        .iter()
        .map(|value| {
            value
                .checked_copy(&bounds, &storage)
                .expect("argument copies")
        })
        .collect();
    let mut supplied = SuppliedRun::new(
        SuppliedLimits::default(),
        bounds.clone(),
        StorageBudget::new(StorageClass::Builder, STORAGE_BYTES),
    )
    .expect("supplied run starts");
    let mut context = EvalContext::route_root(
        &bounds,
        filament_eval::StorageLimits {
            pending_bytes: STORAGE_BYTES,
            builder_bytes: STORAGE_BYTES,
        },
        STORAGE_SETTINGS,
    );
    let result = if let Some(prepared) = prepared {
        prepared.call(PreparedCall {
            entry: name,
            arguments: &copied,
            environment: &ObjectEnvironment::default(),
            limits: &fsl_eval::execution::CallLimits {
                session: filament_eval::SessionLimits::default(),
            },
            ctx: &mut context,
            run: &mut supplied,
            cancel: bounds.cancel(),
        })
    } else {
        package.call_supplied(
            name,
            copied,
            &ObjectEnvironment::default(),
            &mut context,
            &mut supplied,
        )
    };
    match result {
        Ok(evaluation) => {
            let value = match &evaluation.outcome {
                filament_eval::FamilyOutcome::Evaluated(Outcome::Completed(value)) => {
                    Some(value_spelling(value, &bounds, &storage))
                }
                _ => None,
            };
            Summary {
                outcome: format!("{:?}", evaluation.outcome),
                value,
                location: evaluation.location.map(|location| format!("{location:?}")),
                losses: format!("{:?}", evaluation.losses),
                peak_live_occurrences: evaluation.peak_live_occurrences,
                stop: evaluation.stop.map(|record| format!("{record:?}")),
                admission_charge: supplied.admission_spent(),
                conversion_charge: supplied.conversion_spent(),
            }
        }
        Err(failure) => Summary {
            outcome: format!("call-failure:{failure:?}"),
            value: None,
            location: None,
            losses: String::new(),
            peak_live_occurrences: 0,
            stop: None,
            admission_charge: supplied.admission_spent(),
            conversion_charge: supplied.conversion_spent(),
        },
    }
}

fn value_spelling(value: &Value, bounds: &Bounds, storage: &StorageBudget) -> String {
    match value {
        Value::Boolean(value) => format!("Boolean({value})"),
        Value::Integer(value) => format!(
            "Integer({})",
            value
                .to_decimal_text(bounds, storage)
                .expect("integer spells")
                .as_str()
        ),
        value => format!("{value:?}"),
    }
}

#[cfg(test)]
mod tests {
    use super::{fuzz, mutant_is_detected};

    #[test]
    fn seeded_input_agrees() {
        fuzz(b"120\n");
    }

    #[test]
    fn seeded_wrong_backend_is_detected() {
        mutant_is_detected(b"120\n");
    }

    #[test]
    fn every_selector_agrees() {
        for selector in 0..8 {
            fuzz(&[17, 3, selector]);
        }
    }
}
