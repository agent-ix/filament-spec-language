// SPDX-License-Identifier: AGPL-3.0-or-later
//! Compare prepared backends on the same checked entry and borrowed arguments.

use filament_eval::{Evaluation, SessionLimits};
use filament_exact::{Cancel, Integer, Value};
use filament_semantic_value::supplied_stop::{SuppliedLimits, SuppliedRun};
use fsl_bench::{
    check,
    kernel::{KernelCase, KernelKind},
    route,
};
use fsl_eval::execution::{
    CallLimits, EntrySelection, ExecutionBackend, Interpreter, PrepareLimits, PreparedCall,
    PreparedEntries,
};
use fsl_foundation::QualifiedName;
use fsl_jit::Jit;
use fsl_semantics::model::object_environment::ObjectEnvironment;
use std::time::Instant;

fn recursion(mutual: bool) -> fsl_package::CheckedPackage {
    let body = if mutual {
        "function kernel using v(n: Int[0,1000000]): Boolean pure decreases(n) {
             if n = 0 then true else odd(n - 1)
         }
         function odd using v(n: Int[0,1000000]): Boolean pure decreases(n) {
             if n = 0 then false else kernel(n - 1)
         }"
    } else {
        "function kernel using v(n: Int[0,1000000]): Int[0,1000000] pure decreases(n) {
             if n = 0 then 0 else kernel(n - 1)
         }"
    };
    let text = format!("language \"ix:native\" edition \"1-draft\";\nprofile v = \"filament.value.complete/v1\";\n{body}");
    let parsed = fsl_cst::parse(
        &fsl_cst::ParserContext::new(),
        fsl_foundation::SourceIdentity::new("bench", "recursion"),
        "recursion.native",
        text.as_bytes(),
        fsl_cst::SyntaxLimits::default(),
    )
    .expect("recursion parses");
    let unit = fsl_forms::build_unit(&parsed).expect("recursion forms");
    let declarations = fsl_semantics::check::PackageDeclarations::assemble(
        parsed.source().reference().clone(),
        "recursion".to_owned(),
        unit,
        fsl_semantics::model::intake::SelectedModels::default(),
        Vec::new(),
        &route::bounds(check::SCALAR_UNLIMITED),
        &route::builder(),
    )
    .expect("recursion assembles");
    fsl_package::CheckedPackage::link(check::check(declarations).expect("recursion checks"))
}

#[ix_trace_rs::string_edge]
fn main() -> Result<(), String> {
    let mut args = std::env::args().skip(1);
    let axis = args
        .next()
        .ok_or("expected chain, bounded, mutual, sum, compare or fold")?;
    let size = args
        .next()
        .and_then(|s| s.parse::<usize>().ok())
        .filter(|n| *n > 0)
        .ok_or("expected positive size")?;
    let recursive = matches!(axis.as_str(), "bounded" | "mutual");
    let case = if axis == "chain" || recursive {
        None
    } else {
        Some(KernelCase::new(
            KernelKind::ALL
                .into_iter()
                .find(|k| k.name() == axis)
                .ok_or("unknown kernel")?,
            size,
        ))
    };
    let chain;
    let depth = [Value::Integer(Integer::from(
        i64::try_from(size).map_err(|_| "size exceeds i64")?,
    ))];
    let five = [Value::Integer(Integer::from(5_i64))];
    let (package, arguments, name) = if let Some(k) = &case {
        (&k.package, k.arguments.as_slice(), "kernel")
    } else if recursive {
        chain = recursion(axis == "mutual");
        (&chain, depth.as_slice(), "kernel")
    } else {
        chain = check::linked_chain(size);
        (&chain, five.as_slice(), "f0")
    };
    let bounds = route::bounds(check::SCALAR_UNLIMITED);
    let name = QualifiedName::unqualified(name, &bounds, &route::builder()).expect("fixture name");
    let mut selection = vec![EntrySelection::function(name.clone())];
    if axis == "mutual" {
        selection.push(EntrySelection::function(
            QualifiedName::unqualified("odd", &bounds, &route::builder()).expect("fixture name"),
        ));
    }
    let environment = ObjectEnvironment::default();
    let limits = CallLimits {
        session: SessionLimits::default(),
    };
    let sample = |backend: &dyn PreparedEntries| -> Result<(u128, u64, u64, u64), String> {
        let bounds = route::bounds(check::SCALAR_UNLIMITED);
        let mut ctx = route::root(&bounds);
        let mut run = SuppliedRun::new(SuppliedLimits::default(), bounds.clone(), route::builder())
            .expect("fresh run");
        let start = Instant::now();
        let value: Evaluation = backend
            .call(PreparedCall {
                entry: &name,
                arguments,
                environment: &environment,
                limits: &limits,
                ctx: &mut ctx,
                run: &mut run,
                cancel: bounds.cancel(),
            })
            .map_err(|e| format!("{e:?}"))?;
        let ns = start.elapsed().as_nanos();
        use filament_eval::FamilyOutcome::Evaluated;
        use filament_exact::Outcome::Completed;
        let valid = match (&*axis, &value.outcome) {
            ("mutual", Evaluated(Completed(Value::Boolean(b)))) => *b == size.is_multiple_of(2),
            ("bounded", Evaluated(Completed(Value::Integer(v)))) => *v == Integer::from(0_i64),
            ("chain", _) => check::completed_with_five(&value),
            _ => case
                .as_ref()
                .is_some_and(|k| k.matches_rust_reference(&value)),
        };
        if !valid || !value.losses.is_empty() || value.stop.is_some() {
            return Err(format!("wrong result: {:?}", value.outcome));
        }
        Ok((
            ns,
            value.peak_live_occurrences,
            ctx.builder().live(),
            ctx.pending().live(),
        ))
    };
    let limits = PrepareLimits::default();
    let cancel = Cancel::new();
    if let Some(mode) = args.next() {
        if mode != "limits" || args.next().is_some() {
            return Err("only optional argument is limits".into());
        }
        // Keep admission experiments out of timing and high-water RSS rows.
        for (setting, mut high) in [
            ("compile_steps", limits.compile_steps),
            ("code_bytes", limits.code_bytes),
        ] {
            let mut low = 0;
            loop {
                let value = low + (high - low) / 2;
                let mut trial = limits;
                if setting == "compile_steps" {
                    trial.compile_steps = value;
                } else {
                    trial.code_bytes = value;
                }
                match Jit.prepare(package, &selection, &trial, &cancel) {
                    Ok(p) if p.unsupported().is_empty() => high = value,
                    Ok(p) => return Err(format!("unsupported: {:?}", p.unsupported())),
                    Err(fsl_eval::execution::PrepareFailure::Limit(_)) if value < high => {
                        low = value + 1
                    }
                    Err(error) => return Err(format!("{error:?}")),
                }
                if low == high && value == high {
                    println!("axis={axis} size={size} {setting}={high}");
                    break;
                }
            }
        }
        return Ok(());
    }
    let start = Instant::now();
    let interpreter = Interpreter
        .prepare(package, &selection, &limits, &cancel)
        .map_err(|e| format!("{e:?}"))?;
    let ip = start.elapsed().as_nanos();
    let first_i = sample(&interpreter)?;
    let start = Instant::now();
    let jit = Jit
        .prepare(package, &selection, &limits, &cancel)
        .map_err(|e| format!("{e:?}"))?;
    let jp = start.elapsed().as_nanos();
    if !jit.unsupported().is_empty() {
        return Err(format!("unsupported: {:?}", jit.unsupported()));
    }
    let first_j = sample(&jit)?;
    let mut i = Vec::new();
    let mut j = Vec::new();
    for n in 0..51 {
        if n % 2 == 0 {
            i.push(sample(&interpreter)?);
            j.push(sample(&jit)?);
        } else {
            j.push(sample(&jit)?);
            i.push(sample(&interpreter)?);
        }
    }
    i.sort_unstable();
    j.sort_unstable();
    println!("axis={axis} size={size} interp_prepare_ns={ip} jit_prepare_ns={jp} interp_first_ns={} jit_first_ns={} interp_ns={} jit_ns={} interp_peak_live={} jit_peak_live={} interp_builder_live={} jit_builder_live={} interp_pending_live={} jit_pending_live={} valid=true",first_i.0,first_j.0,i[25].0,j[25].0,first_i.1,first_j.1,first_i.2,first_j.2,first_i.3,first_j.3);
    Ok(())
}
