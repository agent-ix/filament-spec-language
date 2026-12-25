// SPDX-License-Identifier: AGPL-3.0-or-later
//! Scratch (never committed): phase times by input size.
use super::*;
use crate::test_support::{EmitProbeEvent, EmissionProbe};
use std::time::Instant;

pub(super) fn emit_timed(label: &str, n: usize, package: &CheckedPackage) -> std::sync::Arc<Emission> {
    let start = Instant::now();
    let mut last = start;
    let mut observer = |event: EmitProbeEvent<'_>| match event {
        EmitProbeEvent::PhaseStarted(phase) => {
            let now = Instant::now();
            let gap = now.duration_since(last).as_millis();
            if gap > 20 { eprintln!("SCALE {label} {n} gap-before-{phase:?} {gap}"); }
            last = now;
        }
        EmitProbeEvent::PhaseFinished(phase) => {
            let now = Instant::now();
            eprintln!("SCALE {label} {n} {phase:?} {}", now.duration_since(last).as_millis());
            last = now;
        }
        _ => {}
    };
    let probe = std::cell::RefCell::new(EmissionProbe::new(&mut observer));
    let limits = large_ceiling().with_output_bytes(1 << 33);
    let emission = crate::emit(package, &crate::EmitRequest::new(limits).probe(&probe));
    drop(probe);
    eprintln!("SCALE {label} {n} EMIT-TOTAL {} (tail {})", start.elapsed().as_millis(), last.elapsed().as_millis());
    let emission = emission.unwrap_or_else(|refusal| panic!("{label}: {refusal:?}"));
    use std::hash::{Hash, Hasher};
    let mut hash = std::collections::hash_map::DefaultHasher::new();
    emission.package().bytes().hash(&mut hash);
    eprintln!("SCALE {label} {n} BYTES {} HASH {:016x}", emission.package().bytes().len(), hash.finish());
    emission
}

fn sizes() -> Vec<usize> {
    std::env::var("IX_BUILD_SCALE").unwrap_or_else(|_| "500,1000".into())
        .split(',').map(|n| n.parse().unwrap()).collect()
}
fn labels() -> String {
    std::env::var("IX_BUILD_LABELS").unwrap_or_else(|_| "cycle,sum,else if,let,projection".into())
}

#[test]
fn scratch_scaling() {
    std::thread::Builder::new().stack_size(64 << 20).spawn(|| {
        for label in labels().split(',') {
            for n in sizes() {
                let at = Instant::now();
                let package = match label {
                    "cycle" => {
                        let text = protocol_recursion::mixed_cycle_text(n, false);
                        let (graph, _) = protocol_recursion::checked_large_text(
                            &text, CheckingLimits::new(500_000).with_input_bytes(8_000_000));
                        CheckedPackage::link(graph)
                    }
                    "projection" => {
                        let function = format!(
                            "function f using v(x: Integer): Integer pure {{ {}x }}\n", "x + ".repeat(n - 1));
                        protocol_locations::scratch_checked(
                            protocol_locations::with_deep_control(&function, "f(dm.count + 1) >= 1"))
                    }
                    _ => {
                        let declarations = deep_bodies::deep_declarations(&deep_bodies::deep_source_at(label, n));
                        eprintln!("SCALE {label} {n} PARSE {}", at.elapsed().as_millis());
                        CheckedPackage::link(declarations.check(CheckMode::Linked,
                            CheckingLimits::new(u64::MAX).with_input_bytes(u64::MAX),
                            &fsl_semantics::check::test_support::ZeroRewardEvaluator).unwrap())
                    }
                };
                eprintln!("SCALE {label} {n} PARSE+CHECK {}", at.elapsed().as_millis());
                let emission = emit_timed(label, n, &package);
                let at = Instant::now();
                let value = wire(&emission);
                eprintln!("SCALE {label} {n} TEST-JSON {}", at.elapsed().as_millis());
                let at = Instant::now();
                drop((value, emission, package));
                eprintln!("SCALE {label} {n} DROP {}", at.elapsed().as_millis());
            }
        }
    }).unwrap().join().unwrap();
}
