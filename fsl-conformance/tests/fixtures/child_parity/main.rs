// SPDX-License-Identifier: AGPL-3.0-or-later
//! Independently execute the checked increment fixture in an OS child.

mod frame;

use std::io;

use filament_exact::{Bounds, Cancel, Integer, Value};
use filament_semantic_value::declaration::{TypeEnvironment, TypeEnvironmentLimits};
use fsl_foundation::eval_storage::EvalStorage;
use fsl_foundation::identity_text::WireLimits;
use fsl_foundation::value_wire::ValueWireContext;

fn main() -> io::Result<()> {
    let wrong = match std::env::args().nth(1).as_deref() {
        Some("correct") => false,
        Some("wrong") => true,
        _ => return Err(io::Error::other("expected fixture mode")),
    };
    let bounds = Bounds::new(
        fsl_foundation::setting::default_value_limits(),
        Cancel::new(),
    );
    let storage = EvalStorage::defaults();
    let limits = WireLimits::new(&bounds, storage.builder().budget());
    let types = TypeEnvironment::bounded(
        [],
        [],
        TypeEnvironmentLimits::default(),
        limits.bounds,
        limits.storage,
    )
    .expect("empty fixture type environment");
    let value = frame::read(io::stdin().lock(), ValueWireContext::new(&types, limits))?;
    let input = match value {
        Value::Integer(integer) => integer.to_u64().filter(|value| *value <= 9),
        _ => None,
    }
    .ok_or_else(|| io::Error::other("expected a fixture argument in 0..=9"))?;
    let result = input + 1 + u64::from(wrong && input == 4);
    frame::write(
        io::stdout().lock(),
        &Value::Integer(Integer::from(result)),
        limits,
    )
}
