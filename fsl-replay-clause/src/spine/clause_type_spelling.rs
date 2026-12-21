// SPDX-License-Identifier: AGPL-3.0-or-later
/// The checker's spelling of a declared result type. An `Int` interval's
/// bounds are spelled under the route's bounds and storage; a stop is the
/// caller's to carry.
fn checker_type_spelling(
    value_type: &ValueType,
    ctx: &EvalContext<'_>,
) -> Result<String, filament_exact::Stop> {
    Ok(match value_type {
        ValueType::Boolean => "Boolean".to_owned(),
        ValueType::Integer => "Integer".to_owned(),
        ValueType::Int(interval) => {
            let lower = interval
                .lower()
                .to_decimal_text(ctx.bounds(), ctx.builder())?;
            let upper = interval
                .upper()
                .to_decimal_text(ctx.bounds(), ctx.builder())?;
            format!("Int[{lower}, {upper}]")
        }
        _ => "unknown".to_owned(),
    })
}
