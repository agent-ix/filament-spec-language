// SPDX-License-Identifier: AGPL-3.0-or-later
fn checker_type_spelling(value_type: &ValueType) -> String {
    match value_type {
        ValueType::Boolean => "Boolean".to_owned(),
        ValueType::Integer => "Integer".to_owned(),
        ValueType::Int(interval) => {
            format!("Int[{}, {}]", interval.lower(), interval.upper())
        }
        _ => "unknown".to_owned(),
    }
}
