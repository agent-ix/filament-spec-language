// SPDX-License-Identifier: AGPL-3.0-or-later
//! The shared FR-331 usage spelling over the actual native counters.

use super::DiagnosticUsage;
use crate::scalar_wire::U64String;
use core::fmt;
use ix_trace_rs::implements;
use serde::de::{Error, MapAccess, Visitor};
use serde::ser::SerializeStruct;
use serde::{Deserialize, Deserializer, Serialize, Serializer};

impl Serialize for DiagnosticUsage {
    #[implements("FSpec-FR-331-AC-79")]
    fn serialize<S: Serializer>(&self, serializer: S) -> Result<S::Ok, S::Error> {
        let mut fields = serializer.serialize_struct("DiagnosticUsage", 2)?;
        fields.serialize_field("work_units", &U64String(self.work_units))?;
        fields.serialize_field("retained_bytes", &U64String(self.retained_bytes))?;
        fields.end()
    }
}

impl<'de> Deserialize<'de> for DiagnosticUsage {
    #[implements("FSpec-FR-331-AC-79")]
    fn deserialize<D: Deserializer<'de>>(decoder: D) -> Result<Self, D::Error> {
        #[derive(Deserialize)]
        #[serde(field_identifier, rename_all = "snake_case")]
        enum Field {
            WorkUnits,
            RetainedBytes,
        }

        struct Fields;

        impl<'de> Visitor<'de> for Fields {
            type Value = DiagnosticUsage;

            fn expecting(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
                formatter.write_str("the closed diagnostic usage object")
            }

            #[implements("FSpec-FR-331-AC-79")]
            fn visit_map<A: MapAccess<'de>>(self, mut map: A) -> Result<Self::Value, A::Error> {
                let mut work_units = None;
                let mut retained_bytes = None;
                while let Some(field) = map.next_key()? {
                    match field {
                        Field::WorkUnits => {
                            if work_units.is_some() {
                                return Err(A::Error::duplicate_field("work_units"));
                            }
                            work_units = Some(map.next_value::<U64String>()?.0);
                        }
                        Field::RetainedBytes => {
                            if retained_bytes.is_some() {
                                return Err(A::Error::duplicate_field("retained_bytes"));
                            }
                            retained_bytes = Some(map.next_value::<U64String>()?.0);
                        }
                    }
                }
                Ok(DiagnosticUsage {
                    work_units: work_units.ok_or_else(|| A::Error::missing_field("work_units"))?,
                    retained_bytes: retained_bytes
                        .ok_or_else(|| A::Error::missing_field("retained_bytes"))?,
                })
            }
        }

        decoder.deserialize_map(Fields)
    }
}

#[cfg(test)]
mod tests {
    use super::DiagnosticUsage;
    #[cfg(target_has_atomic = "64")]
    use crate::budget::DiagnosticBudget;
    use alloc::string::ToString;
    #[cfg(target_has_atomic = "64")]
    use filament_exact::{Cancel, Charge, ChargePoint, Integer};
    use ix_trace_rs::trace;
    use serde_json::json;

    #[trace("FR-226-AC-13", "FSpec-FR-331-AC-79")]
    #[test]
    fn diagnostic_usage_preserves_actual_native_zero_and_max_charges() {
        for count in [0, u64::MAX] {
            let native = DiagnosticUsage {
                work_units: count,
                retained_bytes: count,
            };
            #[cfg(target_has_atomic = "64")]
            {
                let owner = DiagnosticBudget::new(
                    count,
                    crate::budget::tests::accounting(count),
                    &Cancel::new(),
                );
                owner.retain(count).expect("exact retained boundary");
                owner
                    .charge(Charge::new(ChargePoint::CollectionVisit).work(Integer::from(count)))
                    .expect("exact work boundary");
                assert!(owner.retain(1).is_err(), "no retained-byte overshoot");
                assert!(owner
                    .charge(Charge::new(ChargePoint::CollectionVisit).work(Integer::one()))
                    .is_err());
                assert_eq!(owner.usage(), native);
            }
            let written = serde_json::to_value(native).expect("usage writes");
            assert_eq!(
                written,
                json!({"work_units": count.to_string(), "retained_bytes": count.to_string()})
            );
            assert_eq!(
                serde_json::from_value::<DiagnosticUsage>(written).expect("shared reader"),
                native
            );
        }
    }

    #[trace("FSpec-FR-331-AC-79")]
    #[test]
    fn diagnostic_usage_reader_refuses_missing_extra_duplicate_and_noncanonical_members() {
        let valid =
            json!({"work_units":"9007199254740993", "retained_bytes":"18446744073709551615"});
        let admitted: DiagnosticUsage = serde_json::from_value(valid.clone()).expect("exact u64s");
        assert_eq!(admitted.work_units, 9_007_199_254_740_993);
        assert_eq!(admitted.retained_bytes, u64::MAX);
        for field in ["work_units", "retained_bytes"] {
            for invalid in [
                json!(0),
                json!(null),
                json!(false),
                json!([]),
                json!({}),
                json!("-1"),
                json!("+1"),
                json!("00"),
                json!("1.0"),
                json!("1e0"),
                json!("18446744073709551616"),
            ] {
                let mut changed = valid.clone();
                changed[field] = invalid;
                assert!(
                    serde_json::from_value::<DiagnosticUsage>(changed).is_err(),
                    "{field}"
                );
            }
            let mut changed = valid.clone();
            changed.as_object_mut().unwrap().remove(field);
            assert!(
                serde_json::from_value::<DiagnosticUsage>(changed).is_err(),
                "{field}"
            );
            let written = serde_json::to_string(&valid).unwrap();
            let member = alloc::format!("\"{field}\":");
            let repeated = alloc::format!("\"{field}\":\"0\",\"{field}\":");
            let duplicate = written.replacen(&member, &repeated, 1);
            assert!(
                serde_json::from_str::<DiagnosticUsage>(&duplicate).is_err(),
                "{field}"
            );
        }
        for invalid in [
            json!(["0", "0"]),
            json!(null),
            json!({"work_units":"0", "retained_bytes":"0", "unknown":"0"}),
        ] {
            assert!(serde_json::from_value::<DiagnosticUsage>(invalid).is_err());
        }
    }
}
