// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-331's lossless tagged encoding of the original native admission path.

use alloc::borrow::Cow;
use alloc::string::String;
use alloc::vec::Vec;
use core::fmt;
use filament_semantic_value::admission::PathStep;
use ix_trace_rs::implements;
use serde::de::{Error, MapAccess, SeqAccess, Visitor};
use serde::ser::{SerializeSeq, SerializeStruct};
use serde::{Deserialize, Deserializer, Serialize, Serializer};

use crate::scalar_wire::U64String;

/// The original ordered admission path in FR-331's diagnostic spelling.
///
/// This is an adapter over the native path, not a pointer or display string.
/// Writers may borrow it without cloning; readers own the same native steps.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct AdmissionPath<'a>(Cow<'a, [PathStep]>);

impl<'a> From<&'a [PathStep]> for AdmissionPath<'a> {
    fn from(path: &'a [PathStep]) -> Self {
        Self(Cow::Borrowed(path))
    }
}

impl From<Vec<PathStep>> for AdmissionPath<'static> {
    fn from(path: Vec<PathStep>) -> Self {
        Self(Cow::Owned(path))
    }
}

impl AdmissionPath<'_> {
    /// The original steps, in their native order.
    pub fn steps(&self) -> &[PathStep] {
        &self.0
    }

    /// Move the read native path into its owning admission record.
    pub fn into_steps(self) -> Vec<PathStep> {
        self.0.into_owned()
    }
}

impl Serialize for AdmissionPath<'_> {
    #[implements("FSpec-FR-331-AC-80")]
    fn serialize<S: Serializer>(&self, serializer: S) -> Result<S::Ok, S::Error> {
        let mut sequence = serializer.serialize_seq(Some(self.0.len()))?;
        for step in self.0.iter() {
            sequence.serialize_element(&Step(Cow::Borrowed(step)))?;
        }
        sequence.end()
    }
}

impl<'de> Deserialize<'de> for AdmissionPath<'_> {
    #[implements("FSpec-FR-331-AC-80")]
    fn deserialize<D: Deserializer<'de>>(decoder: D) -> Result<Self, D::Error> {
        struct Path;
        impl<'de> Visitor<'de> for Path {
            type Value = AdmissionPath<'static>;

            fn expecting(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
                formatter.write_str("an ordered array of native admission path steps")
            }

            #[implements("FSpec-FR-331-AC-80")]
            fn visit_seq<A: SeqAccess<'de>>(
                self,
                mut sequence: A,
            ) -> Result<Self::Value, A::Error> {
                let mut path = Vec::new();
                while let Some(step) = sequence.next_element::<Step<'_>>()? {
                    path.push(step.0.into_owned());
                }
                Ok(AdmissionPath(Cow::Owned(path)))
            }
        }
        decoder.deserialize_seq(Path)
    }
}

/// One adapter used by both writer and reader, retaining the native variant.
struct Step<'a>(Cow<'a, PathStep>);

impl Serialize for Step<'_> {
    #[implements("FSpec-FR-331-AC-80")]
    fn serialize<S: Serializer>(&self, serializer: S) -> Result<S::Ok, S::Error> {
        let length = if matches!(self.0.as_ref(), PathStep::OptionValue) {
            1
        } else {
            2
        };
        let mut fields = serializer.serialize_struct("DiagnosticAdmissionPathStep", length)?;
        match self.0.as_ref() {
            PathStep::Field(name) => {
                fields.serialize_field("tag", "field")?;
                fields.serialize_field("name", name)?;
            }
            PathStep::OptionValue => fields.serialize_field("tag", "option_value")?,
            PathStep::Index(index) => {
                fields.serialize_field("tag", "index")?;
                let index = u64::try_from(*index).map_err(serde::ser::Error::custom)?;
                fields.serialize_field("index", &U64String(index))?;
            }
        }
        fields.end()
    }
}

impl<'de> Deserialize<'de> for Step<'_> {
    #[implements("FSpec-FR-331-AC-80")]
    fn deserialize<D: Deserializer<'de>>(decoder: D) -> Result<Self, D::Error> {
        #[derive(Deserialize)]
        #[serde(field_identifier, rename_all = "snake_case")]
        enum Field {
            Tag,
            Name,
            Index,
        }

        #[derive(Deserialize)]
        #[serde(rename_all = "snake_case")]
        enum Tag {
            Field,
            OptionValue,
            Index,
        }

        struct Fields;
        impl<'de> Visitor<'de> for Fields {
            type Value = Step<'static>;

            fn expecting(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
                formatter.write_str("a closed tagged native admission path step")
            }

            #[implements("FSpec-FR-331-AC-80")]
            fn visit_map<A: MapAccess<'de>>(self, mut map: A) -> Result<Self::Value, A::Error> {
                let mut tag = None;
                let mut name = None;
                let mut index = None;
                while let Some(field) = map.next_key()? {
                    match field {
                        Field::Tag => {
                            if tag.is_some() {
                                return Err(A::Error::duplicate_field("tag"));
                            }
                            tag = Some(map.next_value::<Tag>()?);
                        }
                        Field::Name => {
                            if name.is_some() {
                                return Err(A::Error::duplicate_field("name"));
                            }
                            name = Some(map.next_value::<String>()?);
                        }
                        Field::Index => {
                            if index.is_some() {
                                return Err(A::Error::duplicate_field("index"));
                            }
                            index = Some(map.next_value::<U64String>()?.0);
                        }
                    }
                }
                let step = match tag.ok_or_else(|| A::Error::missing_field("tag"))? {
                    Tag::Field if index.is_none() => {
                        PathStep::Field(name.ok_or_else(|| A::Error::missing_field("name"))?)
                    }
                    Tag::OptionValue if name.is_none() && index.is_none() => PathStep::OptionValue,
                    Tag::Index if name.is_none() => {
                        let index = index.ok_or_else(|| A::Error::missing_field("index"))?;
                        PathStep::Index(usize::try_from(index).map_err(A::Error::custom)?)
                    }
                    Tag::Field | Tag::OptionValue | Tag::Index => {
                        return Err(A::Error::custom(
                            "member is not owned by this path-step tag",
                        ));
                    }
                };
                Ok(Step(Cow::Owned(step)))
            }
        }
        decoder.deserialize_map(Fields)
    }
}

#[cfg(test)]
mod tests {
    use super::AdmissionPath;
    use alloc::string::ToString;
    use alloc::vec;
    use filament_semantic_value::admission::PathStep;
    use ix_trace_rs::trace;
    use serde_json::json;

    #[trace("FSpec-FR-331-AC-80")]
    #[test]
    fn diagnostic_admission_path_preserves_native_steps_and_exact_indices() {
        let paths = [
            vec![],
            vec![
                PathStep::Field("0".into()),
                PathStep::OptionValue,
                PathStep::Index(0),
                PathStep::Field("a/~b".into()),
                PathStep::Index(usize::MAX),
            ],
        ];
        for path in paths {
            let written = serde_json::to_value(AdmissionPath::from(path.as_slice())).unwrap();
            let expected = if path.is_empty() {
                json!([])
            } else {
                json!([
                    {"tag":"field","name":"0"}, {"tag":"option_value"},
                    {"tag":"index","index":"0"}, {"tag":"field","name":"a/~b"},
                    {"tag":"index","index":usize::MAX.to_string()}
                ])
            };
            assert_eq!(written, expected);
            let read: AdmissionPath<'_> = serde_json::from_value(written).unwrap();
            assert_eq!(read.steps(), path);
            assert_eq!(read.into_steps(), path);
        }
    }

    #[trace("FSpec-FR-331-AC-80")]
    #[test]
    fn diagnostic_admission_path_refuses_erased_or_malformed_steps() {
        for malformed in [
            r#""/0/~1""#,
            r#"{}"#,
            r#"[[]]"#,
            r#"[{"tag":"field"}]"#,
            r#"[{"tag":"field","name":0}]"#,
            r#"[{"tag":"field","name":null}]"#,
            r#"[{"tag":"field","name":"x","index":"0"}]"#,
            r#"[{"tag":"option_value","name":"x"}]"#,
            r#"[{"tag":"option_value","extra":true}]"#,
            r#"[{"tag":"reference","object":"x"}]"#,
            r#"[{"tag":"index"}]"#,
            r#"[{"tag":"index","index":0}]"#,
            r#"[{"tag":"index","index":"00"}]"#,
            r#"[{"tag":"index","index":"-1"}]"#,
            r#"[{"tag":"index","index":"18446744073709551616"}]"#,
            r#"[{"tag":"index","index":"0","index":"1"}]"#,
            r#"[{"tag":"field","name":"x","name":"y"}]"#,
            r#"[{"tag":"option_value","tag":"option_value"}]"#,
        ] {
            assert!(
                serde_json::from_str::<AdmissionPath<'_>>(malformed).is_err(),
                "admitted {malformed}"
            );
        }
    }
}
