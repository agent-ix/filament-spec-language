// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-331's closed diagnostic stream encoding over the native carrier.

use ix_trace_rs::implements;

use alloc::vec::Vec;
use core::fmt;
use serde::de::{Error, MapAccess, Visitor};
use serde::ser::{SerializeSeq, SerializeStruct};
use serde::{Deserialize, Deserializer, Serialize, Serializer};

use super::super::{DiagnosticUsage, DiagnosticWarningStream};
use crate::diagnostic::LoadBufferingWarning;

const OWNER: &str = "memory.load-buffering-shape";

impl<T: Serialize> Serialize for LoadBufferingWarning<T> {
    #[implements("FSpec-FR-331-AC-79", "FSpec-FR-331-AC-82")]
    fn serialize<S: Serializer>(&self, serializer: S) -> Result<S::Ok, S::Error> {
        let mut fields = serializer.serialize_struct("LoadBufferingWarning", 3)?;
        fields.serialize_field("code", OWNER)?;
        match self {
            Self::LoadBufferingShape { load, store } => {
                fields.serialize_field("load", load)?;
                fields.serialize_field("store", store)?;
            }
        }
        fields.end()
    }
}

impl<'de, T: Deserialize<'de>> Deserialize<'de> for LoadBufferingWarning<T> {
    #[implements("FSpec-FR-331-AC-79", "FSpec-FR-331-AC-82")]
    fn deserialize<D: Deserializer<'de>>(decoder: D) -> Result<Self, D::Error> {
        #[derive(Deserialize)]
        #[serde(deny_unknown_fields)]
        struct Pair<T> {
            #[serde(rename = "code")]
            _code: Owner,
            load: T,
            store: T,
        }
        let Pair {
            _code: _,
            load,
            store,
        } = crate::serde_object::from_object(decoder)?;
        Ok(Self::LoadBufferingShape { load, store })
    }
}

#[derive(Deserialize)]
enum Owner {
    #[serde(rename = "memory.load-buffering-shape")]
    LoadBuffering,
}

#[derive(Deserialize)]
#[serde(rename_all = "lowercase")]
enum Status {
    Complete,
    Incomplete,
}

impl<T: Serialize, C: Serialize> Serialize for DiagnosticWarningStream<T, C> {
    #[implements("FSpec-FR-331-AC-79", "FSpec-FR-331-AC-82")]
    fn serialize<S: Serializer>(&self, serializer: S) -> Result<S::Ok, S::Error> {
        self.serialize_with_transition(serializer, |value| value)
    }
}

impl<T, C> DiagnosticWarningStream<T, C> {
    /// Write the shared stream while borrowing each native endpoint through its
    /// existing identity adapter. No projected warning vector is allocated.
    #[implements("FSpec-FR-331-AC-79", "FSpec-FR-331-AC-82")]
    pub fn serialize_with_transition<'a, S, W>(
        &'a self,
        serializer: S,
        transition: impl Fn(&'a T) -> W,
    ) -> Result<S::Ok, S::Error>
    where
        S: Serializer,
        W: Serialize,
        C: Serialize,
    {
        let (warnings, usage, cause) = match self {
            Self::Complete { warnings, usage } => (warnings, usage, None),
            Self::Incomplete {
                warnings,
                usage,
                cause,
            } => (warnings, usage, Some(cause)),
        };
        let mut fields = serializer.serialize_struct(
            "LoadBufferingDiagnosticStream",
            if cause.is_some() { 5 } else { 4 },
        )?;
        fields.serialize_field("owner", OWNER)?;
        fields.serialize_field(
            "status",
            if cause.is_some() {
                "incomplete"
            } else {
                "complete"
            },
        )?;
        fields.serialize_field(
            "warnings",
            &WarningSequence {
                warnings,
                transition,
            },
        )?;
        fields.serialize_field("usage", usage)?;
        if let Some(cause) = cause {
            fields.serialize_field("cause", cause)?;
        }
        fields.end()
    }
}

struct WarningSequence<'a, T, Map> {
    warnings: &'a [LoadBufferingWarning<T>],
    transition: Map,
}

impl<'a, T, Map, W> Serialize for WarningSequence<'a, T, Map>
where
    Map: Fn(&'a T) -> W,
    W: Serialize,
{
    #[implements("FSpec-FR-331-AC-79", "FSpec-FR-331-AC-82")]
    fn serialize<S: Serializer>(&self, serializer: S) -> Result<S::Ok, S::Error> {
        let mut sequence = serializer.serialize_seq(Some(self.warnings.len()))?;
        for warning in self.warnings {
            let LoadBufferingWarning::LoadBufferingShape { load, store } = warning;
            sequence.serialize_element(&LoadBufferingWarning::LoadBufferingShape {
                load: (self.transition)(load),
                store: (self.transition)(store),
            })?;
        }
        sequence.end()
    }
}

impl<'de, T: Deserialize<'de>, C: Deserialize<'de>> Deserialize<'de>
    for DiagnosticWarningStream<T, C>
{
    #[implements("FSpec-FR-331-AC-79", "FSpec-FR-331-AC-82")]
    fn deserialize<D: Deserializer<'de>>(decoder: D) -> Result<Self, D::Error> {
        #[derive(Deserialize)]
        #[serde(field_identifier, rename_all = "snake_case")]
        enum Field {
            Owner,
            Status,
            Warnings,
            Usage,
            Cause,
        }

        struct Stream<T, C>(core::marker::PhantomData<(T, C)>);
        impl<'de, T: Deserialize<'de>, C: Deserialize<'de>> Visitor<'de> for Stream<T, C> {
            type Value = DiagnosticWarningStream<T, C>;

            fn expecting(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
                f.write_str("a closed load-buffering diagnostic completion stream")
            }

            #[implements("FSpec-FR-331-AC-79")]
            fn visit_map<A: MapAccess<'de>>(self, mut fields: A) -> Result<Self::Value, A::Error> {
                let (mut owner, mut status, mut warnings, mut usage, mut cause) =
                    (None, None, None, None, None);
                while let Some(field) = fields.next_key()? {
                    match field {
                        Field::Owner => {
                            if owner.is_some() {
                                return Err(A::Error::duplicate_field("owner"));
                            }
                            owner = Some(fields.next_value::<Owner>()?);
                        }
                        Field::Status => {
                            if status.is_some() {
                                return Err(A::Error::duplicate_field("status"));
                            }
                            status = Some(fields.next_value::<Status>()?);
                        }
                        Field::Warnings => {
                            if warnings.is_some() {
                                return Err(A::Error::duplicate_field("warnings"));
                            }
                            warnings = Some(fields.next_value::<Vec<LoadBufferingWarning<T>>>()?);
                        }
                        Field::Usage => {
                            if usage.is_some() {
                                return Err(A::Error::duplicate_field("usage"));
                            }
                            usage = Some(fields.next_value::<DiagnosticUsage>()?);
                        }
                        Field::Cause => {
                            if cause.is_some() {
                                return Err(A::Error::duplicate_field("cause"));
                            }
                            cause = Some(fields.next_value::<C>()?);
                        }
                    }
                }
                owner.ok_or_else(|| A::Error::missing_field("owner"))?;
                let warnings = warnings.ok_or_else(|| A::Error::missing_field("warnings"))?;
                let usage = usage.ok_or_else(|| A::Error::missing_field("usage"))?;
                match status.ok_or_else(|| A::Error::missing_field("status"))? {
                    Status::Complete => {
                        if cause.is_some() {
                            return Err(A::Error::custom("complete stream carries a cause"));
                        }
                        Ok(DiagnosticWarningStream::Complete { warnings, usage })
                    }
                    Status::Incomplete => Ok(DiagnosticWarningStream::Incomplete {
                        warnings,
                        usage,
                        cause: cause.ok_or_else(|| A::Error::missing_field("cause"))?,
                    }),
                }
            }
        }
        decoder.deserialize_map(Stream(core::marker::PhantomData))
    }
}
