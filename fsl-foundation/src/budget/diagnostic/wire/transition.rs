// SPDX-License-Identifier: AGPL-3.0-or-later
//! Borrowed projection of original transition constructor and identity refusals.

use alloc::string::String;
use core::fmt;
use ix_trace_rs::implements;

use filament_semantic_value::catalog::CatalogCode;
use filament_semantic_value::model_transition::{
    InvalidModelTransition, TransitionCause, TransitionSite,
};
use filament_semantic_value::semantic_node::IdentityRefusal;
use serde::de::{self, MapAccess, Visitor};
use serde::ser::SerializeMap;
use serde::{Deserialize, Deserializer, Serialize, Serializer};

use super::{
    serialize_native_stopped, serialize_refused, CatalogRef, DetailRef, DiagnosticWireError,
};
use crate::scalar_wire::U64String;

#[implements("FSpec-FR-272-AC-35", "FSpec-FR-331-AC-84")]
pub(super) fn generic_pair_valid(
    code: CatalogCode,
    fields: Option<&alloc::collections::BTreeMap<&'static str, alloc::string::String>>,
    refused: bool,
) -> bool {
    generic_pair_valid_with_fields(
        code,
        fields.is_some_and(|fields| !fields.is_empty()),
        refused,
    )
}

#[implements("FSpec-FR-272-AC-35", "FSpec-FR-331-AC-84", "FSpec-FR-331-AC-87")]
pub(super) fn generic_pair_valid_with_fields(
    code: CatalogCode,
    has_fields: bool,
    refused: bool,
) -> bool {
    if code.code() == "unavailable_observation" && code.cause() == "missing-required-valuation" {
        return false;
    }
    if code.code() == "invalid_model_transition" {
        refused && code.cause() == "noncanonical-identity" && !has_fields
    } else {
        !matches!(
            code.cause(),
            "noncanonical-text" | "null-receiver" | "noncanonical-identity"
        )
    }
}

/// The original native constructor site; JSON index spelling belongs to the
/// existing exact unsigned codec. No site exists for identity-only failures.
#[derive(Clone, Copy, Debug, Eq, PartialEq, Serialize)]
#[serde(tag = "type", rename_all = "lowercase")]
pub(super) enum Site {
    Operation,
    Receiver,
    Argument { index: U64String },
}

impl<'de> Deserialize<'de> for Site {
    #[implements("FSpec-FR-331-AC-80", "FSpec-FR-331-AC-84")]
    fn deserialize<D: Deserializer<'de>>(decoder: D) -> Result<Self, D::Error> {
        struct SiteVisitor;
        impl<'de> Visitor<'de> for SiteVisitor {
            type Value = Site;

            fn expecting(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
                formatter.write_str("a closed transition site object")
            }

            fn visit_map<A: MapAccess<'de>>(self, mut map: A) -> Result<Site, A::Error> {
                let mut kind: Option<String> = None;
                let mut index: Option<U64String> = None;
                while let Some(field) = map.next_key::<String>()? {
                    match field.as_str() {
                        "type" => {
                            if kind.is_some() {
                                return Err(de::Error::duplicate_field("type"));
                            }
                            kind = Some(map.next_value()?);
                        }
                        "index" => {
                            if index.is_some() {
                                return Err(de::Error::duplicate_field("index"));
                            }
                            index = Some(map.next_value()?);
                        }
                        _ => {
                            let _: de::IgnoredAny = map.next_value()?;
                            return Err(de::Error::unknown_field(&field, &["type", "index"]));
                        }
                    }
                }
                match kind
                    .as_deref()
                    .ok_or_else(|| de::Error::missing_field("type"))?
                {
                    "operation" if index.is_none() => Ok(Site::Operation),
                    "receiver" if index.is_none() => Ok(Site::Receiver),
                    "argument" => Ok(Site::Argument {
                        index: index.ok_or_else(|| de::Error::missing_field("index"))?,
                    }),
                    "operation" | "receiver" => Err(de::Error::unknown_field("index", &["type"])),
                    other => Err(de::Error::unknown_variant(
                        other,
                        &["operation", "receiver", "argument"],
                    )),
                }
            }
        }
        decoder.deserialize_map(SiteVisitor)
    }
}

impl Site {
    #[implements("FSpec-FR-272-AC-35", "FSpec-FR-331-AC-84")]
    pub(super) fn of(site: TransitionSite) -> Result<Self, DiagnosticWireError> {
        Ok(match site {
            TransitionSite::Operation => Self::Operation,
            TransitionSite::Receiver => Self::Receiver,
            TransitionSite::Argument(index) => Self::Argument {
                index: U64String(
                    u64::try_from(index).map_err(|_| DiagnosticWireError::InvalidCause)?,
                ),
            },
        })
    }
}

#[derive(Clone, Copy)]
pub(super) enum Detail {
    Site(Site),
    InputBytes {
        site: Option<Site>,
        bound: u64,
        required: u64,
    },
    Allocation {
        site: Option<Site>,
        requested: usize,
    },
    None,
}

impl Serialize for Detail {
    #[implements("FSpec-FR-272-AC-35", "FSpec-FR-331-AC-84")]
    fn serialize<S: Serializer>(&self, serializer: S) -> Result<S::Ok, S::Error> {
        let mut fields = serializer.serialize_map(None)?;
        match self {
            Self::Site(site) => fields.serialize_entry("site", site)?,
            Self::InputBytes {
                site,
                bound,
                required,
            } => {
                fields.serialize_entry("kind", "input-bytes-exceeded")?;
                fields.serialize_entry("bound", &U64String(*bound))?;
                fields.serialize_entry("actual", &U64String(*required))?;
                fields.serialize_entry("setting", "identity.input_bytes")?;
                if let Some(site) = site {
                    fields.serialize_entry("site", site)?;
                }
            }
            Self::Allocation { site, requested } => {
                fields.serialize_entry("requested", &super::DisplayCount(requested))?;
                if let Some(site) = site {
                    fields.serialize_entry("site", site)?;
                }
            }
            Self::None => {}
        }
        fields.end()
    }
}

#[implements("FSpec-FR-272-AC-35", "FSpec-FR-331-AC-84")]
/// The original constructor catalog code and cause.
pub fn transition_code(record: &InvalidModelTransition) -> CatalogCode {
    match record.cause() {
        TransitionCause::NotCanonicalJson => {
            CatalogCode::new("invalid_model_transition", "noncanonical-text")
        }
        TransitionCause::NullReceiver => {
            CatalogCode::new("invalid_model_transition", "null-receiver")
        }
        TransitionCause::InputBytes { .. } => {
            CatalogCode::new("stage_limit_exceeded", "input-bytes-exceeded")
        }
        TransitionCause::Allocation { .. } => crate::diagnostic::ALLOCATION_FAILED,
    }
}

#[implements("FSpec-FR-272-AC-35", "FSpec-FR-331-AC-84")]
/// The original transition-identity catalog code and cause.
pub fn identity_code(record: &IdentityRefusal) -> CatalogCode {
    match record {
        IdentityRefusal::NonCanonical => {
            CatalogCode::new("invalid_model_transition", "noncanonical-identity")
        }
        IdentityRefusal::InputBytes { .. } => {
            CatalogCode::new("stage_limit_exceeded", "input-bytes-exceeded")
        }
        IdentityRefusal::Allocation { .. } => crate::diagnostic::ALLOCATION_FAILED,
    }
}

#[implements("FSpec-FR-272-AC-35", "FSpec-FR-331-AC-84")]
pub(super) fn serialize_transition<S: Serializer, Where: Serialize>(
    record: &InvalidModelTransition,
    at: Option<&Where>,
    serializer: S,
) -> Result<S::Ok, S::Error> {
    let detail = transition_detail(record).map_err(serde::ser::Error::custom)?;
    let diagnostic = CatalogRef {
        code: transition_code(record),
        detail: DetailRef::Transition(detail),
    };
    if matches!(
        record.cause(),
        TransitionCause::NotCanonicalJson | TransitionCause::NullReceiver
    ) {
        serialize_refused(serializer, diagnostic)
    } else {
        serialize_native_stopped(serializer, "stopped", diagnostic, at)
    }
}

#[implements("FR-259-AC-7", "FSpec-FR-331-AC-84")]
fn transition_detail(record: &InvalidModelTransition) -> Result<Detail, DiagnosticWireError> {
    let site = Site::of(record.site())?;
    Ok(match record.cause() {
        TransitionCause::NotCanonicalJson | TransitionCause::NullReceiver => Detail::Site(site),
        TransitionCause::InputBytes { bound, required } => Detail::InputBytes {
            site: Some(site),
            bound: *bound,
            required: *required,
        },
        TransitionCause::Allocation { requested } => Detail::Allocation {
            site: Some(site),
            requested: *requested,
        },
    })
}

/// Serialize the authentic constructor's site and native refusal fields.
///
/// # Errors
/// The native argument index has no unsigned wire representation.
#[implements("FR-259-AC-7", "FSpec-FR-331-AC-84")]
pub fn transition_details(
    record: &InvalidModelTransition,
) -> Result<impl Serialize, DiagnosticWireError> {
    transition_detail(record)
}

/// Serialize the actual transition identity refusal, which has no site.
#[implements("FR-259-AC-7", "FSpec-FR-331-AC-84")]
pub fn identity_details(record: &IdentityRefusal) -> impl Serialize {
    identity_detail(record)
}

#[implements("FSpec-FR-272-AC-35", "FSpec-FR-331-AC-84")]
pub(super) fn serialize_identity<S: Serializer, Where: Serialize>(
    record: &IdentityRefusal,
    at: Option<&Where>,
    serializer: S,
) -> Result<S::Ok, S::Error> {
    let diagnostic = CatalogRef {
        code: identity_code(record),
        detail: DetailRef::Transition(identity_detail(record)),
    };
    match record {
        IdentityRefusal::NonCanonical => serialize_refused(serializer, diagnostic),
        IdentityRefusal::InputBytes { .. } | IdentityRefusal::Allocation { .. } => {
            serialize_native_stopped(serializer, "stopped", diagnostic, at)
        }
    }
}

#[implements("FR-259-AC-7", "FSpec-FR-331-AC-84")]
fn identity_detail(record: &IdentityRefusal) -> Detail {
    match record {
        IdentityRefusal::NonCanonical => Detail::None,
        IdentityRefusal::InputBytes { bound, required } => Detail::InputBytes {
            site: None,
            bound: *bound,
            required: *required,
        },
        IdentityRefusal::Allocation { requested } => Detail::Allocation {
            site: None,
            requested: *requested,
        },
    }
}

#[cfg(test)]
mod tests {
    use alloc::boxed::Box;
    use alloc::{string::ToString, vec, vec::Vec};

    use filament_exact::{ScalarLimits, Undefined};
    use filament_semantic_value::model_transition::ModelTransition;
    use ix_trace_rs::trace;
    use serde_json::{json, Value};

    use super::*;
    use crate::budget::{DiagnosticCause, DiagnosticGrant, DiagnosticStop};

    fn grant() -> DiagnosticGrant {
        DiagnosticGrant {
            retained_bytes: 0,
            max_candidates: 0,
            scalar_limits: ScalarLimits {
                integer_bits: 0,
                decimal_digits: 0,
                scale_expansion: 0,
                text_input_bytes: 0,
                text_scalars: 0,
                normalized_scalars: 0,
                unit_edges: 0,
                value_occurrences: 0,
                work_units: 0,
                result_units: 0,
                projection_bytes: 0,
            },
        }
    }

    fn encoded(original: DiagnosticStop) -> (DiagnosticCause<()>, Value) {
        let projected = DiagnosticCause::from_native(original, None, &grant())
            .expect("original native fixed-data refusal has its exact representation");
        let wire = serde_json::to_value(&projected).expect("shared syntax writer");
        let decoded: DiagnosticCause<()> = serde_json::from_value(wire.clone())
            .expect("closed syntax/native-shape reader, without route/grant authority");
        assert_eq!(serde_json::to_value(decoded).expect("syntax writer"), wire);
        (projected, wire)
    }

    #[trace("FSpec-FR-272-AC-35", "FSpec-FR-331-AC-84", "FR-226-AC-13")]
    #[test]
    fn original_transition_refusals_keep_native_site_and_distinct_identity_absence() {
        let cases = [
            (
                "invalid".to_string(),
                None,
                Vec::new(),
                json!({"type":"operation"}),
                "noncanonical-text",
            ),
            (
                "null".to_string(),
                Some("invalid".to_string()),
                Vec::new(),
                json!({"type":"receiver"}),
                "noncanonical-text",
            ),
            (
                "null".to_string(),
                None,
                vec!["invalid".to_string()],
                json!({"type":"argument","index":"0"}),
                "noncanonical-text",
            ),
            (
                "null".to_string(),
                Some("null".to_string()),
                Vec::new(),
                json!({"type":"receiver"}),
                "null-receiver",
            ),
        ];
        for (operation, receiver, arguments, site, cause) in cases {
            let original = ModelTransition::new(
                operation,
                receiver,
                arguments,
                filament_canonical::Limits::new(128),
            )
            .expect_err("actual native constructor refuses this exact input");
            let (projected, wire) = encoded(DiagnosticStop::Transition(original));
            assert!(
                matches!(projected.native_stop(), Some(DiagnosticStop::Transition(record)) if record == &original)
            );
            assert!(
                projected.is_fixed_storage(),
                "original empty stop needs no shared envelope"
            );
            assert_eq!(
                wire,
                json!({"type":"refused","diagnostic":{"code":"invalid_model_transition","cause":cause,"detail":{"site":site}}})
            );
        }
        let (projected, wire) = encoded(DiagnosticStop::TransitionIdentity(Box::new(
            IdentityRefusal::NonCanonical,
        )));
        assert!(matches!(
            projected.native_stop(),
            Some(DiagnosticStop::TransitionIdentity(record))
                if **record == IdentityRefusal::NonCanonical
        ));
        assert_eq!(
            wire,
            json!({"type":"refused","diagnostic":{"code":"invalid_model_transition","cause":"noncanonical-identity"}})
        );
    }

    #[trace("FSpec-FR-272-AC-35", "FSpec-FR-331-AC-84")]
    #[test]
    fn transition_site_subcodec_rejects_wrong_family_shape_and_index() {
        let valid = json!({"type":"refused","diagnostic":{"code":"invalid_model_transition","cause":"noncanonical-text","detail":{"site":{"type":"argument","index":"18446744073709551615"}}}});
        serde_json::from_value::<DiagnosticCause<()>>(valid.clone())
            .expect("supplied wire maximum is valid independently of native Vec materialization");
        let mut malformed = Vec::new();
        for site in [
            json!({"type":"argument"}),
            json!({"type":"argument","index":0}),
            json!({"type":"argument","index":"-1"}),
            json!({"type":"argument","index":"00"}),
            json!({"type":"argument","index":"18446744073709551616"}),
            json!({"type":"operation","index":"0"}),
            json!({"type":"future"}),
            json!({"type":"receiver","extra":true}),
            json!(["argument", "0"]),
        ] {
            let mut value = valid.clone();
            value["diagnostic"]["detail"]["site"] = site;
            malformed.push(value);
        }
        let mut missing = valid.clone();
        missing["diagnostic"]
            .as_object_mut()
            .expect("fixture object")
            .remove("detail");
        malformed.push(missing);
        let mut null_argument = valid.clone();
        null_argument["diagnostic"]["cause"] = json!("null-receiver");
        malformed.push(null_argument);
        let mut identity_site = valid.clone();
        identity_site["diagnostic"]["cause"] = json!("noncanonical-identity");
        malformed.push(identity_site);
        let mut other_family = valid.clone();
        other_family["diagnostic"]["code"] = json!("invalid_runtime_input");
        malformed.push(other_family);
        let mut unknown_cause = valid.clone();
        unknown_cause["diagnostic"]["cause"] = json!("future-cause");
        malformed.push(unknown_cause);
        let mut extra = valid.clone();
        extra["diagnostic"]["detail"]["extra"] = json!("context");
        malformed.push(extra);
        let mut wrong_class = valid;
        wrong_class["type"] = json!("native-stopped");
        wrong_class["outcome"] = json!("stopped");
        malformed.push(wrong_class);
        malformed.push(json!({"type":"refused","diagnostic":["invalid_model_transition","noncanonical-identity"]}));
        for value in malformed {
            assert!(
                serde_json::from_value::<DiagnosticCause<()>>(value.clone()).is_err(),
                "closed syntax must refuse {value}"
            );
        }
    }

    #[trace("FSpec-FR-331-AC-80", "FSpec-FR-331-AC-84", "FR-226-AC-13")]
    #[test]
    fn resource_transition_refusals_keep_original_units_and_do_not_invent_sites() {
        let original = ModelTransition::new(
            "null".to_string(),
            None,
            Vec::new(),
            filament_canonical::Limits::new(1),
        )
        .expect_err("actual native original input-byte limit");
        let TransitionCause::InputBytes { bound, required } = original.cause() else {
            panic!("input bound is the native first failure");
        };
        let (_, wire) = encoded(DiagnosticStop::Transition(original));
        assert_eq!(wire["type"], "native-stopped");
        assert_eq!(wire["diagnostic"]["code"], "stage_limit_exceeded");
        assert_eq!(
            wire["diagnostic"]["detail"],
            json!({"kind":"input-bytes-exceeded","bound":bound.to_string(),"actual":required.to_string(),"setting":"identity.input_bytes","site":{"type":"operation"}})
        );
        // This tests the original public typed carrier; it makes no allocator
        // failure-injection or producer-admission claim.
        let original = IdentityRefusal::Allocation { requested: 257 };
        let (projected, wire) = encoded(DiagnosticStop::TransitionIdentity(Box::new(original)));
        assert!(
            matches!(projected.native_stop(), Some(DiagnosticStop::TransitionIdentity(record)) if **record == original)
        );
        assert_eq!(wire["diagnostic"]["detail"], json!({"requested":"257"}));
        assert_eq!(wire["diagnostic"]["code"], "resource_exhausted");
    }

    #[trace("FSpec-FR-331-AC-80", "FR-226-AC-13")]
    #[test]
    fn missing_original_undefined_point_returns_the_owned_native_stop_unchanged() {
        let original = DiagnosticStop::KernelUndefined(Undefined::DivisionByZero);
        let (error, returned, point) =
            DiagnosticCause::<()>::from_native_preserving(original, None, &grant())
                .expect_err("a missing genuine point cannot be invented");
        assert_eq!(error, DiagnosticWireError::UndefinedLocusUnavailable);
        assert!(matches!(
            returned,
            DiagnosticStop::KernelUndefined(Undefined::DivisionByZero)
        ));
        assert_eq!(point, None);
    }
}
