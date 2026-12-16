// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-331's diagnostic cause, with its source point supplied by the owning format.

mod transition;
pub use transition::{identity_code, identity_details, transition_code, transition_details};

#[cfg(test)]
mod native_limit_tests;

#[cfg(test)]
mod family_projection_tests;

use ix_trace_rs::implements;

use alloc::boxed::Box;
use alloc::collections::BTreeMap;
use alloc::format;
use alloc::string::String;
use filament_exact::{CancelCause, Incomplete, Integer, LimitKind, Undefined};
use filament_semantic_value::admission::AdmissionRecord;
use filament_semantic_value::catalog::projection::ProjectedFields;
use filament_semantic_value::catalog::{CatalogCode, InternalFault};
use filament_semantic_value::declaration::{StorageRequest, StorageUnit};
use serde::ser::{SerializeMap, SerializeStruct};
use serde::{Deserialize, Deserializer, Serialize, Serializer};

use super::super::BudgetStop;
use super::wire_kernel::{KernelConstruction, KernelInvariant};
use super::{DiagnosticContextUnavailable, DiagnosticGrant, DiagnosticStop};
use crate::diagnostic::{catalog_category, kernel_refusal_record, AdmissionPath};
use crate::scalar_wire::U64String;
use crate::Setting;

/// Why an original native diagnostic cannot be represented by the shared contract.
#[derive(Clone, Copy, Debug, Eq, PartialEq, thiserror::Error)]
pub enum DiagnosticWireError {
    /// Undefined evaluation requires its genuine node and occurrence.
    #[error("undefined diagnostic requires its original source occurrence")]
    UndefinedLocusUnavailable,
    /// The native setting is not a diagnostic candidate or retention setting.
    #[error("native limit is not a diagnostic candidate or retention limit")]
    LimitSetting,
    /// A family refused without providing the catalog payload its boundary requires.
    #[error("native refusal has no catalog record")]
    RefusalRecordUnavailable,
    /// An exact native charge is negative, or could not be rendered.
    #[error("diagnostic count is not a canonical nonnegative decimal")]
    NonnegativeDecimal,
    /// A native catalog record conflicts with a required structured field.
    #[error("native diagnostic duplicates a reserved structured field")]
    DuplicateDetail,
    /// Wire settings, outcomes or catalog payloads disagree.
    #[error("diagnostic cause disagrees with its declared native contract")]
    InvalidCause,
}

/// A native source point could not be projected under its actual owner.
/// This shared boundary retains the original denial and closed wire refusal;
/// it creates no evaluator-owned field on the replay/result spine.
#[derive(Clone, Debug, Eq, PartialEq, thiserror::Error)]
pub enum DiagnosticProjectionError {
    /// The genuine role has no admitted FR-322 occurrence spelling.
    #[error("native occurrence role has no provider locus spelling")]
    OccurrenceRole,
    /// The original diagnostic owner denied a required charge.
    #[error("diagnostic point stopped: {0:?}")]
    Budget(BudgetStop),
    /// The actual admitted point traversal reservation failed.
    #[error("diagnostic point allocation failed for {requested} bytes")]
    Allocation {
        /// The requested traversal storage, in bytes.
        requested: u64,
    },
    /// Original point-copy reservation arithmetic cannot be represented.
    #[error("diagnostic point size overflow")]
    SizeOverflow,
    /// The original cause cannot be represented without invented data.
    #[error(transparent)]
    Wire(#[from] DiagnosticWireError),
}

impl From<BudgetStop> for DiagnosticProjectionError {
    #[implements("FR-226-AC-13")]
    fn from(stop: BudgetStop) -> Self {
        Self::Budget(stop)
    }
}

/// The reader's admitted borrowed traversal of original diagnostic data.
/// Its reservations and failures belong to input reading, not producer usage.
pub trait DiagnosticMeasurement<Where> {
    /// The reader's exact allocation or reservation failure.
    type Error;
    /// Measure an actual evaluation point under the same reader admission.
    fn point(&mut self, point: &Where) -> Result<u128, Self::Error>;
    /// Measure a kernel node through the existing shared identity projection.
    fn node(&mut self, node: &filament_exact::NodeKey) -> Result<u128, Self::Error>;
}

/// A diagnostic-owned cause whose typed source point belongs to its wire format.
///
/// This type is shared by native projection, terminal records and strict readers.
/// It cannot settle or change a verdict. Fields are private so writers use the
/// same validated construction boundary that readers enforce.
#[derive(Debug)]
pub struct DiagnosticCause<Where>(DiagnosticSource<Where>);

#[derive(Debug)]
enum DiagnosticSource<Where> {
    Native {
        stop: Box<DiagnosticStop>,
        at: Option<Where>,
        grant: DiagnosticGrant,
    },
    Read(Cause<Where>),
}

impl<Where: Serialize> Serialize for DiagnosticCause<Where> {
    #[implements("FSpec-FR-331-AC-80")]
    fn serialize<S: Serializer>(&self, serializer: S) -> Result<S::Ok, S::Error> {
        match &self.0 {
            DiagnosticSource::Native { stop, at, grant } => NativeCauseRef {
                stop,
                at: at.as_ref(),
                grant,
            }
            .serialize(serializer),
            DiagnosticSource::Read(cause) => cause.serialize(serializer),
        }
    }
}

#[derive(Clone, Debug, Eq, PartialEq, Serialize, Deserialize)]
#[serde(
    tag = "type",
    rename_all = "kebab-case",
    deny_unknown_fields,
    bound(deserialize = "Where: Deserialize<'de>")
)]
enum Cause<Where> {
    SemanticIncomplete(Box<SemanticIncompletePayload<Where>>),
    LimitReached {
        limit: DiagnosticLimit,
        value: U64String,
        setting: String,
        attempted: NonnegativeDecimal,
    },
    Accounting {
        limit: AccountingLimit,
        value: U64String,
        setting: String,
        consumed: U64String,
        next_charge: NonnegativeDecimal,
        charge_point: AccountingChargePoint,
    },
    Cancelled {
        source: CancellationSource,
    },
    Refused {
        #[serde(deserialize_with = "crate::serde_object::from_object")]
        diagnostic: CatalogDiagnostic,
    },
    NativeStopped {
        outcome: NativeOutcome,
        #[serde(deserialize_with = "crate::serde_object::from_object")]
        diagnostic: CatalogDiagnostic,
        #[serde(
            rename = "where",
            default,
            skip_serializing_if = "Option::is_none",
            deserialize_with = "diagnostic_point"
        )]
        at: Option<Where>,
    },
    NonBoolean {
        #[serde(
            rename = "where",
            default,
            skip_serializing_if = "Option::is_none",
            deserialize_with = "diagnostic_point"
        )]
        at: Option<Where>,
    },
    UndefinedEvaluation {
        #[serde(
            rename = "where",
            deserialize_with = "crate::serde_object::from_object"
        )]
        at: Where,
        cause: String,
        #[serde(
            default,
            skip_serializing_if = "BTreeMap::is_empty",
            deserialize_with = "nonempty_text_detail"
        )]
        detail: BTreeMap<String, String>,
    },
    ContextUnavailable {
        reason: ContextReason,
        #[serde(
            rename = "where",
            default,
            skip_serializing_if = "Option::is_none",
            deserialize_with = "diagnostic_point"
        )]
        at: Option<Where>,
    },
}

type SemanticIncompletePayload<Where> = SemanticIncompleteWire<
    Option<BTreeMap<String, String>>,
    crate::expression_location_wire::ExpressionLocationWire,
    crate::runtime_value_path_wire::RuntimeValuePathWire,
    Where,
>;

/// The one semantic-incomplete payload used by borrowed native writing and owned reading.
#[derive(Clone, Debug, Eq, PartialEq, Serialize, Deserialize)]
#[serde(
    deny_unknown_fields,
    bound(
        deserialize = "F: Deserialize<'de>, L: Deserialize<'de>, P: Deserialize<'de>, W: Deserialize<'de>"
    )
)]
struct SemanticIncompleteWire<F, L, P, W> {
    code: SemanticIncompleteCode,
    cause: SemanticIncompleteCause,
    #[serde(deserialize_with = "required_semantic_field")]
    fields: F,
    location: L,
    value_path: P,
    #[serde(
        rename = "where",
        default,
        skip_serializing_if = "Option::is_none",
        deserialize_with = "diagnostic_point"
    )]
    at: Option<W>,
}
#[derive(Clone, Copy, Debug, Eq, PartialEq, Serialize, Deserialize)]
enum SemanticIncompleteCode {
    #[serde(rename = "unavailable_observation")]
    UnavailableObservation,
}
#[derive(Clone, Copy, Debug, Eq, PartialEq, Serialize, Deserialize)]
enum SemanticIncompleteCause {
    #[serde(rename = "missing-required-valuation")]
    MissingRequiredValuation,
}
fn required_semantic_field<'de, D: Deserializer<'de>, F: Deserialize<'de>>(
    decoder: D,
) -> Result<F, D::Error> {
    F::deserialize(decoder)
}
#[derive(Serialize)]
#[serde(tag = "type")]
enum SemanticIncompleteEnvelope<T> {
    #[serde(rename = "semantic-incomplete")]
    SemanticIncomplete(T),
}
struct SemanticFields<'a>(Option<&'a ProjectedFields>);
impl Serialize for SemanticFields<'_> {
    fn serialize<S: Serializer>(&self, serializer: S) -> Result<S::Ok, S::Error> {
        match self.0 {
            None => serializer.serialize_none(),
            Some(fields) => {
                let mut map = serializer.serialize_map(Some(fields.len()))?;
                for (name, value) in fields.iter() {
                    map.serialize_entry(name, value)?;
                }
                map.end()
            }
        }
    }
}

#[implements("FSpec-FR-331-AC-80")]
fn diagnostic_point<'de, D: Deserializer<'de>, Point: Deserialize<'de>>(
    decoder: D,
) -> Result<Option<Point>, D::Error> {
    crate::serde_object::from_object(decoder).map(Some)
}

impl<'de, Where: Deserialize<'de>> Deserialize<'de> for DiagnosticCause<Where> {
    #[implements("FSpec-FR-331-AC-80")]
    fn deserialize<D: Deserializer<'de>>(decoder: D) -> Result<Self, D::Error> {
        let value = Self(DiagnosticSource::Read(Cause::deserialize(decoder)?));
        value.validate().map_err(serde::de::Error::custom)?;
        Ok(value)
    }
}

#[derive(Clone, Copy, Debug, Eq, PartialEq, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
enum DiagnosticLimit {
    MaxCandidates,
    RetainedBytes,
}

impl DiagnosticLimit {
    fn setting(self) -> &'static str {
        match self {
            Self::MaxCandidates => "expansion.max_candidates",
            Self::RetainedBytes => "analysis.retained_bytes",
        }
    }
}

#[derive(Clone, Copy, Debug, Eq, PartialEq, Serialize, Deserialize)]
#[serde(rename_all = "lowercase")]
enum CancellationSource {
    Requested,
    Deadline,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq, Serialize, Deserialize)]
#[serde(rename_all = "lowercase")]
enum NativeOutcome {
    Incomplete,
    Fault,
    Stopped,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq, Serialize, Deserialize)]
#[serde(rename_all = "kebab-case")]
enum ContextReason {
    DependencyUnvisited,
    RequiredProducerContextUnavailable,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
struct AccountingLimit(LimitKind);

impl AccountingLimit {
    fn setting(self) -> String {
        match self.0 {
            LimitKind::LiveOccurrences => "evaluation.live_occurrences".into(),
            scalar => format!("accounting.{}", scalar.as_str()),
        }
    }
}

impl Serialize for AccountingLimit {
    #[implements("FSpec-FR-331-AC-80")]
    fn serialize<S: Serializer>(&self, serializer: S) -> Result<S::Ok, S::Error> {
        serializer.serialize_str(self.0.as_str())
    }
}

impl<'de> Deserialize<'de> for AccountingLimit {
    #[implements("FSpec-FR-331-AC-80")]
    fn deserialize<D: Deserializer<'de>>(decoder: D) -> Result<Self, D::Error> {
        let text = String::deserialize(decoder)?;
        let kind = if text == "live_occurrences" {
            Some(LimitKind::LiveOccurrences)
        } else {
            LimitKind::from_code(&text)
        };
        kind.map(Self)
            .ok_or_else(|| serde::de::Error::custom("unknown native accounting counter"))
    }
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
struct AccountingChargePoint(filament_exact::ChargePoint);

impl Serialize for AccountingChargePoint {
    #[implements("FSpec-FR-331-AC-80")]
    fn serialize<S: Serializer>(&self, serializer: S) -> Result<S::Ok, S::Error> {
        serializer.serialize_str(self.0.as_str())
    }
}

impl<'de> Deserialize<'de> for AccountingChargePoint {
    #[implements("FSpec-FR-331-AC-80")]
    fn deserialize<D: Deserializer<'de>>(decoder: D) -> Result<Self, D::Error> {
        filament_exact::ChargePoint::from_code(&String::deserialize(decoder)?)
            .map(Self)
            .ok_or_else(|| serde::de::Error::custom("unknown native accounting charge point"))
    }
}

/// Canonical nonnegative decimal text, including exact integers beyond u64.
#[derive(Clone, Debug, Eq, PartialEq, Serialize)]
#[serde(transparent)]
struct NonnegativeDecimal(String);

impl NonnegativeDecimal {
    fn new(text: String) -> Result<Self, DiagnosticWireError> {
        if text.is_empty()
            || (text.len() > 1 && text.starts_with('0'))
            || !text.bytes().all(|v| v.is_ascii_digit())
        {
            return Err(DiagnosticWireError::NonnegativeDecimal);
        }
        Ok(Self(text))
    }
}

impl<'de> Deserialize<'de> for NonnegativeDecimal {
    #[implements("FSpec-FR-331-AC-80")]
    fn deserialize<D: Deserializer<'de>>(decoder: D) -> Result<Self, D::Error> {
        Self::new(String::deserialize(decoder)?).map_err(serde::de::Error::custom)
    }
}

#[derive(Clone, Debug, Eq, PartialEq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
struct CatalogDiagnostic {
    code: String,
    cause: String,
    #[serde(
        default,
        skip_serializing_if = "BTreeMap::is_empty",
        deserialize_with = "nonempty_detail"
    )]
    detail: BTreeMap<String, DiagnosticField>,
}

#[derive(Clone, Debug, Eq, PartialEq, Serialize, Deserialize)]
#[serde(untagged)]
enum DiagnosticField {
    Text(String),
    Site(#[serde(deserialize_with = "crate::serde_object::from_object")] transition::Site),
    Path(AdmissionPath<'static>),
    KernelInvariant(KernelInvariant),
    KernelConstruction(KernelConstruction),
}

#[implements("FSpec-FR-331-AC-80")]
fn nonempty_detail<'de, D: Deserializer<'de>>(
    decoder: D,
) -> Result<BTreeMap<String, DiagnosticField>, D::Error> {
    let values = unique_detail(decoder)?;
    if values.is_empty() {
        return Err(serde::de::Error::custom(
            "present diagnostic detail is nonempty",
        ));
    }
    Ok(values)
}

#[implements("FSpec-FR-331-AC-80")]
fn nonempty_text_detail<'de, D: Deserializer<'de>>(
    decoder: D,
) -> Result<BTreeMap<String, String>, D::Error> {
    let values = unique_detail(decoder)?;
    if values.is_empty() {
        return Err(serde::de::Error::custom(
            "present undefined detail is nonempty",
        ));
    }
    Ok(values)
}

#[implements("FSpec-FR-331-AC-80")]
fn unique_detail<'de, D: Deserializer<'de>, T: Deserialize<'de>>(
    decoder: D,
) -> Result<BTreeMap<String, T>, D::Error> {
    struct Fields<T>(core::marker::PhantomData<T>);
    impl<'de, T: Deserialize<'de>> serde::de::Visitor<'de> for Fields<T> {
        type Value = BTreeMap<String, T>;
        fn expecting(&self, formatter: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
            formatter.write_str("a diagnostic detail object with unique named fields")
        }
        fn visit_map<A: serde::de::MapAccess<'de>>(
            self,
            mut map: A,
        ) -> Result<Self::Value, A::Error> {
            let mut fields = BTreeMap::new();
            while let Some(name) = map.next_key::<String>()? {
                if fields.contains_key(&name) {
                    return Err(serde::de::Error::custom(
                        "duplicate diagnostic detail field",
                    ));
                }
                fields.insert(name, map.next_value()?);
            }
            Ok(fields)
        }
    }
    decoder.deserialize_map(Fields(core::marker::PhantomData))
}

impl CatalogDiagnostic {
    #[implements("FSpec-FR-331-AC-80", "FSpec-FR-331-AC-87")]
    fn validate(&self) -> Result<(), DiagnosticWireError> {
        if self.code == "unavailable_observation" && self.cause == "missing-required-valuation" {
            return Err(DiagnosticWireError::InvalidCause);
        }
        if catalog_category(&self.code).is_none()
            || !cause_spelling(&self.cause)
            || self.detail.keys().any(String::is_empty)
        {
            return Err(DiagnosticWireError::InvalidCause);
        }
        let transition_cause = matches!(
            self.cause.as_str(),
            "noncanonical-text" | "null-receiver" | "noncanonical-identity"
        );
        if self.code == "invalid_model_transition" {
            let valid = match self.cause.as_str() {
                "noncanonical-text" => {
                    self.detail.len() == 1
                        && matches!(self.detail.get("site"), Some(DiagnosticField::Site(_)))
                }
                "null-receiver" => {
                    self.detail.len() == 1
                        && matches!(
                            self.detail.get("site"),
                            Some(DiagnosticField::Site(transition::Site::Receiver))
                        )
                }
                "noncanonical-identity" => self.detail.is_empty(),
                _ => false,
            };
            if !valid {
                return Err(DiagnosticWireError::InvalidCause);
            }
        } else if transition_cause {
            return Err(DiagnosticWireError::InvalidCause);
        }
        if self.code == "resource_exhausted" && self.cause == "allocation-failed" {
            let Some(DiagnosticField::Text(requested)) = self.detail.get("requested") else {
                return Err(DiagnosticWireError::InvalidCause);
            };
            if !canonical_amount(requested) && !storage_request_text(requested) {
                return Err(DiagnosticWireError::InvalidCause);
            }
        }
        if self.code == "resource_exhausted" && self.cause == "reservation-size-overflow" {
            if let Some(upstream) = self.detail.get("upstream") {
                if !matches!(upstream, DiagnosticField::Text(value) if storage_request_text(value))
                {
                    return Err(DiagnosticWireError::InvalidCause);
                }
            }
        }
        Ok(())
    }

    #[implements("FR-069-AC-4")]
    fn measured_bytes(&self) -> u128 {
        self.detail.iter().fold(
            text_bytes(&self.code).saturating_add(text_bytes(&self.cause)),
            |bytes, (name, value)| {
                bytes
                    .saturating_add(text_bytes(name))
                    .saturating_add(match value {
                        DiagnosticField::Text(value) => text_bytes(value),
                        DiagnosticField::Site(_) => size::<transition::Site>(),
                        DiagnosticField::Path(path) => {
                            path.steps().iter().fold(0_u128, |bytes, step| {
                                bytes
                                .saturating_add(
                                    size::<filament_semantic_value::admission::PathStep>(),
                                )
                                .saturating_add(match step {
                                    filament_semantic_value::admission::PathStep::Field(name) => {
                                        text_bytes(name)
                                    }
                                    filament_semantic_value::admission::PathStep::OptionValue
                                    | filament_semantic_value::admission::PathStep::Index(_) => 0,
                                })
                            })
                        }
                        DiagnosticField::KernelInvariant(_) => size::<KernelInvariant>(),
                        DiagnosticField::KernelConstruction(_) => size::<KernelConstruction>(),
                    })
            },
        )
    }
}

/// Native request text uses exactly the original unit and canonical amount.
/// The legacy known-byte path keeps its existing bare-decimal spelling.
#[implements("FSpec-FR-331-AC-80")]
fn storage_request_text(text: &str) -> bool {
    let Some((unit, amount)) = text.split_once(':') else {
        return false;
    };
    matches!(unit, "bytes" | "additional-elements") && canonical_amount(amount)
}

#[implements("FSpec-FR-331-AC-80")]
fn canonical_amount(text: &str) -> bool {
    !text.is_empty()
        && text.bytes().all(|byte| byte.is_ascii_digit())
        && (text.len() == 1 || !text.starts_with('0'))
}

fn cause_spelling(text: &str) -> bool {
    text.as_bytes().first().is_some_and(u8::is_ascii_lowercase)
        && text
            .bytes()
            .all(|v| v.is_ascii_lowercase() || v.is_ascii_digit() || v == b'-')
        && !text.ends_with('-')
        && !text.contains("--")
}

fn text_bytes(text: &str) -> u128 {
    u128::try_from(text.len()).unwrap_or(u128::MAX)
}
fn size<T>() -> u128 {
    u128::try_from(core::mem::size_of::<T>()).unwrap_or(u128::MAX)
}

impl<Where> DiagnosticCause<Where> {
    /// Project an original native stop without changing its outcome class or data.
    ///
    /// `at` is a genuine source point, never an inferred declaration or ordinal.
    /// `grant` is the actual request owner; session limits remain session-owned.
    ///
    /// # Errors
    /// Returns a typed representability error rather than substituting a cause.
    #[implements("FR-226-AC-16", "FR-226-AC-13", "FSpec-FR-331-AC-80")]
    pub fn from_native(
        stop: DiagnosticStop,
        at: Option<Where>,
        grant: &DiagnosticGrant,
    ) -> Result<Self, DiagnosticWireError> {
        validate_native(&stop, at.is_some())?;
        Ok(Self::native(stop, at, grant))
    }

    /// Project a stopped native producer while retaining ownership on refusal.
    ///
    /// Missing genuine point data and malformed native payloads remain exact
    /// typed representability errors. Returning the moved original stop and
    /// point requires no new allocation after the diagnostic owner has stopped.
    #[implements("FR-226-AC-13", "FR-226-AC-16", "FSpec-FR-331-AC-80")]
    pub fn from_native_preserving(
        stop: DiagnosticStop,
        at: Option<Where>,
        grant: &DiagnosticGrant,
    ) -> Result<Self, (DiagnosticWireError, DiagnosticStop, Option<Where>)> {
        if let Err(error) = validate_native(&stop, at.is_some()) {
            return Err((error, stop, at));
        }
        Ok(Self::native(stop, at, grant))
    }

    /// Validate and move an original budget stop while preserving it on
    /// refusal. The supplied grant is metadata only and creates no accounting
    /// owner, allowance, charge or later projection work.
    ///
    /// # Errors
    /// Returns the exact original budget stop and point beside the wire error.
    #[allow(
        clippy::result_large_err,
        reason = "Return the original budget stop and point without allocating"
    )]
    #[implements("FR-226-AC-13", "FSpec-FR-331-AC-80")]
    pub fn from_budget_preserving(
        stop: BudgetStop,
        at: Option<Where>,
        grant: &DiagnosticGrant,
    ) -> Result<Self, (DiagnosticWireError, BudgetStop, Option<Where>)> {
        if let Err(error) = validate_budget(&stop) {
            return Err((error, stop, at));
        }
        Ok(Self::native(DiagnosticStop::Budget(stop), at, grant))
    }

    /// One original native-storage recipe for both validated leaf constructors.
    #[implements("FR-226-AC-13", "FSpec-FR-331-AC-80")]
    fn native(stop: DiagnosticStop, at: Option<Where>, grant: &DiagnosticGrant) -> Self {
        Self(DiagnosticSource::Native {
            stop: Box::new(stop),
            at,
            grant: *grant,
        })
    }

    /// Borrow and measure retained typed payloads without encoding or cloning.
    /// The format supplies its own source-point measurement.
    #[implements("FR-069-AC-4")]
    pub fn measured_bytes<M: DiagnosticMeasurement<Where>>(
        &self,
        measurement: &mut M,
    ) -> Result<u128, M::Error> {
        match &self.0 {
            DiagnosticSource::Native { stop, at, .. } => {
                let point = match at {
                    Some(at) => measurement.point(at)?,
                    None => 0,
                };
                Ok(size::<Self>()
                    .saturating_add(native_payload_bytes(stop, &mut |key| {
                        measurement.node(key)
                    })?)
                    .saturating_add(point))
            }
            DiagnosticSource::Read(cause) => {
                let payload = match cause {
                    Cause::LimitReached {
                        setting, attempted, ..
                    } => text_bytes(setting).saturating_add(text_bytes(&attempted.0)),
                    Cause::Accounting {
                        setting,
                        next_charge,
                        ..
                    } => text_bytes(setting).saturating_add(text_bytes(&next_charge.0)),
                    Cause::SemanticIncomplete(record) => {
                        let fields = record.fields.as_ref().map_or(0, |fields| {
                            fields
                                .iter()
                                .map(|(name, value)| {
                                    text_bytes(name).saturating_add(text_bytes(value))
                                })
                                .sum()
                        });
                        fields
                            .saturating_add(record.location.retained_bytes())
                            .saturating_add(record.value_path.retained_bytes())
                            .saturating_add(match &record.at {
                                Some(at) => measurement.point(at)?,
                                None => 0,
                            })
                    }
                    Cause::Cancelled { .. } => 0,
                    Cause::Refused { diagnostic } => diagnostic.measured_bytes(),
                    Cause::NativeStopped { diagnostic, at, .. } => {
                        diagnostic.measured_bytes().saturating_add(match at {
                            Some(at) => measurement.point(at)?,
                            None => 0,
                        })
                    }
                    Cause::NonBoolean { at } | Cause::ContextUnavailable { at, .. } => match at {
                        Some(at) => measurement.point(at)?,
                        None => 0,
                    },
                    Cause::UndefinedEvaluation { at, cause, detail } => detail.iter().fold(
                        measurement.point(at)?.saturating_add(text_bytes(cause)),
                        |bytes, (name, value)| {
                            bytes
                                .saturating_add(text_bytes(name))
                                .saturating_add(text_bytes(value))
                        },
                    ),
                };
                Ok(size::<Self>().saturating_add(payload))
            }
        }
    }

    /// The original native stop when this cause was moved from a producer.
    /// A wire-read cause makes no claim to restore undeclared native fields.
    #[implements("FSpec-FR-331-AC-80")]
    pub fn native_stop(&self) -> Option<&DiagnosticStop> {
        match &self.0 {
            DiagnosticSource::Native { stop, .. } => Some(stop.as_ref()),
            DiagnosticSource::Read(_) => None,
        }
    }

    /// The exact catalog pair carried by a refusal or native stop, if any.
    /// Catalog authority belongs to the consuming format's existing registries.
    #[implements("FSpec-FR-331-AC-80")]
    pub fn catalog_pair(&self) -> Option<(&str, &str)> {
        match &self.0 {
            DiagnosticSource::Native { stop, .. } => {
                let pair = match stop.as_ref() {
                    DiagnosticStop::Refused(record) => record.code(),
                    DiagnosticStop::KernelRefused(record) => {
                        return Some((record.code()?, record.cause()?))
                    }
                    DiagnosticStop::FamilyRefused { code, .. }
                    | DiagnosticStop::ProjectedFamilyRefused { code, .. }
                    | DiagnosticStop::ProjectedFamilyIncomplete { code, .. }
                    | DiagnosticStop::Stopped(code) => *code,
                    DiagnosticStop::AdmissionRefused(record)
                    | DiagnosticStop::AdmissionIncomplete(record) => record.catalog,
                    DiagnosticStop::Allocation { .. } | DiagnosticStop::StorageAllocation(_) => {
                        crate::diagnostic::ALLOCATION_FAILED
                    }
                    DiagnosticStop::StorageCapacity(_) => {
                        crate::diagnostic::RESERVATION_SIZE_OVERFLOW
                    }
                    DiagnosticStop::IdentityCopy(original) => identity_copy_code(original),
                    DiagnosticStop::SizeOverflow => crate::diagnostic::RESERVATION_SIZE_OVERFLOW,
                    DiagnosticStop::NativeLimit(record) => native_limit_code(record),
                    DiagnosticStop::Fault(record) => record.catalog_code(),
                    DiagnosticStop::Transition(record) => transition::transition_code(record),
                    DiagnosticStop::TransitionIdentity(record) => transition::identity_code(record),
                    _ => return None,
                };
                Some((pair.code(), pair.cause()))
            }
            DiagnosticSource::Read(Cause::SemanticIncomplete(_)) => {
                Some(("unavailable_observation", "missing-required-valuation"))
            }
            DiagnosticSource::Read(
                Cause::Refused { diagnostic } | Cause::NativeStopped { diagnostic, .. },
            ) => Some((&diagnostic.code, &diagnostic.cause)),
            DiagnosticSource::Read(_) => None,
        }
    }

    /// Whether the original/read diagnostic carries this named string payload.
    /// Structured admission paths and kernel records are never treated as text.
    #[implements("FSpec-FR-331-AC-80")]
    pub fn catalog_detail_is_text(&self, name: &str) -> bool {
        match &self.0 {
            DiagnosticSource::Read(
                Cause::Refused { diagnostic } | Cause::NativeStopped { diagnostic, .. },
            ) => matches!(diagnostic.detail.get(name), Some(DiagnosticField::Text(_))),
            DiagnosticSource::Native { stop, .. } => match stop.as_ref() {
                DiagnosticStop::Refused(record) => record.fields().contains_key(name),
                DiagnosticStop::KernelRefused(_) => true,
                DiagnosticStop::FamilyRefused { fields, .. } => fields
                    .as_ref()
                    .is_some_and(|fields| fields.contains_key(name)),
                DiagnosticStop::ProjectedFamilyRefused { fields, .. } => fields
                    .as_ref()
                    .is_some_and(|fields| fields.iter().any(|(key, _)| key == name)),
                DiagnosticStop::ProjectedFamilyIncomplete { fields, .. } => fields
                    .as_deref()
                    .is_some_and(|fields| fields.iter().any(|(key, _)| key == name)),
                DiagnosticStop::AdmissionRefused(record)
                | DiagnosticStop::AdmissionIncomplete(record) => record.fields.contains_key(name),
                DiagnosticStop::Allocation { .. } | DiagnosticStop::StorageAllocation(_) => {
                    name == "requested"
                }
                DiagnosticStop::StorageCapacity(_) => name == "upstream",
                DiagnosticStop::IdentityCopy(original) => name == identity_copy_request(original).0,
                DiagnosticStop::NativeLimit(_) => {
                    matches!(name, "kind" | "bound" | "actual" | "setting")
                }
                DiagnosticStop::Fault(fault) => {
                    matches!(name, "stage" | "invariant")
                        || fault.named().iter().any(|(key, _)| *key == name)
                }
                _ => false,
            },
            _ => false,
        }
    }

    /// Whether cloning this original empty-stream cause retains only inline data.
    /// All owned payloads and known source points require pre-funded shared storage.
    #[implements("FR-226-AC-13")]
    pub fn is_fixed_storage(&self) -> bool {
        match &self.0 {
            DiagnosticSource::Native { stop, at: None, .. } => match stop.as_ref() {
                DiagnosticStop::Budget(BudgetStop::Limit(limit)) => limit.locus().is_none(),
                DiagnosticStop::NativeLimit(limit) => limit.locus().is_none(),
                DiagnosticStop::Budget(BudgetStop::Cancelled(_))
                | DiagnosticStop::NonBoolean
                | DiagnosticStop::ContextUnavailable(_)
                | DiagnosticStop::Stopped(_)
                | DiagnosticStop::Allocation { .. }
                | DiagnosticStop::StorageAllocation(_)
                | DiagnosticStop::StorageCapacity(_)
                | DiagnosticStop::IdentityCopy(_)
                | DiagnosticStop::SizeOverflow => true,
                DiagnosticStop::Transition(_) | DiagnosticStop::TransitionIdentity(_) => true,
                DiagnosticStop::Fault(fault) => fault.named().is_empty(),
                DiagnosticStop::FamilyRefused { fields, .. } => {
                    fields.as_ref().is_none_or(BTreeMap::is_empty)
                }
                DiagnosticStop::ProjectedFamilyRefused { fields, .. } => {
                    fields.as_ref().is_none_or(|fields| fields.is_empty())
                }
                DiagnosticStop::ProjectedFamilyIncomplete { .. } => false,
                _ => false,
            },
            _ => false,
        }
    }

    #[implements("FSpec-FR-331-AC-80")]
    fn validate(&self) -> Result<(), DiagnosticWireError> {
        let DiagnosticSource::Read(cause) = &self.0 else {
            if let DiagnosticSource::Native { stop, at, .. } = &self.0 {
                return validate_native(stop, at.is_some());
            }
            unreachable!("the source has exactly the native and read alternatives")
        };
        let valid = match cause {
            Cause::SemanticIncomplete(record) => {
                record.value_path.validate_semantic_incomplete().is_ok()
            }
            Cause::LimitReached { limit, setting, .. } => setting == limit.setting(),
            Cause::Accounting { limit, setting, .. } => setting == &limit.setting(),
            Cause::Cancelled { .. }
            | Cause::NonBoolean { .. }
            | Cause::ContextUnavailable { .. } => true,
            Cause::Refused { diagnostic } => {
                diagnostic.validate()?;
                true
            }
            Cause::NativeStopped {
                outcome,
                diagnostic,
                ..
            } => {
                diagnostic.validate()?;
                if diagnostic.code == "invalid_model_transition" {
                    return Err(DiagnosticWireError::InvalidCause);
                }
                match outcome {
                    NativeOutcome::Incomplete => matches!(
                        diagnostic.detail.get("path"),
                        Some(DiagnosticField::Path(_))
                    ),
                    NativeOutcome::Fault => {
                        diagnostic.code == "runtime_invariant"
                            && diagnostic.cause == "established-invariant-broken"
                            && matches!(
                                diagnostic.detail.get("stage"),
                                Some(DiagnosticField::Text(_))
                            )
                            && matches!(
                                diagnostic.detail.get("invariant"),
                                Some(DiagnosticField::Text(_))
                            )
                    }
                    NativeOutcome::Stopped => true,
                }
            }
            Cause::UndefinedEvaluation { cause, detail, .. } => {
                undefined_detail_valid(cause, detail)
            }
        };
        if valid {
            Ok(())
        } else {
            Err(DiagnosticWireError::InvalidCause)
        }
    }
}

#[implements("FR-226-AC-13", "FSpec-FR-331-AC-80")]
fn native_limit_code(record: &crate::diagnostic::LimitExceeded) -> CatalogCode {
    CatalogCode::new("stage_limit_exceeded", record.kind().catalog_cause())
}

#[implements("FR-226-AC-13", "FSpec-FR-331-AC-80")]
fn scalar_cap(grant: &DiagnosticGrant, record: &Incomplete) -> u64 {
    let limits = &grant.scalar_limits;
    match record.limit_kind {
        LimitKind::IntegerBits => limits.integer_bits,
        LimitKind::DecimalDigits => limits.decimal_digits,
        LimitKind::ScaleExpansion => limits.scale_expansion,
        LimitKind::TextInputBytes => limits.text_input_bytes,
        LimitKind::TextScalars => limits.text_scalars,
        LimitKind::NormalizedScalars => limits.normalized_scalars,
        LimitKind::UnitEdges => limits.unit_edges,
        LimitKind::ValueOccurrences => limits.value_occurrences,
        LimitKind::WorkUnits => limits.work_units,
        LimitKind::ResultUnits => limits.result_units,
        LimitKind::ProjectionBytes => limits.projection_bytes,
        LimitKind::LiveOccurrences => record.limit,
    }
}

#[implements("FSpec-FR-331-AC-80")]
fn undefined_detail_valid(reason: &str, fields: &BTreeMap<String, String>) -> bool {
    undefined_fields_valid(reason, fields.keys().map(String::as_str))
}

#[implements("FSpec-FR-331-AC-80")]
fn undefined_fields_valid<'a>(reason: &str, fields: impl Iterator<Item = &'a str>) -> bool {
    let permitted: &[&str] = match reason {
        "division-by-zero" | "ieee-not-finite" | "empty-reduction" | "none-value"
        | "no-element" | "sum-out-of-domain" | "malformed-number" => return fields.count() == 0,
        "absent-key" => &["population", "binding", "key", "locus"],
        "precondition-false" => &["operation", "selected", "receiver", "locus"],
        "incomplete-closure" => &["closure", "queried_type", "uncovered_subtypes"],
        "only-not-one" => &["population", "locus", "row", "found"],
        _ => return false,
    };
    let mut seen = false;
    for name in fields {
        seen = true;
        if !permitted.contains(&name) {
            return false;
        }
    }
    seen
}

#[implements("FSpec-FR-331-AC-80")]
/// The original budget-specific wire checks, shared by both native entries.
#[implements("FR-226-AC-13", "FSpec-FR-331-AC-80")]
fn validate_budget(stop: &BudgetStop) -> Result<(), DiagnosticWireError> {
    match stop {
        BudgetStop::Limit(limit)
            if !matches!(
                limit.setting(),
                Setting::ExpansionMaxCandidates | Setting::AnalysisRetainedBytes
            ) =>
        {
            Err(DiagnosticWireError::LimitSetting)
        }
        BudgetStop::NotHeld(_) => Err(DiagnosticWireError::LimitSetting),
        BudgetStop::Accounting(record) if record.next_charge.is_negative() => {
            Err(DiagnosticWireError::NonnegativeDecimal)
        }
        _ => Ok(()),
    }
}

fn validate_native(stop: &DiagnosticStop, has_point: bool) -> Result<(), DiagnosticWireError> {
    let generic_pair_valid = match stop {
        DiagnosticStop::Refused(record) => {
            transition::generic_pair_valid(record.code(), Some(record.fields()), true)
        }
        DiagnosticStop::FamilyRefused { code, fields } => {
            transition::generic_pair_valid(*code, fields.as_ref(), true)
        }
        DiagnosticStop::ProjectedFamilyRefused { code, fields } => {
            transition::generic_pair_valid_with_fields(
                *code,
                fields.as_ref().is_some_and(|fields| !fields.is_empty()),
                true,
            )
        }
        DiagnosticStop::ProjectedFamilyIncomplete {
            code, value_path, ..
        } => {
            code.code() == "unavailable_observation"
                && code.cause() == "missing-required-valuation"
                && value_path.validate_semantic_incomplete().is_ok()
        }
        DiagnosticStop::Stopped(code) => transition::generic_pair_valid(*code, None, false),
        DiagnosticStop::AdmissionRefused(record) | DiagnosticStop::AdmissionIncomplete(record) => {
            transition::generic_pair_valid(record.catalog, Some(&record.fields), false)
        }
        DiagnosticStop::Budget(_)
        | DiagnosticStop::KernelAccounting { .. }
        | DiagnosticStop::KernelRefused(_)
        | DiagnosticStop::Allocation { .. }
        | DiagnosticStop::StorageAllocation(_)
        | DiagnosticStop::StorageCapacity(_)
        | DiagnosticStop::IdentityCopy(_)
        | DiagnosticStop::SizeOverflow
        | DiagnosticStop::NativeLimit(_)
        | DiagnosticStop::Transition(_)
        | DiagnosticStop::TransitionIdentity(_)
        | DiagnosticStop::Fault(_)
        | DiagnosticStop::KernelUndefined(_)
        | DiagnosticStop::FamilyUndefined(_)
        | DiagnosticStop::ProjectedFamilyUndefined(_)
        | DiagnosticStop::NonBoolean
        | DiagnosticStop::ContextUnavailable(_) => true,
    };
    if !generic_pair_valid {
        return Err(DiagnosticWireError::InvalidCause);
    }
    match stop {
        DiagnosticStop::Transition(record) => {
            transition::Site::of(record.site())?;
            if matches!(
                record.cause(),
                filament_semantic_value::model_transition::TransitionCause::NullReceiver
            ) && record.site()
                != filament_semantic_value::model_transition::TransitionSite::Receiver
            {
                return Err(DiagnosticWireError::InvalidCause);
            }
        }
        DiagnosticStop::KernelUndefined(_)
        | DiagnosticStop::FamilyUndefined(_)
        | DiagnosticStop::ProjectedFamilyUndefined(_)
            if !has_point =>
        {
            return Err(DiagnosticWireError::UndefinedLocusUnavailable)
        }
        DiagnosticStop::FamilyUndefined(record)
            if !undefined_fields_valid(record.reason.as_str(), record.fields.keys().copied()) =>
        {
            return Err(DiagnosticWireError::InvalidCause)
        }
        DiagnosticStop::ProjectedFamilyUndefined(record)
            if !undefined_fields_valid(
                record.reason.as_str(),
                record.fields.iter().map(|(key, _)| key),
            ) =>
        {
            return Err(DiagnosticWireError::InvalidCause)
        }
        DiagnosticStop::NativeLimit(limit) if limit.setting() != Setting::IdentityInputBytes => {
            return Err(DiagnosticWireError::LimitSetting)
        }
        DiagnosticStop::Budget(stop) => validate_budget(stop)?,
        DiagnosticStop::KernelAccounting { record, .. } if record.next_charge.is_negative() => {
            return Err(DiagnosticWireError::NonnegativeDecimal)
        }
        DiagnosticStop::KernelRefused(record) if record.code().is_none() => {
            return Err(DiagnosticWireError::RefusalRecordUnavailable)
        }
        DiagnosticStop::AdmissionRefused(record) | DiagnosticStop::AdmissionIncomplete(record)
            if record
                .fields
                .keys()
                .any(|name| matches!(*name, "path" | "kernel")) =>
        {
            return Err(DiagnosticWireError::DuplicateDetail)
        }
        DiagnosticStop::Fault(record)
            if record
                .named()
                .iter()
                .any(|(name, _)| matches!(*name, "stage" | "invariant" | "kernel")) =>
        {
            return Err(DiagnosticWireError::DuplicateDetail)
        }
        _ => {}
    }
    Ok(())
}

struct NativeCauseRef<'a, Where> {
    stop: &'a DiagnosticStop,
    at: Option<&'a Where>,
    grant: &'a DiagnosticGrant,
}

impl<Where: Serialize> Serialize for NativeCauseRef<'_, Where> {
    #[implements("FSpec-FR-331-AC-80")]
    fn serialize<S: Serializer>(&self, serializer: S) -> Result<S::Ok, S::Error> {
        match self.stop {
            DiagnosticStop::Transition(record) => {
                transition::serialize_transition(record, self.at, serializer)
            }
            DiagnosticStop::TransitionIdentity(record) => {
                transition::serialize_identity(record, self.at, serializer)
            }
            DiagnosticStop::NativeLimit(record) => serialize_native_stopped(
                serializer,
                "stopped",
                CatalogRef {
                    code: native_limit_code(record),
                    detail: DetailRef::NativeLimit(record),
                },
                self.at,
            ),
            DiagnosticStop::Budget(BudgetStop::Limit(record)) => {
                let (limit, setting) = match record.setting() {
                    Setting::ExpansionMaxCandidates => {
                        ("max_candidates", "expansion.max_candidates")
                    }
                    Setting::AnalysisRetainedBytes => ("retained_bytes", "analysis.retained_bytes"),
                    _ => return Err(serde::ser::Error::custom(DiagnosticWireError::LimitSetting)),
                };
                let mut fields = serializer.serialize_struct("DiagnosticLimitReached", 5)?;
                fields.serialize_field("type", "limit-reached")?;
                fields.serialize_field("limit", limit)?;
                fields.serialize_field("setting", setting)?;
                fields.serialize_field("value", &U64String(record.configured_bound()))?;
                fields.serialize_field("attempted", &DisplayCount(&record.actual()))?;
                fields.end()
            }
            DiagnosticStop::Budget(BudgetStop::Accounting(record)) => {
                serialize_accounting(serializer, record, scalar_cap(self.grant, record))
            }
            DiagnosticStop::Budget(BudgetStop::NotHeld(_)) => {
                Err(serde::ser::Error::custom(DiagnosticWireError::LimitSetting))
            }
            DiagnosticStop::KernelAccounting {
                record,
                configured_limit,
            } => serialize_accounting(serializer, record, *configured_limit),
            DiagnosticStop::Budget(BudgetStop::Cancelled(source)) => {
                let mut fields = serializer.serialize_struct("DiagnosticCancelled", 2)?;
                fields.serialize_field("type", "cancelled")?;
                fields.serialize_field(
                    "source",
                    match source {
                        CancelCause::Requested => "requested",
                        CancelCause::Deadline => "deadline",
                    },
                )?;
                fields.end()
            }
            DiagnosticStop::Refused(record) => serialize_refused(
                serializer,
                CatalogRef {
                    code: record.code(),
                    detail: DetailRef::Fields(Some(record.fields())),
                },
            ),
            DiagnosticStop::KernelRefused(refusal) => {
                // This existing owning conversion runs only inside the caller's
                // admitted output renderer. Native retention never calls it.
                let record = kernel_refusal_record(refusal, None).ok_or_else(|| {
                    serde::ser::Error::custom(DiagnosticWireError::RefusalRecordUnavailable)
                })?;
                serialize_refused(
                    serializer,
                    CatalogRef {
                        code: record.code(),
                        detail: DetailRef::Fields(Some(record.fields())),
                    },
                )
            }
            DiagnosticStop::FamilyRefused { code, fields } => serialize_refused(
                serializer,
                CatalogRef {
                    code: *code,
                    detail: DetailRef::Fields(fields.as_ref()),
                },
            ),
            DiagnosticStop::ProjectedFamilyRefused { code, fields } => serialize_refused(
                serializer,
                CatalogRef {
                    code: *code,
                    detail: DetailRef::ProjectedFields(fields.as_deref()),
                },
            ),
            DiagnosticStop::ProjectedFamilyIncomplete {
                code,
                fields,
                value_path,
                location,
                ..
            } => serialize_family_incomplete(
                serializer,
                *code,
                fields.as_deref(),
                location,
                value_path,
                self.at,
            ),
            DiagnosticStop::AdmissionRefused(record) => serialize_refused(
                serializer,
                CatalogRef {
                    code: record.catalog,
                    detail: DetailRef::Admission(record),
                },
            ),
            DiagnosticStop::AdmissionIncomplete(record) => serialize_native_stopped(
                serializer,
                "incomplete",
                CatalogRef {
                    code: record.catalog,
                    detail: DetailRef::Admission(record),
                },
                self.at,
            ),
            DiagnosticStop::IdentityCopy(original) => serialize_native_stopped(
                serializer,
                "stopped",
                CatalogRef {
                    code: identity_copy_code(original),
                    detail: DetailRef::IdentityCopy(original),
                },
                self.at,
            ),
            DiagnosticStop::StorageAllocation(request) => serialize_native_stopped(
                serializer,
                "stopped",
                CatalogRef {
                    code: crate::diagnostic::ALLOCATION_FAILED,
                    detail: DetailRef::Storage("requested", request),
                },
                self.at,
            ),
            DiagnosticStop::StorageCapacity(request) => serialize_native_stopped(
                serializer,
                "stopped",
                CatalogRef {
                    code: crate::diagnostic::RESERVATION_SIZE_OVERFLOW,
                    detail: DetailRef::Storage("upstream", request),
                },
                self.at,
            ),
            DiagnosticStop::Allocation { requested } => serialize_native_stopped(
                serializer,
                "stopped",
                CatalogRef {
                    code: crate::diagnostic::ALLOCATION_FAILED,
                    detail: DetailRef::Allocation(requested),
                },
                self.at,
            ),
            DiagnosticStop::SizeOverflow => serialize_native_stopped(
                serializer,
                "stopped",
                CatalogRef {
                    code: crate::diagnostic::RESERVATION_SIZE_OVERFLOW,
                    detail: DetailRef::Fields(None),
                },
                self.at,
            ),
            DiagnosticStop::Fault(fault) => serialize_native_stopped(
                serializer,
                "fault",
                CatalogRef {
                    code: fault.catalog_code(),
                    detail: DetailRef::Fault(fault),
                },
                self.at,
            ),
            DiagnosticStop::Stopped(code) => serialize_native_stopped(
                serializer,
                "stopped",
                CatalogRef {
                    code: *code,
                    detail: DetailRef::Fields(None),
                },
                self.at,
            ),
            DiagnosticStop::NonBoolean => {
                let mut fields = serializer.serialize_struct(
                    "DiagnosticNonBoolean",
                    if self.at.is_some() { 2 } else { 1 },
                )?;
                fields.serialize_field("type", "non-boolean")?;
                if let Some(at) = self.at {
                    fields.serialize_field("where", at)?;
                }
                fields.end()
            }
            DiagnosticStop::ContextUnavailable(reason) => {
                let mut fields = serializer.serialize_struct(
                    "DiagnosticContextUnavailable",
                    if self.at.is_some() { 3 } else { 2 },
                )?;
                fields.serialize_field("type", "context-unavailable")?;
                fields.serialize_field(
                    "reason",
                    match reason {
                        DiagnosticContextUnavailable::DependencyUnvisited => "dependency-unvisited",
                        DiagnosticContextUnavailable::RequiredProducerContextUnavailable => {
                            "required-producer-context-unavailable"
                        }
                    },
                )?;
                if let Some(at) = self.at {
                    fields.serialize_field("where", at)?;
                }
                fields.end()
            }
            DiagnosticStop::KernelUndefined(reason) => {
                let mut fields = serializer.serialize_struct("DiagnosticUndefined", 3)?;
                fields.serialize_field("type", "undefined-evaluation")?;
                fields.serialize_field(
                    "where",
                    self.at.ok_or_else(|| {
                        serde::ser::Error::custom(DiagnosticWireError::UndefinedLocusUnavailable)
                    })?,
                )?;
                fields.serialize_field("cause", kernel_undefined_ref(reason))?;
                fields.end()
            }
            DiagnosticStop::FamilyUndefined(record) => serialize_family_undefined(
                serializer,
                record.reason.as_str(),
                DetailRef::Fields(Some(&record.fields)),
                record.fields.is_empty(),
                self.at,
            ),
            DiagnosticStop::ProjectedFamilyUndefined(record) => serialize_family_undefined(
                serializer,
                record.reason.as_str(),
                DetailRef::ProjectedFields(Some(&record.fields)),
                record.fields.is_empty(),
                self.at,
            ),
        }
    }
}

/// Both native field owners use the same closed undefined envelope by borrow.
#[implements("FSpec-FR-331-AC-80", "FR-226-AC-13")]
fn serialize_family_undefined<S: Serializer, Where: Serialize>(
    serializer: S,
    reason: &str,
    detail: DetailRef<'_>,
    empty: bool,
    at: Option<&Where>,
) -> Result<S::Ok, S::Error> {
    let mut fields =
        serializer.serialize_struct("DiagnosticUndefined", if empty { 3 } else { 4 })?;
    fields.serialize_field("type", "undefined-evaluation")?;
    fields.serialize_field(
        "where",
        at.ok_or_else(|| {
            serde::ser::Error::custom(DiagnosticWireError::UndefinedLocusUnavailable)
        })?,
    )?;
    fields.serialize_field("cause", reason)?;
    if !empty {
        fields.serialize_field("detail", &detail)?;
    }
    fields.end()
}

/// Serialize the original semantic-incomplete catalog record after its owner-funded projection.
#[implements("FSpec-FR-331-AC-87", "FR-226-AC-13")]
fn serialize_family_incomplete<S: Serializer, Where: Serialize>(
    serializer: S,
    code: CatalogCode,
    fields: Option<&ProjectedFields>,
    location: &crate::expression_location_wire::ExpressionLocationWire,
    value_path: &crate::runtime_value_path_wire::RuntimeValuePathWire,
    at: Option<&Where>,
) -> Result<S::Ok, S::Error> {
    if code.code() != "unavailable_observation" || code.cause() != "missing-required-valuation" {
        return Err(serde::ser::Error::custom(DiagnosticWireError::InvalidCause));
    }
    SemanticIncompleteEnvelope::SemanticIncomplete(SemanticIncompleteWire {
        code: SemanticIncompleteCode::UnavailableObservation,
        cause: SemanticIncompleteCause::MissingRequiredValuation,
        fields: SemanticFields(fields),
        location,
        value_path,
        at,
    })
    .serialize(serializer)
}

struct DisplayCount<'a, T>(&'a T);
impl<T: core::fmt::Display> Serialize for DisplayCount<'_, T> {
    #[implements("FSpec-FR-331-AC-80")]
    fn serialize<S: Serializer>(&self, serializer: S) -> Result<S::Ok, S::Error> {
        serializer.collect_str(self.0)
    }
}

#[implements("FSpec-FR-331-AC-80")]
fn serialize_accounting<S: Serializer>(
    serializer: S,
    record: &Incomplete,
    cap: u64,
) -> Result<S::Ok, S::Error> {
    let mut fields = serializer.serialize_struct("DiagnosticAccounting", 7)?;
    fields.serialize_field("type", "accounting")?;
    fields.serialize_field("limit", record.limit_kind.as_str())?;
    fields.serialize_field("value", &U64String(cap))?;
    fields.serialize_field("setting", &AccountingSetting(record.limit_kind))?;
    fields.serialize_field("consumed", &U64String(record.consumed))?;
    fields.serialize_field("next_charge", &DisplayCount(&record.next_charge))?;
    fields.serialize_field("charge_point", record.charge_point.as_str())?;
    fields.end()
}

struct AccountingSetting(LimitKind);
impl core::fmt::Display for AccountingSetting {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        match self.0 {
            LimitKind::LiveOccurrences => f.write_str("evaluation.live_occurrences"),
            kind => write!(f, "accounting.{}", kind.as_str()),
        }
    }
}
impl Serialize for AccountingSetting {
    #[implements("FSpec-FR-331-AC-80")]
    fn serialize<S: Serializer>(&self, serializer: S) -> Result<S::Ok, S::Error> {
        serializer.collect_str(self)
    }
}

#[implements("FSpec-FR-331-AC-80")]
fn serialize_refused<S: Serializer>(
    serializer: S,
    diagnostic: CatalogRef<'_>,
) -> Result<S::Ok, S::Error> {
    let mut fields = serializer.serialize_struct("DiagnosticRefused", 2)?;
    fields.serialize_field("type", "refused")?;
    fields.serialize_field("diagnostic", &diagnostic)?;
    fields.end()
}

#[implements("FSpec-FR-331-AC-80")]
fn serialize_native_stopped<S: Serializer, Where: Serialize>(
    serializer: S,
    outcome: &str,
    diagnostic: CatalogRef<'_>,
    at: Option<&Where>,
) -> Result<S::Ok, S::Error> {
    let mut fields =
        serializer.serialize_struct("DiagnosticNativeStopped", if at.is_some() { 4 } else { 3 })?;
    fields.serialize_field("type", "native-stopped")?;
    fields.serialize_field("outcome", outcome)?;
    fields.serialize_field("diagnostic", &diagnostic)?;
    if let Some(at) = at {
        fields.serialize_field("where", at)?;
    }
    fields.end()
}

struct CatalogRef<'a> {
    code: CatalogCode,
    detail: DetailRef<'a>,
}
impl Serialize for CatalogRef<'_> {
    #[implements("FSpec-FR-331-AC-80")]
    fn serialize<S: Serializer>(&self, serializer: S) -> Result<S::Ok, S::Error> {
        let has_detail = match &self.detail {
            DetailRef::Transition(transition::Detail::None) => false,
            DetailRef::Transition(_) => true,
            DetailRef::Fields(fields) => fields.is_some_and(|v| !v.is_empty()),
            DetailRef::ProjectedFields(fields) => fields.is_some_and(|v| !v.is_empty()),
            DetailRef::Admission(_)
            | DetailRef::Fault(_)
            | DetailRef::Allocation(_)
            | DetailRef::Storage(_, _)
            | DetailRef::IdentityCopy(_)
            | DetailRef::NativeLimit(_) => true,
        };
        let mut fields =
            serializer.serialize_struct("DiagnosticCause", if has_detail { 3 } else { 2 })?;
        fields.serialize_field("code", self.code.code())?;
        fields.serialize_field("cause", self.code.cause())?;
        if has_detail {
            fields.serialize_field("detail", &self.detail)?;
        }
        fields.end()
    }
}

#[implements("FSpec-FR-331-AC-80")]
fn identity_copy_code(
    original: &filament_exact::IdentityCopyError<core::convert::Infallible>,
) -> CatalogCode {
    match original {
        filament_exact::IdentityCopyError::Policy(never) => match *never {},
        filament_exact::IdentityCopyError::Allocation { .. } => {
            crate::diagnostic::ALLOCATION_FAILED
        }
        filament_exact::IdentityCopyError::Capacity { .. } => {
            crate::diagnostic::RESERVATION_SIZE_OVERFLOW
        }
    }
}

/// Exact's original copy contract names bytes (including its declared MAX
/// overflow sentinel). Retain that native amount and capacity classification.
#[implements("FSpec-FR-331-AC-80")]
fn identity_copy_request(
    original: &filament_exact::IdentityCopyError<core::convert::Infallible>,
) -> (&'static str, StorageRequest) {
    match original {
        filament_exact::IdentityCopyError::Policy(never) => match *never {},
        filament_exact::IdentityCopyError::Allocation { requested } => (
            "requested",
            StorageRequest::new(*requested, StorageUnit::Bytes),
        ),
        filament_exact::IdentityCopyError::Capacity { requested } => (
            "upstream",
            StorageRequest::new(*requested, StorageUnit::Bytes),
        ),
    }
}

struct StorageRequestRef<'a>(&'a StorageRequest);
impl core::fmt::Display for StorageRequestRef<'_> {
    #[implements("FSpec-FR-331-AC-80")]
    fn fmt(&self, formatter: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        let unit = match self.0.unit() {
            StorageUnit::Bytes => "bytes",
            StorageUnit::AdditionalElements => "additional-elements",
        };
        write!(formatter, "{unit}:{}", self.0.amount())
    }
}
impl Serialize for StorageRequestRef<'_> {
    #[implements("FSpec-FR-331-AC-80")]
    fn serialize<S: Serializer>(&self, serializer: S) -> Result<S::Ok, S::Error> {
        serializer.collect_str(self)
    }
}

enum DetailRef<'a> {
    Transition(transition::Detail),
    NativeLimit(&'a crate::diagnostic::LimitExceeded),
    Allocation(&'a usize),
    Storage(&'static str, &'a StorageRequest),
    IdentityCopy(&'a filament_exact::IdentityCopyError<core::convert::Infallible>),
    Fields(Option<&'a BTreeMap<&'static str, String>>),
    ProjectedFields(Option<&'a ProjectedFields>),
    Admission(&'a AdmissionRecord),
    Fault(&'a InternalFault),
}
impl Serialize for DetailRef<'_> {
    #[implements("FSpec-FR-331-AC-80")]
    fn serialize<S: Serializer>(&self, serializer: S) -> Result<S::Ok, S::Error> {
        if let Self::Transition(detail) = self {
            return detail.serialize(serializer);
        }
        let mut fields = serializer.serialize_map(None)?;
        match self {
            Self::Transition(_) => unreachable!("transition detail delegates to its native codec"),
            Self::NativeLimit(record) => {
                // Borrow the owning stage-limit fields directly. Calling its
                // catalog_fields() would allocate and render after the stop.
                fields.serialize_entry("kind", record.kind().catalog_cause())?;
                fields.serialize_entry("bound", &U64String(record.configured_bound()))?;
                fields.serialize_entry("actual", &DisplayCount(&record.actual()))?;
                fields.serialize_entry("setting", record.setting().name())?;
            }
            Self::Allocation(requested) => {
                fields.serialize_entry("requested", &DisplayCount(*requested))?;
            }
            Self::Storage(name, request) => {
                fields.serialize_entry(name, &StorageRequestRef(request))?;
            }
            Self::IdentityCopy(original) => {
                let (name, request) = identity_copy_request(original);
                fields.serialize_entry(name, &StorageRequestRef(&request))?;
            }
            Self::Fields(Some(values)) => {
                for (name, value) in *values {
                    fields.serialize_entry(name, value)?;
                }
            }
            Self::ProjectedFields(Some(values)) => {
                for (name, value) in values.iter() {
                    fields.serialize_entry(name, value)?;
                }
            }
            Self::Fields(None) | Self::ProjectedFields(None) => {}
            Self::Admission(record) => {
                for (name, value) in &record.fields {
                    fields.serialize_entry(name, value)?;
                }
                fields.serialize_entry("path", &AdmissionPath::from(record.path.as_slice()))?;
                if let Some(kernel) = record.kernel {
                    fields.serialize_entry("kernel", &KernelConstruction(kernel))?;
                }
            }
            Self::Fault(fault) => {
                for (name, value) in fault.named() {
                    fields.serialize_entry(name, value)?;
                }
                fields.serialize_entry("stage", fault.stage())?;
                fields.serialize_entry("invariant", fault.invariant())?;
                if let Some(kernel) = fault.kernel_cause() {
                    fields.serialize_entry("kernel", &KernelInvariant(kernel))?;
                }
            }
        }
        fields.end()
    }
}

fn kernel_undefined_ref(reason: &Undefined) -> &'static str {
    match reason {
        Undefined::DivisionByZero => "division-by-zero",
        Undefined::IeeeNotFinite => "ieee-not-finite",
        Undefined::EmptyReduction => "empty-reduction",
        Undefined::NoneValue => "none-value",
        Undefined::NoElement => "no-element",
        Undefined::SumOutOfDomain => "sum-out-of-domain",
        Undefined::MalformedNumber => "malformed-number",
    }
}

fn integer_bytes(value: &Integer) -> u128 {
    // A magnitude bit always bounds a decimal output byte. This uses native
    // limb metadata; decimal_digits itself would materialize decimal text.
    u128::from(value.magnitude_bits()).saturating_add(1)
}

fn rational_bytes(value: &filament_exact::Rational) -> u128 {
    integer_bytes(value.numerator()).saturating_add(integer_bytes(value.denominator()))
}

fn text_fields_bytes<'a>(fields: impl Iterator<Item = (&'a str, &'a str)>) -> u128 {
    fields.fold(0_u128, |bytes, (name, value)| {
        bytes
            .saturating_add(size::<(String, DiagnosticField)>())
            .saturating_add(text_bytes(name))
            .saturating_add(text_bytes(value))
    })
}

#[implements("FR-069-AC-4")]
fn projected_fields_bytes(fields: &ProjectedFields) -> u128 {
    // The native owner holds initialized (static-name, String) Vec entries.
    // Borrowed static names are not additional owned UTF-8 buffers.
    fields.iter().fold(0_u128, |bytes, (_, value)| {
        bytes
            .saturating_add(size::<(&'static str, String)>())
            .saturating_add(text_bytes(value))
    })
}

#[implements("FR-069-AC-4")]
fn admission_bytes(record: &AdmissionRecord) -> u128 {
    record
        .path
        .iter()
        .fold(
            text_fields_bytes(
                record
                    .fields
                    .iter()
                    .map(|(&name, value)| (name, value.as_str())),
            ),
            |bytes, step| {
                bytes
                    .saturating_add(size::<filament_semantic_value::admission::PathStep>())
                    .saturating_add(match step {
                        filament_semantic_value::admission::PathStep::Field(name) => {
                            text_bytes(name)
                        }
                        filament_semantic_value::admission::PathStep::OptionValue
                        | filament_semantic_value::admission::PathStep::Index(_) => 0,
                    })
            },
        )
        .saturating_add(record.kernel.map_or(0, |_| size::<KernelConstruction>()))
}

#[implements("FR-069-AC-4")]
fn native_payload_bytes<E>(
    stop: &DiagnosticStop,
    node_bytes: &mut impl FnMut(&filament_exact::NodeKey) -> Result<u128, E>,
) -> Result<u128, E> {
    Ok(match stop {
        DiagnosticStop::Budget(BudgetStop::Limit(_))
        | DiagnosticStop::Budget(BudgetStop::Cancelled(_))
        | DiagnosticStop::Budget(BudgetStop::NotHeld(_))
        | DiagnosticStop::Stopped(_)
        | DiagnosticStop::NonBoolean
        | DiagnosticStop::KernelUndefined(_)
        | DiagnosticStop::ContextUnavailable(_)
        | DiagnosticStop::Allocation { .. }
        | DiagnosticStop::StorageAllocation(_)
        | DiagnosticStop::StorageCapacity(_)
        | DiagnosticStop::IdentityCopy(_)
        | DiagnosticStop::Transition(_)
        | DiagnosticStop::TransitionIdentity(_)
        | DiagnosticStop::SizeOverflow
        | DiagnosticStop::NativeLimit(_) => 0,
        DiagnosticStop::Budget(BudgetStop::Accounting(record)) => {
            integer_bytes(&record.next_charge)
        }
        DiagnosticStop::KernelAccounting { record, .. } => integer_bytes(&record.next_charge),
        DiagnosticStop::Refused(record) => text_fields_bytes(
            record
                .fields()
                .iter()
                .map(|(&name, value)| (name, value.as_str())),
        ),
        DiagnosticStop::KernelRefused(refusal) => kernel_refusal_bytes(refusal, node_bytes)?,
        DiagnosticStop::FamilyRefused { fields, .. } => fields.as_ref().map_or(0, |fields| {
            text_fields_bytes(fields.iter().map(|(&name, value)| (name, value.as_str())))
        }),
        DiagnosticStop::ProjectedFamilyRefused { fields, .. } => {
            fields.as_deref().map_or(0, projected_fields_bytes)
        }
        DiagnosticStop::AdmissionRefused(record) | DiagnosticStop::AdmissionIncomplete(record) => {
            admission_bytes(record)
        }
        DiagnosticStop::Fault(fault) => text_bytes(fault.stage())
            .saturating_add(text_bytes(fault.invariant()))
            .saturating_add(text_fields_bytes(
                fault
                    .named()
                    .iter()
                    .map(|(name, value)| (*name, value.as_str())),
            ))
            .saturating_add(
                fault
                    .kernel_cause()
                    .map_or(0, |_| size::<KernelInvariant>()),
            ),
        DiagnosticStop::ProjectedFamilyUndefined(record) => projected_fields_bytes(&record.fields),
        DiagnosticStop::ProjectedFamilyIncomplete {
            fields,
            value_path,
            location,
            ..
        } => fields
            .as_deref()
            .map_or(0, projected_fields_bytes)
            .saturating_add(value_path.retained_bytes())
            .saturating_add(location.retained_bytes()),
        DiagnosticStop::FamilyUndefined(record) => text_fields_bytes(
            record
                .fields
                .iter()
                .map(|(&name, value)| (name, value.as_str())),
        ),
    })
}

#[implements("FR-069-AC-4")]
fn kernel_refusal_bytes<E>(
    refusal: &filament_exact::Refusal,
    node_bytes: &mut impl FnMut(&filament_exact::NodeKey) -> Result<u128, E>,
) -> Result<u128, E> {
    use filament_exact::{InexactTarget, Refusal, UnitId};
    Ok(match refusal {
        Refusal::InexactDecimal { target } | Refusal::InexactConversion { target } => {
            match target {
                InexactTarget::Decimal(value) => {
                    integer_bytes(value.lower()).saturating_add(integer_bytes(value.upper()))
                }
                InexactTarget::Integer(value) => {
                    integer_bytes(value.lower()).saturating_add(integer_bytes(value.upper()))
                }
            }
        }
        Refusal::DecimalOutOfDomain { target } => {
            integer_bytes(target.lower()).saturating_add(integer_bytes(target.upper()))
        }
        Refusal::DivisionOutOfDomain { domain, .. } | Refusal::ModuloOutOfDomain { domain } => {
            integer_bytes(domain.lower()).saturating_add(integer_bytes(domain.upper()))
        }
        Refusal::IntegerOutOfDomain { target } => {
            integer_bytes(target.lower()).saturating_add(integer_bytes(target.upper()))
        }
        Refusal::RationalOutOfDomain { target } | Refusal::IeeeRationalOutOfDomain { target } => {
            integer_bytes(target.numerator().lower())
                .saturating_add(integer_bytes(target.numerator().upper()))
                .saturating_add(integer_bytes(target.denominator().lower()))
                .saturating_add(integer_bytes(target.denominator().upper()))
        }
        Refusal::ForeignReference { required, supplied } => {
            node_bytes(required.root_type())?.saturating_add(node_bytes(supplied.root_type())?)
        }
        Refusal::BoundedQuantityOutOfDomain { target } => {
            let mut bytes =
                rational_bytes(target.min()).saturating_add(rational_bytes(target.max()));
            match target.unit() {
                UnitId::Declared(key) => bytes = bytes.saturating_add(node_bytes(key)?),
                UnitId::Compound(terms) => {
                    for (key, exponent) in terms.iter() {
                        bytes = bytes
                            .saturating_add(node_bytes(key)?)
                            .saturating_add(integer_bytes(exponent));
                    }
                }
            }
            bytes
        }
        Refusal::TextLengthOutOfDomain { .. }
        | Refusal::IeeeNotExact { .. }
        | Refusal::IeeeNanPayloadNotRepresentable { .. }
        | Refusal::CardinalityOutOfBound { .. }
        | Refusal::CheckedInvariant { .. } => 0,
    })
}

#[cfg(test)]
mod storage_tests;
