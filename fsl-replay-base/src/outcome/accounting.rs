// SPDX-License-Identifier: AGPL-3.0-or-later
//! FSpec FR-331 accounting, shared by provider answers and native outcomes.
//!
//! The accounting member set is declared once. Warning and diagnostic payloads
//! remain owned by their producing interfaces. Native admission additionally
//! checks the seed domain and document-held references against the selected graph.

use ix_trace_rs::implements;
use std::collections::{BTreeMap, BTreeSet};

use filament_contract_model::CheckedNodeId;
use filament_exact::{Bounds, Stop, StorageBudget, StorageLease};
use fsl_foundation::budget::OutputAdmission;
use fsl_foundation::RequestIndex;
use serde::{Deserialize, Serialize};

use crate::proof_result::settling::retained_warning_count;
use crate::shared_wire::MAX_SAFE_COUNT as MAX_COUNT;

/// The accounting core of a native FSL analysis item.
pub type ItemAccounting = AccountingRecord<crate::proof_result::RecordedWarning>;

/// An FR-331 safe JSON count.
#[derive(Clone, Copy, Debug, Eq, Ord, PartialEq, PartialOrd, Serialize)]
#[serde(transparent)]
pub struct AccountingCount(u64);

impl AccountingCount {
    /// Admit a count without narrowing or rounding it.
    ///
    /// # Errors
    /// Returns `UnsafeCount` above the RFC 8785 exact-integer range.
    #[implements("FR-621-AC-38")]
    pub fn new(value: u64) -> Result<Self, AccountingError> {
        (value <= MAX_COUNT)
            .then_some(Self(value))
            .ok_or(AccountingError::UnsafeCount)
    }

    /// The exact count.
    pub const fn get(self) -> u64 {
        self.0
    }
}

impl<'de> Deserialize<'de> for AccountingCount {
    fn deserialize<D: serde::Deserializer<'de>>(decoder: D) -> Result<Self, D::Error> {
        Self::new(u64::deserialize(decoder)?).map_err(serde::de::Error::custom)
    }
}

/// A canonical nonnegative decimal seed. Provider admission accepts FR-331's
/// Decimal domain; native projection additionally requires an unsigned 64-bit seed.
#[derive(Clone, Debug, Eq, PartialEq, Serialize)]
#[serde(transparent)]
pub struct AccountingSeed(String);

impl AccountingSeed {
    /// A native seed, with no loss of its high bits.
    #[implements("FR-286-AC-32")]
    pub fn native(seed: u64) -> Self {
        Self(seed.to_string())
    }

    /// The seed in the native unsigned 64-bit domain.
    ///
    /// # Errors
    /// Returns `SeedRange` if a provider Decimal exceeds the native domain.
    #[implements("FR-286-AC-32")]
    pub fn native_value(&self) -> Result<u64, AccountingError> {
        self.0.parse().map_err(|_| AccountingError::SeedRange)
    }
}

impl<'de> Deserialize<'de> for AccountingSeed {
    fn deserialize<D: serde::Deserializer<'de>>(decoder: D) -> Result<Self, D::Error> {
        let value = String::deserialize(decoder)?;
        if value.is_empty()
            || !value.bytes().all(|digit| digit.is_ascii_digit())
            || (value.len() > 1 && value.starts_with('0'))
        {
            return Err(serde::de::Error::custom(
                "a seed is a canonical nonnegative decimal string",
            ));
        }
        Ok(Self(value))
    }
}

/// Whether a result or a disposition settled an item.
#[derive(Clone, Copy, Debug, Eq, PartialEq, Serialize, Deserialize)]
#[serde(rename_all = "lowercase")]
pub enum AccountingSettlement {
    /// A result entry settled the item.
    Result,
    /// A disposition settled the item without a result entry.
    Disposition,
}

/// The FR-391/FR-399 settlement-method vocabulary.
#[derive(Clone, Copy, Debug, Eq, PartialEq, Serialize, Deserialize)]
#[serde(rename_all = "kebab-case")]
pub enum AccountingMethod {
    /// Explicit-state exploration.
    Exploration,
    /// Exploration under an actually applied reduction.
    ReducedExploration,
    /// Induction.
    Induction,
}

/// The backend tool that actually produced an item's result (FR-196).
#[derive(Clone, Debug, Eq, Ord, PartialEq, PartialOrd, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct BackendTool {
    #[serde(deserialize_with = "nonempty")]
    name: String,
    #[serde(deserialize_with = "nonempty")]
    version: String,
    #[serde(
        default,
        skip_serializing_if = "Option::is_none",
        deserialize_with = "present_nonempty"
    )]
    target: Option<String>,
    #[serde(
        default,
        skip_serializing_if = "Option::is_none",
        deserialize_with = "present_nonempty"
    )]
    solver: Option<String>,
    #[serde(
        default,
        skip_serializing_if = "Option::is_none",
        deserialize_with = "present"
    )]
    bounds: Option<BTreeMap<String, AccountingCount>>,
    #[serde(
        default,
        skip_serializing_if = "Option::is_none",
        deserialize_with = "present"
    )]
    options: Option<BTreeMap<String, String>>,
}

/// A backend tool with an empty required member.
#[derive(Clone, Copy, Debug, Eq, PartialEq, thiserror::Error)]
#[error("a backend tool names a nonempty name and version")]
pub struct EmptyToolMember;

impl BackendTool {
    /// Name the actual backend implementation.
    ///
    /// # Errors
    /// Returns `EmptyToolMember` when either member is empty.
    pub fn new(
        name: impl Into<String>,
        version: impl Into<String>,
    ) -> Result<Self, EmptyToolMember> {
        let (name, version) = (name.into(), version.into());
        if name.is_empty() || version.is_empty() {
            return Err(EmptyToolMember);
        }
        Ok(Self {
            name,
            version,
            target: None,
            solver: None,
            bounds: None,
            options: None,
        })
    }

    /// The actual tool name.
    pub fn name(&self) -> &str {
        &self.name
    }
    /// The actual tool version.
    pub fn version(&self) -> &str {
        &self.version
    }

    /// Record a producer-specific option on this actual tool invocation.
    #[must_use]
    pub fn with_option(mut self, name: impl Into<String>, value: impl Into<String>) -> Self {
        self.options
            .get_or_insert_with(BTreeMap::new)
            .insert(name.into(), value.into());
        self
    }

    fn malformed_collections(&self) -> bool {
        self.bounds.as_ref().is_some_and(|bounds| {
            bounds.is_empty() || bounds.keys().any(|name| !limit_name(name))
        }) || self.options.as_ref().is_some_and(BTreeMap::is_empty)
    }
}

/// One fingerprint run's actual parameters and input occurrence count.
#[derive(Clone, Debug, Eq, PartialEq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct FingerprintAccounting {
    bits: AccountingCount,
    seed: String,
    key_inputs: fsl_foundation::scalar_wire::U64String,
}

impl FingerprintAccounting {
    /// Original key attempts accumulated across every search for the item.
    #[implements("FR-621-AC-37")]
    pub fn key_inputs(&self) -> u64 {
        self.key_inputs.0
    }
}

/// One shared FR-331 accounting core. `W` is the existing warning owner.
/// A granted diagnostic stream composes through [`AccountingDiagnostics`].
#[derive(Clone, Debug, Eq, PartialEq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
#[serde(bound(deserialize = "W: Deserialize<'de>"))]
pub struct AccountingRecord<W> {
    request_index: AccountingCount,
    settled_by: AccountingSettlement,
    #[serde(
        default,
        skip_serializing_if = "Option::is_none",
        deserialize_with = "present"
    )]
    method: Option<AccountingMethod>,
    #[serde(
        default,
        skip_serializing_if = "Option::is_none",
        deserialize_with = "present"
    )]
    max_depth: Option<AccountingCount>,
    #[serde(
        default,
        skip_serializing_if = "Option::is_none",
        deserialize_with = "present"
    )]
    seed: Option<AccountingSeed>,
    #[serde(
        default,
        skip_serializing_if = "Option::is_none",
        deserialize_with = "present"
    )]
    fingerprint: Option<FingerprintAccounting>,
    #[serde(
        default,
        skip_serializing_if = "Option::is_none",
        deserialize_with = "present"
    )]
    spill_memory_ceiling_bytes: Option<AccountingCount>,
    #[serde(
        default,
        skip_serializing_if = "Option::is_none",
        deserialize_with = "present"
    )]
    witness_samples: Option<AccountingCount>,
    #[serde(
        default,
        skip_serializing_if = "Option::is_none",
        deserialize_with = "present"
    )]
    limits: Option<BTreeMap<String, AccountingCount>>,
    #[serde(
        default,
        skip_serializing_if = "Option::is_none",
        deserialize_with = "present"
    )]
    reached: Option<Vec<String>>,
    #[serde(
        default,
        skip_serializing_if = "Option::is_none",
        deserialize_with = "present"
    )]
    constraint: Option<CheckedNodeId>,
    #[serde(
        default,
        skip_serializing_if = "Option::is_none",
        deserialize_with = "present"
    )]
    warnings: Option<Vec<W>>,
    #[serde(skip)]
    warning_storage: WarningStorage,
    #[serde(
        default,
        skip_serializing_if = "Option::is_none",
        deserialize_with = "present"
    )]
    tool: Option<BackendTool>,
    #[serde(
        default,
        skip_serializing_if = "Option::is_none",
        deserialize_with = "present_tool_object"
    )]
    cross_check_tool: Option<BackendTool>,
}

#[derive(Debug, Default)]
struct WarningStorage(Option<std::sync::Arc<StorageLease>>);

impl Clone for WarningStorage {
    fn clone(&self) -> Self {
        Self(self.0.clone())
    }
}

impl PartialEq for WarningStorage {
    fn eq(&self, _: &Self) -> bool {
        true
    }
}

impl Eq for WarningStorage {}

/// The single diagnostic extension member, holding its actual projected stream.
#[derive(Debug, Serialize)]
pub struct AccountingDiagnostics<D> {
    load_buffering_diagnostics: D,
}

impl<D> AccountingDiagnostics<D> {
    /// Retain a stream already admitted by its context-aware owner.
    pub fn new(stream: D) -> Self {
        Self {
            load_buffering_diagnostics: stream,
        }
    }

    /// Borrow the actual stream without cloning its owner.
    pub fn stream(&self) -> &D {
        &self.load_buffering_diagnostics
    }
}

/// One canonical accounting core composed with a real diagnostic stream.
/// The core's fields and the extension's one field are each declared once.
#[derive(Debug)]
pub struct AccountingWithDiagnostics<W, D> {
    accounting: AccountingRecord<W>,
    diagnostics: AccountingDiagnostics<D>,
}

#[derive(Serialize)]
struct DiagnosticAccountingView<'a, W, D> {
    #[serde(flatten)]
    accounting: &'a AccountingRecord<W>,
    #[serde(flatten)]
    diagnostics: &'a AccountingDiagnostics<D>,
}

impl<W: Serialize, D: Serialize> Serialize for AccountingWithDiagnostics<W, D> {
    fn serialize<S: serde::Serializer>(&self, serializer: S) -> Result<S::Ok, S::Error> {
        DiagnosticAccountingView {
            accounting: &self.accounting,
            diagnostics: &self.diagnostics,
        }
        .serialize(serializer)
    }
}

impl<W, D> AccountingWithDiagnostics<W, D> {
    /// Compose admitted owners without copying populated accounting members.
    ///
    /// # Errors
    /// Returns an accounting violation or `DispositionExtras` for a stream on a disposition.
    pub fn new(
        accounting: AccountingRecord<W>,
        diagnostics: AccountingDiagnostics<D>,
    ) -> Result<Self, AccountingError> {
        accounting.validate()?;
        accounting.result_only()?;
        Ok(Self {
            accounting,
            diagnostics,
        })
    }

    /// Borrow the canonical core for identity validation and routing.
    pub fn accounting(&self) -> &AccountingRecord<W> {
        &self.accounting
    }

    /// Borrow the stream's one typed member owner.
    pub fn diagnostics(&self) -> &AccountingDiagnostics<D> {
        &self.diagnostics
    }
}

impl<W: serde::de::DeserializeOwned, D> AccountingWithDiagnostics<W, D> {
    /// Admit a native composition using the diagnostic owner's contextual reader.
    /// Raw-byte callers must first perform their canonical/unique-member check.
    ///
    /// # Errors
    /// Returns the strict core, extension-shape or actual diagnostic-reader failure.
    pub fn read_native_with<E: std::error::Error + 'static>(
        value: serde_json::Value,
        read_diagnostics: impl FnOnce(serde_json::Value) -> Result<D, E>,
    ) -> Result<Self, AccountingCompositionReadError<E>> {
        Self::read_with(value, AccountingRecord::read_native, read_diagnostics)
    }

    /// Admit a provider composition using the diagnostic owner's contextual reader.
    /// Raw-byte callers must first perform their canonical/unique-member check.
    ///
    /// # Errors
    /// Returns the strict core, extension-shape or actual diagnostic-reader failure.
    pub fn read_provider_with<E: std::error::Error + 'static>(
        value: serde_json::Value,
        read_diagnostics: impl FnOnce(serde_json::Value) -> Result<D, E>,
    ) -> Result<Self, AccountingCompositionReadError<E>> {
        Self::read_with(value, AccountingRecord::read_provider, read_diagnostics)
    }

    fn read_with<E: std::error::Error + 'static>(
        mut value: serde_json::Value,
        read_accounting: impl FnOnce(
            serde_json::Value,
        ) -> Result<AccountingRecord<W>, AccountingReadError>,
        read_diagnostics: impl FnOnce(serde_json::Value) -> Result<D, E>,
    ) -> Result<Self, AccountingCompositionReadError<E>> {
        let stream = value
            .as_object_mut()
            .and_then(|members| members.remove("load_buffering_diagnostics"))
            .filter(serde_json::Value::is_object)
            .ok_or(AccountingCompositionReadError::Accounting(
                AccountingReadError::Contract(AccountingError::DiagnosticShape),
            ))?;
        let accounting =
            read_accounting(value).map_err(AccountingCompositionReadError::Accounting)?;
        accounting
            .result_only()
            .map_err(AccountingReadError::Contract)
            .map_err(AccountingCompositionReadError::Accounting)?;
        let diagnostics = AccountingDiagnostics::new(
            read_diagnostics(stream).map_err(AccountingCompositionReadError::Diagnostic)?,
        );
        Self::new(accounting, diagnostics)
            .map_err(AccountingReadError::Contract)
            .map_err(AccountingCompositionReadError::Accounting)
    }
}

/// A composed accounting read failure that retains the diagnostic owner's error.
#[derive(Debug, thiserror::Error)]
pub enum AccountingCompositionReadError<E: std::error::Error + 'static> {
    /// A core field or extension applicability violation.
    #[error(transparent)]
    Accounting(#[from] AccountingReadError),
    /// The actual context-aware diagnostic reader's refusal.
    #[error(transparent)]
    Diagnostic(E),
}

/// A violation of accounting's identity, applicability or scalar contract.
#[derive(Clone, Debug, Eq, PartialEq, thiserror::Error)]
pub enum AccountingError {
    /// A retained native warning needs its actual request output owner.
    #[error("retained warning accounting requires its originating output owner")]
    OutputOwnerRequired,
    /// Warning view storage exceeds the addressable initialized size.
    #[error("retained warning view storage exceeds address space")]
    WarningStorageOverflow,
    /// The originating request cannot fund retained warning comparison/storage.
    #[error("warning accounting admission refused: {0:?}")]
    OutputAdmission(fsl_foundation::budget::OutputAdmissionFailure),
    /// The kernel stopped warning retention or comparison.
    #[error("warning accounting stopped: {0:?}")]
    Stopped(Stop),
    /// A native node reference contains an unheld operand or invalid index segment.
    #[error("native accounting requires document-held node operands")]
    NativeReference,
    /// A diagnostic composition has no object stream member.
    #[error("diagnostic accounting requires its typed stream object")]
    DiagnosticShape,
    /// Two performed stages report different values for one unqualified limit name.
    #[error("accounting requires an owning stage for conflicting limit values")]
    ConflictingLimit,
    /// A JSON count cannot be represented exactly.
    #[error("{}", crate::shared_wire::UNSAFE_COUNT)]
    UnsafeCount,
    /// A provider Decimal cannot be represented as a native seed.
    #[error("an accounting seed exceeds unsigned 64-bit range")]
    SeedRange,
    /// The accounting names another item or settlement.
    #[error("accounting disagrees with its enclosing terminal identity")]
    Identity,
    /// A disposition carries result-only data.
    #[error("disposition accounting carries result-only members")]
    DispositionExtras,
    /// A conditional collection is empty, duplicated or malformed.
    #[error("accounting carries an empty or malformed conditional collection")]
    Collection,
    /// Fingerprint metadata is outside its closed vocabulary.
    #[error("accounting carries invalid fingerprint parameters")]
    Fingerprint,
    /// Alternate solver attribution did not come from the linked Z3 owner.
    #[error("alternate solver accounting requires the linked Z3 owner")]
    CrossCheckTool,
}

impl<W> AccountingRecord<W> {
    /// Begin a record with the actual request index and settlement.
    ///
    /// # Errors
    /// Returns `UnsafeCount` for an index outside the exact JSON domain.
    #[implements("FR-621-AC-37")]
    pub fn new(
        index: RequestIndex,
        settled_by: AccountingSettlement,
    ) -> Result<Self, AccountingError> {
        Ok(Self {
            request_index: AccountingCount::new(
                u64::try_from(index.get()).map_err(|_| AccountingError::UnsafeCount)?,
            )?,
            settled_by,
            method: None,
            max_depth: None,
            seed: None,
            fingerprint: None,
            spill_memory_ceiling_bytes: None,
            witness_samples: None,
            limits: None,
            reached: None,
            constraint: None,
            warnings: None,
            warning_storage: WarningStorage::default(),
            tool: None,
            cross_check_tool: None,
        })
    }

    /// The local or enclosing request index, according to the current boundary.
    pub const fn request_index(&self) -> u64 {
        self.request_index.get()
    }
    /// The actual settlement source.
    pub const fn settled_by(&self) -> AccountingSettlement {
        self.settled_by
    }

    /// The consumed item-owned value of a limit already retained by its owner.
    pub fn configured_limit(&self, name: &str) -> Option<u64> {
        self.limits.as_ref()?.get(name).map(|count| count.get())
    }

    /// The actual tool retained from the producing owner, when supplied.
    pub fn tool(&self) -> Option<&BackendTool> {
        self.tool.as_ref()
    }

    /// The alternate tool recorded for a started linked SMT query, if present.
    #[implements("FR-621-AC-50")]
    pub fn cross_check_tool(&self) -> Option<&BackendTool> {
        self.cross_check_tool.as_ref()
    }

    /// The actual fingerprint measurement, including zero inputs after setup.
    pub fn fingerprint(&self) -> Option<&FingerprintAccounting> {
        self.fingerprint.as_ref()
    }

    /// The original method, without projecting or copying accounting.
    pub fn method(&self) -> Option<AccountingMethod> {
        self.method
    }

    /// The original configured exploration depth.
    pub fn max_depth(&self) -> Option<u64> {
        self.max_depth.map(AccountingCount::get)
    }

    /// The original sampling seed.
    pub fn seed(&self) -> Option<&AccountingSeed> {
        self.seed.as_ref()
    }

    /// The original spill-memory ceiling.
    pub fn spill_memory_ceiling_bytes(&self) -> Option<u64> {
        self.spill_memory_ceiling_bytes.map(AccountingCount::get)
    }

    /// The original retained witness count.
    pub fn witness_samples(&self) -> Option<u64> {
        self.witness_samples.map(AccountingCount::get)
    }

    /// All original configured limits, preserving absence.
    pub fn limits(&self) -> Option<&BTreeMap<String, AccountingCount>> {
        self.limits.as_ref()
    }

    /// All original reached limits, preserving absence.
    pub fn reached(&self) -> Option<&[String]> {
        self.reached.as_deref()
    }

    /// The original constraint identity.
    pub fn constraint(&self) -> Option<&CheckedNodeId> {
        self.constraint.as_ref()
    }

    /// The original warning owners, without copying their payloads.
    pub fn warnings(&self) -> Option<&[W]> {
        self.warnings.as_deref()
    }

    fn result_only(&self) -> Result<(), AccountingError> {
        if self.settled_by == AccountingSettlement::Disposition {
            return Err(AccountingError::DispositionExtras);
        }
        Ok(())
    }

    /// Retain the actual settlement method, and its configured horizon when bounded.
    ///
    /// # Errors
    /// Returns `DispositionExtras` or `UnsafeCount` without modifying the record.
    #[implements("FR-621-AC-37")]
    pub fn set_method(
        &mut self,
        method: AccountingMethod,
        max_depth: Option<u64>,
    ) -> Result<(), AccountingError> {
        self.set_search_depth(max_depth)?;
        self.method = Some(method);
        Ok(())
    }

    /// Retain the search horizon of an invocation reported through its tool options.
    ///
    /// # Errors
    /// Returns `DispositionExtras` or `UnsafeCount` without modifying the record.
    #[implements("FR-621-AC-37")]
    pub fn set_search_depth(&mut self, max_depth: Option<u64>) -> Result<(), AccountingError> {
        self.result_only()?;
        self.max_depth = max_depth.map(AccountingCount::new).transpose()?;
        Ok(())
    }

    /// Retain actual sampling parameters without inferring a settlement method.
    ///
    /// # Errors
    /// Returns `DispositionExtras` or `UnsafeCount` without modifying the record.
    #[implements("FR-621-AC-37")]
    pub fn set_sampling(
        &mut self,
        seed: u64,
        witness_samples: Option<u64>,
    ) -> Result<(), AccountingError> {
        self.result_only()?;
        let samples = witness_samples.map(AccountingCount::new).transpose()?;
        self.seed = Some(AccountingSeed::native(seed));
        self.witness_samples = samples;
        Ok(())
    }

    /// Retain the original measured fingerprint search parameters.
    ///
    /// # Errors
    /// Returns `DispositionExtras` or `Fingerprint` for an inapplicable record or width.
    #[implements("FR-621-AC-37")]
    pub fn set_fingerprint(
        &mut self,
        bits: u8,
        seed: &[u8; 32],
        key_inputs: u64,
    ) -> Result<(), AccountingError> {
        self.result_only()?;
        if !matches!(bits, 64 | 128) {
            return Err(AccountingError::Fingerprint);
        }
        self.fingerprint = Some(FingerprintAccounting {
            bits: AccountingCount::new(u64::from(bits))?,
            seed: super::locus::hex_bytes(seed),
            key_inputs: fsl_foundation::scalar_wire::U64String(key_inputs),
        });
        Ok(())
    }

    /// Accumulate actual key-input occurrences across one item's native searches.
    ///
    /// # Errors
    /// Returns an applicability error, or `Fingerprint` for different parameters or overflow.
    #[implements("FR-621-AC-37")]
    pub fn add_fingerprint_key_inputs(
        &mut self,
        bits: u8,
        seed: &[u8; 32],
        delta: u64,
    ) -> Result<(), AccountingError> {
        self.result_only()?;
        let Some(previous) = self.fingerprint.as_mut() else {
            return self.set_fingerprint(bits, seed, delta);
        };
        const HEX: &[u8; 16] = b"0123456789abcdef";
        let same_seed = previous.seed.len() == 64
            && seed
                .iter()
                .zip(previous.seed.as_bytes().as_chunks::<2>().0)
                .all(|(byte, pair)| {
                    pair[0] == HEX[usize::from(byte >> 4)] && pair[1] == HEX[usize::from(byte & 15)]
                });
        if previous.bits.get() != u64::from(bits) || !same_seed {
            return Err(AccountingError::Fingerprint);
        }
        previous.key_inputs.0 = previous
            .key_inputs
            .0
            .checked_add(delta)
            .ok_or(AccountingError::Fingerprint)?;
        Ok(())
    }

    /// Retain the configured positive resident search ceiling.
    ///
    /// # Errors
    /// Returns an applicability error, `Collection` for zero or `UnsafeCount` above Count.
    #[implements("FR-621-AC-37")]
    pub fn set_spill_memory_ceiling(&mut self, bytes: u64) -> Result<(), AccountingError> {
        self.result_only()?;
        if bytes == 0 {
            return Err(AccountingError::Collection);
        }
        self.spill_memory_ceiling_bytes = Some(AccountingCount::new(bytes)?);
        Ok(())
    }

    /// Retain one effective limit from the stage that used it.
    ///
    /// # Errors
    /// Returns an applicability, name or exact-count violation without modifying it.
    #[implements("FR-621-AC-37")]
    pub fn set_limit(
        &mut self,
        name: impl Into<String>,
        value: u64,
    ) -> Result<(), AccountingError> {
        self.result_only()?;
        let name = name.into();
        if !limit_name(&name) {
            return Err(AccountingError::Collection);
        }
        let value = AccountingCount::new(value)?;
        if self
            .limits
            .as_ref()
            .and_then(|limits| limits.get(&name))
            .is_some_and(|previous| *previous != value)
        {
            return Err(AccountingError::ConflictingLimit);
        }
        self.limits
            .get_or_insert_with(BTreeMap::new)
            .insert(name, value);
        Ok(())
    }

    /// Retain a limit that actually stopped its stage; duplicate reports share one name.
    ///
    /// # Errors
    /// Returns an applicability or name violation without modifying it.
    #[implements("FR-621-AC-37")]
    pub fn mark_reached(&mut self, name: impl Into<String>) -> Result<(), AccountingError> {
        self.result_only()?;
        let name = name.into();
        if !limit_name(&name) {
            return Err(AccountingError::Collection);
        }
        let reached = self.reached.get_or_insert_with(Vec::new);
        if !reached.contains(&name) {
            reached.push(name);
        }
        Ok(())
    }

    /// Keep the selected constraint's original shared node id for scoped projection.
    ///
    /// # Errors
    /// Returns `DispositionExtras` for a disposition.
    #[implements("FR-621-AC-37")]
    pub fn set_constraint(&mut self, constraint: CheckedNodeId) -> Result<(), AccountingError> {
        self.result_only()?;
        self.constraint = Some(constraint);
        Ok(())
    }

    /// Retain an actual warning from its existing owner.
    ///
    /// # Errors
    /// Returns `DispositionExtras` for a disposition.
    #[implements("FR-621-AC-37")]
    pub fn push_warning(&mut self, warning: W) -> Result<(), AccountingError> {
        self.result_only()?;
        self.warnings.get_or_insert_with(Vec::new).push(warning);
        Ok(())
    }

    /// Retain the selected producer's actual tool record.
    ///
    /// # Errors
    /// Returns `DispositionExtras` for a disposition.
    #[implements("FR-621-AC-37")]
    pub fn set_tool(&mut self, tool: BackendTool) -> Result<(), AccountingError> {
        self.result_only()?;
        self.tool = Some(tool);
        Ok(())
    }

    /// Store the linked owner's admitted alternate identity. Live provider
    /// result admission independently verifies the item's attribution.
    ///
    /// # Errors
    /// Refuses disposition accounting, a non-Z3 tool, or malformed tool fields.
    #[implements("FR-621-AC-50")]
    pub fn set_cross_check_tool(&mut self, tool: BackendTool) -> Result<(), AccountingError> {
        self.result_only()?;
        if crate::proof_result::SmtCrossCheckTool::from_name(tool.name()).is_none() {
            return Err(AccountingError::CrossCheckTool);
        }
        if tool.malformed_collections() {
            return Err(AccountingError::Collection);
        }
        self.cross_check_tool = Some(tool);
        Ok(())
    }

    /// Check the identity against the routed item before accepting or rebinding it.
    ///
    /// # Errors
    /// Returns `Identity` for a different index or settlement.
    #[implements("FR-621-AC-37")]
    pub fn validate_identity(
        &self,
        index: RequestIndex,
        settlement: AccountingSettlement,
    ) -> Result<(), AccountingError> {
        if u64::try_from(index.get()).ok() != Some(self.request_index())
            || self.settled_by != settlement
        {
            return Err(AccountingError::Identity);
        }
        self.validate()
    }

    /// Rebind an already admitted local answer at the routing boundary.
    ///
    /// # Errors
    /// Returns `UnsafeCount` if the enclosing index cannot be written exactly.
    #[implements("FR-621-AC-37")]
    pub fn rebind(&mut self, index: RequestIndex) -> Result<(), AccountingError> {
        self.request_index = AccountingCount::new(
            u64::try_from(index.get()).map_err(|_| AccountingError::UnsafeCount)?,
        )?;
        Ok(())
    }

    /// Verify common field applicability after strict typed deserialization.
    ///
    /// # Errors
    /// Returns the violated scalar, collection or settlement condition.
    #[implements("FR-621-AC-38")]
    pub fn validate(&self) -> Result<(), AccountingError> {
        if self.settled_by == AccountingSettlement::Disposition
            && (self.method.is_some()
                || self.max_depth.is_some()
                || self.seed.is_some()
                || self.fingerprint.is_some()
                || self.spill_memory_ceiling_bytes.is_some()
                || self.witness_samples.is_some()
                || self.limits.is_some()
                || self.reached.is_some()
                || self.constraint.is_some()
                || self.warnings.is_some()
                || self.tool.is_some()
                || self.cross_check_tool.is_some())
        {
            return Err(AccountingError::DispositionExtras);
        }
        if self
            .limits
            .as_ref()
            .is_some_and(|limits| limits.is_empty() || limits.keys().any(|name| !limit_name(name)))
            || self.reached.as_ref().is_some_and(|reached| {
                reached.is_empty()
                    || reached.iter().any(|name| !limit_name(name))
                    || reached.iter().collect::<BTreeSet<_>>().len() != reached.len()
            })
            || self.warnings.as_ref().is_some_and(Vec::is_empty)
            || self
                .spill_memory_ceiling_bytes
                .is_some_and(|bound| bound.get() == 0)
            || [self.tool.as_ref(), self.cross_check_tool.as_ref()]
                .into_iter()
                .flatten()
                .any(BackendTool::malformed_collections)
        {
            return Err(AccountingError::Collection);
        }
        if self.cross_check_tool.as_ref().is_some_and(|tool| {
            crate::proof_result::SmtCrossCheckTool::from_name(tool.name()).is_none()
        }) {
            return Err(AccountingError::CrossCheckTool);
        }
        if self.fingerprint.as_ref().is_some_and(|fingerprint| {
            !matches!(fingerprint.bits.get(), 64 | 128)
                || fingerprint.seed.len() != 64
                || !fingerprint
                    .seed
                    .bytes()
                    .all(|digit| digit.is_ascii_digit() || (b'a'..=b'f').contains(&digit))
        }) {
            return Err(AccountingError::Fingerprint);
        }
        Ok(())
    }

    /// Check the additional native seed-domain rule. Reference scope is checked
    /// by the outcome's existing graph-aware reference owner, never by a provider schema.
    ///
    /// # Errors
    /// Returns a common accounting violation or `SeedRange`.
    #[implements("FR-621-AC-38")]
    pub fn validate_native(&self) -> Result<(), AccountingError> {
        self.validate()?;
        self.seed
            .as_ref()
            .map(AccountingSeed::native_value)
            .transpose()?;
        Ok(())
    }
}

impl ItemAccounting {
    /// Preserve a warning already retained by another route projection only once.
    ///
    /// # Errors
    /// Returns `DispositionExtras` for a disposition.
    #[implements("FR-621-AC-37")]
    pub fn push_warning_once(
        &mut self,
        warning: crate::proof_result::RecordedWarning,
        owner: &mut OutputAdmission,
        bounds: &Bounds,
        storage: &StorageBudget,
    ) -> Result<(), AccountingError> {
        if let Some(warnings) = &self.warnings {
            for existing in warnings {
                if existing
                    .equal_using(&warning, bounds)
                    .map_err(AccountingError::Stopped)?
                {
                    return Ok(());
                }
            }
        }
        self.result_only()?;
        bounds.poll().map_err(AccountingError::Stopped)?;
        owner
            .admit_projected_nodes(1)
            .map_err(AccountingError::OutputAdmission)?;
        let warnings = self.warnings.get_or_insert_with(Vec::new);
        if warnings.len() == warnings.capacity() || self.warning_storage.0.is_none() {
            let count = warnings
                .len()
                .checked_add(1)
                .ok_or(AccountingError::WarningStorageOverflow)?;
            let bytes = warning_storage_bytes(count.max(warnings.capacity()))?;
            let lease = storage
                .reserve(filament_exact::length_amount(bytes))
                .map_err(AccountingError::Stopped)?;
            warnings
                .try_reserve_exact(1)
                .map_err(|_| warning_allocation(bytes))?;
            self.warning_storage.0 = Some(std::sync::Arc::new(lease));
        }
        warnings.push(warning);
        Ok(())
    }
    /// Capture the actual final identity and warnings of an existing terminal owner.
    /// No engine parameters are inferred from its result label or proof basis.
    ///
    /// # Errors
    /// Returns an exact-index or applicability violation.
    #[implements("FR-621-AC-37")]
    pub fn from_terminal<A>(
        record: &crate::proof_result::TerminalStorage<A>,
    ) -> Result<Self, AccountingError> {
        if retained_warning_count(record) != 0 {
            return Err(AccountingError::OutputOwnerRequired);
        }
        Self::from_admitted_terminal(record, None)
    }

    /// Capture retained warning views only after the actual request admits them.
    ///
    /// # Errors
    /// Preserves the original output denial or accounting identity refusal.
    #[implements("FR-621-AC-37", "FR-226-AC-6", "FSpec-FR-331-AC-87")]
    pub fn from_terminal_using<A>(
        record: &crate::proof_result::TerminalStorage<A>,
        owner: &mut OutputAdmission,
        bounds: &Bounds,
        storage: &StorageBudget,
    ) -> Result<Self, AccountingError> {
        let lease = Self::admit_warning_views(record, owner, bounds, storage)?;
        Self::from_admitted_terminal(record, lease)
    }
}

fn warning_storage_bytes(count: usize) -> Result<usize, AccountingError> {
    count
        .checked_mul(std::mem::size_of::<crate::proof_result::RecordedWarning>())
        .ok_or(AccountingError::WarningStorageOverflow)
}

fn warning_allocation(requested_bytes: usize) -> AccountingError {
    AccountingError::Stopped(Stop::Physical(filament_exact::PhysicalStop::Allocation {
        requested_bytes,
    }))
}

/// Internal operations on [`ItemAccounting`] used by higher replay layers.
#[doc(hidden)]
pub trait ItemAccountingExt: Sized {
    fn admit_warning_views<A>(
        record: &crate::proof_result::TerminalStorage<A>,
        owner: &mut OutputAdmission,
        bounds: &Bounds,
        storage: &StorageBudget,
    ) -> Result<Option<StorageLease>, AccountingError>;
    fn from_admitted_terminal<A>(
        record: &crate::proof_result::TerminalStorage<A>,
        warning_storage: Option<StorageLease>,
    ) -> Result<Self, AccountingError>;
}

impl ItemAccountingExt for ItemAccounting {
    #[implements("FR-226-AC-6", "FSpec-FR-331-AC-87")]
    fn admit_warning_views<A>(
        record: &crate::proof_result::TerminalStorage<A>,
        owner: &mut OutputAdmission,
        bounds: &Bounds,
        storage: &StorageBudget,
    ) -> Result<Option<StorageLease>, AccountingError> {
        let count = record.warning_count();
        if count == 0 {
            return Ok(None);
        }
        bounds.poll().map_err(AccountingError::Stopped)?;
        let bytes = usize::try_from(record.warning_copy_bytes())
            .map_err(|_| AccountingError::WarningStorageOverflow)?;
        let lease = storage
            .reserve(filament_exact::length_amount(bytes))
            .map_err(AccountingError::Stopped)?;
        owner
            .admit_projected_nodes(filament_exact::length_amount(count))
            .map_err(AccountingError::OutputAdmission)?;
        Ok(Some(lease))
    }
    #[implements("FR-621-AC-37", "FR-226-AC-6", "FSpec-FR-331-AC-87")]
    fn from_admitted_terminal<A>(
        record: &crate::proof_result::TerminalStorage<A>,
        warning_storage: Option<StorageLease>,
    ) -> Result<Self, AccountingError> {
        let settlement = if record.settled_by_disposition() {
            AccountingSettlement::Disposition
        } else {
            AccountingSettlement::Result
        };
        let mut accounting = Self::new(record.request_index(), settlement)?;
        if settlement == AccountingSettlement::Result {
            let count = record.warning_count();
            if count != 0 {
                let mut warnings = Vec::new();
                let bytes = warning_storage_bytes(count)?;
                if warning_storage.is_none() && retained_warning_count(record) != 0 {
                    return Err(AccountingError::OutputOwnerRequired);
                }
                warnings
                    .try_reserve_exact(count)
                    .map_err(|_| warning_allocation(bytes))?;
                warnings.extend(record.warnings());
                accounting.warnings = Some(warnings);
                accounting.warning_storage.0 = warning_storage.map(std::sync::Arc::new);
            }
        }
        Ok(accounting)
    }
}

impl<W: serde::de::DeserializeOwned> AccountingRecord<W> {
    /// Admit provider accounting through the shared field definition and applicability rules.
    ///
    /// # Errors
    /// Returns the strict member-decoding or applicability violation.
    pub fn read_provider(value: serde_json::Value) -> Result<Self, AccountingReadError> {
        let record: Self = serde_json::from_value(value)?;
        record.validate()?;
        if record.cross_check_tool().is_some() {
            return Err(AccountingError::CrossCheckTool.into());
        }
        Ok(record)
    }

    /// Admit native accounting, including its narrower seed domain.
    /// Graph-scoped references remain subject to the native document's existing id owner.
    ///
    /// # Errors
    /// Returns the strict decoding, applicability or native seed-domain violation.
    #[implements("FR-621-AC-38")]
    pub fn read_native(value: serde_json::Value) -> Result<Self, AccountingReadError> {
        validate_native_node_shapes(&value)?;
        let record: Self = serde_json::from_value(value)?;
        record.validate_native()?;
        Ok(record)
    }
}

#[implements("FR-621-AC-38")]
fn validate_native_node_shapes(value: &serde_json::Value) -> Result<(), AccountingError> {
    let mut pending = vec![value];
    while let Some(value) = pending.pop() {
        match value {
            serde_json::Value::Object(members) => {
                if members.contains_key("package")
                    && members.contains_key("path")
                    && members.contains_key("ordinal")
                {
                    let path = members["path"]
                        .as_array()
                        .ok_or(AccountingError::NativeReference)?;
                    if members.len() != 3
                        || path.is_empty()
                        || !members["package"]
                            .as_str()
                            .is_some_and(|package| !package.is_empty())
                        || !members["ordinal"]
                            .as_u64()
                            .is_some_and(|ordinal| ordinal <= MAX_COUNT)
                    {
                        return Err(AccountingError::NativeReference);
                    }
                    for segment in path {
                        match segment {
                            serde_json::Value::String(segment) if !segment.is_empty() => {}
                            serde_json::Value::Object(index)
                                if index.len() == 1
                                    && index
                                        .get("node")
                                        .and_then(serde_json::Value::as_u64)
                                        .is_some_and(|node| node <= MAX_COUNT) => {}
                            _ => return Err(AccountingError::NativeReference),
                        }
                    }
                }
                pending.extend(members.values());
            }
            serde_json::Value::Array(values) => pending.extend(values),
            _ => {}
        }
    }
    Ok(())
}

impl<W: Serialize> AccountingRecord<W> {
    /// Resolve every native accounting reference against its actual selected graph.
    /// An id's own package member never selects that graph.
    ///
    /// # Errors
    /// Returns the shared JSON or graph owner's refusal.
    #[implements("FR-621-AC-38")]
    pub fn validate_references_in(
        &self,
        graph: &fsl_package_base::wire_id::WireGraph,
        bounds: &filament_exact::Bounds,
        storage: &filament_exact::StorageBudget,
    ) -> Result<(), AccountingReadError> {
        let value = serde_json::to_value(self)?;
        validate_native_node_shapes(&value)?;
        use fsl_package_base::wire_id::BoundedWireGraphError;
        let structural = graph
            .structural_value_bounded(&value, bounds, storage)
            .map_err(|error| match error {
                BoundedWireGraphError::Stop(stop) => AccountingReadError::Stopped(stop),
                BoundedWireGraphError::Graph(error) => AccountingReadError::Graph(Box::new(error)),
            })?;
        fsl_foundation::node_wire::discard_node_json(structural);
        Ok(())
    }
}

/// Strict accounting admission failure, preserving the actual member error.
#[derive(Debug, thiserror::Error)]
pub enum AccountingReadError {
    /// The selected native graph could not resolve a held reference.
    #[error("invalid accounting reference: {0}")]
    Graph(Box<fsl_package_base::wire_id::WireGraphError>),
    /// The route stopped during reference validation.
    #[error("accounting reference validation stopped: {0:?}")]
    Stopped(filament_exact::Stop),
    /// A member is missing, unknown or has the wrong wire type.
    #[error(transparent)]
    Member(#[from] serde_json::Error),
    /// The decoded members violate accounting applicability or identity.
    #[error(transparent)]
    Contract(#[from] AccountingError),
}

fn limit_name(name: &str) -> bool {
    let mut bytes = name.bytes();
    bytes.next().is_some_and(|first| first.is_ascii_lowercase())
        && bytes.all(|byte| byte.is_ascii_lowercase() || byte.is_ascii_digit() || byte == b'_')
}

fn present<'de, T: Deserialize<'de>, D: serde::Deserializer<'de>>(
    decoder: D,
) -> Result<Option<T>, D::Error> {
    T::deserialize(decoder).map(Some)
}

fn present_tool_object<'de, D: serde::Deserializer<'de>>(
    decoder: D,
) -> Result<Option<BackendTool>, D::Error> {
    struct ToolObject;

    impl<'de> serde::de::Visitor<'de> for ToolObject {
        type Value = BackendTool;

        fn expecting(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
            formatter.write_str("a closed tool record object")
        }

        fn visit_map<M: serde::de::MapAccess<'de>>(self, members: M) -> Result<Self::Value, M::Error> {
            BackendTool::deserialize(serde::de::value::MapAccessDeserializer::new(members))
        }
    }

    decoder.deserialize_map(ToolObject).map(Some)
}

fn nonempty<'de, D: serde::Deserializer<'de>>(decoder: D) -> Result<String, D::Error> {
    let value = String::deserialize(decoder)?;
    if value.is_empty() {
        return Err(serde::de::Error::custom("the member must be nonempty"));
    }
    Ok(value)
}

fn present_nonempty<'de, D: serde::Deserializer<'de>>(
    decoder: D,
) -> Result<Option<String>, D::Error> {
    nonempty(decoder).map(Some)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::RecordedWarning;
    use ix_trace_rs::trace;
    use serde_json::json;

    type Record = AccountingRecord<RecordedWarning>;

    #[trace("FR-621-AC-50", "FSpec-FR-331-AC-104")]
    #[test]
    fn alternate_accounting_admits_only_a_closed_z3_tool_object() {
        let mut record = Record::new(RequestIndex::new(7), AccountingSettlement::Result).unwrap();
        let older = serde_json::to_value(&record).unwrap();
        assert!(Record::read_native(older.clone())
            .unwrap()
            .cross_check_tool()
            .is_none());
        record
            .set_cross_check_tool(BackendTool::new("z3", "4.16.0").unwrap())
            .unwrap();
        let wire = serde_json::to_value(&record).unwrap();
        let read = Record::read_native(wire.clone()).unwrap();
        assert_eq!(serde_json::to_value(read).unwrap(), wire);
        assert!(Record::read_provider(wire.clone()).is_err());
        let published: serde_json::Value = serde_json::from_slice(
            filament_specification::published_file("proposals/backend-provider-v1/schema.json")
                .unwrap(),
        )
        .unwrap();
        let schema = json!({
            "$schema": published["$schema"],
            "$defs": published["$defs"],
            "$ref": "#/$defs/AccountingRecord",
        });
        let compiled = jsonschema::JSONSchema::options()
            .with_draft(jsonschema::Draft::Draft202012)
            .compile(&schema)
            .unwrap();
        assert!(compiled.is_valid(&wire));
        assert!(compiled.is_valid(&older));

        for tool in [
            json!(null),
            json!(["z3", "4.16.0"]),
            json!({"name": "z3"}),
            json!({"name": "z3", "version": ""}),
            json!({"name": "cvc5", "version": "1.4.2"}),
            json!({"name": "z3", "version": "4.16.0", "receipt": true}),
        ] {
            let mut malformed = older.clone();
            malformed["cross_check_tool"] = tool;
            assert!(!compiled.is_valid(&malformed));
            assert!(Record::read_native(malformed).is_err());
        }
        let mut disposition = wire;
        disposition["settled_by"] = json!("disposition");
        assert!(matches!(
            Record::read_native(disposition),
            Err(AccountingReadError::Contract(AccountingError::DispositionExtras))
        ));
    }

    #[trace("FR-621-AC-38", "FR-286-AC-32")]
    #[test]
    fn native_seed_domain_is_stricter_than_provider_decimal() {
        for seed in ["0", "7", "18446744073709551615"] {
            let value = json!({"request_index":3,"settled_by":"result","seed":seed});
            let native = Record::read_native(value.clone()).expect("native u64 seed");
            assert_eq!(serde_json::to_value(native).expect("serialize"), value);
        }
        let above = json!({"request_index":3,"settled_by":"result","seed":"18446744073709551616"});
        assert!(Record::read_provider(above.clone()).is_ok());
        assert!(matches!(
            Record::read_native(above),
            Err(AccountingReadError::Contract(AccountingError::SeedRange))
        ));
        for seed in [json!(7), json!("-1"), json!("01"), json!(null)] {
            assert!(
                Record::read_provider(json!({"request_index":3,"settled_by":"result","seed":seed}))
                    .is_err(),
                "{seed}"
            );
        }
    }

    #[trace("FR-621-AC-37", "FR-621-AC-38")]
    #[test]
    fn strict_accounting_rejects_wrong_identity_and_disposition_metadata() {
        let record = Record::read_native(json!({"request_index":3,"settled_by":"result","limits":{"max_states":7},"reached":["max_states"]})).expect("actual limit vocabulary");
        assert!(record
            .validate_identity(RequestIndex::new(3), AccountingSettlement::Result)
            .is_ok());
        assert_eq!(
            record.validate_identity(RequestIndex::new(0), AccountingSettlement::Result),
            Err(AccountingError::Identity)
        );
        assert_eq!(
            record.validate_identity(RequestIndex::new(3), AccountingSettlement::Disposition),
            Err(AccountingError::Identity)
        );
        for extra in [
            json!({"limits":{"max_states":7}}),
            json!({"method":"exploration"}),
            json!({"tool":{"name":"engine","version":"1"}}),
            json!({"seed":"7"}),
        ] {
            let mut value = json!({"request_index":3,"settled_by":"disposition"});
            value
                .as_object_mut()
                .expect("object")
                .extend(extra.as_object().expect("object").clone());
            assert!(matches!(
                Record::read_native(value),
                Err(AccountingReadError::Contract(
                    AccountingError::DispositionExtras
                ))
            ));
        }
        let disposition = Record::new(RequestIndex::new(3), AccountingSettlement::Disposition)
            .expect("safe index");
        assert_eq!(
            serde_json::to_value(disposition).expect("serialize"),
            json!({"request_index":3,"settled_by":"disposition"})
        );
    }

    #[trace("FR-621-AC-38", "FR-286-AC-32")]
    #[test]
    fn accounting_rejects_null_unknown_unsafe_and_empty_members() {
        for extra in [
            json!({"max_depth":null}),
            json!({"max_depth":1.5}),
            json!({"max_depth":9007199254740992_u64}),
            json!({"limits":{}}),
            json!({"reached":[]}),
            json!({"warnings":[]}),
            json!({"reached":["max_states","max_states"]}),
            json!({"unknown":7}),
            json!({"limits":{"not.dotted":1}}),
            json!({"tool":{"name":"engine","version":"1","bounds":{"not.dotted":1}}}),
            json!({"constraint":{"package":"p","path":["root"],"ordinal":9007199254740992_u64}}),
            json!({"constraint":{"package":"p","path":[""],"ordinal":0}}),
            json!({"constraint":{"package":"p","path":["root"],"ordinal":0,"extra":1}}),
        ] {
            let mut value = json!({"request_index":0,"settled_by":"result"});
            value
                .as_object_mut()
                .expect("object")
                .extend(extra.as_object().expect("object").clone());
            assert!(Record::read_native(value).is_err(), "{extra}");
        }
        assert!(Record::read_native(json!({"request_index":0})).is_err());
        assert!(Record::read_native(json!({"settled_by":"result"})).is_err());
    }
    #[trace("FR-621-AC-38", "FR-286-AC-32")]
    #[test]
    fn no_grant_admission_is_closed_and_limit_merges_are_exact() {
        let mut core = Record::new(RequestIndex::new(0), AccountingSettlement::Result).unwrap();
        core.set_limit("max_states", 17).unwrap();
        core.set_limit("max_states", 17).unwrap();
        assert_eq!(
            core.set_limit("max_states", 18),
            Err(AccountingError::ConflictingLimit)
        );
        assert_eq!(core.configured_limit("max_states"), Some(17));
        for stream in [json!(null), json!({"state":"complete"})] {
            let mut input = serde_json::to_value(&core).unwrap();
            input["load_buffering_diagnostics"] = stream;
            assert!(
                Record::read_native(input).is_err(),
                "no grant admits no stream member"
            );
        }
        for extra in [json!({"unknown":1}), json!({"settled_by":"disposition"})] {
            let mut input =
                json!({"request_index":0,"settled_by":"result","load_buffering_diagnostics":{}});
            input
                .as_object_mut()
                .unwrap()
                .extend(extra.as_object().unwrap().clone());
            let decoded = AccountingWithDiagnostics::<RecordedWarning, ()>::read_native_with(
                input,
                |_| -> Result<(), std::io::Error> {
                    panic!("reject core before diagnostic admission")
                },
            );
            assert!(decoded.is_err());
        }
        assert_eq!(
            AccountingCount::new(9_007_199_254_740_991).unwrap().get(),
            9_007_199_254_740_991
        );
        assert_eq!(
            AccountingCount::new(9_007_199_254_740_992),
            Err(AccountingError::UnsafeCount)
        );
    }
    #[trace("FR-621-AC-37", "FR-621-AC-38")]
    #[test]
    fn fingerprint_inputs_accumulate_without_resetting_between_native_attempts() {
        let mut core = Record::new(RequestIndex::new(9), AccountingSettlement::Result).unwrap();
        core.add_fingerprint_key_inputs(64, &[7; 32], 0).unwrap();
        for count in [3, 0, 5] {
            core.add_fingerprint_key_inputs(64, &[7; 32], count)
                .unwrap();
        }
        let measured = serde_json::to_value(&core).unwrap();
        assert_eq!(measured["fingerprint"]["key_inputs"], "8");
        assert_eq!(
            core.add_fingerprint_key_inputs(128, &[7; 32], 1),
            Err(AccountingError::Fingerprint)
        );
        assert_eq!(serde_json::to_value(&core).unwrap(), measured);
        core.set_fingerprint(128, &[9; 32], u64::MAX).unwrap();
        assert_eq!(
            serde_json::to_value(&core).unwrap()["fingerprint"]["key_inputs"],
            u64::MAX.to_string()
        );
        assert_eq!(
            core.add_fingerprint_key_inputs(128, &[9; 32], 1),
            Err(AccountingError::Fingerprint)
        );
    }
}
