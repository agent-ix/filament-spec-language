// SPDX-License-Identifier: AGPL-3.0-or-later
//! Original owner refusals from the shared native admission pass.

use fsl_foundation::{diagnostic::LimitExceeded, Code, Setting};
use ix_trace_rs::implements;

use crate::native_row::NativeRowError;

/// The owner operation that refused native admission. The original typed cause
/// is retained; equality exhaustion is never relabelled as a projection error.
#[derive(Clone, Debug, Eq, PartialEq, thiserror::Error)]
pub enum NativeJoinFailure {
    /// Identity or Exact type projection refused.
    #[error(transparent)]
    Projection(#[from] Box<filament_contract_model::ExactTypeProjectionError>),
    /// The admitted equality reader refused its work or storage charge.
    #[error(transparent)]
    Equality(#[from] Box<filament_contract_model::AdmittedEqualityReadError>),
    /// A resource denial with its owner error and original configured ceiling.
    #[error(transparent)]
    Limit(Box<crate::NativeJoinLimitError>),
    /// A row budget denial with its projected stage limit held inline; the
    /// row denial is boxed so the failure stays a small error value.
    #[error("{limit}: {row}")]
    RowsLimit {
        /// The original row denial and its non-owning locus.
        #[source]
        row: Box<NativeRowError>,
        /// The stage limit with the original bound and attempted total.
        limit: LimitExceeded,
    },
    /// FSL producer row materialization refused before an allocation.
    #[error(transparent)]
    Rows(#[from] NativeRowError),
    /// Enum catalog construction or lookup refused without changing its cause.
    #[error(transparent)]
    SourceEnum(crate::SourceEnumCatalogError),
    /// The read of the package's unit definitions (FR-533) ran out of the
    /// native allowance; `setting` names the exhausted allowance.
    #[error("the unit definition read exhausted the native join budget")]
    UnitDefinitions {
        /// The stage setting of the exhausted work or storage allowance.
        setting: fsl_foundation::Setting,
    },
    /// The selected-model population catalog ran out of its allowance, the
    /// budget's unconsumed work or storage at that point (FR-533
    /// "Observation admission").
    #[error("the population catalog exhausted the native join budget")]
    PopulationCatalog {
        /// `i2.work_units` for the work allowance, `i2.native_join_storage`
        /// for the entries allowance.
        setting: fsl_foundation::Setting,
        /// The stage limit diagnostic: bound the catalog error's `limit`,
        /// attempted total its `consumed`.
        limit: fsl_foundation::diagnostic::LimitExceeded,
    },
}

/// A borrowed view of the native owner, independent of stage limit storage.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum NativeJoinCause<'a> {
    /// Identity or Exact type projection refused.
    Projection(&'a filament_contract_model::ExactTypeProjectionError),
    /// The admitted equality reader refused a charge or an input.
    Equality(&'a filament_contract_model::AdmittedEqualityReadError),
    /// FSL producer row materialization refused.
    Rows(&'a NativeRowError),
    /// Enum catalog construction or lookup refused.
    SourceEnum(&'a crate::SourceEnumCatalogError),
    /// The read of unit definitions exhausted the native allowance.
    UnitDefinitions {
        /// The exhausted allowance's setting.
        setting: Setting,
    },
    /// The selected-model population catalog exhausted the native allowance.
    PopulationCatalog {
        /// The exhausted allowance's setting.
        setting: Setting,
        /// The population catalog's original stage diagnostic.
        limit: &'a LimitExceeded,
    },
}

/// Why `BarePackage::with_dependency_artifacts` attached nothing (FR-531
/// "Dependency artifact names").
#[derive(Clone, Debug, Eq, PartialEq, thiserror::Error)]
pub enum DependencyJoinRefusal {
    /// An artifact's package name is the root's or another artifact's. It is
    /// no resource denial and has no cause.
    #[error(
        "invalid_package: the dependency artifact package name `{package}` is the root's or is repeated"
    )]
    Name {
        /// The refused package name, as the artifact's admitted bytes hold it.
        package: String,
    },
    /// The native join of a library's witnesses refused, unchanged.
    #[error(transparent)]
    Native(#[from] NativeJoinFailure),
}

impl DependencyJoinRefusal {
    /// `invalid_package` for a refused name; `None` for a native join
    /// refusal, which carries its own stage diagnostic.
    #[must_use]
    #[implements("FR-531-AC-61")]
    pub fn code(&self) -> Option<Code> {
        match self {
            Self::Name { .. } => Some(Code::InvalidPackage),
            Self::Native(_) => None,
        }
    }
}

impl NativeJoinFailure {
    /// Take the original caller stop from a native refusal, preserving every
    /// non-stop refusal in its original variant.
    pub fn into_stop(self) -> Result<filament_exact::Stop, Self> {
        match self {
            Self::Projection(mut error) => match error.stop.take() {
                Some(stop) => Ok(stop),
                None => Err(Self::Projection(error)),
            },
            Self::Equality(mut error) => match error.stop.take() {
                Some(stop) => Ok(stop),
                None => Err(Self::Equality(error)),
            },
            Self::Limit(mut error) => match error.native.into_stop() {
                Ok(stop) => Ok(stop),
                Err(native) => {
                    error.native = native;
                    Err(Self::Limit(error))
                }
            },
            Self::Rows(error) => match error.into_stop() {
                Ok(stop) => Ok(stop),
                Err(error) => Err(Self::Rows(error)),
            },
            Self::RowsLimit { row, limit } => match row.into_stop() {
                Ok(stop) => Ok(stop),
                Err(row) => Err(Self::RowsLimit { row: Box::new(row), limit }),
            },
            Self::SourceEnum(error) => match error {
                crate::SourceEnumCatalogError::Native(error) => match error.into_stop() {
                    Ok(stop) => Ok(stop),
                    Err(error) => Err(Self::SourceEnum(crate::SourceEnumCatalogError::Native(error))),
                },
                error => Err(Self::SourceEnum(error)),
            },
            other @ (Self::UnitDefinitions { .. } | Self::PopulationCatalog { .. }) => Err(other),
        }
    }

    /// Attach the stage diagnostic using the same caller budget that refused.
    /// Semantic refusals remain unchanged. Already attached diagnostics are
    /// retained, so a later budget use cannot rewrite their attempted count.
    #[implements("FR-531-AC-30", "FR-895-AC-57")]
    pub fn with_budget(self, budget: &filament_contract_model::NativeJoinBudget) -> Self {
        if self.limit().is_some() {
            return self;
        }
        let Some(limit) =
            crate::NativeJoinLimits::from_budget(budget).project_refusal(&self, budget)
        else {
            return self;
        };
        match self {
            Self::Rows(row) => Self::RowsLimit {
                row: Box::new(row),
                limit,
            },
            native => Self::Limit(Box::new(crate::NativeJoinLimitError { native, limit })),
        }
    }

    /// Borrow the original native cause through any stage limit envelope.
    #[must_use]
    pub fn native(&self) -> NativeJoinCause<'_> {
        match self {
            Self::Limit(error) => error.native.native(),
            Self::Projection(error) => NativeJoinCause::Projection(error),
            Self::Equality(error) => NativeJoinCause::Equality(error),
            Self::Rows(row) => NativeJoinCause::Rows(row),
            Self::RowsLimit { row, .. } => NativeJoinCause::Rows(row),
            Self::SourceEnum(error) => NativeJoinCause::SourceEnum(error),
            Self::UnitDefinitions { setting } => {
                NativeJoinCause::UnitDefinitions { setting: *setting }
            }
            Self::PopulationCatalog { setting, limit } => NativeJoinCause::PopulationCatalog {
                setting: *setting,
                limit,
            },
        }
    }

    /// The stage diagnostic attached at admission, if this was a resource denial.
    #[must_use]
    pub fn limit(&self) -> Option<&LimitExceeded> {
        match self {
            Self::Limit(error) => Some(&error.limit),
            Self::RowsLimit { limit, .. } | Self::PopulationCatalog { limit, .. } => Some(limit),
            Self::Projection(_)
            | Self::Equality(_)
            | Self::Rows(_)
            | Self::SourceEnum(_)
            | Self::UnitDefinitions { .. } => None,
        }
    }

    /// The stop the caller's owners raised, retained by the original cause.
    pub fn stop(&self) -> Option<&filament_exact::Stop> {
        match self {
            Self::Limit(error) => error.native.stop(),
            Self::Projection(error) => error.stop.as_ref(),
            Self::Equality(error) => error.stop.as_ref(),
            Self::Rows(error) => error.stop(),
            Self::RowsLimit { row, .. } => row.stop(),
            Self::SourceEnum(crate::SourceEnumCatalogError::Native(error)) => error.stop(),
            Self::SourceEnum(_) | Self::UnitDefinitions { .. } | Self::PopulationCatalog { .. } => {
                None
            }
        }
    }

    /// The stage setting for an actual resource denial, otherwise `None`.
    pub fn setting(&self) -> Option<Setting> {
        match self {
            Self::UnitDefinitions { setting } | Self::PopulationCatalog { setting, .. } => {
                Some(*setting)
            }
            Self::Limit(error) => error.native.setting(),
            Self::Projection(error) => fsl_semantics::model::intake::native_budget_setting(error)
                .or_else(|| error.stop.as_ref().and_then(stop_setting)),
            Self::Rows(error) | Self::SourceEnum(crate::SourceEnumCatalogError::Native(error)) => {
                error.stop().and_then(stop_setting)
            }
            Self::RowsLimit { row, .. } => row.stop().and_then(stop_setting),
            Self::SourceEnum(_) => None,
            Self::Equality(error) => match error.code {
                filament_contract_model::AdmittedEqualityReadErrorCode::WorkLimit => {
                    Some(fsl_foundation::Setting::I2WorkUnits)
                }
                _ => error.stop.as_ref().and_then(stop_setting),
            },
        }
    }
}

impl From<filament_contract_model::ExactTypeProjectionError> for NativeJoinFailure {
    fn from(error: filament_contract_model::ExactTypeProjectionError) -> Self {
        Self::Projection(Box::new(error))
    }
}

impl From<crate::SourceEnumCatalogError> for NativeJoinFailure {
    fn from(error: crate::SourceEnumCatalogError) -> Self {
        match error {
            crate::SourceEnumCatalogError::Native(error) => Self::Rows(error),
            other => Self::SourceEnum(other),
        }
    }
}

/// The FR-255 setting a live-storage refusal names; other stops name none.
pub(crate) fn stop_setting(stop: &filament_exact::Stop) -> Option<Setting> {
    match stop {
        filament_exact::Stop::Physical(filament_exact::PhysicalStop::WorkspaceLimit { .. }) => {
            Some(Setting::I2NativeJoinStorage)
        }
        _ => None,
    }
}

/// The amount a refused request needed, saturating when it is unrepresentable.
pub(crate) fn needed_amount(needed: filament_exact::Needed) -> u128 {
    match needed {
        filament_exact::Needed::Exact(amount) | filament_exact::Needed::AtLeast(amount) => {
            u128::from(amount)
        }
        filament_exact::Needed::Unrepresentable => u128::MAX,
    }
}
