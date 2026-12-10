// SPDX-License-Identifier: AGPL-3.0-or-later
//! Original owner refusals from the shared native admission pass.

use crate::NativeJoinLimits;
use fsl_foundation::Code;
use ix_trace_rs::implements;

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
    /// FSL producer row materialization refused before an allocation.
    #[error(transparent)]
    Rows(#[from] crate::NativeRowError),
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
    /// Attach the stage diagnostic using the same caller budget that refused.
    /// Semantic refusals remain unchanged. Already attached diagnostics are
    /// retained, so a later budget use cannot rewrite their attempted count.
    pub fn with_budget(self, budget: &filament_contract_model::NativeJoinBudget) -> Self {
        if matches!(self, Self::Limit(_) | Self::PopulationCatalog { .. }) {
            return self;
        }
        match NativeJoinLimits::from_budget(budget).refusal(self.clone(), budget) {
            Some(error) => Self::Limit(Box::new(error)),
            None => self,
        }
    }

    /// The original owner refusal, without the stage diagnostic envelope.
    #[must_use]
    pub fn native(&self) -> &Self {
        match self {
            Self::Limit(error) => error.native.native(),
            native => native,
        }
    }

    /// The stage diagnostic attached at admission, if this was a resource denial.
    #[must_use]
    pub fn limit(&self) -> Option<&fsl_foundation::diagnostic::LimitExceeded> {
        match self {
            Self::Limit(error) => Some(&error.limit),
            Self::PopulationCatalog { limit, .. } => Some(limit),
            Self::Projection(_)
            | Self::Equality(_)
            | Self::Rows(_)
            | Self::SourceEnum(_)
            | Self::UnitDefinitions { .. } => None,
        }
    }

    /// The stage setting for an actual resource denial, otherwise `None`.
    pub fn setting(&self) -> Option<fsl_foundation::Setting> {
        match self {
            Self::UnitDefinitions { setting } | Self::PopulationCatalog { setting, .. } => {
                Some(*setting)
            }
            Self::Limit(error) => error.native.setting(),
            Self::Projection(error) => fsl_semantics::model::intake::native_budget_setting(error),
            Self::Rows(error) | Self::SourceEnum(crate::SourceEnumCatalogError::Native(error)) => {
                error.denied().map(|charge| match charge.kind {
                    filament_contract_model::NativeJoinChargeKind::Work => {
                        fsl_foundation::Setting::I2WorkUnits
                    }
                    filament_contract_model::NativeJoinChargeKind::Storage => {
                        fsl_foundation::Setting::I2NativeJoinStorage
                    }
                })
            }
            Self::SourceEnum(_) => None,
            Self::Equality(error) => match error.code {
                filament_contract_model::AdmittedEqualityReadErrorCode::WorkLimit => {
                    Some(fsl_foundation::Setting::I2WorkUnits)
                }
                filament_contract_model::AdmittedEqualityReadErrorCode::StorageLimit => {
                    Some(fsl_foundation::Setting::I2NativeJoinStorage)
                }
                _ => None,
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

/// The reader's mapping of a native join failure onto the stage limit of the
/// pass's [`NativeJoinLimits`] record.
pub trait NativeJoinDenial {
    /// Map an exhausted native join using this pass's original ceilings and
    /// the budget's first unpaid charge. A bound retained by the owner refusal
    /// remains authoritative.
    /// Returns `None` for a non-budget error or a budget without a recorded
    /// unpaid charge. `native` and `budget` must come from the same pass.
    fn refusal(
        self,
        native: impl Into<NativeJoinFailure>,
        budget: &filament_contract_model::NativeJoinBudget,
    ) -> Option<crate::NativeJoinLimitError>;
}

impl NativeJoinDenial for NativeJoinLimits {
    fn refusal(
        self,
        native: impl Into<NativeJoinFailure>,
        budget: &filament_contract_model::NativeJoinBudget,
    ) -> Option<crate::NativeJoinLimitError> {
        let native = native.into();
        let setting = native.setting()?;
        let unpaid = budget.first_unpaid()?;
        let (bound, consumed) = match unpaid.kind {
            filament_contract_model::NativeJoinChargeKind::Work => {
                (self.work, budget.consumed().work)
            }
            filament_contract_model::NativeJoinChargeKind::Storage => {
                (self.storage, budget.consumed().storage)
            }
        };
        let bound = match native.native() {
            crate::NativeJoinFailure::Projection(error) => error.configured_bound.unwrap_or(bound),
            crate::NativeJoinFailure::Rows(error) => error.configured_bound().unwrap_or(bound),
            crate::NativeJoinFailure::Equality(_)
            | crate::NativeJoinFailure::Limit(_)
            | crate::NativeJoinFailure::SourceEnum(_)
            | crate::NativeJoinFailure::UnitDefinitions { .. }
            | crate::NativeJoinFailure::PopulationCatalog { .. } => bound,
        };
        let actual = u128::from(consumed).saturating_add(unpaid.amount);
        Some(crate::NativeJoinLimitError {
            native,
            limit: fsl_foundation::diagnostic::LimitExceeded::new(setting, bound, actual),
        })
    }
}
