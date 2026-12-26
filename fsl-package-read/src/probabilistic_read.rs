// SPDX-License-Identifier: AGPL-3.0-or-later
//! FSL FR-740: the random parameters, workloads, delays and rewards of an admitted
//! package, read from its `probabilistic` nodes.
//!
//! The IR's typed reads (such as [`CheckedPackageV2::random_parameters`] and
//! [`CheckedPackageV2::workloads`]) are keyed by a model node and an
//! operation, so a reader that does not know either walks the nodes itself;
//! this reads the admitted body of each random parameter, workload and
//! delay distribution node. The result names nodes and spells
//! values: [`fsl_semantics::model::state::StateModel::probabilistic_model`]
//! joins it to the selected domain packages and rebuilds S3's records.

use filament_contract_model::{
    CheckedLiteralRead, CheckedLiteralValue, CheckedNodeKind, CheckedPackageV2, CheckedTerm,
    LiteralKind, ProbabilisticForm,
};
use filament_exact::{Bounds, Rational, Stop, StorageBudget};
use fsl_semantics::check::{
    PackageDelay, PackageDelayFamily, PackageLiteral, PackageProbabilistic, PackageRandomParameter,
    PackageReward, PackageSupport, PackageWeight, PackageWorkload,
};

use crate::exact;
use crate::read::wire_graph;
use crate::BarePackage;

/// The package's `probabilistic` nodes do not read.
#[derive(Clone, Debug, Eq, PartialEq, thiserror::Error)]
pub enum ProbabilisticReadFault {
    /// An admitted node's body does not have the named form.
    #[error("an admitted probabilistic node does not read: {0}")]
    Malformed(&'static str),
    /// The caller's bounds, cancellation or storage owner stopped the read.
    #[error("the probabilistic read stopped: {0:?}")]
    Stopped(Stop),
}

impl From<Stop> for ProbabilisticReadFault {
    fn from(stop: Stop) -> Self {
        Self::Stopped(stop)
    }
}

fn bound(term: &CheckedTerm, position: usize) -> Option<&CheckedTerm> {
    match term {
        CheckedTerm::Aggregate { members, .. } => match members.get(position)? {
            CheckedTerm::Binding { value, .. } => Some(value),
            _ => None,
        },
        _ => None,
    }
}

fn members(term: &CheckedTerm) -> Option<&[CheckedTerm]> {
    match term {
        CheckedTerm::Aggregate { members, .. } => Some(members),
        _ => None,
    }
}

/// The literal `term` holds, if it is one.
fn literal_read<'t>(
    term: Option<&'t CheckedTerm>,
    bounds: &Bounds,
    storage: &StorageBudget,
) -> Result<Option<CheckedLiteralRead<'t>>, Stop> {
    match term {
        Some(term) => term.literal_read(bounds, storage),
        None => Ok(None),
    }
}

fn text<'t>(
    term: Option<&'t CheckedTerm>,
    bounds: &Bounds,
    storage: &StorageBudget,
) -> Result<Option<&'t str>, Stop> {
    Ok(match literal_read(term, bounds, storage)? {
        Some(CheckedLiteralRead {
            value: CheckedLiteralValue::Text(text),
            ..
        }) => Some(text),
        _ => None,
    })
}

fn rational(
    term: Option<&CheckedTerm>,
    bounds: &Bounds,
    storage: &StorageBudget,
) -> Result<Option<Rational>, Stop> {
    match literal_read(term, bounds, storage)? {
        Some(read) => ratio(read.value, bounds, storage),
        None => Ok(None),
    }
}

/// The rational a rational or integer literal spells.
fn ratio(
    value: CheckedLiteralValue<'_>,
    bounds: &Bounds,
    storage: &StorageBudget,
) -> Result<Option<Rational>, Stop> {
    match value {
        CheckedLiteralValue::Rational {
            numerator,
            denominator,
        } => exact::ratio(&numerator, &denominator, bounds, storage),
        CheckedLiteralValue::Integer(value) => exact::of_integer(&value, bounds, storage).map(Some),
        _ => Ok(None),
    }
}

fn literal(
    term: Option<&CheckedTerm>,
    bounds: &Bounds,
    storage: &StorageBudget,
) -> Result<Option<PackageLiteral>, Stop> {
    let Some(read) = literal_read(term, bounds, storage)? else {
        return Ok(None);
    };
    Ok(match (read.kind, read.value) {
        (LiteralKind::Boolean, CheckedLiteralValue::Boolean(value)) => {
            Some(PackageLiteral::Boolean(value))
        }
        (LiteralKind::Integer, CheckedLiteralValue::Integer(value)) => {
            Some(PackageLiteral::Integer(value))
        }
        (LiteralKind::Quantity, value) => {
            ratio(value, bounds, storage)?.map(PackageLiteral::Quantity)
        }
        (LiteralKind::Rational, value) => {
            ratio(value, bounds, storage)?.map(PackageLiteral::Rational)
        }
        (LiteralKind::Text, CheckedLiteralValue::Text(value)) => {
            Some(PackageLiteral::Text(value.to_owned()))
        }
        (LiteralKind::Enum, CheckedLiteralValue::Enum(case)) => {
            Some(PackageLiteral::Enum(case.to_owned()))
        }
        _ => None,
    })
}

impl BarePackage<'_> {
    /// FSL FR-740: every `random_parameter`, `workload` and `delay_distribution` node of the
    /// package, in node order, with the model nodes as structural keys.
    ///
    /// # Errors
    ///
    /// A [`ProbabilisticReadFault`] when an admitted node's body does not
    /// read, which admission rules out.
    pub fn probabilistic(
        &self,
        bounds: &filament_exact::Bounds,
        storage: &filament_exact::StorageBudget,
    ) -> Result<PackageProbabilistic, ProbabilisticReadFault> {
        read(self.package(), bounds, storage)
    }
}

fn read(
    package: &CheckedPackageV2,
    bounds: &filament_exact::Bounds,
    storage: &filament_exact::StorageBudget,
) -> Result<PackageProbabilistic, ProbabilisticReadFault> {
    let fault = ProbabilisticReadFault::Malformed;
    let stopped = |error| match error {
        crate::wire_id::WireIdError::Stopped(stop) => ProbabilisticReadFault::Stopped(stop),
        _ => fault("node-ids-rebuild-structural-keys"),
    };
    let graph = wire_graph(package, bounds, storage).map_err(stopped)?;
    let key = |term: Option<&CheckedTerm>| {
        let Some(CheckedTerm::Reference { target }) = term else {
            return Ok(None);
        };
        match graph.key(target, bounds, storage) {
            Ok(key) => Ok(Some(key)),
            Err(crate::wire_id::WireIdError::Stopped(stop)) => {
                Err(ProbabilisticReadFault::Stopped(stop))
            }
            Err(_) => Ok(None),
        }
    };
    let mut read = PackageProbabilistic::default();
    for (node, kind) in package
        .resolved_graph()
        .nodes
        .iter()
        .zip(package.node_kinds())
    {
        let body = &node.body;
        let text_at = |position: usize, what: &'static str| -> Result<String, ProbabilisticReadFault> {
            Ok(text(bound(body, position), bounds, storage)?
                .ok_or(fault(what))?
                .to_owned())
        };
        match kind {
            CheckedNodeKind::Probabilistic(ProbabilisticForm::RandomParameter) => {
                let rows = members(bound(body, 3).ok_or(fault("random-parameter-support"))?)
                    .ok_or(fault("random-parameter-support"))?;
                let mut support = Vec::new();
                for row in rows {
                    let value = literal(bound(row, 0), bounds, storage)?;
                    let weight = rational(bound(row, 1), bounds, storage)?;
                    let (Some(value), Some(weight)) = (value, weight) else {
                        return Err(fault("random-parameter-support-row"));
                    };
                    support.push(PackageSupport { value, weight });
                }
                read.random_parameters.push(PackageRandomParameter {
                    declaring: key(bound(body, 0))?
                        .ok_or(fault("random-parameter-declaring"))?,
                    operation: text_at(1, "random-parameter-operation")?,
                    parameter: text_at(2, "random-parameter-parameter")?,
                    support,
                });
            }
            CheckedNodeKind::Probabilistic(ProbabilisticForm::Workload) => {
                let rows = members(bound(body, 2).ok_or(fault("workload-weights"))?)
                    .ok_or(fault("workload-weights"))?;
                let mut weights = Vec::new();
                for row in rows {
                    let declaring = key(bound(row, 0))?;
                    let operation = text(bound(row, 1), bounds, storage)?;
                    let weight = rational(bound(row, 2), bounds, storage)?;
                    let (Some(declaring), Some(operation), Some(weight)) =
                        (declaring, operation, weight)
                    else {
                        return Err(fault("workload-weight-row"));
                    };
                    weights.push(PackageWeight {
                        declaring,
                        operation: operation.to_owned(),
                        weight,
                    });
                }
                read.workloads.push(PackageWorkload {
                    name: text_at(1, "workload-name")?,
                    model: key(bound(body, 0))?
                        .ok_or(fault("workload-model"))?,
                    weights,
                });
            }
            CheckedNodeKind::Probabilistic(ProbabilisticForm::DelayDistribution) => {
                read.delays.push(PackageDelay {
                    declaring: key(bound(body, 0))?
                        .ok_or(fault("delay-declaring"))?,
                    operation: text_at(1, "delay-operation")?,
                    family: delay_family(body, bounds, storage)?.ok_or(fault("delay-family"))?,
                });
            }
            CheckedNodeKind::Probabilistic(ProbabilisticForm::Reward) => {
                read.rewards.push(PackageReward {
                    declaring: key(bound(body, 0))?
                        .ok_or(fault("reward-declaring"))?,
                    operation: text_at(1, "reward-operation")?,
                    name: text_at(2, "reward-name")?,
                    value_type: key(bound(body, 3))?
                        .ok_or(fault("reward-value-type"))?,
                    function: key(bound(body, 4))?
                        .ok_or(fault("reward-expression"))?,
                });
            }
            _ => {}
        }
    }
    Ok(read)
}

/// The family of a `delay_distribution` body and its parameters.
#[ix_trace_rs::string_edge]
fn delay_family(
    body: &CheckedTerm,
    bounds: &Bounds,
    storage: &StorageBudget,
) -> Result<Option<PackageDelayFamily>, Stop> {
    let Some(parameters) = bound(body, 3) else {
        return Ok(None);
    };
    let at = |term: &CheckedTerm, position: usize| rational(bound(term, position), bounds, storage);
    Ok(match text(bound(body, 2), bounds, storage)? {
        Some("uniform") => Some(PackageDelayFamily::Uniform),
        Some("uniform_interval") => match (at(parameters, 0)?, at(parameters, 1)?) {
            (Some(lower), Some(upper)) => Some(PackageDelayFamily::UniformInterval { lower, upper }),
            _ => None,
        },
        Some("exponential") => {
            at(parameters, 0)?.map(|rate| PackageDelayFamily::Exponential { rate })
        }
        Some("discrete") => {
            let Some(rows) = members(parameters) else {
                return Ok(None);
            };
            let mut pairs = Vec::new();
            for row in rows {
                let (Some(value), Some(weight)) = (at(row, 0)?, at(row, 1)?) else {
                    return Ok(None);
                };
                pairs.push((value, weight));
            }
            Some(PackageDelayFamily::Discrete(pairs))
        }
        _ => None,
    })
}
