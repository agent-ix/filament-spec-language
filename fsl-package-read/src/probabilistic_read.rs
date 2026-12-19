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
    CheckedLiteralValue, CheckedNodeKind, CheckedPackageV2, CheckedTerm, LiteralKind,
    ProbabilisticForm,
};
use filament_exact::{Integer, Rational};
use fsl_semantics::check::{
    PackageDelay, PackageDelayFamily, PackageLiteral, PackageProbabilistic, PackageRandomParameter,
    PackageReward, PackageSupport, PackageWeight, PackageWorkload,
};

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
    Stopped(filament_exact::Stop),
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

fn text(term: &CheckedTerm) -> Option<&str> {
    match term.literal_read()?.value {
        CheckedLiteralValue::Text(text) => Some(text),
        _ => None,
    }
}

fn rational(term: &CheckedTerm) -> Option<Rational> {
    match term.literal_read()?.value {
        CheckedLiteralValue::Rational {
            numerator,
            denominator,
        } => Rational::new(
            numerator.to_string().parse().ok()?,
            denominator.to_string().parse().ok()?,
        )
        .ok(),
        CheckedLiteralValue::Integer(value) => Some(Rational::from_integer(
            value.to_string().parse::<Integer>().ok()?,
        )),
        _ => None,
    }
}

fn literal(term: &CheckedTerm) -> Option<PackageLiteral> {
    let read = term.literal_read()?;
    Some(match (read.kind, read.value) {
        (LiteralKind::Boolean, CheckedLiteralValue::Boolean(value)) => {
            PackageLiteral::Boolean(value)
        }
        (LiteralKind::Integer, CheckedLiteralValue::Integer(value)) => {
            PackageLiteral::Integer(value.to_string().parse().ok()?)
        }
        (LiteralKind::Quantity, _) => PackageLiteral::Quantity(rational(term)?),
        (LiteralKind::Rational, _) => PackageLiteral::Rational(rational(term)?),
        (LiteralKind::Text, CheckedLiteralValue::Text(value)) => {
            PackageLiteral::Text(value.to_owned())
        }
        (LiteralKind::Enum, CheckedLiteralValue::Enum(case)) => {
            PackageLiteral::Enum(case.to_owned())
        }
        _ => return None,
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
        match kind {
            CheckedNodeKind::Probabilistic(ProbabilisticForm::RandomParameter) => {
                let support = members(bound(body, 3).ok_or(fault("random-parameter-support"))?)
                    .ok_or(fault("random-parameter-support"))?
                    .iter()
                    .map(|row| {
                        Some(PackageSupport {
                            value: literal(bound(row, 0)?)?,
                            weight: rational(bound(row, 1)?)?,
                        })
                    })
                    .collect::<Option<Vec<_>>>()
                    .ok_or(fault("random-parameter-support-row"))?;
                read.random_parameters.push(PackageRandomParameter {
                    declaring: key(bound(body, 0))?
                        .ok_or(fault("random-parameter-declaring"))?,
                    operation: bound(body, 1)
                        .and_then(text)
                        .ok_or(fault("random-parameter-operation"))?
                        .to_owned(),
                    parameter: bound(body, 2)
                        .and_then(text)
                        .ok_or(fault("random-parameter-parameter"))?
                        .to_owned(),
                    support,
                });
            }
            CheckedNodeKind::Probabilistic(ProbabilisticForm::Workload) => {
                let weights = members(bound(body, 2).ok_or(fault("workload-weights"))?)
                    .ok_or(fault("workload-weights"))?
                    .iter()
                    .map(|row| {
                        let Some(declaring) = key(bound(row, 0))? else {
                            return Ok(None);
                        };
                        Ok((|| {
                            Some(PackageWeight {
                                declaring,
                                operation: text(bound(row, 1)?)?.to_owned(),
                                weight: rational(bound(row, 2)?)?,
                            })
                        })())
                    })
                    .collect::<Result<Option<Vec<_>>, ProbabilisticReadFault>>()?
                    .ok_or(fault("workload-weight-row"))?;
                read.workloads.push(PackageWorkload {
                    name: bound(body, 1)
                        .and_then(text)
                        .ok_or(fault("workload-name"))?
                        .to_owned(),
                    model: key(bound(body, 0))?
                        .ok_or(fault("workload-model"))?,
                    weights,
                });
            }
            CheckedNodeKind::Probabilistic(ProbabilisticForm::DelayDistribution) => {
                read.delays.push(PackageDelay {
                    declaring: key(bound(body, 0))?
                        .ok_or(fault("delay-declaring"))?,
                    operation: bound(body, 1)
                        .and_then(text)
                        .ok_or(fault("delay-operation"))?
                        .to_owned(),
                    family: delay_family(body).ok_or(fault("delay-family"))?,
                });
            }
            CheckedNodeKind::Probabilistic(ProbabilisticForm::Reward) => {
                read.rewards.push(PackageReward {
                    declaring: key(bound(body, 0))?
                        .ok_or(fault("reward-declaring"))?,
                    operation: bound(body, 1)
                        .and_then(text)
                        .ok_or(fault("reward-operation"))?
                        .to_owned(),
                    name: bound(body, 2)
                        .and_then(text)
                        .ok_or(fault("reward-name"))?
                        .to_owned(),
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
fn delay_family(body: &CheckedTerm) -> Option<PackageDelayFamily> {
    let parameters = bound(body, 3)?;
    Some(match text(bound(body, 2)?)? {
        "uniform" => PackageDelayFamily::Uniform,
        "uniform_interval" => PackageDelayFamily::UniformInterval {
            lower: rational(bound(parameters, 0)?)?,
            upper: rational(bound(parameters, 1)?)?,
        },
        "exponential" => PackageDelayFamily::Exponential {
            rate: rational(bound(parameters, 0)?)?,
        },
        "discrete" => PackageDelayFamily::Discrete(
            members(parameters)?
                .iter()
                .map(|row| Some((rational(bound(row, 0)?)?, rational(bound(row, 1)?)?)))
                .collect::<Option<Vec<_>>>()?,
        ),
        _ => return None,
    })
}
