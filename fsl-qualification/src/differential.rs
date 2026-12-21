// SPDX-License-Identifier: AGPL-3.0-or-later
//! Shared comparison rules for generated-model route differentials.

/// A route's result, grouped by whether it made a complete decision.
#[derive(Debug, Eq, PartialEq)]
pub enum RouteResult<T, E> {
    /// The route completed with a semantic result.
    Decided(T),
    /// The route did not make a decision; the typed disposition is retained.
    NonDecision(E),
    /// The route stopped in the kernel and did not make a decision.
    Stopped(filament_exact::Stop),
}

/// One generated model with enough source information to reproduce a finding.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct GeneratedModel {
    /// Seed used by the generator.
    pub seed: u64,
    /// Zero-based generated model index.
    pub index: u64,
    /// Exact generated source bytes.
    pub source: Vec<u8>,
}

/// Return reproducible source models from the shared bounded parity generator.
pub fn generated_models(seed: u64, count: u64) -> impl Iterator<Item = GeneratedModel> {
    super::parity::generated_sources(seed, count).map(move |(index, source)| GeneratedModel {
        seed,
        index,
        source,
    })
}

/// One named route closure supplied to a generated comparison.
pub struct NamedRoute<F> {
    /// Name retained in any disagreement record.
    pub name: &'static str,
    /// Route evaluation for one generated model.
    pub run: F,
}

impl<F> NamedRoute<F> {
    /// Name a route closure for use with [`run_differential`].
    pub const fn new(name: &'static str, run: F) -> Self {
        Self { name, run }
    }
}

/// Bounds for generated model evaluation and retained report details.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct DifferentialLimits {
    /// Maximum number of generated models evaluated.
    pub max_models: u64,
    /// Maximum retained findings and exclusions.
    pub max_retained: usize,
}

/// A completed disagreement between two routes, with its generated model.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct DifferentialFinding<T> {
    /// Reproducible model input.
    pub model: GeneratedModel,
    /// Name of the first route.
    pub left_route: String,
    /// Name of the second route.
    pub right_route: String,
    /// First route's completed decision.
    pub left: T,
    /// Second route's completed decision.
    pub right: T,
}

/// A generated pair for which at least one route did not decide.
#[derive(Debug, Eq, PartialEq)]
pub struct DifferentialExclusion<E> {
    /// Reproducible model input.
    pub model: GeneratedModel,
    /// Left route's typed non-decision, when it did not decide.
    pub left: Option<E>,
    /// Right route's typed non-decision, when it did not decide.
    pub right: Option<E>,
    /// Left route's kernel Stop, when it stopped.
    pub left_stop: Option<filament_exact::Stop>,
    /// Right route's kernel Stop, when it stopped.
    pub right_stop: Option<filament_exact::Stop>,
}

/// Counts and bounded details from a generated route comparison.
#[derive(Debug, Eq, PartialEq)]
pub struct DifferentialReport<T, E> {
    /// Number of generated models compared.
    pub generated: u64,
    /// Number of model pairs on which both routes decided.
    pub comparable: u64,
    /// Number of pairs excluded because at least one route did not decide.
    pub excluded: u64,
    /// Number of completed disagreements, including details beyond retention cap.
    pub disagreements: u64,
    /// Retained reproducible disagreements.
    pub findings: Vec<DifferentialFinding<T>>,
    /// Retained typed route exclusions.
    pub exclusions: Vec<DifferentialExclusion<E>>,
}

/// Run two routes over generated models and retain bounded findings and exclusions.
///
/// Route closures normalize complete outcomes to `T`. `decisions_equal` can
/// apply the route contract's value rule, such as comparing a sample estimate
/// against an exact result using its confidence interval.
#[must_use]
pub fn run_differential<T, E, Models, Left, Right, Equal>(
    models: Models,
    mut left: NamedRoute<Left>,
    mut right: NamedRoute<Right>,
    decisions_equal: Equal,
    limits: DifferentialLimits,
) -> DifferentialReport<T, E>
where
    Models: IntoIterator<Item = GeneratedModel>,
    Left: FnMut(&GeneratedModel) -> RouteResult<T, E>,
    Right: FnMut(&GeneratedModel) -> RouteResult<T, E>,
    Equal: Fn(&T, &T) -> bool,
{
    let mut report = DifferentialReport {
        generated: 0,
        comparable: 0,
        excluded: 0,
        disagreements: 0,
        findings: Vec::new(),
        exclusions: Vec::new(),
    };
    let max_models = usize::try_from(limits.max_models).unwrap_or(usize::MAX);
    for model in models.into_iter().take(max_models) {
        report.generated = report.generated.saturating_add(1);
        let left_result = (left.run)(&model);
        let right_result = (right.run)(&model);
        match (left_result, right_result) {
            (RouteResult::Decided(left_value), RouteResult::Decided(right_value)) => {
                report.comparable = report.comparable.saturating_add(1);
                if !decisions_equal(&left_value, &right_value) {
                    report.disagreements = report.disagreements.saturating_add(1);
                    if report.findings.len() < limits.max_retained {
                        report.findings.push(DifferentialFinding {
                            model: model.clone(),
                            left_route: left.name.to_owned(),
                            right_route: right.name.to_owned(),
                            left: left_value,
                            right: right_value,
                        });
                    }
                }
            }
            (left_result, right_result) => {
                report.excluded = report.excluded.saturating_add(1);
                if report.exclusions.len() < limits.max_retained {
                    let (left, left_stop) = match left_result {
                        RouteResult::NonDecision(reason) => (Some(reason), None),
                        RouteResult::Stopped(stop) => (None, Some(stop)),
                        RouteResult::Decided(_) => (None, None),
                    };
                    let (right, right_stop) = match right_result {
                        RouteResult::NonDecision(reason) => (Some(reason), None),
                        RouteResult::Stopped(stop) => (None, Some(stop)),
                        RouteResult::Decided(_) => (None, None),
                    };
                    report.exclusions.push(DifferentialExclusion {
                        model: model.clone(),
                        left,
                        right,
                        left_stop,
                        right_stop,
                    });
                }
            }
        }
    }
    report
}

/// The relationship between two route results.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum RouteComparison {
    /// Both routes made the same decision.
    Agreement,
    /// Both routes made different decisions.
    Disagreement,
    /// At least one route did not make a decision.
    NotComparable,
}

/// Compare two routes only when both completed a decision.
#[must_use]
pub fn compare_routes<T: Eq, E>(
    left: &RouteResult<T, E>,
    right: &RouteResult<T, E>,
) -> RouteComparison {
    match (left, right) {
        (RouteResult::Decided(left), RouteResult::Decided(right)) if left == right => {
            RouteComparison::Agreement
        }
        (RouteResult::Decided(_), RouteResult::Decided(_)) => RouteComparison::Disagreement,
        _ => RouteComparison::NotComparable,
    }
}

/// Retain the generated input and both route decisions when they disagree.
#[must_use]
pub fn find_disagreement<T: Clone + Eq, E>(
    model: &GeneratedModel,
    left_route: &str,
    left: &RouteResult<T, E>,
    right_route: &str,
    right: &RouteResult<T, E>,
) -> Option<DifferentialFinding<T>> {
    if compare_routes(left, right) != RouteComparison::Disagreement {
        return None;
    }
    let (RouteResult::Decided(left), RouteResult::Decided(right)) = (left, right) else {
        return None;
    };
    Some(DifferentialFinding {
        model: model.clone(),
        left_route: left_route.to_owned(),
        right_route: right_route.to_owned(),
        left: left.clone(),
        right: right.clone(),
    })
}

#[cfg(test)]
mod tests {
    use super::{
        compare_routes, find_disagreement, generated_models, run_differential, DifferentialLimits,
        GeneratedModel, NamedRoute, RouteComparison, RouteResult,
    };
    use ix_trace_rs::trace;

    /// TC-1386: the differential classifier reports a wrong answer only when both routes decide.
    #[trace("TC-1386")]
    #[test]
    fn incomplete_route_is_not_a_disagreement() {
        assert_eq!(
            compare_routes(
                &RouteResult::<_, &str>::Decided(true),
                &RouteResult::NonDecision("incomplete"),
            ),
            RouteComparison::NotComparable
        );
        assert_eq!(
            compare_routes(
                &RouteResult::<_, &str>::Decided(true),
                &RouteResult::Decided(true),
            ),
            RouteComparison::Agreement
        );
        assert_eq!(
            compare_routes(
                &RouteResult::<_, &str>::Decided(true),
                &RouteResult::Decided(false),
            ),
            RouteComparison::Disagreement
        );
        let model = GeneratedModel {
            seed: 23,
            index: 4,
            source: b"function main(): Boolean pure { true }".to_vec(),
        };
        let finding = find_disagreement(
            &model,
            "source",
            &RouteResult::<_, &str>::Decided(true),
            "package",
            &RouteResult::Decided(false),
        )
        .expect("a complete disagreement retains the generated model");
        assert_eq!(finding.model, model);
        assert_eq!(
            (finding.left_route.as_str(), finding.right_route.as_str()),
            ("source", "package")
        );
    }

    /// TC-779 FR-295-AC-5: differential cases reuse the reproducible generated source corpus.
    #[trace("TC-779", "FR-295-AC-5")]
    #[test]
    fn generated_models_retain_seed_index_and_source_bytes() {
        let first = generated_models(17, 3).collect::<Vec<_>>();
        let repeated = generated_models(17, 3).collect::<Vec<_>>();
        assert_eq!(first, repeated);
        assert!(first.iter().enumerate().all(|(index, model)| {
            model.seed == 17 && model.index == index as u64 && !model.source.is_empty()
        }));
    }

    /// TC-1386: generated comparisons retain only complete disagreements and typed exclusions.
    #[trace("TC-1386")]
    #[test]
    fn generated_routes_report_disagreement_and_exclude_incomplete_pairs() {
        let report = run_differential(
            generated_models(29, 10),
            NamedRoute::new("source", |model: &GeneratedModel| {
                if model.index == 0 {
                    RouteResult::Decided(true)
                } else {
                    RouteResult::NonDecision("incomplete")
                }
            }),
            NamedRoute::new("package", |model: &GeneratedModel| {
                if model.index == 0 {
                    RouteResult::Decided(false)
                } else {
                    RouteResult::NonDecision("unsupported")
                }
            }),
            |left, right| left == right,
            DifferentialLimits {
                max_models: 2,
                max_retained: 4,
            },
        );
        assert_eq!(
            (report.generated, report.comparable, report.excluded),
            (2, 1, 1)
        );
        assert_eq!(report.disagreements, 1);
        assert_eq!(report.findings.len(), 1);
        assert_eq!(report.findings[0].model.index, 0);
        assert!(!report.findings[0].model.source.is_empty());
        assert_eq!(report.exclusions.len(), 1);
        assert_eq!(report.exclusions[0].left, Some("incomplete"));
        assert_eq!(report.exclusions[0].right, Some("unsupported"));

        let sampled_exact = run_differential(
            generated_models(31, 1),
            NamedRoute::new("sampler", |_: &GeneratedModel| {
                RouteResult::<_, &str>::Decided((100_i64, 95_i64, 105_i64))
            }),
            NamedRoute::new("exact", |_: &GeneratedModel| {
                RouteResult::Decided((103_i64, 103_i64, 103_i64))
            }),
            |sample, exact| sample.1 <= exact.0 && exact.0 <= sample.2,
            DifferentialLimits {
                max_models: 1,
                max_retained: 1,
            },
        );
        assert_eq!(sampled_exact.disagreements, 0);
    }
}
