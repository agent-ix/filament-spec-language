// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-400-AC-64 to AC-67: the work a checked graph lookup charges its caller,
//! compared with the log recorded before the graph moved.

use std::fmt::Write as _;

use filament_exact::{NodeKey, Reservation, ReservationDenied};
use filament_semantic_value::location::ExpressionLocation;
use fsl_semantics::check::SourceCheckedGraph;
use fsl_semantics::model::footprint::{FootprintBudget, GraphFootprint};
use ix_trace_rs::trace;

use crate::imported_call::{admitted_library, compile, HEADER};

const EXPECTED: &str = include_str!("fr400_graph_charges.expected");

const FUNCTIONS: &str = "function lt using v(x: Int[0, 9], y: Int[0, 9]): Boolean pure { x < y }\n\
    function pick using v(x: Int[0, 9]): Boolean pure \
    { if x = 0 then lt(x, 4) else lt(0, x) and x > 1 }\n";

/// A budget that logs each call and denies the one it is told to.
struct Recorder<'a> {
    keys: &'a [NodeKey],
    log: Vec<String>,
    works: usize,
    compares: usize,
    deny_work: Option<usize>,
    deny_compare: Option<usize>,
}

impl<'a> Recorder<'a> {
    fn new(keys: &'a [NodeKey]) -> Self {
        Self {
            keys,
            log: Vec::new(),
            works: 0,
            compares: 0,
            deny_work: None,
            deny_compare: None,
        }
    }

    fn name(&self, key: &NodeKey) -> usize {
        self.keys
            .iter()
            .position(|held| held == key)
            .expect("a semantic node key")
    }

    fn compared(&mut self, left: &NodeKey, right: &NodeKey, count: usize) {
        let entry = format!("c{},{},{count}", self.name(left), self.name(right));
        self.log.push(entry);
    }
}

impl Reservation for Recorder<'_> {
    fn reserve(&mut self, bytes: usize) -> Result<(), ReservationDenied> {
        self.log.push(format!("r{bytes}"));
        Ok(())
    }
}

impl filament_exact::IntegerDecimalBudget for Recorder<'_> {
    fn work(&mut self, units: u64) -> Result<(), ReservationDenied> {
        self.log.push(format!("w{units}"));
        self.works += 1;
        if self.deny_work == Some(self.works) {
            return Err(ReservationDenied);
        }
        Ok(())
    }
}

impl FootprintBudget for Recorder<'_> {
    fn admit_node_comparisons(
        &mut self,
        left: &NodeKey,
        right: &NodeKey,
        count: usize,
    ) -> Result<(), ReservationDenied> {
        self.compared(left, right, count);
        self.compares += 1;
        if self.deny_compare == Some(self.compares) {
            return Err(ReservationDenied);
        }
        Ok(())
    }
}

/// The log with each run of an equal entry written once with its length.
fn runs(log: &[String]) -> String {
    let mut text = String::new();
    let mut rest = log;
    while let Some(first) = rest.first() {
        let length = rest.iter().take_while(|entry| *entry == first).count();
        match length {
            1 => write!(text, " {first}"),
            _ => write!(text, " {first}*{length}"),
        }
        .expect("a string write");
        rest = &rest[length..];
    }
    text
}

fn keys(graph: &SourceCheckedGraph) -> Vec<NodeKey> {
    graph
        .semantic_graph()
        .nodes()
        .map(|node| node.key())
        .collect()
}

fn locations(graph: &SourceCheckedGraph) -> Vec<ExpressionLocation> {
    let mut locations: Vec<_> = graph
        .occurrences()
        .map(|(_, _, location)| location.clone())
        .collect();
    locations.sort();
    locations.dedup();
    locations
}

/// Every point of `graph`: the selections, then the log.
fn walk(
    graph: &SourceCheckedGraph,
    budget: &mut Recorder<'_>,
) -> Result<Vec<String>, ReservationDenied> {
    let keys = keys(graph);
    let mut points = Vec::new();
    let mut adapter = GraphFootprint(budget);
    graph.checked().try_for_each_diagnostic_point(
        &mut adapter,
        &mut |location, point, budget| {
            budget.0.log.push("visit".to_owned());
            points.push(format!(
                "{location:?} -> {:?}",
                point.map(|(node, origin)| (
                    keys.iter().position(|held| held == node),
                    origin.role(),
                    origin.ordinal()
                ))
            ));
            Ok::<_, ReservationDenied>(())
        },
    )?;
    Ok(points)
}

fn record(out: &mut String, name: &str, graph: &SourceCheckedGraph) {
    let keys = keys(graph);
    writeln!(out, "== {name}: {} nodes", keys.len()).unwrap();
    let mut budget = Recorder::new(&keys);
    let points = walk(graph, &mut budget).expect("an unlimited walk");
    for point in points {
        writeln!(out, "point {point}").unwrap();
    }
    writeln!(out, "walk{}", runs(&budget.log)).unwrap();
    let mut asked = locations(graph);
    // A location with no occurrence.
    asked.push(ExpressionLocation::root(
        filament_semantic_value::location::ExpressionOwner::TypeDeclaration {
            name: "absent".to_owned(),
        },
    ));
    for location in asked {
        let mut budget = Recorder::new(&keys);
        let point = graph
            .checked()
            .diagnostic_point_at_with_budget(&location, &mut GraphFootprint(&mut budget))
            .expect("an unlimited lookup")
            .map(|(node, _)| budget.name(node));
        writeln!(out, "at {location:?} = {point:?}{}", runs(&budget.log)).unwrap();
    }
}

/// The join-function and body-authentication lookups of every function.
fn record_functions(out: &mut String, graph: &SourceCheckedGraph) {
    let keys = keys(graph);
    for function in graph.checked().functions().functions() {
        let log = std::cell::RefCell::new(Vec::new());
        let name = |key: &NodeKey| keys.iter().position(|held| held == key);
        let body = graph
            .checked()
            .diagnostic_join_function_with_work(
                function.identity(),
                &mut |units| {
                    log.borrow_mut().push(format!("w{units}"));
                    Ok::<_, ReservationDenied>(())
                },
                &mut |left, right| {
                    log.borrow_mut()
                        .push(format!("c{:?},{:?}", name(left), name(right)));
                    Ok(())
                },
            )
            .expect("an unlimited lookup");
        writeln!(
            out,
            "join {} found={}{}",
            function.name(),
            body.is_some(),
            runs(&log.borrow())
        )
        .unwrap();
        let mut log = Vec::new();
        let owned = graph
            .checked()
            .authenticates_checked_body_with_work(function.body(), &mut |units| {
                log.push(format!("w{units}"));
                Ok::<_, ReservationDenied>(())
            })
            .expect("an unlimited lookup");
        writeln!(out, "owns {}={owned}{}", function.name(), runs(&log)).unwrap();
    }
}

fn corpus() -> Vec<(&'static str, SourceCheckedGraph)> {
    let functions = compile(&format!("{HEADER}{FUNCTIONS}"), Vec::new()).expect("functions check");
    let quantified = compile(
        &format!(
            "{HEADER}function every using v(x: Int[0, 9]): Boolean pure \
             {{ let q: Sequence<Integer>[0, 2] = sequence[x, x] in forall(y in q: y <= 9) }}\n"
        ),
        Vec::new(),
    )
    .expect("the quantifier checks");
    vec![("functions", functions), ("quantified", quantified)]
}

/// A unit that imports `test/geometry` under two qualifiers and `test/other`,
/// which exports the same callee, between them in qualifier order.
fn importer() -> SourceCheckedGraph {
    const F: &str = "function f using v(x: Int[0, 9]): Boolean pure { x < 5 }\n";
    let geometry = admitted_library("test/geometry", F, &["f"]).expect("geometry checks");
    let other = admitted_library(
        "test/other",
        &format!("{F}function marker using v(x: Int[0, 9]): Boolean pure {{ x < 6 }}\n"),
        &["f", "marker"],
    )
    .expect("other checks");
    compile(
        &format!(
            "{HEADER}import \"test/other\" as b;\n\
             import \"test/geometry\" as c;\n\
             import \"test/geometry\" as a;\n\
             function caller using v(y: Int[0, 9]): Boolean pure \
             {{ a::f(y) and b::f(y) and c::f(y) }}\n"
        ),
        vec![geometry, other],
    )
    .expect("the importer checks")
}

fn record_imports(out: &mut String, graph: &SourceCheckedGraph) {
    writeln!(out, "== imports").unwrap();
    let scope = graph.checked().scope();
    let declares_marker = |imported: &filament_checked::CheckedGraph| {
        imported.functions().function_identity("marker").is_some()
    };
    for imported in scope.imported_graphs() {
        writeln!(out, "import marker={}", declares_marker(imported)).unwrap();
    }
    let callee = scope
        .imported_graphs()
        .next()
        .and_then(|imported| imported.functions().function_identity("f"))
        .expect("f is exported");
    let found = scope.imported_graph(callee).map(declares_marker);
    writeln!(out, "callee f marker={found:?}").unwrap();
    let exported = scope
        .imported_graphs()
        .filter(|imported| imported.functions().function_identity("f") == Some(callee))
        .count();
    writeln!(out, "libraries exporting the callee={exported}").unwrap();
}

#[trace("FR-400-AC-64", "FR-400-AC-66", "FR-400-AC-67")]
#[test]
fn the_graph_lookups_charge_the_recorded_log() {
    let mut out = String::new();
    for (name, graph) in corpus() {
        record(&mut out, name, &graph);
        record_functions(&mut out, &graph);
    }
    record_imports(&mut out, &importer());
    assert_eq!(out, EXPECTED, "{out}");
}

/// FR-400-AC-65: a denied call is the last one, and its error comes back.
#[trace("FR-400-AC-65")]
#[test]
fn a_denied_lookup_stops_at_the_denied_call() {
    for (name, graph) in corpus() {
        let keys = keys(&graph);
        let mut full = Recorder::new(&keys);
        walk(&graph, &mut full).expect("an unlimited walk");
        let last = locations(&graph).pop().expect("a location");
        let mut at = Recorder::new(&keys);
        graph
            .checked()
            .diagnostic_point_at_with_budget(&last, &mut GraphFootprint(&mut at))
            .expect("an unlimited lookup");
        for (full, is_walk) in [(&full, true), (&at, false)] {
            for (total, compare) in [(full.works, false), (full.compares, true)] {
                for k in [1, 2, total / 2, total.saturating_sub(1), total] {
                    if k == 0 || k > total {
                        continue;
                    }
                    let mut budget = Recorder::new(&keys);
                    if compare {
                        budget.deny_compare = Some(k);
                    } else {
                        budget.deny_work = Some(k);
                    }
                    let denied = if is_walk {
                        walk(&graph, &mut budget).map(|_| ())
                    } else {
                        graph
                            .checked()
                            .diagnostic_point_at_with_budget(
                                &last,
                                &mut GraphFootprint(&mut budget),
                            )
                            .map(|_| ())
                    };
                    assert_eq!(denied, Err(ReservationDenied), "{name} {compare} {k}");
                    assert_eq!(
                        budget.log,
                        full.log[..budget.log.len()],
                        "{name} {compare} {k}"
                    );
                    let calls = if compare {
                        budget.compares
                    } else {
                        budget.works
                    };
                    assert_eq!(calls, k, "{name} {compare} {k}");
                    let last_call = budget.log.last().expect("a call");
                    assert!(
                        last_call.starts_with(if compare { 'c' } else { 'w' }),
                        "{name} {compare} {k}: {last_call}"
                    );
                }
            }
        }
    }
}
