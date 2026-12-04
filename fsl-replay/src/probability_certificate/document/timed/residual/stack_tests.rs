// SPDX-License-Identifier: AGPL-3.0-or-later
//! Bounded prior-body controls and actual native owner depth witnesses.
use super::*;
use ix_trace_rs::trace;
use std::cell::RefCell;

// Retained from the parent implementation, with names changed only.
impl Clause {
    fn prior_lower(&mut self, written: &Written, positive: bool) -> usize {
        match written {
            Written::Truth(value) => self.push(Node::Truth(*value == positive)),
            Written::Predicate { index, reads_clock } => self.push(Node::Predicate {
                index: *index,
                positive,
                reads_clock: *reads_clock,
            }),
            Written::Not(inner) => self.prior_lower(inner, !positive),
            Written::And(a, b) | Written::Or(a, b) => {
                let a = self.prior_lower(a, positive);
                let b = self.prior_lower(b, positive);
                // De Morgan: a negated `and` is an `or` and the reverse.
                let conjunction = matches!(written, Written::And(..)) == positive;
                self.push(if conjunction {
                    Node::Both(a, b)
                } else {
                    Node::Either(a, b)
                })
            }
            Written::Implies(a, b) => {
                // (not a) or b; negated: a and (not b).
                let a = self.prior_lower(a, !positive);
                let b = self.prior_lower(b, positive);
                self.push(if positive {
                    Node::Either(a, b)
                } else {
                    Node::Both(a, b)
                })
            }
            Written::Eventually(span, inner) | Written::Always(span, inner) => {
                let number = self.intervals.len();
                self.intervals.push(Interval {
                    kind: OpKind::Eventually,
                    span: *span,
                    target: 0,
                    guard: None,
                });
                let target = self.prior_lower(inner, positive);
                let written_eventually = matches!(written, Written::Eventually(..));
                self.intervals[number].kind = if written_eventually == positive {
                    OpKind::Eventually
                } else {
                    OpKind::Always
                };
                self.intervals[number].target = target;
                self.push(Node::Interval(number as u64))
            }
            Written::Until(span, left, right) => {
                let number = self.intervals.len();
                self.intervals.push(Interval {
                    kind: if positive {
                        OpKind::Until
                    } else {
                        OpKind::Release
                    },
                    span: *span,
                    target: 0,
                    guard: None,
                });
                let guard = self.prior_lower(left, positive);
                let target = self.prior_lower(right, positive);
                self.intervals[number].guard = Some(guard);
                self.intervals[number].target = target;
                self.push(Node::Interval(number as u64))
            }
        }
    }
    fn prior_horizon(&self, node: usize) -> u64 {
        match &self.nodes[node] {
            Node::Truth(_) | Node::Predicate { .. } => 0,
            Node::Both(a, b) | Node::Either(a, b) => {
                self.prior_horizon(*a).max(self.prior_horizon(*b))
            }
            Node::Interval(number) => {
                let interval = &self.intervals[*number as usize];
                let below = interval
                    .guard
                    .map_or(0, |guard| self.prior_horizon(guard))
                    .max(self.prior_horizon(interval.target));
                interval.span.to.saturating_add(below)
            }
        }
    }
}
fn prior_enter<M: Clone>(
    clause: &Clause,
    node: usize,
    truth: &dyn Fn(usize) -> bool,
    mark: &M,
) -> Owed<M> {
    match &clause.nodes[node] {
        Node::Truth(value) => Owed::truth(*value),
        Node::Predicate {
            index, positive, ..
        } => Owed::truth(truth(*index) == *positive),
        Node::Both(a, b) => Owed::All(vec![
            prior_enter(clause, *a, truth, mark),
            prior_enter(clause, *b, truth, mark),
        ]),
        Node::Either(a, b) => Owed::Any(vec![
            prior_enter(clause, *a, truth, mark),
            prior_enter(clause, *b, truth, mark),
        ]),
        Node::Interval(number) => {
            let due = Due {
                kind: clause.intervals[*number as usize].kind,
                occurrence: *number,
                whole: 0,
                rank: 0,
                mark: mark.clone(),
            };
            prior_observe(clause, &due, truth, mark)
        }
    }
}

/// `R` of one obligation at a position.
fn prior_observe<M: Clone>(
    clause: &Clause,
    due: &Due<M>,
    truth: &dyn Fn(usize) -> bool,
    mark: &M,
) -> Owed<M> {
    let Some(interval) = clause.interval(due.occurrence) else {
        return Owed::Wait(due.clone());
    };
    let inside = interval.span.holds(due.whole, due.rank);
    let itself = Owed::Wait(due.clone());
    let target = |outside: bool| {
        if inside {
            prior_enter(clause, interval.target, truth, mark)
        } else {
            Owed::truth(outside)
        }
    };
    let guard = || {
        interval
            .guard
            .map_or(Owed::Met, |guard| prior_enter(clause, guard, truth, mark))
    };
    match interval.kind {
        OpKind::Eventually => Owed::Any(vec![target(false), itself]),
        OpKind::Always => Owed::All(vec![target(true), itself]),
        OpKind::Until => Owed::Any(vec![target(false), Owed::All(vec![guard(), itself])]),
        OpKind::Release => Owed::All(vec![target(true), Owed::Any(vec![guard(), itself])]),
    }
}
fn prior_parse(clause: &Clause, value: &Value) -> Result<Owed<()>, WindowKeyError> {
    let Some(items) = value.as_array() else {
        return Err(WindowKeyError::NotAMember);
    };
    let Some(head) = items.first().and_then(Value::as_str) else {
        return Err(WindowKeyError::NotAMember);
    };
    if head == "accept" || head == "reject" {
        return if items.len() == 1 {
            Ok(Owed::truth(head == "accept"))
        } else {
            Err(WindowKeyError::WrongLength)
        };
    }
    if head == "and" || head == "or" {
        if items.len() < 3 {
            return Err(WindowKeyError::WrongLength);
        }
        let all = head == "and";
        let mut parts = Vec::new();
        let mut last: Option<Vec<u8>> = None;
        for item in &items[1..] {
            let part = prior_parse(clause, item)?;
            if part.settled().is_some() {
                return Err(WindowKeyError::ConstantInsideConnective);
            }
            if matches!((&part, all), (Owed::All(_), true) | (Owed::Any(_), false)) {
                return Err(WindowKeyError::SameConnectiveInside);
            }
            let bytes = bytes_of(item);
            if last.as_ref().is_some_and(|last| bytes <= *last) {
                return Err(WindowKeyError::OutOfOrder);
            }
            last = Some(bytes);
            parts.push(part);
        }
        return Ok(if all {
            Owed::All(parts)
        } else {
            Owed::Any(parts)
        });
    }
    if items.len() != 4 {
        return Err(WindowKeyError::WrongLength);
    }
    let kind = OpKind::from_wire(head).ok_or(WindowKeyError::WrongKind)?;
    let occurrence: u64 = number(&items[1])?;
    let whole: u64 = number(&items[2])?;
    let rank: u32 = number(&items[3])?;
    let interval = clause
        .interval(occurrence)
        .ok_or(WindowKeyError::NoSuchOccurrence)?;
    if interval.kind != kind {
        return Err(WindowKeyError::WrongKind);
    }
    if interval.span.behind(whole, rank) {
        return Err(WindowKeyError::PastItsWindow);
    }
    Ok(Owed::Wait(Due {
        kind,
        occurrence,
        whole,
        rank,
        mark: (),
    }))
}
fn prior_tail(clause: &Clause, node: usize, truth: &dyn Fn(usize) -> bool) -> Option<bool> {
    match &clause.nodes[node] {
        Node::Truth(value) => Some(*value),
        Node::Predicate {
            reads_clock: true, ..
        } => None,
        Node::Predicate {
            index, positive, ..
        } => Some(truth(*index) == *positive),
        Node::Both(a, b) => match (prior_tail(clause, *a, truth), prior_tail(clause, *b, truth)) {
            (Some(false), _) | (_, Some(false)) => Some(false),
            (Some(true), Some(true)) => Some(true),
            _ => None,
        },
        Node::Either(a, b) => {
            match (prior_tail(clause, *a, truth), prior_tail(clause, *b, truth)) {
                (Some(true), _) | (_, Some(true)) => Some(true),
                (Some(false), Some(false)) => Some(false),
                _ => None,
            }
        }
        Node::Interval(number) => {
            let interval = &clause.intervals[*number as usize];
            let target = prior_tail(clause, interval.target, truth);
            match (interval.kind, target) {
                (OpKind::Eventually | OpKind::Until, Some(false)) => Some(false),
                (OpKind::Always | OpKind::Release, Some(true)) => Some(true),
                _ => None,
            }
        }
    }
}

fn atom(index: usize) -> Written {
    Written::Predicate {
        index,
        reads_clock: index == 2,
    }
}

fn examples() -> Vec<Written> {
    let s = Span::closed(0, 2);
    vec![
        Written::Truth(false),
        atom(0),
        Written::Not(Box::new(atom(1))),
        Written::And(Box::new(atom(0)), Box::new(atom(1))),
        Written::Or(Box::new(atom(0)), Box::new(atom(2))),
        Written::Implies(Box::new(atom(0)), Box::new(atom(1))),
        Written::Eventually(s, Box::new(atom(0))),
        Written::Always(s, Box::new(atom(1))),
        Written::Until(s, Box::new(atom(0)), Box::new(atom(1))),
        Written::Until(
            s,
            Box::new(Written::Always(s, Box::new(atom(0)))),
            Box::new(Written::Eventually(s, Box::new(atom(1)))),
        ),
    ]
}

#[trace("FR-204-AC-21", "FR-196-AC-19")]
#[test]
fn timed_lower_and_progression_preserve_prior_body_events() {
    for written in examples() {
        for positive in [false, true] {
            let mut actual = Clause {
                nodes: vec![],
                top: 0,
                intervals: vec![],
            };
            actual.top = actual.lower(&written, positive);
            let mut prior = Clause {
                nodes: vec![],
                top: 0,
                intervals: vec![],
            };
            prior.top = prior.prior_lower(&written, positive);
            assert_eq!(format!("{actual:?}"), format!("{prior:?}"));
            assert_eq!(actual.horizon(), prior.prior_horizon(prior.top));
            let reads = RefCell::new(Vec::new());
            let truth = |index| {
                reads.borrow_mut().push(index);
                index % 2 == 0
            };
            let value = enter(&actual, actual.top, &truth, &());
            let events = reads.take();
            assert_eq!(value, prior_enter(&prior, prior.top, &truth, &()));
            assert_eq!(events, reads.take());
            let tail = tail_truth_of(&actual, actual.top, &truth);
            let events = reads.take();
            assert_eq!(tail, prior_tail(&prior, prior.top, &truth));
            assert_eq!(events, reads.take());
            for occurrence in 0..=actual.intervals.len() as u64 {
                for whole in [0, 1, 2, 3] {
                    for rank in [0, 1] {
                        let due = Due {
                            kind: OpKind::Eventually,
                            occurrence,
                            whole,
                            rank,
                            mark: (),
                        };
                        let value = observe(&actual, &due, &truth, &());
                        let events = reads.take();
                        assert_eq!(value, prior_observe(&prior, &due, &truth, &()));
                        assert_eq!(events, reads.take());
                    }
                }
            }
        }
    }
    // An until reads its target before its guard; outside it still reads its guard.
    let clause = Clause::new(&Written::Until(
        Span::closed(1, 2),
        Box::new(atom(0)),
        Box::new(atom(1)),
    ));
    let reads = RefCell::new(Vec::new());
    let truth = |index| {
        reads.borrow_mut().push(index);
        true
    };
    let due = Due {
        kind: OpKind::Until,
        occurrence: 0,
        whole: 1,
        rank: 0,
        mark: (),
    };
    let value = observe(&clause, &due, &truth, &());
    assert_eq!(reads.take(), vec![1, 0]);
    assert_eq!(
        value,
        Owed::Any(vec![
            Owed::Met,
            Owed::All(vec![Owed::Met, Owed::Wait(due.clone())])
        ])
    );
    let due = Due { whole: 0, ..due };
    drop(observe(&clause, &due, &truth, &()));
    assert_eq!(reads.take(), vec![0]);
}

#[trace("FR-196-AC-19")]
#[test]
fn timed_normal_members_keep_first_errors_bytes_and_rank_order() {
    let clause = Clause::new(&Written::And(
        Box::new(Written::Eventually(Span::closed(0, 2), Box::new(atom(0)))),
        Box::new(Written::Always(Span::closed(0, 2), Box::new(atom(1)))),
    ));
    let cases = [
        serde_json::json!(null),
        serde_json::json!([]),
        serde_json::json!([0]),
        serde_json::json!(["accept"]),
        serde_json::json!(["accept", "x"]),
        serde_json::json!(["and", ["accept"], null]),
        serde_json::json!(["and", ["eventually", "0", "0", "0"]]),
        serde_json::json!([
            "or",
            ["always", "1", "0", "0"],
            ["eventually", "0", "0", "0"]
        ]),
        serde_json::json!([
            "or",
            ["eventually", "0", "0", "0"],
            ["always", "1", "0", "0"]
        ]),
        serde_json::json!([
            "and",
            ["eventually", "0", "0", "0"],
            ["eventually", "0", "0", "0"]
        ]),
        serde_json::json!([
            "and",
            [
                "and",
                ["always", "1", "0", "0"],
                ["eventually", "0", "0", "0"]
            ],
            null
        ]),
        serde_json::json!(["wrong"]),
        serde_json::json!(["wrong", "x", "x", "x"]),
        serde_json::json!(["eventually", "00", "x", "x"]),
        serde_json::json!(["eventually", "0", "x", "x"]),
        serde_json::json!(["eventually", "0", "0", "x"]),
        serde_json::json!(["eventually", "99", "0", "0"]),
        serde_json::json!(["always", "0", "3", "0"]),
        serde_json::json!(["eventually", "0", "3", "0"]),
    ];
    for value in cases {
        assert_eq!(
            parse(&clause, &value),
            prior_parse(&clause, &value),
            "{value}"
        );
    }
    let first = |mark| {
        Owed::Wait(Due {
            kind: OpKind::Eventually,
            occurrence: 0,
            whole: 0,
            rank: 0,
            mark,
        })
    };
    let normalized = tidy(&Owed::All(vec![
        first(10),
        Owed::All(vec![first(20), Owed::Met]),
    ]));
    assert_eq!(
        normalized,
        first(20),
        "rightmost duplicate survives the pending stack"
    );
    let (value, bytes) = write_member(&normalized);
    assert_eq!(bytes, br#"["eventually","0","0","0"]"#);
    filament_canonical::drop_value(value);
    assert_eq!(
        read_window_member(
            &clause,
            &serde_json::json!(["eventually", "0", "0", "2"]),
            &[]
        ),
        Err(WindowKeyError::RanksWithGap)
    );
}

struct Count(usize);
impl fmt::Write for Count {
    fn write_str(&mut self, text: &str) -> fmt::Result {
        self.0 += text.len();
        Ok(())
    }
}
struct Refuse;
impl fmt::Write for Refuse {
    fn write_str(&mut self, _: &str) -> fmt::Result {
        Err(fmt::Error)
    }
}

#[trace("FR-356-AC-14")]
#[test]
fn timed_owned_operations_preserve_derived_shapes_and_payload_order() {
    use fmt::Write;
    #[derive(Clone, Debug, PartialEq)]
    enum Prior {
        Met,
        Broken,
        Wait(Due<u64>),
        All(Vec<Prior>),
        Any(Vec<Prior>),
    }
    fn old(value: &Owed<u64>) -> Prior {
        match value {
            Owed::Met => Prior::Met,
            Owed::Broken => Prior::Broken,
            Owed::Wait(due) => Prior::Wait(due.clone()),
            Owed::All(items) => Prior::All(items.iter().map(old).collect()),
            Owed::Any(items) => Prior::Any(items.iter().map(old).collect()),
        }
    }
    let due = |mark| {
        Owed::Wait(Due {
            kind: OpKind::Until,
            occurrence: mark,
            whole: 2,
            rank: 1,
            mark,
        })
    };
    let owed = Owed::All(vec![
        Owed::Met,
        Owed::Any(vec![due(10), Owed::Broken]),
        due(20),
    ]);
    let prior = old(&owed);
    assert_eq!(format!("{owed:?}"), format!("{prior:?}"));
    assert_eq!(format!("{owed:#?}"), format!("{prior:#?}"));
    assert_eq!(format!("{owed:x?}"), format!("{prior:x?}"));
    assert_eq!(format!("{owed:#X?}"), format!("{prior:#X?}"));
    assert_eq!(old(&owed.clone()), prior.clone());
    assert_eq!(owed, owed.clone());
    assert_ne!(owed, Owed::All(vec![Owed::Met]));
    let mut sink = Refuse;
    assert!(write!(sink, "{owed:?}").is_err());
    let seen = RefCell::new(Vec::new());
    let mapped = owed.each_due(&mut |due| {
        seen.borrow_mut().push(due.mark);
        Owed::Wait(due.clone())
    });
    assert_eq!(seen.take(), vec![10, 20]);
    assert_eq!(mapped, owed);
    assert_eq!(
        owed.dues().iter().map(|due| due.mark).collect::<Vec<_>>(),
        vec![20, 10]
    );
    let forgotten = forget(&owed);
    assert_eq!(
        forgotten
            .dues()
            .iter()
            .map(|due| due.occurrence)
            .collect::<Vec<_>>(),
        vec![20, 10]
    );
    assert!(!at_time_lock(&owed));
    assert!(at_time_lock(&Owed::<()>::All(vec![])));
    assert!(!at_time_lock(&Owed::<()>::Any(vec![])));
    for written in examples() {
        assert_eq!(format!("{written:?}"), format!("{:?}", written.clone()));
        assert!(write!(Refuse, "{written:#?}").is_err());
    }
}

#[trace("FR-356-AC-14", "FR-204-AC-21", "FR-196-AC-19")]
#[test]
fn timed_actual_owners_reach_the_deep_leaf_and_release_on_a_small_stack() {
    std::thread::Builder::new()
        .stack_size(512 * 1024)
        .spawn(|| {
            use fmt::Write;
            const DEPTH: usize = 100_000;
            let mut written = atom(0);
            for _ in 0..DEPTH {
                written = Written::Eventually(Span::closed(0, 1), Box::new(written));
            }
            let cloned = written.clone();
            let mut at = &cloned;
            for _ in 0..DEPTH {
                let Written::Eventually(span, child) = at else {
                    panic!("lost interval level")
                };
                assert_eq!(*span, Span::closed(0, 1));
                at = child;
            }
            assert!(matches!(at, Written::Predicate { index: 0, .. }));
            let mut sink = Count(0);
            write!(sink, "{written:?}").unwrap();
            assert!(sink.0 > DEPTH);
            let clause = Clause::new(&written);
            assert_eq!(clause.intervals.len(), DEPTH);
            assert_eq!(clause.horizon(), DEPTH as u64);
            let reads = RefCell::new(Vec::new());
            let owed = enter(
                &clause,
                clause.top,
                &|index| {
                    reads.borrow_mut().push(index);
                    true
                },
                &(),
            );
            assert_eq!(reads.take(), vec![0]);
            let mut at = &owed;
            for occurrence in 0..DEPTH {
                let Owed::Any(parts) = at else {
                    panic!("lost progression level")
                };
                assert_eq!(parts.len(), 2);
                let Owed::Wait(due) = &parts[1] else {
                    panic!("lost self obligation")
                };
                assert_eq!(due.occurrence, occurrence as u64);
                at = &parts[0];
            }
            assert!(matches!(at, Owed::Met));
            let mut copied = owed.clone();
            assert_eq!(owed, copied);
            let mut at = &mut copied;
            for _ in 0..DEPTH {
                let Owed::Any(parts) = at else {
                    panic!("lost copied progression level")
                };
                at = &mut parts[0];
            }
            *at = Owed::Broken;
            assert_ne!(owed, copied, "equality reaches the terminal leaf");
            let mut expected = DEPTH as u64;
            let mapped = owed.each_due(&mut |due| {
                expected -= 1;
                assert_eq!(due.occurrence, expected);
                Owed::Wait(due.clone())
            });
            assert_eq!(expected, 0);
            assert_eq!(mapped, owed);
            assert_eq!(forget(&owed), owed);
            assert!(at_time_lock(&owed));
            assert!(!at_time_lock(&copied));
            write!(sink, "{owed:?}").unwrap();
            let (value, bytes) = write_member(&owed);
            assert!(bytes.starts_with(br#"["or",["or","#));
            assert!(bytes.len() > DEPTH);
            filament_canonical::drop_value(value);
            assert_eq!(tail_truth_of(&clause, clause.top, &|_| false), Some(false));
            // Every owner, including the two Written values, leaves scope normally.
        })
        .unwrap()
        .join()
        .unwrap();
}

#[trace("FR-204-AC-21", "FR-196-AC-19")]
#[test]
fn timed_valid_nested_windows_complete_native_normalization() {
    std::thread::Builder::new()
        .stack_size(512 * 1024)
        .spawn(|| {
            const DEPTH: usize = 1024;
            let started = std::time::Instant::now();
            let leaf = || Written::Eventually(Span::closed(1, 2), Box::new(atom(0)));
            let mut written = leaf();
            for level in 0..DEPTH {
                written = if level % 2 == 0 {
                    Written::And(Box::new(written), Box::new(leaf()))
                } else {
                    Written::Or(Box::new(written), Box::new(leaf()))
                };
            }
            let clause = Clause::new(&written);
            let no_read = |_| panic!("a target outside its window was read");
            let owed = at_origin(&clause, &mut [], &no_read, &());
            assert_eq!(owed.dues().len(), DEPTH + 1);
            assert!(owed.dues().iter().any(|due| due.occurrence == DEPTH as u64));
            let (value, bytes) = write_member(&owed);
            let value = crate::MonitorMember::from(value);
            let read = read_window_member(&clause, &value, &[]).unwrap();
            assert_eq!(read, owed);
            let (roundtrip, second) = write_member(&read);
            assert_eq!(bytes, second);
            filament_canonical::drop_value(roundtrip);
            let read = at_position(&clause, &mut [], &read, &no_read, &());
            assert_eq!(read, owed);
            let delayed = elapse(&clause, &mut [], &read, &mut |_| (1, 0));
            assert_eq!(delayed.dues().len(), DEPTH + 1);
            assert!(delayed.dues().iter().all(|due| due.whole == 1));
            assert_eq!(
                at_position(&clause, &mut [], &delayed, &|_| true, &()),
                Owed::Met
            );
            assert_eq!(
                elapse(&clause, &mut [], &delayed, &mut |_| (3, 0)),
                Owed::Broken
            );
            eprintln!(
                "native timed normalize/parse/position/delay depth={DEPTH}, elapsed={:?}, bytes={}",
                started.elapsed(),
                bytes.len()
            );
        })
        .unwrap()
        .join()
        .unwrap();
}

#[trace("FR-356-AC-14", "FR-204-AC-21")]
#[test]
fn timed_payload_callbacks_follow_the_prior_progression_and_owner_order() {
    use std::rc::Rc;
    #[derive(Debug)]
    struct Mark {
        id: u64,
        events: Rc<RefCell<Vec<(&'static str, u64)>>>,
    }
    impl Clone for Mark {
        fn clone(&self) -> Self {
            self.events.borrow_mut().push(("clone", self.id));
            Self {
                id: self.id,
                events: Rc::clone(&self.events),
            }
        }
    }
    impl PartialEq for Mark {
        fn eq(&self, other: &Self) -> bool {
            self.events.borrow_mut().push(("eq", self.id));
            self.id == other.id
        }
    }
    impl Drop for Mark {
        fn drop(&mut self) {
            self.events.borrow_mut().push(("drop", self.id));
        }
    }
    let events = Rc::new(RefCell::new(Vec::new()));
    let mark = Mark {
        id: 7,
        events: Rc::clone(&events),
    };
    for written in examples() {
        let clause = Clause::new(&written);
        let actual = enter(&clause, clause.top, &|_| true, &mark);
        let actual_events = events.take();
        let prior = prior_enter(&clause, clause.top, &|_| true, &mark);
        assert_eq!(actual_events, events.take());
        assert_eq!(actual, prior);
        events.borrow_mut().clear();
        drop(actual);
        let actual_events = events.take();
        drop(prior);
        assert_eq!(actual_events, events.take());
    }
    let due = |id| {
        Owed::Wait(Due {
            kind: OpKind::Eventually,
            occurrence: id,
            whole: 0,
            rank: 0,
            mark: Mark {
                id,
                events: Rc::clone(&events),
            },
        })
    };
    let owed = Owed::All(vec![due(1), Owed::Any(vec![due(2), due(3)])]);
    let cloned = owed.clone();
    assert_eq!(
        events.take(),
        vec![("clone", 1), ("clone", 2), ("clone", 3)]
    );
    assert_eq!(owed, cloned);
    assert_eq!(events.take(), vec![("eq", 1), ("eq", 2), ("eq", 3)]);
    drop(owed);
    assert_eq!(events.take(), vec![("drop", 1), ("drop", 2), ("drop", 3)]);
    drop(cloned);
    assert_eq!(events.take(), vec![("drop", 1), ("drop", 2), ("drop", 3)]);
}

#[trace("FR-356-AC-14")]
#[test]
fn timed_written_debug_preserves_all_derived_modes() {
    #[derive(Debug)]
    #[expect(
        dead_code,
        reason = "original derived payload fields are read through Debug parity"
    )]
    enum Prior {
        Truth(bool),
        Predicate { index: usize, reads_clock: bool },
        Not(Box<Prior>),
        And(Box<Prior>, Box<Prior>),
        Or(Box<Prior>, Box<Prior>),
        Implies(Box<Prior>, Box<Prior>),
        Eventually(Span, Box<Prior>),
        Always(Span, Box<Prior>),
        Until(Span, Box<Prior>, Box<Prior>),
    }
    fn old(value: &Written) -> Prior {
        match value {
            Written::Truth(value) => Prior::Truth(*value),
            Written::Predicate { index, reads_clock } => Prior::Predicate {
                index: *index,
                reads_clock: *reads_clock,
            },
            Written::Not(a) => Prior::Not(Box::new(old(a))),
            Written::And(a, b) => Prior::And(Box::new(old(a)), Box::new(old(b))),
            Written::Or(a, b) => Prior::Or(Box::new(old(a)), Box::new(old(b))),
            Written::Implies(a, b) => Prior::Implies(Box::new(old(a)), Box::new(old(b))),
            Written::Eventually(span, a) => Prior::Eventually(*span, Box::new(old(a))),
            Written::Always(span, a) => Prior::Always(*span, Box::new(old(a))),
            Written::Until(span, a, b) => Prior::Until(*span, Box::new(old(a)), Box::new(old(b))),
        }
    }
    for written in examples() {
        let prior = old(&written);
        assert_eq!(format!("{written:?}"), format!("{prior:?}"));
        assert_eq!(format!("{written:#?}"), format!("{prior:#?}"));
        assert_eq!(format!("{written:x?}"), format!("{prior:x?}"));
        assert_eq!(format!("{written:#X?}"), format!("{prior:#X?}"));
    }
}
