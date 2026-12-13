// SPDX-License-Identifier: AGPL-3.0-or-later
use super::*;
use ix_trace_rs::trace;

fn fixture(name: &str) -> Option<Value> {
    let path = format!("{}/../testdata/timed/{name}", env!("CARGO_MANIFEST_DIR"));
    let text = std::fs::read_to_string(path).ok()?;
    Some(serde_json::from_str(&text).expect("the fixture is JSON"))
}

fn window(value: &Value) -> Window {
    let ends = value.as_array().expect("an interval");
    Window::closed(
        ends[0].as_u64().expect("a lower end"),
        ends[1].as_u64().expect("an upper end"),
    )
}

/// The fixtures' formula notation as a [`Source`].
fn source(value: &Value, clocked: &[usize]) -> Source {
    let boxed = |member: &str| Box::new(source(&value[member], clocked));
    let pair = |member: &str| {
        let operands = value[member].as_array().expect("two operands");
        (
            Box::new(source(&operands[0], clocked)),
            Box::new(source(&operands[1], clocked)),
        )
    };
    if let Some(atom) = value.get("atom") {
        let atom = usize::try_from(atom.as_u64().expect("an atom")).expect("fits");
        return Source::Atom {
            atom,
            clocked: clocked.contains(&atom),
        };
    }
    if let Some(constant) = value.get("const") {
        return Source::Constant(constant.as_bool().expect("a constant"));
    }
    if value.get("not").is_some() {
        return Source::Not(boxed("not"));
    }
    for connective in ["and", "or", "implies"] {
        if value.get(connective).is_some() {
            let (left, right) = pair(connective);
            return match connective {
                "and" => Source::And(left, right),
                "or" => Source::Or(left, right),
                _ => Source::Implies(left, right),
            };
        }
    }
    let interval = window(&value["interval"]);
    match value["op"].as_str().expect("an operator") {
        "eventually" => Source::Eventually(interval, boxed("body")),
        "always" => Source::Always(interval, boxed("body")),
        "until" => Source::Until(interval, boxed("left"), boxed("right")),
        other => panic!("unknown operator {other}"),
    }
}

/// A residual in the wire grammar, read without any normal-form check.
fn lenient(value: &Value) -> Residual<()> {
    let members = value.as_array().expect("a residual");
    let head = members[0].as_str().expect("a head");
    let operands = || members[1..].iter().map(lenient).collect();
    match head {
        "accept" => Residual::Accept,
        "reject" => Residual::Reject,
        "and" => Residual::And(Operands(operands())),
        "or" => Residual::Or(Operands(operands())),
        kind => {
            let number = |index: usize| {
                members[index]
                    .as_str()
                    .expect("a decimal")
                    .parse::<u64>()
                    .expect("a number")
            };
            Residual::Pending(Obligation {
                kind: Kind::of(kind).expect("a kind"),
                occurrence: number(1),
                place: Place {
                    integer: number(2),
                    class: u32::try_from(number(3)).expect("fits"),
                },
                tag: (),
            })
        }
    }
}

fn model_places(classes: &Value) -> Vec<ClockPlace> {
    classes
        .as_array()
        .expect("model classes")
        .iter()
        .map(|class| match class.as_u64().expect("a class") {
            0 => ClockPlace::Integer(0),
            class => ClockPlace::Open {
                integer: 0,
                class: u32::try_from(class).expect("fits"),
            },
        })
        .collect()
}

fn classes_of(model: &[ClockPlace]) -> Vec<u64> {
    model
        .iter()
        .map(|place| match place {
            ClockPlace::Open { class, .. } => u64::from(*class),
            _ => 0,
        })
        .collect()
}

fn formula_named(fixture: &Value, name: &str) -> Formula {
    Formula::of(&source(&fixture["formulas"][name], &[]))
}

fn text(bytes: &[u8]) -> String {
    String::from_utf8(bytes.to_vec()).expect("JCS is UTF-8")
}

#[trace("FR-204-AC-21")]
#[test]
fn negation_normal_form_keeps_the_pre_order_occurrence() {
    // not ((eventually[0,1] a) until[1,3] (always[2,2] b)), occurrences
    // in pre-order: until 0, eventually 1, always 2.
    let source = Source::Not(Box::new(Source::Until(
        Window::closed(1, 3),
        Box::new(Source::Eventually(
            Window::closed(0, 1),
            Box::new(Source::Atom {
                atom: 0,
                clocked: false,
            }),
        )),
        Box::new(Source::Always(
            Window::closed(2, 2),
            Box::new(Source::Atom {
                atom: 1,
                clocked: false,
            }),
        )),
    )));
    let formula = Formula::of(&source);
    let kinds: Vec<Kind> = formula.operators.iter().map(|op| op.kind).collect();
    assert_eq!(kinds, [Kind::Release, Kind::Always, Kind::Eventually]);
    assert!(
        !formula.in_fragment(),
        "an interval operator in a left operand"
    );
    assert_eq!(formula.horizon(), 5);
    // `implies` keeps its operands' order: always 0 then eventually 1.
    let implies = Formula::of(&Source::Implies(
        Box::new(Source::Always(
            Window::closed(0, 1),
            Box::new(Source::Constant(true)),
        )),
        Box::new(Source::Eventually(
            Window::closed(0, 1),
            Box::new(Source::Constant(true)),
        )),
    ));
    let kinds: Vec<Kind> = implies.operators.iter().map(|op| op.kind).collect();
    assert_eq!(kinds, [Kind::Eventually, Kind::Eventually]);
}

#[trace("FR-196-AC-19")]
#[test]
fn the_producer_encodes_the_hand_byte_vectors() {
    let Some(fixture) = fixture("window_residual_bytes.json") else {
        return;
    };
    for entry in fixture["encode"].as_array().expect("encode vectors") {
        let name = entry["name"].as_str().expect("a name");
        let formula = formula_named(&fixture, entry["formula"].as_str().expect("a formula"));
        let mut model = model_places(&entry["model_classes"]);
        let normal = normalize(&mut model, lenient(&entry["input"]));
        let bytes = encode_bytes(&normal);
        assert_eq!(
            text(&bytes),
            entry["bytes"].as_str().expect("bytes"),
            "{name}"
        );
        let after: Vec<u64> = entry["model_classes_after"]
            .as_array()
            .expect("classes after")
            .iter()
            .map(|class| class.as_u64().expect("a class"))
            .collect();
        assert_eq!(classes_of(&model), after, "{name}: model classes");
        // The bytes are a normal member the reader accepts unchanged.
        let wire: Value = serde_json::from_slice(&bytes).expect("JSON");
        let after: Vec<u32> = after
            .into_iter()
            .map(|class| u32::try_from(class).expect("fits"))
            .collect();
        let read = read_key(&formula, &wire, &after)
            .unwrap_or_else(|refusal| panic!("{name}: refused {refusal:?}"));
        assert_eq!(encode_bytes(&read), bytes, "{name}: round trip");
    }
}

#[trace("FR-196-AC-19")]
#[test]
fn the_producer_reader_refuses_every_non_normal_member() {
    let Some(fixture) = fixture("window_residual_bytes.json") else {
        return;
    };
    for entry in fixture["refuse"].as_array().expect("refuse vectors") {
        let name = entry["name"].as_str().expect("a name");
        let formula = formula_named(&fixture, entry["formula"].as_str().expect("a formula"));
        let classes: Vec<u32> = entry["model_classes"]
            .as_array()
            .expect("classes")
            .iter()
            .map(|class| u32::try_from(class.as_u64().expect("a class")).expect("fits"))
            .collect();
        let wire: Value =
            serde_json::from_str(entry["wire"].as_str().expect("wire")).expect("JSON");
        let expected = match entry["reason"].as_str().expect("a reason") {
            "order" => KeyRefusal::Order,
            "constant operand" => KeyRefusal::ConstantOperand,
            "arity" => KeyRefusal::Arity,
            "nested connective" => KeyRefusal::NestedConnective,
            "class gap" => KeyRefusal::ClassGap,
            "decimal" => KeyRefusal::Decimal,
            "kind" => KeyRefusal::Kind,
            "occurrence" => KeyRefusal::Occurrence,
            "expired" => KeyRefusal::Expired,
            "shape" => KeyRefusal::Shape,
            other => panic!("unknown reason {other}"),
        };
        assert_eq!(
            read_key(&formula, &wire, &classes).err(),
            Some(expected),
            "{name}"
        );
    }
}

/// An exact time stamp `n` or `n/d` as `(numerator, denominator)`.
fn time(value: &Value) -> (u64, u64) {
    let text = value.as_str().expect("a time");
    match text.split_once('/') {
        Some((n, d)) => (n.parse().expect("n"), d.parse().expect("d")),
        None => (text.parse().expect("n"), 1),
    }
}

fn lcm(a: u64, b: u64) -> u64 {
    let gcd = |mut a: u64, mut b: u64| {
        while b != 0 {
            (a, b) = (b, a % b);
        }
        a
    };
    a / gcd(a, b) * b
}

/// The places of the elapsed times `fine` (in units of `1/scale`), ranked
/// together.
fn places_of(fine: &[u64], scale: u64) -> BTreeMap<u64, Place> {
    let fractions: BTreeSet<u64> = fine
        .iter()
        .map(|elapsed| elapsed % scale)
        .filter(|fraction| *fraction > 0)
        .collect();
    let rank: BTreeMap<u64, u32> = fractions.into_iter().zip(1_u32..).collect();
    fine.iter()
        .map(|elapsed| {
            let fraction = elapsed % scale;
            (
                *elapsed,
                Place {
                    integer: elapsed / scale,
                    class: if fraction == 0 { 0 } else { rank[&fraction] },
                },
            )
        })
        .collect()
}

/// Run one word: `S` at position 0, then for each later position the
/// delay (every obligation clock placed from its start time, which the tag
/// carries) and the read; then the end. The value and any `residual_after`
/// bytes are checked.
fn run_word(word: &Value) {
    let name = word["name"].as_str().expect("a name");
    let formula = Formula::of(&source(&word["formula"], &[]));
    let positions = word["positions"].as_array().expect("positions");
    let scale = positions
        .iter()
        .map(|position| time(&position["time"]).1)
        .fold(1, lcm);
    let fine = |position: &Value| {
        let (n, d) = time(&position["time"]);
        n * (scale / d)
    };
    let letter_at = |position: &Value| {
        let atoms: Vec<bool> = position["atoms"]
            .as_array()
            .expect("atoms")
            .iter()
            .map(|atom| atom.as_bool().expect("a truth"))
            .collect();
        move |atom: usize| atoms[atom]
    };
    let expect_after = |index: usize, residual: &Residual<u64>| {
        if let Some(bytes) = word["residual_after"][index.to_string()].as_str() {
            assert_eq!(
                text(&encode_bytes(residual)),
                bytes,
                "{name}: after {index}"
            );
        }
    };
    let mut model: Vec<ClockPlace> = Vec::new();
    let mut now = fine(&positions[0]);
    let mut residual = initial(&formula, &mut model, &letter_at(&positions[0]), &now);
    expect_after(0, &residual);
    let delay_to = |residual: Residual<u64>, at: u64| {
        let mut found = Vec::new();
        residual.obligations(&mut found);
        let elapsed: Vec<u64> = found.iter().map(|obligation| at - obligation.tag).collect();
        let placed = places_of(&elapsed, scale);
        advance(&formula, &mut Vec::new(), residual, &mut |obligation| {
            placed[&(at - obligation.tag)]
        })
    };
    for (index, position) in positions.iter().enumerate().skip(1) {
        let at = fine(position);
        if at > now {
            residual = delay_to(residual, at);
            now = at;
        }
        residual = read(&formula, &mut model, residual, &letter_at(position), &now);
        expect_after(index, &residual);
    }
    let value = match word["end"].as_str().expect("an end") {
        "diverges" => {
            let past = now + scale * (formula.horizon() + 1);
            delay_to(residual, past)
                .decided()
                .unwrap_or_else(|| panic!("{name}: undecided past the horizon"))
        }
        "time-lock" => time_lock_value(&residual),
        other => panic!("unknown end {other}"),
    };
    assert_eq!(
        u64::from(value),
        word["value"].as_u64().expect("a value"),
        "{name}"
    );
}

#[trace("FR-196-AC-19", "FR-204-AC-21")]
#[test]
fn the_producer_monitor_gives_every_hand_word_its_pointwise_value() {
    let Some(fixture) = fixture("window_words.json") else {
        return;
    };
    for word in fixture["words"].as_array().expect("words") {
        run_word(word);
    }
}

fn place(text: &str) -> ClockPlace {
    match text.as_bytes()[0] {
        b's' => ClockPlace::Saturated,
        b'i' => ClockPlace::Integer(text[1..].parse().expect("an integer")),
        _ => {
            let (integer, class) = text[1..].split_once('.').expect("oN.K");
            ClockPlace::Open {
                integer: integer.parse().expect("an integer"),
                class: class.parse().expect("a class"),
            }
        }
    }
}

#[trace("FR-196-AC-19")]
#[test]
fn the_producer_tail_search_decides_every_hand_tail() {
    let Some(fixture) = fixture("window_words.json") else {
        return;
    };
    for tail in fixture["tails"].as_array().expect("tails") {
        let name = tail["name"].as_str().expect("a name");
        let clocked: Vec<usize> = tail["clocked"]
            .as_array()
            .expect("clocked")
            .iter()
            .map(|atom| usize::try_from(atom.as_u64().expect("an atom")).expect("fits"))
            .collect();
        let formula = Formula::of(&source(&tail["formula"], &clocked));
        let clocks = tail["model"].as_array().expect("model");
        let caps: Vec<u64> = clocks
            .iter()
            .map(|clock| clock["cap"].as_u64().expect("a cap"))
            .collect();
        let model: Vec<ClockPlace> = clocks
            .iter()
            .map(|clock| place(clock["place"].as_str().expect("a place")))
            .collect();
        let letter: Vec<bool> = tail["letter"]
            .as_array()
            .expect("a letter")
            .iter()
            .map(|atom| atom.as_bool().expect("a truth"))
            .collect();
        let wire: Value =
            serde_json::from_str(tail["residual"].as_str().expect("a residual")).expect("JSON");
        let classes: Vec<u32> = model
            .iter()
            .map(|place| match place {
                ClockPlace::Open { class, .. } => *class,
                _ => 0,
            })
            .collect();
        let residual = read_key(&formula, &wire, &classes)
            .unwrap_or_else(|refusal| panic!("{name}: {refusal:?}"));
        let optimization = match tail["optimization"].as_str().expect("an optimization") {
            "minimum" => Optimization::Minimum,
            _ => Optimization::Maximum,
        };
        let outcome = tail_value(
            &formula,
            &caps,
            &model,
            &residual,
            &|atom, _| letter[atom],
            optimization,
            tail["limit"].as_u64().expect("a limit"),
        )
        .unwrap_or_else(|| panic!("{name}: the region is valid"));
        let expect = &tail["expect"];
        if expect == "limit" {
            assert!(
                matches!(outcome, TailOutcome::Limit { .. }),
                "{name}: {outcome:?}"
            );
            continue;
        }
        let TailOutcome::Decided {
            value,
            layer,
            stop,
            count,
        } = outcome
        else {
            panic!("{name}: {outcome:?}");
        };
        assert_eq!(
            u64::from(value),
            expect["value"].as_u64().expect("v"),
            "{name}"
        );
        assert_eq!(layer, expect["layer"].as_u64().expect("layer"), "{name}");
        let stop_name = match stop {
            TailStop::Target => "a",
            TailStop::Exhausted => "b",
            TailStop::Bound => "c",
        };
        assert_eq!(stop_name, expect["stop"].as_str().expect("stop"), "{name}");
        if let Some(expected) = expect["count"].as_u64() {
            assert_eq!(count, expected, "{name}: tail count");
        }
    }
}

/// FR-922: the clock count holds one clock per distinct obligation.
#[trace("FR-204-AC-21")]
#[test]
fn the_clock_count_holds_the_obligation_clocks() {
    let formula = Formula::of(&Source::Always(
        Window::closed(0, 4),
        Box::new(Source::Eventually(
            Window::closed(2, 2),
            Box::new(Source::Atom {
                atom: 0,
                clocked: false,
            }),
        )),
    ));
    let mut model = vec![ClockPlace::Integer(0)];
    let residual = initial(&formula, &mut model, &|_| false, &());
    assert_eq!(
        text(&encode_bytes(&residual)),
        "[\"and\",[\"always\",\"0\",\"0\",\"0\"],[\"eventually\",\"1\",\"0\",\"0\"]]"
    );
    assert_eq!(clock_count(1, &residual), 3);
    assert_eq!(
        monitor_key(&residual),
        json!([
            "window",
            [
                "and",
                ["always", "0", "0", "0"],
                ["eventually", "1", "0", "0"]
            ]
        ])
    );
}
