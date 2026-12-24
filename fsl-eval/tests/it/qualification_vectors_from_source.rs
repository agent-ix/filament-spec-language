// SPDX-License-Identifier: AGPL-3.0-or-later
//! Published qualification vectors executed through authored FSL source or
//! their specified value-admission boundary. Every published vector has one
//! status: run here, run by a named test elsewhere, or explicitly short of its
//! row. A row that is short is not a successful qualification.

use filament_eval::FamilyOutcome;
use filament_exact::{
    admit_text, compare_ieee, IeeeComparison, IeeeValue, Integer, LimitKind, Needed, Outcome,
    Quantity, Rational, Refusal, SemanticStop, Stop, TextPayload, TextProfile, TextType,
    UnitDomain, Value, ValueLimits,
};
use filament_semantic_value::checking::{CheckMode, CheckingLimits};
use filament_semantic_value::loss::ValueLoss;
use filament_specification::{QualificationVector, TestCase, QUALIFICATION_VECTORS};
use fsl_eval::value::CheckedPackageEvaluation;
use fsl_foundation::QualifiedName;
use fsl_package::CheckedPackage;
use fsl_semantics::check::{AssemblyCause, TopologyRetained};
use fsl_semantics::model::object_environment::ObjectEnvironment;
use fsl_semantics::value::{admit_ieee_profile, DefinitionRole};
use ix_trace_rs::trace;

use crate::support::{kernel, route};

const UNLIMITED: ValueLimits = ValueLimits {
    integer_bits: u64::MAX,
    decimal_digits: u64::MAX,
    scale_expansion: u64::MAX,
    text_input_bytes: u64::MAX,
    text_scalars: u64::MAX,
    normalized_scalars: u64::MAX,
    unit_edges: u64::MAX,
    value_occurrences: u64::MAX,
};

/// An observed or expected result. Integers are held as their canonical
/// decimal spelling, so an expectation is a plain value.
#[derive(Clone, Debug, PartialEq)]
enum Expected {
    Boolean(bool),
    Integer(String),
    Decimal {
        /// The normalized coefficient and scale.
        value: (String, u32),
        losses: Vec<DecimalLoss>,
    },
    Rational {
        numerator: String,
        denominator: String,
    },
    IeeeRefused {
        code: String,
        cause: Option<String>,
        flags: Vec<String>,
    },
    Float {
        bits: u64,
        flags: Vec<String>,
    },
    Quantity {
        numerator: String,
        denominator: String,
        unit_domain: UnitDomain,
    },
    /// A quantity held as a Decimal, with the rounding that produced it.
    RoundedQuantity {
        numerator: String,
        denominator: String,
        unit_domain: UnitDomain,
        losses: Vec<DecimalLoss>,
    },
    /// The retained, profile-normalized scalars of a text.
    Text(String),
    Refused {
        code: String,
        cause: Option<String>,
    },
    /// A refusal for which the standard names a code and no cause.
    RefusedCode(String),
    /// A refusal for which the standard names no code. A syntax refusal does
    /// not satisfy it.
    RefusedAny,
    /// A portable value-limit stop: the setting, its bound and the size the
    /// operation needed.
    Stopped {
        limit_kind: LimitKind,
        bound: u64,
        needed: Needed,
    },
    /// The same portable value-limit stop, met while the call admits an
    /// argument under the caller's bounds, before the body runs.
    ArgumentStopped {
        limit_kind: LimitKind,
        bound: u64,
        needed: Needed,
    },
    Undefined,
    Admitted,
}

/// Whether `actual` satisfies `expected`, comparing of a refusal only what the
/// standard names.
fn agrees(expected: &Expected, actual: &Expected) -> bool {
    match (expected, actual) {
        (Expected::RefusedCode(code), Expected::Refused { code: actual, .. }) => code == actual,
        (Expected::RefusedAny, Expected::Refused { code, .. }) => code != "invalid_syntax",
        _ => expected == actual,
    }
}

#[derive(Clone, Debug, PartialEq)]
struct DecimalLoss {
    numerator: String,
    denominator: String,
    coefficient: String,
    scale: u32,
    mode: String,
}

/// The canonical decimal spelling of `value`.
fn int(value: impl Into<i128>) -> String {
    value.into().to_string()
}

/// The canonical decimal spelling of an observed integer.
fn text_of(value: &Integer) -> String {
    kernel::integer_text(value)
}

/// The normalized coefficient and scale of `coefficient × 10^-scale`, the
/// coefficient spelled canonically.
fn normalized_text(coefficient: &str, scale: u32) -> (String, u32) {
    let decimal = kernel::decimal(kernel::parse_integer(coefficient), scale);
    let normalized = decimal.normalized();
    (text_of(normalized.coefficient()), normalized.scale())
}

fn normalized(coefficient: impl Into<i128>, scale: u32) -> (String, u32) {
    normalized_text(&int(coefficient), scale)
}

#[derive(Debug)]
struct SourceCase {
    declarations: String,
    expected: Expected,
    arguments: Vec<Value>,
    /// Magnitudes bound to a checked quantity parameter's unit identity.
    quantity_parameter_arguments: Vec<(usize, Rational)>,
    /// The value limits the source call runs under.
    limits: ValueLimits,
    check_mode: CheckMode,
}

/// A whole source unit, checked in `Linked` mode with no budget.
fn program(declarations: String, expected: Expected) -> SourceCase {
    SourceCase {
        declarations,
        expected,
        arguments: Vec::new(),
        quantity_parameter_arguments: Vec::new(),
        limits: UNLIMITED,
        check_mode: CheckMode::Linked,
    }
}

/// `case` checked in `Kernel` mode, so that evaluation decides the outcome the
/// checker would otherwise require a proof about.
fn kernel(mut case: SourceCase) -> SourceCase {
    case.check_mode = CheckMode::Kernel;
    case
}

fn function(result: &str, body: &str, expected: Expected) -> SourceCase {
    program(
        format!("function f using v(): {result} pure {{ {body} }}"),
        expected,
    )
}

fn limited_function(
    result: &str,
    body: &str,
    limits: ValueLimits,
    expected: Expected,
) -> SourceCase {
    limited_function_with(result, "", body, Vec::new(), limits, expected)
}

fn limited_function_with(
    result: &str,
    params: &str,
    body: &str,
    arguments: Vec<Value>,
    limits: ValueLimits,
    expected: Expected,
) -> SourceCase {
    SourceCase {
        declarations: format!("function f using v({params}): {result} pure {{ {body} }}"),
        expected,
        arguments,
        quantity_parameter_arguments: Vec::new(),
        limits,
        check_mode: CheckMode::Linked,
    }
}

fn quoted(text: &str) -> Vec<&str> {
    text.split('`').skip(1).step_by(2).collect()
}

/// The authored `(coefficient, scale)` pairs, each coefficient spelled
/// canonically.
fn pairs(text: &str) -> Vec<(String, u32)> {
    text.match_indices('(')
        .filter_map(|(start, _)| {
            let tail = text.get(start + 1..)?;
            let (pair, _) = tail.split_once(')')?;
            let (coefficient, scale) = pair.split_once(',')?;
            Some((
                coefficient.trim().parse::<i128>().ok()?.to_string(),
                scale.trim().parse().ok()?,
            ))
        })
        .collect()
}

fn decimal(pair: &(String, u32)) -> String {
    format!("decimal({}, {})", pair.0, pair.1)
}

/// An authored integer field, spelled canonically.
fn authored_int(text: &str, what: &str) -> String {
    text.parse::<i128>()
        .unwrap_or_else(|_| panic!("authored {what}"))
        .to_string()
}

fn decimal_expected(text: &str) -> Expected {
    let (coefficient, scale) = pairs(text)
        .into_iter()
        .next()
        .expect("authored decimal result");
    let losses = if text.contains("exact_numerator:") {
        let field = |name| {
            text.split_once(name)
                .expect("authored loss field")
                .1
                .split([',', '}'])
                .next()
                .expect("field value")
                .trim()
        };
        vec![DecimalLoss {
            numerator: authored_int(field("exact_numerator:"), "numerator"),
            denominator: authored_int(field("exact_denominator:"), "denominator"),
            coefficient: authored_int(field("rounded_coefficient:"), "rounded coefficient"),
            scale: field("rounded_scale:")
                .parse()
                .expect("authored rounded scale"),
            mode: field("mode:").to_owned(),
        }]
    } else {
        Vec::new()
    };
    Expected::Decimal {
        value: normalized_text(&coefficient, scale),
        losses,
    }
}

fn refusal_expected(text: &str) -> Expected {
    let field = |name: &str| {
        text.split_once(name).map(|(_, tail)| {
            tail.split([',', '}', '`'])
                .next()
                .expect("field")
                .trim()
                .to_owned()
        })
    };
    Expected::Refused {
        code: field("code:").expect("authored refusal code"),
        cause: field("cause:"),
    }
}

/// The authored refusal, comparing the cause only where the cell names one.
fn authored_refusal(text: &str) -> Expected {
    match refusal_expected(text) {
        Expected::Refused { code, cause: None } => Expected::RefusedCode(code),
        refusal => refusal,
    }
}

/// The strict `exact` refusal with the would-be flags the row states.
fn ieee_not_exact(flags: &[&str]) -> Expected {
    Expected::IeeeRefused {
        code: "ieee_not_exact".to_owned(),
        cause: Some("rounding-required".to_owned()),
        flags: flags.iter().map(|flag| (*flag).to_owned()).collect(),
    }
}

/// An authored IEEE refusal with the flags the cell lists as `flags`.
fn ieee_refusal_expected(text: &str) -> Expected {
    let Expected::Refused { code, cause } = refusal_expected(text) else {
        panic!("an authored refusal: {text}");
    };
    let mut flags: Vec<String> = text
        .split_once("(`flags` `")
        .expect("authored would-be flags")
        .1
        .split('`')
        .next()
        .expect("flag list")
        .split(',')
        .map(|flag| flag.trim().to_owned())
        .collect();
    flags.sort();
    Expected::IeeeRefused { code, cause, flags }
}

fn hexes(text: &str) -> Vec<u64> {
    text.match_indices("0x")
        .map(|(start, _)| {
            let digits: String = text[start + 2..]
                .chars()
                .take_while(char::is_ascii_hexdigit)
                .collect();
            u64::from_str_radix(&digits, 16).expect("authored IEEE bits")
        })
        .collect()
}

fn float_expected(text: &str) -> Expected {
    let mut flags: Vec<String> = [
        "invalid",
        "divide_by_zero",
        "overflow",
        "underflow",
        "inexact",
    ]
    .into_iter()
    .filter(|flag| {
        text.split(|c: char| !c.is_ascii_alphanumeric() && c != '_')
            .any(|word| word == *flag)
    })
    .map(str::to_owned)
    .collect();
    flags.sort();
    Expected::Float {
        bits: *hexes(text).first().expect("authored result bits"),
        flags,
    }
}

fn decimal_cases(vector: &QualificationVector) -> Option<Vec<SourceCase>> {
    let operands = pairs(vector.inputs);
    let result = match vector.id {
        "D01" => vec![SourceCase {
            declarations: format!(
                "function left using v(): Decimal[-1000,1000;0,2;exact] pure {{ {} }}\n\
                 function right using v(): Decimal[-1000,1000;0,2;exact] pure {{ {} }}\n\
                 function f using v(): Boolean pure {{ left() = right() }}",
                decimal(&operands[0]),
                decimal(&operands[1])
            ),
            expected: Expected::Boolean(vector.expected.starts_with("equal ")),
            arguments: Vec::new(),
            quantity_parameter_arguments: Vec::new(),
            limits: UNLIMITED,
            check_mode: CheckMode::Linked,
        }],
        "D02" | "D04" => {
            let (operator, result_type) = if vector.id == "D02" {
                ("+", "Decimal[-1000,1000;0,2;exact]")
            } else {
                ("/", "Decimal[-1000,1000;0,3;exact]")
            };
            vec![function(
                result_type,
                &format!(
                    "{} {operator} {}",
                    decimal(&operands[0]),
                    decimal(&operands[1])
                ),
                decimal_expected(vector.expected),
            )]
        }
        "D05" => {
            let (exact, rounded) = vector
                .expected
                .split_once("; `nearest-even`:")
                .expect("both modes");
            ["exact", "nearest-even"]
                .into_iter()
                .map(|mode| {
                    function(
                        &format!("Decimal[-1000,1000;0,2;{mode}]"),
                        &format!("{} / {}", decimal(&operands[0]), decimal(&operands[1])),
                        if mode == "exact" {
                            refusal_expected(exact)
                        } else {
                            decimal_expected(rounded)
                        },
                    )
                })
                .collect()
        }
        "D13" | "D18" => {
            let tokens = quoted(vector.inputs);
            let result_types = tokens
                .into_iter()
                .filter(|token| token.starts_with("Decimal["))
                .collect::<Vec<_>>();
            assert!(!result_types.is_empty(), "{} has result types", vector.id);

            let (operation, operator) = if vector.inputs.contains("multiply") {
                ("multiply", "*")
            } else if vector.inputs.contains("divide") {
                ("divide", "/")
            } else {
                panic!("{} has no recognized decimal operation", vector.id);
            };
            let operands_text = vector
                .inputs
                .split_once(operation)
                .expect("recognized operation phrase")
                .1
                .split_once(" into ")
                .expect("operation operands end before result type")
                .0;
            let operands = pairs(operands_text);
            assert_eq!(operands.len(), 2, "{} has exactly two operands", vector.id);
            let expression = format!(
                "{} {operator} {}",
                decimal(&operands[0]),
                decimal(&operands[1])
            );
            let refusal = || Expected::Refused {
                code: "ill_typed".to_owned(),
                cause: Some("type-mismatch".to_owned()),
            };
            result_types
                .into_iter()
                .map(|result_type| function(result_type, &expression, refusal()))
                .collect()
        }
        "D10" => quoted(vector.inputs)
            .into_iter()
            .map(|ty| SourceCase {
                declarations: format!(
                    "type P = {ty}; function f using v(): Boolean pure {{ true }}"
                ),
                expected: if ty == "Decimal[2,2;1,1;exact]"
                    || ty == "Decimal[0,9;0,4294967295;exact]"
                {
                    Expected::Admitted
                } else {
                    Expected::Refused {
                        code: "ill_typed".to_owned(),
                        cause: Some("type-mismatch".to_owned()),
                    }
                },
                arguments: Vec::new(),
                quantity_parameter_arguments: Vec::new(),
                limits: UNLIMITED,
                check_mode: CheckMode::Linked,
            })
            .collect(),
        "D26" | "D27" => {
            // These rows explicitly supply source-admitted counterparts to
            // evaluator-boundary operands in D13 and D18.
            let expression = quoted(vector.inputs)[0];
            let first_result = if vector.id == "D26" {
                vector
                    .expected
                    .split_once(";")
                    .expect("result before accounting variants")
                    .0
            } else {
                vector
                    .expected
                    .split_once("result ")
                    .expect("rounded result")
                    .1
            };
            if vector.id == "D27" {
                // D27: the rounded `(2,1)` keeps its exact ratio `6/35`.
                assert!(first_result.contains("exact ratio `6/35`"));
                let Expected::Decimal { value, .. } = decimal_expected(first_result) else {
                    panic!("D27 has a decimal result");
                };
                return Some(vec![function(
                    "Decimal[-1000,1000;0,1;nearest-even]",
                    expression,
                    Expected::Decimal {
                        value,
                        losses: vec![DecimalLoss {
                            numerator: int(6_i64),
                            denominator: int(35_i64),
                            coefficient: int(2_i64),
                            scale: 1,
                            mode: "nearest-even".to_owned(),
                        }],
                    },
                )]);
            }
            ["Decimal[-9,9;0,0;toward-zero]", "Decimal[-9,9;0,0;exact]"]
                .into_iter()
                .map(|ty| function(ty, expression, decimal_expected(first_result)))
                .collect()
        }
        "D28" => {
            let tokens = quoted(vector.inputs);
            assert_eq!(tokens.len(), 5);
            let refusal = || Expected::Refused {
                code: "ill_typed".to_owned(),
                cause: Some("type-mismatch".to_owned()),
            };
            vec![
                function(tokens[0], tokens[1], refusal()),
                function(tokens[2], tokens[3], refusal()),
                function(
                    tokens[0],
                    tokens[4],
                    decimal_expected(
                        self::vector("D26")
                            .expected
                            .split_once(';')
                            .expect("D26 result before accounting variants")
                            .0,
                    ),
                ),
            ]
        }
        _ => return None,
    };
    Some(result)
}

/// The plain spelling of `(coefficient, scale)`, as D11's outcome writes the
/// values it refuses.
fn decimal_text(operand: &(String, u32)) -> String {
    let mut digits = operand.0.clone();
    let negative = digits.starts_with('-');
    if negative {
        digits.remove(0);
    }
    let scale = operand.1 as usize;
    if scale > 0 {
        while digits.len() <= scale {
            digits.insert(0, '0');
        }
        digits.insert(digits.len() - scale, '.');
        while digits.ends_with('0') {
            digits.pop();
        }
        if digits.ends_with('.') {
            digits.pop();
        }
    }
    format!("{}{digits}", if negative { "-" } else { "" })
}

/// The backtick-quoted `Decimal[..]` types of an authored cell, in order.
fn decimal_types(text: &str) -> Vec<&str> {
    quoted(text)
        .into_iter()
        .filter(|token| token.starts_with("Decimal["))
        .collect()
}

/// Decimal rounding, domain admission and syntax rows.
fn decimal_admission_cases(vector: &QualificationVector) -> Option<Vec<SourceCase>> {
    let operands = pairs(vector.inputs);
    let converted = |value: String, value_type: &str, target: String, expected: Expected| {
        program(
            format!(
                "function p using v(): {value_type} pure {{ {value} }}\n\
                 function f using v(): {target} pure {{ convert<{target}>(p()) }}"
            ),
            expected,
        )
    };
    Some(match vector.id {
        "D03" => {
            let field = |name: &str| {
                vector
                    .expected
                    .split_once(name)
                    .expect("authored loss field")
                    .1
                    .split(',')
                    .next()
                    .expect("field value")
                    .trim()
            };
            let numerators: Vec<String> = field("exact_numerator:")
                .split('|')
                .map(|numerator| authored_int(numerator, "numerator"))
                .collect();
            let denominator = authored_int(field("exact_denominator:"), "denominator");
            assert_eq!((operands.len(), numerators.len()), (2, 2));
            let mut cases = Vec::new();
            for row in vector.expected.split(';') {
                let tokens = quoted(row);
                let Some(mode) = tokens
                    .first()
                    .filter(|name| **name == "exact" || DIRECTIONS.contains(name))
                else {
                    continue;
                };
                for (index, operand) in operands.iter().enumerate() {
                    let expected = if *mode == "exact" {
                        refusal_expected(row)
                    } else {
                        let coefficient = authored_int(
                            tokens[1]
                                .split(',')
                                .nth(index)
                                .expect("tabled coefficient")
                                .trim(),
                            "coefficient",
                        );
                        Expected::Decimal {
                            value: normalized_text(&coefficient, 0),
                            losses: vec![DecimalLoss {
                                numerator: numerators[index].clone(),
                                denominator: denominator.clone(),
                                coefficient,
                                scale: 0,
                                mode: (*mode).to_owned(),
                            }],
                        }
                    };
                    cases.push(converted(
                        decimal(operand),
                        "Decimal[-100,100;1,1;exact]",
                        format!("Decimal[-100,100;0,0;{mode}]"),
                        expected,
                    ));
                }
            }
            // `exact` and the five directions, over both operands.
            assert_eq!(cases.len(), 12);
            cases
        }
        "D06" => {
            // D15 names the operands and the result type of a zero divisor.
            let zero = self::vector("D15");
            let operands = pairs(zero.inputs);
            assert!(vector.expected.starts_with("undefined"));
            vec![kernel(function(
                decimal_types(zero.inputs)[0],
                &format!("{} / {}", decimal(&operands[0]), decimal(&operands[1])),
                Expected::Undefined,
            ))]
        }
        "D07" => {
            let tokens = quoted(vector.inputs);
            let (mode, domain) = (tokens[1], tokens[2].trim_matches(['[', ']']));
            vec![converted(
                decimal(&operands[0]),
                "Decimal[-100,100;1,1;exact]",
                format!("Decimal[{domain};0,0;{mode}]"),
                refusal_expected(vector.expected),
            )]
        }
        "D08" => {
            let tokens = quoted(vector.inputs);
            let domain = tokens[4].trim_matches(['[', ']']);
            tokens[..4]
                .iter()
                .enumerate()
                .map(|(index, coefficient)| {
                    // The first two coefficients are the endpoints.
                    let expected = if index < 2 {
                        Expected::Decimal {
                            value: normalized_text(&authored_int(coefficient, "coefficient"), 0),
                            losses: Vec::new(),
                        }
                    } else {
                        refusal_expected(vector.expected)
                    };
                    kernel(converted(
                        format!("decimal({coefficient}, 0)"),
                        "Decimal[-9,9;0,0;exact]",
                        format!("Decimal[{domain};0,0;exact]"),
                        expected,
                    ))
                })
                .collect()
        }
        "D11" => {
            let types = decimal_types(vector.inputs);
            // One group of operands ends at each quoted type; the types
            // themselves contain `;`.
            let groups: Vec<Vec<(String, u32)>> =
                vector.inputs.split_terminator("]`").map(pairs).collect();
            assert_eq!((types.len(), groups.len()), (3, 3));
            let mut cases = Vec::new();
            let mut refused = 0;
            for (group, ty) in groups.iter().zip(types) {
                for operand in group {
                    let says_refuses = vector
                        .expected
                        .contains(&format!("`{}` refuses", decimal_text(operand)));
                    let expected = if says_refuses {
                        refused += 1;
                        Expected::RefusedAny
                    } else {
                        Expected::Decimal {
                            value: normalized_text(&operand.0, operand.1),
                            losses: Vec::new(),
                        }
                    };
                    cases.push(function(ty, &decimal(operand), expected));
                }
            }
            assert_eq!((cases.len(), refused), (7, 2));
            cases
        }
        "D12" => {
            let types = decimal_types(vector.inputs);
            let (first, _) = vector.expected.split_once(';').expect("two outcomes");
            let (coefficient, scale) = pairs(first).into_iter().next().expect("first result");
            let (numerator, denominator) = quoted(first)[1]
                .split_once('/')
                .expect("authored loss ratio");
            let quotient = format!("{} / {}", decimal(&operands[0]), decimal(&operands[1]));
            vec![
                function(
                    types[0],
                    &quotient,
                    Expected::Decimal {
                        value: normalized_text(&coefficient, scale),
                        losses: vec![DecimalLoss {
                            numerator: authored_int(numerator, "numerator"),
                            denominator: authored_int(denominator, "denominator"),
                            coefficient,
                            scale,
                            mode: "nearest-even".to_owned(),
                        }],
                    },
                ),
                // A refusal on the coefficient, with the code D07 gives for a
                // coefficient outside its domain.
                function(
                    types[1],
                    &quotient,
                    refusal_expected(self::vector("D07").expected),
                ),
            ]
        }
        "D29" => {
            assert!(vector
                .expected
                .starts_with("the first three are each a syntax refusal at parse"));
            assert!(vector.expected.contains("the `exact` forms are admitted"));
            let tokens = quoted(vector.inputs);
            assert_eq!(tokens[4], "; exact");
            let exact = |text: &str| text.replacen(']', "; exact]", 1);
            let programs = |declaration: &str, conversion: &str, quantity: &str| {
                [
                    format!("{declaration}\nfunction f using v(): Boolean pure {{ true }}"),
                    format!(
                        "function f using v({}): Decimal[0,100;2,2;exact] pure {{ {conversion} }}",
                        tokens[2]
                    ),
                    format!(
                        "dimension L;\nunit m : L = rational(1, 1);\ntype Q = {quantity};\n\
                         function f using v(): Boolean pure {{ true }}"
                    ),
                ]
            };
            let refused = programs(tokens[0], tokens[1], tokens[3]);
            let admitted = programs(&exact(tokens[0]), &exact(tokens[1]), &exact(tokens[3]));
            refused
                .into_iter()
                .map(|source| program(source, Expected::RefusedCode("invalid_syntax".to_owned())))
                .chain(
                    admitted
                        .into_iter()
                        .map(|source| program(source, Expected::Admitted)),
                )
                .collect()
        }
        _ => return None,
    })
}

/// Quantity conversion, arithmetic and carried-Decimal rows.
fn quantity_cases(vector: &QualificationVector) -> Option<Vec<SourceCase>> {
    // The units of TC-187's table that these rows name.
    const UNITS: &str = "dimension L;\n\
        unit m : L = rational(1, 1);\n\
        unit cm : L = rational(1, 100) * m;\n\
        unit inch : L = rational(127, 5000) * m;\n\
        dimension T;\n\
        unit s : T = rational(1, 1);\n\
        dimension Temp;\n\
        unit K : Temp = rational(1, 1);\n\
        unit degC : Temp = rational(1, 1) * K + rational(5463, 20);\n\
        unit degF : Temp = rational(5, 9) * K + rational(45967, 180);\n";
    let in_units = |result: &str, body: &str, expected: Expected| {
        program(
            format!("{UNITS}function f using v(): {result} pure {{ {body} }}"),
            expected,
        )
    };
    let tokens = quoted(vector.inputs);
    let ratio = |text: &str| -> (i64, i64) {
        let amount = text.split(' ').next().expect("authored amount");
        let (numerator, denominator) = amount.split_once('/').unwrap_or((amount, "1"));
        (
            numerator.parse().expect("authored numerator"),
            denominator.parse().expect("authored denominator"),
        )
    };
    let declared = |text: &str| {
        let (numerator, denominator) = ratio(text);
        quantity_expected(numerator, denominator, UnitDomain::Declared)
    };
    Some(match vector.id {
        "U01" => {
            let results = quoted(vector.expected);
            let conversion = format!("convert<Quantity<{}>>({})", tokens[1], tokens[0]);
            vec![
                in_units("Quantity<m>", &conversion, declared(results[0])),
                in_units(
                    "Quantity<m>",
                    &format!("{conversion} + {}", tokens[2]),
                    declared(results[1]),
                ),
            ]
        }
        "U03" => vec![in_units(
            "Boolean",
            &format!("{} + {} = {}", tokens[0], tokens[1], tokens[0]),
            authored_refusal(vector.expected),
        )],
        "U04" => {
            let result = quoted(vector.expected)[0];
            tokens[..2]
                .iter()
                .map(|quantity| {
                    in_units(
                        "Quantity<K>",
                        &format!("convert<Quantity<K>>({quantity})"),
                        declared(result),
                    )
                })
                .collect()
        }
        "U05" => ["degC", "degF"]
            .into_iter()
            .flat_map(|unit| {
                [
                    format!("1 {unit} + 1 {unit}"),
                    format!("1 {unit} - 1 {unit}"),
                    format!("2 {unit} * 2 {unit}"),
                    format!("2 {unit} / 2 {unit}"),
                    format!("2 {unit} ^ 2"),
                ]
            })
            .map(|body| {
                in_units(
                    "Boolean",
                    &format!("{body} = {body}"),
                    authored_refusal(vector.expected),
                )
            })
            .collect(),
        "U07" => {
            let Expected::Decimal { value, losses } = decimal_expected(
                vector
                    .expected
                    .split_once("`nearest-even`:")
                    .expect("rounded row")
                    .1,
            ) else {
                panic!("U07: an authored decimal result");
            };
            assert_eq!(tokens[0], "1 in");
            // `in` is a reserved word of the source language.
            let case = |mode: &str, expected| {
                let target = format!("Quantity<m, Decimal[-100,100;2,2;{mode}]>");
                in_units(&target, &format!("convert<{target}>(1 inch)"), expected)
            };
            let rounded = kernel::built(kernel::rational(
                kernel::parse_integer(&value.0),
                Integer::from(10_i64.pow(value.1)),
            ));
            vec![
                case("exact", Expected::RefusedAny),
                case(
                    "nearest-even",
                    Expected::RoundedQuantity {
                        numerator: text_of(rounded.numerator()),
                        denominator: text_of(rounded.denominator()),
                        unit_domain: UnitDomain::Declared,
                        losses,
                    },
                ),
            ]
        }
        "U08" => {
            let target = format!(
                "Quantity<m, Decimal[{};0,0;exact]>",
                tokens[4].trim_matches(['[', ']'])
            );
            tokens[..4]
                .iter()
                .enumerate()
                .map(|(index, quantity)| {
                    // The first two magnitudes are the endpoints.
                    let expected = if index < 2 {
                        declared(quantity)
                    } else {
                        Expected::RefusedAny
                    };
                    in_units(&target, &format!("convert<{target}>({quantity})"), expected)
                })
                .collect()
        }
        "U09b" => {
            assert!(vector.expected.starts_with(
                "conversion succeeds exactly while source and target unit identities"
            ));
            let units = format!("{UNITS}unit m_distinct : L = rational(1, 1) * m;\n");
            vec![
                program(
                    format!(
                        "{units}function f using v(): Quantity<m> pure \
                         {{ convert<Quantity<m>>(1 m_distinct) }}"
                    ),
                    declared("1 m"),
                ),
                // The two units remain distinct types.
                program(
                    format!(
                        "{units}function g using v(d: Quantity<m>): Boolean pure {{ true }}\n\
                         function f using v(): Boolean pure {{ g(1 m_distinct) }}"
                    ),
                    Expected::RefusedCode("ill_typed".to_owned()),
                ),
            ]
        }
        "U12" => {
            assert!(vector.inputs.starts_with("Multiply `2 m * 3 s`"));
            let results = quoted(vector.expected);
            [
                ("m*s", "2 m * 3 s"),
                ("m*s^-1", "6 m / 2 s"),
                ("m^2", "2 m ^ 2"),
                ("m*m^-1", "5 m / 5 m"),
            ]
            .into_iter()
            .zip(results)
            .map(|((unit, body), result)| {
                let (numerator, denominator) = ratio(result);
                in_units(
                    &format!("Quantity<{unit}>"),
                    body,
                    quantity_expected(numerator, denominator, UnitDomain::Compound),
                )
            })
            .collect()
        }
        _ => return None,
    })
}

fn decimal_accounting_cases(vector: &QualificationVector) -> Option<Vec<SourceCase>> {
    let exact = |n: i64, scale| Value::Decimal(kernel::decimal(Integer::from(n), scale));
    let tuple = |integer_bits, decimal_digits, scale_expansion| ValueLimits {
        integer_bits,
        decimal_digits,
        scale_expansion,
        value_occurrences: 2,
        ..UNLIMITED
    };
    let div_source = |mode: &str| {
        limited_function(
            &format!("Decimal[-1000, 1000; 0, 2; {mode}]"),
            "decimal(1, 0) / decimal(3, 0)",
            tuple(8, 3, 2),
            Expected::Decimal {
                value: normalized(33_i64, 2),
                losses: vec![DecimalLoss {
                    numerator: int(1_i64),
                    denominator: int(3_i64),
                    coefficient: int(33_i64),
                    scale: 2,
                    mode: "nearest-even".to_owned(),
                }],
            },
        )
    };
    Some(match vector.id {
        "D09" => {
            vec![div_source("nearest-even")]
        }
        "D14" => vec![limited_function_with(
            "Decimal[-1000, 1000; 0, 2; exact]",
            "",
            "decimal(1, 0) / decimal(3, 0)",
            vec![],
            tuple(8, 3, 2),
            Expected::Refused {
                code: "inexact_decimal".to_owned(),
                cause: Some("nonzero-discarded-digit".to_owned()),
            },
        )],
        "D15" => vec![{
            let mut case = limited_function_with(
                    "Decimal[-1000, 1000; 0, 2; nearest-even]",
                    "a: Decimal[-1000, 1000; 0, 2; nearest-even], b: Decimal[-1000, 1000; 0, 2; nearest-even]",
                    "a / b",
                    vec![exact(1, 0), exact(0, 3)],
                    tuple(8, 3, 2),
                    Expected::Undefined);
            case.check_mode = CheckMode::Kernel;
            case
        }],
        "D16" => vec![limited_function_with(
            "Decimal[-2, 2; 0, 0; nearest-away]",
            "x: Decimal[-100, 100; 0, 1; exact]",
            "convert<Decimal[-2, 2; 0, 0; nearest-away]>(x)",
            vec![exact(25, 1)],
            ValueLimits {
                integer_bits: 5,
                decimal_digits: 2,
                value_occurrences: 1,
                ..UNLIMITED
            },
            Expected::Refused {
                code: "decimal_out_of_domain".to_owned(),
                cause: Some("outside-domain".to_owned()),
            },
        )],
        "D17" => vec![limited_function_with(
            "Decimal[-1000, 1000; 0, 2; exact]",
            "",
            "decimal(100, 2) / decimal(1, 0)",
            vec![],
            tuple(7, 3, 1),
            Expected::Decimal {
                value: normalized(1_i64, 0),
                losses: Vec::new(),
            },
        )],
        "D20" | "D21" => {
            let (left, right, full_bits, low_bits, full_scale, expected_low): (
                (i64, u32),
                (i64, u32),
                u64,
                u64,
                u64,
                u64,
            ) = if vector.id == "D20" {
                ((15, 1), (2, 0), 4, 3, 1, 4)
            } else {
                ((100, 2), (2, 0), 7, 6, 2, 7)
            };
            let operands = || vec![exact(left.0, left.1), exact(right.0, right.1)];
            let source_scale = if vector.id == "D20" { 1 } else { 2 };
            let mut cases = vec![limited_function_with(
                "Boolean",
                &format!(
                    "a: Decimal[0, 100; 0, {source_scale}; exact], b: Decimal[0, 100; 0, {source_scale}; exact]"
                ),
                "a < b",
                operands(),
                tuple(
                    full_bits,
                    if vector.id == "D20" { 2 } else { 3 },
                    full_scale),
                Expected::Boolean(true))];
            cases.push(limited_function_with(
                "Boolean",
                &format!(
                    "a: Decimal[0, 100; 0, {source_scale}; exact], b: Decimal[0, 100; 0, {source_scale}; exact]"
                ),
                "a < b",
                operands(),
                tuple(low_bits, if vector.id == "D20" { 2 } else { 3 }, full_scale),
                Expected::ArgumentStopped {
                    limit_kind: LimitKind::IntegerBits,
                    bound: low_bits,
                    needed: Needed::Exact(expected_low),
                }));
            // D21 alone has a digit bound below its operand's digits; the digits
            // are measured by the comparison, not by argument admission.
            if vector.id == "D21" {
                cases.push(limited_function_with(
                    "Boolean",
                    "a: Decimal[0, 100; 0, 2; exact], b: Decimal[0, 100; 0, 2; exact]",
                    "a < b",
                    operands(),
                    tuple(full_bits, 2, full_scale),
                    Expected::Stopped {
                        limit_kind: LimitKind::DecimalDigits,
                        bound: 2,
                        needed: Needed::Exact(3),
                    },
                ));
            }
            cases.push(limited_function_with(
                "Boolean",
                &format!(
                    "a: Decimal[0, 100; 0, {source_scale}; exact], b: Decimal[0, 100; 0, {source_scale}; exact]"
                ),
                "a < b",
                operands(),
                tuple(full_bits, if vector.id == "D20" { 2 } else { 3 }, full_scale - 1),
                Expected::Stopped {
                    limit_kind: LimitKind::ScaleExpansion,
                    bound: full_scale - 1,
                    needed: Needed::Exact(full_scale),
                },
            ));
            cases
        }
        "D22" => {
            let result = "Decimal[0, 1; 0, 1000; exact]";
            let params = "a: Decimal[0, 1; 0, 1000; exact], b: Decimal[0, 1; 0, 1000; exact]";
            let operands = || vec![exact(1, 0), exact(1, 0)];
            let mut cases = vec![limited_function_with(
                result,
                params,
                "a * b",
                operands(),
                tuple(3322, 1001, 1000),
                Expected::Decimal {
                    value: normalized(1_i64, 0),
                    losses: Vec::new(),
                },
            )];
            cases.push(limited_function_with(
                result,
                params,
                "a * b",
                operands(),
                tuple(3321, 1001, 1000),
                Expected::Stopped {
                    limit_kind: LimitKind::IntegerBits,
                    bound: 3321,
                    needed: Needed::Exact(3322),
                },
            ));
            cases.push(limited_function_with(
                result,
                params,
                "a * b",
                operands(),
                tuple(3322, 1001, 999),
                Expected::Stopped {
                    limit_kind: LimitKind::ScaleExpansion,
                    bound: 999,
                    needed: Needed::Exact(1000),
                },
            ));
            cases
        }
        "D23" => vec![limited_function_with(
            "Decimal[0, 1; 0, 4294967295; exact]",
            "a: Decimal[0, 1; 0, 4294967295; exact], b: Decimal[0, 1; 0, 4294967295; exact]",
            "a * b",
            vec![exact(1, 0), exact(1, 0)],
            ValueLimits {
                integer_bits: u64::MAX,
                decimal_digits: 64,
                scale_expansion: 4_294_967_295,
                value_occurrences: 2,
                ..UNLIMITED
            },
            Expected::Stopped {
                limit_kind: LimitKind::DecimalDigits,
                bound: 64,
                needed: Needed::Exact(4_294_967_296),
            },
        )],
        _ => return None,
    })
}

fn unicode_scalars(text: &str) -> Vec<char> {
    text.match_indices("U+")
        .map(|(start, _)| {
            let digits: String = text[start + 2..]
                .chars()
                .take_while(char::is_ascii_hexdigit)
                .collect();
            char::from_u32(u32::from_str_radix(&digits, 16).expect("authored code point"))
                .expect("Unicode scalar")
        })
        .collect()
}

fn text_comparison(
    profile: &str,
    left: &str,
    right: &str,
    operator: &str,
    expected: bool,
) -> SourceCase {
    SourceCase {
        declarations: format!(
            "function left using v(): Text[0,8;{profile}] pure {{ Text({left}) }}\n\
             function right using v(): Text[0,8;{profile}] pure {{ Text({right}) }}\n\
             function f using v(): Boolean pure {{ left() {operator} right() }}"
        ),
        expected: Expected::Boolean(expected),
        arguments: Vec::new(),
        quantity_parameter_arguments: Vec::new(),
        limits: UNLIMITED,
        check_mode: CheckMode::Linked,
    }
}

fn text_cases(vector: &QualificationVector) -> Option<Vec<SourceCase>> {
    let quote = |text: &str| serde_json::to_string(text).expect("source string spelling");
    let cases = match vector.id {
        "T01" | "T02" => {
            let scalars = unicode_scalars(self::vector("T01").inputs);
            let left = quote(&scalars[0].to_string());
            let right = quote(&scalars[1..].iter().collect::<String>());
            if vector.id == "T01" {
                assert!(matches!(vector.expected, "equal" | "unequal"));
                vec![text_comparison(
                    "unicode-scalars",
                    &left,
                    &right,
                    "=",
                    vector.expected == "equal",
                )]
            } else {
                assert!(vector.expected.starts_with("equal under each profile;"));
                let profiles = quoted(vector.inputs);
                assert_eq!(profiles, ["nfc", "nfd"]);
                // The retained sequences, in profile order: one scalar under
                // `nfc`, then the decomposed pair under `nfd`.
                let retained = unicode_scalars(vector.expected);
                assert_eq!(retained.len(), 3);
                let (composed, decomposed) = retained.split_at(1);
                let mut cases = Vec::new();
                for (profile, sequence) in profiles.into_iter().zip([composed, decomposed]) {
                    cases.push(text_comparison(profile, &left, &right, "=", true));
                    for literal in [&left, &right] {
                        cases.push(function(
                            &format!("Text[0,8;{profile}]"),
                            &format!("Text({literal})"),
                            Expected::Text(sequence.iter().collect()),
                        ));
                    }
                }
                cases
            }
        }
        "T03" => {
            let inputs = quoted(vector.inputs);
            let left = quote(&unicode_scalars(vector.inputs)[0].to_string());
            let right = quote(inputs[0]);
            assert!(vector
                .expected
                .starts_with("equal under compatibility profiles; unequal under `nfc`"));
            inputs[1..]
                .iter()
                .map(|profile| text_comparison(profile, &left, &right, "=", *profile != "nfc"))
                .collect()
        }
        "T05b" => vec![SourceCase {
            declarations: "type P = Text;".to_owned(),
            expected: refusal_expected(vector.expected),
            arguments: Vec::new(),
            quantity_parameter_arguments: Vec::new(),
            limits: UNLIMITED,
            check_mode: CheckMode::Linked,
        }],
        "T06b" => {
            let inputs = quoted(vector.inputs);
            assert!(vector.expected.contains("compare equal"));
            vec![text_comparison(
                "binary-utf8",
                inputs[0],
                inputs[1],
                "=",
                true,
            )]
        }
        "T12" => {
            let inputs = quoted(vector.inputs);
            let bytes = |text: &str| {
                let bytes: Vec<u8> = text
                    .split_whitespace()
                    .map(|byte| u8::from_str_radix(byte, 16).expect("authored byte"))
                    .collect();
                quote(std::str::from_utf8(&bytes).expect("authored UTF-8"))
            };
            assert!(vector.expected.starts_with("`a < b`;"));
            assert!(vector.expected.contains("less than"));
            vec![
                text_comparison(
                    "unicode-scalars",
                    &quote(inputs[0]),
                    &quote(inputs[1]),
                    "<",
                    true,
                ),
                text_comparison(
                    "binary-utf8",
                    &bytes(inputs[2]),
                    &bytes(inputs[3]),
                    "<",
                    true,
                ),
            ]
        }
        _ => return None,
    };
    Some(cases)
}

fn text_accounting_cases(vector: &QualificationVector) -> Option<Vec<SourceCase>> {
    let limits = |bytes, scalars, normalized, occurrences| ValueLimits {
        text_input_bytes: bytes,
        text_scalars: scalars,
        normalized_scalars: normalized,
        value_occurrences: occurrences,
        ..UNLIMITED
    };
    let decomposed = "é";
    Some(match vector.id {
        "T11" => {
            let declarations = format!(
                "function left using v(): Text[0, 8; nfc] pure {{ Text(\"é\") }}\nfunction right using v(): Text[0, 8; nfc] pure {{ Text(\"{decomposed}\") }}\nfunction f using v(): Boolean pure {{ left() = right() }}"
            );
            let mut complete = limited_function(
                "Boolean",
                "true",
                limits(5, 3, 2, 2),
                Expected::Boolean(true));
            complete.declarations = declarations;
            vec![complete]
        }
        "T14" => {
            let mut cases = Vec::new();
            for profile in ["unicode-scalars", "binary-utf8"] {
                let body = format!(
                    "function left using v(): Text[0, 8; {profile}] pure {{ Text(\"é\") }}\nfunction right using v(): Text[0, 8; {profile}] pure {{ Text(\"{decomposed}\") }}\nfunction f using v(): Boolean pure {{ left() = right() }}"
                );
                let mut complete = function("Boolean", "true", Expected::Boolean(false));
                complete.declarations = body;
                complete.limits = limits(5, 3, 0, 2);
                cases.push(complete);
            }
            cases
        }
        "T15" => vec![
            SourceCase {
                declarations: "enum Status { READY, DONE }\nfunction f using v(): Boolean pure { Status::READY < Status::DONE }".to_owned(),
                expected: Expected::Refused {
                    code: "ill_typed".to_owned(),
                    cause: Some("operator-ineligible".to_owned()),
                },
                arguments: Vec::new(),
                quantity_parameter_arguments: Vec::new(),
                limits: limits(0, 0, 0, 0),
                check_mode: CheckMode::Linked,
            },
            SourceCase {
                declarations: "enum A { READY }\nenum B { READY }\nfunction f using v(): Boolean pure { A::READY = B::READY }".to_owned(),
                expected: Expected::Refused {
                    code: "ill_typed".to_owned(),
                    cause: Some("type-mismatch".to_owned()),
                },
                arguments: Vec::new(),
                quantity_parameter_arguments: Vec::new(),
                limits: limits(0, 0, 0, 0),
                check_mode: CheckMode::Linked,
            },
        ],
        _ => return None,
    })
}

const DIRECTIONS: [&str; 5] = [
    "nearest-even",
    "toward-zero",
    "toward-positive",
    "toward-negative",
    "nearest-away",
];

/// The (direction, result bits) pairs of an authored rounding table written as
/// `direction/direction: bits; ...`.
fn direction_rows(expected: &str) -> Vec<(&str, u64)> {
    expected
        .split(';')
        .filter_map(|row| {
            let (names, tail) = row.split_once(':')?;
            let bits = *hexes(tail).first()?;
            Some(names.split('/').map(move |name| (name.trim(), bits)))
        })
        .flatten()
        .filter(|(name, _)| DIRECTIONS.contains(name))
        .collect()
}

/// Binary32 rows whose outcome is a type refusal, a strict-mode refusal, or one
/// result under every rounding direction and strict `exact`.
fn float_exceptional_cases(vector: &QualificationVector) -> Option<Vec<SourceCase>> {
    let operands = hexes(vector.inputs);
    let bits32 = |bits: u64| format!("float32(bits: {bits:#010x})");
    let add = |left, right| format!("{} + {}", bits32(left), bits32(right));
    let modes = || DIRECTIONS.into_iter().chain(["exact"]);
    let float =
        |mode: &str, body: &str, expected| function(&format!("Float32[{mode}]"), body, expected);
    Some(match vector.id {
        "F02" => {
            let [first, second] = operands[..] else {
                panic!("two quiet NaNs: {operands:?}");
            };
            let call = |name: &str, left, right, holds| {
                function(
                    "Boolean",
                    &format!(
                        "filament::value::ieee::{name}({}, {})",
                        bits32(left),
                        bits32(right)
                    ),
                    Expected::Boolean(holds),
                )
            };
            [first, second]
                .into_iter()
                .flat_map(|nan| {
                    [
                        call("numericEqual", nan, nan, false),
                        call("bitIdentical", nan, nan, true),
                    ]
                })
                .chain([
                    call("totalOrder", first, second, true),
                    call("totalOrder", second, first, false),
                ])
                .collect()
        }
        "F32" => {
            let results = hexes(vector.expected);
            assert_eq!((operands.len(), results.len()), (7, 7));
            ["nearest-even", "toward-zero", "exact"]
                .into_iter()
                .flat_map(|mode| {
                    operands.iter().zip(&results).enumerate().flat_map(
                        move |(index, (operand, negated))| {
                            // The first six patterns are binary32, the last binary64.
                            let (ty, value) = if index < 6 {
                                let bits = u32::try_from(*operand).expect("a binary32 pattern");
                                (format!("Float32[{mode}]"), IeeeValue::binary32(bits))
                            } else {
                                (format!("Float64[{mode}]"), IeeeValue::binary64(*operand))
                            };
                            [("-a", *negated), ("-(-a)", *operand)].map(|(body, bits)| {
                                limited_function_with(
                                    &ty,
                                    &format!("a: {ty}"),
                                    body,
                                    vec![Value::Float(value)],
                                    UNLIMITED,
                                    Expected::Float {
                                        bits,
                                        flags: Vec::new(),
                                    },
                                )
                            })
                        },
                    )
                })
                .collect()
        }
        "F06" => {
            assert!(vector.expected.starts_with("ill-typed"));
            vec![function(
                "Boolean",
                &format!(
                    "{} = float64(bits: {:#018x})",
                    bits32(operands[0]),
                    operands[1]
                ),
                Expected::RefusedCode("ill_typed".to_owned()),
            )]
        }
        "F09" => {
            // The first operation is F07's, the second the authored exact sum.
            let first = hexes(self::vector("F07").inputs);
            let (refused, admitted) = vector
                .expected
                .split_once("second")
                .expect("both operations");
            vec![
                float(
                    "exact",
                    &add(first[0], first[1]),
                    ieee_refusal_expected(refused),
                ),
                float(
                    "exact",
                    &add(operands[0], operands[1]),
                    float_expected(admitted),
                ),
            ]
        }
        "F12" => [
            format!("{} * {}", bits32(operands[0]), bits32(operands[1])),
            format!("filament::value::ieee::sqrt({})", bits32(operands[2])),
        ]
        .iter()
        .flat_map(|body| {
            modes().map(move |mode| float(mode, body, float_expected(vector.expected)))
        })
        .collect(),
        "F13" => {
            let results = hexes(vector.expected);
            assert_eq!(results.len(), 4);
            let Expected::Float { flags, .. } = float_expected(vector.expected) else {
                panic!("F13: an authored float result");
            };
            // The authored order: +1/+0, -1/+0, +1/-0, -1/-0.
            [
                (0x3f80_0000, 0),
                (0xbf80_0000, 0),
                (0x3f80_0000, 0x8000_0000),
                (0xbf80_0000, 0x8000_0000),
            ]
            .into_iter()
            .zip(results)
            .flat_map(|((numerator, zero), bits)| {
                let body = format!("{} / {}", bits32(numerator), bits32(zero));
                let flags = flags.clone();
                modes().map(move |mode| {
                    let flags = flags.clone();
                    float(mode, &body, Expected::Float { bits, flags })
                })
            })
            .collect()
        }
        "F14" => {
            let (rounded, refused) = vector.expected.split_once(';').expect("two outcomes");
            let body = add(operands[0], operands[1]);
            vec![
                float("nearest-even", &body, float_expected(rounded)),
                float("exact", &body, ieee_refusal_expected(refused)),
            ]
        }
        _ => return None,
    })
}

fn float_cases(vector: &QualificationVector) -> Option<Vec<SourceCase>> {
    let operands = hexes(vector.inputs);
    let (width, expression, expected) = match vector.id {
        "F03" | "F04" => (
            32,
            format!(
                "float32(bits: {:#010x}) + float32(bits: {:#010x})",
                operands[0], operands[1]
            ),
            float_expected(vector.expected),
        ),
        "F07" | "F08" | "F10" => {
            let width = if vector.id == "F10" { 64 } else { 32 };
            let expression = format!(
                "float{width}(bits: {:#x}) + float{width}(bits: {:#x})",
                operands[0], operands[1]
            );
            let rows = direction_rows(vector.expected);
            assert_eq!(rows.len(), DIRECTIONS.len(), "{}: {rows:?}", vector.id);
            return Some(
                rows.into_iter()
                    .map(|(mode, bits)| {
                        let Expected::Float { flags, .. } = float_expected(vector.expected) else {
                            panic!("{}: an authored float result", vector.id);
                        };
                        function(
                            &format!("Float{width}[{mode}]"),
                            &expression,
                            Expected::Float { bits, flags },
                        )
                    })
                    .collect(),
            );
        }
        "F11" => (
            32,
            format!(
                "filament::value::ieee::fma(float32(bits: {:#x}), float32(bits: {:#x}), float32(bits: {:#x}))",
                operands[0], operands[1], operands[2]
            ),
            float_expected(vector.expected),
        ),
        "F15" | "F16" => (
            32,
            format!(
                "float32(bits: {:#010x}) * float32(bits: {:#010x})",
                operands[0], operands[1]
            ),
            float_expected(vector.expected),
        ),
        _ => return None,
    };
    Some(vec![function(
        &format!("Float{width}[nearest-even]"),
        &expression,
        expected,
    )])
}

fn float_accounting_cases(vector: &QualificationVector) -> Option<Vec<SourceCase>> {
    let limits = |integer_bits, value_occurrences| ValueLimits {
        integer_bits,
        value_occurrences,
        ..UNLIMITED
    };
    Some(match vector.id {
        "F17" => {
            let mut cases = Vec::new();
            for (width, ty, qn_bits, one_bits) in [
                (
                    32_u64,
                    "Float32[nearest-even]",
                    0x7fc0_0001_u64,
                    0x3f80_0000_u64,
                ),
                (
                    64,
                    "Float64[nearest-even]",
                    0x7ff8_0000_0000_0001,
                    0x3ff0_0000_0000_0000,
                ),
            ] {
                let float = |bits: u64| {
                    if width == 32 {
                        Value::Float(IeeeValue::binary32(
                            u32::try_from(bits).expect("binary32 bits fit u32"),
                        ))
                    } else {
                        Value::Float(IeeeValue::binary64(bits))
                    }
                };
                let operands = || vec![float(qn_bits), float(one_bits)];
                let params = format!("qn: {ty}, one: {ty}");
                for (body, expected) in [
                    ("qn = one", false),
                    ("filament::value::ieee::numericEqual(qn, one)", false),
                    ("qn != one", true),
                    ("one = one", true),
                ] {
                    cases.push(limited_function_with(
                        "Boolean",
                        &params,
                        body,
                        operands(),
                        limits(width, 2),
                        Expected::Boolean(expected),
                    ));
                    cases.push(limited_function_with(
                        "Boolean",
                        &params,
                        body,
                        operands(),
                        limits(width, 0),
                        Expected::ArgumentStopped {
                            limit_kind: LimitKind::ValueOccurrences,
                            bound: 0,
                            needed: Needed::Exact(1),
                        },
                    ));
                }
            }
            cases
        }
        "F18" => vec![limited_function(
            "Float32[nearest-even]",
            "float32(bits: 0x00000000) * float32(bits: 0x7f800000)",
            limits(32, 2),
            Expected::Float {
                bits: 0x7fc00000,
                flags: vec!["invalid".to_owned()],
            },
        )],
        "F19" => vec![limited_function(
            "Float32[nearest-even]",
            "filament::value::ieee::sqrt(float32(bits: 0x40000000))",
            limits(32, 1),
            Expected::Float {
                bits: 0x3fb504f3,
                flags: vec!["inexact".to_owned()],
            },
        )],
        "F21" => [
            (
                "float32(bits: 0x00000000) + float32(bits: 0x00000000)",
                0x00000000,
            ),
            (
                "float32(bits: 0x80000000) * float32(bits: 0x3f800000)",
                0x80000000,
            ),
        ]
        .into_iter()
        .flat_map(|(body, bits)| {
            [limited_function(
                "Float32[exact]",
                body,
                limits(32, 2),
                Expected::Float {
                    bits,
                    flags: Vec::new(),
                },
            )]
        })
        .collect(),
        "F22" => {
            let body = "float32(bits: 0x3f800000) + float32(bits: 0x33800000)";
            vec![limited_function(
                "Float32[exact]",
                body,
                limits(32, 2),
                ieee_not_exact(&["inexact"]),
            )]
        }
        "F30" => {
            let body = "filament::value::ieee::sqrt(float32(bits: 0x80000000))";
            vec![limited_function(
                "Float32[nearest-even]",
                body,
                limits(32, 1),
                Expected::Float {
                    bits: 0x80000000,
                    flags: Vec::new(),
                },
            )]
        }
        "F33" => {
            let body = "-float32(bits: 0x3f800000)";
            vec![
                limited_function(
                    "Float32[exact]",
                    body,
                    limits(32, 1),
                    Expected::Float {
                        bits: 0xbf800000,
                        flags: Vec::new(),
                    },
                ),
                limited_function(
                    "Float32[exact]",
                    body,
                    limits(32, 0),
                    Expected::Stopped {
                        limit_kind: LimitKind::ValueOccurrences,
                        bound: 0,
                        needed: Needed::Exact(1),
                    },
                ),
            ]
        }
        _ => return None,
    })
}

/// The canonical decimal spelling of `2^exponent`.
fn power_of_two_text(exponent: u32) -> String {
    let mut digits = vec![1_u8];
    for _ in 0..exponent {
        let mut carry = 0;
        for digit in &mut digits {
            let doubled = *digit * 2 + carry;
            *digit = doubled % 10;
            carry = doubled / 10;
        }
        if carry > 0 {
            digits.push(carry);
        }
    }
    digits
        .iter()
        .rev()
        .map(|digit| char::from(b'0' + digit))
        .collect()
}

fn float_extended_cases(vector: &QualificationVector) -> Option<Vec<SourceCase>> {
    let limits = |bits, occurrences| ValueLimits {
        integer_bits: bits,
        value_occurrences: occurrences,
        ..UNLIMITED
    };
    let float = |bits, flags: &[&str]| Expected::Float {
        bits,
        flags: flags.iter().map(|flag| (*flag).to_owned()).collect(),
    };
    Some(match vector.id {
        "F20" => [
            "filament::value::ieee::numericEqual(float32(bits: 0x3f800000), float64(bits: 0x3ff0000000000000))",
            "filament::value::ieee::totalOrder(float32(bits: 0x3f800000), float64(bits: 0x3ff0000000000000))",
            "filament::value::ieee::bitIdentical(float32(bits: 0x3f800000), float64(bits: 0x3ff0000000000000))",
            "float32(bits: 0x3f800000) + float64(bits: 0x3ff0000000000000)",
            "float32(bits: 0x3f800000) + 1",
            "convert<Decimal[0, 10; 0, 0; exact]>(float32(bits: 0x3f800000))",
            "convert<Int[0, 1]>(float32(bits: 0x3f800000))",
        ]
        .into_iter()
        .map(|body| SourceCase {
            declarations: format!("function f using v(): Boolean pure {{ {body} }}"),
            expected: Expected::Refused {
                code: "ill_typed".to_owned(),
                cause: Some("type-mismatch".to_owned()),
            },
            arguments: Vec::new(),
            quantity_parameter_arguments: Vec::new(),
            limits: limits(0, 0),
            check_mode: CheckMode::Linked,
        })
        .collect(),
        "F23" => [
            ("nearest-even", 0x7f800000, &["inexact", "overflow"][..]),
            ("toward-zero", 0x7f7fffff, &["inexact"][..]),
        ]
        .into_iter()
        .map(|(mode, bits, flags)| {
            function(
                &format!("Float32[{mode}]"),
                "float32(bits: 0x7f7fffff) + float32(bits: 0x73000000)",
                float(bits, flags),
            )
        })
        .chain(std::iter::once(function(
            "Float32[exact]",
            "float32(bits: 0x7f7fffff) + float32(bits: 0x73000000)",
                ieee_not_exact(&["inexact", "overflow"]),
        )))
        .collect(),
        "F24" => vec![
            limited_function(
                "Float64[nearest-even]",
                "convert<Float64[nearest-even]>(float32(bits: 0x3f800000))",
                limits(64, 1),
                float(0x3ff0000000000000, &[])),
            limited_function(
                "Float64[nearest-even]",
                "convert<Float64[nearest-even]>(float32(bits: 0x3f800000))",
                limits(32, 1),
                Expected::Stopped { limit_kind: LimitKind::IntegerBits, bound: 32, needed: Needed::Exact(64) }),
            limited_function(
                "Float32[nearest-even]",
                "convert<Float32[nearest-even]>(float64(bits: 0x3ff0000000000000))",
                limits(32, 1),
                Expected::Stopped { limit_kind: LimitKind::IntegerBits, bound: 32, needed: Needed::Exact(64) }),
            limited_function_with(
                "Float32[nearest-even]",
                "q: Rational[0, 1; 1, 3]",
                "convert<Float32[nearest-even]>(q)",
                vec![Value::Rational(kernel::built(kernel::rational(Integer::from(1_i64), Integer::from(3_i64))))],
                limits(32, 1),
                float(0x3eaaaaab, &["inexact"])),
            limited_function_with(
                "Float32[nearest-even]",
                "q: Rational[0, 1; 1, 3]",
                "convert<Float32[nearest-even]>(q)",
                vec![Value::Rational(kernel::built(kernel::rational(Integer::from(1_i64), Integer::from(3_i64))))],
                limits(2, 1),
                Expected::Stopped { limit_kind: LimitKind::IntegerBits, bound: 2, needed: Needed::Exact(32) }),
            limited_function(
                "Rational[0, 1; 1, 2]",
                "convert<Rational[0, 1; 1, 2]>(float32(bits: 0x3f000000))",
                limits(32, 1),
                Expected::Rational { numerator: int(1_i64), denominator: int(2_i64) }),
            limited_function(
                "Rational[0, 1; 1, 2]",
                "convert<Rational[0, 1; 1, 2]>(float32(bits: 0x7fc00000))",
                limits(32, 1),
                Expected::Undefined),
        ],
        "F25" => vec![
            limited_function("Float32[nearest-even]", "convert<Float32[nearest-even]>(float64(bits: 0x7ff0000000000001))", limits(64, 1), float(0x7fc00001, &["invalid"])),
            limited_function("Float32[nearest-even]", "convert<Float32[nearest-even]>(float64(bits: 0xfff8000000000003))", limits(64, 1), float(0xffc00003, &[])),
            limited_function("Float64[nearest-even]", "convert<Float64[nearest-even]>(float32(bits: 0x7fc00001))", limits(32, 1), float(0x7ff8000000000001, &[])),
            limited_function("Float32[nearest-even]", "convert<Float32[nearest-even]>(float64(bits: 0x7ff8000000400000))", limits(64, 1), Expected::Refused { code: "ieee_nan_payload_not_representable".to_owned(), cause: Some("payload-exceeds-target".to_owned()) }),
            limited_function("Float32[nearest-even]", "convert<Float32[nearest-even]>(float64(bits: 0x7ff0000000400000))", limits(64, 1), Expected::Refused { code: "ieee_nan_payload_not_representable".to_owned(), cause: Some("payload-exceeds-target".to_owned()) }),
        ],
        "F26" => {
            let mut cases = vec![
                limited_function("Float64[nearest-even]", "convert<Float64[nearest-even]>(float32(bits: 0x80000000))", limits(64, 1), float(0x8000000000000000, &[])),
            ];
            for mode in ["nearest-even", "toward-zero", "toward-positive", "toward-negative", "nearest-away", "exact"] {
                cases.push(function(&format!("Float32[{mode}]"), "float32(bits: 0x80000000) + float32(bits: 0x80000000)", float(0x80000000, &[])));
                let cancel = if mode == "toward-negative" { 0x80000000 } else { 0x00000000 };
                cases.push(function(&format!("Float32[{mode}]"), "float32(bits: 0x3f800000) + float32(bits: 0xbf800000)", float(cancel, &[])));
                cases.push(function(&format!("Float32[{mode}]"), "float32(bits: 0x80000000) - float32(bits: 0x00000000)", float(0x80000000, &[])));
                cases.push(function(&format!("Float32[{mode}]"), "float32(bits: 0x00000000) - float32(bits: 0x00000000)", float(cancel, &[])));
                cases.push(function(&format!("Float32[{mode}]"), "float32(bits: 0x3f800000) - float32(bits: 0x3f800000)", float(cancel, &[])));
            }
            cases
        }
        "F27" => {
            let denominator = power_of_two_text(1074);
            let target = format!("Rational[0, 1; 1, {denominator}]");
            vec![
                limited_function(&target, &format!("convert<{target}>(float64(bits: 0x0000000000000001))"), limits(1075, 1), Expected::Rational { numerator: int(1_i64), denominator }),
                limited_function(&target, &format!("convert<{target}>(float64(bits: 0x0000000000000001))"), limits(1074, 1), Expected::Stopped { limit_kind: LimitKind::IntegerBits, bound: 1074, needed: Needed::Exact(1075) }),
                limited_function("Rational[0, 0; 1, 1]", "convert<Rational[0, 0; 1, 1]>(float32(bits: 0x80000000))", limits(32, 1), Expected::Rational { numerator: int(0_i64), denominator: int(1_i64) }),
                limited_function("Rational[0, 1; 1, 2]", "convert<Rational[0, 1; 1, 2]>(float32(bits: 0x7f800000))", limits(32, 1), Expected::Undefined),
                limited_function("Rational[0, 1; 1, 1]", "convert<Rational[0, 1; 1, 1]>(float32(bits: 0x3f000000))", limits(32, 1), Expected::Refused { code: "ieee_rational_out_of_domain".to_owned(), cause: Some("outside-domain".to_owned()) }),
            ]
        }
        "F28" => vec![
            limited_function_with("Float32[nearest-even]", "d: Decimal[0, 100; 0, 2; exact]", "convert<Float32[nearest-even]>(d)", vec![Value::Decimal(kernel::decimal(Integer::from(100_i64), 2))], limits(32, 1), float(0x3f800000, &[])),
            limited_function_with("Float32[nearest-even]", "d: Decimal[0, 100; 0, 2; exact]", "convert<Float32[nearest-even]>(d)", vec![Value::Decimal(kernel::decimal(Integer::from(100_i64), 2))], limits(6, 1), Expected::ArgumentStopped { limit_kind: LimitKind::IntegerBits, bound: 6, needed: Needed::Exact(7) }),
        ],
        "F29" => vec![
            function("Float32[nearest-even]", "float32(bits: 0x7f7fffff) + float32(bits: 0x72800000)", float(0x7f7fffff, &["inexact"])),
            function("Float32[exact]", "float32(bits: 0x7f7fffff) + float32(bits: 0x72800000)", ieee_not_exact(&["inexact"])),
            function("Float32[nearest-even]", "float32(bits: 0x007fffff) * float32(bits: 0x3f800001)", float(0x00800000, &["inexact"])),
            function("Float32[exact]", "float32(bits: 0x007fffff) * float32(bits: 0x3f800001)", ieee_not_exact(&["inexact"])),
        ],
        "F31" => vec![
            limited_function("Float32[nearest-even]", "convert<Float32[nearest-even]>(float64(bits: 0xfff0000000000000))", limits(64, 1), float(0xff800000, &[])),
            limited_function("Float32[nearest-even]", "convert<Float32[nearest-even]>(float64(bits: 0x3fb999999999999a))", limits(64, 1), float(0x3dcccccd, &["inexact"])),
            limited_function("Float32[exact]", "convert<Float32[exact]>(float64(bits: 0x3fb999999999999a))", limits(64, 1), ieee_not_exact(&["inexact"])),
            limited_function("Float32[nearest-even]", "convert<Float32[nearest-even]>(float64(bits: 0x47efffffe0000000))", limits(64, 1), float(0x7f7fffff, &[])),
            limited_function("Float32[nearest-even]", "convert<Float32[nearest-even]>(float64(bits: 0x47effffff0000000))", limits(64, 1), float(0x7f800000, &["inexact", "overflow"])),
            limited_function("Float32[toward-zero]", "convert<Float32[toward-zero]>(float64(bits: 0x47effffff0000000))", limits(64, 1), float(0x7f7fffff, &["inexact"])),
            limited_function("Float32[nearest-even]", "convert<Float32[nearest-even]>(float64(bits: 0x0000000000000001))", limits(64, 1), float(0x00000000, &["inexact", "underflow"])),
        ],
        _ => return None,
    })
}

fn division_cases(vector: &QualificationVector) -> Option<Vec<SourceCase>> {
    match vector.id {
        "DIV-02" => Some(
            ["truncating", "floor", "euclidean"]
                .into_iter()
                .map(|law| {
                    let expression = quoted(vector.inputs)[0].replace("mod(-7,3)", "-7 mod 3");
                    let expected = authored_int(quoted(vector.expected)[0], "remainder");
                    let mut case = function("Integer", &expression, Expected::Integer(expected));
                    case.declarations.insert_str(
                        0,
                        &format!("profile d = \"filament.value.integer-division.{law}/v1\";\n"),
                    );
                    case
                })
                .collect(),
        ),
        "DIV-04" => {
            let operands = quoted(vector.inputs)[0];
            let expected = quoted(vector.expected);
            Some(
                [("div", expected[0]), ("rem", expected[1])]
                    .into_iter()
                    .map(|(operator, expected)| {
                        let (left, _) = operands.split_once(" div ").expect("authored operands");
                        let mut case = function(
                            "Integer",
                            &format!("{left} {operator} -1"),
                            Expected::Integer(authored_int(expected, "integer")),
                        );
                        case.declarations.insert_str(
                            0,
                            "profile d = \"filament.value.integer-division.truncating/v1\";\n",
                        );
                        case
                    })
                    .collect(),
            )
        }
        _ => None,
    }
}

const DIVISION_LAWS: [&str; 3] = ["truncating", "floor", "euclidean"];

/// `case` in a unit that selects the integer-division law `law`.
fn under_law(law: &str, mut case: SourceCase) -> SourceCase {
    case.declarations.insert_str(
        0,
        &format!("profile d = \"filament.value.integer-division.{law}/v1\";\n"),
    );
    case
}

/// Consumer result domains, and the complete-value leg of DIV-17, each under
/// every division law.
fn division_domain_cases(vector: &QualificationVector) -> Option<Vec<SourceCase>> {
    division_domain_rows(vector)?;
    Some(
        DIVISION_LAWS
            .into_iter()
            .flat_map(|law| {
                division_domain_rows(vector)
                    .into_iter()
                    .flatten()
                    .map(move |case| under_law(law, case))
            })
            .collect(),
    )
}

/// The rows of [`division_domain_cases`], before a law is selected.
fn division_domain_rows(vector: &QualificationVector) -> Option<Vec<SourceCase>> {
    const SIGNED_64: &str = "Int[-9223372036854775808, 9223372036854775807]";
    let integer = |text: &str| authored_int(text, "integer");
    let cases: Vec<SourceCase> = match vector.id {
        "DIV-05" => {
            let (refused, remainder) = vector.expected.split_once(';').expect("two outcomes");
            let result = quoted(remainder)
                .into_iter()
                .find_map(|token| token.parse::<i128>().ok())
                .map(|remainder| remainder.to_string())
                .expect("authored remainder");
            vec![
                kernel(function(
                    SIGNED_64,
                    "(-9223372036854775808) div (-1)",
                    authored_refusal(refused),
                )),
                kernel(function(
                    SIGNED_64,
                    "(-9223372036854775808) rem (-1)",
                    Expected::Integer(result),
                )),
            ]
        }
        "DIV-06" => {
            assert!(vector.expected.starts_with("endpoints succeed;"));
            [
                (
                    "(-9223372036854775808) div 1",
                    Expected::Integer(integer("-9223372036854775808")),
                ),
                (
                    "9223372036854775807 div 1",
                    Expected::Integer(integer("9223372036854775807")),
                ),
                (
                    "(-9223372036854775808) div (-1)",
                    authored_refusal(vector.expected),
                ),
            ]
            .into_iter()
            .map(|(body, expected)| kernel(function(SIGNED_64, body, expected)))
            .collect()
        }
        "DIV-15" => {
            assert!(vector.expected.starts_with("`10 div 3` returns `3`"));
            assert!(vector.expected.contains("`10 rem 7` returns `3`"));
            assert!(vector
                .expected
                .contains("no `integer-division.result-retain` charge"));
            let domain = "Int[1, 10]";
            let refused = kernel(function(
                domain,
                "10 rem 5",
                authored_refusal(vector.expected),
            ));
            vec![
                kernel(function(
                    domain,
                    "10 div 3",
                    Expected::Integer(integer("3")),
                )),
                kernel(function(
                    domain,
                    "10 rem 7",
                    Expected::Integer(integer("3")),
                )),
                refused,
            ]
        }
        "DIV-16" => {
            assert!(vector.expected.starts_with("`10 div y` returns `2`"));
            assert!(vector.expected.contains("`x rem -1` returns `0`"));
            [
                ("y", "Int[1, 10]", "10 div y", 5_i64, "2"),
                ("x", "Int[-10, 5]", "x rem -1", -10_i64, "0"),
            ]
            .into_iter()
            .map(|(name, domain, body, argument, result)| {
                let mut case = kernel(program(
                    format!("function f using v({name}: Integer): {domain} pure {{ {body} }}"),
                    Expected::Integer(integer(result)),
                ));
                case.arguments = vec![Value::Integer(Integer::from(argument))];
                case
            })
            .collect()
        }
        "DIV-17" => {
            assert!(vector.expected.contains("`mod` returns Euclidean `2`"));
            // The first result is fixed by product precedence over a quotient
            // every law agrees on for positive operands.
            [
                ("1 + 7 div 3 * 2", "5"),
                ("7 rem 3", "1"),
                ("-7 mod 3", "2"),
            ]
            .into_iter()
            .map(|(body, result)| function("Integer", body, Expected::Integer(integer(result))))
            .collect()
        }
        _ => return None,
    };
    Some(cases)
}

fn division_accounting_cases(vector: &QualificationVector) -> Option<Vec<SourceCase>> {
    let limits = |bits| ValueLimits {
        integer_bits: bits,
        value_occurrences: 2,
        ..UNLIMITED
    };
    Some(match vector.id {
        "DIV-08" => [("div", 2_i64), ("rem", 1_i64)]
            .into_iter()
            .map(|(operator, result)| {
                let mut complete = limited_function(
                    "Integer",
                    &format!("7 {operator} 3"),
                    limits(3),
                    Expected::Integer(int(result)),
                );
                complete.declarations.insert_str(
                    0,
                    "profile d = \"filament.value.integer-division.truncating/v1\";\n",
                );
                complete
            })
            .collect(),
        "DIV-10" => {
            assert!(vector
                .expected
                .starts_with("`2`, by the Euclidean remainder"));
            vec![limited_function(
                "Integer",
                "-7 mod 3",
                limits(3),
                Expected::Integer(int(2_i64)),
            )]
        }
        "DIV-11" => {
            assert!(vector.expected.starts_with("both are undefined"));
            ["a div b", "a mod b"]
                .into_iter()
                .map(|body| {
                    let mut case = limited_function_with(
                        "Integer",
                        "a: Integer, b: Integer",
                        body,
                        vec![
                            Value::Integer(Integer::from(7_i64)),
                            Value::Integer(Integer::zero()),
                        ],
                        limits(3),
                        Expected::Undefined,
                    );
                    case.declarations.insert_str(
                        0,
                        "profile d = \"filament.value.integer-division.truncating/v1\";\n",
                    );
                    case.check_mode = CheckMode::Kernel;
                    case
                })
                .collect()
        }
        "DIV-12" => vec![limited_function_with(
            "Int[0, 1]",
            "a: Integer, b: Integer",
            "a mod b",
            vec![
                Value::Integer(Integer::from(-7_i64)),
                Value::Integer(Integer::from(3_i64)),
            ],
            limits(3),
            Expected::Refused {
                code: "modulo_out_of_domain".to_owned(),
                cause: Some("outside-domain".to_owned()),
            },
        )]
        .into_iter()
        .map(|mut case| {
            case.check_mode = CheckMode::Kernel;
            case
        })
        .collect(),
        "DIV-13" => {
            let mut case = limited_function(
                "Integer",
                "7 div 3",
                limits(2),
                Expected::Stopped {
                    limit_kind: LimitKind::IntegerBits,
                    bound: 2,
                    needed: Needed::Exact(3),
                },
            );
            case.declarations.insert_str(
                0,
                "profile d = \"filament.value.integer-division.truncating/v1\";\n",
            );
            vec![case]
        }
        _ => return None,
    })
}

fn unit_cases(vector: &QualificationVector) -> Option<Vec<SourceCase>> {
    let snippets = quoted(vector.inputs);
    let units: Vec<&str> = snippets
        .iter()
        .copied()
        .filter(|snippet| snippet.starts_with("unit "))
        .collect();
    let source = match vector.id {
        "U11a" => format!("dimension L; {} {}", snippets[1], snippets[0]),
        "U11b" => format!("dimension L; {} {}", snippets[0], snippets[1]),
        "U11c" | "U11f" | "U11h" => format!("dimension L; unit m : L = 1; {}", snippets[0]),
        "U06" | "U11i" => format!("dimension L; unit m : L = 1; {}", units.join(" ")),
        "U11d" => format!(
            "dimension L; dimension T; unit m : L = 1; unit s : T = 1; {}",
            units.join(" ")
        ),
        "U11g1" | "U11g2" | "U11g3" | "U11g4" | "U11n" | "U11o" | "U11w" => snippets.join("\n"),
        _ => return None,
    };
    let expected = if vector.expected.starts_with("admitted:") {
        Expected::Admitted
    } else {
        let fields = quoted(vector.expected);
        Expected::Refused {
            code: fields[0].to_owned(),
            cause: Some(fields[1].to_owned()),
        }
    };
    // The standard's mathematical unit scale is rendered with the native
    // grammar's exact-rational literal; dimension terms are left intact.
    let source: String = source
        .split(';')
        .filter(|declaration| !declaration.trim().is_empty())
        .map(|declaration| {
            let declaration = declaration.trim();
            if declaration.starts_with("unit ") {
                let (prefix, expression) = declaration.split_once('=').expect("unit definition");
                let (amount, target) = expression
                    .trim()
                    .split_once(" * ")
                    .map_or((expression.trim(), None), |(amount, target)| {
                        (amount, Some(target))
                    });
                let (numerator, denominator) = amount.split_once('/').unwrap_or((amount, "1"));
                let target = target.map_or(String::new(), |target| format!(" * {target}"));
                format!("{prefix}= rational({numerator}, {denominator}){target};\n")
            } else {
                format!("{declaration};\n")
            }
        })
        .collect();
    Some(vec![SourceCase {
        declarations: format!("{source}function f using v(): Boolean pure {{ true }}"),
        expected,
        arguments: Vec::new(),
        quantity_parameter_arguments: Vec::new(),
        limits: UNLIMITED,
        check_mode: CheckMode::Linked,
    }])
}

const ACCOUNTING_UNITS: &str = "\
    dimension Time; unit s : Time = rational(1, 1); unit ms : Time = rational(1, 1000) * s;\n\
    dimension Length; unit m : Length = rational(1, 1); unit cm : Length = rational(1, 100) * m;\n\
    unit inch : Length = rational(127, 5000) * m; unit rev : Length = rational(-1, 1) * m;\n\
    dimension Temperature; unit K : Temperature = rational(1, 1);\n\
    unit degC : Temperature = rational(1, 1) * K + rational(5463, 20);\n\
    unit degF : Temperature = rational(5, 9) * K + rational(45967, 180);\n\
    unit u1 : Temperature = rational(1, 1) * K + rational(10, 1);\n\
    unit u2 : Temperature = rational(1, 1) * u1 + rational(-10, 1);\n\
    unit u3 : Temperature = rational(1, 1) * degC;\n\
    dimension Mass; unit kg : Mass = rational(1, 1);\n\
    dimension Dimensionless; unit one : Dimensionless = rational(1, 1);\n\
    dimension Torque = Mass * Length ^ 2 / Time ^ 2; unit N_m : Torque = rational(1, 1);\n\
    dimension Energy = Mass * Length ^ 2 / Time ^ 2; unit J : Energy = rational(1, 1);\n\
    dimension Area = Length ^ 2; unit m2 : Area = rational(1, 1);\n\
    unit cm2 : Area = rational(1, 10000) * m2;\n";

fn unit_limits(bits: u64, digits: u64, scale: u64, edges: u64, occurrences: u64) -> ValueLimits {
    ValueLimits {
        integer_bits: bits,
        decimal_digits: digits,
        scale_expansion: scale,
        unit_edges: edges,
        value_occurrences: occurrences,
        ..UNLIMITED
    }
}

fn quantity_expected(numerator: i64, denominator: i64, unit_domain: UnitDomain) -> Expected {
    Expected::Quantity {
        numerator: int(numerator),
        denominator: int(denominator),
        unit_domain,
    }
}

fn accounting_unit_case(
    result: &str,
    expression: &str,
    limits: ValueLimits,
    expected: Expected,
) -> SourceCase {
    SourceCase {
        declarations: format!(
            "{ACCOUNTING_UNITS}function f using v(): {result} pure {{ {expression} }}"
        ),
        expected,
        arguments: Vec::new(),
        quantity_parameter_arguments: Vec::new(),
        limits,
        check_mode: CheckMode::Linked,
    }
}

fn accounting_unit_case_with_quantity_parameter(
    result: &str,
    parameter: &str,
    expression: &str,
    magnitude: i64,
    limits: ValueLimits,
    expected: Expected,
) -> SourceCase {
    let mut case =
        limited_function_with(result, parameter, expression, Vec::new(), limits, expected);
    case.declarations = format!("{ACCOUNTING_UNITS}{}", case.declarations);
    case.quantity_parameter_arguments
        .push((0, kernel::whole(Integer::from(magnitude))));
    case
}

fn unit_accounting_cases(vector: &QualificationVector) -> Option<Vec<SourceCase>> {
    let quantity = UnitDomain::Declared;
    let compound = UnitDomain::Compound;
    Some(match vector.id {
        "U10" => vec![
            accounting_unit_case(
                "Quantity<m>",
                "convert<Quantity<m>>(100 cm)",
                unit_limits(8, 0, 0, 1, 1),
                quantity_expected(1, 1, quantity)),
        ],
        "U13" => vec![accounting_unit_case(
            "Quantity<m ^ 18446744073709551616>",
            "2 m ^ 18446744073709551616",
            unit_limits(64, 0, 0, 0, 1),
            // The exponent operand alone needs 65 bits.
            Expected::Stopped {
                limit_kind: LimitKind::IntegerBits,
                bound: 64,
                needed: Needed::Exact(65),
            })],
        "U14" => {
            let bad = [
                "1 m + 1 s",
                "1 degC + 1 s",
                "1 degC + 1 degC",
                "1 degC / 0 degC",
                "1 cm + 1 m",
            ];
            bad.into_iter()
                .map(|expression| SourceCase {
                    declarations: format!(
                    "{ACCOUNTING_UNITS}function f using v(): Boolean pure {{ {expression} = {expression} }}"
                    ),
                    expected: Expected::Refused {
                        code: "ill_typed".to_owned(),
                        cause: Some("type-mismatch".to_owned()),
                    },
                    arguments: Vec::new(),
                    quantity_parameter_arguments: Vec::new(),
                    limits: unit_limits(0, 0, 0, 0, 0),
                    check_mode: CheckMode::Linked,
                })
                .collect()
        }
        "U15" => vec![
            accounting_unit_case(
                "Quantity<cm>",
                "convert<Quantity<cm>>(1 inch)",
                unit_limits(15, 0, 0, 2, 1),
                quantity_expected(127, 50, quantity)),
            accounting_unit_case(
                "Quantity<cm>",
                "convert<Quantity<cm>>(1 inch)",
                unit_limits(7, 0, 0, 1, 1),
                Expected::Stopped { limit_kind: LimitKind::UnitEdges, bound: 1, needed: Needed::Exact(2) }),
        ],
        "U16" => vec![
            accounting_unit_case(
                "Quantity<m, Decimal[-1000, 1000; 0, 2; exact]>",
                "convert<Quantity<m, Decimal[-1000, 1000; 0, 2; exact]>>(1 inch)",
                unit_limits(13, 5, 2, 1, 1),
                Expected::Refused {
                    code: "inexact_conversion".to_owned(),
                    cause: Some("inexact-conversion".to_owned()),
                }),
            accounting_unit_case(
                "Quantity<m, Decimal[-1000, 1000; 0, 2; exact]>",
                "convert<Quantity<m, Decimal[-1000, 1000; 0, 2; exact]>>(1 inch)",
                unit_limits(12, 5, 2, 1, 1),
                Expected::Stopped {
                    limit_kind: LimitKind::IntegerBits,
                    bound: 12,
                    needed: Needed::Exact(13),
                }),
        ],
        "U17" => vec![
            accounting_unit_case(
                "Quantity<m, Decimal[-2, 2; 0, 0; exact]>",
                "convert<Quantity<m, Decimal[-2, 2; 0, 0; exact]>>(3 m)",
                unit_limits(2, 1, 0, 1, 1),
                Expected::Refused {
                    code: "decimal_out_of_domain".to_owned(),
                    cause: Some("outside-domain".to_owned()),
                }),
        ],
        "U18" => vec![accounting_unit_case(
            "Quantity<m, Decimal[0, 1; 0, 4294967295; exact]>",
            "convert<Quantity<m, Decimal[0, 1; 0, 4294967295; exact]>>(1 m)",
            ValueLimits {
                integer_bits: u64::MAX,
                decimal_digits: 64,
                value_occurrences: 1,
                ..UNLIMITED
            },
            Expected::Stopped { limit_kind: LimitKind::DecimalDigits, bound: 64, needed: Needed::Exact(4_294_967_296) })],
        "U19" => vec![
            accounting_unit_case(
                "Quantity<m>",
                "2 m + 3 m",
                unit_limits(4, 0, 0, 2, 2),
                quantity_expected(5, 1, quantity)),
        ],
        "U20" => {
            let result = accounting_unit_case(
                "Quantity<u2>",
                "1 u2 + 2 u2",
                unit_limits(4, 0, 0, 2, 2),
                quantity_expected(3, 1, quantity));
            let affine = ["1 u1 + 2 u1", "1 u3 * 1 m"]
                .into_iter()
                .map(|expression| SourceCase {
                    declarations: format!(
                        "{ACCOUNTING_UNITS}function f using v(): Boolean pure {{ {expression} = {expression} }}"
                    ),
                    expected: Expected::Refused {
                        code: "ill_typed".to_owned(),
                        cause: Some("type-mismatch".to_owned()),
                    },
                    arguments: Vec::new(),
                    quantity_parameter_arguments: Vec::new(),
                    limits: unit_limits(0, 0, 0, 0, 0),
                    check_mode: CheckMode::Linked,
                });
            std::iter::once(result).chain(affine).collect()
        }
        "U21" => vec![
            accounting_unit_case(
                "Quantity<m ^ 0>",
                "0 m ^ 0",
                route::LIMITS,
                quantity_expected(1, 1, compound)),
            accounting_unit_case(
                "Quantity<m ^ -1>",
                "0 m ^ -1",
                route::LIMITS,
                Expected::Undefined),
        ]
        .into_iter()
        .map(|mut case| {
            case.check_mode = CheckMode::Kernel;
            case
        })
        .collect(),
        "U22" => vec![
            SourceCase {
                declarations: format!(
                    "{ACCOUNTING_UNITS}function f using v(): Quantity<J> pure {{ convert<Quantity<J>>(1 N_m) }}"
                ),
                expected: Expected::Refused {
                    code: "ill_typed".to_owned(),
                    cause: Some("type-mismatch".to_owned()),
                },
                arguments: Vec::new(),
                quantity_parameter_arguments: Vec::new(),
                limits: unit_limits(0, 0, 0, 0, 0),
                check_mode: CheckMode::Linked,
            },
            accounting_unit_case_with_quantity_parameter(
                "Quantity<m2>",
                "q: Quantity<m ^ 2>",
                "convert<Quantity<m2>>(q)",
                4,
                unit_limits(16, 0, 0, 1, 1),
                quantity_expected(4, 1, quantity)),
            accounting_unit_case_with_quantity_parameter(
                "Quantity<cm2>",
                "q: Quantity<m ^ 2>",
                "convert<Quantity<cm2>>(q)",
                4,
                unit_limits(16, 0, 0, 1, 1),
                quantity_expected(40000, 1, quantity)),
            accounting_unit_case_with_quantity_parameter(
                "Quantity<cm2>",
                "q: Quantity<m ^ 2>",
                "convert<Quantity<cm2>>(q)",
                4,
                unit_limits(15, 0, 0, 1, 1),
                Expected::Stopped { limit_kind: LimitKind::IntegerBits, bound: 15, needed: Needed::Exact(16) }),
        ],
        "U23" => vec![
            accounting_unit_case(
                "Boolean",
                "1 degC < 2 degC",
                unit_limits(13, 0, 0, 2, 2),
                Expected::Boolean(true)),
            accounting_unit_case(
                "Boolean",
                "1 degC < 2 degC",
                unit_limits(12, 0, 0, 2, 2),
                Expected::Stopped { limit_kind: LimitKind::IntegerBits, bound: 12, needed: Needed::Exact(13) }),
            accounting_unit_case(
                "Boolean",
                "1 rev < 2 rev",
                UNLIMITED,
                Expected::Boolean(false)),
            accounting_unit_case(
                "Boolean",
                "1 degC = 1 degC",
                UNLIMITED,
                Expected::Boolean(true)),
            SourceCase {
                declarations: format!(
                    "{ACCOUNTING_UNITS}function f using v(): Boolean pure {{ 0 degC < 32 degF }}"
                ),
                expected: Expected::Refused {
                    code: "ill_typed".to_owned(),
                    cause: Some("type-mismatch".to_owned()),
                },
                arguments: Vec::new(),
                quantity_parameter_arguments: Vec::new(),
                limits: unit_limits(0, 0, 0, 0, 0),
                check_mode: CheckMode::Linked,
            },
            SourceCase {
                declarations: format!(
                    "{ACCOUNTING_UNITS}function f using v(): Boolean pure {{ 0 degC = 32 degF }}"
                ),
                expected: Expected::Refused {
                    code: "ill_typed".to_owned(),
                    cause: Some("type-mismatch".to_owned()),
                },
                arguments: Vec::new(),
                quantity_parameter_arguments: Vec::new(),
                limits: unit_limits(0, 0, 0, 0, 0),
                check_mode: CheckMode::Linked,
            },
        ],
        "U24" => vec![accounting_unit_case(
            "Quantity<cm>",
            "1 cm + 2 cm",
            // U24: no unit edge is traversed.
            ValueLimits {
                unit_edges: 0,
                ..UNLIMITED
            },
            quantity_expected(3, 1, quantity))],
        "U25" => vec![
            accounting_unit_case(
                "Quantity<kg*m^2*s^-2>",
                "convert<Quantity<kg*m^2*s^-2>>(1 N_m)",
                // FSpec U25 names no limits.
                UNLIMITED,
                quantity_expected(1, 1, compound)),
            accounting_unit_case_with_quantity_parameter(
                "Quantity<J>",
                "q: Quantity<kg*m^2*s^-2>",
                "convert<Quantity<J>>(q)",
                1,
                // FSpec U25 names no limits; the argument is admitted under none.
                UNLIMITED,
                quantity_expected(1, 1, quantity)),
        ],
        "U26" => vec![
            accounting_unit_case(
                "Quantity<u1>",
                "convert<Quantity<u1>>(1 u2)",
                unit_limits(6, 0, 0, 3, 1),
                quantity_expected(-9, 1, quantity)),
            accounting_unit_case(
                "Quantity<u1>",
                "convert<Quantity<u1>>(1 u2)",
                unit_limits(6, 0, 0, 2, 1),
                Expected::Stopped { limit_kind: LimitKind::UnitEdges, bound: 2, needed: Needed::Exact(3) }),
        ],
        "U27" => vec![
            accounting_unit_case(
                "Quantity<m ^ 0>",
                "1 cm / 0 cm",
                unit_limits(1, 0, 0, 2, 2),
                Expected::Undefined),
        ]
        .into_iter()
        .map(|mut case| {
            case.check_mode = CheckMode::Kernel;
            case
        })
        .collect(),
        "U28" => vec![
            accounting_unit_case(
                "Quantity<m ^ 2>",
                "1 cm * 1 inch",
                unit_limits(19, u64::MAX, u64::MAX, 2, 2),
                quantity_expected(127, 500000, compound)),
            accounting_unit_case(
                "Quantity<m ^ 2>",
                "1 cm * 1 inch",
                unit_limits(18, u64::MAX, u64::MAX, 2, 2),
                Expected::Stopped { limit_kind: LimitKind::IntegerBits, bound: 18, needed: Needed::Exact(19) }),
            accounting_unit_case(
                "Quantity<m ^ 2>",
                "1 cm * 1 inch",
                unit_limits(12, u64::MAX, u64::MAX, 2, 2),
                Expected::Stopped { limit_kind: LimitKind::IntegerBits, bound: 12, needed: Needed::Exact(13) }),
        ],
        "U29" => vec![
            accounting_unit_case(
                "Quantity<m, Int[-2, 2; exact]>",
                "convert<Quantity<m, Int[-2, 2; exact]>>(1 inch)",
                route::LIMITS,
                Expected::Refused {
                    code: "inexact_conversion".to_owned(),
                    cause: Some("inexact-conversion".to_owned()),
                }),
            accounting_unit_case(
                "Quantity<m, Int[-2, 2]>",
                "convert<Quantity<m, Int[-2, 2]>>(3 m)",
                route::LIMITS,
                Expected::Refused {
                    code: "integer_out_of_domain".to_owned(),
                    cause: Some("outside-domain".to_owned()),
                }),
        ],
        _ => return None,
    })
}

fn source_cases(vector: &QualificationVector) -> Option<Vec<SourceCase>> {
    match vector.test_case {
        TestCase::Tc185 => decimal_accounting_cases(vector)
            .or_else(|| decimal_cases(vector))
            .or_else(|| decimal_admission_cases(vector)),
        TestCase::Tc186 => text_accounting_cases(vector).or_else(|| text_cases(vector)),
        TestCase::Tc187 => unit_accounting_cases(vector)
            .or_else(|| unit_cases(vector))
            .or_else(|| quantity_cases(vector)),
        TestCase::Tc192 => division_accounting_cases(vector)
            .or_else(|| division_cases(vector))
            .or_else(|| division_domain_cases(vector)),
        TestCase::Tc193 => float_accounting_cases(vector)
            .or_else(|| float_extended_cases(vector))
            .or_else(|| float_cases(vector))
            .or_else(|| float_exceptional_cases(vector)),
    }
}

/// The admitted UTF-8 payload of `text`.
fn payload(text: &str) -> filament_exact::StorageBox<TextPayload> {
    kernel::built(TextPayload::construct(
        text,
        None,
        &kernel::bounds(),
        &kernel::storage(),
    ))
}

/// The profile length of an admitted text.
fn profile_length(text: &filament_exact::Text) -> u64 {
    kernel::built(text.text_type().profile().length(
        text.retained(),
        &kernel::bounds(),
        &kernel::storage(),
    ))
}

/// T04, T05 and T13 take runtime payloads through value admission. They are
/// not source-literal checks, which FR-056-AC-52 specifies separately.
type TextAdmissionRow<'a> = (
    &'a str,
    u64,
    u64,
    TextProfile,
    Result<(&'a str, u64), (&'a str, &'a str)>,
);

fn compare_text_admission(vector: &QualificationVector) -> Result<usize, String> {
    let rows: Vec<TextAdmissionRow<'_>> = match vector.id {
        "T04" => {
            assert!(vector.expected.contains("scalar-profile value succeeds"));
            assert!(vector.expected.contains("text_length_out_of_domain"));
            vec![
                ("é", 1, 1, TextProfile::Nfc, Ok(("é", 1))),
                (
                    "é",
                    1,
                    1,
                    TextProfile::BinaryUtf8,
                    Err(("text_length_out_of_domain", "outside-domain")),
                ),
            ]
        }
        "T05" => {
            assert!(vector
                .expected
                .contains("empty and exact-bound inputs succeed"));
            assert!(vector.expected.contains("text_length_out_of_domain"));
            vec![
                ("", 0, 0, TextProfile::Nfc, Ok(("", 0))),
                ("a", 1, 1, TextProfile::Nfc, Ok(("a", 1))),
                (
                    "a",
                    0,
                    0,
                    TextProfile::Nfc,
                    Err(("text_length_out_of_domain", "outside-domain")),
                ),
            ]
        }
        "T13" => {
            assert!(vector
                .expected
                .contains("nfc` admits at normalized length one"));
            assert!(vector
                .expected
                .contains("nfd` and `unicode-scalars` refuse"));
            vec![
                ("e\u{301}", 1, 1, TextProfile::Nfc, Ok(("é", 1))),
                (
                    "e\u{301}",
                    1,
                    1,
                    TextProfile::Nfd,
                    Err(("text_length_out_of_domain", "outside-domain")),
                ),
                (
                    "e\u{301}",
                    1,
                    1,
                    TextProfile::UnicodeScalars,
                    Err(("text_length_out_of_domain", "outside-domain")),
                ),
                ("é", 2, 2, TextProfile::Nfd, Ok(("e\u{301}", 2))),
            ]
        }
        _ => return Err(format!("{} is not a text-admission vector", vector.id)),
    };

    for (index, (text, min, max, profile, expected)) in rows.iter().enumerate() {
        let payload = payload(text);
        let text_type = TextType::new(*min, *max, *profile)
            .map_err(|error| format!("{}[{index}] invalid text bounds: {error:?}", vector.id))?;
        let actual = admit_text(&payload, &text_type, &kernel::bounds(), &kernel::storage());
        match (expected, actual) {
            (Ok((retained, length)), Outcome::Completed(text)) => {
                assert_eq!(
                    text.retained(),
                    *retained,
                    "{}[{index}] retained text",
                    vector.id
                );
                assert_eq!(
                    profile_length(&text),
                    *length,
                    "{}[{index}] profile length",
                    vector.id
                );
            }
            (
                Err((code, cause)),
                Outcome::Stopped(Stop::Semantic(SemanticStop::Refused(refusal))),
            ) if refusal.code() == Some(*code) && refusal.cause() == Some(*cause) => {}
            (expected, actual) => {
                return Err(format!(
                    "TC-186:{}[{index}] expected value-admission {expected:?}, got {actual:?}",
                    vector.id
                ));
            }
        }
    }
    Ok(rows.len())
}

fn decimal_loss(loss: &ValueLoss) -> DecimalLoss {
    let ValueLoss::Decimal(loss) = loss else {
        panic!("decimal loss, got {loss:?}");
    };
    DecimalLoss {
        numerator: text_of(loss.exact_numerator()),
        denominator: text_of(&kernel::built(
            loss.exact_denominator(&kernel::bounds(), &kernel::storage()),
        )),
        coefficient: text_of(loss.rounded_coefficient()),
        scale: loss.rounded_scale(),
        mode: loss.mode().as_str().to_owned(),
    }
}

/// The result of running `case`'s source function `f`: a refusal at intake,
/// assembly or checking, or the outcome of the call under `case.limits`.
fn observed(case: &mut SourceCase) -> Expected {
    let qsl3309_parser_context = fsl_cst::ParserContext::new();
    let source = format!(
        "language \"ix:native\" edition \"1-draft\";\nprofile v = \"filament.value.complete/v1\";\n{}",
        case.declarations
    );
    let parsed = fsl_cst::parse(
        &qsl3309_parser_context,
        fsl_foundation::SourceIdentity::new("qualification", "source"),
        "vector.native",
        source.as_bytes(),
        fsl_cst::SyntaxLimits::default(),
    )
    .expect("source intake");
    if !parsed.is_admissible() {
        let diagnostic = parsed
            .diagnostics()
            .first()
            .expect("refused source diagnostic");
        return Expected::Refused {
            code: diagnostic.code.as_str().to_owned(),
            cause: None,
        };
    }
    let unit = fsl_forms::build_unit(&parsed).expect("forms of admitted source");
    let mut declarations = match kernel::assemble(
        parsed.source().reference().clone(),
        "qualification-source".to_owned(),
        unit,
        Vec::new(),
        Vec::new(),
    ) {
        Ok(declarations) => declarations,
        Err(errors) => {
            let error = errors.errors().first().expect("assembly refusal");
            return Expected::Refused {
                code: error.cause.code().as_str().to_owned(),
                cause: Some(error.cause.catalog_code().cause().to_owned()),
            };
        }
    };
    declarations.ieee_profile = Some(
        admit_ieee_profile(&[DefinitionRole::IeeeProfile.reference()], &[])
            .expect("public IEEE definition selection"),
    );
    let checked = match declarations.check(
        case.check_mode,
        CheckingLimits::default(),
        &fsl_eval::value::S6aRewardEvaluator,
    ) {
        Ok(checked) => checked,
        Err(errors) => {
            let error = errors.first().expect("checking refusal");
            return Expected::Refused {
                code: error.cause.code().as_str().to_owned(),
                cause: error.cause.cause().map(str::to_owned),
            };
        }
    };
    if case.expected == Expected::Admitted {
        return Expected::Admitted;
    }
    let package = CheckedPackage::link(checked);
    let callable = package
        .checked()
        .functions()
        .callable("f")
        .expect("function f exists");
    let mut arguments = std::mem::take(&mut case.arguments);
    for (index, magnitude) in std::mem::take(&mut case.quantity_parameter_arguments) {
        assert_eq!(index, arguments.len(), "quantity arguments are in order");
        let (_, parameter_type) = callable
            .parameters()
            .get(index)
            .expect("quantity argument has a function parameter");
        let filament_exact::ValueType::Quantity(unit) = parameter_type else {
            panic!("parameter {index} is a quantity");
        };
        arguments.push(Value::Quantity(Quantity::new(magnitude, unit.clone())));
    }
    let bounds = route::bounds_of(case.limits);
    let evaluation = match package.call(
        &QualifiedName::unqualified("f", &kernel::bounds(), &kernel::storage())
            .expect("function name"),
        arguments,
        &ObjectEnvironment::default(),
        &mut route::root(&bounds),
    ) {
        Ok(evaluation) => evaluation,
        Err(filament_eval::CallFailure::Supplied(stop)) => {
            return argument_stopped(&stop);
        }
        Err(failure) => panic!("checked function invocation: {failure:?}"),
    };
    let FamilyOutcome::Evaluated(outcome) = evaluation.outcome else {
        panic!("value outcome: {:?}", evaluation.outcome);
    };
    match outcome {
        Outcome::Completed(Value::Boolean(value)) => Expected::Boolean(value),
        Outcome::Completed(Value::Integer(value)) => Expected::Integer(text_of(&value)),
        Outcome::Completed(Value::Decimal(value)) => {
            let normalized = value.normalized();
            Expected::Decimal {
                value: (text_of(normalized.coefficient()), normalized.scale()),
                losses: evaluation
                    .losses
                    .iter()
                    .map(|loss| decimal_loss(&loss.loss))
                    .collect(),
            }
        }
        Outcome::Completed(Value::Text(text)) => Expected::Text(text.retained().to_owned()),
        Outcome::Completed(Value::Rational(value)) => Expected::Rational {
            numerator: text_of(value.numerator()),
            denominator: text_of(value.denominator()),
        },
        Outcome::Completed(Value::Float(value)) => {
            let mut flags: Vec<String> = evaluation
                .losses
                .iter()
                .flat_map(|loss| match loss.loss {
                    ValueLoss::IeeeFlags(flags) => {
                        flags.iter().map(|flag| flag.as_str().to_owned()).collect()
                    }
                    _ => Vec::new(),
                })
                .collect();
            flags.sort();
            Expected::Float {
                bits: value.bits(),
                flags,
            }
        }
        Outcome::Completed(Value::Quantity(value)) => {
            let numerator = text_of(value.magnitude().numerator());
            let denominator = text_of(value.magnitude().denominator());
            let unit_domain = value.unit().domain();
            if evaluation.losses.is_empty() {
                Expected::Quantity {
                    numerator,
                    denominator,
                    unit_domain,
                }
            } else {
                Expected::RoundedQuantity {
                    numerator,
                    denominator,
                    unit_domain,
                    losses: evaluation
                        .losses
                        .iter()
                        .map(|loss| decimal_loss(&loss.loss))
                        .collect(),
                }
            }
        }
        Outcome::Stopped(Stop::Semantic(SemanticStop::Refused(refusal))) => {
            assert!(
                evaluation.losses.is_empty(),
                "a refusal exposes no losses: {:?}",
                evaluation.losses
            );
            refused(&refusal)
        }
        Outcome::Stopped(Stop::ValueLimit {
            limit,
            bound,
            needed,
        }) => Expected::Stopped {
            limit_kind: limit,
            bound,
            needed,
        },
        Outcome::Stopped(Stop::Semantic(SemanticStop::Undefined(_))) => Expected::Undefined,
        other => panic!("qualification result has an unexpected shape: {other:?}"),
    }
}

/// An argument admission stop as a qualification result: the portable
/// value-limit stop of the caller's setting, its bound and the size the
/// argument needed. Any other admission stop is not a vector outcome.
fn argument_stopped(stop: &filament_semantic_value::supplied_stop::SuppliedStop) -> Expected {
    use filament_semantic_value::supplied_stop::SuppliedLimitKind;
    let Some(limit) = stop.limit() else {
        panic!("argument admission stopped without a value limit: {stop:?}");
    };
    let limit_kind = match limit.limit_kind {
        SuppliedLimitKind::Value(kind) => kind,
        SuppliedLimitKind::ValueOccurrences => LimitKind::ValueOccurrences,
        SuppliedLimitKind::ScaleExpansion => LimitKind::ScaleExpansion,
        SuppliedLimitKind::NumericMagnitudeBits => LimitKind::IntegerBits,
        SuppliedLimitKind::AdmissionWorkUnits | SuppliedLimitKind::ConversionWorkUnits => {
            panic!("argument admission stopped on a stage visit bound: {stop:?}")
        }
    };
    Expected::ArgumentStopped {
        limit_kind,
        bound: limit.limit,
        needed: Needed::Exact(limit.next_charge),
    }
}

/// A kernel refusal as a qualification result.
fn refused(refusal: &Refusal) -> Expected {
    let code = refusal.code().expect("refusal code").to_owned();
    let cause = refusal.cause().map(str::to_owned);
    if let Refusal::IeeeNotExact { would_be, .. } = refusal {
        let mut flags: Vec<String> = would_be
            .iter()
            .map(|flag| flag.as_str().to_owned())
            .collect();
        flags.sort();
        Expected::IeeeRefused { code, cause, flags }
    } else {
        Expected::Refused { code, cause }
    }
}

fn compare(vector: &QualificationVector) -> Result<usize, String> {
    if vector.test_case == TestCase::Tc186 && matches!(vector.id, "T04" | "T05" | "T13") {
        return compare_text_admission(vector);
    }
    let cases = source_cases(vector).expect("this vector has a source adapter");
    let count = cases.len();
    let mut failures = Vec::new();
    for (index, mut case) in cases.into_iter().enumerate() {
        let actual = observed(&mut case);
        if !agrees(&case.expected, &actual) {
            failures.push(format!(
                "{}:{}[{index}] expected {:?}, actual {:?}; source {}",
                vector.test_case.id(),
                vector.id,
                case.expected,
                actual,
                case.declarations,
            ));
        }
    }
    if failures.is_empty() {
        Ok(count)
    } else {
        Err(failures.join("\n"))
    }
}

fn vector(id: &str) -> &'static QualificationVector {
    QUALIFICATION_VECTORS
        .iter()
        .find(|vector| vector.id == id)
        .expect("published vector identity")
}

macro_rules! source_vectors {
    ($requirement:literal; $( $test:ident => $id:literal ),+ $(,)?) => {$ (
        #[trace($requirement)]
        #[test]
        fn $test() { compare(vector($id)).unwrap_or_else(|failure| panic!("{failure}")); }
    )+};
}

source_vectors!("FSpec-TC-185"; d01=>"D01", d02=>"D02", d04=>"D04", d05=>"D05", d10=>"D10", d26=>"D26", d27=>"D27");
source_vectors!("FSpec-TC-186"; t01=>"T01", t02=>"T02", t03=>"T03", t05b=>"T05b", t06b=>"T06b", t12=>"T12");
#[trace("FSpec-TC-186", "FSpec-FR-141-AC-4")]
#[test]
fn t04_text_length_uses_value_admission() {
    compare(vector("T04")).unwrap_or_else(|failure| panic!("{failure}"));
}
#[trace("FSpec-TC-186", "FSpec-FR-141-AC-4")]
#[test]
fn t05_text_length_uses_value_admission() {
    compare(vector("T05")).unwrap_or_else(|failure| panic!("{failure}"));
}
#[trace("FSpec-TC-186", "FSpec-FR-141-AC-4")]
#[test]
fn t13_normalized_text_length_uses_value_admission() {
    compare(vector("T13")).unwrap_or_else(|failure| panic!("{failure}"));
}
source_vectors!("FSpec-TC-187"; u11a=>"U11a", u11b=>"U11b", u11c=>"U11c", u11f=>"U11f", u11h=>"U11h", u11g1=>"U11g1", u11g2=>"U11g2", u11g3=>"U11g3", u11g4=>"U11g4", u11n=>"U11n", u11o=>"U11o", u11w=>"U11w");
source_vectors!("FSpec-TC-192"; div02=>"DIV-02", div04=>"DIV-04");
source_vectors!("FSpec-TC-193"; f03=>"F03", f04=>"F04", f07=>"F07", f08=>"F08", f10=>"F10", f11=>"F11", f15=>"F15", f16=>"F16");

macro_rules! accounting_source_vectors {
    ($owner:literal, $test_case:literal; $( $test:ident => $id:literal ),+ $(,)?) => {$ (
        #[trace($owner, $test_case)]
        #[test]
        fn $test() { compare_accounting(vector($id)).unwrap_or_else(|failure| panic!("{failure}")); }
    )+};
}

#[trace("FR-397-AC-27", "FSpec-TC-193")]
#[test]
fn f32_negation_source_vectors_cover_each_profile_and_occurrence_bound() {
    let limits = |integer_bits, value_occurrences| ValueLimits {
        integer_bits,
        value_occurrences,
        ..UNLIMITED
    };
    let patterns = [
        (0x0000_0000_u32, 0x8000_0000_u32),
        (0x8000_0000, 0x0000_0000),
        (0x0000_0001, 0x8000_0001),
        (0x3f80_0000, 0xbf80_0000),
        (0x7f80_0000, 0xff80_0000),
        (0x7fc0_0012, 0xffc0_0012),
        (0x7f80_0001, 0xff80_0001),
    ];
    let mut count = 0;
    for mode in ["nearest-even", "toward-zero", "exact"] {
        let ty = format!("Float32[{mode}]");
        for (input, negated) in patterns {
            let value = || vec![Value::Float(IeeeValue::binary32(input))];
            for (body, expected_bits, operations) in [
                ("-a".to_owned(), u64::from(negated), 1_u64),
                ("-(-a)".to_owned(), u64::from(input), 2),
            ] {
                let cases = [
                    limited_function_with(
                        &ty,
                        &format!("a: {ty}"),
                        &body,
                        value(),
                        limits(32 * operations, operations),
                        Expected::Float {
                            bits: expected_bits,
                            flags: Vec::new(),
                        },
                    ),
                    limited_function_with(
                        &ty,
                        &format!("a: {ty}"),
                        &body,
                        value(),
                        limits(32 * operations, 0),
                        Expected::ArgumentStopped {
                            limit_kind: LimitKind::ValueOccurrences,
                            bound: 0,
                            needed: Needed::Exact(1),
                        },
                    ),
                ];
                for mut case in cases {
                    let actual = observed(&mut case);
                    assert_eq!(actual, case.expected, "{mode}, {input:#010x}, {body}");
                    count += 1;
                }
            }
        }
    }
    assert_eq!(count, 84);
}

fn compare_accounting(vector: &QualificationVector) -> Result<usize, String> {
    let cases = source_cases(vector).expect("accounting vector has a declared adapter");
    assert!(!cases.is_empty(), "{} must have cases", vector.id);
    compare(vector)
}

/// FR-397-AC-28: each F17 source comparison agrees with the kernel's
/// comparison oracle over the same operands.
#[trace("FR-397-AC-28", "FSpec-TC-193")]
#[test]
fn f17_source_comparisons_match_the_comparison_oracle() {
    let cases = source_cases(vector("F17")).expect("F17 source adapter");
    assert_eq!(cases.len(), 16);
    for (index, mut case) in cases.into_iter().enumerate() {
        if let Expected::Boolean(source_value) = case.expected {
            let (Value::Float(qn), Value::Float(one)) = (&case.arguments[0], &case.arguments[1])
            else {
                panic!("F17 arguments are IEEE values")
            };
            let (left, right) = if case.declarations.contains("one = one") {
                (one, one)
            } else {
                (qn, one)
            };
            let expected_equal = compare_ieee(
                IeeeComparison::NumericEqual,
                *left,
                *right,
                &route::bounds_of(case.limits),
                &kernel::storage(),
            )
            .expect("same-width F17 values");
            let expected_value = match expected_equal {
                Outcome::Completed(value) => value,
                other => panic!("complete F17 limits give a comparison: {other:?}"),
            };
            if case.declarations.contains("qn != one") {
                assert_eq!(source_value, !expected_value, "F17 case {index}");
            } else {
                assert_eq!(source_value, expected_value, "F17 case {index}");
            }
        }
        let actual = observed(&mut case);
        assert_eq!(actual, case.expected, "F17 case {index}");
    }
}

struct T16ProfileRow {
    profile: TextProfile,
    input: &'static str,
    retained: &'static str,
    exact_length: u64,
    stopped_limits: ValueLimits,
    stopped: (LimitKind, u64, u64),
}

/// The kernel refuses `outcome` as outside the text length domain.
fn is_length_refusal(outcome: &Outcome<filament_exact::Text>) -> bool {
    matches!(
        outcome,
        Outcome::Stopped(Stop::Semantic(SemanticStop::Refused(
            Refusal::TextLengthOutOfDomain { .. }
        )))
    )
}

/// `outcome` is the value-limit stop `(setting, bound, exact needed size)`.
fn is_value_limit(
    outcome: &Outcome<filament_exact::Text>,
    (limit_kind, bound, needed): (LimitKind, u64, u64),
) -> bool {
    matches!(
        outcome,
        Outcome::Stopped(Stop::ValueLimit { limit, bound: actual_bound, needed: actual_needed })
            if *limit == limit_kind
                && *actual_bound == bound
                && *actual_needed == Needed::Exact(needed)
    )
}

#[trace("FSpec-FR-141-AC-4", "FSpec-FR-141-AC-6", "FSpec-TC-186")]
#[test]
fn t16_direct_text_type_admission_covers_each_profile_boundary() {
    use LimitKind::{NormalizedScalars, TextInputBytes as InputBytes, TextScalars};
    use TextProfile::{BinaryUtf8, Nfc, Nfd, Nfkc, Nfkd, UnicodeScalars};

    let rows = [
        T16ProfileRow {
            profile: UnicodeScalars,
            input: "e\u{301}",
            retained: "e\u{301}",
            exact_length: 2,
            stopped_limits: ValueLimits {
                text_scalars: 1,
                ..UNLIMITED
            },
            stopped: (TextScalars, 1, 2),
        },
        T16ProfileRow {
            profile: Nfc,
            input: "ab",
            retained: "ab",
            exact_length: 2,
            stopped_limits: ValueLimits {
                normalized_scalars: 1,
                ..UNLIMITED
            },
            stopped: (NormalizedScalars, 1, 2),
        },
        T16ProfileRow {
            profile: Nfd,
            input: "é",
            retained: "e\u{301}",
            exact_length: 2,
            stopped_limits: ValueLimits {
                normalized_scalars: 1,
                ..UNLIMITED
            },
            stopped: (NormalizedScalars, 1, 2),
        },
        T16ProfileRow {
            profile: Nfkc,
            input: "ﬃ",
            retained: "ffi",
            exact_length: 3,
            stopped_limits: ValueLimits {
                normalized_scalars: 2,
                ..UNLIMITED
            },
            stopped: (NormalizedScalars, 2, 3),
        },
        T16ProfileRow {
            profile: Nfkd,
            input: "é",
            retained: "e\u{301}",
            exact_length: 2,
            stopped_limits: ValueLimits {
                normalized_scalars: 1,
                ..UNLIMITED
            },
            stopped: (NormalizedScalars, 1, 2),
        },
        T16ProfileRow {
            profile: BinaryUtf8,
            input: "é",
            retained: "é",
            exact_length: 2,
            stopped_limits: ValueLimits {
                text_input_bytes: 1,
                ..UNLIMITED
            },
            stopped: (InputBytes, 1, 2),
        },
    ];

    for row in rows {
        let payload = payload(row.input);
        let refused_type = TextType::new(1, 1, row.profile).expect("valid bounded Text type");
        assert!(
            is_length_refusal(&admit_text(
                &payload,
                &refused_type,
                &kernel::bounds(),
                &kernel::storage()
            )),
            "{:?}",
            row.profile
        );

        let exact_type = TextType::new(row.exact_length, row.exact_length, row.profile)
            .expect("exact-bound Text type");
        let Outcome::Completed(text) =
            admit_text(&payload, &exact_type, &kernel::bounds(), &kernel::storage())
        else {
            panic!("exact-bound {:?} text is admitted", row.profile);
        };
        assert_eq!(profile_length(&text), row.exact_length, "{:?}", row.profile);
        assert_eq!(text.retained(), row.retained, "{:?}", row.profile);

        assert!(
            is_value_limit(
                &admit_text(
                    &payload,
                    &exact_type,
                    &route::bounds_of(row.stopped_limits),
                    &kernel::storage()
                ),
                row.stopped
            ),
            "{:?}",
            row.profile
        );
    }

    // The row's own limits: each profile refuses the length bound under the
    // limits, then stops at the named setting once it is one short.
    let limits = |text_input_bytes, text_scalars, normalized_scalars| ValueLimits {
        text_input_bytes,
        text_scalars,
        normalized_scalars,
        value_occurrences: 1,
        ..UNLIMITED
    };
    let legs = [
        (
            Nfd,
            "e\u{301}",
            limits(3, 2, 2),
            limits(3, 2, 1),
            (NormalizedScalars, 1, 2),
        ),
        (
            UnicodeScalars,
            "e\u{301}",
            limits(3, 2, 0),
            limits(3, 1, 0),
            (TextScalars, 1, 2),
        ),
        (
            BinaryUtf8,
            "\u{e9}",
            // T16 keeps the earlier legs' `text_scalars: 2` and
            // `normalized_scalars: 0`, and sets only `text_input_bytes`.
            limits(2, 2, 0),
            limits(1, 2, 0),
            (InputBytes, 1, 2),
        ),
    ];
    for (profile, input, roomy, short, stopped) in legs {
        let payload = payload(input);
        let ty = TextType::new(1, 1, profile).expect("valid bounded Text type");
        assert!(
            is_length_refusal(&admit_text(
                &payload,
                &ty,
                &route::bounds_of(roomy),
                &kernel::storage()
            )),
            "{profile:?}"
        );
        assert!(
            is_value_limit(
                &admit_text(&payload, &ty, &route::bounds_of(short), &kernel::storage()),
                stopped
            ),
            "{profile:?}"
        );
    }
}

accounting_source_vectors!("FSpec-FR-140-AC-6", "FSpec-TC-185"; d09_source_accounting=>"D09", d14_source_accounting=>"D14", d15_source_accounting=>"D15", d16_source_accounting=>"D16", d17_source_accounting=>"D17", d20_source_accounting=>"D20", d21_source_accounting=>"D21", d22_source_accounting=>"D22", d23_source_accounting=>"D23");
#[derive(Debug, PartialEq, Eq)]
enum MemberQualificationStatus {
    SourceExpressible,
    DirectTextAdmission,
    NonQualification {
        ac: &'static str,
        reason: &'static str,
    },
}

fn member_qualification_status(id: &str) -> MemberQualificationStatus {
    if id == "T16" {
        MemberQualificationStatus::DirectTextAdmission
    } else if id == "D19" {
        MemberQualificationStatus::NonQualification {
            ac: "FSpec-FR-140-AC-5",
            reason: "The pinned vector admits a Decimal boundary value whose nonzero coefficient at maximum scale cannot be formed as an FSL source value: the contextual literal is rejected as ill_typed/type-mismatch before evaluation, and passing the evaluator value through CheckedPackage::call is rejected as WrongValueKind.",
        }
    } else {
        MemberQualificationStatus::SourceExpressible
    }
}
accounting_source_vectors!("FSpec-FR-141-AC-6", "FSpec-TC-186"; t11_source_accounting=>"T11", t14_source_accounting=>"T14");
accounting_source_vectors!("FSpec-FR-141-AC-5", "FSpec-TC-186"; t15_source_accounting=>"T15");
accounting_source_vectors!("FSpec-FR-147-AC-6", "FSpec-TC-192"; div08_source_accounting=>"DIV-08", div10_source_accounting=>"DIV-10", div11_source_accounting=>"DIV-11", div13_source_accounting=>"DIV-13");
accounting_source_vectors!("FR-397-AC-28", "FSpec-TC-193"; f17_source_accounting=>"F17");
accounting_source_vectors!("FSpec-FR-148-AC-6", "FSpec-TC-193"; f18_source_accounting=>"F18", f19_source_accounting=>"F19", f22_source_accounting=>"F22", f30_source_accounting=>"F30");
accounting_source_vectors!("FSpec-FR-148-AC-8", "FSpec-TC-193"; f21_source_accounting=>"F21");
accounting_source_vectors!("FR-397-AC-27", "FSpec-TC-193"; f33_source_accounting=>"F33");
accounting_source_vectors!("FSpec-FR-148-AC-8", "FSpec-TC-193"; f20_source_accounting=>"F20", f26_source_accounting=>"F26");
accounting_source_vectors!("FSpec-FR-148-AC-6", "FSpec-TC-193"; f23_source_accounting=>"F23", f29_source_accounting=>"F29");
accounting_source_vectors!("FR-397-AC-27", "FSpec-TC-193"; f24_source_accounting=>"F24", f25_source_accounting=>"F25", f27_source_accounting=>"F27", f28_source_accounting=>"F28", f31_source_accounting=>"F31");
accounting_source_vectors!("FSpec-FR-142-AC-7", "FSpec-TC-187"; u10_source_accounting=>"U10", u15_source_accounting=>"U15", u16_source_accounting=>"U16", u17_source_accounting=>"U17", u18_source_accounting=>"U18", u19_source_accounting=>"U19", u20_source_accounting=>"U20", u22_source_accounting=>"U22", u23_source_accounting=>"U23", u24_source_accounting=>"U24", u25_source_accounting=>"U25", u26_source_accounting=>"U26", u27_source_accounting=>"U27", u28_source_accounting=>"U28", u29_source_accounting=>"U29");
accounting_source_vectors!("FR-093-AC-58", "FSpec-TC-187"; u13_source_accounting=>"U13", u21_source_accounting=>"U21");
accounting_source_vectors!("FSpec-FR-142-AC-2", "FSpec-TC-187"; u14_source_accounting=>"U14");

/// Every QSL-3060 member has an explicit source status. Each scalar-limits
/// member's cases assert a literal result. F23/F29
/// have no ScalarLimitsV1 tuple in their pinned rows, so their source result
/// is qualified without a synthetic budget tuple.
#[trace(
    "FSpec-TC-185",
    "FSpec-TC-186",
    "FSpec-TC-187",
    "FSpec-TC-192",
    "FSpec-TC-193"
)]
#[test]
fn qsl3060_members_have_explicit_source_qualification_status() {
    let members = [
        "D09", "D14", "D15", "D16", "D17", "D19", "D20", "D21", "D22", "D23", "T11", "T14", "T15",
        "T16", "U10", "U13", "U14", "U15", "U16", "U17", "U18", "U19", "U20", "U21", "U22", "U23",
        "U24", "U25", "U26", "U27", "U28", "U29", "DIV-08", "DIV-10", "DIV-11", "DIV-13", "F17",
        "F18", "F19", "F20", "F21", "F22", "F23", "F24", "F25", "F26", "F27", "F28", "F29", "F30",
        "F31", "F33",
    ];
    let tuple_members = [
        "D09", "D14", "D15", "D16", "D17", "D20", "D21", "D22", "D23", "T11", "T14", "T15", "U10",
        "U13", "U14", "U15", "U16", "U17", "U18", "U19", "U20", "U21", "U22", "U23", "U24", "U26",
        "U27", "U28", "U29", "DIV-08", "DIV-10", "DIV-11", "DIV-13", "F17", "F18", "F19", "F20",
        "F21", "F22", "F24", "F25", "F26", "F27", "F28", "F30", "F31", "F33",
    ];
    for id in members {
        match member_qualification_status(id) {
            MemberQualificationStatus::NonQualification { ac, reason } => {
                assert_eq!(id, "D19");
                assert_eq!(ac, "FSpec-FR-140-AC-5");
                assert!(reason.contains("WrongValueKind"));
                assert!(source_cases(vector(id)).is_none());
            }
            MemberQualificationStatus::DirectTextAdmission => {
                assert_eq!(id, "T16");
                assert!(source_cases(vector(id)).is_none());
            }
            MemberQualificationStatus::SourceExpressible => {
                let cases = source_cases(vector(id)).unwrap_or_else(|| {
                    panic!("{id} lacks a source adapter or non-qualification status")
                });
                if tuple_members.contains(&id) {
                    assert!(
                        cases.iter().any(|case| case.limits != UNLIMITED),
                        "{id} has a case under the row's value limits"
                    );
                }
            }
        }
    }
}

/// TC-187 U06, U11a, U11c, U11d and U11i: each row's refusal retains the
/// declarations the row names, in its adapted source.
#[trace("FSpec-FR-142-AC-16", "FSpec-TC-187")]
#[test]
fn unit_graph_rows_retain_the_names_the_standard_states() {
    let qsl3309_parser_context = fsl_cst::ParserContext::new();
    use TopologyRetained::{Scale, TargetName};
    let dimension = |name: &str| TopologyRetained::Dimension {
        name: name.to_owned(),
        key: None,
    };
    let unit = |name: &str| TopologyRetained::Unit {
        name: name.to_owned(),
        key: None,
    };
    let zero = || {
        kernel::built(filament_exact::StorageBox::admitted(
            kernel::whole(Integer::zero()),
            &kernel::bounds(),
            &kernel::storage(),
        ))
    };
    for (id, expected) in [
        ("U11g2", vec![dimension("L"), unit("m3")]),
        ("U11g4", vec![dimension("L"), unit("m4")]),
        ("U06", vec![unit("zero"), Scale(zero())]),
        ("U11a", vec![dimension("L"), unit("m"), unit("m_alt")]),
        ("U11c", vec![unit("x"), TargetName("nothing".to_owned())]),
        (
            "U11d",
            vec![
                unit("cm"),
                TargetName("s".to_owned()),
                dimension("L"),
                dimension("T"),
            ],
        ),
        ("U11i", vec![unit("a"), TargetName("nothing".to_owned())]),
    ] {
        match id {
            "U11g2" => assert!(vector(id)
                .expected
                .contains("retaining `L` and `m3` (Vol's map is `L^3`)")),
            "U11g4" => assert!(vector(id)
                .expected
                .contains("retaining `L` and `m4` (Vol's map is `L^4`)")),
            _ => {}
        }
        let cases = unit_cases(vector(id)).expect("the row has a unit adapter");
        let [case] = cases.as_slice() else {
            panic!("{id}: one unit graph");
        };
        let source = format!(
            "language \"ix:native\" edition \"1-draft\";\n\
             profile v = \"filament.value.complete/v1\";\n{}",
            case.declarations
        );
        let parsed = fsl_cst::parse(
            &qsl3309_parser_context,
            fsl_foundation::SourceIdentity::new("qualification", "unit-names"),
            "vector.native",
            source.as_bytes(),
            fsl_cst::SyntaxLimits::default(),
        )
        .expect("source intake");
        assert!(parsed.is_admissible(), "{id}: {:?}", parsed.diagnostics());
        let refusal = kernel::assemble(
            parsed.source().reference().clone(),
            "qualification-source".to_owned(),
            fsl_forms::build_unit(&parsed).expect("forms of admitted source"),
            Vec::new(),
            Vec::new(),
        )
        .map(|_| ())
        .expect_err("the row's unit graph refuses");
        let first = refusal.errors().first().expect("an assembly refusal");
        if matches!(id, "U11g2" | "U11g4") {
            let (dimension_name, unit_name) = match id {
                "U11g2" => ("L", "m3"),
                "U11g4" => ("L", "m4"),
                _ => unreachable!(),
            };
            assert!(
                matches!(
                    &first.cause,
                    AssemblyCause::UnanchoredBaseDimension { dimension, unit }
                        if dimension == dimension_name && unit == unit_name
                ),
                "{id}: expected the specified base-dimension refusal, found {:?}",
                first.cause
            );
            assert_eq!(
                first.cause.catalog_code().to_string(),
                "missing_declaration/missing-name",
                "{id}"
            );
            assert_eq!(
                &source[first.span.start..first.span.end],
                dimension_name,
                "{id}"
            );
        } else {
            let AssemblyCause::UnitGraphTopology { retained, .. } = &first.cause else {
                panic!("{id}: a unit-graph refusal, not {:?}", first.cause);
            };
            assert_eq!(retained, &expected, "{id}");
        }
    }
}

#[trace("FSpec-TC-185", "FR-093-AC-56")]
#[test]
fn source_runner_applies_the_case_limits_to_the_call() {
    let rational = |n: i64, d: i64| {
        Value::Rational(kernel::built(kernel::rational(
            Integer::from(n),
            Integer::from(d),
        )))
    };
    let mut case = limited_function_with(
        "Decimal[0, 100; 2, 2; nearest-even]",
        "q: Rational[0, 2; 1, 3]",
        "convert<Decimal[0, 100; 2, 2; nearest-even]>(q)",
        vec![rational(2_i64, 3_i64)],
        ValueLimits {
            integer_bits: 9,
            decimal_digits: 3,
            scale_expansion: 2,
            value_occurrences: 2,
            ..UNLIMITED
        },
        Expected::Decimal {
            value: normalized(67_i64, 2),
            losses: vec![DecimalLoss {
                numerator: int(2_i64),
                denominator: int(3_i64),
                coefficient: int(67_i64),
                scale: 2,
                mode: "nearest-even".to_owned(),
            }],
        },
    );
    let actual = observed(&mut case);
    assert_eq!(actual, case.expected);
}

#[trace("FSpec-FR-140-AC-8", "FSpec-TC-185")]
#[test]
fn d13_source_form_refuses_at_type_check() {
    compare(vector("D13")).unwrap_or_else(|failure| panic!("D13: {failure}"));
}

#[trace("FSpec-FR-140-AC-8", "FSpec-TC-185")]
#[test]
fn d18_source_form_refuses_at_type_check() {
    compare(vector("D18")).unwrap_or_else(|failure| panic!("D18: {failure}"));
}

#[trace("FSpec-FR-140-AC-8", "FSpec-TC-185")]
#[test]
fn d28_checks_both_source_refusals_and_the_admitted_counterpart() {
    let cases = source_cases(vector("D28")).expect("D28 has a source adapter");
    assert_eq!(cases.len(), 3);
    for refusal in &cases[..2] {
        assert!(matches!(
            &refusal.expected,
            Expected::Refused { code, cause }
                if code == "ill_typed" && cause.as_deref() == Some("type-mismatch")
        ));
    }
    assert!(matches!(&cases[2].expected, Expected::Decimal { .. }));
    compare(vector("D28")).unwrap_or_else(|failure| panic!("D28: {failure}"));
}

#[trace("FSpec-TC-185")]
#[test]
fn an_altered_standard_expectation_reports_the_vector_identity() {
    let mut altered = *vector("D02");
    altered.expected = "exact `(999,0)` with no loss";
    let mismatch =
        compare(&altered).expect_err("real evaluator disagrees with altered expectation");
    assert!(mismatch.starts_with("TC-185:D02[0]"), "{mismatch}");
    assert!(mismatch.contains("999"), "{mismatch}");
}

/// The number of vectors the pinned standard publishes.
const PUBLISHED_VECTORS: usize = 172;

/// Tests in one source file that run all or part of a published row.
struct Evidence {
    source: &'static str,
    tests: &'static [&'static str],
}

/// [`Evidence`] naming tests of the file at a repository-relative path.
macro_rules! evidence {
    ($path:literal: $($test:ident),+) => {
        Evidence {
            source: include_str!(concat!("../../../", $path)),
            tests: &[$(stringify!($test)),+],
        }
    };
}

/// The status of a published vector that this harness's adapter does not by
/// itself complete. A vector with an adapter and no status here is complete.
enum Status {
    /// Named tests complete the row, alone or beside an adapter here.
    Elsewhere(&'static [Evidence]),
    /// The normative expected result runs, while an implementation difference
    /// is owned by a linked defect ticket and retained as a deviation.
    Deviation {
        evidence: &'static [Evidence],
        ticket: &'static str,
    },
    /// No test runs the row.
    NotRun {
        reason: &'static str,
        owner: &'static str,
    },
}

const PACKAGE_UNIT_ROWS: &[Evidence] = &[evidence!(
    "fsl-eval/tests/it/qualification_vectors_from_packages.rs":
    imported_unit_rows_match_the_published_u11r_through_u11u_outcomes
)];
const PACKAGE_TURN_ROWS: &[Evidence] = &[evidence!(
    "fsl-eval/tests/it/qualification_vectors_from_packages.rs":
    imported_dimension_turns_match_u11y_and_u11z1_u11z2
)];
const WIRE_CLOSURE_ROWS: &[Evidence] = &[evidence!(
    "fsl-eval/tests/it/qualification_vectors_from_packages.rs":
    integer_division_wire_closure_rows_match_div03_and_div09
)];
const UNIT_CYCLE_ROWS: &[Evidence] = &[evidence!(
    "fsl-eval/tests/it/unit_diagnostic_vectors.rs":
    u11b_f_l_adapt_cycle_vectors_to_the_authored_diagnostics
)];
const NAMED_UNIT_ROWS: &[Evidence] = &[evidence!(
    "fsl-eval/tests/it/qualification_vectors_from_source.rs":
    unit_graph_rows_retain_the_names_the_standard_states
)];
const FIRST_DEFECT_ROWS: &[Evidence] = &[evidence!(
    "fsl-semantics-check/src/check/assemble/tests.rs":
    the_first_defect_is_the_earliest_row_unit_and_node
)];
const DIMENSION_TERM_ROWS: &[Evidence] = &[evidence!(
    "fsl-semantics-check/src/check/assemble/tests.rs":
    step_minus_one_checks_a_dimensions_own_terms_before_its_units
)];
const REACHED_DEFECT_ROWS: &[Evidence] = &[evidence!(
    "fsl-semantics-check/src/check/assemble/tests.rs":
    a_dimension_reaching_a_defect_runs_its_own_unit_rows_first
)];
const CROSS_DECLARATION_ROWS: &[Evidence] = &[evidence!(
    "fsl-eval/tests/it/qualification_enum_rows.rs":
    t07_t09_cross_declaration_members_are_ill_typed,
    t09_changed_enum_owner_is_a_distinct_identity
)];
const ZERO_AND_NAN_ROWS: &[Evidence] = &[evidence!(
    "fsl-eval/tests/it/float_callables.rs":
    f01_f02_f02b_zeros_and_nans_separate_equality_order_and_identity
)];

const STATUSES: &[(TestCase, &str, Status)] = &[
    (
        TestCase::Tc185,
        "D01",
        Status::Elsewhere(&[evidence!(
            "fsl-eval/tests/it/decimal_source_forms.rs":
            d01_equal_literals_retain_both_source_pairs
        )]),
    ),
    (
        TestCase::Tc185,
        "D19",
        Status::Elsewhere(&[evidence!(
            "fsl-eval/tests/it/decimal_source_forms.rs":
            d19_maximum_scale_boundary_has_no_source_or_call_form
        )]),
    ),
    (
        TestCase::Tc185,
        "D24",
        Status::Elsewhere(&[evidence!(
            "fsl-eval/tests/it/decimal_source_forms.rs":
            d24_a_rational_converts_to_a_decimal_as_the_division_at_the_target_scale,
            d24_has_no_literal_division_form_into_the_target_type
        )]),
    ),
    (
        TestCase::Tc185,
        "D25",
        Status::Elsewhere(&[evidence!(
            "fsl-eval/tests/it/decimal_source_forms.rs":
            the_six_d25_expressions_check_or_refuse_as_the_criterion_states,
            d25_admitted_literal_runs_at_the_peer_type_p
        )]),
    ),
    (
        TestCase::Tc185,
        "D26",
        Status::Elsewhere(&[evidence!(
            "fsl-eval/tests/it/decimal_source_forms.rs":
            d26_a_member_literal_multiplies_at_its_retained_representation
        )]),
    ),
    (
        TestCase::Tc185,
        "D27",
        Status::Elsewhere(&[evidence!(
            "fsl-eval/tests/it/decimal_source_forms.rs":
            d27_a_member_literal_divides_with_the_divisor_side_expansion
        )]),
    ),
    (
        TestCase::Tc186,
        "T06",
        Status::Elsewhere(&[evidence!(
            "tests/it/text_enum_identity.rs":
            t06_t06b_utf8_reader_refuses_invalid_bytes_and_payloads_keep_provenance
        )]),
    ),
    (
        TestCase::Tc186,
        "T06b",
        Status::Elsewhere(&[evidence!(
            "fsl-eval/tests/it/native_literals.rs":
            text_literals_keep_their_source_spelling_as_provenance,
            raw_escaped_and_runtime_text_compare_equal
        )]),
    ),
    (
        TestCase::Tc186,
        "T07",
        Status::Elsewhere(CROSS_DECLARATION_ROWS),
    ),
    (
        TestCase::Tc186,
        "T08",
        Status::Elsewhere(&[evidence!(
            "fsl-eval/tests/it/qualification_enum_rows.rs":
            t08_ordering_uses_only_an_ordered_enum
        )]),
    ),
    (
        TestCase::Tc186,
        "T09",
        Status::Elsewhere(CROSS_DECLARATION_ROWS),
    ),
    (
        TestCase::Tc186,
        "T10",
        Status::Elsewhere(&[evidence!(
            "fsl-eval/tests/it/qualification_enum_rows.rs":
            t10_text_profiles_remain_distinct_types
        )]),
    ),
    (
        TestCase::Tc186,
        "T16",
        Status::Elsewhere(&[evidence!(
            "fsl-eval/tests/it/qualification_vectors_from_source.rs":
            t16_direct_text_type_admission_covers_each_profile_boundary
        )]),
    ),
    (
        TestCase::Tc187,
        "U02",
        Status::Elsewhere(&[evidence!(
            "fsl-semantics/tests/it/quantities.rs":
            u02_dimension_maps_normalize,
            a_normalized_derived_dimension_keeps_its_declared_conversion_boundary
        )]),
    ),
    (TestCase::Tc187, "U06", Status::Elsewhere(NAMED_UNIT_ROWS)),
    (
        TestCase::Tc187,
        "U09",
        Status::Elsewhere(&[evidence!(
            "fsl-eval/tests/it/qualification_vectors_from_packages.rs":
            values_from_distinct_package_dimensions_match_u36
        )]),
    ),
    (TestCase::Tc187, "U11a", Status::Elsewhere(NAMED_UNIT_ROWS)),
    (TestCase::Tc187, "U11b", Status::Elsewhere(UNIT_CYCLE_ROWS)),
    (TestCase::Tc187, "U11c", Status::Elsewhere(NAMED_UNIT_ROWS)),
    (TestCase::Tc187, "U11d", Status::Elsewhere(NAMED_UNIT_ROWS)),
    (
        TestCase::Tc187,
        "U11e",
        Status::Elsewhere(&[evidence!(
            "fsl-eval/tests/it/unit_diagnostic_vectors.rs":
            u11e_both_vector_scales_adapt_to_the_same_exact_source_diagnostic
        )]),
    ),
    (TestCase::Tc187, "U11f", Status::Elsewhere(UNIT_CYCLE_ROWS)),
    (
        TestCase::Tc187,
        "U11h",
        Status::Elsewhere(FIRST_DEFECT_ROWS),
    ),
    (TestCase::Tc187, "U11i", Status::Elsewhere(NAMED_UNIT_ROWS)),
    (
        TestCase::Tc187,
        "U11j",
        Status::Elsewhere(&[evidence!(
            "fsl-eval/tests/it/unit_diagnostic_vectors.rs":
            u11j_adapts_both_roots_and_preserves_the_first_defect
        )]),
    ),
    (
        TestCase::Tc187,
        "U11k",
        Status::Elsewhere(&[evidence!(
            "fsl-eval/tests/it/unit_diagnostic_vectors.rs":
            u11k_adapts_the_earlier_cycle_before_the_later_zero_scale
        )]),
    ),
    (
        TestCase::Tc187,
        "U11g1",
        Status::Elsewhere(&[evidence!(
            "fsl-semantics-check/src/check/assemble/tests.rs":
            the_base_dimension_rule_refuses_an_unanchored_base_dimension
        )]),
    ),
    (TestCase::Tc187, "U11g2", Status::Elsewhere(NAMED_UNIT_ROWS)),
    (TestCase::Tc187, "U11g4", Status::Elsewhere(NAMED_UNIT_ROWS)),
    (TestCase::Tc187, "U11l", Status::Elsewhere(UNIT_CYCLE_ROWS)),
    (
        TestCase::Tc187,
        "U11m",
        Status::Elsewhere(&[evidence!(
            "fsl-eval/tests/it/unit_diagnostic_vectors.rs":
            u11m_adapts_both_dimension_orders_and_their_diagnostic_payloads
        )]),
    ),
    (
        TestCase::Tc187,
        "U11n",
        Status::Elsewhere(DIMENSION_TERM_ROWS),
    ),
    (
        TestCase::Tc187,
        "U11o",
        Status::Elsewhere(DIMENSION_TERM_ROWS),
    ),
    (
        TestCase::Tc187,
        "U11p",
        Status::Elsewhere(DIMENSION_TERM_ROWS),
    ),
    (
        TestCase::Tc187,
        "U11q",
        Status::Elsewhere(&[evidence!(
            "fsl-eval/tests/it/unit_diagnostic_vectors.rs":
            u11q_adapts_each_document_order_and_reports_its_first_defect
        )]),
    ),
    (
        TestCase::Tc187,
        "U11r",
        Status::Elsewhere(PACKAGE_UNIT_ROWS),
    ),
    (
        TestCase::Tc187,
        "U11s",
        Status::Elsewhere(PACKAGE_UNIT_ROWS),
    ),
    (
        TestCase::Tc187,
        "U11t",
        Status::Elsewhere(PACKAGE_UNIT_ROWS),
    ),
    (
        TestCase::Tc187,
        "U11u",
        Status::Elsewhere(PACKAGE_UNIT_ROWS),
    ),
    (
        TestCase::Tc187,
        "U11w",
        Status::Elsewhere(DIMENSION_TERM_ROWS),
    ),
    (
        TestCase::Tc187,
        "U11x",
        Status::Elsewhere(REACHED_DEFECT_ROWS),
    ),
    (
        TestCase::Tc187,
        "U11y",
        Status::Elsewhere(PACKAGE_TURN_ROWS),
    ),
    (
        TestCase::Tc187,
        "U11z1",
        Status::Elsewhere(PACKAGE_TURN_ROWS),
    ),
    (
        TestCase::Tc187,
        "U11z2",
        Status::Elsewhere(PACKAGE_TURN_ROWS),
    ),
    (
        TestCase::Tc187,
        "U11z3",
        Status::Elsewhere(REACHED_DEFECT_ROWS),
    ),
    (
        TestCase::Tc187,
        "U30",
        Status::Elsewhere(&[evidence!(
            "fsl-eval/tests/it/qualification_vectors_from_packages.rs":
            source_quantity_literals_match_u30_and_do_not_charge_unit_edges
        )]),
    ),
    (
        TestCase::Tc187,
        "U31",
        Status::Elsewhere(&[evidence!(
            "fsl-semantics-check/src/check/assemble/tests.rs":
            a_quantity_result_checks_and_a_converted_result_of_another_unit_is_a_mismatch
        )]),
    ),
    (
        TestCase::Tc187,
        "U32",
        Status::Deviation {
            evidence: &[
                evidence!(
                    "fsl-semantics-check/src/check/assemble/tests.rs":
                    a_unit_and_a_record_share_a_name_and_two_units_do_not,
                    a_declaration_named_quantity_is_invalid_syntax
                ),
                evidence!(
                    "fsl-eval/tests/it/qualification_vectors_from_packages.rs":
                    duplicate_unit_quantity_type_use_reports_u32_ambiguity
                ),
            ],
            ticket: "QSL-3834",
        },
    ),
    (
        TestCase::Tc187,
        "U33",
        Status::Elsewhere(&[evidence!(
            "fsl-semantics/tests/it/unit_typed_members.rs":
            quantity_types_check_in_every_position_over_the_one_unit_node
        )]),
    ),
    (
        TestCase::Tc187,
        "U34",
        Status::Elsewhere(&[evidence!(
            "fsl-eval/tests/it/qualification_vectors_from_packages.rs":
            same_spelled_package_units_keep_their_identity_in_u34
        )]),
    ),
    (
        TestCase::Tc187,
        "U35",
        Status::Deviation {
            evidence: &[evidence!(
                "fsl-eval/tests/it/qualification_vectors_from_packages.rs":
                imported_dimensions_from_two_packages_match_u35
            )],
            ticket: "QSL-3833",
        },
    ),
    (
        TestCase::Tc187,
        "U36",
        Status::Elsewhere(&[evidence!(
            "fsl-eval/tests/it/qualification_vectors_from_packages.rs":
            values_from_distinct_package_dimensions_match_u36
        )]),
    ),
    (
        TestCase::Tc187,
        "U37",
        Status::Elsewhere(&[evidence!(
            "fsl-eval/tests/it/qualification_vectors_from_packages.rs":
            dimension_equivalence_declarations_match_u37,
            derived_equivalence_and_cycle_legs_match_u37
        )]),
    ),
    (
        TestCase::Tc187,
        "U38",
        Status::Elsewhere(&[evidence!(
            "fsl-eval/tests/it/qualification_vectors_from_packages.rs":
            conversions_over_equivalent_dimensions_match_u38,
            equivalent_dimension_values_and_unit_edges_match_u38
        )]),
    ),
    (
        TestCase::Tc187,
        "U39",
        Status::Elsewhere(&[evidence!(
            "fsl-eval/tests/it/quantity_negation.rs":
            a_quantity_negation_evaluates_to_the_exact_negation_in_its_own_unit,
            a_negation_of_an_affine_or_non_quantity_operand_refuses_without_a_node
        )]),
    ),
    (
        TestCase::Tc187,
        "U40",
        Status::Elsewhere(&[evidence!(
            "fsl-eval/tests/it/qualification_vectors_from_packages.rs":
            root_ratios_across_three_packages_match_u40
        )]),
    ),
    (
        TestCase::Tc192,
        "DIV-01",
        Status::Elsewhere(&[evidence!(
            "fsl-eval/tests/it/source_call.rs":
            integer_division_zero_and_signed_minimum_remain_exact
        )]),
    ),
    (
        TestCase::Tc192,
        "DIV-03",
        Status::Elsewhere(WIRE_CLOSURE_ROWS),
    ),
    (
        TestCase::Tc192,
        "DIV-07",
        // Restore `Status::Elsewhere` with three credits when QSL-4148 returns
        // the held test: backend_division_rows_match_div07_and_div14 in
        // fsl-eval/tests/it/qualification_vectors_from_packages.rs,
        // requires_bound_division_items_route_to_no_target_in_both_runs in
        // tests/it/request_builder.rs, and
        // missing_division_bound_is_negotiated_and_skips_value_evaluation in
        // fsl-analyze/tests/it/value_validity.rs.
        Status::NotRun {
            reason: "the only test that ran negotiate_item to requires-bound and checked that evaluation is not invoked is compiled out (#[cfg(any())] in fsl-analyze/tests/it/value_validity.rs)",
            owner: "QSL-4148",
        },
    ),
    (
        TestCase::Tc192,
        "DIV-09",
        Status::Elsewhere(WIRE_CLOSURE_ROWS),
    ),
    (
        TestCase::Tc192,
        "DIV-14",
        Status::NotRun {
            reason: "needs a real cvc5 solver, which no lane host provides",
            owner: "QSL-3125",
        },
    ),
    (
        TestCase::Tc192,
        "DIV-17",
        Status::Elsewhere(&[evidence!(
            "tests/it/checked_package_state_core.rs":
            state_core_refuses_each_division_as_one_function_declaration,
            state_core_locates_live_and_dead_division_in_each_state_clause,
            complete_value_div17_preserves_results_and_operator_spans
        )]),
    ),
    (
        TestCase::Tc192,
        "DIV-18",
        Status::Elsewhere(&[
            evidence!(
                "tests/it/checked_package_state_core.rs":
                state_core_refuses_each_division_as_one_function_declaration,
                state_core_locates_live_and_dead_division_in_each_state_clause,
                clause_slash_refusals_locate_the_operator_under_each_profile
            ),
            evidence!(
                "fsl-eval/tests/it/source_call.rs":
                integer_slash_needs_complete_value_and_a_rational_result_type,
                complete_value_slash_promotes_integers_only_with_a_rational_context,
                state_only_and_complete_clause_slash_keep_the_rational_context_explicit
            ),
        ]),
    ),
    (TestCase::Tc193, "F01", Status::Elsewhere(ZERO_AND_NAN_ROWS)),
    (
        TestCase::Tc193,
        "F02b",
        Status::Elsewhere(ZERO_AND_NAN_ROWS),
    ),
    (
        TestCase::Tc193,
        "F04b",
        Status::Elsewhere(&[evidence!(
            "fsl-eval/tests/it/float_callables.rs":
            f04b_leftmost_nan_payload_is_kept_and_a_signaling_nan_raises_invalid
        )]),
    ),
    (
        TestCase::Tc193,
        "F05",
        Status::Elsewhere(&[evidence!(
            "fsl-eval/tests/it/float_callables.rs":
            f05_infinities_and_finite_extrema_follow_value_order
        )]),
    ),
    (
        TestCase::Tc193,
        "F11",
        Status::Elsewhere(&[evidence!(
            "fsl-eval/tests/it/float_callables.rs":
            f11_fused_multiply_add_rounds_once_unlike_multiply_then_add
        )]),
    ),
    (
        TestCase::Tc193,
        "F34",
        Status::NotRun {
            reason: "the workspace-grant legs need a per-call workspace grant below the exact-rational scratch on the source route; float_rounding.rs runs only the nearest-even 1.0 + 2^-53 leg",
            owner: "QSL-4939",
        },
    ),
    (
        TestCase::Tc193,
        "F35",
        Status::Elsewhere(&[evidence!(
            "fsl-eval/tests/it/float_callables.rs":
            ordering_and_equality_vectors_hold_at_both_widths
        )]),
    ),
];

/// Whether this harness has an adapter for `vector`.
fn adapted(vector: &QualificationVector) -> bool {
    source_cases(vector).is_some()
        || (vector.test_case == TestCase::Tc186 && matches!(vector.id, "T04" | "T05" | "T13"))
}

/// Whether `source` defines `name` as a test the test harness runs: a function
/// carrying `#[test]` that is neither ignored nor conditionally compiled.
fn is_running_test(source: &str, name: &str) -> bool {
    let signature = format!("fn {name}(");
    let mut attributes: Vec<String> = Vec::new();
    // Brackets an attribute spanning lines has yet to close.
    let mut open = 0;
    for line in source.lines().map(str::trim) {
        if open == 0 && (line.is_empty() || line.starts_with("//")) {
            continue;
        }
        if open > 0 || line.starts_with("#[") {
            if open == 0 {
                attributes.push(String::new());
            }
            if let Some(attribute) = attributes.last_mut() {
                attribute.push_str(line);
            }
            open = (open + line.matches('[').count()).saturating_sub(line.matches(']').count());
            continue;
        }
        if line.starts_with(&signature) {
            return attributes.iter().any(|attribute| attribute == "#[test]")
                && !attributes.iter().any(|attribute| {
                    attribute.starts_with("#[ignore") || attribute.starts_with("#[cfg")
                });
        }
        attributes.clear();
    }
    false
}

/// Each named test that its file does not define as a running test.
fn missing_evidence(identity: &str, evidence: &[Evidence]) -> Vec<String> {
    evidence
        .iter()
        .flat_map(|file| {
            file.tests
                .iter()
                .filter(|test| !is_running_test(file.source, test))
        })
        .map(|test| format!("{identity}: the named test {test} is not a running test"))
        .collect()
}

const CREDIT_CONTROL: &str = r#"
#[allow(
    unused
)]
/// A test.
#[test]
fn runs() {}

#[test]
#[ignore = "not run"]
fn ignored() {}

#[allow(unused)]
fn helper() {}

// #[test]
fn commented_out() {}

#[cfg(any())]
#[test]
fn compiled_out() {}
"#;

/// A credited name counts only when it is a running test: an ignored,
/// conditionally compiled, helper or absent function is reported.
#[test]
fn a_credit_that_names_no_running_test_is_reported() {
    let evidence = [Evidence {
        source: CREDIT_CONTROL,
        tests: &[
            "runs",
            "ignored",
            "helper",
            "commented_out",
            "compiled_out",
            "absent",
        ],
    }];
    let reported = |test| format!("row: the named test {test} is not a running test");
    assert_eq!(
        missing_evidence("row", &evidence),
        [
            "ignored",
            "helper",
            "commented_out",
            "compiled_out",
            "absent"
        ]
        .map(reported)
    );
}

/// Runs every adapter, and holds every published vector to exactly one status.
#[test]
fn every_published_vector_has_an_explicit_source_qualification_status() {
    assert_eq!(
        QUALIFICATION_VECTORS.len(),
        PUBLISHED_VECTORS,
        "the pinned standard publishes a different set of vectors"
    );
    for (index, (test_case, id, _)) in STATUSES.iter().enumerate() {
        let published = QUALIFICATION_VECTORS
            .iter()
            .filter(|vector| vector.test_case == *test_case && vector.id == *id)
            .count();
        assert_eq!(published, 1, "{id} is not one published vector");
        assert!(
            STATUSES[..index]
                .iter()
                .all(|(other_case, other, _)| other_case != test_case || other != id),
            "{id} has two statuses"
        );
    }

    let mut failures = Vec::new();
    let mut complete = 0;
    let mut short = Vec::new();
    let mut deviations = Vec::new();
    for vector in QUALIFICATION_VECTORS {
        let identity = format!("{}:{}", vector.test_case.id(), vector.id);
        let runs_here = adapted(vector);
        if runs_here {
            match compare(vector) {
                Ok(0) => failures.push(format!("{identity}: the adapter yields no case")),
                Ok(_) => {}
                Err(failure) => failures.push(failure),
            }
        }
        let status = STATUSES
            .iter()
            .find(|(test_case, id, _)| *test_case == vector.test_case && *id == vector.id)
            .map(|(_, _, status)| status);
        match status {
            None if runs_here => complete += 1,
            None => failures.push(format!("{identity} has no qualification status")),
            Some(Status::Elsewhere(evidence)) => {
                failures.extend(missing_evidence(&identity, evidence));
                complete += 1;
            }
            Some(Status::Deviation { evidence, ticket }) => {
                failures.extend(missing_evidence(&identity, evidence));
                deviations.push(format!("{identity} deviation [{ticket}]"));
                complete += 1;
            }
            Some(Status::NotRun { reason, owner }) => {
                assert!(!runs_here, "{identity}: a row not run has an adapter");
                short.push(format!("{identity} not run [{owner}]: {reason}"));
            }
        }
    }
    assert!(failures.is_empty(), "{}", failures.join("\n"));
    assert_eq!(complete + short.len(), PUBLISHED_VECTORS);
    eprintln!(
        "{PUBLISHED_VECTORS} published vectors: {complete} complete, {} short, {} deviations\n{}\n{}",
        short.len(),
        deviations.len(),
        short.join("\n"),
        deviations.join("\n")
    );
    if std::env::var_os("FSL_FULL_SOURCE_QUALIFICATION").is_some() {
        assert!(
            short.is_empty(),
            "full source qualification is incomplete:\n{}",
            short.join("\n")
        );
    }
}
