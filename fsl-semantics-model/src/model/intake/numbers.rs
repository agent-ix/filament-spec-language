// SPDX-License-Identifier: AGPL-3.0-or-later
use crate::model::refusal::Inexact;
use filament_canonical::Node;
use fsl_foundation::diagnostic::JsonPointer;
use ix_trace_rs::implements;

#[path = "neutral.rs"]
mod neutral;
pub use neutral::parse_neutral_document;

/// 2^53 in decimal: the largest magnitude up to which every whole number
/// has an exact IEEE 754 double, and so an exact RFC 8785 spelling.
const TWO_TO_THE_53: &[u8] = b"9007199254740992";

/// The exact value of a decimal number's text: `digits × 10^shift`, where
/// `digits` are its significant digits, with no leading and no trailing
/// zero. Read from an RFC 8259 number lexeme, or from the RFC 8785 spelling
/// of a double, in time linear in the text and with nothing
/// allocated. The exponent accumulates saturating at `u64::MAX`; a text is
/// far shorter than that, so a saturated exponent decides every comparison
/// as the exact one would.
struct Decimal<'t> {
    negative: bool,
    integer: &'t str,
    fraction: &'t str,
    /// Zeros before the first significant digit.
    leading: usize,
    /// The number of significant digits; zero for the value zero.
    significant: usize,
    shift: i128,
}

impl<'t> Decimal<'t> {
    #[ix_trace_rs::string_edge]
    fn of(text: &'t str) -> Self {
        let (negative, unsigned) = match text.strip_prefix('-') {
            Some(unsigned) => (true, unsigned),
            None => (false, text),
        };
        let (mantissa, exponent) = unsigned.split_once(['e', 'E']).unwrap_or((unsigned, ""));
        let (integer, fraction) = mantissa.split_once('.').unwrap_or((mantissa, ""));
        let digits = || integer.bytes().chain(fraction.bytes());
        let total = integer.len() + fraction.len();
        let leading = digits().take_while(|digit| *digit == b'0').count();
        let trailing = if leading == total {
            0
        } else {
            fraction
                .bytes()
                .rev()
                .chain(integer.bytes().rev())
                .take_while(|digit| *digit == b'0')
                .count()
        };
        let (exponent_negative, exponent) = match exponent.strip_prefix('-') {
            Some(magnitude) => (true, magnitude),
            None => (false, exponent.strip_prefix('+').unwrap_or(exponent)),
        };
        let magnitude = i128::from(exponent.bytes().fold(0u64, |value, digit| {
            value
                .saturating_mul(10)
                .saturating_add(u64::from(digit.saturating_sub(b'0')))
        }));
        let exponent = if exponent_negative {
            -magnitude
        } else {
            magnitude
        };
        Self {
            negative,
            integer,
            fraction,
            leading,
            significant: total - leading - trailing,
            shift: exponent - count(fraction.len()) + count(trailing),
        }
    }

    /// The significant digits, as ASCII bytes.
    fn digits(&self) -> impl Iterator<Item = u8> + '_ {
        self.integer
            .bytes()
            .chain(self.fraction.bytes())
            .skip(self.leading)
            .take(self.significant)
    }

    /// Whether the value is whole and its magnitude exceeds 2^53. Because
    /// the digits end in a non-zero digit, the value is whole exactly when
    /// `shift >= 0`, and then it has `significant + shift` digits.
    fn is_whole_beyond_2_53(&self) -> bool {
        if self.significant == 0 || self.shift < 0 {
            return false;
        }
        match (count(self.significant) + self.shift).cmp(&count(TWO_TO_THE_53.len())) {
            std::cmp::Ordering::Less => false,
            std::cmp::Ordering::Greater => true,
            // Equal lengths: the digits, then `shift` zeros, compared with
            // 2^53's digit by digit. `shift` is at most 16 here.
            std::cmp::Ordering::Equal => {
                let zeros = usize::try_from(self.shift).unwrap_or(usize::MAX);
                self.digits()
                    .chain(std::iter::repeat_n(b'0', zeros))
                    .cmp(TWO_TO_THE_53.iter().copied())
                    .is_gt()
            }
        }
    }

    /// Whether `self` and `other` denote the same exact value. Zero has no
    /// sign: `-0` and `0` are equal.
    fn same_value(&self, other: &Decimal<'_>) -> bool {
        if self.significant == 0 || other.significant == 0 {
            return self.significant == other.significant;
        }
        self.negative == other.negative
            && self.significant == other.significant
            && self.shift == other.shift
            && self.digits().eq(other.digits())
    }
}

/// `length`, a byte count of one text, as a wide signed integer.
fn count(length: usize) -> i128 {
    // A slice length is at most `isize::MAX`: lossless.
    i128::try_from(length).unwrap_or(i128::MAX)
}

/// Why `number` has no exact RFC 8785 spelling, or `None` when it has one
/// (FR-056). A whole value beyond ±2^53 is [`Inexact::Integer`], decided on
/// the text alone. Otherwise the number is exact when its text's value
/// equals the value of the shortest round-trip text of its nearest double,
/// the text RFC 8785 writes: `0.1`, `1.0`, `-0` and `5e-324` are exact,
/// `0.1000000000000000000001`, `9007199254740993.5` and the underflowing
/// `1e-400` are [`Inexact::Number`]. Both comparisons are exact decimal
/// reasoning over digits; no floating-point arithmetic decides either.
#[implements("FR-056-AC-13", "FR-056-AC-14")]
pub(super) fn inexactness(number: filament_canonical::Number<'_>) -> Option<Inexact> {
    number_lexeme_inexactness(number.text())
}

/// Classify a previously parsed RFC 8259 number lexeme for exact RFC 8785
/// representation, without importing a producer's JSON tree into semantics.
/// Whole values beyond ±2^53 take precedence over non-finite conversion.
#[implements("FR-056-AC-13", "FR-056-AC-14")]
pub fn number_lexeme_inexactness(lexeme: &str) -> Option<Inexact> {
    let written = Decimal::of(lexeme);
    if written.is_whole_beyond_2_53() {
        return Some(Inexact::Integer);
    }
    let Some(value) = lexeme.parse::<f64>().ok().filter(|value| value.is_finite()) else {
        return Some(Inexact::Number);
    };
    // The text filament-canonical writes for the double is RFC 8785's: the
    // shortest round-trip text, the closest of those and then the even digit
    // on a tie.
    let mut spelled = Spelled::default();
    let Ok(()) = filament_canonical::Writer::new(&mut spelled, filament_canonical::Limits::new(64))
        .number(value)
    else {
        return Some(Inexact::Number);
    };
    let exact = spelled
        .text()
        .is_some_and(|text| written.same_value(&Decimal::of(text)));
    (!exact).then_some(Inexact::Number)
}

/// A [`filament_canonical::Sink`] holding one number's RFC 8785 text: at most 25
/// bytes, so it needs no allocation.
#[derive(Default)]
struct Spelled {
    bytes: [u8; 32],
    length: usize,
}

impl Spelled {
    fn text(&self) -> Option<&str> {
        std::str::from_utf8(self.bytes.get(..self.length)?).ok()
    }
}

impl filament_canonical::Sink for Spelled {
    fn write_bytes(&mut self, bytes: &[u8]) -> Result<(), filament_canonical::Error> {
        let end = self.length + bytes.len();
        let room =
            self.bytes
                .get_mut(self.length..end)
                .ok_or(filament_canonical::Error::Internal {
                    invariant: "a number's RFC 8785 text fits 32 bytes",
                })?;
        room.copy_from_slice(bytes);
        self.length = end;
        Ok(())
    }
}

/// The RFC 6901 pointer, the reason and the lexeme of the first number of
/// `root`, in document order, that has no exact RFC 8785 spelling
/// ([`inexactness`]); `None` when every number has one. Walked over an
/// explicit heap stack, so a document of any depth is walked on any thread
/// stack.
pub(crate) fn first_inexact_number(
    root: filament_canonical::NodeRef<'_>,
) -> Option<(JsonPointer, Inexact, &str)> {
    /// How a value is reached from the container holding it.
    enum Step<'d> {
        Member(&'d str),
        Element(usize),
    }
    /// The values of one open container not yet walked.
    enum Children<'d> {
        Items(std::iter::Enumerate<filament_canonical::Items<'d>>),
        Members(filament_canonical::Members<'d>),
    }
    // Each open container, with the step that reached it (`None` for the
    // root).
    let mut open: Vec<(Option<Step<'_>>, Children<'_>)> = Vec::new();
    let mut next = Some((None, root));
    loop {
        if let Some((step, value)) = next.take() {
            match value.node() {
                Node::Number(number) => {
                    if let Some(inexact) = inexactness(number) {
                        let steps = open.iter().filter_map(|(step, _)| step.as_ref());
                        let pointer = steps.chain(step.as_ref()).fold(
                            JsonPointer::root(),
                            |pointer, step| match step {
                                Step::Member(name) => pointer.key(name),
                                Step::Element(index) => pointer.key(&index.to_string()),
                            },
                        );
                        return Some((pointer, inexact, number.text()));
                    }
                }
                Node::Array(items) => open.push((step, Children::Items(items.enumerate()))),
                Node::Object(members) => open.push((step, Children::Members(members))),
                Node::Null | Node::Bool(_) | Node::String(_) => {}
            }
        }
        let (_, children) = open.last_mut()?;
        let child = match children {
            Children::Items(items) => items
                .next()
                .map(|(index, item)| (Step::Element(index), item)),
            Children::Members(members) => members
                .next()
                .map(|(name, value)| (Step::Member(name), value)),
        };
        match child {
            Some((step, value)) => next = Some((Some(step), value)),
            None => {
                open.pop();
            }
        }
    }
}

/// Classifies a canonical reader's out-of-range number using its exact decimal
/// lexeme rather than converting it through a floating-point approximation.
pub(crate) fn out_of_range_number(pointer: &str, lexeme: &str) -> Option<(JsonPointer, Inexact)> {
    let pointer = pointer.parse().ok()?;
    let inexact = if Decimal::of(lexeme).is_whole_beyond_2_53() {
        Inexact::Integer
    } else {
        Inexact::Number
    };
    Some((pointer, inexact))
}
