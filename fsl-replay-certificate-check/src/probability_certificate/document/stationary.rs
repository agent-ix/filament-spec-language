// SPDX-License-Identifier: AGPL-3.0-or-later
//! Compact FR-412 certificates over an independently admitted stationary source.

use base64::{engine::general_purpose::URL_SAFE_NO_PAD, Engine};
use filament_exact::{
    evaluate_rational_arithmetic, Bounds, Integer, Outcome, Rational, RationalArithmetic, Stop,
    StorageBudget,
};
use fsl_package_base::ObligationIdentity;
use fsl_replay_base::{product_action::ProbabilityProductKey, shared_wire::RationalObject};
use ix_trace_rs::implements;
use serde::{Deserialize, Serialize};
use serde_json::Value;

const PROFILE: &str = "filament.probability-objective/stationary-survival/v1";

/// Source facts independently re-admitted from the selected subject.
pub struct StationarySubject<'a> {
    /// The exact claim occurrence.
    pub identity: &'a ObligationIdentity,
    /// The complete root product key, including binding and monitor.
    pub root: &'a ProbabilityProductKey,
    /// The original formula horizon.
    pub horizon: u64,
    /// Whether the initial predicate holds.
    pub initially_holds: bool,
    /// The admitted survival probability.
    pub survival: &'a Rational,
}

/// Why compact certificate processing did not complete.
#[derive(Debug, thiserror::Error)]
pub enum StationaryCertificateError {
    /// A malformed certificate member or an identity mismatch.
    #[error("stationary certificate member {0} is malformed")]
    Malformed(&'static str),
    /// A well-formed exact recurrence or root fails its equation.
    #[error("stationary certificate has an incorrect value")]
    Inequality,
    /// The supplied or emitted certificate does not fit its document owner.
    #[error("stationary certificate exceeds its byte limit")]
    Bytes,
    /// Value bounds or cancellation interrupted certificate work.
    #[error("stationary certificate stopped: {0:?}")]
    Stopped(#[from] Stop),
}

#[derive(Deserialize, Serialize)]
#[serde(deny_unknown_fields)]
struct Document {
    identity: Value,
    kind: String,
    objective: Objective,
    values: [Row; 1],
}

#[derive(Deserialize, Serialize)]
#[serde(deny_unknown_fields)]
struct Objective {
    profile: String,
    optimization: String,
    horizon: u64,
    recurrence: Recurrence,
}

#[derive(Deserialize, Serialize)]
#[serde(deny_unknown_fields)]
struct Recurrence {
    survival: Value,
    squares: Vec<Value>,
    products: Vec<Value>,
}

#[derive(Deserialize, Serialize)]
#[serde(deny_unknown_fields)]
struct Row {
    state: String,
    value: Value,
}

fn multiply(a: &Rational, b: &Rational, bounds: &Bounds) -> Result<Rational, Stop> {
    match evaluate_rational_arithmetic(RationalArithmetic::Multiply(a, b), None, bounds) {
        Outcome::Completed(result) => Ok(result),
        Outcome::Stopped(stop) => Err(stop),
    }
}

fn identity(
    subject: &StationarySubject<'_>,
    bounds: &Bounds,
    retained: &StorageBudget,
) -> Result<Value, StationaryCertificateError> {
    let item = subject.identity;
    Ok(serde_json::json!({
        "node_id": fsl_foundation::node_wire::node_key_to_json(item.node(), bounds, retained)?,
        "model": item.model().map(|model| model.as_str()),
        "ordinal": item.ordinal(),
    }))
}

/// The canonical key spelling used in a certificate and its rejection locus.
pub fn root_text(root: &ProbabilityProductKey) -> String {
    URL_SAFE_NO_PAD.encode(root.as_bytes())
}

/// Encode the witness for a computed stationary result without checking it.
///
/// # Errors
/// Reports a value stop or refusal of the document byte bound.
#[implements("FSpec-FR-412-AC-50")]
pub fn write(
    subject: &StationarySubject<'_>,
    computed_value: &Rational,
    max_bytes: u64,
    bounds: &Bounds,
    output: &StorageBudget,
) -> Result<Value, StationaryCertificateError> {
    bounds.poll()?;
    let spell = |value: &Rational| RationalObject::value(value, bounds, output);
    let mut squares = Vec::new();
    let mut products = Vec::new();
    let mut base = None;
    let mut accumulated = Rational::from_parts(&Integer::one(), &Integer::one(), bounds)?;
    let mut exponent = subject.horizon;
    while exponent != 0 {
        let power = base.as_ref().unwrap_or(subject.survival);
        if exponent & 1 != 0 {
            accumulated = multiply(&accumulated, power, bounds)?;
            products.push(spell(&accumulated)?);
        }
        exponent >>= 1;
        if exponent != 0 {
            let squared = multiply(power, power, bounds)?;
            squares.push(spell(&squared)?);
            base = Some(squared);
        }
    }
    let certificate = Document {
        identity: identity(subject, bounds, output)?,
        kind: "exact".to_owned(),
        objective: Objective {
            profile: PROFILE.to_owned(),
            optimization: "workload".to_owned(),
            horizon: subject.horizon,
            recurrence: Recurrence {
                survival: spell(subject.survival)?,
                squares,
                products,
            },
        },
        values: [Row {
            state: root_text(subject.root),
            value: spell(computed_value)?,
        }],
    };
    let value = serde_json::to_value(certificate)
        .map_err(|_| StationaryCertificateError::Malformed("document"))?;
    fsl_foundation::canonical_json::encode_value_with_limit(&value, max_bytes)
        .map_err(|_| StationaryCertificateError::Bytes)?;
    Ok(value)
}

/// Verify supplied recurrence equations against the source's independently
/// admitted initial state and survival value.
///
/// # Errors
/// Reports the malformed member, failed equation, or a bounded read stop.
#[implements("FSpec-FR-412-AC-50")]
pub fn check(
    bytes: &[u8],
    subject: &StationarySubject<'_>,
    max_bytes: u64,
    bounds: &Bounds,
    retained: &StorageBudget,
) -> Result<Rational, StationaryCertificateError> {
    use StationaryCertificateError::{Bytes, Inequality, Malformed};
    bounds.poll()?;
    let length = u64::try_from(bytes.len()).map_err(|_| Bytes)?;
    if length > max_bytes {
        return Err(Bytes);
    }
    let _wire_owner = retained.reserve(length)?;
    let value: Value = serde_json::from_slice(bytes).map_err(|_| Malformed("document"))?;
    let canonical = fsl_foundation::canonical_json::encode_value_with_limit(&value, max_bytes)
        .map_err(|_| Bytes)?;
    if canonical.as_slice() != bytes {
        return Err(Malformed("document"));
    }
    let Document {
        identity: found,
        kind,
        objective,
        values: [row],
    } = serde_json::from_value(value).map_err(|_| Malformed("document"))?;
    if found != identity(subject, bounds, retained)? {
        return Err(Malformed("identity"));
    }
    if kind != "exact" {
        return Err(Malformed("kind"));
    }
    if objective.profile != PROFILE
        || objective.optimization != "workload"
        || objective.horizon != subject.horizon
    {
        return Err(Malformed("objective"));
    }
    if row.state != root_text(subject.root) {
        return Err(Malformed("values"));
    }
    let Recurrence {
        survival,
        squares,
        products,
    } = objective.recurrence;
    let read = |value: &Value, member: &'static str| {
        RationalObject::read(value, bounds, retained)?.map_err(|_| Malformed(member))
    };
    let mut power = read(&survival, "objective")?;
    let mut accumulated = Rational::from_parts(&Integer::one(), &Integer::one(), bounds)?;
    if power != *subject.survival {
        return Err(Inequality);
    }
    let mut squares = squares.iter();
    let mut products = products.iter();
    let mut exponent = subject.horizon;
    while exponent != 0 {
        if exponent & 1 != 0 {
            let supplied = read(products.next().ok_or(Malformed("objective"))?, "objective")?;
            if multiply(&accumulated, &power, bounds)? != supplied {
                return Err(Inequality);
            }
            accumulated = supplied;
        }
        exponent >>= 1;
        if exponent != 0 {
            let supplied = read(squares.next().ok_or(Malformed("objective"))?, "objective")?;
            if multiply(&power, &power, bounds)? != supplied {
                return Err(Inequality);
            }
            power = supplied;
        }
    }
    if squares.next().is_some() || products.next().is_some() {
        return Err(Malformed("objective"));
    }
    let root = read(&row.value, "values")?;
    if (subject.initially_holds && root != accumulated)
        || (!subject.initially_holds && !root.is_zero())
    {
        return Err(Inequality);
    }
    Ok(root)
}
