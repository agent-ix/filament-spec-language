// SPDX-License-Identifier: AGPL-3.0-or-later
//! Closed FR-621 transport for untrusted native EN-1 closure rows.

use base64::{display::Base64Display, engine::general_purpose::URL_SAFE_NO_PAD, Engine};
use filament_canonical::{Node, NodeRef};
use filament_exact::{length_amount, Bounds, Stop, StorageBudget, StorageLease};
use fsl_eval::{automaton::AutomatonStateKey, simulation::StateKey};
use fsl_replay::{ClosureCertificate, ProductStateRef};
use fsl_replay_base::result::{identity_admission::IdentityAdmission, CauseCodecError};
use ix_trace_rs::implements;
use std::{alloc::Layout, io::Write, mem::size_of, sync::atomic::AtomicUsize};

const FORMAT: &str = "filament.en1-closure/v1";
const PREFIX: &str = "{\"format\":\"filament.en1-closure/v1\",\"meaning\":\"";
const STATES: &str = "\",\"states\":[";
const ROW: &str = "{\"automaton_state\":\"";
const MODEL: &str = "\",\"model_state\":\"";
const ROW_END: &str = "\"}";
const END: &str = "]}";

#[derive(Debug, thiserror::Error)]
pub(super) enum ArtifactError {
    #[error("closure sidecar does not read at {0}")]
    Shape(&'static str),
    #[error("closure sidecar format is unsupported")]
    Format,
    #[error("closure sidecar meaning does not match the selected request")]
    Meaning,
    #[error("closure sidecar needs {needed} bytes with a limit of {limit}")]
    Bytes { limit: u64, needed: u64 },
    #[error("closure sidecar reached the carried row limit {limit}")]
    Rows { limit: u64 },
    #[error("closure sidecar stopped: {0:?}")]
    Stopped(Stop),
    #[error("closure sidecar size overflow")]
    Size,
    #[error("closure sidecar could not allocate {0} bytes")]
    Allocation(usize),
    #[error(transparent)]
    Canonical(#[from] filament_canonical::ReadError),
    #[error(transparent)]
    Encoding(#[from] filament_canonical::Error),
    #[error(transparent)]
    Authority(#[from] CauseCodecError),
}

impl From<Stop> for ArtifactError {
    fn from(stop: Stop) -> Self {
        Self::Stopped(stop)
    }
}

#[derive(Debug)]
pub(super) struct AdmittedClosure {
    certificate: ClosureCertificate,
    _storage: StorageLease,
}

impl AdmittedClosure {
    /// These rows are still evidence for the independent closure checker.
    pub(super) fn certificate(&self) -> &ClosureCertificate {
        &self.certificate
    }
}

pub(super) struct EncodedClosure {
    bytes: Vec<u8>,
    _storage: StorageLease,
}

impl EncodedClosure {
    pub(super) fn as_bytes(&self) -> &[u8] {
        &self.bytes
    }
}

fn meaning_text(meaning: &[u8; 32]) -> [u8; 71] {
    const HEX: &[u8] = b"0123456789abcdef";
    let mut text = [0; 71];
    text[..7].copy_from_slice(b"sha256:");
    for (output, value) in text[7..].chunks_exact_mut(2).zip(meaning) {
        output[0] = HEX[usize::from(value >> 4)];
        output[1] = HEX[usize::from(value & 15)];
    }
    text
}

fn member<'a>(
    object: NodeRef<'a>,
    name: &str,
    pointer: &'static str,
) -> Result<NodeRef<'a>, ArtifactError> {
    object.get(name).ok_or(ArtifactError::Shape(pointer))
}

fn string<'a>(node: NodeRef<'a>, pointer: &'static str) -> Result<&'a str, ArtifactError> {
    let Node::String(text) = node.node() else {
        return Err(ArtifactError::Shape(pointer));
    };
    Ok(text)
}

struct Compare<'a> {
    input: &'a [u8],
    offset: usize,
    equal: bool,
}

impl filament_canonical::Sink for Compare<'_> {
    fn write_bytes(&mut self, bytes: &[u8]) -> Result<(), filament_canonical::Error> {
        let end = self.offset.saturating_add(bytes.len());
        self.equal &= self.input.get(self.offset..end) == Some(bytes);
        self.offset = end;
        Ok(())
    }
}

fn shared_size(payload: Layout) -> Result<usize, ArtifactError> {
    Layout::new::<[AtomicUsize; 2]>()
        .extend(payload)
        .map(|(layout, _)| layout.pad_to_align().size())
        .map_err(|_| ArtifactError::Size)
}

fn decode_key<T>(
    text: &str,
    pointer: &'static str,
    additional_shared: usize,
    bounds: &Bounds,
    storage: &StorageBudget,
    retained: &mut StorageLease,
    wrap: impl FnOnce(Vec<u8>) -> T,
) -> Result<T, ArtifactError> {
    let tail = match text.len() % 4 {
        0 => 0,
        2 => 1,
        3 => 2,
        _ => return Err(ArtifactError::Shape(pointer)),
    };
    let length = text.len() / 4 * 3 + tail;
    if length == 0 {
        return Err(ArtifactError::Shape(pointer));
    }
    let payload = Layout::array::<u8>(length).map_err(|_| ArtifactError::Size)?;
    let capacity = shared_size(payload)?
        .checked_add(additional_shared)
        .ok_or(ArtifactError::Size)?;
    let total = retained
        .bytes()
        .checked_add(length_amount(capacity))
        .ok_or(ArtifactError::Size)?;
    bounds.poll()?;
    retained.resize(total)?;
    let _scratch = storage.reserve(length_amount(length))?;
    let mut decoded = Vec::new();
    decoded
        .try_reserve_exact(length)
        .map_err(|_| ArtifactError::Allocation(length))?;
    decoded.resize(length, 0);
    // A multiple of four preserves base64 quanta across bounded work chunks.
    // The last chunk still checks the strict final quantum and trailing bits.
    let mut written = 0;
    for chunk in text.as_bytes().chunks(4096) {
        bounds.poll()?;
        written += URL_SAFE_NO_PAD
            .decode_slice(chunk, &mut decoded[written..])
            .map_err(|_| ArtifactError::Shape(pointer))?;
    }
    if written != length {
        return Err(ArtifactError::Shape(pointer));
    }
    bounds.poll()?;
    Ok(wrap(decoded))
}

#[implements("FR-621-AC-54")]
pub(super) fn read(
    bytes: &[u8],
    expected: &[u8; 32],
    max_input_bytes: u64,
    max_rows: usize,
    bounds: &Bounds,
    storage: &StorageBudget,
) -> Result<AdmittedClosure, ArtifactError> {
    bounds.poll()?;
    let needed = length_amount(bytes.len());
    if needed > max_input_bytes {
        return Err(ArtifactError::Bytes {
            limit: max_input_bytes,
            needed,
        });
    }
    let mut scratch = IdentityAdmission::new(bounds, storage)?;
    let document = filament_canonical::read_with_reservation(bytes, max_input_bytes, &mut scratch);
    scratch.stopped()?;
    let document = document?;
    let root = document.root();
    let Node::Object(members) = root.node() else {
        return Err(ArtifactError::Shape(""));
    };
    if members.len() != 3 {
        return Err(ArtifactError::Shape(""));
    }
    if string(member(root, "format", "/format")?, "/format")? != FORMAT {
        return Err(ArtifactError::Format);
    }
    let meaning = string(member(root, "meaning", "/meaning")?, "/meaning")?;
    if !meaning.strip_prefix("sha256:").is_some_and(|digest| {
        digest.len() == 64
            && digest
                .bytes()
                .all(|byte| byte.is_ascii_digit() || (b'a'..=b'f').contains(&byte))
    }) {
        return Err(ArtifactError::Shape("/meaning"));
    }
    if meaning.as_bytes() != meaning_text(expected) {
        return Err(ArtifactError::Meaning);
    }
    let Node::Array(rows) = member(root, "states", "/states")?.node() else {
        return Err(ArtifactError::Shape("/states"));
    };
    if rows.len() > max_rows {
        return Err(ArtifactError::Rows {
            limit: length_amount(max_rows),
        });
    }
    let mut comparison = Compare {
        input: bytes,
        offset: 0,
        equal: true,
    };
    let encoded = filament_canonical::encode_with_reservation(
        &mut comparison,
        &document,
        filament_canonical::Limits::new(max_input_bytes),
        &mut scratch,
    );
    scratch.stopped()?;
    encoded?;
    if !comparison.equal || comparison.offset != bytes.len() {
        return Err(ArtifactError::Shape(""));
    }
    let row_bytes = rows
        .len()
        .checked_mul(size_of::<ProductStateRef>())
        .ok_or(ArtifactError::Size)?;
    bounds.poll()?;
    let mut retained = storage.reserve(length_amount(row_bytes))?;
    let mut states = Vec::new();
    states
        .try_reserve_exact(rows.len())
        .map_err(|_| ArtifactError::Allocation(row_bytes))?;
    let model_storage = shared_size(StateKey::storage_layout())?;
    for row in rows {
        bounds.poll()?;
        let Node::Object(members) = row.node() else {
            return Err(ArtifactError::Shape("/states/*"));
        };
        if members.len() != 2 {
            return Err(ArtifactError::Shape("/states/*"));
        }
        let model = "/states/*/model_state";
        let model_text = string(member(row, "model_state", model)?, model)?;
        let automaton = "/states/*/automaton_state";
        let automaton_text = string(member(row, "automaton_state", automaton)?, automaton)?;
        states.push(ProductStateRef {
            model_state: decode_key(
                model_text,
                model,
                model_storage,
                bounds,
                storage,
                &mut retained,
                StateKey::from_canonical_bytes,
            )?,
            automaton_state: decode_key(
                automaton_text,
                automaton,
                0,
                bounds,
                storage,
                &mut retained,
                AutomatonStateKey::imported,
            )?,
        });
    }
    bounds.poll()?;
    Ok(AdmittedClosure {
        certificate: ClosureCertificate { states },
        _storage: retained,
    })
}

#[implements("FR-621-AC-53")]
pub(super) fn write(
    certificate: &ClosureCertificate,
    meaning: &[u8; 32],
    max_output_bytes: u64,
    bounds: &Bounds,
    storage: &StorageBudget,
) -> Result<EncodedClosure, ArtifactError> {
    let meaning = meaning_text(meaning);
    let mut length = PREFIX.len() + meaning.len() + STATES.len() + END.len();
    for (index, row) in certificate.states.iter().enumerate() {
        bounds.poll()?;
        if row.model_state.byte_len() == 0 {
            return Err(ArtifactError::Shape("/states/*/model_state"));
        }
        if row.automaton_state.as_bytes().is_empty() {
            return Err(ArtifactError::Shape("/states/*/automaton_state"));
        }
        let model =
            base64::encoded_len(row.model_state.byte_len(), false).ok_or(ArtifactError::Size)?;
        let automaton = base64::encoded_len(row.automaton_state.as_bytes().len(), false)
            .ok_or(ArtifactError::Size)?;
        let fixed = ROW.len() + MODEL.len() + ROW_END.len() + usize::from(index != 0);
        length = length
            .checked_add(fixed)
            .and_then(|total| total.checked_add(model))
            .and_then(|total| total.checked_add(automaton))
            .ok_or(ArtifactError::Size)?;
    }
    bounds.poll()?;
    let needed = length_amount(length);
    if needed > max_output_bytes {
        return Err(ArtifactError::Bytes {
            limit: max_output_bytes,
            needed,
        });
    }
    let held = storage.reserve(needed)?;
    let mut bytes = Vec::new();
    bytes
        .try_reserve_exact(length)
        .map_err(|_| ArtifactError::Allocation(length))?;
    bytes.extend_from_slice(PREFIX.as_bytes());
    bytes.extend_from_slice(&meaning);
    bytes.extend_from_slice(STATES.as_bytes());
    for (index, row) in certificate.states.iter().enumerate() {
        bounds.poll()?;
        if index != 0 {
            bytes.push(b',');
        }
        bytes.extend_from_slice(ROW.as_bytes());
        write_key(row.automaton_state.as_bytes(), bounds, &mut bytes)?;
        bytes.extend_from_slice(MODEL.as_bytes());
        write_key(row.model_state.as_bytes(), bounds, &mut bytes)?;
        bytes.extend_from_slice(ROW_END.as_bytes());
    }
    bytes.extend_from_slice(END.as_bytes());
    debug_assert_eq!(bytes.len(), length);
    bounds.poll()?;
    Ok(EncodedClosure {
        bytes,
        _storage: held,
    })
}

fn write_key(key: &[u8], bounds: &Bounds, bytes: &mut Vec<u8>) -> Result<(), ArtifactError> {
    // Keep every nonterminal segment on a base64 input quantum boundary.
    for chunk in key.chunks(3072) {
        bounds.poll()?;
        write!(bytes, "{}", Base64Display::new(chunk, &URL_SAFE_NO_PAD))
            .expect("a preallocated byte vector has no I/O errors");
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;
    use filament_exact::{Cancel, CancelCause, StorageClass};
    use ix_trace_rs::trace;

    const MEANING: [u8; 32] = [10; 32];

    fn bounds(cancel: Cancel) -> Bounds {
        Bounds::new(fsl_replay_base::limits::default_value_limits(), cancel)
    }

    fn ample() -> StorageBudget {
        StorageBudget::new(StorageClass::Builder, 1 << 22)
    }

    fn row(model: &[u8], automaton: &[u8]) -> ProductStateRef {
        ProductStateRef {
            model_state: StateKey::from_canonical_bytes(model.to_vec()),
            automaton_state: AutomatonStateKey::imported(automaton.to_vec()),
        }
    }

    #[test]
    #[trace("FR-621-AC-53", "FR-621-AC-54")]
    fn canonical_closure_transport_keeps_carried_rows_and_checks_adjacent_limits() {
        let bounds = bounds(Cancel::new());
        let storage = ample();
        let first = row(&vec![0x35; 3073], b"automaton");
        let second = row(b"model", b"state");
        let original = ClosureCertificate {
            states: vec![first.clone(), second, first],
        };
        let written = write(&original, &MEANING, 16_000, &bounds, &storage).unwrap();
        let size = length_amount(written.as_bytes().len());
        let admitted = read(written.as_bytes(), &MEANING, size, 3, &bounds, &storage).unwrap();
        assert_eq!(admitted.certificate(), &original);
        assert!(matches!(
            read(written.as_bytes(), &MEANING, size - 1, 3, &bounds, &storage),
            Err(ArtifactError::Bytes { limit, needed }) if limit + 1 == needed
        ));
        assert!(matches!(
            write(&original, &MEANING, size - 1, &bounds, &storage),
            Err(ArtifactError::Bytes { limit, needed }) if limit + 1 == needed
        ));
        assert!(matches!(
            read(written.as_bytes(), &MEANING, size, 2, &bounds, &storage),
            Err(ArtifactError::Rows { limit: 2 })
        ));
    }

    #[test]
    #[trace("FR-621-AC-54")]
    fn closure_transport_rejects_corrupt_shape_digest_and_base64() {
        let bounds = bounds(Cancel::new());
        let storage = ample();
        let original = ClosureCertificate {
            states: vec![row(b"f", b"a")],
        };
        let written = write(&original, &MEANING, 4096, &bounds, &storage).unwrap();
        let text = std::str::from_utf8(written.as_bytes()).unwrap();
        let read_text = |text: &str| read(text.as_bytes(), &MEANING, 4096, 1, &bounds, &storage);
        assert!(matches!(
            read_text(&text.replace("filament.en1-closure/v1", "filament.en1-closure/v2")),
            Err(ArtifactError::Format)
        ));
        assert!(matches!(
            read(written.as_bytes(), &[11; 32], 4096, 1, &bounds, &storage),
            Err(ArtifactError::Meaning)
        ));
        for edited in [
            text.replace(",\"model_state\":\"Zg\"", ""),
            text.replace(
                "\"model_state\":\"Zg\"",
                "\"model_state\":\"Zg\",\"model_state\":\"Zg\"",
            ),
            text.replace(
                "\"model_state\":\"Zg\"",
                "\"model_state\":\"Zg\",\"other\":false",
            ),
            text.replace("\"states\":", "\"states\" :"),
        ] {
            assert!(read_text(&edited).is_err());
        }
        for spelling in ["Zg=", "Zh", "Z/"] {
            assert!(matches!(
                read_text(&text.replace("\"Zg\"", &format!("\"{spelling}\""))),
                Err(ArtifactError::Shape("/states/*/model_state"))
            ));
        }
    }

    #[test]
    #[trace("FR-621-AC-54")]
    fn closure_transport_keeps_first_cancel_and_storage_denial() {
        let original = ClosureCertificate {
            states: vec![row(b"model", b"automaton")],
        };
        let live = bounds(Cancel::new());
        let storage = ample();
        let written = write(&original, &MEANING, 4096, &live, &storage).unwrap();
        let denied = StorageBudget::new(StorageClass::Builder, 0);
        assert!(matches!(
            read(written.as_bytes(), &MEANING, 4096, 1, &live, &denied),
            Err(ArtifactError::Stopped(_))
                | Err(ArtifactError::Authority(CauseCodecError::Stopped(_)))
        ));
        let cancel = Cancel::new();
        let cancelled = bounds(cancel.clone());
        cancel.cancel(CancelCause::Requested);
        assert!(matches!(
            read(written.as_bytes(), &MEANING, 0, 0, &cancelled, &denied),
            Err(ArtifactError::Stopped(Stop::Cancelled {
                cause: CancelCause::Requested
            }))
        ));
    }
}
