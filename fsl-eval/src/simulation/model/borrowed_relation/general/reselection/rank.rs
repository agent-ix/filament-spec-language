// SPDX-License-Identifier: AGPL-3.0-or-later
//! Minimum-space ordering by original source positions and fixed key fragments.

use super::*;

const FRAGMENT_BYTES: usize = 64;

#[derive(Clone, Copy)]
pub(super) enum Component {
    Transition,
    Post,
    Clause,
}

#[derive(Clone, Copy)]
pub(super) enum Request {
    Next {
        after: Option<u128>,
    },
    Fragment {
        source: u128,
        component: Component,
        offset: usize,
    },
    Capture {
        source: u128,
    },
}

pub(super) enum Reply {
    Position(u128),
    Fragment(Fragment),
    Captured(Event, Option<StorageLease>),
}

pub(super) struct Fragment {
    pub(super) bytes: [u8; FRAGMENT_BYTES],
    pub(super) length: Option<usize>,
}

impl Fragment {
    pub(super) fn new() -> Self {
        Self {
            bytes: [0; FRAGMENT_BYTES],
            length: None,
        }
    }

    pub(super) fn text(&mut self, text: &[u8], offset: usize) {
        let text = text.get(offset..).unwrap_or_default();
        let copied = text.len().min(self.bytes.len());
        self.bytes[..copied].copy_from_slice(&text[..copied]);
        self.length = Some(copied);
    }

    fn value(&self) -> Option<&[u8]> {
        self.length.map(|length| &self.bytes[..length])
    }
}

pub(super) fn choose(
    phase: Phase,
    watermark: Option<u128>,
    mut scan: impl FnMut(Request) -> Result<Option<Reply>, ExpansionFailure>,
) -> Result<Option<u128>, ExpansionFailure> {
    if phase == Phase::Rejections {
        return match scan(Request::Next { after: watermark })? {
            Some(Reply::Position(source)) => Ok(Some(source)),
            None => Ok(None),
            _ => Err(stop(BROKEN)),
        };
    }
    let mut after = None;
    let mut best = None;
    loop {
        let source = match scan(Request::Next { after })? {
            Some(Reply::Position(source)) => source,
            None => return Ok(best),
            _ => return Err(stop(BROKEN)),
        };
        after = Some(source);
        if let Some(watermark) = watermark {
            if compare(source, watermark, &mut scan)? != Ordering::Greater {
                continue;
            }
        }
        if let Some(best) = best {
            if compare(source, best, &mut scan)? != Ordering::Less {
                continue;
            }
        }
        best = Some(source);
    }
}

fn compare(
    left: u128,
    right: u128,
    scan: &mut impl FnMut(Request) -> Result<Option<Reply>, ExpansionFailure>,
) -> Result<Ordering, ExpansionFailure> {
    if left == right {
        return Ok(Ordering::Equal);
    }
    for component in [Component::Transition, Component::Post, Component::Clause] {
        let mut offset = 0_usize;
        loop {
            let mut read = |source| match scan(Request::Fragment {
                source,
                component,
                offset,
            })? {
                Some(Reply::Fragment(fragment)) => Ok(fragment),
                _ => Err(stop(BROKEN)),
            };
            // Only the first fragment remains live while opening the other
            // original rank. Neither candidate row nor full key is retained.
            let left = read(left)?;
            let right = read(right)?;
            let ordering = left.value().cmp(&right.value());
            if ordering != Ordering::Equal {
                return Ok(ordering);
            }
            if left.length != Some(FRAGMENT_BYTES) {
                break;
            }
            offset = offset
                .checked_add(FRAGMENT_BYTES)
                .ok_or_else(|| stop(BROKEN))?;
        }
    }
    Ok(left.cmp(&right))
}

#[cfg(test)]
mod tests {
    use super::*;
    use ix_trace_rs::trace;

    #[test]
    #[trace("FR-1097-AC-9", "FR-1070-AC-14")]
    fn rank_order_crosses_fragment_boundaries_and_preserves_ties() {
        let common = [b'a'; FRAGMENT_BYTES * 3];
        let mut late = common.to_vec();
        late.push(b'z');
        let mut early = common.to_vec();
        early.push(b'b');
        let posts = [
            Some(late.as_slice()),
            None,
            Some(early.as_slice()),
            Some(early.as_slice()),
        ];
        let scan = |request| match request {
            Request::Next { after } => {
                let next = after.map_or(0, |after| after + 1);
                Ok((next < posts.len() as u128).then_some(Reply::Position(next)))
            }
            Request::Fragment {
                source,
                component,
                offset,
            } => {
                let mut fragment = Fragment::new();
                let bytes = match component {
                    Component::Transition => Some(common.as_slice()),
                    Component::Post => posts[source as usize],
                    Component::Clause => Some(b"same".as_slice()),
                };
                if let Some(bytes) = bytes {
                    fragment.text(bytes, offset);
                }
                Ok(Some(Reply::Fragment(fragment)))
            }
            Request::Capture { .. } => panic!("ordering must use only fragments and positions"),
        };
        let mut watermark = None;
        for source in [1, 2, 3, 0] {
            watermark = choose(Phase::Findings, watermark, scan).unwrap();
            assert_eq!(watermark, Some(source));
        }
        assert_eq!(choose(Phase::Findings, watermark, scan).unwrap(), None);
    }
}
