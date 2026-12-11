// Reader selected-row materialization lives in `read`; retain this path for unit tests only.
#[cfg(test)]
pub(crate) use crate::read::selected_rows::*;
