/- SPDX-License-Identifier: AGPL-3.0-or-later -/
prelude
import Init

def main : IO Unit := do
  let data : Array Nat := Array.replicate (16 * 1024 * 1024) 1
  IO.println data[data.size / 2]!
  IO.sleep 5000
