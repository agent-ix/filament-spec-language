/- SPDX-License-Identifier: AGPL-3.0-or-later -/
prelude
import Init

def main (args : List String) : IO Unit := do
  let count ← match args with
    | ["calibration"] => pure (1024 : Nat)
    | ["pressure"] => pure (96 * 1024 * 1024)
    | _ => throw (IO.userError "expected calibration or pressure")
  let data : Array Nat := Array.replicate count 1
  IO.sleep 1000
  let index ← IO.rand 0 (count - 1)
  IO.println s!"materialized {data.size} values, sample {data[index]!}"
