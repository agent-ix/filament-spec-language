/- SPDX-License-Identifier: AGPL-3.0-or-later -/
prelude
import Init

namespace M_X6

inductive Tree where
  | leaf : Nat → Tree
  | branch : Tree → Tree → Tree

def total : Tree → Nat
  | .leaf n => n
  | .branch left right => total left + total right

def mirror : Tree → Tree
  | .leaf n => .leaf n
  | .branch left right => .branch (mirror right) (mirror left)

def Ob_positive : Prop :=
  (∀ tree, total (mirror tree) = total tree) ∧
  total (.branch (.leaf 1) (.branch (.leaf 2) (.leaf 4))) = 7 ∧
  ((3 : Nat) <<< 65) = 110680464442257309696 ∧
  ((-3 : Int) <<< 65) = -110680464442257309696

def Ob_other : Prop := True

def allowed (n : Nat) : Prop := n < 8
def property (n : Nat) : Prop := n < 4
def witness : Nat := 5
def otherWitness : Nat := 6
def Bad_counterexample : Prop := allowed witness ∧ ¬ property witness
def Bad_other : Prop := allowed otherWitness ∧ ¬ property otherWitness

def segmentValues : List Nat := [0, 1, 2]
def Covers_segment : Prop :=
  segmentValues = List.range 3 ∧ ∀ n, n ∈ segmentValues → n < 3
def Covers_wide : Prop := [0, 1, 2, 3].all (fun n : Nat => decide (n < 4)) = true

def edge (a b : Bool) : Prop := b = !a
def initial : Bool := false
def loopHead : Bool := true
def loopBody : Bool := false

-- The witnesses of both edges close the loop. The frozen bad position is
-- on that loop, so repeating these edges repeats the property violation.
def Bad_lasso : Prop :=
  initial = false ∧ edge initial loopHead ∧
  edge loopHead loopBody ∧ edge loopBody loopHead ∧ loopBody = false

end M_X6
