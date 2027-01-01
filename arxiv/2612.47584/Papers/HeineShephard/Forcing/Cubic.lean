/-
Copyright 2026 Caius Folkerts.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Caius Folkerts, The Heine–Shephard problem.
   Zenodo v2, 25 December 2026. https://doi.org/10.5281/zenodo.25635213
   CC BY 4.0, without warranties. https://creativecommons.org/licenses/by/4.0/
   Adapted from the author's Lean project at caiusdfolkerts/research,
   4b455f80df437627864bbf3b44ccd44e03a92de8. See README.md for changes and credit.
-/

public import Papers.HeineShephard.Forcing.Marks

/-!
# The rational five-body cubic (6.5)

A table entry is six times the symmetric mixed volume. In the coefficient
of a squared variable its multiplicity is three, so the entry 4/3 in the
b,b,e slot gives 2/3.
-/

@[expose] public section

noncomputable section

namespace Papers.HeineShephard.Arithmetic.Forcing

open VolumePolynomials VolumePolynomials.BodySupport Shear PolytopeGeometry
open scoped Pointwise

/-- Rational version of the shear diagram for area A and mixed area V. -/
def rationalDiagram (A V : ℚ) : Diagram Unit Unit ℚ where
  q := 1
  label _ := 1
  height _ := 1
  mix _ _ := 2 * A
  breadth _ _ := 1
  cross _ _ _ := 2 * V

/-- View the entries of a rational mixed-volume table as real numbers. -/
def realTable {ι : Type} (T : Table ι ℚ) : Table ι ℝ := fun i j k => T i j k

theorem rational_diagram_cast (A V : ℚ) :
    realTable (rationalDiagram A V).table = (diagram A V).table := by
  funext i j k
  cases i <;> cases j <;> cases k <;>
    simp [realTable, rationalDiagram, diagram, Diagram.table]

theorem cubic_cast {n : ℕ} {ι : Type} (u : Fin n ≃ ι) (T : Table ι ℚ) :
    (fun α => ((cubic u T α : ℚ) : ℝ)) = cubic u (realTable T) := by
  funext α
  simp only [cubic, Rat.cast_sum]
  apply Finset.sum_congr rfl
  intro p _
  split
  · rw [Rat.cast_div, Rat.cast_ofNat]
    rfl
  exact Rat.cast_zero

/-- The extra slot is e, the segment in the xy-plane. -/
def five : Fin 5 ≃ Option Mark where
  toFun := ![some (.B ()), some (.C ()), some (.S ()), some .I, none]
  invFun
    | some (.B _) => 0
    | some (.C _) => 1
    | some (.S _) => 2
    | some .I => 3
    | none => 4
  left_inv i := by fin_cases i <;> rfl
  right_inv i := by
    rcases i with _ | i
    · rfl
    cases i <;> rfl

/-- The entries with exactly one e. -/
def extra : Mark → Mark → ℚ
  | .B _, .B _ => 4 / 3
  | .C _, .C _ => 0
  | .S _, .S _ => 0
  | .I, .I => 0
  | .S _, .B _ => 2
  | .B _, .S _ => 2
  | _, _ => 1

/-- The full symmetric table of mixed volumes for (6.5). -/
def fiveTable : Table (Option Mark) ℚ
  | some i, some j, some k => (rationalDiagram (2 / 3) (5 / 6)).table i j k
  | some i, some j, none => extra i j
  | some i, none, some j => extra i j
  | none, some i, some j => extra i j
  | _, _, _ => 0

/-- The ordinary monomial coefficients, in b,c,s,i,e order. -/
def fiveCubic : MultiIndex 5 3 → ℚ := cubic five fiveTable

theorem table_marks (i j k : Mark) :
    realTable fiveTable (some i) (some j) (some k) =
      (diagram (2 / 3) (5 / 6)).table i j k := by
  change realTable (rationalDiagram (2 / 3) (5 / 6)).table i j k = _
  rw [rational_diagram_cast]
  norm_num

theorem five_cast :
    (fun α => (fiveCubic α : ℝ)) = cubic five (realTable fiveTable) :=
  cubic_cast _ _

end Papers.HeineShephard.Arithmetic.Forcing
