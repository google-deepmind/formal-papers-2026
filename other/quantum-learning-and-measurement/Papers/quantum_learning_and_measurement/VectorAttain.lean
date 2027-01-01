/-
Copyright (c) 2026 Brian Mingus. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brian Mingus
-/

module
/- Source paper attribution (adapted work):
Brian Mingus, "Universal resource laws for quantum learning and measurement".
Copyright (c) 2026 Brian Mingus. https://doi.org/10.83249/73jk-ax37
Version 1, https://hexagonmath.org/2612.12543v1
Licensed under CC BY 4.0, https://creativecommons.org/licenses/by/4.0/
The paper is provided as is, without warranties, to the extent permitted by law.
See CC BY 4.0 Section 5, https://creativecommons.org/licenses/by/4.0/legalcode.en#s5
Modifications: I adapted the companion proofs to the Lean module system and the
Papers.quantum_learning_and_measurement namespace. See README.md for details.
Companion code (Apache 2.0): https://github.com/mingusb/quantum-learning-and-measurement
-/

public import Papers.quantum_learning_and_measurement.VectorCircuit
public import Papers.quantum_learning_and_measurement.VectorTrace

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Exact matrix information on a realized lower-bound circuit
-/

open Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate

noncomputable section
namespace Phase.VectorMemory


variable {p : ℕ} [NeZero p] {S : Finset (Fin p)} {j : ℕ}
variable {H : Type} [Fintype H] {l : H → Fin p} {u : H → ℝ}

variable {X : H → Params p → Register S}

/-- `lastRead` is given by `liftInstrument readRow (rows_complete S)`. -/
def lastRead (S : Finset (Fin p)) :
    Instrument (Register S) (EuclideanSpace ℂ Unit) (Option S) :=
  liftInstrument readRow (rows_complete S)

/-- `measured` is given by `‖(lastRead S).op h.2 (X h.1 θ)‖^2`. -/
def measured (X : H → Params p → Register S) (h : Σ _ : H, Option S) (θ : Params p) :=
  ‖(lastRead S).op h.2 (X h.1 θ)‖^2

/-- `amp` is given by `a * (readBasis S *ᵥ v) y`. -/
def amp (S : Finset (Fin p)) (y : Option S) (a : ℝ) (v : Option S → ℝ) :=
  a * (readBasis S *ᵥ v) y

omit [NeZero p] in
theorem lastRead_on (S : Finset (Fin p)) (y : Option S) (a : ℝ) (v : Option S → ℝ) :
    (lastRead S).op y (liftKet (a • v)) = liftKet (fun _ => amp S y a v) := by
  unfold lastRead
  rw [liftInstrument_apply,mulVec_smul,row_action]
  rfl

theorem Tracks.measured_zero (ht : Tracks S j l u X) (h : H) (y : Option S) :
    measured X ⟨h,y⟩ 0 = amp S y (u h) (basis none)^2 := by
  simp [measured,ht.state,lastRead_on,norm_liftKet_sq]

theorem Tracks.measured_diff (ht : Tracks S j l u X) (h : H) (y : Option S) (i : Fin p) :
    partialAtZero (measured X ⟨h,y⟩) i =
      2 * amp S y (u h) (basis none) * amp S y (u h) (tangent S j (l h) i) := by
  have hji := fixed_map_derivative ((lastRead S).op y) (ht.diff h i)
  unfold measured
  rw [partialAtZero_norm (X := fun θ => (lastRead S).op y (X h θ)) hji,
    ht.state,lastRead_on,lastRead_on,slope_liftKet]
  simp [mul_assoc]

theorem Tracks.information (ht : Tracks S j l u X) (hs : 0 < S.card) :
    infoMatrix (measured X) = (4 * f p S.card j / p : ℝ) • (1 : Matrix (Fin p) (Fin p) ℝ) := by
  ext i t
  rw [infoMatrix,Matrix.of_apply,Fintype.sum_sigma]
  refine Eq.trans ?_ ((record_information hs ht.weights j i t).trans ?_)
  · refine Finset.sum_congr rfl fun h _ => ?_
    simp_rw [ht.measured_diff,ht.measured_zero]
    exact row_info (ht.weights.pos h) (by simpa using hs) _ _
  simp only [Fintype.card_fin,Matrix.smul_apply,smul_eq_mul,Matrix.one_apply]
  split <;> simp

theorem Tracks.trace (ht : Tracks S j l u X) (hs : 0 < S.card) :
    traceFI (measured X) = 4 * f p S.card j := by
  rw [traceFI,ht.information hs,Matrix.trace_smul,Matrix.trace_one,smul_eq_mul,Fintype.card_fin]
  have hp : (0:ℝ) < p := by exact_mod_cast (NeZero.pos p)
  field_simp

end Phase.VectorMemory


end

end Papers.quantum_learning_and_measurement
