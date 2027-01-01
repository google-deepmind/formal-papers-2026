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

public import Papers.quantum_learning_and_measurement.LearnBridgeIdealSurveyRun

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Success of the stated noiseless survey with the finite-mesh least fourth-power estimate
-/

open MeasureTheory Filter Finset
open scoped ENNReal Topology ComplexConjugate Real
noncomputable section
namespace QuantumLearning.Stationary

variable {x y t s w v : ℝ} {m n : ℤ}
variable {ι : Type} [Fintype ι] {M : ℝ}

namespace Wick
namespace Readout


open Calibration ProductTest Samples Bands Tuning

variable {G σ δ C r : ℝ} {J : ℕ} [Nonempty ι]
  (T : Tuning M G) (P : Spectrum ι M)

namespace Plan
variable (U : Plan)
variable {β ε : ℝ} {N : ℕ}
open Operational (clean)
open Fleet

open scoped Classical in
/-- `ratio` is given by `Table.charge M G s (Mesh.penalty ι (lossFactor T ι s β))`. -/
def ratio (ι : Type) [Fintype ι] (s β : ℝ) :=
  Table.charge M G s (Mesh.penalty ι (lossFactor T ι s β))

open scoped Classical in
theorem ratio_one (ι : Type) [Fintype ι] [Nonempty ι] (hm : 0 ≤ M)
    (s : ℝ) (hb : 0 < β) : 1 ≤ ratio T ι s β :=
  Table.charge_one _ _ _ (Mesh.penalty_nn _ (inflate_pos hb (errorConstant_nonneg T ι s hm)).le)

open scoped Classical in
theorem mesh_reliable (hm : 0 ≤ M) (hs : 0 < s) (hb : 0 < β)
    (hd : Design (order s) δ J) (hn : costFactor T ι β * price s δ ≤ N)
    (h : Moment P s) (he : ratio T ι s β * δ ≤ ε) :
    let V := dyadic (order s) δ J
    (V.survey T P).avg (fun w => Dark.mark
      (ε < During.distance G P (V.cappedBest T hm s δ N w).val)) ≤ β := by
  intro V
  let C := lossFactor T ι s β
  have hc := (costConstant_pos T ι hm).le
  have ha := errorConstant_nonneg T ι s hm
  have hp := price_pos s hd.accuracy
  have hC : 0 < C := inflate_pos hb ha
  have h₄ := pow_pos hd.accuracy 4
  have hb' (w : V.Record ι) :
      Dark.mark (ε < During.distance G P (V.cappedBest T hm s δ N w).val) =
      failure (During.distance G P (V.cappedBest T hm s δ N w).val ≤ ε) := by
    simp [Dark.mark,failure,← not_le]
  simp_rw [hb']
  refine (markov_two _ (f := fun w => (V.amount w : ℝ)) (g := V.loss T P)
    (fun _ => Nat.cast_nonneg _) (V.loss_nonneg T P)
    (mul_pos (inflate_pos hb hc) hp) (mul_pos hC h₄) ?_).trans ?_
  · intro w hw hl
    rw [cappedBest,ite_eq_right (not_lt_of_ge (Nat.cast_le.mp (hw.trans hn)))]
    exact (Mesh.predict (V.table T w) G hm h hs hd hC.le hl).trans he
  obtain ⟨h₁,h₂⟩ := means T P hs hd h
  exact (add_le_add
    ((div_le_div_of_nonneg_right h₁ (mul_pos (inflate_pos hb hc) hp).le).trans
      (tail_factor hb hc hp))
    ((div_le_div_of_nonneg_right h₂ (mul_pos hC h₄).le).trans
      (tail_factor hb ha h₄))).trans_eq (add_halves _)

open scoped Classical in
theorem mesh_success (hm : 0 ≤ M) (hs : 0 < s) (hb : 0 < β)
    (hd : Design (order s) δ J) (hn : costFactor T ι β * price s δ ≤ N)
    (he : ratio T ι s β * δ ≤ ε) :
    Dark.Achievable ι M G s β ε clean 2 N :=
  ⟨_,(dyadic (order s) δ J).physical T hm s δ N,
    fun P h => mesh_reliable T P hm hs hb hd hn h he⟩


end Plan
end Readout
end Wick
end QuantumLearning.Stationary
end

end Papers.quantum_learning_and_measurement
