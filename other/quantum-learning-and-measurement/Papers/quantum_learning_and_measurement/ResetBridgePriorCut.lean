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

public import Papers.quantum_learning_and_measurement.ResetBridgePriorRay

@[expose] public section

namespace Papers.quantum_learning_and_measurement
open Matrix MeasureTheory Filter Set
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate Kronecker Topology
    ENNReal
noncomputable section
namespace QuantumLearning.Reset.CosinePrior
variable {κ Ω d D : Type} [Fintype κ] [DecidableEq κ] [Fintype Ω]
  [Fintype d] [DecidableEq d] [Fintype D] [DecidableEq D]
  {h B ε δ : ℝ}
open QuantumLearning.Block QuantumLearning.Block.Lower
variable {s : Split D d} {q : Coordinates d κ}

open Real

theorem radius_eq (n : ℕ) (h : ℝ) : radius n h = 12 * h * √n := by
  unfold radius threshold
  ring

theorem radius_ge {n : ℕ} (hn : 0 < n) (hh : 0 ≤ h) : h ≤ radius n h := by
  rw [radius_eq]
  have ht : (1 : ℝ) ≤ √n := Real.one_le_sqrt.mpr (by exact_mod_cast hn)
  exact (show h ≤ 12 * h by linarith).trans (le_mul_of_one_le_right (by positivity) ht)

/-- `cut` is given by `max (min (2 - ‖perturb s q x‖ / radius (Fintype.card D) h) 1) 0`. -/
def cut (s : Split D d) (q : Coordinates d κ) (h : ℝ) (x : κ → ℝ) :=
  max (min (2 - ‖perturb s q x‖ / radius (Fintype.card D) h) 1) 0

theorem cut_cont (s : Split D d) (q : Coordinates d κ) (h : ℝ) : Continuous (cut s q h) := by
  unfold cut
  fun_prop

theorem cut_nonneg (s : Split D d) (q : Coordinates d κ) (h : ℝ) (x : κ → ℝ) :
    0 ≤ cut s q h x := le_max_right _ _

theorem cut_le (s : Split D d) (q : Coordinates d κ) (h : ℝ) (x : κ → ℝ) :
    cut s q h x ≤ 1 := max_le (min_le_right _ _) zero_le_one

variable [Nonempty D]
theorem cut_one (hh : 0 < h) {x : κ → ℝ} (hx : x ∉ outside s q h) : cut s q h x = 1 := by
  have hr := hh.trans_le (radius_ge (Fintype.card_pos (α := D)) hh.le)
  have ht := (div_le_one hr).mpr (not_lt.mp
    (show ¬ radius _ _ < ‖perturb s q x‖ from hx))
  unfold cut
  rw [min_eq_right (by linarith),max_eq_left zero_le_one]

theorem cut_support (hh : 0 < h) {x : κ → ℝ} (hx : cut s q h x ≠ 0) :
    ‖perturb s q x‖ ≤ 2 * radius (Fintype.card D) h := by
  have hr := hh.trans_le (radius_ge (Fintype.card_pos (α := D)) hh.le)
  by_contra! ht
  have hc := (lt_div_iff₀ hr).mpr ht
  exact hx (max_eq_right ((min_le_left _ _).trans (by linarith)))

theorem cut_lipschitz (hs : s.DoublesTrace) (hh : 0 < h)
    (q : Coordinates d κ) (x y : κ → ℝ) :
    |cut s q h x - cut s q h y| ≤ √(∑ i, (x i - y i)^2) / radius (Fintype.card D) h := by
  have hr := hh.trans_le (radius_ge (Fintype.card_pos (α := D)) hh.le)
  unfold cut
  apply (abs_max_sub_max_le_abs _ _ _).trans
  apply (abs_min_sub_min_le_max _ _ _ _).trans
  rw [sub_self,abs_zero,max_eq_left (abs_nonneg _), sub_sub_sub_cancel_left,
    ← sub_div, abs_div,abs_of_pos hr]
  apply div_le_div_of_nonneg_right _ hr.le
  refine (abs_norm_sub_norm_le _ _).trans ?_
  rw [norm_sub_rev,← map_sub]
  exact le_sqrt_of_sq_le (perturb_bound hs q (x-y))

theorem cut_axis (hs : s.DoublesTrace) (hh : 0 < h)
    (q : Coordinates d κ) (x : κ → ℝ) (i : κ) :
    LipschitzWith (Real.toNNReal ((radius (Fintype.card D) h)⁻¹))
      (fun t => cut s q h (Function.update x i t)) := by
  have hr := hh.trans_le (radius_ge (Fintype.card_pos (α := D)) hh.le)
  rw [lipschitzWith_iff_norm_sub_le]
  intro t u
  rw [Real.norm_eq_abs,Real.norm_eq_abs,Real.coe_toNNReal _ (by positivity),mul_comm,
    ← div_eq_mul_inv]
  apply (cut_lipschitz hs hh _ _ _).trans_eq
  rw [Finset.sum_eq_single i]
  · simp [Real.sqrt_sq_eq_abs]
  · intro j _ hj
    simp [Function.update_of_ne hj]
  · simp

end QuantumLearning.Reset.CosinePrior

end

end Papers.quantum_learning_and_measurement
