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

public import Papers.quantum_learning_and_measurement.StreamTestUpper
public import Papers.quantum_learning_and_measurement.StreamTestScaled
public import Mathlib.Analysis.Real.Pi.Bounds

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# The 32 exact directions for list discrimination

A common angle is chosen for the sum of complex contrasts. The selection
works for any family of exact optimizers, even when some directions have
multiple maximizing blocks. The clipped score and the unrestricted upper
bound are stated together for use in the three-test argument.
-/

open Matrix Real
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator

noncomputable section
namespace Phase.Stream

theorem cos_grid_199 : 199/200 < Real.cos (π / 32) := by
  apply lt_of_lt_of_le _ Real.one_sub_sq_div_two_le_cos
  have hp := pow_le_pow_left₀ Real.pi_pos.le Real.pi_lt_d2.le 2
  linarith

theorem grid_arithmetic {κ t : ℝ} (hk : 0 ≤ κ) (ht : t ≤ min 1 (21 / 32 * κ)) :
    t ≤ 33/50 * min (199/200 * κ) (50/33) := by
  rw [← div_le_iff₀' (by norm_num)]
  obtain ⟨hu,hv⟩ := le_min_iff.mp ht
  exact le_min (by linarith) (by linarith)

variable {ι : Type} [Fintype ι] {n : ι → Type}
  [∀ i, Fintype (n i)] [∀ i, DecidableEq (n i)]
  {V : Spaces n} {X Y Z : ∀ i, Mat (n i)}

lemma binaryDirected_le_score (hx : ∀ i, proc (V i) (X i))
    (hy : ∀ i, proc (V i) (Y i)) (hz : ∀ i, cross (V i) (Z i)) (j : Fin 32) :
    binaryDirected X Y (root32 j) Z ≤ binaryScore X Y Z := by
  apply div_le_div_of_nonneg_right _ (binaryCharge_pos hx hy hz).le
  exact (Complex.re_le_norm _).trans_eq (by rw [norm_mul, norm_root32, one_mul])

lemma binaryDirected_exists (hx : ∀ i, proc (V i) (X i))
    (hy : ∀ i, proc (V i) (Y i)) (hz : ∀ i, cross (V i) (Z i)) :
    ∃ j : Fin 32, Real.cos (π / 32) * binaryScore X Y Z ≤ binaryDirected X Y (root32 j) Z := by
  obtain ⟨j,hj⟩ := phase_rounding (binaryContrast X Y Z)
  refine ⟨j,?_⟩
  rw [binaryScore, ← mul_div_assoc]
  exact div_le_div_of_nonneg_right hj (binaryCharge_pos hx hy hz).le

/-- One SDP solution for each of the 32 common phases. -/
def binaryGrid (V : Spaces n) (X Y : ∀ i, Mat (n i))
    (u : Fin 32 → ℝ) (W : Fin 32 → ∀ i, Mat (n i)) : Prop :=
  ∀ j, binaryScaled V X Y (u j) (W j) ∧
    ∀ r U, binaryScaled V X Y r U →
      binaryObjective X Y (root32 j) U ≤ binaryObjective X Y (root32 j) (W j)

/-- The clipped list score appearing in the grid comparison. -/
def binaryK (V : Spaces n) (X Y : ∀ i, Mat (n i)) :=
  min (199/200 * kappa V X Y) (50/33)

variable [∀ i, Nonempty (n i)] {u : Fin 32 → ℝ} {W : Fin 32 → ∀ i, Mat (n i)}

theorem binaryGrid.exists_solutions (hv : ∀ i, traceless (V i))
    (hx : ∀ i, proc (V i) (X i)) (hy : ∀ i, proc (V i) (Y i)) :
    ∃ u W, binaryGrid V X Y u W := by
  choose u W h using fun j => binaryScaled.attained hv hx hy (root32 j)
  exact ⟨u,W,h⟩

theorem binaryGrid.best (h : binaryGrid V X Y u W) (hv : ∀ i, traceless (V i))
    (hx : ∀ i, proc (V i) (X i)) (hy : ∀ i, proc (V i) (Y i)) :
    ∃ j : Fin 32, (∀ i, cross (V i) (((u j)⁻¹ • W j) i)) ∧
      (∀ l, binaryScore X Y ((u l)⁻¹ • W l) ≤ binaryScore X Y ((u j)⁻¹ • W j)) ∧
      Real.cos (π / 32) * kappa V X Y ≤ binaryScore X Y ((u j)⁻¹ • W j) := by
  obtain ⟨j,_,hj⟩ := Finset.univ.exists_max_image
    (fun l => binaryScore X Y ((u l)⁻¹ • W l)) Finset.univ_nonempty
  refine ⟨j,(h j).1.recover.1,fun l => hj l (Finset.mem_univ l),?_⟩
  obtain ⟨Z,hz,hk⟩ := kappa_attained hv hx hy
  obtain ⟨l,hl⟩ := binaryDirected_exists hx hy hz
  rw [hk] at hl
  apply le_trans _ (hj l (Finset.mem_univ l))
  apply le_trans _ (binaryDirected_le_score hx hy (h l).1.recover.1 l)
  have hmax := (h l).2 _ _ (binaryScaled.of_cross hx hy hz)
  rw [binaryObjective_rescaled] at hmax
  apply (hl.trans hmax).trans_eq
  obtain ⟨A,_,hu,hw⟩ := (binaryScaled.parameterization hx hy).mp (h l).1
  rw [hw, inv_smul_smul₀ (h l).1.positive.ne', hu, binaryObjective_rescaled]

variable [DecidableEq ι]

/-- The two inequalities of the grid comparison for any exact maximizers. -/
theorem binaryGrid.guarantee (h : binaryGrid V X Y u W) (hv : ∀ i, traceless (V i))
    (hx : ∀ i, proc (V i) (X i)) (hy : ∀ i, proc (V i) (Y i)) :
    ∃ j : Fin 32, (∀ i, cross (V i) (((u j)⁻¹ • W j) i)) ∧
      (∀ l, binaryScore X Y ((u l)⁻¹ • W l) ≤ binaryScore X Y ((u j)⁻¹ • W j)) ∧
      binaryK V X Y * binaryCharge X Y ((u j)⁻¹ • W j) ≤
        ‖binaryContrast X Y ((u j)⁻¹ • W j)‖ ∧
      tAll V X Y ≤ 33/50 * binaryK V X Y := by
  obtain ⟨j,hz,hbest,hcos⟩ := h.best hv hx hy
  refine ⟨j,hz,hbest,?_,grid_arithmetic (kappa_nonneg hv hx hy) (tAll_upper hv hx hy)⟩
  have hs := (mul_le_mul_of_nonneg_right cos_grid_199.le (kappa_nonneg hv hx hy)).trans hcos
  exact (le_div_iff₀ (binaryCharge_pos hx hy hz)).mp ((min_le_left _ _).trans hs)

/-- Feasible local blocks and a scalar suitable for the subsequent interference tests. -/
theorem grid_bound (hv : ∀ i, traceless (V i))
    (hx : ∀ i, proc (V i) (X i)) (hy : ∀ i, proc (V i) (Y i)) :
    ∃ (k : ℝ) (W : ∀ i, Mat (n i)), 0 ≤ k ∧ k ≤ 50/33 ∧ (∀ i, cross (V i) (W i)) ∧
      k * (11/32 + ∑ i, (1 - rp (mid (X i) (Y i)) (W i))) ≤
        ‖∑ i, ((Y i - X i) * W i).trace‖ ∧ tAll V X Y ≤ 33/50 * k := by
  obtain ⟨u,W,h⟩ := binaryGrid.exists_solutions hv hx hy
  obtain ⟨j,hz,_,hs,ht⟩ := h.guarantee hv hx hy
  have hk := kappa_nonneg hv hx hy
  exact ⟨binaryK V X Y,(u j)⁻¹ • W j,le_min (by positivity) (by norm_num),
    min_le_right _ _,hz,hs,ht⟩


end Phase.Stream
end

end Papers.quantum_learning_and_measurement
