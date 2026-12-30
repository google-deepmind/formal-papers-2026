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

public import Papers.quantum_learning_and_measurement.ResetBridgeGeometric

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Number of endpoints and minimum atom for the rounded grid
-/

open Finset Filter Topology
noncomputable section
namespace QuantumLearning.ResetInventory

open StopTail

namespace Geometric

variable {M : ℝ} {L n : ℕ} {g : Grid n}


lemma bounded (M : ℝ) (L j : ℕ) : (grid M L).b j ≤ L := min_le_left _ _

lemma positive {i : ℕ} (hi : 0 < i) (hi' : i ≤ count M L) :
    0 < ((grid M L).b i : ℝ) := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi.ne'
  exact Nat.cast_pos.mpr (Nat.zero_lt_of_lt ((grid M L).step _ hi'))

lemma count_aux (hm : 1 ≤ M) {i : ℕ} (hi : i < count M L) :
    (i : ℝ) ≤ 1 + (M+1)*Real.log ((grid M L).b i) := by
  induction i with
  | zero => simp [(grid M L).origin]
  | succ i ih =>
    have hp : 0 < M := by linarith
    have hb := ih (Nat.lt_of_succ_lt hi)
    have ht := positive (M := M) (L := L) (i := i+1) (by omega) hi.le
    by_cases h : i = 0
    · subst i
      rw [Nat.cast_one]
      exact le_add_of_nonneg_right (mul_nonneg (by linarith)
        (Real.log_nonneg (Nat.one_le_cast.mpr (Nat.cast_pos.mp ht))))
    have h' := positive (M := M) (L := L) (i := i) (by omega) (by omega)
    have hu := log_below h' ht
    have h₁ : 1 ≤ (M+1)*(((grid M L).b (i+1) - ((grid M L).b i : ℝ)) /
        (grid M L).b (i+1)) := by
      rw [← mul_div_assoc,le_div_iff₀ ht,one_mul]
      exact exact_step hp hi
    have h₂ := h₁.trans (mul_le_mul_of_nonneg_left hu (by linarith))
    rw [Nat.cast_add_one]
    linarith only [h₂,hb]

theorem count_bound (hm : 1 ≤ M) (hL : 0 < L) (h : Real.log L ≤ M) :
    (count M L : ℝ) ≤ 4*M^2 := by
  have hr := count_pos M hL
  let i := count M L-1
  have hi : i < count M L := by unfold i;omega
  have hb : Real.log ((grid M L).b i) ≤ Real.log L := by
    by_cases hz : i = 0
    · rw [hz,(grid M L).origin,Nat.cast_zero,Real.log_zero]
      exact Real.log_nonneg (Nat.one_le_cast.mpr hL)
    exact Real.log_le_log (positive (by omega) hi.le) (Nat.cast_le.mpr (bounded _ _ _))
  have h' := (count_aux hm hi).trans (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left (hb.trans h) (by linarith)))
  have he : (count M L : ℝ) = i+1 := by exact_mod_cast (show count M L = i+1 by unfold i;omega)
  nlinarith only [hm,h',he]

lemma height_le {i : ℕ} (hi : i < count M L) :
    (grid M L).height i ≤ 2*((grid M L).b (i+1) : ℝ) := by
  unfold Grid.height
  linarith only [Nat.cast_lt (α := ℝ) |>.mpr ((grid M L).step _ hi)]

lemma height_cap {i : ℕ} (hi : i < count M L) : (grid M L).height i ≤ 2*L :=
  (height_le hi).trans (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (bounded _ _ _))
    (by norm_num))

lemma height_gap (hm : 1 ≤ M) {i : ℕ} (hi : i + 1 < count M L) :
    (grid M L).height i ≤ 4*M*((grid M L).height (i+1)-(grid M L).height i) := by
  have hx := exact_step (show 0 < M by linarith) hi
  have hw := (grid M L).width_pos (Nat.lt_of_succ_lt hi)
  have he : (grid M L).width i ≤ (grid M L).height (i+1)-(grid M L).height i := by
    unfold Grid.height Grid.width
    linarith only [Nat.cast_lt (α := ℝ) |>.mpr ((grid M L).step _ hi)]
  refine (height_le (Nat.lt_of_succ_lt hi)).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left he (by linarith : 0 ≤ 4*M))
  linarith only [hx,mul_le_mul_of_nonneg_right hm hw.le]

lemma atom_bound {a b : ℝ} (hm : 1 ≤ M) (ha : 0 < a) (hb : 0 < b)
    (hu : b ≤ 2 * L) (hv : a ≤ 4 * M * (b - a)) :
    1/(16*M*(L:ℝ)^2) ≤ (1/a)^2 - (1/b)^2 := by
  have hp : 0 < M := by linarith
  have hL : 0 < (L : ℝ) := by linarith
  have hg : 0 ≤ b-a := nonneg_of_mul_nonneg_right (ha.le.trans hv) (by linarith)
  calc
    _ ≤ 1/(4*M*b^2) := one_div_le_one_div_of_le (by positivity) (by
      linarith only [mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hb.le hu 2) hp.le])
    _ ≤ (b-a)/(a*b^2) := by field_simp;linarith only [hv]
    _ ≤ _ := by
      field_simp
      nlinarith only [mul_nonneg hb.le hg]

theorem atom_lower (hm : 1 ≤ M) (hL : 0 < L) (i : ℕ) (hi : i < count M L) :
    1 / (16 * M * (L : ℝ)^2) ≤ (grid M L).atom 0 i := by
  let g := grid M L
  have he (j) (hj : j < count M L) : g.ideal 0 j = (1/g.height j)^2 :=
    (g.atom_tail _ _).symm.trans (reach_formula _ (first M hL) hj)
  rw [Grid.atom,he i hi]
  have ha := g.height_pos hi
  by_cases h : i+1 < count M L
  · rw [he _ h]
    exact atom_bound hm ha (g.height_pos h) (height_cap h) (height_gap hm h)
  have hx : i+1 = count M L := by omega
  rw [hx,Grid.ideal_end,sub_zero,div_pow,one_pow]
  apply one_div_le_one_div_of_le (by positivity)
  have hw := pow_le_pow_left₀ ha.le (height_cap hi) 2
  linarith only [hw,mul_le_mul_of_nonneg_right hm (sq_nonneg (L:ℝ)),sq_nonneg (L:ℝ)]

end Geometric
end QuantumLearning.ResetInventory

end

end Papers.quantum_learning_and_measurement
