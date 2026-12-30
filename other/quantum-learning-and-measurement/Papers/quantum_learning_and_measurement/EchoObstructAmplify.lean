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

public import Papers.quantum_learning_and_measurement.EchoObstructThree

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Amplification by testing all powers up to n

The telescoping product runs over normalized complex numbers.  A lower
bound on the target modulus prevents the normalization from hiding a phase.
-/

noncomputable section
namespace Phase.UnitaryMemory

theorem echoChannel_modulus {n : ℕ} {u : ℝ} (hu : (n : ℝ) * u ^ 2 ≤ 1 / 64) :
    ‖echoChannelObs (echoComm u)‖ ≤ 1 ∧
      1/2 ≤ ‖echoChannelObs (echoComm u)‖^n := by
  rw [echoChannel_norm]
  let y := Real.sin u ^ 2
  have hy : 0 ≤ y := sq_nonneg _
  have h1 : y ≤ 1 := by
    unfold y
    nlinarith only [Real.sin_sq_add_cos_sq u, sq_nonneg (Real.cos u)]
  have hn : (n : ℝ)*y ≤ 1/64 :=
    (mul_le_mul_of_nonneg_left (echoSin_sq_upper u) (Nat.cast_nonneg _)).trans hu
  have h2 : y^3*(1-y) ≤ y :=
    (mul_le_of_le_one_right (by positivity) (show 1-y ≤ 1 by linarith)).trans
      ((pow_le_pow_of_le_one hy h1 (show 1 ≤ 3 by decide)).trans_eq (pow_one _))
  have h3 : 0 ≤ y^3*(1-y) := mul_nonneg (by positivity) (sub_nonneg.mpr h1)
  change 1 - 8*y^3*(1-y) ≤ 1 ∧ 1/2 ≤ (1 - 8*y^3*(1-y))^n
  refine ⟨by linarith, ?_⟩
  have h4 : (n : ℝ)*(8*y^3*(1-y)) ≤ 1/8 := by
    linarith only [hn, mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg (α := ℝ) n)]
  by_cases hz : n = 0
  · subst n
    norm_num
  have h5 : 1 ≤ (n : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hz
  have ha : -2 ≤ -(8*y^3*(1-y)) := by
    nlinarith only [h3, h4, mul_le_mul_of_nonneg_right h5 h3]
  rw [sub_eq_add_neg]
  apply le_trans _ (one_add_mul_le_pow ha n)
  linarith only [h4]

private lemma echo_geometric {v : ℂ} {n : ℕ} (h : ∀ j : ℕ, j < n → ‖v^j - 1‖ ≤ 1/4) :
    ‖v-1‖ * (3*(n : ℝ)/4) ≤ ‖v^n-1‖ := by
  have hsum : 3*(n : ℝ)/4 ≤ (∑ j ∈ Finset.range n, v^j).re := by
    rw [Complex.re_sum]
    calc
      _ = ∑ _ ∈ Finset.range n, (3/4 : ℝ) := by simp; ring
      _ ≤ _ := by
        refine Finset.sum_le_sum fun j hj => ?_
        have ha := (Complex.re_le_norm (1-v^j)).trans
          ((norm_sub_rev _ _).trans_le (h j (Finset.mem_range.mp hj)))
        rw [Complex.sub_re, Complex.one_re] at ha
        linarith
  have hh := mul_le_mul_of_nonneg_left (hsum.trans (Complex.re_le_norm _)) (norm_nonneg (v-1))
  rwa [← norm_mul, mul_geom_sum] at hh

theorem echoPowerAmplification {z w : ℂ} {n : ℕ} (hn : 1 ≤ n)
    (hw : ‖w‖ ≤ 1) (hpow : 1 / 2 ≤ ‖w‖ ^ n)
    {D : ℝ} (htest : ∀ j : ℕ, 1 ≤ j → j ≤ n → ‖z^j - w^j‖ ≤ 2*D) :
    1/16 ≤ D ∨ (n : ℝ)*‖z-w‖ ≤ 6*D := by
  by_cases hd : 1/16 ≤ D
  · exact Or.inl hd
  right
  have hD : 0 ≤ D := by linarith [htest n hn le_rfl, norm_nonneg (z^n - w^n)]
  have hwj (j : ℕ) (hj : j ≤ n) : 1/2 ≤ ‖w^j‖ := by
    rw [norm_pow]
    exact hpow.trans (pow_le_pow_of_le_one (norm_nonneg _) hw hj)
  have hne (j : ℕ) (hj : j ≤ n) : w^j ≠ 0 :=
    norm_pos_iff.mp (lt_of_lt_of_le (by norm_num) (hwj j hj))
  let v := z / w
  have hv (j : ℕ) (hj : j ≤ n) : ‖v^j - 1‖ ≤ 4*D := by
    by_cases hz : j = 0
    · subst j
      simpa using (show 0 ≤ 4*D by positivity)
    rw [show v = z / w from rfl, div_pow, div_sub_one (hne j hj), norm_div,
      div_le_iff₀ (norm_pos_iff.mpr (hne j hj))]
    linarith only [htest j (Nat.one_le_iff_ne_zero.mpr hz) hj,
      mul_le_mul_of_nonneg_left (hwj j hj) hD]
  have hh := (echo_geometric (v := v) (n := n) (by
    intro j hj
    linarith [hv j hj.le])).trans (hv n le_rfl)
  have hw0 : w ≠ 0 := by simpa using hne 1 hn
  have hzw : ‖z-w‖ ≤ ‖v-1‖ := by
    rw [show z-w = (v-1)*w by unfold v; rw [sub_mul, div_mul_cancel₀ _ hw0, one_mul],
      norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg _) hw
  linarith only [hD, hh, mul_le_mul_of_nonneg_left hzw (Nat.cast_nonneg (α := ℝ) n)]

theorem echoPowerWitness {z w : ℂ} {n : ℕ} (hn : 1 ≤ n)
    (hw : ‖w‖ ≤ 1) (hpow : 1 / 2 ≤ ‖w‖ ^ n) {a : ℝ}
    (ha : a ≤ ‖z - w‖) (hsmall : (n : ℝ) * a ≤ 1 / 4) :
    ∃ j : ℕ, (1 ≤ j ∧ j ≤ n) ∧ (n : ℝ)*a/6 ≤ ‖z^j-w^j‖/2 := by
  obtain ⟨j,hj,hmax⟩ := Finset.exists_max_image (Finset.Icc 1 n)
    (fun k => ‖z^k-w^k‖) ⟨n, Finset.mem_Icc.mpr ⟨hn, le_rfl⟩⟩
  refine ⟨j,Finset.mem_Icc.mp hj,?_⟩
  have ht (k : ℕ) (hk : 1 ≤ k) (hk' : k ≤ n) : ‖z^k-w^k‖ ≤ 2*(‖z^j-w^j‖/2) := by
    linarith only [hmax k (Finset.mem_Icc.mpr ⟨hk,hk'⟩)]
  rcases echoPowerAmplification hn hw hpow ht with h|h
  · linarith
  linarith only [h, mul_le_mul_of_nonneg_left ha (Nat.cast_nonneg (α := ℝ) n)]

end Phase.UnitaryMemory
end

end Papers.quantum_learning_and_measurement
