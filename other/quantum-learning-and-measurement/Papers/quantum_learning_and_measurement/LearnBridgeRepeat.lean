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

public import Papers.quantum_learning_and_measurement.LearnBridgeReadout

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Independent blocks and a two-sided scalar tail
-/

open scoped ComplexOrder Matrix.Norms.L2Operator MatrixOrder
open Matrix Finset
noncomputable section
namespace QuantumLearning.Block.Learn

variable {Ω : Type*} [Fintype Ω] {p : Ω → ℝ} {U V : Ω → Prop} {c b s : ℝ}

open scoped Classical in
/-- `chance` is given by `∑ w ∈ univ.filter U, p w`. -/
def chance (p : Ω → ℝ) (U : Ω → Prop) := ∑ w ∈ univ.filter U, p w

theorem chance_mono (hp : ∀ w, 0 ≤ p w) (hu : ∀ w, U w → V w) :
    chance p U ≤ chance p V := by
  classical
  apply sum_le_sum_of_subset_of_nonneg _ (fun w _ _ => hp w)
  intro w hw
  exact mem_filter.mpr ⟨mem_univ _, hu w (mem_filter.mp hw).2⟩

theorem chance_compl (hp : ∑ w, p w = 1) (U : Ω → Prop) :
    chance p U + chance p (fun w => ¬ U w) = 1 := by
  classical
  unfold chance
  convert (sum_filter_add_sum_filter_not univ U p).trans hp using 1
  congr 4

theorem chance_union {ι : Type*} {A : ι → Ω → Prop} {S : Finset ι}
    (hp : ∀ w, 0 ≤ p w) (hu : ∀ i ∈ S, chance p (A i) ≤ c) :
    chance p (fun w => ∃ i ∈ S, A i w) ≤ S.card * c := by
  classical
  let T := fun i => univ.filter (A i)
  apply le_trans _ (le_trans (sum_biUnion_bound S T hp) (b := ∑ i ∈ S, ∑ w ∈ T i, p w) ?_)
  · unfold chance
    generalize he : (fun w => ∃ i ∈ S, A i w) = P
    apply sum_le_sum_of_subset_of_nonneg _ (fun w _ _ => hp w)
    intro w hw
    have h := (mem_filter.mp hw).2
    rw [← he] at h
    obtain ⟨i, hi, ha⟩ := h
    exact mem_biUnion.mpr ⟨i, hi, mem_filter.mpr ⟨mem_univ _, ha⟩⟩
  rw [← nsmul_eq_mul, ← sum_const]
  exact sum_le_sum hu

theorem chance_abs {X : Ω → ℝ} (hp : ∀ w, 0 ≤ p w) (hs : 0 ≤ s)
    (h₁ : ∑ w, Real.exp (s * X w) * p w ≤ Real.exp c)
    (h₂ : ∑ w, Real.exp (-s * X w) * p w ≤ Real.exp c) :
    chance p (fun w => b < |X w|) ≤ 2 * Real.exp (c - s * b) := by
  classical
  let f := fun w => Real.exp (s * X w) * p w + Real.exp (-s * X w) * p w
  rw [Real.exp_sub, ← mul_div_assoc, le_div_iff₀ (Real.exp_pos _), chance, Finset.sum_mul]
  calc
    _ ≤ ∑ w ∈ univ.filter (fun w => b < |X w|), f w := by
      apply sum_le_sum
      intro w hw
      have hw' := (mem_filter.mp hw).2
      have h := mul_le_mul_of_nonneg_left hw'.le hs
      rw [mul_comm (p w)]
      rcases le_total 0 (X w) with h0 | h0
      · rw [abs_of_nonneg h0] at h
        exact (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr h) (hp _)).trans
          (le_add_of_nonneg_right (mul_nonneg (Real.exp_pos _).le (hp _)))
      · rw [abs_of_nonpos h0, mul_neg, ← neg_mul] at h
        exact (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr h) (hp _)).trans
          (le_add_of_nonneg_left (mul_nonneg (Real.exp_pos _).le (hp _)))
    _ ≤ ∑ w, f w := by
      apply sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
      intro w _ _
      exact add_nonneg (mul_nonneg (Real.exp_pos _).le (hp _))
        (mul_nonneg (Real.exp_pos _).le (hp _))
    _ ≤ _ := by
      unfold f
      rw [sum_add_distrib, two_mul]
      exact add_le_add h₁ h₂

namespace Readout

variable {D : Type*} [Fintype D] [DecidableEq D] {t n : ℕ}
  {Y : Type} [Fintype Y] (R : Readout D t Y) {Q ρ : Mat D}

/-- `estimate` is given by `((n:ℝ) * t)⁻¹ • ∑ j, R.report (w j)`. -/
def estimate (w : Fin n → Y) := ((n:ℝ) * t)⁻¹ • ∑ j, R.report (w j)

theorem estimate_self (w : Fin n → Y) : IsSelfAdjoint (R.estimate w) := by
  apply IsSelfAdjoint.smul (IsSelfAdjoint.all _)
  unfold IsSelfAdjoint
  rw [star_sum]
  exact sum_congr rfl fun j _ => (R.hermitian _).star_eq

theorem score_sum (Q ρ : Mat D) (hn : 0 < n) (ht : 0 < t) (w : Fin n → Y) :
    (n:ℝ) * t * mass Q (R.estimate w - ρ) = ∑ j, R.centered Q ρ (w j) := by
  have h : (n:ℝ) * t ≠ 0 := by positivity
  rw [mass_comm, mass_sub, estimate, mass_smul, mass_sum, mul_sub, mul_inv_cancel_left₀ h]
  simp only [centered, sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  simp_rw [mass_comm Q]
  rw [mul_assoc]

theorem product_mgf (Q ρ : Mat D) (s : ℝ) (n : ℕ) :
    ∑ w : Fin n → Y, Real.exp (s * ∑ j, R.centered Q ρ (w j)) * iid (R.prob ρ) w =
      R.MGF Q ρ s ^ n := by
  calc
    _ = ∑ w : Fin n → Y, ∏ j, Real.exp (s * R.centered Q ρ (w j)) * R.prob ρ (w j) := by
      apply sum_congr rfl
      intro w _
      rw [Finset.mul_sum, Real.exp_sum, prod_mul_distrib]
      rfl
    _ = ∏ _j : Fin n, R.MGF Q ρ s :=
      (Fintype.prod_sum (fun (_ : Fin n) (y : Y) =>
        Real.exp (s * R.centered Q ρ y) * R.prob ρ y)).symm
    _ = _ := by rw [prod_const, card_univ, Fintype.card_fin]

theorem simultaneous_mgf (hρ : Mixed ρ) (h : R.Controlled Q s) (n : ℕ) :
    ∑ w : Fin n → Y, Real.exp (s * ∑ j, R.centered Q ρ (w j)) * iid (R.prob ρ) w ≤
      Real.exp (n * (16 * s ^ 2 * (Real.sqrt t + t * mass Q ρ))) := by
  rw [product_mgf, Real.exp_natCast_mul]
  refine pow_le_pow_left₀ ?_ (h ρ hρ) n
  exact sum_nonneg fun y _ => mul_nonneg (Real.exp_pos _).le (R.prob_nonneg hρ y)

theorem score_tail (hρ : Mixed ρ) (hs : 0 ≤ s) (h₁ : R.Controlled Q s)
    (h₂ : R.Controlled Q (-s)) (hn : 0 < n) (ht : 0 < t) (b : ℝ) :
    chance (iid (R.prob ρ)) (fun w : Fin n → Y => b < |mass Q (R.estimate w - ρ)|) ≤
    2 * Real.exp (n * (16 * s ^ 2 * (Real.sqrt t + t * mass Q ρ)) - s * (n * t * b)) := by
  have h₂' := R.simultaneous_mgf hρ h₂ n
  rw [neg_sq] at h₂'
  have hp := iid_nonneg (t := n) (R.prob_nonneg hρ)
  refine (chance_mono hp ?_).trans (chance_abs hp hs (R.simultaneous_mgf hρ h₁ n) h₂')
  intro w hw
  have hh : 0 < (n:ℝ) * t := by positivity
  rw [← R.score_sum _ _ hn ht, abs_mul, abs_of_pos hh]
  exact mul_lt_mul_of_pos_left hw hh

end Readout


end QuantumLearning.Block.Learn
end

end Papers.quantum_learning_and_measurement
