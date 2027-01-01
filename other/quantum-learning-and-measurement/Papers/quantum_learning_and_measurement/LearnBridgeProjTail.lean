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

public import Papers.quantum_learning_and_measurement.LearnBridgeProjOuter

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Tail recovery from the final band for all dyadic cutoffs
-/

open MeasureTheory Filter Finset
open scoped ENNReal Topology ComplexConjugate Real
noncomputable section
namespace QuantumLearning.Stationary
namespace Dark
namespace Project
open ProductTest Samples Wick.Readout Bands Spectrum

variable {s M G t u v A b : ℝ} {ℓ l d k j : ℕ} {n : ℤ}
    {ι : Type} [Fintype ι] {P Q : Spectrum ι M} {B : BinaryDevice} {T : Tuning M G}

variable {δ C : ℝ} {p J N : ℕ} {S : Finset ℤ}

open scoped Classical in
/-- `smallCost` is given by `Original.dimension ι * (8*M) * (1+2*(⌊s⌋₊:ℝ))^s`. -/
def smallCost (ι : Type) [Fintype ι] (M s : ℝ) :=
  Original.dimension ι * (8*M) * (1+2*(⌊s⌋₊:ℝ))^s

open scoped Classical in
theorem smallCost_nn (ι : Type) [Fintype ι] (hM : 0 ≤ M) (s : ℝ) :
    0 ≤ smallCost ι M s := by
  unfold smallCost Original.dimension
  positivity

open scoped Classical in
theorem small (P Q : Spectrum ι M) (hd : Cover s δ J)
    (hJ : ¬(J ≠ 0 ∧ 2*⌊s⌋₊ ≤ 2^J)) (S : Finset ℤ) :
    ∑ n ∈ S, difference P Q n ≤ smallCost ι M s * δ := by
  have hsize : size J ≤ 1 + 2 * (⌊s⌋₊:ℝ) := by
    by_cases hz : J = 0
    · rw [hz,size_zero]
      exact le_add_of_nonneg_right (by positivity)
    have hx : 2^J < 2*⌊s⌋₊ := lt_of_not_ge (fun h => hJ ⟨hz,h⟩)
    unfold size
    exact_mod_cast (show 2^J ≤ 1 + 2*⌊s⌋₊ by omega)
  have hd' : 1 ≤ (1 + 2 * (⌊s⌋₊:ℝ))^s * δ := by
    rw [mul_comm]
    exact hd.reach.trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (size_pos _).le hsize hd.positive.le) hd.accuracy.le)
  have hm := P.nonneg
  have hc : 0 ≤ Original.dimension ι := Real.sqrt_nonneg _
  have ht (W : Spectrum ι M) : ∑ n ∈ S, W.both n ≤ 4*M :=
    (W.both_total.summable.sum_le_tsum _ (fun _ _ => W.both_nonneg _)).trans
      (W.both_total.tsum_eq.le.trans (mul_le_mul_of_nonneg_left W.mass (by norm_num)))
  have hh (n : ℤ) : difference P Q n ≤ Original.dimension ι * (P.both n + Q.both n) :=
    (Original.size_upper _).trans (mul_le_mul_of_nonneg_left
      ((norm_sub_le _ _).trans (add_le_add (target_bound _ _) (target_bound _ _))) hc)
  refine (sum_le_sum fun n _ => hh n).trans ?_
  rw [← mul_sum,sum_add_distrib,smallCost,mul_assoc _ _ δ]
  exact (mul_le_mul_of_nonneg_left (show (∑ n ∈ S, P.both n) + ∑ n ∈ S, Q.both n ≤ 8*M by
    linarith [ht P,ht Q]) hc).trans (le_mul_of_one_le_right (by positivity) hd')

open scoped Classical in
/-- `tailCost` is given by `outerCost ι M s p + smallCost ι M s ^ p`. -/
def tailCost (ι : Type) [Fintype ι] (M s : ℝ) (p : ℕ) :=
  outerCost ι M s p + smallCost ι M s ^ p

open scoped Classical in
theorem tail [Nonempty ι] (hP : Moment P s) (hQ : Moment Q s) (hd : Cover s δ J)
    (hp : 1 ≤ p) (hS : ∀ n ∈ S, n ∉ frame J) :
    ∑ n ∈ S, difference P Q n ^ p ≤ tailCost ι M s p * (δ^p + last P Q p J) := by
  have hm := P.nonneg
  have hc := outerCost_nn ι hm hd.positive p
  have hx := smallCost_nn ι hm s
  have hl := last_nn P Q p J
  have hδ := hd.accuracy
  rw [tailCost,add_mul]
  by_cases hw : J ≠ 0 ∧ 2*⌊s⌋₊ ≤ 2^J
  · exact le_add_of_le_of_nonneg (outer hP hQ hd hw.1 hw.2 hp hS) (by positivity)
  refine le_add_of_nonneg_of_le (by positivity) ?_
  refine (sum_power S _ (difference_nn P Q) hp).trans ((pow_le_pow_left₀
    (sum_nonneg fun _ _ => difference_nn _ _ _) (small P Q hd hw S) p).trans ?_)
  rw [mul_pow]
  exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hl) (by positivity)

open scoped Classical in
/-- Abbreviation for `{n : ℤ // 2*(2:ℤ)^J ≤ n}`. -/
abbrev Outside (J : ℕ) := {n : ℤ // 2*(2:ℤ)^J ≤ n}

open scoped Classical in
theorem tail_series [Nonempty ι] (hP : Moment P s) (hQ : Moment Q s) (hd : Cover s δ J)
    (hp : 1 ≤ p) :
    Summable (fun n : Outside J => difference P Q n.val ^ p) ∧
    ∑' n : Outside J, difference P Q n.val ^ p ≤
      tailCost ι M s p * (δ^p + last P Q p J) := by
  have hf : 0 ≤ fun n : Outside J => difference P Q n.val ^ p :=
    fun _ => pow_nonneg (difference_nn _ _ _) _
  have he (A : Finset (Outside J)) : ∑ i ∈ A, difference P Q i.val ^ p ≤
      tailCost ι M s p * (δ^p + last P Q p J) := by
    have ht : ∀ n ∈ A.image Subtype.val, n ∉ frame J := by
      intro n hn h
      obtain ⟨i,_,rfl⟩ := mem_image.mp hn
      have hu := (mem_Ioo.mp h).2
      rw [pow_succ'] at hu
      exact hu.not_ge i.property
    simpa only [sum_image Subtype.val_injective.injOn] using tail hP hQ hd hp ht
  exact ⟨summable_of_sum_le hf he,Real.tsum_le_of_sum_le hf he⟩


end Project
end Dark
end QuantumLearning.Stationary
end

end Papers.quantum_learning_and_measurement
