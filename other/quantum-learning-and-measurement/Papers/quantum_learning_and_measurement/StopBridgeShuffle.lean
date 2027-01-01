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

public import Papers.quantum_learning_and_measurement.StopBridgeDoubly

@[expose] public section

namespace Papers.quantum_learning_and_measurement
open Matrix Finset Module
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate
  InnerProductSpace Kronecker
noncomputable section
namespace Phase.MemorySchedule
open Phase.VectorMemory

variable {p : ℕ}
open Phase.UnitaryMemory

variable {k : ℕ} {y : Profile p}

namespace Cutoff
variable (c : Cutoff y k)

theorem mixing_after (x : Profile p) {i : Fin p} (hi : c.index ≤ i.val) (a : ℝ)
    (ha : ∀ j : Fin p, c.index ≤ j.val → j.val < k → x j = a)
    (hz : Supported x k) :
    (c.mixing *ᵥ x) i = c.fraction i * a := by
  have he (j : Fin p) :
      c.mixing i j * x j = if j.val < c.index then 0 else
        if j.val < k then c.fraction i / (k-c.index:ℕ) * a else 0 := by
    by_cases hj : j.val < c.index
    · simp [mixing,not_lt.mpr hi,hj]
    by_cases hu : j.val < k
    · simp [mixing,not_lt.mpr hi,hj,hu,ha j (le_of_not_gt hj) hu]
    · simp [mixing,not_lt.mpr hi,hj,hu,hz j (le_of_not_gt hu)]
  have h₁ : 0 < k-c.index := Nat.sub_pos_of_lt c.inside
  simp only [Matrix.mulVec,dotProduct,he]
  rw [sum_stages c.inside.le c.capacity,← mul_assoc,mul_div_cancel₀ _ (by positivity),
    mul_zero,add_zero]

theorem mixing_before (x : Profile p) {i : Fin p} (hi : i.val < c.index) :
    (c.mixing *ᵥ x) i = x i := by
  simp [Matrix.mulVec,dotProduct,mixing,hi]

theorem balanced (hy : ∀ i, 0 < y i) : c.mixing *ᵥ c.pool = y := by
  funext i
  by_cases hi : i.val < c.index
  · rw [c.mixing_before _ hi]
    simp [pool,hi]
  rw [c.mixing_after _ (le_of_not_gt hi) c.level _ c.supported,
    fraction,div_mul_cancel₀ _ (c.level_pos hy).ne']
  intro j hj hu
  simp [pool,not_lt.mpr hj,hu]

theorem marginal (i : Fin p) :
    (c.mixing *ᵥ (fun j => if j.val < k then (1:ℝ) else 0)) i =
      if i.val < c.index then 1 else c.fraction i := by
  by_cases hi : i.val < c.index
  · rw [c.mixing_before _ hi,ite_eq_left (hi.trans c.inside),ite_eq_left hi]
  rw [c.mixing_after _ (le_of_not_gt hi) 1 _ _,mul_one,ite_eq_right hi]
  · exact fun _ _ h => ite_eq_left h
  · exact fun _ h => ite_eq_right (not_lt.mpr h)

theorem subsets (hk : k < p) (h : Sorted y) (hy : ∀ i, 0 < y i) :
    ∃ w : Label p → ℝ, (∀ b, 0 ≤ w b) ∧ (∑ b, w b = 1) ∧
      ∀ i, ∑ b, w b * (if (b i).val < k then 1 else 0) =
        if i.val < c.index then 1 else c.fraction i := by
  obtain ⟨w,hw,ht,hs⟩ := exists_eq_sum_perm_of_mem_doublyStochastic (c.stochastic hk h hy)
  refine ⟨w,hw,ht,fun i => ?_⟩
  rw [← c.marginal i,← hs,Matrix.sum_mulVec,Finset.sum_apply]
  simp only [Matrix.smul_mulVec,Pi.smul_apply,Matrix.permMatrix_mulVec,Function.comp_apply,
    smul_eq_mul]

end Cutoff

theorem Counter.lottery (a : Counter p) (hk : 0 < k) :
    ∃ (B : Type) (_ : Fintype B), Nonempty (Lottery (a.step k).x (boost a.x) B) := by
  by_cases hp : p ≤ k
  · rw [a.keeps_full hp]
    exact lottery_equal _
  have hm : 0 < min p k := by omega
  change ∃ (B : Type) (_ : Fintype B), Nonempty (Lottery (a.next k) _ B)
  rw [next,dite_eq_left hm]
  exact lottery_of_matrix ((a.cutoff k hm).stochastic (by omega) a.sorted.boost
    (boost_pos a.x)) ((a.cutoff k hm).balanced (boost_pos a.x))

end Phase.MemorySchedule
end

end Papers.quantum_learning_and_measurement
