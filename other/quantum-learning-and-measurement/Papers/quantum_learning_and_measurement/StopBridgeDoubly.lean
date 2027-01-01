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

public import Papers.quantum_learning_and_measurement.StopBridgeFraction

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

/-- `mixing` is given by `Matrix.of fun i j => if i.val < c.index then if j = i then 1 else 0 else
if j.val < c.index then 0 else if j.val < k then c.fraction i / (k-c.index:ℕ) else (1 - c.fraction
i) / (p-k:ℕ)`. -/
def mixing : Matrix (Fin p) (Fin p) ℝ :=
  Matrix.of fun i j =>
    if i.val < c.index then if j = i then 1 else 0
    else if j.val < c.index then 0
    else if j.val < k then c.fraction i / (k-c.index:ℕ)
    else (1 - c.fraction i) / (p-k:ℕ)

theorem mixing_nonneg (h : Sorted y) (hy : ∀ i, 0 < y i) (i j : Fin p) :
    0 ≤ c.mixing i j := by
  rw [mixing,Matrix.of_apply]
  split
  · split <;> norm_num
  · next hi =>
    obtain ⟨hl,hu⟩ := c.fraction_unit h hy (i:=i) (le_of_not_gt hi)
    split
    · exact le_rfl
    split
    · exact div_nonneg hl (by positivity)
    exact div_nonneg (sub_nonneg.mpr hu) (by positivity)

theorem mixing_row (hk : k < p) (i : Fin p) : ∑ j, c.mixing i j = 1 := by
  by_cases hi : i.val < c.index
  · simp [mixing,hi]
  have h₁ : 0 < k-c.index := Nat.sub_pos_of_lt c.inside
  have h₂ : 0 < p-k := Nat.sub_pos_of_lt hk
  simp only [mixing,Matrix.of_apply,ite_eq_right hi]
  rw [sum_stages c.inside.le c.capacity,mul_div_cancel₀ _ (by positivity),
    mul_div_cancel₀ _ (by positivity),add_sub_cancel]

theorem mixing_first {j : Fin p} (hj : j.val < c.index) :
    ∑ i, c.mixing i j = 1 := by
  have he (i : Fin p) : c.mixing i j = if j = i then 1 else 0 := by
    by_cases h : i.val < c.index
    · simp [mixing,h]
    · have hn : j ≠ i := by intro e; exact h (e ▸ hj)
      simp [mixing,hj,h,hn]
  simp [he]

theorem mixing_col (hk : k < p) (hy : ∀ i, 0 < y i) (j : Fin p) :
    ∑ i, c.mixing i j = 1 := by
  by_cases hj : j.val < c.index
  · exact c.mixing_first hj
  have he (i : Fin p) (hi : i.val < c.index) : j ≠ i := by
    intro e; exact hj (e.symm ▸ hi)
  have h₁ : 0 < k-c.index := Nat.sub_pos_of_lt c.inside
  have h₂ : 0 < p-k := Nat.sub_pos_of_lt hk
  by_cases hu : j.val < k
  · have hf (i : Fin p) : c.mixing i j =
        if i.val < c.index then 0 else c.fraction i / (k-c.index:ℕ) := by
      by_cases hi : i.val < c.index
      · simp [mixing,hi,he i hi]
      simp [mixing,hi,hj,hu]
    simp only [hf]
    rw [tail_ite,tail,← Finset.sum_div]
    change tail c.fraction _ / _ = _
    rw [c.fraction_sum hy,div_self (by positivity)]
  · have hf (i : Fin p) : c.mixing i j =
        if i.val < c.index then 0 else (1 - c.fraction i) / (p-k:ℕ) := by
      by_cases hi : i.val < c.index
      · simp [mixing,hi,he i hi]
      simp [mixing,hi,hj,hu]
    simp only [hf]
    rw [tail_ite,tail,← Finset.sum_div]
    change tail (fun i => 1-c.fraction i) _ / _ = _
    rw [c.residual_sum hy,div_self (by positivity)]

theorem stochastic (hk : k < p) (h : Sorted y) (hy : ∀ i, 0 < y i) :
    c.mixing ∈ doublyStochastic ℝ (Fin p) :=
  mem_doublyStochastic_iff_sum.mpr ⟨c.mixing_nonneg h hy,c.mixing_row hk,c.mixing_col hk hy⟩

end Cutoff
end Phase.MemorySchedule
end

end Papers.quantum_learning_and_measurement
