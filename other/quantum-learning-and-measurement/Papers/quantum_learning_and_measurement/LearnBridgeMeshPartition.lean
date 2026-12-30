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

public import Papers.quantum_learning_and_measurement.LearnBridgeCompactEquivalence

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Exact equal-cell partitions, for every positive mesh size
-/

open MeasureTheory Finset Filter
open scoped Topology ENNReal
noncomputable section
namespace QuantumLearning.Control.Mesh

variable {T a δ : ℝ} {n m k : ℕ}
  {r s : Cells n m} {x y : Times n}

theorem cell_subset (hT : 0 < T) (i : Fin m) : cell T i ⊆ Set.Ico 0 T := by
  intro t ht
  have hm := Nat.zero_lt_of_lt i.isLt
  have hh := step_pos hT hm
  refine ⟨(mul_nonneg (Nat.cast_nonneg _) hh.le).trans ht.1, ht.2.trans_le ?_⟩
  have hi : (i.val : ℝ)+1 ≤ m := by exact_mod_cast i.isLt
  exact (mul_le_mul_of_nonneg_right hi hh.le).trans_eq
    (mul_div_cancel₀ _ (by exact_mod_cast hm.ne'))

theorem cell_exists (hT : 0 < T) (hm : 0 < m) {t : ℝ} (ht : t ∈ Set.Ico 0 T) :
    ∃ i : Fin m, t ∈ cell T i := by
  have hh := step_pos hT hm
  have he : (m:ℝ) * step T m = T := mul_div_cancel₀ _ (by exact_mod_cast hm.ne')
  have h₀ := div_nonneg ht.1 hh.le
  have h₁ : t / step T m < m := (div_lt_iff₀ hh).mpr (ht.2.trans_eq he.symm)
  let i := ⌊t / step T m⌋₊
  have hi : i < m := by exact_mod_cast (Nat.floor_le h₀).trans_lt h₁
  exact ⟨⟨i,hi⟩,(le_div_iff₀ hh).mp (Nat.floor_le h₀),
    (div_lt_iff₀ hh).mp (Nat.lt_floor_add_one _)⟩

theorem unique_cell (hT : 0 < T) {i j : Fin m} {t : ℝ}
    (hi : t ∈ cell T i) (hj : t ∈ cell T j) : i = j := by
  rcases lt_trichotomy i j with h | h | h
  · exact (lt_irrefl _ (cells_ordered hT h hi hj)).elim
  · exact h
  exact (lt_irrefl _ (cells_ordered hT h hj hi)).elim

theorem box_subset (hT : 0 < T) (r : Cells n m) : box T r ⊆ timeCube T n :=
  fun _ hx i _ => cell_subset hT _ (mem_box.mp hx i)

theorem box_exists (hT : 0 < T) (hm : 0 < m) (hx : x ∈ timeCube T n) :
    ∃ r : Cells n m, x ∈ box T r := by
  choose r hr using fun i => cell_exists hT hm (hx i (Set.mem_univ _))
  exact ⟨r, mem_box.mpr hr⟩

theorem unique_box (hT : 0 < T) (hr : x ∈ box T r) (hs : x ∈ box T s) : r = s :=
  funext fun i => unique_cell hT (mem_box.mp hr i) (mem_box.mp hs i)

theorem box_diameter (hT : 0 < T) (hm : 0 < m) (hx : x ∈ box T r) (hy : y ∈ box T r) :
    dist x y ≤ step T m := by
  rw [dist_pi_le_iff (step_pos hT hm).le]
  intro i
  obtain ⟨hx₁,hx₂⟩ := mem_box.mp hx i
  obtain ⟨hy₁,hy₂⟩ := mem_box.mp hy i
  rw [Real.dist_eq,abs_le]
  constructor <;> linarith


end QuantumLearning.Control.Mesh
end

end Papers.quantum_learning_and_measurement
