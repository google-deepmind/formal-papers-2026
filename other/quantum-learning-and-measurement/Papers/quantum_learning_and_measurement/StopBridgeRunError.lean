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

public import Papers.quantum_learning_and_measurement.StopBridgePlacement

@[expose] public section

namespace Papers.quantum_learning_and_measurement
open Matrix Finset Module
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate
  InnerProductSpace Kronecker
noncomputable section
namespace Phase.MemorySchedule
open Phase.VectorMemory

variable {p : ℕ}

namespace Timing

variable {α u v a b : ℝ} {k g s j : ℕ} {ls : List ℕ}

theorem log_increment (n : ℕ) :
    1 / ((n:ℝ)+1) ≤ 2*(Real.log (n+1+1:ℝ) - Real.log (n+1:ℝ)) := by
  have hh := Real.one_sub_inv_le_log_of_pos
    (show 0 < ((n:ℝ)+1+1)/((n:ℝ)+1) by positivity)
  rw [Real.log_div (by positivity) (by positivity),inv_div] at hh
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hh (by norm_num : (0:ℝ) ≤ 2))
  field_simp
  linarith only [Nat.cast_nonneg n (α:=ℝ)]

theorem increment_bound (hα : 0 < α) {n : ℕ}
    (hu : α * n ≤ u) (ha : 1 ≤ a) (hb : a ≤ b) :
    stretch α u a ≤ u + α*a + (2*b^2/α) *
      (Real.log (n+1+1:ℝ) - Real.log (n+1:ℝ)) := by
  have hv := (mul_nonneg hα.le (Nat.cast_nonneg _)).trans hu
  have hw := zero_lt_one.trans_le ha
  have hs := stretch_nonneg α u a
  have hm : α*(n+1:ℝ) ≤ stretch α u a + (u+α*a) := by
    linarith only [hs,hu,mul_le_mul_of_nonneg_left ha hα.le]
  rw [← sub_le_iff_le_add',excess hα.le hv hw]
  calc
    _ ≤ b^2 / (α*(n+1:ℝ)) := by
      exact div_le_div₀ (sq_nonneg b) ((mul_le_of_le_one_left (sq_nonneg _) (sub_le_self 1
          (sq_nonneg α))).trans
        (pow_le_pow_left₀ hw.le hb 2)) (by positivity) hm
    _ = (b^2/α) * (1/(n+1:ℝ)) := by rw [div_mul_div_comm,mul_one]
    _ ≤ _ := by
      have hh := mul_le_mul_of_nonneg_left (log_increment n) (show 0 ≤ b^2/α by positivity)
      convert hh using 1
      ring

/-- `calls` is given by `ls.sum + ls.length`. -/
def calls (ls : List ℕ) := ls.sum + ls.length

theorem calls_last (ls : List ℕ) (j : ℕ) :
    (calls (ls ++ [j]) : ℝ) = calls ls + (j+1:ℝ) := by
  have he : calls (ls ++ [j]) = calls ls + (j+1) := by
    simp only [calls,List.sum_append,List.sum_singleton,List.length_append,List.length_singleton]
    omega
  rw [he,Nat.cast_add,Nat.cast_add,Nat.cast_one]

theorem walk_last (α u : ℝ) (ls : List ℕ) (j : ℕ) :
    walk α u (ls ++ [j]) = stretch α (walk α u ls) (j+1) := by
  unfold walk flow
  simp only [List.bind_eq_flatMap,List.flatMap_append,List.map_append,List.foldl_append]
  rfl

theorem walk_lower (hα : 0 ≤ α) (h1 : α ≤ 1) (hu : 0 ≤ u) (ls : List ℕ) :
    u+α*calls ls ≤ walk α u ls := by
  induction ls using List.reverseRecOn with
  | nil => simp [calls]
  | append_singleton ls j ih =>
    rw [calls_last,walk_last,mul_add,← add_assoc]
    exact (add_le_add_left ih _).trans
      (stretch_lower hα h1 (walk_nonneg _ hu _) (by positivity))

theorem walk_error (hα : 0 < α) (h1 : α ≤ 1) (hu : 0 ≤ u) {B : ℕ}
    (hb : ∀ j ∈ ls, j ≤ B) :
    walk α u ls ≤ u+α*calls ls + (2*(B+1:ℝ)^2/α) * Real.log (ls.length+1:ℝ) := by
  induction ls using List.reverseRecOn with
  | nil => simp [calls]
  | append_singleton ls j ih =>
    obtain ⟨hl,hj⟩ := List.forall_mem_append.mp hb
    have hk : j ≤ B := hj _ (by simp)
    have hm : α * ls.length ≤ walk α u ls := by
      have hc : (ls.length:ℝ) ≤ calls ls := by exact_mod_cast (show ls.length ≤ calls ls by
        unfold calls; omega)
      exact (mul_le_mul_of_nonneg_left hc hα.le).trans
        ((le_add_of_nonneg_left hu).trans (walk_lower hα.le h1 hu ls))
    have hs := increment_bound hα hm (le_add_of_nonneg_left (Nat.cast_nonneg j))
      (show (j:ℝ)+1 ≤ B+1 by gcongr)
    rw [calls_last,walk_last,List.length_append,List.length_singleton,Nat.cast_add,Nat.cast_one]
    linarith only [ih hl,hs]

end Timing
end Phase.MemorySchedule
end

end Papers.quantum_learning_and_measurement
