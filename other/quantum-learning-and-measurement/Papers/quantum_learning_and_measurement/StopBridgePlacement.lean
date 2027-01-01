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

public import Papers.quantum_learning_and_measurement.StopBridgeTimingMap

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

theorem decompose (h : ls.Perm (List.replicate g p ++ List.replicate s k)) :
    ∃ a rs, ls = cuts p k (a::rs) ∧ a+rs.sum = g ∧ rs.length = s := by
  induction ls generalizing g s with
  | nil =>
    have hh := h.length_eq
    simp only [List.length_nil,List.length_append,List.length_replicate] at hh
    exact ⟨0,[],by simp [cuts_single],by simp; omega,by simp; omega⟩
  | cons x ls ih =>
    have hx := (h.mem_iff (a:=x)).mp List.mem_cons_self
    rcases List.mem_append.mp hx with hx|hx
    · obtain ⟨hg,rfl⟩ := List.mem_replicate.mp hx
      obtain ⟨g,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hg
      rw [List.replicate_succ,List.cons_append] at h
      obtain ⟨a,rs,rfl,ha,hb⟩ := ih h.cons_inv
      refine ⟨a+1,rs,?_,by omega,hb⟩
      rw [cuts,cuts,List.replicate_succ,List.cons_append]
    obtain ⟨hs,rfl⟩ := List.mem_replicate.mp hx
    obtain ⟨s,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hs
    rw [List.replicate_succ] at h
    obtain ⟨a,rs,rfl,ha,hb⟩ := ih (h.trans List.perm_middle).cons_inv
    exact ⟨0,a::rs,by rw [cuts_cons]; rfl,by simp [ha],by simp [hb]⟩

theorem walk_nonneg (α : ℝ) (hu : 0 ≤ u) (ls : List ℕ) : 0 ≤ walk α u ls := by
  induction ls generalizing u with
  | nil => exact hu
  | cons a ls ih => exact ih (stretch_nonneg _ _ _)

theorem first_best (hp : 0 < p) (hk : k ≤ p)
    (h : ls.Perm (List.replicate g p ++ List.replicate s k)) :
    precision p ls ≤ precision p (List.replicate g p ++ List.replicate s k) := by
  obtain ⟨a,rs,rfl,rfl,rfl⟩ := decompose h
  rw [← packed_cuts,mapped hp hk (by simp),mapped hp hk (by simp)]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (walk_nonneg _ le_rfl _)
    (pack (ratio_nonneg _ _) (ratio_le hp hk) le_rfl _ _) _) (by positivity)

theorem placement (hp : 0 < p) (hk : k ≤ p) (g s : ℕ) :
    IsGreatest {z : ℝ | ∃ ks : List ℕ, ks.Perm (List.replicate g p ++ List.replicate s k) ∧
      precision p ks = z} (precision p (List.replicate g p ++ List.replicate s k)) := by
  refine ⟨⟨_,List.Perm.refl _,rfl⟩,?_⟩
  rintro z ⟨ks,hks,rfl⟩
  exact first_best hp hk hks

end Timing
end Phase.MemorySchedule
end

end Papers.quantum_learning_and_measurement
