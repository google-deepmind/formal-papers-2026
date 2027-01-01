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

public import Papers.quantum_learning_and_measurement.StopBridgeDecrease

@[expose] public section

namespace Papers.quantum_learning_and_measurement
open Matrix Finset Module
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate
  InnerProductSpace Kronecker
noncomputable section
namespace Phase.MemorySchedule
open Phase.VectorMemory

variable {p : ℕ}


variable {a : Counter p} {k j l : ℕ} {ks : List ℕ}

/-- `supply` is given by `(ks.map (fun k => Real.sqrt (min p k : ℕ))).sum`. -/
def supply (p : ℕ) (ks : List ℕ) :=
  (ks.map (fun k => Real.sqrt (min p k : ℕ))).sum

/-- `deficit` is given by `((ks.length:ℝ)+1)*p - (ks.map (fun k => ((min p k : ℕ) : ℝ))).sum`. -/
def deficit (p : ℕ) (ks : List ℕ) :=
  ((ks.length:ℝ)+1)*p - (ks.map (fun k => ((min p k : ℕ) : ℝ))).sum

@[simp] theorem supply_nil (p : ℕ) : supply p [] = 0 := by simp [supply]
@[simp] theorem deficit_nil (p : ℕ) : deficit p [] = p := by simp [deficit]

theorem supply_last (p k : ℕ) (ks : List ℕ) :
    supply p (ks ++ [k]) = supply p ks + Real.sqrt (min p k : ℕ) := by
  simp [supply]

theorem deficit_last (p k : ℕ) (ks : List ℕ) :
    deficit p (ks ++ [k]) = deficit p ks + ((p:ℝ) - (min p k : ℕ)) := by
  simp only [deficit,List.map_append,List.length_append,List.length_singleton,List.sum_append,
    List.map_singleton,List.sum_singleton,Nat.cast_add,Nat.cast_one]
  ring

theorem supply_nonneg (p : ℕ) (ks : List ℕ) : 0 ≤ supply p ks := by
  refine List.sum_nonneg ?_
  intro z hz
  obtain ⟨k,_,rfl⟩ := List.mem_map.mp hz
  positivity

theorem deficit_step (p k : ℕ) (ks : List ℕ) : deficit p ks ≤ deficit p (ks ++ [k]) := by
  rw [deficit_last]
  exact le_add_of_nonneg_right (sub_nonneg.mpr (by exact_mod_cast min_le_left _ _))

theorem deficit_le (p : ℕ) (ks : List ℕ) :
    deficit p ks ≤ ((ks.length:ℝ)+1)*p := by
  refine sub_le_self _ (List.sum_nonneg ?_)
  intro z hz
  obtain ⟨k,_,rfl⟩ := List.mem_map.mp hz
  positivity

theorem deficit_ge (p : ℕ) (ks : List ℕ) : p ≤ deficit p ks := by
  induction ks using List.reverseRecOn with
  | nil => simp
  | append_singleton ks k ih => exact ih.trans (deficit_step _ _ _)

theorem deficit_nonneg (p : ℕ) (ks : List ℕ) : 0 ≤ deficit p ks :=
  (Nat.cast_nonneg _).trans (deficit_ge _ _)

theorem supply_perm {ls : List ℕ} (h : ls.Perm ks) (p : ℕ) : supply p ls = supply p ks :=
  (h.map _).sum_eq

theorem deficit_perm {ls : List ℕ} (h : ls.Perm ks) (p : ℕ) : deficit p ls = deficit p ks := by
  unfold deficit
  rw [h.length_eq,(h.map (fun k => ((min p k : ℕ) : ℝ))).sum_eq]

theorem spread_upper (p : ℕ) (ks : List ℕ) :
    precision p ks ≤ (supply p ks + Real.sqrt (deficit p ks))^2 := by
  induction ks using List.reverseRecOn with
  | nil => simp
  | append_singleton ks k ih =>
    have hs := supply_nonneg p ks
    have hl := Real.sqrt_le_sqrt (deficit_step p k ks)
    have hd := Real.sq_sqrt (deficit_nonneg p ks)
    have hd' := Real.sq_sqrt (deficit_nonneg p (ks ++ [k]))
    have hh := Real.sq_sqrt (show (0 : ℝ) ≤ (min p k : ℕ) by positivity)
    have he := deficit_last p k ks
    refine (precision_step _ _ _).trans ((advance_mono ih _ _).trans ?_)
    rw [supply_last,advanceBound,Real.sqrt_mul (by positivity),Real.sqrt_sq (by positivity)]
    linarith only [hd,hd',he,hh,mul_le_mul_of_nonneg_left hl
      (add_nonneg hs (Real.sqrt_nonneg (min p k : ℕ)))]

theorem spread_lower (p : ℕ) (h : ks.Pairwise (· ≥ ·)) :
    (Real.sqrt p + supply p ks)^2 + deficit p ks - p ≤ precision p ks := by
  induction ks using List.reverseRecOn with
  | nil => simp
  | append_singleton ks k ih =>
    have hs := supply_nonneg p ks
    have hd := deficit_ge p ks
    have hh := ih (List.pairwise_append.mp h).1
    have hu : (Real.sqrt p + supply p ks)^2 ≤ precision p ks := by linarith only [hh,hd]
    have hl := Real.sqrt_le_sqrt hu
    rw [Real.sqrt_sq (by positivity)] at hl
    rw [precision_decreasing _ h,advanceBound,Real.sqrt_mul (by positivity),supply_last,
      deficit_last]
    linarith only [hh,mul_le_mul_of_nonneg_left hl (Real.sqrt_nonneg (min p k : ℕ)),
      Real.sq_sqrt (show (0:ℝ) ≤ (min p k : ℕ) by positivity)]

end Phase.MemorySchedule
end

end Papers.quantum_learning_and_measurement
