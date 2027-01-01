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

public import Papers.quantum_learning_and_measurement.StopBridgeGain

@[expose] public section

namespace Papers.quantum_learning_and_measurement
open Matrix Finset Module
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate
  InnerProductSpace Kronecker
noncomputable section
namespace Phase.MemorySchedule
open Phase.VectorMemory

variable {p : ℕ}

variable {k : ℕ} {ks : List ℕ}

@[simp] theorem counter_nil (p : ℕ) : counter p [] = Counter.initial p := rfl

@[simp] theorem precision_nil (p : ℕ) : precision p [] = p := by
  change (0:ℝ) + gain (0 : Profile p) = _
  simp [gain,root]

theorem precision_pos (hp : 0 < p) (ks : List ℕ) : 0 < precision p ks := by
  rw [precision,counter_last,Counter.step_info]
  have hg : 0 < gain (counter p ks).x := by
    unfold gain root
    positivity
  exact add_pos_of_nonneg_of_pos (counter p ks).nonneg hg

theorem precision_step (p k : ℕ) (ks : List ℕ) :
    precision p (ks ++ [k]) ≤ advanceBound p (min p k) (precision p ks) := by
  have hh := ((counter p ks).step k).limited ((counter p ks).step_support k) 0
  rw [← counter_last,min_eq_right (min_le_left p k),final_info] at hh
  rw [precision,counter_last]
  exact hh

theorem precision_step_full (p k : ℕ) (ks : List ℕ) :
    precision p (ks ++ [k]) ≤ advanceBound p p (precision p ks) := by
  have hh := (counter p (ks ++ [k])).bounded 0
  rw [final_info] at hh
  rw [precision,counter_last]
  exact hh

theorem precision_upper (p : ℕ) (ks : List ℕ) :
    precision p ks ≤ p * ((ks.length:ℝ)+1)^2 := by
  induction ks using List.reverseRecOn with
  | nil => simp
  | append_singleton ks k ih =>
    refine (precision_step_full _ _ _).trans ((advance_mono ih _ _).trans_eq ?_)
    simpa only [List.length_append,List.length_singleton,Nat.cast_add,Nat.cast_one] using
      advance_full p (ks.length+1)

theorem constrained (h : ∃ k ∈ ks, k < p) :
    precision p ks < p * ((ks.length:ℝ)+1)^2 := by
  induction ks using List.reverseRecOn with
  | nil => simp at h
  | append_singleton ks k ih =>
    have he : advanceBound p p (p * ((ks.length:ℝ)+1)^2) =
        p * ((((ks++[k]).length):ℝ)+1)^2 := by
      simpa only [List.length_append,List.length_singleton,Nat.cast_add,Nat.cast_one] using
        advance_full p (ks.length+1)
    rw [← he]
    obtain ⟨j,hj,hp⟩ := h
    rcases List.mem_append.mp hj with hj|hj
    · exact (precision_step_full _ _ _).trans_lt (advance_strict (ih ⟨j,hj,hp⟩) _ _)
    have hk := (List.mem_singleton.mp hj) ▸ hp
    have hu := precision_step p k ks
    rw [min_eq_right hk.le] at hu
    exact hu.trans_lt ((advance_more (precision_pos (by omega : 0 < p) ks) hk p).trans_le
      (advance_mono (precision_upper _ _) _ _))

theorem unrestricted (h : ∀ k ∈ ks, p ≤ k) :
    (counter p ks).x = (fun _ => (ks.length:ℝ)^2) ∧
    (counter p ks).info = p * (ks.length:ℝ)^2 := by
  induction ks using List.reverseRecOn with
  | nil =>
    rw [counter_nil]
    simp [Counter.initial,funext_iff]
  | append_singleton ks k ih =>
    obtain ⟨hx,hi⟩ := ih (fun l hl => h l (List.mem_append_left _ hl))
    have hk := h k (List.mem_append_right _ (List.mem_singleton_self _))
    rw [counter_last,Counter.keeps_full _ hk,Counter.step_info,hx,hi]
    simp only [List.length_append,List.length_singleton,Nat.cast_add,Nat.cast_one]
    constructor
    · funext i
      rw [boost,root,Real.sqrt_sq (by positivity),add_comm]
    · simp only [gain,root,Real.sqrt_sq (Nat.cast_nonneg ks.length),sum_const,card_fin,nsmul_eq_mul]
      ring

theorem lossless_iff (p : ℕ) (ks : List ℕ) :
    precision p ks = p * ((ks.length:ℝ)+1)^2 ↔ ∀ k ∈ ks, p ≤ k := by
  constructor
  · intro he k hk
    exact le_of_not_gt fun ht => (constrained ⟨k,hk,ht⟩).ne he
  intro h
  obtain ⟨hx,hi⟩ := unrestricted h
  rw [precision,counter_last,Counter.step_info,hx,hi]
  simp only [gain,root,Real.sqrt_sq (Nat.cast_nonneg ks.length),sum_const,card_fin,nsmul_eq_mul]
  ring

end Phase.MemorySchedule
end

end Papers.quantum_learning_and_measurement
