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

public import Papers.quantum_learning_and_measurement.ResetBridgeInformationPrice

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# The exact sum of squares allowed by a hard lifetime
-/

open Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate
open _root_.Papers.quantum_learning_and_measurement.Phase
    _root_.Papers.quantum_learning_and_measurement.Phase.Metrology

noncomputable section
namespace QuantumLearning.Reset


namespace Precision

variable {n : Type} [Fintype n] [DecidableEq n] [Nonempty n]
variable {V : Submodule ℝ (Mat n)} {X D : Mat n} {M : ℕ}

open QuantumLearning.StopBridge
open scoped Kronecker
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {f : E → Mat n} {A : E →L[ℝ] Mat n} {v : E}
variable {ι Ω : Type} [Fintype ι] [Fintype Ω]
variable {L : Set (List ℕ)} {l : List ℕ} {P : Ω → E → ℝ}


variable {k i m : ℕ}


/-- `capped` is given by `{l | l.sum = M ∧ ∀ i ∈ l, 0 < i ∧ i ≤ k}`. -/
def capped (M k : ℕ) : Set (List ℕ) :=
  {l | l.sum = M ∧ ∀ i ∈ l, 0 < i ∧ i ≤ k}

/-- `filled` is given by `(if M % k = 0 then [] else [M % k]) ++ List.replicate (M/k) k`. -/
def filled (M k : ℕ) : List ℕ :=
  (if M % k = 0 then [] else [M % k]) ++ List.replicate (M/k) k

/-- `shortfall` is given by `(m%k:ℕ) * ((k:ℝ) - (m%k:ℕ))`. -/
def shortfall (m k : ℕ) := (m%k:ℕ) * ((k:ℝ) - (m%k:ℕ))

lemma shortfall_nonneg (hk : 0 < k) (m : ℕ) : 0 ≤ shortfall m k :=
  mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr (Nat.cast_le.mpr (Nat.mod_lt m hk).le))

lemma shortfall_add (hk : 0 < k) (hi : i ≤ k) (m : ℕ) :
    shortfall (i+m) k ≤ i*((k:ℝ)-i) + shortfall m k := by
  have hh := Nat.mod_lt m hk
  rw [shortfall,shortfall,← Nat.add_mod_mod]
  rcases lt_or_ge (i+m%k) k with h|h
  · rw [Nat.mod_eq_of_lt h,Nat.cast_add]
    nlinarith only [mul_nonneg (Nat.cast_nonneg (α := ℝ) i)
      (Nat.cast_nonneg (α := ℝ) (m%k))]
  · rw [Nat.mod_eq_sub_mod h,Nat.mod_eq_of_lt (by omega : i+m%k-k < k),
      Nat.cast_sub h,Nat.cast_add]
    have hi' : (i:ℝ) ≤ k := Nat.cast_le.mpr hi
    have hh' : (m%k:ℕ) < (k:ℝ) := Nat.cast_lt.mpr hh
    nlinarith only [mul_nonneg (sub_nonneg.mpr hi') (sub_nonneg.mpr hh'.le)]

theorem capped_upper (hk : 0 < k) (hp : ∀ i ∈ l, i ≤ k) :
    Declared.cost (fun i => duration i ^ 2) l + shortfall l.sum k ≤ (l.sum:ℝ)*k := by
  induction l with
  | nil => simp [Declared.cost,shortfall]
  | cons i l ih =>
    specialize ih fun j hj => hp j (List.mem_cons_of_mem i hj)
    have h := shortfall_add hk (hp i List.mem_cons_self) l.sum
    change (i:ℝ)^2 + Declared.cost (fun i => duration i ^ 2) l +
      shortfall (i+l.sum) k ≤ ((i+l.sum:ℕ):ℝ)*k
    rw [Nat.cast_add]
    linarith only [h,ih]

lemma filled_mem (hk : 0 < k) (M : ℕ) : filled M k ∈ capped M k := by
  constructor
  · have ht : (if M % k = 0 then [] else [M % k]).sum = M % k := by
      split <;> simp_all
    rw [filled,List.sum_append,ht,List.sum_replicate,smul_eq_mul,mul_comm,Nat.mod_add_div]
  intro i hi
  rw [filled,List.mem_append] at hi
  rcases hi with ht|ht
  · split at ht
    · simp at ht
    · simp only [List.mem_singleton] at ht
      subst i
      exact ⟨Nat.pos_of_ne_zero (by assumption),(Nat.mod_lt M hk).le⟩
  · obtain ⟨_,rfl⟩ := List.mem_replicate.mp ht
    exact ⟨hk,le_rfl⟩

theorem capped_schedules (hk : 0 < k) (M : ℕ) : Schedules M (capped M k) :=
  ⟨⟨_,filled_mem hk M⟩,fun _ h => h.1,fun _ h i hi => (h.2 i hi).1⟩

theorem filled_cost (M k : ℕ) :
    Declared.cost (fun i => duration i ^ 2) (filled M k) =
      (M/k:ℕ)*(k:ℝ)^2 + ((M%k:ℕ):ℝ)^2 := by
  have ht : ((if M % k = 0 then [] else [M % k]).map (fun i => duration i ^ 2)).sum =
      ((M%k:ℕ):ℝ)^2 := by
    split <;> simp_all [duration]
  rw [Declared.cost,filled,List.map_append,List.sum_append,ht,List.map_replicate,
    List.sum_replicate,nsmul_eq_mul,add_comm]
  rfl

theorem filled_identity (M k : ℕ) :
    Declared.cost (fun i => duration i ^ 2) (filled M k) + shortfall M k = (M:ℝ)*k := by
  have he := congrArg (Nat.cast (R := ℝ)) (Nat.mod_add_div M k)
  rw [Nat.cast_add,Nat.cast_mul] at he
  rw [filled_cost,shortfall,← he]
  ring

theorem capped_weight (hk : 0 < k) (M : ℕ) :
    weight (capped M k) = (M/k:ℕ)*(k:ℝ)^2 + ((M%k:ℕ):ℝ)^2 := by
  have hs := capped_schedules hk M
  rw [← filled_cost]
  apply le_antisymm _ (cost_upper hs (filled_mem hk M) _)
  obtain ⟨l,hl,he,_⟩ := choose_long hs
  have ht := capped_upper hk (l := l) (fun i hi => (hl.2 i hi).2)
  rw [hl.1,he,weight] at ht
  linarith only [ht,filled_identity M k]

end Precision
end QuantumLearning.Reset

end

end Papers.quantum_learning_and_measurement
