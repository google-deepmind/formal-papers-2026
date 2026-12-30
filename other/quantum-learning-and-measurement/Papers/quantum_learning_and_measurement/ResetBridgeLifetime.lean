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

public import Papers.quantum_learning_and_measurement.ResetBridgeCapped
public import Papers.quantum_learning_and_measurement.ResetBridgeClockReadout

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Information loss at integral lifetimes and bounds for arbitrary ratios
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


lemma capped_identity (hk : 0 < k) (M : ℕ) :
    weight (capped M k) + shortfall M k = (M:ℝ) * k := by
  rw [capped_weight hk,← filled_cost,filled_identity]

theorem capped_divisible (hk : 0 < k) (hd : k ∣ M) :
    weight (capped M k) = (M:ℝ) * k := by
  simpa [shortfall,Nat.mod_eq_zero_of_dvd hd] using capped_identity hk M

theorem capped_general (hk : 0 < k) (M : ℕ) :
    (M:ℝ) * min M k / 2 ≤ weight (capped M k) ∧
      weight (capped M k) ≤ (M:ℝ) * min M k := by
  rcases lt_or_ge M k with h|h
  · rw [capped_weight hk,Nat.div_eq_of_lt h,Nat.mod_eq_of_lt h,min_eq_left h.le]
    simp only [Nat.cast_zero,zero_mul,zero_add,sq]
    constructor <;> nlinarith [sq_nonneg (M:ℝ)]
  rw [min_eq_right h]
  have hh := capped_identity hk M
  refine ⟨?_,by linarith only [hh,shortfall_nonneg hk M]⟩
  have hl : 1 ≤ ((M/k:ℕ):ℝ) := by exact_mod_cast Nat.div_pos h hk
  have h₁ : ((M%k:ℕ):ℝ) ≤ k := Nat.cast_le.mpr (Nat.mod_lt M hk).le
  have h₂ : (shortfall M k) ≤ (k:ℝ)^2 := by
    unfold shortfall
    nlinarith only [sq_nonneg ((M%k:ℕ):ℝ),mul_le_mul_of_nonneg_right h₁ (Nat.cast_nonneg k)]
  have h₃ : (k:ℝ)^2 ≤ weight (capped M k) := by
    rw [capped_weight hk]
    exact (le_mul_of_one_le_left (sq_nonneg _) hl).trans (le_add_of_nonneg_right (sq_nonneg _))
  linarith only [h₂,h₃,hh]

theorem Surface.capped_information (h : Surface V f A) (v : E)
    (hm : 0 < M) (hk : 0 < k) (hd : k ∣ M) :
    ∃ l ∈ capped M k, ∃ (Ω : Type) (_ : Fintype Ω) (P : Ω → E → ℝ),
      Run (Meter V f) l P ∧ (k:ℝ)/(10*M) * allInfo V f A v M ≤ earned P v := by
  obtain ⟨l,hs,Ω,_,P,hp,_,he,_⟩ := h.hardware v hm (capped_schedules hk M)
  have hp' : 0 < (M:ℝ) := Nat.cast_pos.mpr hm
  rw [capped_divisible hk hd,show 1/10*((M:ℝ)*k / M^2) = k/(10*(M:ℝ)) by field_simp] at he
  exact ⟨l,hs,Ω,_,P,hp,he⟩

open QuantumLearning.GuardedPhase in
theorem Clock.lifetime (hm : 0 < M) (hk : 0 < k) (hd : k ∣ M) :
    jAll channelSpace M (Clock.X 0) (Clock.D 0) /
      optimum channelSpace Clock.X (capped M k) 1 = (M:ℝ) / k := by
  have hp : 0 < (M:ℝ) := Nat.cast_pos.mpr hm
  rw [Clock.all_exact,Clock.schedule_exact (capped_schedules hk _),capped_divisible hk hd]
  field_simp

end Precision
end QuantumLearning.Reset

end

end Papers.quantum_learning_and_measurement
