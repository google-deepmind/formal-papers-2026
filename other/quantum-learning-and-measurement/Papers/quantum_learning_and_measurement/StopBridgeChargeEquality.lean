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

public import Papers.quantum_learning_and_measurement.StopBridgeChargedLaw

@[expose] public section

namespace Papers.quantum_learning_and_measurement
open Finset
noncomputable section
namespace QuantumLearning.StopBridge.Prices
open StopTail StopHull

variable {n m k i j L : ℕ}
variable {B : Multiset ℕ} {a b : ℕ} {t : Tree} {q : ℕ → ℝ}

namespace Budget
variable {x c : ℝ} {t₀ b₀ B₀ : ℕ}


/-- `shiftLaw` is given by `q (j+1)`. -/
def shiftLaw (q : ℕ → ℝ) (j : ℕ) := q (j+1)

lemma shift_law (h : Weights (durations L) q) : IsLaw L (shiftLaw q) :=
  ⟨fun j hj => h.nonneg (j+1) (durations_iff.mpr ⟨Nat.succ_pos _,hj⟩),
    (duration_sum L q).symm.trans h.mass⟩

lemma shift_tail (L : ℕ) (q : ℕ → ℝ) (j : ℕ) :
    reach (durations L) q j = tail L (shiftLaw q) j := by
  have he : (range L).filter (fun i => j < i+1) = Ico j L := by
    ext i
    simp only [mem_filter,mem_range,mem_Ico]
    omega
  rw [reach,duration_sum,← sum_filter,he]
  rfl

lemma shift_info (L : ℕ) (q : ℕ → ℝ) :
    reward L (durations L) q = (unitGrid L).J (shiftLaw q) := by
  simp only [reward,spanSum,shift_tail,unit_J]

lemma shift_moment (L : ℕ) (q : ℕ → ℝ) (c : ℝ) :
    ∑ i ∈ durations L, q i * ((i:ℝ)^2 + c*i) =
      (unitGrid L).second (shiftLaw q) + c * (unitGrid L).mean (shiftLaw q) := by
  rw [duration_sum,Grid.second,Grid.mean,Finset.mul_sum,← sum_add_distrib]
  refine sum_congr rfl fun j _ => ?_
  simp only [unitGrid,id_eq,shiftLaw]
  ring

theorem charged_bound (h : Weights (durations L) q) (hc : 0 ≤ c) :
    reward L (durations L) q ≤ shifted L c * ∑ i ∈ durations L, q i * ((i:ℝ)^2 + c*i) := by
  rw [shift_info,shift_moment,← unit_factor]
  exact (unitGrid L).bound hc (shift_law h)

theorem charged_equality (h : Weights (durations L) q) (hc : 0 ≤ c) :
    reward L (durations L) q = shifted L c * (∑ i ∈ durations L, q i * ((i:ℝ)^2 + c*i)) ↔
      ∀ j < L, reach (durations L) q j = ((1+c) / (oddDen j + c))^2 := by
  rw [shift_info,shift_moment,← unit_factor,(unitGrid L).eq_iff_tail hc (shift_law h)]
  simp only [shift_tail,Grid.height,unitGrid,id_eq,Nat.cast_succ,Nat.cast_zero,zero_add,add_zero,
    oddDen,show ∀ j : ℕ, (j:ℝ)+1+j = 2*j+1 from fun _ => by ring]

theorem charged_unique (h : Weights (durations L) q) (hc : 0 ≤ c)
    (he : reward L (durations L) q = shifted L c * ∑ i ∈ durations L, q i * ((i : ℝ) ^ 2 + c * i))
    (hi : i ∈ durations L) : q i = mass L c i := by
  rw [shift_info,shift_moment,← unit_factor] at he
  obtain ⟨h1,h2⟩ := durations_iff.mp hi
  have hh := (unitGrid L).unique hc (shift_law h) he (i-1) (by omega)
  rw [shiftLaw,Nat.sub_add_cancel h1] at hh
  exact hh

end Budget
end QuantumLearning.StopBridge.Prices
end

end Papers.quantum_learning_and_measurement
