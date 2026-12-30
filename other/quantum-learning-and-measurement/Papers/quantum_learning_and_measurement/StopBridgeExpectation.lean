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

public import Papers.quantum_learning_and_measurement.StopBridgeChargeEquality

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


/-- `E` is given by `∑ i ∈ durations L, mass L 0 i * f i`. -/
def E (L : ℕ) (f : ℕ → ℝ) := ∑ i ∈ durations L, mass L 0 i * f i

lemma E_mono {f g : ℕ → ℝ} (h : ∀ i ∈ durations L, f i ≤ g i) : E L f ≤ E L g := by
  refine sum_le_sum fun i hi => ?_
  obtain ⟨h1,h2⟩ := durations_iff.mp hi
  exact mul_le_mul_of_nonneg_left (h i hi) ((mass_law (h1.trans_le h2) le_rfl).nonneg i hi)

lemma E_const (hL : 0 < L) (x : ℝ) : E L (fun _ => x) = x :=
  (mass_law hL le_rfl).average x

lemma E_add (L : ℕ) (f g : ℕ → ℝ) :
    E L (fun i => f i + g i) = E L f + E L g := by
  simp only [E,mul_add,sum_add_distrib]

lemma E_sub (L : ℕ) (f g : ℕ → ℝ) :
    E L (fun i => f i - g i) = E L f - E L g := by
  simp only [E,mul_sub,sum_sub_distrib]

lemma E_mul (L : ℕ) (x : ℝ) (f : ℕ → ℝ) :
    E L (fun i => x * f i) = x * E L f := by
  simp only [E,Finset.mul_sum,mul_left_comm x]

lemma E_div (L : ℕ) (x : ℝ) (f : ℕ → ℝ) :
    E L (fun i => f i / x) = E L f / x := by
  simp only [E,Finset.sum_div,mul_div_assoc]

lemma E_congr {f g : ℕ → ℝ} (h : ∀ i ∈ durations L, f i = g i) : E L f = E L g :=
  le_antisymm (E_mono (fun i hi => (h i hi).le)) (E_mono (fun i hi => (h i hi).ge))

lemma E_difference (L : ℕ) (f : ℕ → ℝ) (h : f 0 = 0) :
    E L f = ∑ j ∈ range L, (f (j+1) - f j) * inverseSquare j := by
  rw [E,mass_sum L 0 f h]
  exact sum_congr rfl fun j hj => by rw [ideal_reach (mem_range.mp hj)]

lemma E_mean (L : ℕ) : E L (fun i => (i:ℝ)) ≤ 5/4 := by
  rw [E_difference L _ (by simp)]
  simpa only [Nat.cast_succ,add_sub_cancel_left,one_mul] using inverseSquare_sum L

lemma E_second (L : ℕ) : E L (fun i => (i:ℝ)^2) = shifted L 0 := by
  rw [E_difference L _ (by simp),← unit_sum_eq]
  refine sum_congr rfl fun j _ => ?_
  rw [inverseSquare,Nat.cast_succ,oddDen]
  field_simp
  ring

lemma E_fourth (L : ℕ) : E L (fun i => (i:ℝ)^4) ≤ (L:ℝ)^2 := by
  rw [E_difference L _ (by simp),← odd_sum]
  refine sum_le_sum fun j _ => ?_
  rw [inverseSquare,Nat.cast_succ,oddDen]
  field_simp
  linarith [sq_nonneg (j:ℝ),show (0:ℝ) ≤ (j:ℝ)^3 by positivity,Nat.cast_nonneg (α:=ℝ) j]

end Budget
end QuantumLearning.StopBridge.Prices
end

end Papers.quantum_learning_and_measurement
