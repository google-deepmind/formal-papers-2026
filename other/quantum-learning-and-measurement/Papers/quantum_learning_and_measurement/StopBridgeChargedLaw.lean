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

public import Papers.quantum_learning_and_measurement.StopBridgeAllUpper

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


/-- `durations` is given by `Icc 1 L`. -/
def durations (L : ℕ) := Icc 1 L

/-- `mass` is given by `(unitGrid L).atom c (i-1)`. -/
def mass (L : ℕ) (c : ℝ) (i : ℕ) := (unitGrid L).atom c (i-1)

lemma durations_iff : i ∈ durations L ↔ 0 < i ∧ i ≤ L := mem_Icc

lemma duration_sum (L : ℕ) (f : ℕ → ℝ) :
    ∑ i ∈ durations L, f i = ∑ j ∈ range L, f (j+1) := by
  symm
  refine sum_bij (fun j _ => j+1) (fun j hj => durations_iff.mpr ⟨Nat.succ_pos _,mem_range.mp hj⟩)
    (fun _ _ _ _ h => Nat.succ.inj h) ?_ (fun _ _ => rfl)
  intro i hi
  obtain ⟨h1,h2⟩ := durations_iff.mp hi
  exact ⟨i-1,mem_range.mpr (by omega),by omega⟩

lemma mass_law (hl : 0 < L) (hc : 0 ≤ c) : Weights (durations L) (mass L c) := by
  have hh := (unitGrid L).atom_law hc hl
  refine ⟨fun i hi => ?_,?_⟩
  · obtain ⟨h1,h2⟩ := durations_iff.mp hi
    exact hh.nonneg (i-1) (by omega)
  rw [duration_sum]
  simp only [mass,Nat.add_sub_cancel,hh.mass]

lemma mass_reach (L : ℕ) (c : ℝ) (j : ℕ) :
    reach (durations L) (mass L c) j = (unitGrid L).ideal c j := by
  have he : (range L).filter (fun i => j < i+1) = Ico j L := by
    ext i
    simp only [mem_filter,mem_range,mem_Ico]
    omega
  rw [reach,duration_sum,← sum_filter,he,← Grid.atom_tail]
  simp only [mass,Nat.add_sub_cancel,tail]

lemma charged_tail (hj : j < L) (c : ℝ) :
    reach (durations L) (mass L c) j = ((1+c) / (oddDen j + c))^2 := by
  rw [mass_reach,Grid.ideal,ite_eq_left hj]
  simp only [Grid.height,unitGrid,id_eq,Nat.cast_succ,Nat.cast_zero,zero_add,add_zero,oddDen]
  ring

lemma ideal_reach (hj : j < L) :
    reach (durations L) (mass L 0) j = inverseSquare j := by
  rw [charged_tail hj,add_zero,add_zero,div_pow,one_pow,inverseSquare]

lemma charged_information (L : ℕ) (hc : 0 ≤ c) :
    reward L (durations L) (mass L c) = ((1+c) * shifted L c)^2 := by
  rw [reward,spanSum,shifted,Finset.mul_sum]
  apply congrArg (· ^ 2)
  refine sum_congr rfl fun j hj => ?_
  rw [charged_tail (mem_range.mp hj),Real.sqrt_sq (by have := oddDen_pos j; positivity),oddDen]
  ring

lemma ideal_information (L : ℕ) :
    reward L (durations L) (mass L 0) = shifted L 0 ^ 2 := by
  rw [charged_information L le_rfl,add_zero,one_mul]

lemma mass_sum (L : ℕ) (c : ℝ) (f : ℕ → ℝ) (h : f 0 = 0) :
    ∑ i ∈ durations L, mass L c i * f i =
      ∑ j ∈ range L, (f (j+1) - f j) * reach (durations L) (mass L c) j := by
  rw [duration_sum]
  simp only [mass_reach,← Grid.atom_tail,tail_sum,h,sub_zero,mass,Nat.add_sub_cancel,mul_comm]

end Budget
end QuantumLearning.StopBridge.Prices
end

end Papers.quantum_learning_and_measurement
