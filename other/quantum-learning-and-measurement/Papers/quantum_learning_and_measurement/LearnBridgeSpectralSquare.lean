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

public import Papers.quantum_learning_and_measurement.LearnBridgeSquareOrder

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Two orders and arbitrary fixed restrictions of both tested times
-/

open MeasureTheory Filter Finset
open scoped ENNReal Topology ComplexConjugate Real
noncomputable section
namespace QuantumLearning.Stationary

variable {x y t s w v : ℝ} {m n : ℤ}
variable {ι : Type} [Fintype ι] {M : ℝ}

namespace Spectrum

variable (P : Spectrum ι M)
variable (Q : Spectrum ι M)
variable {p : ℕ} {d : ℝ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [CompleteSpace E] {f g : ℝ → E}

open QuantumLearning.Stationary.Dual

variable {P Q}

theorem Close.square (h : P.Close Q p d) (hp : 1 ≤ p) (hd : 0 ≤ d)
    (hf : Test time f 1) (hg : Test time g 1) (i j : ι) :
    ‖∫ z in time ×ˢ time, pairing (P.diff Q i j) f g z‖ ≤ 2 * constant p * d := by
  rw [ordered_split _ (pairing_int (P.diff_expansion Q i j) hf hg)]
  refine (norm_add_le _ _).trans ((add_le_add (h.ordered hp hd hf hg i j)
    (h.reversed hp hd hf hg i j)).trans_eq ?_)
  ring

omit [CompleteSpace E] [InnerProductSpace ℂ E] in
theorem masked {I : Set ℝ} (h : Test I f 1) : Test time (I.indicator f) 1 := by
  refine ⟨measurableSet_Ico,Set.Subset.rfl,h.strong.indicator h.measurable,
    fun t _ => ?_,zero_le_one⟩
  by_cases ht : t ∈ I
  · rw [Set.indicator_of_mem ht]
    exact h.limited _ ht
  rw [Set.indicator_of_notMem ht,norm_zero]
  exact zero_le_one

omit [CompleteSpace E] in
theorem pairing_restrict {I J : Set ℝ} {F : ℝ → ℂ} {D : Set (ℝ × ℝ)}
    (hf : Test I f 1) (hg : Test J g 1) :
    (∫ z in D, pairing F (I.indicator f) (J.indicator g) z) =
      ∫ z in D ∩ (I ×ˢ J), pairing F f g z := by
  rw [← setIntegral_indicator (hf.measurable.prod hg.measurable)]
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  by_cases ht : z.1 ∈ I <;> by_cases hs : z.2 ∈ J <;>
    simp [pairing,Set.indicator,ht,hs]

theorem Close.triangle_on (h : P.Close Q p d) (hp : 1 ≤ p) (hd : 0 ≤ d)
    {I J : Set ℝ} (hf : Test I f 1) (hg : Test J g 1) (i j : ι) :
    ‖∫ z in triangle 0 1 ∩ (I ×ˢ J), pairing (P.diff Q i j) f g z‖ ≤ constant p * d := by
  rw [← pairing_restrict hf hg]
  exact h.ordered hp hd (masked hf) (masked hg) i j

theorem Close.rectangle (h : P.Close Q p d) (hp : 1 ≤ p) (hd : 0 ≤ d)
    {I J : Set ℝ} (hf : Test I f 1) (hg : Test J g 1) (i j : ι) :
    ‖∫ z in I ×ˢ J, pairing (P.diff Q i j) f g z‖ ≤ 2 * constant p * d := by
  have hh := h.square hp hd (masked hf) (masked hg) i j
  rw [pairing_restrict hf hg,Set.inter_eq_self_of_subset_right
    (Set.prod_mono hf.subset hg.subset)] at hh
  exact hh


end Spectrum
end QuantumLearning.Stationary
end

end Papers.quantum_learning_and_measurement
