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

public import Papers.quantum_learning_and_measurement.LearnBridgeRectanglePrice

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Integrating a time-ordered pair and splitting it into three domains
-/

open MeasureTheory Filter Finset
open scoped ENNReal Topology ComplexConjugate Real
noncomputable section
namespace QuantumLearning.Stationary

variable {x y t s w v : ℝ} {m n : ℤ}
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  {a b c : ℝ} {I J : Set ℝ} {f g : ℝ → E}

open Bessel
namespace Dual

variable {p : ℕ} {d u r : ℝ} {q : ℤ → ℂ}
variable {F : ℝ → ℂ} {M : ℝ}
variable {l h r₁ r₂ : ℝ}
variable {D D₁ D₂ D₃ : Set (ℝ × ℝ)}

/-- `cost` is given by `‖∫ z in D, pairing F f g z‖`. -/
def cost (F : ℝ → ℂ) (f g : ℝ → E) (D : Set (ℝ × ℝ)) :=
  ‖∫ z in D, pairing F f g z‖

omit [InnerProductSpace ℂ E] in
theorem restrict (hf : Test time f 1) (hi : MeasurableSet I) (ht : I ⊆ time) :
    Test I f 1 := ⟨hi,ht,hf.strong,fun t h => hf.limited t (ht h),zero_le_one⟩

theorem cost_trivial (hF : Expansion F q M) (hf : Test time f 1) (hg : Test time g 1)
    (hi : MeasurableSet I) (hit : I ⊆ time) (hj : MeasurableSet J) (hjt : J ⊆ time)
    (hsub : D ⊆ I ×ˢ J) :
    cost F f g D ≤ M * volume.real I * volume.real J := by
  have h₁ := restrict hf hi hit
  have h₂ := restrict hg hj hjt
  have hfin : volume (I ×ˢ J) ≠ ∞ := by
    change (volume.prod volume) _ ≠ ∞
    rw [Measure.prod_prod]
    exact ENNReal.mul_ne_top h₁.finite h₂.finite
  have hb (z) (hz : z ∈ D) : ‖pairing F f g z‖ ≤ M := by
    simpa only [mul_one] using pairing_bound hF h₁ h₂ (hsub hz)
  have hmul : volume.real (I ×ˢ J) = volume.real I * volume.real J := by
    change (volume.prod volume).real (I ×ˢ J) = _
    simp only [Measure.real,Measure.prod_prod,ENNReal.toReal_mul]
  calc
    _ ≤ M * volume.real D := norm_setIntegral_le_of_norm_le_const
      ((measure_mono hsub).trans_lt (lt_top_iff_ne_top.mpr hfin)) hb
    _ ≤ M * volume.real (I ×ˢ J) := mul_le_mul_of_nonneg_left
      (measureReal_mono hsub hfin) hF.nonneg
    _ = _ := by rw [hmul,mul_assoc]

theorem cost_split (hF : Expansion F q M) (hf : Test time f 1) (hg : Test time g 1)
    (hsub : D ⊆ time ×ˢ time)
    (he : D = D₁ ∪ D₂ ∪ D₃) (h₂ : MeasurableSet D₂) (h₃ : MeasurableSet D₃)
    (hd₁₂ : Disjoint D₁ D₂) (hd₁₃ : Disjoint D₁ D₃) (hd₂₃ : Disjoint D₂ D₃) :
    cost F f g D ≤ cost F f g D₁ + cost F f g D₂ + cost F f g D₃ := by
  have hi := (pairing_int hF hf hg).mono_set hsub
  rw [he] at hi ⊢
  have h₁₂ := hi.mono_set Set.subset_union_left
  unfold cost
  rw [setIntegral_union (Set.disjoint_union_left.mpr ⟨hd₁₃,hd₂₃⟩) h₃ h₁₂
    (hi.mono_set Set.subset_union_right),
    setIntegral_union hd₁₂ h₂ (h₁₂.mono_set Set.subset_union_left)
    (h₁₂.mono_set Set.subset_union_right)]
  exact (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)


end Dual
end QuantumLearning.Stationary
end

end Papers.quantum_learning_and_measurement
