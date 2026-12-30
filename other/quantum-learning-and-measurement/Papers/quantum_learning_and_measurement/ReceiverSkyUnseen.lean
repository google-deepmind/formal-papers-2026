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

public import Papers.quantum_learning_and_measurement.ReceiverSkyPointTide

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# The exact projection disk of arbitrarily oriented masses at specified radii
-/

noncomputable section
namespace QuantumLearning.Receiver.Decision.Sky

open Set Filter Topology
open QuantumLearning.Receiver.Grain
open scoped Real RealInnerProductSpace ComplexConjugate

/-- Projected direction, including an arbitrary component normal to the
measurement plane. -/
def validProjection (z : ℂ) := ∃ u : ℝ, u^2 + ‖z‖^2 = 1

theorem valid_iff_norm (z : ℂ) : validProjection z ↔ ‖z‖ ≤ 1 := by
  constructor
  · rintro ⟨u,hu⟩
    nlinarith [sq_nonneg u]
  · intro hz
    have h : 0 ≤ 1-‖z‖^2 := by nlinarith [norm_nonneg z]
    refine ⟨Real.sqrt (1-‖z‖^2),?_⟩
    rw [Real.sq_sqrt h]
    ring

theorem projected_square (a : ℝ) (ha : 0 ≤ a) (c : ℂ) :
    (∃ z, validProjection z ∧ (a:ℂ) * z^2 = c) ↔ ‖c‖ ≤ a := by
  constructor
  · rintro ⟨z,hz,rfl⟩
    have h := (valid_iff_norm z).mp hz
    rw [norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg ha]
    exact mul_le_of_le_one_right ha (by nlinarith [norm_nonneg z])
  · intro hc
    rcases ha.eq_or_lt with h|h
    · subst a
      have hz := norm_le_zero_iff.mp hc
      exact ⟨0,(valid_iff_norm _).mpr (by simp),by simp [hz]⟩
    have hn : (a:ℂ) ≠ 0 := by exact_mod_cast h.ne'
    obtain ⟨z,hz⟩ := IsAlgClosed.exists_pow_nat_eq (c/(a:ℂ)) (by decide : 0 < (2:ℕ))
    refine ⟨z,(valid_iff_norm z).mpr ?_,by rw [hz,mul_div_cancel₀ _ hn]⟩
    have ht := congrArg norm hz
    rw [norm_pow,norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg ha] at ht
    have hi : ‖z‖^2 ≤ 1 := ht.trans_le (div_le_one_of_le₀ hc ha)
    nlinarith

variable {ι : Type} (s : Finset ι) (m d : ι → ℝ)

/-- `skyRadius` is given by `∑ i ∈ s, favorable (m i) (d i)`. -/
def skyRadius := ∑ i ∈ s, favorable (m i) (d i)
/-- `directions` is given by `{c : ℂ | ∃ z : ι → ℂ, (∀ i ∈ s, validProjection (z i)) ∧ ∑ i ∈ s,
source (m i) (d i) (z i) = c}`. -/
def directions := {c : ℂ | ∃ z : ι → ℂ, (∀ i ∈ s, validProjection (z i)) ∧
  ∑ i ∈ s, source (m i) (d i) (z i) = c}

theorem radius_nonneg (hm : ∀ i ∈ s, 0 ≤ m i) (hd : ∀ i ∈ s, 0 < d i) :
    0 ≤ skyRadius s m d := by
  apply Finset.sum_nonneg
  intro i hi
  have := hm i hi
  have := hd i hi
  unfold favorable strength gmSun
  positivity

theorem possible_disk (hm : ∀ i ∈ s, 0 ≤ m i) (hd : ∀ i ∈ s, 0 < d i) (c : ℂ) :
    c ∈ directions s m d ↔ ‖c‖ ≤ skyRadius s m d := by
  constructor
  · rintro ⟨z,hz,rfl⟩
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum ?_)
    intro i hi
    rw [source_norm (hm i hi) (hd i hi)]
    have hv := (valid_iff_norm _).mp (hz i hi)
    have hm' := hm i hi
    have hd' := hd i hi
    apply mul_le_of_le_one_right
    · unfold favorable strength gmSun;positivity
    · nlinarith [norm_nonneg (z i)]
  · intro h
    obtain ⟨z,hz,he⟩ := (projected_square _ (radius_nonneg s m d hm hd) c).mpr h
    refine ⟨fun _ => z,fun _ _ => hz,?_⟩
    rw [← he,skyRadius,Complex.ofReal_sum,Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    unfold source tideOf favorable
    push_cast
    ring

end QuantumLearning.Receiver.Decision.Sky

end

end Papers.quantum_learning_and_measurement
