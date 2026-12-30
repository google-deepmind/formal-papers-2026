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

public import Papers.quantum_learning_and_measurement.DustBounds

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Sharp endpoints attained by radial profiles independent of the tidal response
-/

noncomputable section
namespace QuantumLearning.Receiver.Grain.Population

open Set MeasureTheory
open scoped ComplexConjugate



variable {r : ℝ} {c d : ℂ → ℝ} {s : Set ℂ}

/-- The contact contrast depends only on whether the unperturbed impact
radius exceeds r. It makes no reference to the incident tide. -/
def radialLaw (r a b : ℝ) (z : ℂ) :=
  a + (reference r).indicator (fun _ => b-a) z

theorem radial_integral (r a b : ℝ) : IntegrableOn (radialLaw r a b) (impact r) :=
  (const_integral r a).add ((const_integral r (b-a)).indicator measurableSet_closedBall)

theorem radial_choice (r a b : ℝ) (z : ℂ) :
    radialLaw r a b z = a ∨ radialLaw r a b z = b := by
  unfold radialLaw
  by_cases hz : z ∈ reference r
  · exact Or.inr (by rw [indicator_of_mem hz]; ring)
  · exact Or.inl (by rw [indicator_of_notMem hz,add_zero])

theorem radial_value (hr : 0 < r) (hc : IntegrableOn c (impact r)) (a b : ℝ) :
    change r c (radialLaw r a b) = a * newly r - b * missed r := by
  have hg : ∀ z ∈ gains r, radialLaw r a b z = a :=
    fun z hz => by rw [radialLaw,indicator_of_notMem hz.2,add_zero]
  have hl : ∀ z ∈ losses r, radialLaw r a b z = b :=
    fun z hz => by rw [radialLaw,indicator_of_mem hz.1]; ring
  rw [change_rule hr hc (radial_integral _ _ _),weighted_eq (gains_meas r) hg,
    weighted_eq (losses_meas r) hl]
  rfl

/-- `permitted` is given by `{g : ℂ → ℝ | IntegrableOn g (impact r) ∧ ∀ z ∈ impact r, g z ∈ Icc a
b}`. -/
def permitted (r a b : ℝ) := {g : ℂ → ℝ |
  IntegrableOn g (impact r) ∧ ∀ z ∈ impact r, g z ∈ Icc a b}

theorem extrema (hr : 0 < r) (hc : IntegrableOn c (impact r)) {a b : ℝ} (hab : a ≤ b) :
    IsLeast (change r c '' permitted r a b) (a*newly r - b*missed r) ∧
    IsGreatest (change r c '' permitted r a b) (b*newly r - a*missed r) := by
  have h₁ : radialLaw r a b ∈ permitted r a b := by
    refine ⟨radial_integral _ _ _,?_⟩
    intro z _
    rcases radial_choice r a b z with h|h
    · exact h.symm ▸ left_mem_Icc.mpr hab
    · exact h.symm ▸ right_mem_Icc.mpr hab
  have h₂ : radialLaw r b a ∈ permitted r a b := by
    refine ⟨radial_integral _ _ _,?_⟩
    intro z _
    rcases radial_choice r b a z with h|h
    · exact h.symm ▸ right_mem_Icc.mpr hab
    · exact h.symm ▸ left_mem_Icc.mpr hab
  refine ⟨⟨⟨_,h₁,radial_value hr hc _ _⟩,?_⟩,⟨⟨_,h₂,radial_value hr hc _ _⟩,?_⟩⟩
  · rintro _ ⟨f,hf,rfl⟩
    exact (uniform_bounds hr hc hf.1 hf.2).1
  · rintro _ ⟨f,hf,rfl⟩
    exact (uniform_bounds hr hc hf.1 hf.2).2

end QuantumLearning.Receiver.Grain.Population


end

end Papers.quantum_learning_and_measurement
