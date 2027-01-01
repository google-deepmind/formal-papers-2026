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

public import Papers.quantum_learning_and_measurement.LearnBridgeReferences
public import Papers.quantum_learning_and_measurement.LearnBridgeRepeat
public import Papers.quantum_learning_and_measurement.LearnBridgeBudget

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# A finite collective measurement with relative matrix accuracy

The same measurement works for every state. The test list used to certify
its accuracy may depend on the true state. Its size enters the tail bound,
whereas the size of the list fixing the quadrature moments does not.
-/

open scoped ComplexOrder Matrix.Norms.L2Operator MatrixOrder
open Matrix Finset
noncomputable section
namespace QuantumLearning.Block.Learn

variable {D : Type*} [Fintype D] [DecidableEq D] [Nonempty D]
  {t n : ℕ} {δ A : ℝ} {Ω : Type} [Fintype Ω] {ρ Q : Mat D}

/-- `Accurate` is given by `-((8*δ) • reference ρ (Fintype.card D : ℝ)⁻¹) ≤ H - ρ ∧ H - ρ ≤ (8*δ)
• reference ρ (Fintype.card D : ℝ)⁻¹`. -/
def Accurate (ρ H : Mat D) (δ : ℝ) : Prop :=
  -((8*δ) • reference ρ (Fintype.card D : ℝ)⁻¹) ≤ H - ρ ∧
    H - ρ ≤ (8*δ) • reference ρ (Fintype.card D : ℝ)⁻¹

theorem Readout.one_direction (R : Readout D t Ω) (hρ : Mixed ρ) (hq : 0 ≤ Q)
    (ht : 0 < t) (htd : t ≤ (Fintype.card D) ^ 2) (hδ : 0 < δ) (hδ' : δ ≤ 1)
    (hn : 0 < n) (hb : budget (Fintype.card D) t δ A ≤ n)
    (h₁ : R.Controlled Q (tilt (Fintype.card D) t δ))
    (h₂ : R.Controlled Q (-tilt (Fintype.card D) t δ)) :
    chance (iid (R.prob ρ)) (fun w : Fin n → Ω =>
      δ * (mass Q ρ + (Fintype.card D : ℝ)⁻¹) < |mass Q (R.estimate w - ρ)|) ≤
      2 * Real.exp (-((A+8) * Fintype.card D)) := by
  have hd : 0 < (Fintype.card D : ℝ) := by positivity
  have htd' : (t:ℝ) ≤ (Fintype.card D : ℝ) ^ 2 := by exact_mod_cast htd
  have hs := (tilt_range hd htd' hδ.le hδ').1
  apply (R.score_tail hρ hs h₁ h₂ hn ht _).trans
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  exact Real.exp_le_exp.mpr
    (budget_tail hd (by positivity) htd' (mass_nonneg hq hρ.1) (by positivity) hδ hb)

theorem accurate_readout (D : Type*) [Fintype D] [DecidableEq D] [Nonempty D]
    (ht : 0 < t) (htd : t ≤ (Fintype.card D) ^ 2) (hδ : 0 < δ) (hδ' : δ ≤ 1) :
    ∃ (Ω : Type) (_ : Fintype Ω) (R : Readout D t Ω), ∀ n : ℕ, 0 < n →
    ∀ A : ℝ, 0 ≤ A → budget (Fintype.card D) t δ A ≤ n →
    ∀ ρ : Mat D, Mixed ρ →
    chance (iid (R.prob ρ)) (fun w : Fin n → Ω => ¬ Accurate ρ (R.estimate w) δ) ≤
      2 * Real.exp (-A) := by
  classical
  let d := Fintype.card D
  have hd : 0 < (d : ℝ) := by unfold d; positivity
  have htd' : (t:ℝ) ≤ (d:ℝ) ^ 2 := by exact_mod_cast htd
  obtain ⟨F, hf, hall⟩ := uniform_tests D (inv_pos.mpr hd)
  let s := tilt d t δ
  have hs : |s| ≤ 1/4 := (tilt_range hd htd' hδ.le hδ').2
  let v : F × Bool → Vec D := fun x => x.1
  let z : F × Bool → ℝ := fun x => if x.2 then s else -s
  have hz (x : F × Bool) : |z x| ≤ 1/4 := by
    unfold z
    split
    · exact hs
    · rwa [abs_neg]
  obtain ⟨Ω, hΩ, R, hr⟩ := finite_readout ht v z (fun x => hf _ x.1.property) hz
  refine ⟨Ω, hΩ, R, ?_⟩
  intro n hn A ha hb ρ hρ
  obtain ⟨S, hS, hsize, htest⟩ := hall ρ hρ
  let err := fun (x : Vec D) (w : Fin n → Ω) =>
    δ * (mass (ray x) ρ + (d:ℝ)⁻¹) < |mass (ray x) (R.estimate w - ρ)|
  have hu (x) (hx : x ∈ S) :
      chance (iid (R.prob ρ)) (err x) ≤ 2 * Real.exp (-((A+8) * d)) :=
    R.one_direction hρ (ray_nonneg x) ht htd hδ hδ' hn hb
      (hr (⟨x, hS hx⟩, true)) (hr (⟨x, hS hx⟩, false))
  have hp := iid_nonneg (t := n) (R.prob_nonneg hρ)
  refine (chance_mono hp ?_).trans ((chance_union hp hu).trans ?_)
  · intro w hw
    by_contra! h
    apply hw
    refine htest _ ((R.estimate_self w).sub hρ.1.isSelfAdjoint) δ hδ.le ?_
    intro x hx
    exact le_of_not_gt (h x hx)
  · apply le_trans _ (uniform_tail (d := d) Fintype.card_pos ha)
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hsize) (by positivity)


end QuantumLearning.Block.Learn
end

end Papers.quantum_learning_and_measurement
