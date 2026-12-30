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

public import Papers.quantum_learning_and_measurement.VectorRecords

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Multivariate regularity of the physical output laws

In addition to the explicit coordinate derivatives, the finite adaptive
output laws have Fréchet derivatives in the real parameter vector. This
allows local unbiasedness to be stated using the identity derivative.
-/

noncomputable section
namespace Phase.VectorMemory
open NormedSpace

variable {p m : ℕ} {H Ω E F W : Type*} [Fintype H] [Fintype Ω]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    [NormedAddCommGroup W] [InnerProductSpace ℂ W]

/-- Fields of `RegularLaw` for multivariate regularity of the physical output laws: `nonneg`,
`mass`, `diff`. -/
structure RegularLaw (P : H → Params p → ℝ) : Prop where
  /-- `RegularLaw.nonneg` has type `∀ h θ, 0 ≤ P h θ`. -/
  nonneg : ∀ h θ, 0 ≤ P h θ
  /-- `RegularLaw.mass` has type `∀ θ, ∑ h, P h θ = 1`. -/
  mass : ∀ θ, ∑ h, P h θ = 1
  /-- `RegularLaw.diff` has type `∀ h, DifferentiableAt ℝ (P h) 0`. -/
  diff : ∀ h, DifferentiableAt ℝ (P h) 0

lemma RegularLaw.partials {P : H → Params p → ℝ} (hr : RegularLaw P) : HasPartials P := by
  intro h i
  let L := ContinuousLinearMap.single ℝ (fun _ : Fin p => ℝ) i
  have hd : DifferentiableAt ℝ (P h) (L 0) := by rw [map_zero]; exact hr.diff h
  exact (hd.comp 0 L.differentiableAt).hasDerivAt

lemma RegularLaw.zero_partial {P : H → Params p → ℝ} (hr : RegularLaw P)
    (h : H) (i : Fin p) (hz : P h 0 = 0) : partialAtZero (P h) i = 0 :=
  null_partial hr.nonneg hr.partials h i hz

lemma RegularLaw.partial_sum {P : H → Params p → ℝ} (hr : RegularLaw P) (i : Fin p) :
    ∑ h, partialAtZero (P h) i = 0 := by
  have hd := HasDerivAt.fun_sum (u := Finset.univ) (fun h _ => hr.partials h i)
  simp_rw [hr.mass] at hd
  exact hd.unique (hasDerivAt_const _ _)

lemma fixed_map_diff (A : E →L[ℂ] F) {X : Params p → E} (h : DifferentiableAt ℝ X 0) :
    DifferentiableAt ℝ (fun θ => A (X θ)) 0 :=
  (A.restrictScalars ℝ).differentiableAt.comp 0 h

lemma varying_map_diff {A : Params p → E →L[ℂ] F} {X : Params p → E}
    (hA : DifferentiableAt ℝ A 0) (hX : DifferentiableAt ℝ X 0) :
    DifferentiableAt ℝ (fun θ => A θ (X θ)) 0 := by
  let L := ContinuousLinearMap.restrictScalarsL ℂ E F ℝ ℝ
  exact (L.differentiableAt.comp 0 hA).clm_apply hX

lemma operatorExp_diff [CompleteSpace E] (A : Fin p → E →L[ℂ] E) :
    DifferentiableAt ℝ (fun θ : Params p => operatorExp (∑ i, θ i • A i)) 0 := by
  let S := fun θ : Params p => ∑ i, θ i • A i
  have hs : DifferentiableAt ℝ S 0 :=
    DifferentiableAt.fun_sum fun i _ => (differentiableAt_apply i _).smul_const (A i)
  have hz : S 0 = 0 := by simp [S]
  have he : DifferentiableAt ℝ operatorExp (S 0) := by
    rw [hz]
    exact (hasFDerivAt_exp_zero (𝕂 := ℝ) (𝔸 := E →L[ℂ] E)).differentiableAt
  exact he.comp 0 hs

theorem pulse_diff [CompleteSpace W] : DifferentiableAt ℝ (pulse W (p := p)) 0 :=
  operatorExp_diff (starGenerator W)

/-- Joint differentiability of every refined history, including dark branches. -/
theorem adaptive_diff {H E : Type} [Fintype H] [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] {X : H → Params p → E} (hc : Adaptive p E m X) :
    ∀ h, DifferentiableAt ℝ (X h) 0 := by
  induction hc with
  | start x _ => exact fun h => differentiableAt_const _
  | free _ A ih => exact fun a => fixed_map_diff ((A a.1).op a.2) (ih a.1)
  | call _ V A ih =>
    exact fun a => fixed_map_diff ((A a.1).op a.2) (varying_map_diff pulse_diff
      (fixed_map_diff (V a.1).toContinuousLinearMap (ih a.1)))

variable {J G : Type} [Fintype J] [NormedAddCommGroup G]
    [InnerProductSpace ℂ G] [FiniteDimensional ℂ G] {X : J → Params p → G}
    {B : J → Type*} [∀ h, Fintype (B h)]

theorem adaptive_regular (hc : Adaptive p G m X) : RegularLaw (fun h θ => ‖X h θ‖ ^ 2) :=
  ⟨fun _ _ => sq_nonneg _, (adaptive_budget le_rfl hc).mass,
    fun h => (adaptive_diff hc h).norm_sq ℂ⟩

theorem readout_regular (hc : Adaptive p G m X) (A : ∀ h, Instrument G F (B h)) :
    RegularLaw (fun a θ => ‖process X A a θ‖ ^ 2) :=
  ⟨fun _ _ => sq_nonneg _, (process_budget (adaptive_budget le_rfl hc) A).mass,
    fun a => (fixed_map_diff ((A a.1).op a.2) (adaptive_diff hc a.1)).norm_sq ℂ⟩

theorem report_regular {P : H → Params p → ℝ} (hr : RegularLaw P) (R : Reporting H Ω) :
    RegularLaw (recordLaw P R) := by
  obtain ⟨hp, hn⟩ := record_probabilities hr.nonneg hr.mass R
  exact ⟨hp, hn, fun ω => DifferentiableAt.fun_sum
    (fun h _ => (hr.diff h).const_mul (R.weight h ω))⟩

theorem measured_regular (hc : Adaptive p G m X) (A : ∀ h, Instrument G F (B h))
    (R : Reporting (Σ h, B h) Ω) :
    RegularLaw (recordLaw (fun a θ => ‖process X A a θ‖ ^ 2) R) :=
  report_regular (readout_regular hc A) R

end Phase.VectorMemory
end

end Papers.quantum_learning_and_measurement
