/-
Copyright (c) 2026 Muhammad Nadir Shah Khan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Muhammad Nadir Shah Khan
-/
module

/- Source paper attribution (adapted work):
Adapted from Muhammad Nadir Shah Khan's “A Lean-verified norm limit for a random
principal Fourier submatrix” (CC BY 4.0). The proof code is licensed under Apache 2.0.
Source: https://claude.ai/artifact/CGCA72AQ9DErRmjm2F6Jqw
Source license: https://creativecommons.org/licenses/by/4.0/
-/

public import Papers.fourier_ten_percent.FourierDilutedBinary
public import Papers.fourier_ten_percent.FourierFreeModelCauchy
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith

/-! Actual scalar vacuum and color resolvents throughout a complete exposure interval. -/

namespace Papers.fourier_ten_percent

public noncomputable section

namespace FourierBinaryBranch
open FourierFreeModel Monoid.CoprodI
open scoped Topology

/-- The same scalar shift works at every dilution, with a strictly increasing branch. -/
theorem diluted_stable_shift (ρ u a : ℝ) (hρ : 0 < ρ) (half : ρ < 1 / 2)
    (hu : Real.sqrt (variance ρ) < u) (ha : 0 ≤ a) (ha' : a ≤ 1) :
    let p := dilutedMass ρ a hρ.le (by linarith) ha ha'
    let d := dilutedValues ρ u
    let v := V ρ u
    scalarShift p d v=z ρ u ∧
      (∑ j, p.val j/(v-d j)^2) < 2*(scalarCauchy p d v)^2 := by
  dsimp only
  obtain ⟨_,mean,second⟩ := diluted_moments ρ u a hρ half hu ha ha'
  obtain ⟨_,hM,shift,_,_,margin⟩ := regular_parameters hρ half hu
  constructor
  · unfold scalarShift; rw [mean]; linarith
  · rw [mean, second]
    have varpos : 0≤variance ρ/u^2 := div_nonneg (mul_nonneg hρ.le (by linarith)) (sq_nonneg _)
    have scale : a*(variance ρ/u^2) < 1 :=
      ((mul_le_mul_of_nonneg_right ha' varpos).trans_eq (one_mul _)).trans_lt margin
    nlinarith [mul_pos (sq_pos_of_pos hM) (sub_pos.mpr scale)]

/-- Both conditional factor means and the vacuum mean are computed on the genuine
Hilbert-space inverse of the diluted pencil. -/
theorem diluted_physical_resolvent (ρ u a : ℝ) (hρ : 0 < ρ) (half : ρ < 1 / 2)
    (hu : Real.sqrt (variance ρ) < u) (ha : 0 ≤ a) (ha' : a ≤ 1) :
    let p := dilutedMass ρ a hρ.le (by linarith) ha ha'
    let d := dilutedValues ρ u
    let v := V ρ u
    let R := resolvent (scalarFreeSum p d) (z ρ u : ℂ)
    vacuumMean R = (cauchy ρ v : ℂ) ∧ ∀ s j, 0<p.val j →
      conditionalValue (repeatedMass p) s j R = ((v-d j)⁻¹ : ℝ) := by
  dsimp only
  let p := dilutedMass ρ a hρ.le (by linarith) ha ha'
  let d := dilutedValues ρ u
  let v := V ρ u
  obtain ⟨ext,mean,_⟩ := diluted_moments ρ u a hρ half hu ha ha'
  obtain ⟨shift,stable⟩ := diluted_stable_shift ρ u a hρ half hu ha ha'
  rw [← shift]
  constructor
  · rw [← mean]; exact physical_scalar_cauchy p d v ext stable
  · intro s j h; exact physical_scalar_conditional p d v ext stable s j h

private abbrev Exposure := Set.Icc (0:ℝ) 1

private theorem continuous_mass (ρ : ℝ) (hρ : 0 ≤ ρ) (hρ' : ρ ≤ 1) :
    Continuous (fun a : Exposure => dilutedMass ρ a hρ hρ' a.2.1 a.2.2) := by
  apply Continuous.subtype_mk
  apply continuous_pi
  intro j
  fin_cases j <;> dsimp [dilutedMass] <;> fun_prop

/-- One open spectral neighborhood of the target works simultaneously for every
exposure fraction, including both endpoint laws. -/
theorem diluted_uniform_gap (ρ u : ℝ) (hρ : 0 < ρ) (half : ρ < 1 / 2)
    (hu : Real.sqrt (variance ρ) < u) :
    ∃ ε : ℝ, 0<ε ∧ ∀ (a : ℝ) (ha : 0≤a) (ha' : a≤1) (w : ℂ),
      ‖w-(z ρ u:ℂ)‖<ε → w ∈ resolventSet ℂ
        (scalarFreeSum (dilutedMass ρ a hρ.le (by linarith) ha ha') (dilutedValues ρ u)) := by
  let P (a : Exposure) := dilutedMass ρ a hρ.le (by linarith) a.2.1 a.2.2
  let H (a : Exposure) := scalarFreeSum (P a) (dilutedValues ρ u)
  let X := Operator (Word (fun _ : Bool => Fin 3))
  let pencil (q : ℂ × Exposure) : X := algebraMap ℂ X q.1 - H q.2
  have hp : Continuous (fun a : Exposure => repeatedMass (P a)) :=
    continuous_pi (fun _ => continuous_mass _ _ _)
  let f : Fin 3 → ℂ := fun j => (dilutedValues ρ u j : ℂ)
  have cF (s : Bool) : Continuous (fun a : Exposure => colorOperator (repeatedMass (P a)) s f) :=
    (continuous_colorOperator (G:=fun _ : Bool => Fin 3) s f).comp hp
  have hH : Continuous H := (cF false).add (cF true)
  have hc : Continuous pencil :=
      ((continuous_algebraMap ℂ X).comp continuous_fst).sub (hH.comp continuous_snd)
  let O := pencil ⁻¹' {x : X | IsUnit x}
  have openO : IsOpen O := Units.isOpen.preimage hc
  have cover : ({(z ρ u:ℂ)} : Set ℂ) ×ˢ (Set.univ : Set Exposure) ⊆ O := by
    rintro ⟨w,a⟩ ⟨hw,_⟩; obtain rfl : w=(z ρ u:ℂ) := hw
    exact diluted_actual_gap ρ u a hρ half hu a.2.1 a.2.2
  obtain ⟨U,A,hU,_,hz,hA,sub⟩ :=
      generalized_tube_lemma isCompact_singleton isCompact_univ openO cover
  obtain ⟨ε,he,ball⟩ := Metric.mem_nhds_iff.mp (hU.mem_nhds (hz (Set.mem_singleton _)))
  refine ⟨ε,he,?_⟩
  intro a ha ha' w hw
  exact sub (show (w,(⟨a,ha,ha'⟩ : Exposure)) ∈ U ×ˢ A from
    ⟨ball (by simpa [Metric.mem_ball,dist_eq_norm] using hw), hA (Set.mem_univ _)⟩)

end FourierBinaryBranch

end

end Papers.fourier_ten_percent
