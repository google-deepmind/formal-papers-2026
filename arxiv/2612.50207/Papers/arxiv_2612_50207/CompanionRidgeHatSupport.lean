/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2612_50207.CompanionMarchenkoPastur
public import Papers.arxiv_2612_50207.RidgeHatLawSupport
import Mathlib.Tactic

/-! # The upper endpoint and the zero atom of the companion ridge hat law -/

@[expose] public section
namespace Papers.arxiv_2612_50207
open MeasureTheory Set
open scoped ENNReal NNReal

/-- Every left neighborhood of the upper Marchenko–Pastur endpoint has positive mass.
The open interval above the threshold intersects the interior of the density support. -/
theorem companionMarchenkoPastur_upperEndpoint {γ : ℝ} (hγ : 0 < γ) :
    ∀ c < (1 + Real.sqrt γ)^2, 0 < (companionMarchenkoPastur γ) (Ioi c) := by
  let a := (1 - Real.sqrt γ)^2
  let b := (1 + Real.sqrt γ)^2
  let f (s : ℝ) := ENNReal.ofReal (Real.sqrt ((b-s)*(s-a)) / (2*Real.pi*s))
  have hf : Measurable f := by unfold f; fun_prop
  have hab : a < b := by dsimp [a, b]; nlinarith only [Real.sqrt_pos.mpr hγ]
  intro c hc
  let d := max a c
  have hdb : d < b := max_lt hab hc
  have hsub : Ioo d b ⊆ Ioo a b := fun s hs ↦
    ⟨(le_max_left a c).trans_lt hs.1, hs.2⟩
  have hμ : 0 < (volume.restrict (Ioo a b)) (Ioo d b) := by
    rw [Measure.restrict_apply measurableSet_Ioo, inter_eq_left.mpr hsub, Real.volume_Ioo]
    exact ENNReal.ofReal_pos.mpr (sub_pos.mpr hdb)
  have hmass : 0 < (volume.restrict (Ioo a b)).withDensity f (Ioi c) := by
    rw [withDensity_apply f measurableSet_Ioi, setLIntegral_pos_iff hf]
    apply hμ.trans_le (measure_mono ?_)
    intro s hs
    have hsab := hsub hs
    have hs₀ : 0 < s := (sq_nonneg (1 - Real.sqrt γ)).trans_lt hsab.1
    have hf₀ : 0 < f s := ENNReal.ofReal_pos.mpr
      (div_pos (Real.sqrt_pos.mpr (mul_pos (sub_pos.mpr hsab.2) (sub_pos.mpr hsab.1)))
        (mul_pos (mul_pos (by norm_num) Real.pi_pos) hs₀))
    exact ⟨hf₀.ne', (le_max_right a c).trans_lt hs.1⟩
  unfold companionMarchenkoPastur
  rw [add_apply]
  exact hmass.trans_le (le_add_self)

/-- The upper endpoint of the ridge hat law is the ridge transform of the companion
Marchenko–Pastur upper endpoint. -/
theorem companionRidgeHatLaw_upperEndpoint {γ y : ℝ} (hγ : 0 < γ) (hy : 0 < y) :
    let b := (1 + Real.sqrt γ)^2
    ∀ c < b / (b+y), 0 < ((companionMarchenkoPastur γ).map (fun s ↦ s/(s+y))) (Ioi c) :=
  ridgeHatLaw_upperEndpoint (sq_nonneg _) hy (companionMarchenkoPastur_upperEndpoint hγ)

/-- The ridge-transformed companion law retains its entire zero atom. -/
theorem companionRidgeHatLaw_singleton_zero {γ y : ℝ} (hγ : 0 < γ) (hy : 0 < y) :
    ((companionMarchenkoPastur γ).map (fun s ↦ s/(s+y))) {0} = ENNReal.ofReal (1-γ) := by
  rw [ridgeHatLaw_singleton_zero _ hy ((companionMarchenkoPastur_ae_mem γ hγ).mono
    (fun _ hs ↦ hs.1)), companionMarchenkoPastur_singleton_zero]

end Papers.arxiv_2612_50207
