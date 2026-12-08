/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2611_30220.MixedAncillaExample
public import Papers.arxiv_2611_30220.HarmonicAncillaRate
public import Papers.arxiv_2611_30220.UncalibratedAncillaLimit
import all Papers.arxiv_2611_30220.MixedAncillaExample

/-! Decay of the conditional subentropy and ordinary error bound for indistinguishable labels. -/
public section
noncomputable section
open Filter Set Asymptotics
open scoped Topology BigOperators MatrixOrder ComplexOrder

namespace Papers.arxiv_2611_30220.AncillaExamples
open Measurement Pinching ClassicalCurve ConditionalContinuity CompactStability AncillaLimit

/-- At every positive dimension d, the error in the leading term 1/(4d) is at most 1/(2d²). -/
theorem mixedBinary_conditional_remainder (D : Type*) [Fintype D] [DecidableEq D] [Nonempty D] :
    |mixedBinaryConditional D - 1 / (4 * (Fintype.card D : ℝ))| ≤
      1 / (2 * (Fintype.card D : ℝ)^2) := by
  rw [mixedBinary_conditional_eq_harmonic]
  exact harmonic_ancilla_remainder _ Fintype.card_pos

/-- The Section 6.3 expansion for the conditional subentropy of the actual ensemble. -/
theorem mixedBinary_conditional_asymptotic :
    (fun k : ℕ ↦ mixedBinaryConditional (Fin (k + 1)) - 1 / (4 * ((k + 1 : ℕ) : ℝ)))
      =O[atTop] (fun k : ℕ ↦ 1 / ((k + 1 : ℕ) : ℝ)^2) := by
  refine isBigO_iff.mpr ⟨1/2, .of_forall fun k ↦ ?_⟩
  rw [Real.norm_eq_abs, Real.norm_of_nonneg (by positivity : 0 ≤ 1 / ((k + 1 : ℕ) : ℝ)^2)]
  calc
    _ ≤ 1 / (2 * ((k + 1 : ℕ) : ℝ)^2) := by
      simpa only [Fintype.card_fin] using mixedBinary_conditional_remainder (Fin (k + 1))
    _ = _ := by ring

theorem mixedBinary_mem_curveRange (k : ℕ) :
    mixedBinaryConditional (Fin (k + 1)) ∈ curveRange 0 := by
  let D := Fin (k + 1)
  have h := optimal_discrimination_bound 0 (by decide : Fintype.card (Fin 2) = 0 + 2)
    fairBinaryPrior fair_mem (fun _ ↦ uniformMatrix D) (fun _ ↦ uniformMatrix_density D)
  have he := optimal_error_range 0 (by decide : Fintype.card (Fin 2) = 0 + 2)
    fairBinaryPrior fair_mem (fun _ ↦ uniformMatrix D) (fun _ ↦ uniformMatrix_density D)
  exact ⟨h.1, h.2.1.trans (phi_maps_to_curveRange 0 he).2⟩

/-- The ordinary inverse decreases strictly between ancillary dimensions one and two. -/
theorem mixedBinary_ordinary_bound_drops :
    phiInverse 0 (mixedBinaryConditional (Fin 2)) (mixedBinary_mem_curveRange 1) <
      phiInverse 0 (mixedBinaryConditional (Fin 1)) (mixedBinary_mem_curveRange 0) := by
  apply phiInverse_strictMono
  have hone : mixedBinaryConditional (Fin 1) = Real.log 2 - 1 / 2 := by
    rw [mixedBinary_conditional_eq_harmonic]
    norm_num [harmonic_succ, harmonic_zero]
    ring
  simpa only [hone] using mixedBinary_qubit_gap.2

/-- For the actual mixed-signal ensemble the ordinary inverse vanishes in the limit,
while its optimal guessing error is one half at every dimension. -/
theorem mixedBinary_ordinary_bound_tendsto :
    Tendsto (fun k ↦ phiInverse 0 (mixedBinaryConditional (Fin (k + 1)))
        (mixedBinary_mem_curveRange k))
      atTop (𝓝 0) := by
  apply ordinary_inverse_tendsto_zero
  let v (_ : Unit) : ℂ := 1
  have hv : amplitude v v = 1 := by simp [v, amplitude, dotProduct]
  have hρ : (projector v).PosSemidef ∧ (projector v).trace = 1 :=
    ⟨Matrix.posSemidef_vecMulVec_self_star _, by simp [projector, Matrix.trace_vecMulVec, v]⟩
  let E : Ensemble (Fin 2) Unit := ⟨⟨fairBinaryPrior, fair_mem⟩, fun _ ↦ ⟨projector v, hρ⟩⟩
  have h := (uncalibrated_ancilla_inverse_tendsto 0 (by decide) E).1
  exact h.congr fun k ↦ mixedBinary_common_pure_extension (Fin (k + 1)) v hv

end Papers.arxiv_2611_30220.AncillaExamples
