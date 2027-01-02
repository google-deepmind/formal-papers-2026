/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.MeasureTheory.Measure.Map
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Mathlib.Tactic

/-! # Support of the ridge transform of a Gram spectral measure -/

@[expose] public section
namespace Papers.arxiv_2612_50207

open MeasureTheory Set

/-- A Gram law supported on `[0,b]` gives a ridge hat law supported on
`[0,b/(b+y)]` at every positive penalty. -/
theorem ridgeHatLaw_ae_mem {ν : Measure ℝ} {b y : ℝ} (hb : 0 ≤ b) (hy : 0 < y)
    (hs : ∀ᵐ s ∂ν, s ∈ Icc 0 b) :
    ∀ᵐ h ∂(ν.map (fun s ↦ s / (s+y))), h ∈ Icc 0 (b / (b+y)) := by
  have hm : Measurable (fun s : ℝ ↦ s / (s+y)) := by fun_prop
  apply (ae_map_iff hm.aemeasurable measurableSet_Icc).mpr
  filter_upwards [hs] with s h
  have hsy := add_pos_of_nonneg_of_pos h.1 hy
  refine ⟨div_nonneg h.1 hsy.le, (div_le_div_iff₀ hsy (add_pos_of_nonneg_of_pos hb hy)).mpr ?_⟩
  nlinarith only [mul_le_mul_of_nonneg_right h.2 hy.le]

/-- Zero Gram eigenvalues retain their entire mass under the ridge transform. -/
theorem ridgeHatLaw_singleton_zero (ν : Measure ℝ) {y : ℝ} (hy : 0 < y)
    (hs : ∀ᵐ s ∂ν, 0 ≤ s) :
    (ν.map (fun s ↦ s / (s+y))) {0} = ν {0} := by
  have hm : Measurable (fun s : ℝ ↦ s / (s+y)) := by fun_prop
  rw [Measure.map_apply hm (measurableSet_singleton (0 : ℝ))]
  apply measure_congr
  filter_upwards [hs] with s hs₀
  change (s / (s+y) = 0) ↔ s = 0
  simp [(add_pos_of_nonneg_of_pos hs₀ hy).ne']

/-- If every interval above a threshold below `b` has positive Gram mass, the same
holds below the transformed endpoint. This includes endpoints without an atom. -/
theorem ridgeHatLaw_upperEndpoint {ν : Measure ℝ} {b y : ℝ} (hb : 0 ≤ b) (hy : 0 < y)
    (htop : ∀ a < b, 0 < ν (Ioi a)) :
    ∀ a < b / (b+y), 0 < (ν.map (fun s ↦ s / (s+y))) (Ioi a) := by
  intro a ha
  have hm : Measurable (fun s : ℝ ↦ s / (s+y)) := by fun_prop
  have hby := add_pos_of_nonneg_of_pos hb hy
  have ha₁ : 0 < 1-a := sub_pos.mpr (ha.trans ((div_lt_one hby).mpr (lt_add_of_pos_right b hy)))
  let c := a*y / (1-a)
  have hcb : c < b := (div_lt_iff₀ ha₁).mpr (by linarith only [(lt_div_iff₀ hby).mp ha])
  have hcy : -y < c := (lt_div_iff₀ ha₁).mpr (by linarith only [hy])
  rw [Measure.map_apply hm measurableSet_Ioi]
  apply (htop c hcb).trans_le
  apply measure_mono
  intro s hs
  have hcs : c < s := hs
  have hsy : 0 < s+y := by linarith only [hcy, hcs]
  exact (lt_div_iff₀ hsy).mpr (by linarith only [(div_lt_iff₀ ha₁).mp hcs])

end Papers.arxiv_2612_50207
