/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2612_50207.HatLimitCrossing
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Tactic

/-! # Derivatives of the population inverse Stieltjes map before the first pole -/

@[expose] public section
namespace Papers.arxiv_2612_50207
open MeasureTheory Set Filter
open scoped Topology

theorem integral_deriv_on_strip (μ : Measure ℝ) [IsFiniteMeasure μ]
    {H p u : ℝ} (hμ : ∀ᵐ s ∂μ, s ∈ Icc 0 H) (hu : u ∈ Ioo 0 p)
    (F D : ℝ → ℝ → ℝ) (hmF : ∀ v, Measurable (F v)) (hmD : Measurable (D u))
    (hF : ContinuousOn (F u) (Icc 0 H))
    (hD : ∀ v ∈ Ioo 0 p, ∀ s ∈ Icc 0 H, ContinuousAt (Function.uncurry D) (v,s))
    (hd : ∀ v ∈ Ioo 0 p, ∀ s ∈ Icc 0 H, HasDerivAt (fun w ↦ F w s) (D v s) v) :
    Integrable (D u) μ ∧
    HasDerivAt (fun w ↦ ∫ s, F w s ∂μ) (∫ s, D u s ∂μ) u := by
  obtain ⟨a,ha,hau⟩ := exists_between hu.1
  obtain ⟨b,hub,hb⟩ := exists_between hu.2
  have hsub : Icc a b ⊆ Ioo 0 p := fun v hv ↦ ⟨ha.trans_le hv.1,hv.2.trans_lt hb⟩
  have hc : ContinuousOn (Function.uncurry D) (Icc a b ×ˢ Icc 0 H) :=
    fun z hz ↦ (hD z.1 (hsub hz.1) z.2 hz.2).continuousWithinAt
  obtain ⟨M,hM⟩ := (isCompact_Icc.prod isCompact_Icc).bddAbove_image hc.norm
  have hi := hF.integrableOn_compact (μ := μ) isCompact_Icc
  rw [IntegrableOn, Measure.restrict_eq_self_of_ae_mem hμ] at hi
  exact hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := μ) (F := F) (F' := D)
    (bound := fun _ ↦ M) (Icc_mem_nhds hau hub)
    (.of_forall fun v ↦ (hmF v).aestronglyMeasurable) hi hmD.aestronglyMeasurable
    (hμ.mono fun s hs v hv ↦ hM (mem_image_of_mem _ (show (v,s) ∈ Icc a b ×ˢ Icc 0 H
      from ⟨hv,hs⟩))) (integrable_const _) (hμ.mono fun s hs v hv ↦ hd v (hsub hv) s hs)

/-- The derivative of the inverse Stieltjes map vanishes exactly when the population
scalar equation equals the aspect ratio. -/
theorem hatLimitMap_hasDerivAt (μ : Measure ℝ) [IsFiniteMeasure μ] {H t u : ℝ} (γ : ℝ)
    (hμ : ∀ᵐ s ∂μ, s ∈ Icc 0 H) (ht : 0 < t) (hH : t^2 < H)
    (hu : u ∈ Ioo 0 (t/(H-t^2))) :
    HasDerivAt (hatLimitMap μ γ t) ((γ-hatLimitEquation μ t u)/u^2) u := by
  let r := fun s : ℝ ↦ t-s/t
  let F := fun v s : ℝ ↦ r s / (1+v*r s)
  let D := fun v s : ℝ ↦ -((v*r s/(1+v*r s))^2)/v^2
  have hden {v s : ℝ} (hv : v ∈ Ioo 0 (t/(H-t^2))) (hs : s ∈ Icc 0 H) :
      1+v*r s ≠ 0 := (hatDen_pos ht hH hv hs.2).ne'
  have hc : ContinuousOn (F u) (Icc 0 H) := by
    intro s hs
    apply ContinuousAt.continuousWithinAt
    unfold F r
    fun_prop (disch := exact hden hu hs)
  have hD : ∀ v ∈ Ioo 0 (t/(H-t^2)), ∀ s ∈ Icc 0 H,
      ContinuousAt (Function.uncurry D) (v,s) := by
    intro v hv s hs
    unfold D Function.uncurry r
    fun_prop (disch := first | exact hden hv hs | exact pow_ne_zero 2 hv.1.ne')
  have hd (v : ℝ) (hv : v ∈ Ioo 0 (t/(H-t^2))) (s : ℝ) (hs : s ∈ Icc 0 H) :
      HasDerivAt (fun w ↦ F w s) (D v s) v := by
    have h := ((hasDerivAt_id v).mul_const (r s)).const_add 1
    convert (hasDerivAt_const v (r s)).fun_div h (hden hv hs) using 1 <;>
      first | rfl | (simp [D,id]; field_simp [hv.1.ne',hden hv hs])
  have hi := (integral_deriv_on_strip μ hμ hu F D (by intro v; dsimp [F,r]; fun_prop)
    (by dsimp [D,r]; fun_prop) hc hD hd).2
  have hfirst : HasDerivAt (fun v : ℝ ↦ -γ/v) (γ/u^2) u := by
    convert (hasDerivAt_const u (-γ)).fun_div (hasDerivAt_id u) hu.1.ne' using 1 <;> simp [id]
  convert hfirst.add hi using 1 <;> try rfl
  simp only [D, r, hatLimitEquation, integral_div, integral_neg]
  ring

end Papers.arxiv_2612_50207
