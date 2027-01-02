/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2612_50207.ConditionalEdgeTransformRegularity
public import Papers.arxiv_2612_50207.FiniteEdgeStieltjesBound
import Mathlib.Tactic

/-! # The conditional Stieltjes transform at the empirical Schur center -/

@[expose] public section
namespace Papers.arxiv_2612_50207

open Filter MeasureTheory Matrix Set
open scoped Topology BoundedContinuousFunction

/-- The deterministic comparison transform of the shifted Schur matrix at its empirical
center. The observed second view `Y` already includes the chosen centering projection.
Sample centering also removes the constant direction from the signed covariance weights. -/
noncomputable def ridgeHatConditionalStieltjes {n q : ℕ} (p : ℕ) (hn : 0 < n)
    (x y : ℝ) (hy : 0 < y) (c : Bool) (Y : Matrix (Fin n) (Fin q) ℝ) (z : ℂ) : ℂ :=
  let h := ridgeHatSpectrum hn y hy Y
  let e := finiteConditionalEdge p x h
  let k := effectiveSchurHat c h (schurZeroMode hn h) e
  finiteSignedStieltjes ((p : ℝ) / n) (finiteSchurWeights k e) (z - (e*x : ℝ))

/-- A fixed bound and a fixed range of widths work simultaneously for the two centering
conventions on an event of probability tending to one. The comparison trace is
normalized by the first-view dimension, and both fits use the original sample divisor. -/
theorem ridgeHatConditionalEdge_stieltjes_sqrt {N p q : ℕ → ℕ} (hn : ∀ n, 0 < N n)
    (hN : Tendsto N atTop atTop) (hp : ∀ n, 0 < p n)
    (PY : ∀ n, Measure (Matrix (Fin (N n)) (Fin (q n)) ℝ))
    (x y : ℕ → ℝ) (hx : ∀ n, 0 < x n) (hy : ∀ n, 0 < y n) {g k x₀ y₀ : ℝ}
    (hg : 0 < g) (hk : 0 < k) (hx₀ : 0 < x₀) (hy₀ : 0 < y₀)
    (hratio : Tendsto (fun n ↦ (p n : ℝ) / N n) atTop (𝓝 g))
    (hxlim : Tendsto x atTop (𝓝 x₀)) (hylim : Tendsto y atTop (𝓝 y₀)) :
    let Y := fun (c : Bool) n (D : Matrix (Fin (N n)) (Fin (q n)) ℝ) ↦
      schurObservationProjection (N n) c * D
    (∀ c, TendsToZeroInProbability PY (fun n D ↦
      (⨆ j, rowGramSpectrum (N n) (Y c n D) j) - (1 + Real.sqrt k)^2)) →
    (∀ c (f : ℝ →ᵇ ℝ), TendsToZeroInProbability PY (fun n D ↦
      (N n : ℝ)⁻¹ * ∑ j, f (rowGramSpectrum (N n) (Y c n D) j) -
        ∫ s, f s ∂(companionMarchenkoPastur k))) →
    ∃ A > (0 : ℝ), ∃ R₀ > (0 : ℝ), Tendsto (fun n ↦ PY n {D | ¬ ∀ (c : Bool) (R : ℝ),
      (N n : ℝ)⁻¹ ≤ R → R ≤ R₀ →
      (ridgeHatConditionalStieltjes (p n) (hn n) (x n) (y n) (hy n) c (Y c n D)
        ((R : ℂ)*Complex.I)).im ≤ A*Real.sqrt R}) atTop (𝓝 0) := by
  intro Y hmax hweak
  let Ω n := Matrix (Fin (N n)) (Fin (q n)) ℝ
  let Good (c : Bool) (A R₀ : ℝ) n (D : Ω n) := ∀ R : ℝ, (N n : ℝ)⁻¹ ≤ R →
    R ≤ R₀ → (ridgeHatConditionalStieltjes (p n) (hn n) (x n) (y n) (hy n) c
      (Y c n D) ((R : ℂ)*Complex.I)).im ≤ A*Real.sqrt R
  have one (c : Bool) : ∃ A > (0 : ℝ), ∃ R₀ > (0 : ℝ),
      Tendsto (fun n ↦ PY n {D | ¬ Good c A R₀ n D}) atTop (𝓝 0) := by
    obtain ⟨b,hb,B,hB,K,hK,hreg⟩ := ridgeHatConditionalEdge_transform_regularity hn hN hp PY
      x y hx hy hg hk hx₀ hy₀ hratio hxlim hylim c hmax hweak
    obtain ⟨A,hA,R₀,hR₀,hbound⟩ := finiteStieltjes_regularEdge_sqrt (half_pos hg) hb hB
      hK.le (show 0 < 1+K by linarith)
    refine ⟨A,hA,R₀,hR₀,?_⟩
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hreg
      (.of_forall fun _ ↦ zero_le) ?_
    filter_upwards [hratio.eventually_const_lt (half_lt_self hg)] with n hratio'
    apply measure_mono
    intro D hbad hregD
    apply hbad
    let h := ridgeHatSpectrum (hn n) (y n) (hy n) (Y c n D)
    let e := finiteConditionalEdge (p n) (x n) h
    let k' := effectiveSchurHat c h (schurZeroMode (hn n) h) e
    let r := finiteSchurWeights k' e
    let u := finiteSchurCriticalPoint (p n) k' e
    let γ := (p n : ℝ) / N n
    let L := finiteShiftedEdge (p n) (x n) k' e
    obtain ⟨he,hu,hw,heq,hcurv,hL,_⟩ := hregD
    intro R hR hr
    have hRp : 0 < R := (inv_pos.mpr (Nat.cast_pos.mpr (hn n))).trans_le hR
    let v := (R : ℂ)*Complex.I - (e*x n : ℝ)
    have hv : 0 < v.im := by simpa [v] using hRp
    have hL' : |L| ≤ K*R := by
      rw [abs_of_nonpos hL.2]
      calc -L ≤ e/(N n : ℝ) := by linarith only [hL.1]
           _ = e*(N n : ℝ)⁻¹ := div_eq_mul_inv ..
           _ ≤ K*R := mul_le_mul he.2 hR (inv_nonneg.mpr (Nat.cast_nonneg _)) hK.le
    have hid : v - (finiteEdgeMap γ r u : ℂ) = (R : ℂ)*Complex.I - (L : ℂ) := by
      simp only [v, L, finiteShiftedEdge, γ, r, u, Complex.ofReal_add]
      ring
    have hdist : ‖v - (finiteEdgeMap γ r u : ℂ)‖ ≤ (1+K)*R := by
      rw [hid]
      calc ‖(R : ℂ)*Complex.I - (L : ℂ)‖ ≤ ‖(R : ℂ)*Complex.I‖ + ‖(L : ℂ)‖ := norm_sub_le ..
           _ = R + |L| := by simp [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hRp]
           _ ≤ (1+K)*R := by linarith only [hL']
    exact hbound r v hratio'.le hu.1 hu.2 hw heq hcurv.1 hv hRp hr hdist
  obtain ⟨A,hA,r₀,hr₀,h₀⟩ := one false
  obtain ⟨B,hB,r₁,hr₁,h₁⟩ := one true
  refine ⟨max A B,hA.trans_le (le_max_left ..),min r₀ r₁,lt_min hr₀ hr₁,?_⟩
  have hsum := h₀.add h₁
  rw [zero_add] at hsum
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum (fun _ ↦ zero_le)
  intro n
  apply (measure_mono ?_).trans (measure_union_le _ _)
  intro D hbad
  by_cases ha : Good false A r₀ n D
  · right
    intro hb
    apply hbad
    intro c R hR hr
    cases c with
    | false =>
      exact (ha R hR (hr.trans (min_le_left ..))).trans
        (mul_le_mul_of_nonneg_right (le_max_left ..) (Real.sqrt_nonneg _))
    | true =>
      exact (hb R hR (hr.trans (min_le_right ..))).trans
        (mul_le_mul_of_nonneg_right (le_max_right ..) (Real.sqrt_nonneg _))
  · exact Or.inl ha

end Papers.arxiv_2612_50207
