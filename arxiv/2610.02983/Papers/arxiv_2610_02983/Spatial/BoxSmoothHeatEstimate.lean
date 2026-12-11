module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qi Lü and Yu Wang, "From Continuous to
   Fully Discrete Carleman Estimates: A Transfer Principle for Parabolic Schemes",
   arXiv:2610.02983v2, https://arxiv.org/abs/2610.02983v2. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

/-
Copyright (c) 2026 Yu Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yu Wang
-/

public import Papers.arxiv_2610_02983.Spatial.BoxGaussianHeatObservation
public import Papers.arxiv_2610_02983.Weights.InteriorHeatGradientReturn

/-! A complete smooth periodic box estimate for the original state u and its actual
spatial gradient. This does not yet assert the paper's C²-weight / weak-state extension. -/
public noncomputable section

open Set
open scoped ContDiff
namespace Papers.arxiv_2610_02983
variable {d : ℕ}

private theorem absorb_heat_terms {A₁ A₀ H K E V R O U : ℝ}
    (hA₁ : 0 < A₁) (hA₀ : 0 < A₀) (hH : 0 < H) (hK : 0 ≤ K)
    (hE : 0 ≤ E) (hV : 0 ≤ V) (hR : 0 ≤ R) (hO : 0 ≤ O)
    (hreturn : U ≤ H * (E + V)) (hobs : A₁ * E + A₀ * V ≤ (1 / 4 : ℝ) * R + K * O) :
    U ≤ H * (1 / A₁ + 1 / A₀) * (1 + K) * (R + O) := by
  let D := 1 / A₁ + 1 / A₀
  have hD : 0 < D := by dsimp only [D]; positivity
  have h₁ : 1 ≤ D * A₁ := by dsimp only [D]; field_simp; nlinarith
  have h₀ : 1 ≤ D * A₀ := by dsimp only [D]; field_simp; nlinarith
  have hn : E + V ≤ D * (A₁ * E + A₀ * V) := by
    nlinarith [mul_le_mul_of_nonneg_right h₁ hE, mul_le_mul_of_nonneg_right h₀ hV]
  have hbound := mul_le_mul_of_nonneg_left hobs (show 0 ≤ H * D by positivity)
  have hnorm := mul_le_mul_of_nonneg_left hn hH.le
  have hsurplus : 0 ≤ H * D * ((K + 3 / 4) * R + O) := by positivity
  -- D is the common factor used to absorb the two weighted energies.
  change U ≤ H * D * (1 + K) * (R + O)
  nlinarith

private theorem heat_integrals_nonneg (a b : Fin d → ℝ) (T : ℝ) (q : ℝ → ℝ)
    (hq0 : ∀ t ∈ Icc 0 T, 0 ≤ q t) (z residual : (ℝ × SpatialCoordinates d) → ℝ)
    (W : Set (SpatialCoordinates d)) :
    let E := fun tx : ℝ × SpatialCoordinates d =>
      q tx.fst * directionalEnergy spaceTimeSpatialDirection z tx
    let V := fun tx : ℝ × SpatialCoordinates d => (q tx.fst) ^ 3 * (z tx) ^ 2
    0 ≤ boxTimeIntegral a b T E ∧ 0 ≤ boxTimeIntegral a b T V ∧
      0 ≤ boxTimeIntegral a b T (fun tx => (residual tx) ^ 2) ∧
      0 ≤ boxTimeIntegral a b T ((Prod.snd ⁻¹' W).indicator V) := by
  dsimp only
  refine ⟨boxTimeIntegral_nonneg_on a b T (fun t ht x _ =>
    mul_nonneg (hq0 t ht) (directionalEnergy_nonneg _ _ _)), ?_,
    boxTimeIntegral_nonneg_on a b T (fun _ _ _ _ => sq_nonneg _), ?_⟩
  · exact boxTimeIntegral_nonneg_on a b T (fun t ht x _ =>
      mul_nonneg (pow_nonneg (hq0 t ht) _) (sq_nonneg _))
  · apply boxTimeIntegral_nonneg_on a b T
    intro t ht x _
    by_cases hx : x ∈ W
    · rw [Set.indicator_of_mem (show (t, x) ∈ Prod.snd ⁻¹' W from hx)]
      exact mul_nonneg (pow_nonneg (hq0 t ht) _) (sq_nonneg _)
    · rw [Set.indicator_of_notMem (show (t, x) ∉ Prod.snd ⁻¹' W from hx)]

theorem box_smooth_gaussian_heat_estimate (a b : Fin (d + 1) → ℝ) (hpos : ∀ i, a i < b i)
    {W : Set (SpatialCoordinates (d + 1))} (hW : IsOpen W) (hne : W.Nonempty)
    (hWS : W ⊆ openCoordinateBox a b) :
    ∃ (c : SpatialCoordinates (d+1)) (l β qc C : ℝ), c ∈ W ∧ 1 ≤ l ∧
      0 < β ∧ β ≤ 1 ∧ 1 ≤ qc ∧ 0 < C ∧
      (∀ x, -2 < interiorCarlemanProfile c l x ∧ interiorCarlemanProfile c l x ≤ -1) ∧
      ∀ T : ℝ, 0 ≤ T → ∀ q : ℝ → ℝ, ContDiff ℝ ∞ q → Function.Periodic q T →
      (∀ t ∈ Icc 0 T, qc ≤ q t) →
      (∀ t ∈ Icc 0 T, |deriv q t| ≤ β*(q t)^2) →
      (∀ t ∈ Icc 0 T, |deriv (deriv q) t| ≤ β^2*(q t)^3) →
      ∀ u : (ℝ × SpatialCoordinates (d+1)) → ℝ, ContDiff ℝ ∞ u → Function.Periodic u (T,0) →
      (∀ t : ℝ, ∀ x ∈ frontier (openCoordinateBox a b), u (t,x)=0) →
      let L := interiorGaussianHeatPhase c l q
      boxTimeIntegral a b T (fun tx => (q tx.1)^3*(Real.exp (L tx))^2*(u tx)^2)+
      boxTimeIntegral a b T (fun tx =>
        q tx.1*(Real.exp (L tx))^2*‖gradient (fun y => u (tx.1,y)) tx.2‖^2) ≤
      C*(boxTimeIntegral a b T (fun tx => (Real.exp (L tx)*spaceTimeHeat u tx)^2)+
        boxTimeIntegral a b T ((Prod.snd ⁻¹' W).indicator
          (fun tx => (q tx.1)^3*(Real.exp (L tx))^2*(u tx)^2))) := by
  classical
  obtain ⟨c,l,β,qc,A₁,A₀,K,hc,hl,hβ,hβ1,hqc,hA₁,hA₀,hK,hobs⟩ :=
    box_smooth_gaussian_heat_observation a b hpos hW hne hWS
  obtain ⟨H,hH,hreturn⟩ := interiorGaussianHeat_return_bound (openCoordinateBox_isBounded a b) c l
  let D := 1/A₁+1/A₀
  have hD : 0 < D := by dsimp only [D]; positivity
  refine ⟨c,l,β,qc,H*D*(1+K),hc,hl,hβ,hβ1,hqc,by positivity,
    interiorCarlemanProfile_bounds c (by linarith),?_⟩
  intro T hT q hq hqp hqmin hq' hq'' u hu hup hub
  dsimp only
  simp_rw [← spaceTime_directionalEnergy_gradient hu]
  let L := interiorGaussianHeatPhase c l q
  let z := fun tx => Real.exp (L tx)*u tx
  let E := fun tx => q tx.1*directionalEnergy spaceTimeSpatialDirection z tx
  let V := fun tx => (q tx.1)^3*(z tx)^2
  let R := fun tx => (Real.exp (L tx)*spaceTimeHeat u tx)^2
  let O := (Prod.snd ⁻¹' W).indicator V
  let U₀ := fun tx => (q tx.1)^3*(Real.exp (L tx))^2*(u tx)^2
  let U₁ := fun tx => q tx.1*(Real.exp (L tx))^2*directionalEnergy spaceTimeSpatialDirection u tx
  have hL := interiorGaussianHeatPhase_contDiff c l hq
  have hz : ContDiff ℝ ∞ z := hL.exp.mul hu
  have hqc' := hq.continuous
  have hzc := hz.continuous
  have hLc := hL.continuous
  have huc := hu.continuous
  have hzu := (directionalEnergy_contDiff spaceTimeSpatialDirection hz).continuous
  have huu := (directionalEnergy_contDiff spaceTimeSpatialDirection hu).continuous
  have hE : Continuous E := by fun_prop
  have hV : Continuous V := by fun_prop
  have hU₀ : Continuous U₀ := by fun_prop
  have hU₁ : Continuous U₁ := by fun_prop
  have hq0 : ∀ t ∈ Icc 0 T, 0 ≤ q t := fun t ht => (by linarith : (0:ℝ) ≤ qc).trans (hqmin t ht)
  obtain ⟨hEn, hVn, hRn, hOn⟩ := heat_integrals_nonneg a b T q hq0 z
    (fun tx => Real.exp (L tx) * spaceTimeHeat u tx) W
  have hint : boxTimeIntegral a b T (fun tx => U₀ tx+U₁ tx) ≤
      boxTimeIntegral a b T (fun tx => H*(E tx+V tx)) := by
    apply boxTimeIntegral_mono_on a b T (f := fun tx => U₀ tx+U₁ tx)
      (g := fun tx => H*(E tx+V tx)) (hU₀.add hU₁) (continuous_const.mul (hE.add hV))
    intro t ht x hx
    exact hreturn q hq u hu t (hq0 t ht) x hx
  rw [boxTimeIntegral_add a b T hU₀ hU₁,boxTimeIntegral_const_mul,
    boxTimeIntegral_add a b T hE hV] at hint
  have ho := hobs T hT q hq hqp hqmin hq' hq'' u hu hup hub
  -- E, V, R and O abbreviate the four integrands of the observation estimate.
  change A₁*boxTimeIntegral a b T E+A₀*boxTimeIntegral a b T V ≤
    (1/4:ℝ)*boxTimeIntegral a b T R+K*boxTimeIntegral a b T O at ho
  have hVU : V=U₀ := by
    funext tx
    dsimp only [V,U₀,z]
    ring
  -- U₀ and U₁ are the value and gradient terms in the requested estimate.
  change boxTimeIntegral a b T U₀+boxTimeIntegral a b T U₁ ≤
    H*D*(1+K)*(boxTimeIntegral a b T R+boxTimeIntegral a b T ((Prod.snd ⁻¹' W).indicator U₀))
  rw [← hVU]
  -- O is the restriction of the conjugated value energy V to the observation set.
  change boxTimeIntegral a b T V+boxTimeIntegral a b T U₁ ≤
    H*D*(1+K)*(boxTimeIntegral a b T R+boxTimeIntegral a b T O)
  rw [← hVU] at hint
  exact absorb_heat_terms hA₁ hA₀ hH hK.le hEn hVn hRn hOn hint ho

end Papers.arxiv_2610_02983
