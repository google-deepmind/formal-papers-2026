/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2612_50207.OracleGaussianVolume
public import Papers.arxiv_2612_50207.SphericalContrastLaw
public import Papers.arxiv_2612_50207.LeadingRootTrial
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Tactic

/-! # A nonzero sample cross-covariance and a positive leading ridge root -/

@[expose] public section
namespace Papers.arxiv_2612_50207

open Matrix MeasureTheory ProbabilityTheory WithLp
open scoped ENNReal

private theorem leading_pos_of_first_cross {p q : ℕ}
    (S : Matrix (Fin (p+1) ⊕ Fin (q+1)) (Fin (p+1) ⊕ Fin (q+1)) ℝ)
    (hS : S.PosSemidef) (hc : S (Sum.inl 0) (Sum.inr 0) ≠ 0)
    {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    0 < selectedRidgeRoot x y ⟨0,by simp⟩ S := by
  let a : Fin (p+1) → ℝ := Pi.single 0 1
  let b : Fin (q+1) → ℝ := Pi.single 0 1
  have ha : a ≠ 0 := by intro h; simpa [a] using congrFun h 0
  have hb : b ≠ 0 := by intro h; simpa [b] using congrFun h 0
  have hnum : a ⬝ᵥ (S.toBlocks₁₂ *ᵥ b) ≠ 0 := by
    simpa [a,b,dotProduct,mulVec,Pi.single_apply,toBlocks₁₂] using hc
  have h₁ : 0 ≤ a ⬝ᵥ (S.toBlocks₁₁ *ᵥ a) := by
    simpa only [star_trivial] using
      (show S.toBlocks₁₁.PosSemidef from hS.submatrix Sum.inl).dotProduct_mulVec_nonneg a
  have h₂ : 0 ≤ b ⬝ᵥ (S.toBlocks₂₂ *ᵥ b) := by
    simpa only [star_trivial] using
      (show S.toBlocks₂₂.PosSemidef from hS.submatrix Sum.inr).dotProduct_mulVec_nonneg b
  have pa : 0 < ‖toLp 2 a‖ := norm_pos_iff.mpr (by simpa using ha)
  have pb : 0 < ‖toLp 2 b‖ := norm_pos_iff.mpr (by simpa using hb)
  have hd : 2 ≤ Fintype.card (Fin (p+1) ⊕ Fin (q+1)) := by simp; omega
  refine lt_of_lt_of_le (div_pos (abs_pos.mpr hnum) ?_)
    (trialObjective_le_leadingRidgeRoot S hS hd hx hy ha hb)
  exact mul_pos (Real.sqrt_pos.mpr (by positivity)) (Real.sqrt_pos.mpr (by positivity))

private theorem countable_quadratic_roots (b c : ℝ) :
    {r : ℝ | r^2 + b*r + c = 0}.Countable := by
  let P : Polynomial ℝ := Polynomial.X^2 + Polynomial.C b * Polynomial.X + Polynomial.C c
  have hP : P ≠ 0 := by
    intro h
    have hh := congrArg (fun z : Polynomial ℝ ↦ z.coeff 2) h
    simp [P,Polynomial.coeff_X_pow] at hh
  simpa [Polynomial.IsRoot,P] using (Polynomial.finite_setOfPred_isRoot hP).countable

/-- Under every fixed Gaussian orientation, the first cross-scatter entry of the two
views is nonzero almost surely as soon as there is one independent row. -/
theorem sphericalSamplingKernel_ae_first_cross_ne (m p q : ℕ) (ρ : ℝ)
    (hρ : |ρ| < 1) (θ : SphericalParameters p q) :
    ∀ᵐ d ∂sphericalSamplingKernel (m+1) p q ρ θ,
      empiricalGram (fun i ↦ (d i).ofLp) (Sum.inl 0) (Sum.inr 0) ≠ 0 := by
  classical
  let D := SphericalSample (m+1) p q
  let u : D := Pi.single 0 (toLp 2 (fun _ ↦ (1 : ℝ)))
  let T (r : ℝ) (d : D) : D := d + r • u
  let f (d : D) := ∑ i, d i (Sum.inl 0) * d i (Sum.inr 0)
  have hf : Measurable f := by
    dsimp only [f,D]
    fun_prop
  have hT : Measurable (Function.uncurry T) :=
    measurable_snd.add (measurable_fst.smul measurable_const)
  have hmap (r : ℝ) : (volume : Measure D) ≪ volume.map (T r) := by
    rw [(measurePreserving_add_right (volume : Measure D) (r • u)).map_eq]
  have hsec (d : D) : {r : ℝ | f (T r d) = 0}.Countable := by
    let a := d 0 (Sum.inl 0)
    let b := d 0 (Sum.inr 0)
    let c := ∑ i : Fin m, d i.succ (Sum.inl 0) * d i.succ (Sum.inr 0)
    apply (countable_quadratic_roots (a+b) (a*b+c)).mono
    intro r hr
    change r^2+(a+b)*r+(a*b+c)=0
    change f (T r d)=0 at hr
    have hz (j : Fin (p+1) ⊕ Fin (q+1)) : T r d 0 j = d 0 j + r := by
      change d 0 j + r * (u 0).ofLp j = d 0 j + r
      simp [u]
    have hs (i : Fin m) (j : Fin (p+1) ⊕ Fin (q+1)) : T r d i.succ j = d i.succ j := by
      change d i.succ j + r * (u i.succ).ofLp j = d i.succ j
      simp [u]
    rw [show f (T r d) = (a+r)*(b+r)+c by
      simp only [f,Fin.sum_univ_succ,hz,hs,a,b,c]] at hr
    linarith only [show r^2+(a+b)*r+(a*b+c) = (a+r)*(b+r)+c by ring,hr]
  have hnull := volume_null_of_countable_sections T {d | f d = 0} hT
    (measurableSet_eq_fun hf measurable_const) hmap hsec
  have hzero := sphericalSamplingKernel_ac_volume (m+1) p q ρ hρ θ hnull
  have hne : ∀ᵐ d ∂sphericalSamplingKernel (m+1) p q ρ θ, f d ≠ 0 := by
    exact ae_iff.mpr (by simpa only [not_not] using hzero)
  filter_upwards [hne] with d hd
  change ((m+1 : ℕ) : ℝ)⁻¹ * f d ≠ 0
  exact mul_ne_zero (by positivity) hd

/-- With either convention and at least two rows, the leading root is positive almost
surely for every fixed population orientation and all positive ridge penalties. -/
theorem sphericalSamplingKernel_ae_leadingRidgeRoot_pos (n p q : ℕ) (ρ : ℝ)
    (hρ : |ρ| < 1) (hn : 2 ≤ n) (θ : SphericalParameters p q) (c : Bool) :
    ∀ᵐ d ∂sphericalSamplingKernel n p q ρ θ, ∀ (x y : ℝ), 0 < x → 0 < y →
      0 < selectedRidgeRoot x y ⟨0,by simp⟩
        (empiricalGram (fun i ↦ (sphericalAnalysisSample c d i).ofLp)) := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  have hm : 0 < m := by omega
  have hcross : ∀ᵐ d ∂sphericalSamplingKernel (m+1) p q ρ θ,
      empiricalGram (fun i ↦ (sphericalAnalysisSample c d i).ofLp) (Sum.inl 0) (Sum.inr 0) ≠ 0 := by
    cases c with
    | false => simpa only [sphericalAnalysisSample_false] using
        sphericalSamplingKernel_ae_first_cross_ne m p q ρ hρ θ
    | true =>
      obtain ⟨O,hO⟩ := exists_centeringContrast m
      obtain ⟨l,hl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
      have hz : ∀ᵐ z ∂sphericalSamplingKernel m p q ρ θ,
          empiricalGram (fun i ↦ (z i).ofLp) (Sum.inl 0) (Sum.inr 0) ≠ 0 := by
        subst m
        exact sphericalSamplingKernel_ae_first_cross_ne l p q ρ hρ θ
      filter_upwards [(hO.spherical_sampling_contrasts hρ.le θ).quasiMeasurePreserving.ae hz] with d hd
      let Z := Matrix.of fun i j ↦ d i j
      change empiricalGram (sampleCenter (m+1) * Z) (Sum.inl 0) (Sum.inr 0) ≠ 0
      rw [hO.empiricalGram_eq hm]
      change (m : ℝ)/((m+1 : ℕ) : ℝ) * empiricalGram (Oᵀ * Z) (Sum.inl 0) (Sum.inr 0) ≠ 0
      exact mul_ne_zero (by positivity) hd
  filter_upwards [hcross] with d hd
  exact fun _ _ hx hy ↦ leading_pos_of_first_cross _ (empiricalGram_posSemidef _) hd hx hy

end Papers.arxiv_2612_50207
