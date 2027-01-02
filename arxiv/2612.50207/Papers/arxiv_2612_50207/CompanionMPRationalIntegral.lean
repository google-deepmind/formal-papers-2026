/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Tactic

/-! # The rational integral in the companion Marchenko–Pastur transform -/

@[expose] public section
namespace Papers.arxiv_2612_50207
open Set Filter MeasureTheory Real
open scoped Topology

private noncomputable def mpRat (q : ℝ) := q/(1+q^2)

private theorem mpRat_derivative (q : ℝ) :
    HasDerivAt mpRat ((1-q^2)/(1+q^2)^2) q := by
  have h := (hasDerivAt_id q).fun_div (((hasDerivAt_id q).pow 2).const_add 1)
    (by positivity : 1 + (id q)^2 ≠ 0)
  convert h using 1 <;> try rfl
  simp only [Pi.pow_apply, id, Nat.cast_ofNat, Nat.reduceSub, pow_one]
  ring

private theorem mpRat_limit : Tendsto mpRat atTop (𝓝 0) := by
  have hi := tendsto_inv_atTop_zero (𝕜 := ℝ)
  have h := hi.div (tendsto_const_nhds (x := (1:ℝ)) |>.add (hi.pow 2)) (by norm_num)
  have hh : Tendsto (fun q : ℝ ↦ q⁻¹/(1+(q⁻¹)^2)) atTop (𝓝 0) := by
    change Tendsto (fun q : ℝ ↦ q⁻¹/(1+(q⁻¹)^2)) atTop (𝓝 (0/(1+0^2))) at h
    simpa only [zero_div] using h
  apply hh.congr'
  filter_upwards [Ioi_mem_atTop (0:ℝ)] with q hq
  dsimp [mpRat]
  first | (field_simp [hq.ne']; done) | (field_simp [hq.ne']; ring)

private theorem mpRat_primitive {A B : ℝ} (hA : 0 ≤ A) (hB : 0 < B) :
    ∃ F : ℝ → ℝ, F 0 = 0 ∧ ContinuousAt F 0 ∧
      (∀ q > 0, HasDerivAt F (q^2 / ((1+q^2)^2*(A^2+B^2*q^2))) q) ∧
      Tendsto F atTop (𝓝 (π/(4*(A+B)^2))) := by
  have hat := tendsto_nhds_of_tendsto_nhdsWithin tendsto_arctan_atTop
  rcases hA.eq_or_lt with hAz | hA
  · subst A
    let F (q : ℝ) := (arctan q+mpRat q)/(2*B^2)
    refine ⟨F,by simp [F,mpRat], ?_, ?_, ?_⟩
    · exact (((hasDerivAt_arctan 0).add (mpRat_derivative 0)).div_const _).continuousAt
    · intro q hq
      convert (((hasDerivAt_arctan q).add (mpRat_derivative q)).div_const (2*B^2)) using 1
      first | (field_simp [hB.ne',hq.ne']; done) | (field_simp [hB.ne',hq.ne']; ring)
    · convert (hat.add mpRat_limit).div_const (2*B^2) using 1
      simp
      ring
  by_cases hAB : A = B
  · subst A
    let F (q : ℝ) := (arctan q+mpRat q-2*(mpRat q/(1+q^2)))/(8*B^2)
    have hdiv (q : ℝ) := (mpRat_derivative q).fun_div (((hasDerivAt_id q).pow 2).const_add 1)
      (by positivity : 1 + (id q)^2 ≠ 0)
    refine ⟨F,by simp [F,mpRat], ?_, ?_, ?_⟩
    · exact ((((hasDerivAt_arctan 0).add (mpRat_derivative 0)).sub
        ((hdiv 0).const_mul 2)).div_const _).continuousAt
    · intro q _
      convert ((((hasDerivAt_arctan q).add (mpRat_derivative q)).sub
        ((hdiv q).const_mul 2)).div_const (8*B^2)) using 1 <;> try rfl
      dsimp only [mpRat,Pi.pow_apply,id]
      first | (field_simp [hB.ne']; done) | (field_simp [hB.ne']; ring)
    · have hinv : Tendsto (fun q : ℝ ↦ (1+q^2)⁻¹) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_left _ _
          (tendsto_pow_atTop (by decide : 2 ≠ 0)))
      have hr : Tendsto (fun q : ℝ ↦ mpRat q/(1+q^2)) atTop (𝓝 (0*0)) := by
        simpa only [div_eq_mul_inv] using mpRat_limit.mul hinv
      convert ((hat.add mpRat_limit).sub (hr.const_mul 2)).div_const (8*B^2) using 1
      congr 1
      first | (field_simp [hB.ne']; done) | (field_simp [hB.ne']; ring)
  · let U := A^2/(A^2-B^2)^2
    let V := -1/(A^2-B^2)
    let Z := -A*B/(A^2-B^2)^2
    let F (q : ℝ) := U*arctan q + V*((arctan q+mpRat q)/2) + Z*arctan (B/A*q)
    have harg (q : ℝ) := ((hasDerivAt_arctan (B/A*q)).comp q ((hasDerivAt_id q).const_mul (B/A)))
    have hD : A^2-B^2 ≠ 0 := by
      rw [sq_sub_sq]
      exact mul_ne_zero (by positivity) (sub_ne_zero.mpr hAB)
    refine ⟨F,by simp [F,mpRat], ?_, ?_, ?_⟩
    · exact ((((hasDerivAt_arctan 0).const_mul U).add
        ((((hasDerivAt_arctan 0).add (mpRat_derivative 0)).div_const 2).const_mul V)).add
        ((harg 0).const_mul Z)).continuousAt
    · intro q _
      convert ((((hasDerivAt_arctan q).const_mul U).add
        ((((hasDerivAt_arctan q).add (mpRat_derivative q)).div_const 2).const_mul V)).add
        ((harg q).const_mul Z)) using 1 <;> try rfl
      dsimp only [U,V,Z,id]
      have hpos : A^2+B^2*q^2 ≠ 0 := by positivity
      first | (field_simp [hD,hA.ne',hpos]; done) | (field_simp [hD,hA.ne',hpos]; ring)
    · have hscaled := hat.comp ((tendsto_const_mul_atTop_of_pos (div_pos hB hA)).mpr (tendsto_id (α := ℝ)))
      convert (((hat.const_mul U).add (((hat.add mpRat_limit).div_const 2).const_mul V)).add
        (hscaled.const_mul Z)) using 1 <;> try rfl
      congr 1
      dsimp only [U,V,Z]
      first | (field_simp [hD,show A+B ≠ 0 by positivity]; done) | (field_simp [hD,show A+B ≠ 0 by positivity]; ring)

/-- The change of variables from the Marchenko–Pastur support to the positive half-line
gives this integral. The case `A = 0` includes the hard edge at aspect ratio one. -/
theorem companionMP_rational_integral {A B : ℝ} (hA : 0 ≤ A) (hB : 0 < B) :
    IntegrableOn (fun q : ℝ ↦ q^2/((1+q^2)^2*(A^2+B^2*q^2))) (Ioi 0) ∧
    (∫ q in Ioi (0:ℝ), q^2/((1+q^2)^2*(A^2+B^2*q^2))) = π/(4*(A+B)^2) := by
  obtain ⟨F,h₀,hc,hd,hl⟩ := mpRat_primitive hA hB
  have hn (q : ℝ) (_ : q ∈ Ioi (0:ℝ)) : 0 ≤ q^2/((1+q^2)^2*(A^2+B^2*q^2)) := by positivity
  exact ⟨integrableOn_Ioi_deriv_of_nonneg hc.continuousWithinAt hd hn hl,
    by simpa only [h₀,sub_zero] using
      integral_Ioi_of_hasDerivAt_of_nonneg hc.continuousWithinAt hd hn hl⟩

end Papers.arxiv_2612_50207
