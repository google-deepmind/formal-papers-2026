/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
Hien Dang, Pratik Patil, and Alessandro Rinaldo, High-Dimensional Prediction with Covariate
Measurement Error: Minimax Rates and Spectral Instance Optimality (2026).
https://arxiv.org/abs/2612.42617v1 (CC BY 4.0, https://creativecommons.org/licenses/by/4.0/).
Adapted from the authors' Lean companion at https://pratikpatil.io/lean/measurement-error/.
-/

public import Papers.arxiv_2612_42617.GaussianNet
import Mathlib.Analysis.Complex.ExponentialBounds

/-! # Simultaneous Gaussian sample covariance estimates on coordinate blocks -/

@[expose] public section

open MeasureTheory ProbabilityTheory Matrix Set
open scoped Matrix.Norms.L2Operator MatrixOrder RealInnerProductSpace ENNReal

namespace Papers.arxiv_2612_42617

variable {n p k : ℕ}

private def coordSpace (J : Finset (Fin p)) : Submodule ℝ (Feature p) where
  carrier := {x | ∀ l, l ∉ J → x l = 0}
  zero_mem' := by simp
  add_mem' := by intro x y hx hy l hl; simp [hx l hl, hy l hl]
  smul_mem' := by
    intro r x hx l hl; simp [hx l hl]
private theorem coordSpace_dim (J : Finset (Fin p)) :
    Module.finrank ℝ (coordSpace J) ≤ J.card := by
  let L : coordSpace J →ₗ[ℝ] (J → ℝ) :=
    { toFun := fun x i => x.val i
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  have hinj : Function.Injective L := by
    intro x y h
    apply Subtype.ext
    ext l
    by_cases hl : l ∈ J
    · exact congrFun h ⟨l,hl⟩
    · exact (x.property l hl).trans (y.property l hl).symm
  simpa only [Module.finrank_pi, Fintype.card_coe] using
    LinearMap.finrank_le_finrank_of_injective hinj

private noncomputable def coordEmbed (J : Finset (Fin p)) :
    Feature (Module.finrank ℝ (coordSpace J)) →L[ℝ] Feature p :=
  (coordSpace J).subtypeL.comp
    (stdOrthonormalBasis ℝ (coordSpace J)).repr.symm.toLinearIsometry.toContinuousLinearMap

private theorem coordEmbed_norm (J : Finset (Fin p)) (v : Feature _) : ‖coordEmbed J v‖ = ‖v‖ :=
  (stdOrthonormalBasis ℝ (coordSpace J)).repr.symm.norm_map v

private noncomputable def coordCompress (J : Finset (Fin p)) (E : Covariance p) :
    Covariance (Module.finrank ℝ (coordSpace J)) :=
  (toEuclideanCLM (𝕜 := ℝ) (n := Fin (Module.finrank ℝ (coordSpace J)))).symm
    ((coordEmbed J).adjoint.comp ((toEuclideanCLM (𝕜 := ℝ) (n := Fin p) E).comp (coordEmbed J)))

private theorem coordCompress_form (J : Finset (Fin p)) (E : Covariance p) (x y : Feature _) :
    x.ofLp ⬝ᵥ ((coordCompress J E) *ᵥ y.ofLp) =
      (coordEmbed J x).ofLp ⬝ᵥ (E *ᵥ (coordEmbed J y).ofLp) := by
  simp only [← inner_toEuclideanCLM, coordCompress, StarAlgEquiv.apply_symm_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_right]

private theorem coordCompress_hermitian (J : Finset (Fin p)) {E :
    Covariance p} (hE : E.IsHermitian) :
    (coordCompress J E).IsHermitian := by
  let f := toEuclideanCLM (𝕜 := ℝ) (n := Fin (Module.finrank ℝ (coordSpace J)))
  let T := toEuclideanCLM (𝕜 := ℝ) (n := Fin p) E
  let U := coordEmbed J
  have hT : T.adjoint = T := by
    change star (toEuclideanCLM (𝕜 := ℝ) (n := Fin p) E) = _
    rw [← map_star, hE.star_eq]
  have h : star (U.adjoint.comp (T.comp U)) = U.adjoint.comp (T.comp U) := by
    change ContinuousLinearMap.adjoint _ = _
    simp only [ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_adjoint, hT]
    rfl
  change star (f.symm (U.adjoint.comp (T.comp U))) = _
  exact (f.symm.map_star' _).symm.trans (congrArg f.symm h)

private theorem coordCompress_bilinear (J : Finset (Fin p)) (E : Covariance p) (x y : Feature p)
    (hx : ∀ l, l ∉ J → x l = 0) (hy : ∀ l, l ∉ J → y l = 0) :
    |x.ofLp ⬝ᵥ (E *ᵥ y.ofLp)| ≤ ‖coordCompress J E‖ * ‖x‖ * ‖y‖ := by
  let e := (stdOrthonormalBasis ℝ (coordSpace J)).repr
  let a := e ⟨x,hx⟩
  let b := e ⟨y,hy⟩
  have hx' : coordEmbed J a = x := by
    change ((e.symm (e ⟨x,hx⟩) : coordSpace J) : Feature p) = x
    simp
  have hy' : coordEmbed J b = y := by
    change ((e.symm (e ⟨y,hy⟩) : coordSpace J) : Feature p) = y
    simp
  have ha : ‖a‖ = ‖x‖ := e.norm_map _
  have hb : ‖b‖ = ‖y‖ := e.norm_map _
  rw [← hx', ← hy', ← coordCompress_form, ← inner_toEuclideanCLM, hx', hy']
  calc _ ≤ ‖a‖ * ‖toEuclideanCLM (𝕜 := ℝ) (n := Fin (Module.finrank ℝ (coordSpace J)))
         (coordCompress J E) b‖ := abs_real_inner_le_norm ..
       _ ≤ ‖a‖ * (‖toEuclideanCLM (𝕜 := ℝ) (n := Fin (Module.finrank ℝ (coordSpace J)))
         (coordCompress J E)‖ * ‖b‖) := by gcongr; exact ContinuousLinearMap.le_opNorm _ _
       _ = _ := by
         rw [l2_opNorm_toEuclideanCLM, ha, hb]; ring
private theorem quadraticLoss_one (v : Feature p) : quadraticLoss 1 v = ‖v‖ ^ 2 := by
  rw [quadraticLoss, ← inner_toEuclideanCLM, map_one]
  exact real_inner_self_eq_norm_sq v

/-- A coordinate compression has the tail rate of its own dimension. -/
private theorem gaussianRows_compressed_covariance_tail (hn : 0 < n) (J : Finset (Fin p))
    {u : ℝ} (hu : 1 ≤ u) :
    let z := (u + J.card * Real.log 9) / n
    gaussianRows n (1 : Covariance p) {X | 24 * max (Real.sqrt z) z <
      ‖coordCompress J (sampleCovariance X - 1)‖} ≤ ENNReal.ofReal (Real.exp (-u)) := by
  classical
  let m := Module.finrank ℝ (coordSpace J)
  let w := u + J.card * Real.log 9
  let z := w / n
  let a := 12 * max (Real.sqrt z) z
  have hw : 1 ≤ w := hu.trans (le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _)
    (Real.log_nonneg (by norm_num))))
  have ha : 0 ≤ a := by dsimp [a]; positivity
  obtain ⟨N,hcard,hN,hcover⟩ := exists_quarter_net m
  let bad (v : Feature m) := {X : Design n p | quadraticLoss 1 (coordEmbed J v) * a <
    |quadraticLoss (sampleCovariance X - 1) (coordEmbed J v)|}
  have hs : {X : Design n p | 24 * max (Real.sqrt z) z <
    ‖coordCompress J (sampleCovariance X - 1)‖} ⊆
      ⋃ v ∈ N, bad v := by
    intro X hX
    by_contra hno
    have hnet (v : Feature m) (hv : v ∈ N) :
        |quadraticLoss (coordCompress J (sampleCovariance X - 1)) v| ≤ a := by
      have hnot : X ∉ bad v := fun h => hno (mem_iUnion.2 ⟨v,mem_iUnion.2 ⟨hv,h⟩⟩)
      have he : |quadraticLoss (sampleCovariance X - 1) (coordEmbed J v)| ≤
        quadraticLoss 1 (coordEmbed J v) * a := le_of_not_gt hnot
      unfold quadraticLoss at he ⊢
      rw [coordCompress_form]
      refine he.trans ?_
      change quadraticLoss 1 _ * a ≤ a
      rw [quadraticLoss_one, coordEmbed_norm]
      exact mul_le_of_le_one_left ha (by nlinarith [hN v hv, norm_nonneg v])
    have hbound := norm_le_of_quarter_net (coordCompress_hermitian J
      ((sampleCovariance_posSemidef X).isHermitian.sub (isHermitian_one))) N hN hcover ha hnet
    exact (not_lt_of_ge (hbound.trans_eq (by dsimp [a]; ring))) hX
  calc
    _ ≤ gaussianRows n 1 (⋃ v ∈ N, bad v) := measure_mono hs
    _ ≤ ∑ v ∈ N, gaussianRows n 1 (bad v) := measure_biUnion_finset_le _ _
    _ ≤ ∑ _v ∈ N, ENNReal.ofReal (Real.exp (-w)) :=
      Finset.sum_le_sum fun v _ => gaussianRows_directional_covariance_tail hn PosSemidef.one _ hw
    _ = (N.card : ℝ≥0∞) * ENNReal.ofReal (Real.exp (-w)) := by simp
    _ ≤ (9 : ℝ≥0∞)^J.card * ENNReal.ofReal (Real.exp (-w)) := by
      gcongr
      exact_mod_cast hcard.trans (Nat.pow_le_pow_right (by norm_num) (coordSpace_dim J))
    _ = _ := by
      rw [show (9 : ℝ≥0∞)^J.card = ENNReal.ofReal ((9 : ℝ)^J.card) by simp,
        ← ENNReal.ofReal_mul
          (by positivity), show (9 : ℝ)^J.card = Real.exp (J.card * Real.log 9) by
          rw [Real.exp_natCast_mul, Real.exp_log (by norm_num)], ← Real.exp_add]
      congr 2
      dsimp [w]
      ring

/-- Dimension and confidence scale of a coordinate block. -/
noncomputable def blockDeviationRadius (n : ℕ) (I : Fin k →
    Finset (Fin p)) (u : ℝ) (i : Fin k) : ℝ :=
  Real.sqrt (((I i).card + u + i.val + 4) / n)

private def pairTime (u : ℝ) (i j : Fin k) : ℝ := u + i.val + j.val + 4

private noncomputable def pairScale (n : ℕ) (I : Fin k →
  Finset (Fin p)) (u : ℝ) (i j : Fin k) : ℝ :=
  (pairTime u i j + (I i ∪ I j).card * Real.log 9) / n

private theorem pairScale_le (n : ℕ) (I : Fin k → Finset (Fin p)) {u :
    ℝ} (hu : 1 ≤ u) (i j : Fin k) :
    pairScale n I u i j ≤ 3 * (blockDeviationRadius n I u i ^ 2 +
      blockDeviationRadius n I u j ^ 2) := by
  have hu' : 0 ≤ u := by linarith
  have hs (a : Fin k) : 0 ≤ (((I a).card : ℝ) + u + a.val + 4) / n := by positivity
  have hlog : Real.log 9 ≤ 3 := by
    apply (Real.log_le_iff_le_exp (by norm_num : (0:ℝ) < 9)).mpr
    have he : (5/2 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    calc (9 : ℝ) ≤ (5/2 : ℝ)^3 := by norm_num
         _ ≤ (Real.exp 1)^3 := pow_le_pow_left₀ (by norm_num) he 3
         _ = Real.exp 3 := by rw [← Real.exp_natCast_mul]; norm_num
  simp only [pairScale, pairTime, blockDeviationRadius, Real.sq_sqrt (hs _),
    ← add_div, ← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  have hc : ((I i ∪ I j).card : ℝ) ≤ (I i).card + (I j).card := by
    exact_mod_cast Finset.card_union_le (I i) (I j)
  linarith [mul_le_mul_of_nonneg_left hlog ((Nat.cast_nonneg (I i ∪ I j).card : 0 ≤
    ((I i ∪ I j).card : ℝ))), (Nat.cast_nonneg i.val : 0 ≤ (i.val : ℝ)),
    (Nat.cast_nonneg j.val : 0 ≤ (j.val : ℝ))]

private theorem sum_exp_indices_le (k : ℕ) : (∑ i : Fin k, Real.exp (-(i.val : ℝ))) ≤ 2 := by
  have he : Real.exp (-1) ≤ (1/2 : ℝ) := by
    rw [Real.exp_neg]
    rw [one_div]
    apply inv_anti₀ (by norm_num)
    linarith [Real.exp_one_gt_d9]
  calc
    _ = ∑ i : Fin k, (Real.exp (-1)) ^ i.val := by
      apply Finset.sum_congr rfl
      intro i _
      rw [← Real.exp_natCast_mul]
      congr 1
      ring
    _ ≤ ∑ i : Fin k, (1/2 : ℝ)^i.val := Finset.sum_le_sum fun i _ =>
      pow_le_pow_left₀ (Real.exp_pos _).le he _
    _ ≤ 2 := by
      rw [Fin.sum_univ_eq_sum_range]
      have h := geom_sum_mul_neg (1/2 : ℝ) k
      linarith [pow_nonneg
        (by norm_num : 0 ≤ (1/2 : ℝ)) k]
private theorem sum_pairTime_le (u : ℝ) (k : ℕ) :
    (∑ i : Fin k, ∑ j : Fin k, ENNReal.ofReal (Real.exp (-pairTime u i j))) ≤
      ENNReal.ofReal (Real.exp (-u)) := by
  have he : 0 ≤ ∑ i : Fin k, Real.exp (-(i.val : ℝ)) :=
    Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le
  have h4 : Real.exp (-4) * 4 ≤ 1 := by
    rw [Real.exp_neg, inv_mul_le_iff₀ (Real.exp_pos _), mul_one]
    have h₂ := Real.add_one_le_exp (4 : ℝ)
    linarith
  have hinner (i : Fin k) := ENNReal.ofReal_sum_of_nonneg (s := Finset.univ) (fun (j :
    Fin k) _ => (Real.exp_pos (-pairTime u i j)).le)
  simp_rw [← hinner]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => Finset.sum_nonneg (fun j _ =>
    (Real.exp_pos (-pairTime u i j)).le))]
  apply ENNReal.ofReal_le_ofReal
  have hsplit (i j : Fin k) : Real.exp (-pairTime u i j) =
      (Real.exp (-u) * Real.exp (-4)) * (Real.exp (-(i.val : ℝ)) * Real.exp (-(j.val : ℝ))) := by
    simp only [← Real.exp_add, pairTime]
    congr 1
    ring
  simp only [hsplit, ← Finset.mul_sum, ← Finset.sum_mul]
  have hsum := mul_le_mul (sum_exp_indices_le k) (sum_exp_indices_le k) he (by norm_num)
  calc _ = Real.exp (-u) * (Real.exp (-4) *
        ((∑ i : Fin k, Real.exp (-(i.val : ℝ))) * (∑ i :
          Fin k, Real.exp (-(i.val : ℝ))))) := by ring
       _ ≤ Real.exp (-u) * 1 := by
         gcongr
         exact (mul_le_mul_of_nonneg_left (by linarith : (∑ i : Fin k, Real.exp (-(i.val : ℝ))) *
           (∑ i : Fin k, Real.exp (-(i.val : ℝ))) ≤ 4) (Real.exp_pos _).le).trans h4
       _ = _ := mul_one _

private theorem all_pair_compressions (hn : 0 < n) (I : Fin k →
    Finset (Fin p)) {u : ℝ} (hu : 1 ≤ u) :
    gaussianRows n (1 : Covariance p) {Z | ¬ ∀
      i j, ‖coordCompress (I i ∪ I j) (sampleCovariance Z - 1)‖ ≤
      24 * max (Real.sqrt (pairScale n I u i j)) (pairScale n I u i j)} ≤
        ENNReal.ofReal (Real.exp (-u)) := by
  let bad (i j : Fin k) := {Z : Design n p | 24 *
    max (Real.sqrt (pairScale n I u i j)) (pairScale n I u i j) <
    ‖coordCompress (I i ∪ I j) (sampleCovariance Z - 1)‖}
  have hs : {Z : Design n p | ¬ ∀ i j, ‖coordCompress (I i ∪ I j) (sampleCovariance Z - 1)‖ ≤
        24 * max (Real.sqrt (pairScale n I u i j)) (pairScale n I u i j)} ⊆ ⋃ i, ⋃ j, bad i j := by
    intro Z hZ
    simp only [Set.mem_ofPred_eq, not_forall, not_le] at hZ
    obtain ⟨i,j,h⟩ := hZ
    exact mem_iUnion.2 ⟨i,mem_iUnion.2 ⟨j,h⟩⟩
  calc _ ≤ gaussianRows n 1 (⋃ i, ⋃ j, bad i j) := measure_mono hs
       _ ≤ ∑ i, gaussianRows n 1 (⋃ j, bad i j) := measure_iUnion_fintype_le _ _
       _ ≤ ∑ i, ∑ j, gaussianRows n 1 (bad i j) := Finset.sum_le_sum fun i _ =>
         measure_iUnion_fintype_le _ _
       _ ≤ ∑ i : Fin k, ∑ j : Fin k, ENNReal.ofReal (Real.exp (-pairTime u i j)) := by
         apply Finset.sum_le_sum
         intro i _
         apply Finset.sum_le_sum
         intro j _
         apply gaussianRows_compressed_covariance_tail hn (I i ∪ I j)
         dsimp [pairTime]
         linarith [(Nat.cast_nonneg i.val : 0 ≤ (i.val :
           ℝ)), (Nat.cast_nonneg j.val : 0 ≤ (j.val : ℝ))]
       _ ≤ _ := sum_pairTime_le u k

private theorem ellipsoid_inner {S : Covariance p} (hS : S.PosSemidef) (x y : Feature p) :
    ⟪ellipsoidImage S x, ellipsoidImage S y⟫ = x.ofLp ⬝ᵥ (S *ᵥ y.ofLp) := by
  let T := toEuclideanCLM (𝕜 := ℝ) (n := Fin p) (CFC.sqrt S)
  have hT : T.adjoint = T := by
    change star (toEuclideanCLM (𝕜 := ℝ) (n := Fin p) (CFC.sqrt S)) = _
    rw [← map_star, (CFC.sqrt_nonneg S).posSemidef.isHermitian.star_eq]
  change ⟪T x, T y⟫ = _
  rw [← T.adjoint_inner_right, hT, ← ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.mul_def]
  dsimp only [T]
  rw [← map_mul, CFC.sqrt_mul_sqrt_self S hS.nonneg, inner_toEuclideanCLM]

/-- Uniform centered bilinear estimates for every pair of supported vectors. -/
def GaussianBlockControl (n : ℕ) (I : Fin k → Finset (Fin p)) (u C : ℝ) (Z : Design n p) : Prop :=
  let r := blockDeviationRadius n I u
  ∀ i j (x y : Feature p), (∀ l, l ∉ I i → x l = 0) → (∀ l, l ∉ I j → y l = 0) →
    |x.ofLp ⬝ᵥ ((sampleCovariance Z - 1) *ᵥ y.ofLp)| ≤ C * (r i + r j + r i*r j) * ‖x‖ * ‖y‖

private theorem blockControl_of_compressions (I : Fin k → Finset (Fin p)) {u : ℝ} (hu : 1 ≤ u)
    (Z : Design n p) (h : ∀ i j, ‖coordCompress (I i ∪ I j) (sampleCovariance Z - 1)‖ ≤
      24 * max (Real.sqrt (pairScale n I u i j)) (pairScale n I u i j)) :
    GaussianBlockControl n I u 300 Z := by
  let r := blockDeviationRadius n I u
  let z := pairScale n I u
  let S := sampleCovariance Z
  let E := S - 1
  have hr i : 0 ≤ r i := Real.sqrt_nonneg _
  have hz (i j : Fin k) : z i j ≤ 3 * (r i ^ 2 + r j ^ 2) := pairScale_le n I hu i j
  have hp (i j : Fin k) (x y : Feature p) (hx : ∀ l, l ∉ I i → x l = 0)
      (hy : ∀ l, l ∉ I j → y l = 0) :
      |x.ofLp ⬝ᵥ (E *ᵥ y.ofLp)| ≤ 24 * max (Real.sqrt (z i j)) (z i j) * ‖x‖ * ‖y‖ := by
    have hsub := coordCompress_bilinear (I i ∪ I j) E x y
      (fun l hl => hx l fun hi => hl (Finset.mem_union_left _ hi))
      (fun l hl => hy l fun hj => hl (Finset.mem_union_right _ hj))
    exact hsub.trans (by gcongr; exact h i j)
  have himg (i : Fin k) (x : Feature p) (hx : ∀ l, l ∉ I i → x l = 0) :
      ‖ellipsoidImage S x‖ ≤ (12 * (1 + r i)) * ‖x‖ := by
    have hz' : z i i ≤ 6 * r i ^ 2 := by linarith [hz i i]
    have hsqrt : Real.sqrt (z i i) ≤ 3 * r i := by
      apply Real.sqrt_le_iff.mpr ⟨by positivity [hr i], ?_⟩
      nlinarith [sq_nonneg (r i)]
    have hmax : max (Real.sqrt (z i i)) (z i i) ≤ 3 * r i + 6 * r i ^ 2 :=
      max_le (hsqrt.trans (le_add_of_nonneg_right
        (by positivity))) (hz'.trans (le_add_of_nonneg_left (by positivity [hr i])))
    have hcoef : 24 * max (Real.sqrt (z i i)) (z i i) + 1 ≤ (12 * (1 + r i)) ^ 2 := by
      nlinarith [hr i]
    apply (sq_le_sq₀ (norm_nonneg _) (by positivity [hr i])).mp
    rw [norm_sq_ellipsoidImage (sampleCovariance_posSemidef Z), mul_pow]
    have hform : quadraticLoss S x = x.ofLp ⬝ᵥ (E *ᵥ x.ofLp) + ‖x‖ ^ 2 := by
      rw [← quadraticLoss_one x]
      simp only [E, sub_mulVec, dotProduct_sub, quadraticLoss, sub_add_cancel]
    rw [hform]
    calc _ ≤ 24 * max (Real.sqrt (z i i)) (z i i) * ‖x‖ * ‖x‖ + ‖x‖^2 :=
           add_le_add_left ((le_abs_self _).trans (hp i i x x hx hx)) _
         _ = (24 * max (Real.sqrt (z i i)) (z i i) + 1) * ‖x‖^2 := by ring
         _ ≤ _ := mul_le_mul_of_nonneg_right hcoef (sq_nonneg _)
  intro i j x y hx hy
  change |x.ofLp ⬝ᵥ (E *ᵥ y.ofLp)| ≤ 300 * (r i + r j + r i*r j) * ‖x‖ * ‖y‖
  have hij : 0 ≤ r i * r j := mul_nonneg (hr i) (hr j)
  by_cases hsmall : r i + r j ≤ 1
  · have h₀ : 0 ≤ r i + r j := add_nonneg (hr i) (hr j)
    have hz' : z i j ≤ 3 * (r i + r j)^2 := by nlinarith [hz i j]
    have hsqrt : Real.sqrt (z i j) ≤ 2 * (r i + r j) := by
      apply Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
      nlinarith [sq_nonneg (r i + r j)]
    have hmax : max (Real.sqrt (z i j)) (z i j) ≤ 3 * (r i + r j) := by
      apply max_le <;> nlinarith [mul_nonneg (sub_nonneg.mpr hsmall) h₀]
    have hcoef : 24 * max (Real.sqrt (z i j)) (z i j) ≤ 300 * (r i + r j + r i*r j) := by linarith
    exact (hp i j x y hx hy).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hcoef
      (norm_nonneg x)) (norm_nonneg y))
  · have hform : x.ofLp ⬝ᵥ (E *ᵥ y.ofLp) =
        ⟪ellipsoidImage S x, ellipsoidImage S y⟫ - ⟪x,y⟫ := by
      rw [ellipsoid_inner (sampleCovariance_posSemidef Z)]
      simp only [E, sub_mulVec, dotProduct_sub]
      congr 1
      rw [← inner_toEuclideanCLM, map_one]
      rfl
    rw [hform]
    have h₀ : 0 ≤ 12 * (1 + r i) * ‖x‖ := by positivity [hr i]
    calc _ ≤ |⟪ellipsoidImage S x, ellipsoidImage S y⟫| + |⟪x,y⟫| := abs_sub _ _
         _ ≤ ‖ellipsoidImage S x‖ * ‖ellipsoidImage S y‖ + ‖x‖ * ‖y‖ :=
           add_le_add (abs_real_inner_le_norm ..) (abs_real_inner_le_norm ..)
         _ ≤ (12 * (1 + r i) * ‖x‖) * (12 * (1 + r j) * ‖y‖) + ‖x‖ * ‖y‖ := by
           exact add_le_add_left (mul_le_mul (himg _ _ hx) (himg _ _ hy) (norm_nonneg _) h₀) _
         _ = (144 * (1 + r i) * (1 + r j) + 1) * ‖x‖ * ‖y‖ := by ring
         _ ≤ _ := by
           gcongr; nlinarith
/-- Simultaneous dimension-sensitive control for all pairs of coordinate blocks, including
empty or overlapping blocks. The failure probability is independent of the number of blocks. -/
theorem gaussianRows_blockControl_tail (hn : 0 < n) (I : Fin k →
    Finset (Fin p)) {u : ℝ} (hu : 1 ≤ u) :
    gaussianRows n (1 : Covariance p) {Z | ¬ GaussianBlockControl n I u 300 Z} ≤
      ENNReal.ofReal (Real.exp (-u)) := by
  refine (measure_mono ?_).trans (all_pair_compressions hn I hu)
  intro Z hZ hg
  exact hZ (blockControl_of_compressions I hu Z hg)

end Papers.arxiv_2612_42617
