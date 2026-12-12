/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2611_30220.ClassicalContinuity
public import Papers.arxiv_2611_30220.DensityDeterminant
public import Papers.arxiv_2611_30220.QuantumModulus
import Papers.arxiv_2611_30220.AncillaKernelBound
import Mathlib.Analysis.MeanInequalities

/-! Section 4.1. Sharp continuity of each determinant kernel in the
Hanson–Datta comparison. The maximizing spectra do not depend on the parameter. -/
public section
noncomputable section
open Finset hiding Icc Ici
open Set
open scoped BigOperators ComplexOrder MatrixOrder
namespace Papers.arxiv_2611_30220.KernelModulus
open Representations
open Papers.arxiv_2611_30220.ClassicalCurve
open Papers.arxiv_2611_30220.Continuity

variable {X : Type*} [Fintype X]

/-- The determinant of the identity plus a scalar multiple of a diagonal state. -/
@[expose] def productFactor (t : ℝ) (p : X → ℝ) := ∏ i, (1 + t * p i)

/-- The determinant kernel in the paper, evaluated on a spectrum. -/
@[expose] def spectralKernel (t : ℝ) (p : X → ℝ) : ℝ := 1 / (1 + t) - 1 / productFactor t p

private def envelope (m : ℕ) (t u : ℝ) : ℝ :=
  (1 + t * (1 - u)) * (1 + t * u / (m + 1 : ℕ)) ^ (m + 1)

private theorem extremal_factor (m : ℕ) (t u : ℝ) :
    productFactor t (extremalVector m u) = envelope m t u := by
  simp [productFactor, envelope, Fintype.prod_option, extremalVector, mul_div_assoc]

private theorem factor_lower {t : ℝ} (ht : 0 ≤ t) (p : X → ℝ)
    (hp : p ∈ Set.range (simplexCoordinates X)) :
    1 + t ≤ productFactor t p := by
  rw [mem_simplexWeights] at hp
  simpa only [productFactor, ← Finset.mul_sum, hp.2, mul_one] using
    AncillaLimit.sum_le_product univ (fun i ↦ t * p i) (fun i ↦ mul_nonneg ht (hp.1 i))

omit [Fintype X] in
private theorem geometric_bound (s : Finset X) (z : X → ℝ) (hz : ∀ i ∈ s, 0 ≤ z i)
    (hn : 0 < s.card) :
    ∏ i ∈ s, z i ≤ ((∑ i ∈ s, z i) / s.card) ^ s.card := by
  have hc : (0 : ℝ) < s.card := by exact_mod_cast hn
  have h := Real.geom_mean_le_arith_mean s (fun _ ↦ 1) z
    (fun _ _ ↦ zero_le_one) (by simpa using hc) hz
  simp only [Real.rpow_one, one_mul, sum_const, nsmul_eq_mul, mul_one] at h
  have hprod := Finset.prod_nonneg hz
  have H := pow_le_pow_left₀ (Real.rpow_nonneg hprod _) h s.card
  rwa [← Real.rpow_mul_natCast hprod, inv_mul_cancel₀ hc.ne', Real.rpow_one] at H

/-- The gained mass misses at least one coordinate. AM–GM on the others gives
the determinant factor of equal gains on all remaining coordinates. -/
private theorem gain_bound (m : ℕ) (hn : Fintype.card X = m + 2)
    {t : ℝ} (ht : 0 ≤ t) (a : X → ℝ) (ha : ∀ i, 0 ≤ a i) (j : X) (hj : a j = 0) :
    productFactor t a ≤ (1 + t * (∑ i, a i) / (m + 1 : ℕ)) ^ (m + 1) := by
  classical
  let s := univ.erase j
  have hs : s.card = m + 1 := by simp [s, Finset.card_erase_of_mem, hn]
  have hsum : ∑ i ∈ s, a i = ∑ i, a i := by
    simp [s, hj]
  have hprod : ∏ i ∈ s, (1 + t * a i) = productFactor t a := by
    simpa [s, hj, productFactor] using
      Finset.prod_erase_mul univ (fun i ↦ 1 + t * a i) (mem_univ j)
  have h := geometric_bound s (fun i ↦ 1 + t * a i)
    (fun i _ ↦ by have := ha i; positivity) (by omega)
  rw [hprod, sum_add_distrib, ← Finset.mul_sum, hsum, sum_const, nsmul_eq_mul, mul_one, hs] at h
  convert h using 1
  congr 1
  field_simp

/-- If a mass v moves, gaining coordinates maximize their factor by splitting v
equally. Losing coordinates minimize their factor by concentrating on the common mass. -/
private theorem factor_ratio (m : ℕ) (hn : Fintype.card X = m + 2)
    {t : ℝ} (ht : 0 ≤ t) (p q : X → ℝ) (hp : p ∈ Set.range (simplexCoordinates X))
    (hq : q ∈ Set.range (simplexCoordinates X)) :
    productFactor t p * (1 + t) ≤ productFactor t q * envelope m t (totalVariation p q) := by
  classical
  obtain ⟨hpNonneg, hpSum⟩ := mem_simplexWeights.mp hp
  obtain ⟨hqNonneg, hqSum⟩ := mem_simplexWeights.mp hq
  let s := fun i ↦ min (p i) (q i)
  let a := fun i ↦ p i - s i
  let b := fun i ↦ q i - s i
  let v := totalVariation p q
  have hs i : 0 ≤ s i := le_min (hpNonneg i) (hqNonneg i)
  have ha i : 0 ≤ a i := sub_nonneg.mpr (min_le_left ..)
  have hb i : 0 ≤ b i := sub_nonneg.mpr (min_le_right ..)
  obtain ⟨J, _, _, _, hdiag, htv⟩ := exists_maximal_coupling p q hp hq
  simp only [hdiag] at htv
  have hsSum : ∑ i, s i = 1 - v := by dsimp [s, v]; linarith
  have haSum : ∑ i, a i = v := by simp only [a, sum_sub_distrib, hpSum, hsSum]; ring
  have hbSum : ∑ i, b i = v := by simp only [b, sum_sub_distrib, hqSum, hsSum]; ring
  have hS := Finset.sum_nonneg (s := univ) fun i _ ↦ hs i
  rw [hsSum] at hS
  let C := 1 + t * (1-v)
  have hC : 0 < C := by dsimp [C]; positivity
  have hP : 0 ≤ productFactor t s := prod_nonneg fun i _ ↦ by have := hs i; positivity
  have hI : Nonempty X := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨j, hj⟩ : ∃ i, p i ≤ q i := by
    by_contra! h
    have hh := Finset.sum_lt_sum_of_nonempty (univ_nonempty : (univ : Finset X).Nonempty)
      (fun i _ ↦ h i)
    linarith [hpSum, hqSum]
  have hGain := gain_bound m hn ht a ha j (by simp [a, s, min_eq_left hj])
  rw [haSum] at hGain
  have hUpper : productFactor t p ≤ productFactor t s * (1 + t*v/(m+1 : ℕ))^(m+1) := by
    apply le_trans _ (mul_le_mul_of_nonneg_left hGain hP)
    unfold productFactor
    rw [← prod_mul_distrib]
    apply Finset.prod_le_prod₀
    · intro i _; have := hpNonneg i; positivity
    · intro i _
      have he : p i = s i + a i := by dsimp [a]; ring
      rw [he]
      nlinarith only [mul_nonneg (mul_nonneg ht (hs i)) (mul_nonneg ht (ha i))]
  have hLoss := AncillaLimit.sum_le_product univ (fun i ↦ t*b i/C)
    (fun i ↦ div_nonneg (mul_nonneg ht (hb i)) hC.le)
  rw [← sum_div, ← Finset.mul_sum, hbSum] at hLoss
  have hLower : productFactor t s * (1 + t*v/C) ≤ productFactor t q := by
    apply le_trans (mul_le_mul_of_nonneg_left hLoss hP)
    unfold productFactor
    rw [← prod_mul_distrib]
    apply Finset.prod_le_prod₀
    · intro i _
      exact mul_nonneg (by have := hs i; positivity)
        (by have := hb i; positivity)
    · intro i _
      have hi : s i ≤ 1-v := hsSum ▸ Finset.single_le_sum (fun k _ ↦ hs k) (mem_univ i)
      have hsmall : 1+t*s i ≤ C := add_le_add le_rfl (mul_le_mul_of_nonneg_left hi ht)
      have he : q i = s i + b i := by dsimp [b]; ring
      rw [he, mul_add, mul_one, ← mul_div_assoc]
      have hpart : (1+t*s i)*(t*b i)/C ≤ t*b i :=
        (div_le_iff₀ hC).mpr (by simpa only [mul_comm] using
          mul_le_mul_of_nonneg_right hsmall (mul_nonneg ht (hb i)))
      linarith
  have hr : productFactor t s * (1+t) ≤ productFactor t q * C := by
    have h := mul_le_mul_of_nonneg_right hLower hC.le
    have hEq : (1+t*v/C)*C = 1+t := by field_simp [hC.ne']; dsimp [C]; ring
    rwa [mul_assoc, hEq] at h
  have hv : 0 ≤ v := haSum ▸ Finset.sum_nonneg (fun i _ ↦ ha i)
  let U := (1+t*v/(m+1 : ℕ))^(m+1)
  have hu : 0 ≤ U := by dsimp [U]; positivity
  calc
    productFactor t p * (1+t) ≤ (productFactor t s * U) * (1+t) :=
      mul_le_mul_of_nonneg_right hUpper (by positivity)
    _ = (productFactor t s * (1+t)) * U := by ring
    _ ≤ (productFactor t q * C) * U := mul_le_mul_of_nonneg_right hr hu
    _ = productFactor t q * (C*U) := mul_assoc ..

private theorem envelope_peak (m : ℕ) {t v δ : ℝ} (ht : 0 ≤ t) (hv : 0 ≤ v) (hδ : v ≤ δ) :
    envelope m t v ≤ envelope m t (min δ (uniformError m)) := by
  let k : ℝ := (m + 1 : ℕ)
  have hk : 0 < k := by dsimp [k]; positivity
  let W := fun x : ℝ ↦ (1+t*x/k)^m * t^2 * ((k+1)/k)
  have hW x (hx : 0 ≤ x) : 0 ≤ W x := by dsimp [W]; positivity
  have hd x : HasDerivAt (envelope m t) (W x * (uniformError m - x)) x := by
    have ha := (((hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id x)).const_mul t).const_add 1
    have hb := ((((hasDerivAt_id x).const_mul t).div_const k).const_add 1).pow (m+1)
    apply (ha.mul hb).congr_deriv
    simp only [id_eq, zero_sub, mul_neg, mul_one, neg_mul, Nat.add_sub_cancel]
    have hdim : ((m + 2 : ℕ) : ℝ) = k+1 := by dsimp [k]; push_cast; ring
    -- Factoring the derivative isolates the sign of the distance to the uniform error.
    change -(t * (1+t*x/k)^(m+1)) + (1+t*(1-x)) * (k * (1+t*x/k)^m * (t/k)) =
      (1+t*x/k)^m * t^2 * ((k+1)/k) * (uniformError m - x)
    rw [uniformError, hdim, pow_succ]
    generalize (1+t*x/k)^m = z
    field_simp [hk.ne', (by positivity : 0 < k+1).ne']
    ring
  have hinc : MonotoneOn (envelope m t) (Icc 0 (uniformError m)) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc ..)
      (fun x _ ↦ (hd x).continuousAt.continuousWithinAt)
      (fun x _ ↦ (hd x).hasDerivWithinAt)
      (fun x hx ↦ mul_nonneg (hW x (interior_subset hx).1)
        (sub_nonneg.mpr (interior_subset hx).2))
  have hdec : AntitoneOn (envelope m t) (Ici (uniformError m)) :=
    antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici _)
      (fun x _ ↦ (hd x).continuousAt.continuousWithinAt)
      (fun x _ ↦ (hd x).hasDerivWithinAt)
      (fun x hx ↦ mul_nonpos_of_nonneg_of_nonpos
        (hW x ((uniformError_mem m).1.trans (interior_subset hx)))
        (sub_nonpos.mpr (interior_subset hx)))
  by_cases hvu : v ≤ uniformError m
  · exact hinc ⟨hv, hvu⟩ ⟨le_min (hv.trans hδ) (uniformError_mem m).1, min_le_right ..⟩
      (le_min hδ hvu)
  · rw [min_eq_right ((le_of_not_ge hvu).trans hδ)]
    exact hdec le_rfl (le_of_not_ge hvu) (le_of_not_ge hvu)

private theorem kernel_one_sided (m : ℕ) (hn : Fintype.card X = m + 2)
    {t δ : ℝ} (ht : 0 < t) (p q : X → ℝ)
    (hp : p ∈ Set.range (simplexCoordinates X)) (hq : q ∈ Set.range (simplexCoordinates X))
    (hδ : totalVariation p q ≤ δ) :
    spectralKernel t p - spectralKernel t q ≤
      spectralKernel t (extremalVector m (min δ (uniformError m))) := by
  classical
  let u := min δ (uniformError m)
  let P := productFactor t p
  let R := productFactor t q
  let E := envelope m t u
  have hv : 0 ≤ totalVariation p q := div_nonneg (sum_nonneg fun _ _ ↦ abs_nonneg _) (by norm_num)
  have hu : u ∈ Icc 0 1 :=
    ⟨le_min (hv.trans hδ) (uniformError_mem m).1, (min_le_right ..).trans (uniformError_mem m).2⟩
  have h1 : 0 < 1+t := by positivity
  have hR : 1+t ≤ R := factor_lower ht.le q hq
  have hr := h1.trans_le hR
  have he : 1+t ≤ E := by
    simpa only [E, ← extremal_factor] using factor_lower ht.le _ (extremal_probability m hu)
  have hE := h1.trans_le he
  have hP : 0 < P := h1.trans_le (factor_lower ht.le p hp)
  have hrat : (1+t)/E ≤ R/P := by
    apply (div_le_div_iff₀ hE hP).mpr
    rw [mul_comm (1+t)]
    exact (factor_ratio m hn ht.le p q hp hq).trans
      (mul_le_mul_of_nonneg_left (envelope_peak m ht.le hv hδ) hr.le)
  simp only [spectralKernel, extremal_factor]
  calc
    (1/(1+t) - 1/P) - (1/(1+t) - 1/R) = (1-R/P)/R := by field_simp; ring
    _ ≤ (1-(1+t)/E)/R := div_le_div_of_nonneg_right (sub_le_sub_left hrat 1) hr.le
    _ ≤ (1-(1+t)/E)/(1+t) := div_le_div_of_nonneg_left
      (sub_nonneg.mpr ((div_le_one hE).mpr he)) h1 hR
    _ = 1/(1+t) - 1/E := by field_simp

/-- On a total variation ball, every spectral kernel has the bound from the same
clipped extremal spectrum. The ball may have radius greater than the uniform cutoff. -/
theorem spectral_kernel_bound (m : ℕ) (hn : Fintype.card X = m + 2)
    {t δ : ℝ} (ht : 0 < t) (p q : X → ℝ) (hp : p ∈ Set.range (simplexCoordinates X))
    (hq : q ∈ Set.range (simplexCoordinates X)) (hδ : totalVariation p q ≤ δ) :
    |spectralKernel t p - spectralKernel t q| ≤
      spectralKernel t (extremalVector m (min δ (uniformError m))) := by
  classical
  have hs : totalVariation q p = totalVariation p q := by simp only [totalVariation, abs_sub_comm]
  have hf := kernel_one_sided m hn ht p q hp hq hδ
  have hr := kernel_one_sided m hn ht q p hq hp (hs ▸ hδ)
  exact abs_le.mpr ⟨by linarith, hf⟩

private theorem kernel_reindex {Y : Type*} [Fintype Y] (e : X ≃ Y) (p : Y → ℝ) (t : ℝ) :
    spectralKernel t (p ∘ e) = spectralKernel t p := by
  unfold spectralKernel productFactor
  simp only [Function.comp_apply]
  rw [e.prod_comp (fun i ↦ 1 + t * p i)]

/-- One explicit pair works for all positive parameters. Its actual distance is
the clipped radius, and its kernel difference is the attained maximum on the ball. -/
theorem common_kernel_maximizer (m : ℕ) (e : X ≃ Option (Fin (m + 1)))
    {δ : ℝ} (hδ : 0 ≤ δ) :
    let u := min δ (uniformError m)
    let p := extremalVector m u ∘ e
    let q := extremalVector m 0 ∘ e
    p ∈ Set.range (simplexCoordinates X) ∧ q ∈ Set.range (simplexCoordinates X) ∧
    totalVariation p q = u ∧
    ∀ t > 0, |spectralKernel t p - spectralKernel t q| = spectralKernel t (extremalVector m u) ∧
      IsGreatest {v : ℝ | ∃ a b : X → ℝ,
        a ∈ Set.range (simplexCoordinates X) ∧ b ∈ Set.range (simplexCoordinates X) ∧
        totalVariation a b ≤ δ ∧ v = |spectralKernel t a - spectralKernel t b|}
        (spectralKernel t (extremalVector m u)) := by
  classical
  let u := min δ (uniformError m)
  have hu : u ∈ Icc 0 1 :=
    ⟨le_min hδ (uniformError_mem m).1, (min_le_right ..).trans (uniformError_mem m).2⟩
  have hp := simplex_reindex _ (extremal_probability m hu) e
  have hq := simplex_reindex _ (extremal_probability m (show (0 : ℝ) ∈ Icc 0 1 by norm_num)) e
  have hd : totalVariation (extremalVector m u ∘ e) (extremalVector m 0 ∘ e) = u := by
    unfold totalVariation
    simp only [Function.comp_apply]
    rw [e.sum_comp (fun i ↦ |extremalVector m u i - extremalVector m 0 i|)]
    exact extremal_totalVariation m hu.1
  refine ⟨hp, hq, hd, ?_⟩
  intro t ht
  have hz : spectralKernel t (extremalVector m 0) = 0 := by
    simp [spectralKernel, extremal_factor, envelope]
  have hpos := factor_lower ht.le _ (extremal_probability m hu)
  have hnonneg : 0 ≤ spectralKernel t (extremalVector m u) :=
    sub_nonneg.mpr (one_div_le_one_div_of_le (by positivity) hpos)
  have heq : |spectralKernel t (extremalVector m u ∘ e) -
      spectralKernel t (extremalVector m 0 ∘ e)| = spectralKernel t (extremalVector m u) := by
    rw [kernel_reindex, kernel_reindex, hz, sub_zero, abs_of_nonneg hnonneg]
  have hn : Fintype.card X = m+2 := by simpa [Nat.add_assoc] using Fintype.card_congr e
  refine ⟨heq, ⟨⟨_, _, hp, hq, hd.le.trans (min_le_left ..), heq.symm⟩, ?_⟩⟩
  rintro _ ⟨a, b, ha, hb, hab, rfl⟩
  exact spectral_kernel_bound m hn ht a b ha hb hab

/-- The closed form of the kernel bound at its maximizing spectrum. -/
theorem extremal_kernel_value (m : ℕ) (t u : ℝ) :
    spectralKernel t (extremalVector m u) = 1 / (1 + t) -
      1 / ((1 + t * (1 - u)) * (1 + t * u / (m + 1 : ℕ)) ^ (m + 1)) := by
  rw [spectralKernel, extremal_factor, envelope]

/-- On the plateau the uniform spectrum and the same point mass attain the
maximum, at distance exactly 1 − 1/d from each other. -/
theorem kernel_plateau (m : ℕ) (e : X ≃ Option (Fin (m + 1)))
    {δ : ℝ} (hδ : uniformError m ≤ δ) :
    let p : X → ℝ := fun _ ↦ 1/(m+2 : ℕ)
    let q := extremalVector m 0 ∘ e
    totalVariation p q = uniformError m ∧ ∀ t > 0,
      IsGreatest {v : ℝ | ∃ a b : X → ℝ,
        a ∈ Set.range (simplexCoordinates X) ∧ b ∈ Set.range (simplexCoordinates X) ∧
        totalVariation a b ≤ δ ∧ v = |spectralKernel t a - spectralKernel t b|}
        |spectralKernel t p - spectralKernel t q| := by
  classical
  obtain ⟨_, _, hd, hall⟩ := common_kernel_maximizer m e ((uniformError_mem m).1.trans hδ)
  simp only [min_eq_right hδ, extremal_uniform, Function.comp_def] at hd hall
  refine ⟨hd, fun t ht ↦ ?_⟩
  simp only [Function.comp_def]
  rw [(hall t ht).1]
  exact (hall t ht).2

open Matrix

open Papers.arxiv_2611_30220.MixedQubit (traceDistance)
open Papers.arxiv_2611_30220.SpectralContinuity
open Papers.arxiv_2611_30220.DeterminantComparison (reciprocalDet reciprocalDet_spectral)

/-- The matrix kernel is expressed with the determinant at the paper's parameter t. -/
@[expose] def stateKernel [DecidableEq X] (t : ℝ) (ρ : Matrix X X ℂ) : ℝ :=
  1 / (1+t) - reciprocalDet t ρ

private theorem state_kernel_spectrum [DecidableEq X] (ρ : Matrix X X ℂ) (hρ : ρ.PosSemidef) (t : ℝ)
    :
    stateKernel t ρ = spectralKernel t (hρ.isHermitian.eigenvalues₀) := by
  let hA := hρ.isHermitian
  let e : Fin (Fintype.card X) ≃ X := Fintype.equivOfCardEq (Fintype.card_fin _)
  have hid : hA.eigenvalues ∘ e = hρ.isHermitian.eigenvalues₀ := by
    funext i
    exact congrArg hA.eigenvalues₀ (e.symm_apply_apply i)
  rw [← hid, kernel_reindex, stateKernel, reciprocalDet_spectral hA]
  simp only [spectralKernel, productFactor, ClassicalSSA.kernel, ClassicalSSA.factor,
    one_div, Finset.prod_inv_distrib, mul_comm t]

private theorem state_kernel_diagonal [DecidableEq X] (p : X → ℝ)
    (t : ℝ) :
    stateKernel t (diagonal fun i ↦ (p i : ℂ)) = spectralKernel t p := by
  have he : (1 : Matrix X X ℂ) + t • diagonal (fun i ↦ (p i : ℂ)) =
      diagonal (fun i ↦ ((1 + t * p i : ℝ) : ℂ)) := by
    ext i j
    by_cases h : i = j
    · subst j; simp [Complex.real_smul]
    · simp [h]
  rw [stateKernel, reciprocalDet, he, Matrix.det_diagonal, ← Complex.ofReal_prod, Complex.ofReal_re]
  simp only [spectralKernel, productFactor, one_div]

/-- The same diagonal density matrices attain the sharp determinant-kernel bound
on every quantum trace-distance ball, simultaneously for all t > 0. -/
theorem common_state_kernel_maximizer [DecidableEq X] (m : ℕ) (e : X ≃ Option (Fin (m + 1)))
    {δ : ℝ} (hδ : 0 ≤ δ) :
    let u := min δ (uniformError m)
    let p := extremalVector m u ∘ e
    let q := extremalVector m 0 ∘ e
    let R := diagonal (fun i ↦ (p i : ℂ))
    let S := diagonal (fun i ↦ (q i : ℂ))
    R.PosSemidef ∧ R.trace = 1 ∧ S.PosSemidef ∧ S.trace = 1 ∧ traceDistance R S = u ∧
      ∀ t > 0, |stateKernel t R - stateKernel t S| = spectralKernel t (extremalVector m u) ∧
        IsGreatest {v : ℝ | ∃ A B : Matrix X X ℂ, A.PosSemidef ∧ A.trace = 1 ∧ B.PosSemidef ∧
          B.trace = 1 ∧ traceDistance A B ≤ δ ∧ v = |stateKernel t A - stateKernel t B|}
          (spectralKernel t (extremalVector m u)) := by
  let u := min δ (uniformError m)
  let p := extremalVector m u ∘ e
  let q := extremalVector m 0 ∘ e
  obtain ⟨hp, hq, hd, hall⟩ := common_kernel_maximizer m e hδ
  obtain ⟨hr, htr⟩ := diagonal_density hp
  obtain ⟨hs, hts⟩ := diagonal_density hq
  have hdist := (diagonal_traceDistance p q).trans hd
  refine ⟨hr, htr, hs, hts, hdist, ?_⟩
  intro t ht
  have heq := (hall t ht).1
  rw [state_kernel_diagonal, state_kernel_diagonal]
  refine ⟨heq, ⟨⟨_, _, hr, htr, hs, hts, hdist.le.trans (min_le_left ..), ?_⟩, ?_⟩⟩
  · rw [state_kernel_diagonal, state_kernel_diagonal]
    exact heq.symm
  · rintro _ ⟨A, B, ha, hta, hb, htb, hab, rfl⟩
    rw [state_kernel_spectrum A ha, state_kernel_spectrum B hb]
    have hn : Fintype.card X = m+2 := by simpa [Nat.add_assoc] using Fintype.card_congr e
    exact spectral_kernel_bound m (by simpa using hn) ht _ _ (ordered_spectrum_law ha hta).1
      (ordered_spectrum_law hb htb).1 ((ordered_spectrum_totalVariation_le _ _).trans hab)

end Papers.arxiv_2611_30220.KernelModulus
