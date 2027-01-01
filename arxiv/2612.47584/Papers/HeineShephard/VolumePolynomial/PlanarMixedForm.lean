/-
Copyright 2026 Caius Folkerts.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Caius Folkerts, The Heine–Shephard problem.
   Zenodo v2, 25 December 2026. https://doi.org/10.5281/zenodo.25635213
   CC BY 4.0, without warranties. https://creativecommons.org/licenses/by/4.0/
   Adapted from the author's Lean project at caiusdfolkerts/research,
   4b455f80df437627864bbf3b44ccd44e03a92de8. See README.md for changes and credit.
-/

public import Papers.HeineShephard.VolumePolynomial.Foundation
public import Papers.HeineShephard.VolumePolynomial.PolynomialMergeCoefficient
public import TauCeti.MeasureTheory.Measure.Lebesgue.BrunnMinkowski.Basic

namespace Papers.HeineShephard

@[expose] public section MixedVolumeMultilinear
noncomputable section

/-!
# Additivity of actual mixed volume

Selecting a subtuple sets the unused variables to zero. Adding two bodies
identifies their two variables. The squarefree-coefficient calculation then
proves additivity directly from the full volume-polynomial theorem.
-/

open Set MeasureTheory Module MvPolynomial
open scoped BigOperators Pointwise

namespace VolumePolynomials

/-- Transport the weights along an injection, assigning zero off its image. -/
def extendedWeights {m n : ℕ} (f : Fin m → Fin n) (hf : Function.Injective f)
    (t : Fin m → ℝ) (j : Fin n) : ℝ :=
  if h : j ∈ Set.range f then t ((Equiv.ofInjective f hf).symm ⟨j, h⟩) else 0

@[simp] theorem extendedWeights_apply {m n : ℕ} (f : Fin m → Fin n)
    (hf : Function.Injective f) (t : Fin m → ℝ) (i : Fin m) :
    extendedWeights f hf t (f i) = t i := by
  simp [extendedWeights, Equiv.ofInjective_symm_apply]

theorem extendedWeights_nonnegative {m n : ℕ} (f : Fin m → Fin n)
    (hf : Function.Injective f) (t : Fin m → ℝ) (ht : ∀ i, 0 ≤ t i) :
    ∀ j, 0 ≤ extendedWeights f hf t j := by
  intro j
  unfold extendedWeights
  split_ifs <;> first | exact ht _ | exact le_rfl

theorem eval_killCompl {m n : ℕ} (f : Fin m → Fin n) (hf : Function.Injective f)
    (t : Fin m → ℝ) (p : MvPolynomial (Fin n) ℝ) :
    MvPolynomial.eval t (MvPolynomial.killCompl hf p) =
      MvPolynomial.eval (extendedWeights f hf t) p := by
  classical
  have h : (MvPolynomial.aeval t : MvPolynomial (Fin m) ℝ →ₐ[ℝ] ℝ).comp
      (MvPolynomial.killCompl hf) =
      MvPolynomial.aeval (extendedWeights f hf t) := by
    apply MvPolynomial.algHom_ext
    intro j
    simp only [AlgHom.comp_apply, MvPolynomial.killCompl, MvPolynomial.aeval_X]
    unfold extendedWeights
    split_ifs <;> simp only [MvPolynomial.aeval_X, map_zero]
  simpa only [AlgHom.comp_apply, MvPolynomial.aeval_eq_eval] using
    congrArg (fun q : MvPolynomial (Fin n) ℝ →ₐ[ℝ] ℝ => q p) h

/-- Continuity extends additive nonnegative scalar behavior to every
nonnegative real scalar. The extension to the real line is proved additive
from the positive/negative-part identity. -/
theorem continuous_nonnegative_additive (f : ℝ → ℝ) (hf : Continuous f)
    (hf0 : f 0 = 0)
    (hadd : ∀ r s : ℝ, 0 ≤ r → 0 ≤ s → f (r + s) = f r + f s)
    {r : ℝ} (hr : 0 ≤ r) : f r = r * f 1 := by
  have hparts (x : ℝ) : max x 0 - max (-x) 0 = x := by
    rcases le_total 0 x with hx | hx
    · rw [max_eq_left hx, max_eq_right (neg_nonpos.mpr hx), sub_zero]
    · rw [max_eq_right hx, max_eq_left (neg_nonneg.mpr hx)]
      ring
  let g : ℝ →+ ℝ :=
    { toFun := fun x => f (max x 0) - f (max (-x) 0)
      map_zero' := by simp only [neg_zero, max_self, hf0, sub_self]
      map_add' := fun x y => by
        have hb : max (x + y) 0 + max (-x) 0 + max (-y) 0 =
            max x 0 + max y 0 + max (-(x + y)) 0 := by
          linarith [hparts x, hparts y, hparts (x + y)]
        have h := congrArg f hb
        rw [hadd _ _ (add_nonneg (le_max_right _ _) (le_max_right _ _)) (le_max_right _ _),
          hadd _ _ (le_max_right _ _) (le_max_right _ _),
          hadd _ _ (add_nonneg (le_max_right _ _) (le_max_right _ _)) (le_max_right _ _),
          hadd _ _ (le_max_right _ _) (le_max_right _ _)] at h
        linarith }
  have hg : Continuous g :=
    (hf.comp (continuous_id.max continuous_const)).sub
      (hf.comp (continuous_neg.max continuous_const))
  have h := map_real_smul g hg r (1 : ℝ)
  simp only [smul_eq_mul, mul_one] at h
  change f (max r 0) - f (max (-r) 0) =
    r * (f (max 1 0) - f (max (-1) 0)) at h
  simpa only [max_eq_left hr, max_eq_right (neg_nonpos.mpr hr),
    max_eq_left zero_le_one, max_eq_right (by norm_num : (-1 : ℝ) ≤ 0),
    hf0, sub_zero] using h

section Generic

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  (μ : Measure E) [Measure.IsAddHaarMeasure μ]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem sum_extendedWeights {m n : ℕ} (K : Fin n → ConvexBody E)
    (f : Fin m → Fin n) (hf : Function.Injective f) (t : Fin m → ℝ) :
    (∑ j, extendedWeights f hf t j • K j) = ∑ i, t i • K (f i) := by
  classical
  calc
    (∑ j, extendedWeights f hf t j • K j) =
        ∑ j ∈ Finset.univ.image f, extendedWeights f hf t j • K j := by
      symm
      apply Finset.sum_subset (Finset.subset_univ _)
      intro j _ hj
      have hj' : j ∉ Set.range f := by
        rintro ⟨i, hi⟩
        exact hj (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, hi⟩)
      simp only [extendedWeights, dite_eq_right hj', body_zero_smul]
    _ = ∑ i, extendedWeights f hf t (f i) • K (f i) :=
      Finset.sum_image (fun i _ j _ h => hf h)
    _ = ∑ i, t i • K (f i) := by simp only [extendedWeights_apply]

theorem volumePolynomial_subtuple {m n : ℕ} (K : Fin n → ConvexBody E)
    (f : Fin m → Fin n) (hf : Function.Injective f) :
    volumePolynomial μ (fun i => K (f i)) =
      MvPolynomial.killCompl hf (volumePolynomial μ K) := by
  apply volumePolynomial_eq_of_eval
  intro t ht
  rw [eval_killCompl f hf, volumePolynomial_eval μ K _
    (extendedWeights_nonnegative f hf t ht), sum_extendedWeights K f hf t]

/-- Merge the first body into the indicated later slot by Minkowski addition. -/
def mergedTuple {d : ℕ} (i : Fin d) (K : Fin (d + 1) → ConvexBody E) :
    Fin d → ConvexBody E := Function.update (fun j => K j.succ) i (K 0 + K i.succ)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem sum_mergedTuple {d : ℕ} (i : Fin d) (K : Fin (d + 1) → ConvexBody E)
    (t : Fin d → ℝ) :
    (∑ j, t j • mergedTuple i K j) = ∑ j, t (mergeIndex i j) • K j := by
  classical
  rw [Fin.sum_univ_succ]
  change (∑ j, t j • mergedTuple i K j) = t i • K 0 + ∑ j, t j • K j.succ
  calc
    (∑ j, t j • mergedTuple i K j) =
        ∑ j, ((if j = i then t i • K 0 else 0) + t j • K j.succ) := by
      apply Finset.sum_congr rfl
      intro j _
      by_cases hji : j = i
      · subst j
        simp [mergedTuple, smul_add]
      · simp [mergedTuple, hji]
    _ = t i • K 0 + ∑ j, t j • K j.succ := by simp [Finset.sum_add_distrib]

theorem volumePolynomial_merge {d : ℕ} (i : Fin d) (K : Fin (d + 1) → ConvexBody E) :
    volumePolynomial μ (mergedTuple i K) =
      MvPolynomial.rename (mergeIndex i) (volumePolynomial μ K) := by
  apply volumePolynomial_eq_of_eval
  intro t ht
  rw [MvPolynomial.eval_rename]
  change MvPolynomial.eval (fun j => t (mergeIndex i j)) (volumePolynomial μ K) =
    μ.real (↑(∑ j, t j • mergedTuple i K j) : Set E)
  rw [volumePolynomial_eval μ K _
    (fun j => ht (mergeIndex i j)), sum_mergedTuple i K t]

/-- Additivity in every argument, proved for arbitrary compact convex bodies.
Together with nonnegative scalar homogeneity this is Minkowski multilinearity. -/
theorem mixedVolume_add {d : ℕ} (K : Fin d → ConvexBody E) (i : Fin d)
    (A B : ConvexBody E) :
    mixedVolume μ (Function.update K i (A + B)) =
      mixedVolume μ (Function.update K i A) + mixedVolume μ (Function.update K i B) := by
  classical
  let L : Fin (d + 1) → ConvexBody E := Fin.cons A (Function.update K i B)
  have hmerged : mergedTuple i L = Function.update K i (A + B) := by
    funext j
    by_cases hj : j = i
    · subst j
      simp only [mergedTuple, Function.update_self, L, Fin.cons_zero, Fin.cons_succ]
    · simp only [mergedTuple, Function.update_of_ne hj, L, Fin.cons_succ]
  have hold : (fun j : Fin d => L j.succ) = Function.update K i B := by
    funext j
    simp only [L, Fin.cons_succ]
  have hnew : (fun j : Fin d => L (replaceIndex i j)) = Function.update K i A := by
    funext j
    by_cases hj : j = i
    · subst j
      simp only [replaceIndex_self, L, Fin.cons_zero, Function.update_self]
    · rw [replaceIndex_of_ne hj]
      simp only [L, Fin.cons_succ, Function.update_of_ne hj]
  have hpoly := volumePolynomial_merge μ i L
  rw [hmerged] at hpoly
  have holdpoly := volumePolynomial_subtuple μ L Fin.succ (Fin.succ_injective d)
  rw [hold] at holdpoly
  have hnewpoly := volumePolynomial_subtuple μ L (replaceIndex i) (replaceIndex_injective i)
  rw [hnew] at hnewpoly
  have holdcoeff : (volumePolynomial μ L).coeff (oldSquarefreeLift d) =
      (volumePolynomial μ (Function.update K i B)).coeff (squarefreeExponent d) := by
    rw [holdpoly, MvPolynomial.coeff_killCompl, oldSquarefreeLift_eq_mapDomain]
  have hnewcoeff : (volumePolynomial μ L).coeff (newSquarefreeLift i) =
      (volumePolynomial μ (Function.update K i A)).coeff (squarefreeExponent d) := by
    rw [hnewpoly, MvPolynomial.coeff_killCompl, newSquarefreeLift_eq_mapDomain]
  simp only [mixedVolume, hpoly, coeff_mergeIndex_squarefree, holdcoeff, hnewcoeff]
  ring

theorem mixedVolume_zero_arg {d : ℕ} (K : Fin d → ConvexBody E) (i : Fin d) :
    mixedVolume μ (Function.update K i 0) = 0 := by
  have h := mixedVolume_add μ K i (0 : ConvexBody E) 0
  rw [zero_add] at h
  linarith

/-- Positive homogeneity in every argument, including scalar zero. -/
theorem mixedVolume_smul {d : ℕ} (K : Fin d → ConvexBody E) (i : Fin d)
    (A : ConvexBody E) {r : ℝ} (hr : 0 ≤ r) :
    mixedVolume μ (Function.update K i (r • A)) =
      r * mixedVolume μ (Function.update K i A) := by
  let f : ℝ → ℝ := fun t => mixedVolume μ (Function.update K i (t • A))
  have hf : Continuous f := by
    apply (continuous_mixedVolume μ d).comp
    apply continuous_pi
    intro j
    by_cases hji : j = i
    · subst j
      simpa only [Function.update_self, Pi.smul_def', id_eq] using
        (continuous_id.smul continuous_const : Continuous (fun r : ℝ => r • A))
    · simpa only [Function.update_of_ne hji] using
        (continuous_const : Continuous (fun _ : ℝ => K j))
  have hf0 : f 0 = 0 := by
    dsimp only [f]
    rw [body_zero_smul, mixedVolume_zero_arg]
  have hadd : ∀ s t : ℝ, 0 ≤ s → 0 ≤ t → f (s + t) = f s + f t := by
    intro s t hs ht
    dsimp only [f]
    rw [body_add_smul A hs ht, mixedVolume_add]
  have h := continuous_nonnegative_additive f hf hf0 hadd hr
  simpa only [f, one_smul] using h

end Generic
end VolumePolynomials

end
end MixedVolumeMultilinear

@[expose] public section HyperbolicForm
noncomputable section

/-!
# The algebraic part of the Alexandrov–Fenchel argument

This proves the reverse Cauchy–Schwarz implication for a symmetric bilinear form
from negativity on one orthogonal hyperplane. It is only an algebraic dependency:
the mixed-volume form must still be constructed and its hyperplane inequality
proved geometrically before applying this to the binary realization theorem.

The reduction is the quadratic-form step used in Shenfeld–van Handel,
*Mixed volumes and the Bochner method*, Lemma 2.9. The proof below is direct
bilinear algebra and does not assume a spectral theorem or a geometric inequality.
-/

namespace VolumePolynomials

open LinearMap

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- Negativity on one orthogonal hyperplane implies negativity on the
orthogonal hyperplane of any vector with positive quadratic value. -/
theorem bilinear_nonpos_on_positive_orthogonal
    (B : LinearMap.BilinForm ℝ E) (hB : ∀ x y, B x y = B y x) (e : E)
    (he : ∀ x, B x e = 0 → B x x ≤ 0)
    {y : E} (hy : 0 < B y y) {x : E} (hxy : B x y = 0) : B x x ≤ 0 := by
  by_contra hx
  have hxpos : 0 < B x x := lt_of_not_ge hx
  let z : E := B y e • x - B x e • y
  have hze : B z e = 0 := by
    simp only [z, LinearMap.BilinForm.sub_left, LinearMap.BilinForm.smul_left]
    ring
  have hzz := he z hze
  have hyx : B y x = 0 := (hB y x).trans hxy
  have hzexp : B z z = (B y e) ^ 2 * B x x + (B x e) ^ 2 * B y y := by
    simp only [z, LinearMap.BilinForm.sub_left, LinearMap.BilinForm.sub_right,
      LinearMap.BilinForm.smul_left, LinearMap.BilinForm.smul_right, hxy, hyx]
    ring
  rw [hzexp] at hzz
  have hterm : 0 ≤ (B x e) ^ 2 * B y y := mul_nonneg (sq_nonneg _) hy.le
  have hye : B y e = 0 := by
    by_contra hne
    have hpos := mul_pos (sq_pos_of_ne_zero hne) hxpos
    linarith
  exact (not_lt_of_ge (he y hye)) hy

/-- The reverse Cauchy–Schwarz inequality, including the zero quadratic-value
boundary case, follows from the one-positive-direction condition. -/
theorem bilinear_reverse_cauchy_schwarz
    (B : LinearMap.BilinForm ℝ E) (hB : ∀ x y, B x y = B y x) (e : E)
    (he : ∀ x, B x e = 0 → B x x ≤ 0)
    (x y : E) (hy : 0 ≤ B y y) : B x x * B y y ≤ (B x y) ^ 2 := by
  rcases hy.eq_or_lt with hyzero | hypos
  · rw [← hyzero, mul_zero]
    exact sq_nonneg _
  · let z : E := B y y • x - B x y • y
    have hzy : B z y = 0 := by
      simp only [z, LinearMap.BilinForm.sub_left, LinearMap.BilinForm.smul_left]
      ring
    have hzz := bilinear_nonpos_on_positive_orthogonal B hB e he hypos hzy
    have hzexp : B z z = B y y * (B x x * B y y - (B x y) ^ 2) := by
      simp only [z, LinearMap.BilinForm.sub_left, LinearMap.BilinForm.sub_right,
        LinearMap.BilinForm.smul_left, LinearMap.BilinForm.smul_right, hB y x]
      ring
    rw [hzexp] at hzz
    by_contra h
    have hpos := mul_pos hypos (sub_pos.mpr (lt_of_not_ge h))
    exact (not_lt_of_ge hzz) hpos

/-- A single positive reference vector is enough to test the hyperplane
condition by its reverse Cauchy–Schwarz inequality. -/
theorem bilinear_hyperplane_iff_reference_inequality
    (B : LinearMap.BilinForm ℝ E) (hB : ∀ x y, B x y = B y x) (e : E)
    (he : 0 < B e e) :
    (∀ x, B x e = 0 → B x x ≤ 0) ↔
      ∀ x, B x x * B e e ≤ (B x e) ^ 2 := by
  constructor
  · intro h x
    exact bilinear_reverse_cauchy_schwarz B hB e h x e he.le
  · intro h x hxe
    have hx := h x
    rw [hxe, zero_pow (by decide : 2 ≠ 0)] at hx
    by_contra hxx
    exact (not_lt_of_ge hx) (mul_pos (lt_of_not_ge hxx) he)

end VolumePolynomials

end
end HyperbolicForm

@[expose] public section PlanarMixedForm

/-! # The actual planar mixed-area form

Mixed area is the normalized coefficient of the genuine volume polynomial.
Brunn--Minkowski proves its reverse Cauchy--Schwarz inequality. Every finite
family of convex bodies then gives a symmetric bilinear form on its real
coefficient space; positivity of coefficients is removed by an explicit shift.
No virtual-body existence or unproved Alexandrov--Fenchel assertion is used.
-/

noncomputable section
open Set MeasureTheory Module LinearMap
open scoped BigOperators Pointwise

namespace VolumePolynomials.PlanarMixedForm

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  (μ : Measure E) [Measure.IsAddHaarMeasure μ]

/-- Mixed volume of the ordered pair of bodies. -/
def mixedArea (A B : ConvexBody E) : ℝ := mixedVolume μ ![A, B]

theorem mixedArea_nonnegative (A B : ConvexBody E) : 0 ≤ mixedArea μ A B :=
  mixedVolume_nonnegative μ _

theorem mixedArea_symm (A B : ConvexBody E) : mixedArea μ A B = mixedArea μ B A := by
  have h := mixedVolume_reindex μ ![A, B] (Equiv.swap (0 : Fin 2) 1)
  have he : (fun i => ![A, B] (Equiv.swap (0 : Fin 2) 1 i)) = ![B, A] := by
    funext i
    fin_cases i <;> simp
  rw [he] at h
  exact h.symm

theorem mixedArea_add_left (A B C : ConvexBody E) :
    mixedArea μ (A + B) C = mixedArea μ A C + mixedArea μ B C := by
  simpa only [mixedArea, Matrix.vecCons, Fin.update_cons_zero] using
    mixedVolume_add μ ![A, C] 0 A B

theorem mixedArea_add_right (A B C : ConvexBody E) :
    mixedArea μ A (B + C) = mixedArea μ A B + mixedArea μ A C := by
  rw [mixedArea_symm μ A, mixedArea_add_left,
    mixedArea_symm μ B A, mixedArea_symm μ C A]

theorem mixedArea_smul_left (A B : ConvexBody E) {r : ℝ} (hr : 0 ≤ r) :
    mixedArea μ (r • A) B = r * mixedArea μ A B := by
  simpa only [mixedArea, Matrix.vecCons, Fin.update_cons_zero] using
    mixedVolume_smul μ ![A, B] 0 A hr

theorem mixedArea_smul_right (A B : ConvexBody E) {r : ℝ} (hr : 0 ≤ r) :
    mixedArea μ A (r • B) = r * mixedArea μ A B := by
  rw [mixedArea_symm, mixedArea_smul_left μ B A hr, mixedArea_symm μ B A]

@[simp] theorem mixedArea_zero_left (A : ConvexBody E) : mixedArea μ 0 A = 0 := by
  simpa only [mixedArea, Matrix.vecCons, Fin.update_cons_zero] using
    mixedVolume_zero_arg μ ![A, A] 0

@[simp] theorem mixedArea_zero_right (A : ConvexBody E) : mixedArea μ A 0 = 0 := by
  rw [mixedArea_symm, mixedArea_zero_left]

theorem mixedArea_translate (A B : ConvexBody E) (v w : E) :
    mixedArea μ (translateBody v A) (translateBody w B) = mixedArea μ A B := by
  have h := mixedVolume_translate μ ![A, B] ![v, w]
  have he : (fun i : Fin 2 => translateBody (![v, w] i) (![A, B] i)) =
      ![translateBody v A, translateBody w B] := by
    funext i
    fin_cases i <;> rfl
  simpa only [he, mixedArea] using h

theorem mixedArea_translate_right (A B : ConvexBody E) (v : E) :
    mixedArea μ A (translateBody v B) = mixedArea μ A B := by
  simpa only [translateBody_zero] using mixedArea_translate μ A B 0 v

@[simp] theorem mixedArea_point_left (v : E) (A : ConvexBody E) :
    mixedArea μ (pointBody v) A = 0 := by
  have h := mixedArea_translate μ (0 : ConvexBody E) A v 0
  rw [translateBody_zero] at h
  change mixedArea μ (pointBody v + 0) A = _ at h
  simpa only [add_zero, mixedArea_zero_left] using h

theorem mixedArea_diagonal (hdim : finrank ℝ E = 2) (A : ConvexBody E) :
    mixedArea μ A A = μ.real (A : Set E) := by
  have he : (![A, A] : Fin 2 → ConvexBody E) = fun _ => A := by
    funext i
    fin_cases i <;> rfl
  simpa only [mixedArea, he] using mixedVolume_diagonal μ hdim A

theorem area_add (hdim : finrank ℝ E = 2) (A B : ConvexBody E) :
    μ.real (A + B : ConvexBody E) =
      μ.real (A : Set E) + 2 * mixedArea μ A B + μ.real (B : Set E) := by
  rw [← mixedArea_diagonal μ hdim, mixedArea_add_left,
    mixedArea_add_right, mixedArea_add_right, mixedArea_symm μ B A,
    mixedArea_diagonal μ hdim, mixedArea_diagonal μ hdim]
  ring

/-- Brunn--Minkowski transported through an actual continuous linear coordinate
equivalence. It applies to every norm on the two-dimensional ambient space and
every specified additive Haar measure. -/
theorem sqrt_area_add (hdim : finrank ℝ E = 2) (A B : ConvexBody E) :
    Real.sqrt (μ.real (A : Set E)) + Real.sqrt (μ.real (B : Set E)) ≤
      Real.sqrt (μ.real (A + B : ConvexBody E)) := by
  let : MeasureSpace E := ⟨μ⟩
  let : Measure.IsAddHaarMeasure (volume : Measure E) :=
    inferInstanceAs (Measure.IsAddHaarMeasure μ)
  let T : E ≃L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    ContinuousLinearEquiv.ofFinrankEq (hdim.trans finrank_euclideanSpace_fin.symm)
  let C := mapBody T.toContinuousLinearMap A
  let D := mapBody T.toContinuousLinearMap B
  let c : ℝ := LinearFrame.volumeFactor T
  have hc : 0 ≤ c := NNReal.coe_nonneg _
  have hscale (K : ConvexBody E) :
      μ.real (K : Set E) = c * volume.real
        (mapBody T.toContinuousLinearMap K : Set (EuclideanSpace ℝ (Fin 2))) := by
    rw [coe_mapBody, ContinuousLinearEquiv.coe_coe]
    exact LinearFrame.realVolume_eq_factor_mul_image T (K : Set E)
  have h := TauCeti.volume_real_rpow_add_volume_real_rpow_le
    (E := EuclideanSpace ℝ (Fin 2)) (by simp) C.nonempty
    D.nonempty
    D.isCompact.measurableSet.nullMeasurableSet (C + D).isCompact.measure_ne_top
  have hexp : (finrank ℝ (EuclideanSpace ℝ (Fin 2)) : ℝ)⁻¹ = 1 / 2 := by simp
  have h' : Real.sqrt (volume.real (C : Set (EuclideanSpace ℝ (Fin 2)))) +
      Real.sqrt (volume.real (D : Set (EuclideanSpace ℝ (Fin 2)))) ≤
      Real.sqrt (volume.real
        ((C + D : ConvexBody (EuclideanSpace ℝ (Fin 2))) :
          Set (EuclideanSpace ℝ (Fin 2)))) := by
    simpa only [hexp, ← Real.sqrt_eq_rpow, ConvexBody.coe_add] using h
  rw [hscale A, hscale B, hscale (A + B), mapBody_add]
  simp only [Real.sqrt_mul hc]
  simpa only [mul_add, C, D] using mul_le_mul_of_nonneg_left h' (Real.sqrt_nonneg c)

/-- The planar Minkowski inequality for literal Haar area and literal mixed area. -/
theorem sqrt_area_mul_le_mixedArea (hdim : finrank ℝ E = 2) (A B : ConvexBody E) :
    Real.sqrt (μ.real (A : Set E)) * Real.sqrt (μ.real (B : Set E)) ≤
      mixedArea μ A B := by
  have h := sqrt_area_add μ hdim A B
  have hs := mul_self_le_mul_self (by positivity :
      0 ≤ Real.sqrt (μ.real (A : Set E)) + Real.sqrt (μ.real (B : Set E))) h
  have hA := Real.sq_sqrt (show 0 ≤ μ.real (A : Set E) from measureReal_nonneg)
  have hB := Real.sq_sqrt (show 0 ≤ μ.real (B : Set E) from measureReal_nonneg)
  have hsum := Real.sq_sqrt (show 0 ≤ μ.real (A + B : ConvexBody E) from measureReal_nonneg)
  have harea := area_add μ hdim A B
  nlinarith

theorem minkowski_squared (hdim : finrank ℝ E = 2) (A B : ConvexBody E) :
    μ.real (A : Set E) * μ.real (B : Set E) ≤ mixedArea μ A B ^ 2 := by
  have h := sqrt_area_mul_le_mixedArea μ hdim A B
  have hs := mul_self_le_mul_self (by positivity :
    0 ≤ Real.sqrt (μ.real (A : Set E)) * Real.sqrt (μ.real (B : Set E))) h
  have he : (Real.sqrt (μ.real (A : Set E)) * Real.sqrt (μ.real (B : Set E))) ^ 2 =
      μ.real (A : Set E) * μ.real (B : Set E) := by
    rw [mul_pow, Real.sq_sqrt measureReal_nonneg, Real.sq_sqrt measureReal_nonneg]
  nlinarith

theorem mixedArea_sum_left {ι : Type*} (s : Finset ι)
    (K : ι → ConvexBody E) (B : ConvexBody E) :
    mixedArea μ (∑ i ∈ s, K i) B = ∑ i ∈ s, mixedArea μ (K i) B := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih => rw [Finset.sum_insert hi, mixedArea_add_left, ih,
      Finset.sum_insert hi]

theorem mixedArea_sum_right {ι : Type*} (s : Finset ι)
    (K : ι → ConvexBody E) (A : ConvexBody E) :
    mixedArea μ A (∑ i ∈ s, K i) = ∑ i ∈ s, mixedArea μ A (K i) := by
  rw [mixedArea_symm, mixedArea_sum_left]
  exact Finset.sum_congr rfl (fun i _ => mixedArea_symm μ (K i) A)

/-- Bilinear form whose matrix consists of the pairwise mixed areas. -/
def form {ι : Type*} [Fintype ι] (K : ι → ConvexBody E) : LinearMap.BilinForm ℝ (ι → ℝ) :=
  Matrix.toBilin'Aux (fun i j => mixedArea μ (K i) (K j))

theorem form_apply {ι : Type*} [Fintype ι] (K : ι → ConvexBody E) (x y : ι → ℝ) :
    form μ K x y = ∑ i, ∑ j, x i * mixedArea μ (K i) (K j) * y j := by
  classical
  exact Matrix.toBilin'_apply _ _ _

@[simp] theorem form_single {ι : Type*} [Fintype ι] [DecidableEq ι]
    (K : ι → ConvexBody E) (i j : ι) :
    form μ K (Pi.single i 1) (Pi.single j 1) = mixedArea μ (K i) (K j) :=
  Matrix.toBilin'Aux_single _ _ _

theorem form_one_positive_of_entry {ι : Type*} [Fintype ι]
    (K : ι → ConvexBody E) (i j : ι) (hij : 0 < mixedArea μ (K i) (K j)) :
    0 < form μ K (fun _ : ι => (1 : ℝ)) (fun _ : ι => (1 : ℝ)) := by
  classical
  rw [form_apply]
  simp only [one_mul, mul_one]
  have hrow : mixedArea μ (K i) (K j) ≤ ∑ k, mixedArea μ (K i) (K k) :=
    Finset.single_le_sum (s := Finset.univ)
      (f := fun k : ι => mixedArea μ (K i) (K k))
      (fun k _ => mixedArea_nonnegative μ (K i) (K k)) (Finset.mem_univ j)
  have hsum : (∑ k, mixedArea μ (K i) (K k)) ≤
      ∑ l, ∑ k, mixedArea μ (K l) (K k) :=
    Finset.single_le_sum (s := Finset.univ)
      (f := fun l : ι => ∑ k, mixedArea μ (K l) (K k))
      (fun l _ => Finset.sum_nonneg (fun k _ =>
        mixedArea_nonnegative μ (K l) (K k))) (Finset.mem_univ i)
  exact hij.trans_le (hrow.trans hsum)

theorem form_symmetric {ι : Type*} [Fintype ι] (K : ι → ConvexBody E)
    (x y : ι → ℝ) : form μ K x y = form μ K y x := by
  simp only [form_apply]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [mixedArea_symm μ (K j) (K i)]
  ring

theorem form_eq_mixedArea {ι : Type*} [Fintype ι] (K : ι → ConvexBody E)
    (x y : ι → ℝ) (hx : ∀ i, 0 ≤ x i) (hy : ∀ i, 0 ≤ y i) :
    form μ K x y = mixedArea μ (∑ i, x i • K i) (∑ i, y i • K i) := by
  rw [form_apply, mixedArea_sum_left]
  apply Finset.sum_congr rfl
  intro i _
  rw [mixedArea_smul_left μ _ _ (hx i), mixedArea_sum_right, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [mixedArea_smul_right μ _ _ (hy j)]
  ring

theorem form_one_one {ι : Type*} [Fintype ι] (K : ι → ConvexBody E) :
    form μ K (fun _ => 1) (fun _ => 1) = mixedArea μ (∑ i, K i) (∑ i, K i) := by
  simpa only [one_smul] using
    form_eq_mixedArea μ K (fun _ => 1) (fun _ => 1) (fun _ => zero_le_one)
      (fun _ => zero_le_one)

/-- The one-positive-direction property in the complete real coefficient space.
All signed vectors are covered by shifting them into the nonnegative orthant. -/
theorem form_nonpositive_on_orthogonal {ι : Type*} [Fintype ι]
    (hdim : finrank ℝ E = 2) (K : ι → ConvexBody E)
    (hpositive : 0 < form μ K (fun _ => 1) (fun _ => 1))
    (x : ι → ℝ) (hx : form μ K x (fun _ => 1) = 0) :
    form μ K x x ≤ 0 := by
  classical
  let t : ℝ := ∑ i, |x i|
  let e : ι → ℝ := fun _ => 1
  let y : ι → ℝ := x + t • e
  have hy (i : ι) : 0 ≤ y i := by
    have hi : |x i| ≤ t := Finset.single_le_sum (fun j _ => abs_nonneg (x j))
      (Finset.mem_univ i)
    dsimp only [y, e, Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_one]
    linarith [neg_abs_le (x i)]
  have he : ∀ i, 0 ≤ e i := fun _ => zero_le_one
  have h := minkowski_squared μ hdim (∑ i, y i • K i) (∑ i, e i • K i)
  rw [← mixedArea_diagonal μ hdim, ← mixedArea_diagonal μ hdim,
    ← form_eq_mixedArea μ K y y hy hy, ← form_eq_mixedArea μ K e e he he,
    ← form_eq_mixedArea μ K y e hy he] at h
  have hex : form μ K e x = 0 := (form_symmetric μ K e x).trans hx
  have hxe : form μ K x e = 0 := hx
  simp only [y, LinearMap.BilinForm.add_left, LinearMap.BilinForm.add_right,
    LinearMap.BilinForm.smul_left, LinearMap.BilinForm.smul_right, hxe, hex, mul_zero, zero_add,
      add_zero] at h
  have hprod : form μ K x x * form μ K e e ≤ 0 := by nlinarith
  by_contra hxx
  exact (not_lt_of_ge hprod) (mul_pos (lt_of_not_ge hxx) hpositive)

/-- The planar Alexandrov--Fenchel inequality for every real coefficient vector
and every vector with nonnegative quadratic value. -/
theorem form_reverse_cauchy_schwarz {ι : Type*} [Fintype ι]
    (hdim : finrank ℝ E = 2) (K : ι → ConvexBody E)
    (hpositive : 0 < form μ K (fun _ => 1) (fun _ => 1))
    (x y : ι → ℝ) (hy : 0 ≤ form μ K y y) :
    form μ K x x * form μ K y y ≤ form μ K x y ^ 2 :=
  bilinear_reverse_cauchy_schwarz (form μ K) (form_symmetric μ K) (fun _ => 1)
    (form_nonpositive_on_orthogonal μ hdim K hpositive) x y hy

end VolumePolynomials.PlanarMixedForm

namespace VolumePolynomials

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- Ordinary Cauchy--Schwarz on the negative orthogonal hyperplane, including
null directions. -/
theorem bilinear_negative_cauchy_schwarz (B : LinearMap.BilinForm ℝ V)
    (hB : ∀ x y, B x y = B y x) (e : V)
    (hneg : ∀ x, B x e = 0 → B x x ≤ 0)
    (x y : V) (hx : B x e = 0) (hy : B y e = 0) :
    B x y ^ 2 ≤ B x x * B y y := by
  have hyy := hneg y hy
  have hquad (r : ℝ) : B x x + 2 * r * B x y + r ^ 2 * B y y ≤ 0 := by
    have hz : B (x + r • y) e = 0 := by
      simp only [LinearMap.BilinForm.add_left, LinearMap.BilinForm.smul_left, hx, hy, mul_zero,
        add_zero]
    have h := hneg (x + r • y) hz
    simp only [LinearMap.BilinForm.add_left, LinearMap.BilinForm.add_right,
      LinearMap.BilinForm.smul_left, LinearMap.BilinForm.smul_right, hB y x] at h
    nlinarith
  rcases hyy.eq_or_lt with hzero | hstrict
  · have hxy : B x y = 0 := by
      by_contra hne
      have h := hquad ((1 - B x x) / (2 * B x y))
      rw [hzero] at h
      have he : B x x + 2 * ((1 - B x x) / (2 * B x y)) * B x y = 1 := by
        field_simp [hne]
        ring
      nlinarith
    rw [hxy, hzero]
    simp
  · have h := hquad (-B x y / B y y)
    have he : B x x + 2 * (-B x y / B y y) * B x y +
        (-B x y / B y y) ^ 2 * B y y =
        (B x x * B y y - B x y ^ 2) / B y y := by
      field_simp [ne_of_lt hstrict]
      ring
    rw [he] at h
    have hn : 0 ≤ B x x * B y y - B x y ^ 2 := by
      by_contra hnum
      exact (not_lt_of_ge h) (div_pos_of_neg_of_neg (lt_of_not_ge hnum) hstrict)
    linarith

end VolumePolynomials

end
end PlanarMixedForm

end Papers.HeineShephard
