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

public import Papers.HeineShephard.VolumePolynomial.HigherLiftConverse

/-!
# Raising the degree in a distinguished variable

Lemma 4.3 is stated here for functions of the remaining weights. This avoids
choosing exponents for the zero polynomial or forming coefficients of negative
degree when `d = 1`. The bridge to the ordinary coefficient space uses literal
equality on the full nonnegative orthant.
-/

namespace Papers.HeineShephard

@[expose] public section

noncomputable section

open Set MeasureTheory Module
open scoped Pointwise

namespace VolumePolynomials.QuadraticLift

open SimplexCoordinates SimplexCone ConvexFibers FiberVolume HigherLift

variable {n d k : ℕ}

/-- A realization with the weight of the first summand singled out. -/
def Represented (d : ℕ) (f : ℝ → (Fin n → ℝ) → ℝ) : Prop :=
  ∃ (A : Body d) (L : Fin n → Body d), ∀ (t : Fin n → ℝ), (∀ i, 0 ≤ t i) →
    ∀ x : ℝ, 0 ≤ x → bodyVolume (x • A + weightedSum L t) = f x t

theorem mem_volumeLocus_iff {c : Coefficients (n + 1) d}
    {f : ℝ → (Fin n → ℝ) → ℝ}
    (h : ∀ (x : ℝ) (t : Fin n → ℝ), evaluate c (Fin.cons x t) = f x t) :
    c ∈ VolumeLocus (n + 1) d ↔ Represented d f := by
  constructor
  · rintro ⟨K, hK⟩
    refine ⟨K 0, fun i => K i.succ, ?_⟩
    intro t ht x hx
    have hu : ∀ i, 0 ≤ (Fin.cons x t : Fin (n + 1) → ℝ) i := by
      intro i
      cases i using Fin.cases with
      | zero => exact hx
      | succ i => exact ht i
    rw [← h, hK _ hu]
    simp only [volumeFunction, weightedSum, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ]
  · rintro ⟨A, L, hL⟩
    refine ⟨Fin.cons A L, ?_⟩
    intro u hu
    have he := h (u 0) (fun i => u i.succ)
    rw [show (Fin.cons (u 0) (fun i => u i.succ) : Fin (n + 1) → ℝ) = u from
      Fin.cons_self_tail u] at he
    rw [he, ← hL _ (fun i => hu i.succ) _ (hu 0)]
    simp only [volumeFunction, weightedSum, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ]

section Product

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasureSpace E] [BorelSpace E]
    [Measure.IsAddHaarMeasure (volume : Measure E)]

/-- Absorb both a common positive multiplier and the change of Haar measure. -/
theorem of_product (hd : 0 < d) (hdim : finrank ℝ E = d)
    {f : ℝ → (Fin n → ℝ) → ℝ}
    (C : ConvexBody E) (B : Fin n → ConvexBody E) {c : ℝ} (hc : 0 < c)
    (h : ∀ t : Fin n → ℝ, (∀ i, 0 ≤ t i) → ∀ x : ℝ, 0 ≤ x →
      volume.real ((x • C + ∑ i, t i • B i : ConvexBody E) : Set E) = c * f x t) :
    Represented d f := by
  let T : E ≃L[ℝ] Space d := (LinearEquiv.ofFinrankEq E (Space d)
    (by simpa [Space] using hdim)).toContinuousLinearEquiv
  let J : ℝ := LinearFrame.volumeFactor T
  have hJ : 0 < J := by exact_mod_cast LinearFrame.volumeFactor_pos T
  let r := (J / c) ^ ((d : ℝ)⁻¹)
  have hr : 0 ≤ r := Real.rpow_nonneg (div_pos hJ hc).le _
  let M := T.toContinuousLinearMap
  refine ⟨r • mapBody M C, fun i => r • mapBody M (B i), ?_⟩
  intro t ht x hx
  have hsum : weightedSum (fun i => mapBody M (B i)) t = mapBody M (∑ i, t i • B i) := by
    rw [show mapBody M (∑ i, t i • B i) = ∑ i, mapBody M (t i • B i) from
      map_sum (mapBodyHom M) _ _]
    simp only [weightedSum, mapBody_smul]
  rw [weightedSum_smul r (fun i => mapBody M (B i)), smul_comm x r,
    ← smul_add, bodyVolume_smul _ hr, hsum, ← mapBody_smul, ← mapBody_add]
  have hvol := LinearFrame.realVolume_eq_factor_mul_image T
    ((x • C + ∑ i, t i • B i : ConvexBody E) : Set E)
  rw [h t ht x hx] at hvol
  change c * f x t = J * bodyVolume (mapBody M (x • C + ∑ i, t i • B i)) at hvol
  rw [show r ^ d = J / c from Real.rpow_inv_natCast_pow (div_pos hJ hc).le hd.ne',
    div_mul_eq_mul_div, ← hvol, mul_div_cancel_left₀ _ hc.ne']

end Product

/-- Only the linear and quadratic terms of the distinguished summand
need the two moments of the simplex height. -/
theorem cone_integral (k : ℕ) (A L : Body d) (g h j x : ℝ) (hx : 0 ≤ x)
    (he : ∀ z : ℝ, 0 ≤ z → bodyVolume (z • A + L) = g + z * h + z ^ 2 * j) :
    (∫ y in simplex k, bodyVolume (x • fiberBody (coneBody A k) y + L)) =
      volume.real (simplex k) * (g + x * h + correction k * x ^ 2 * j) := by
  have hρ : IntegrableOn (coneHeight : Space k → ℝ) (simplex k) :=
    (continuous_coneHeight k).continuousOn.integrableOn_compact (simplex_compact k)
  have h₂ : IntegrableOn (fun y : Space k => coneHeight y ^ 2) (simplex k) :=
    ((continuous_coneHeight k).pow 2).continuousOn.integrableOn_compact (simplex_compact k)
  have h₀ : IntegrableOn (fun _ : Space k => g) (simplex k) :=
    integrableOn_const (simplex_compact k).measure_ne_top
  calc
    _ = ∫ y in simplex k, g + (x * h) * coneHeight y + (x ^ 2 * j) * coneHeight y ^ 2 := by
      apply setIntegral_congr_fun (simplex_compact k).measurableSet
      intro y hy
      dsimp only
      rw [cone_fiberBody A k hy, smul_smul, he _ (mul_nonneg hx (coneHeight_nonnegative hy))]
      ring
    _ = _ := by
      rw [integral_add (f := fun y : Space k => g + (x * h) * coneHeight y)
        (h₀.add (hρ.const_mul (x * h))) (h₂.const_mul (x ^ 2 * j)),
        integral_add h₀ (hρ.const_mul (x * h)), setIntegral_const, integral_const_mul,
        integral_const_mul, integral_coneHeight, integral_coneHeight_sq, smul_eq_mul]
      unfold correction
      ring

variable {G H J : (Fin n → ℝ) → ℝ}

/-- The middle expression of Lemma 4.3. -/
def lifted (k : ℕ) (G H J : (Fin n → ℝ) → ℝ) (x : ℝ) (t : Fin n → ℝ) : ℝ :=
  x ^ k * (G t + x * H t + correction k * x ^ 2 * J t)

/-- First implication of Lemma 4.3, for an arbitrary number of remaining summands. -/
theorem raise_degree (hk : 0 < k)
    (h : Represented d (fun x t => G t + x * H t + x ^ 2 * J t)) :
    Represented (d + k) (lifted k G H J) := by
  obtain ⟨A, L, hL⟩ := h
  refine of_product (by omega) (by simp [finrank_prod, Space]) (coneBody A k)
    (fun i => embedBody (L i)) (simplex_volume_pos k) ?_
  intro t ht x hx
  have he : (∑ i, t i • embedBody (U := Space k) (L i)) = embedBody (weightedSum L t) := by
    let M := ContinuousLinearMap.inl ℝ (Space d) (Space k)
    have hsum : mapBody M (weightedSum L t) = ∑ i, mapBody M (t i • L i) :=
      map_sum (mapBodyHom M) _ _
    simpa only [M, embedBody, mapBody_smul] using hsum.symm
  rw [he, realVolume_scaled_sum (by simpa [Space] using hk) _ _ hx, cone_projection]
  have hinner := cone_integral k A (weightedSum L t) (G t) (H t) (J t) x hx (hL t ht)
  change (∫ y in simplex k, volume.real
    ((x • fiberBody (coneBody A k) y + weightedSum L t : Body d) : Set (Space d))) = _ at hinner
  rw [hinner, show finrank ℝ (Space k) = k by simp [Space]]
  unfold lifted
  ring

end VolumePolynomials.QuadraticLift

end

end

end Papers.HeineShephard
