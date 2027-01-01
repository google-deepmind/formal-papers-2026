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

public import Papers.HeineShephard.Four.LiftAverage

/-!
# The general lifting lemma

The proof allows an arbitrary finite list of remaining summands. In particular
the other variables can be absent, and their joint span can have dimension
strictly less than the degree of the original polynomial.
-/

namespace Papers.HeineShephard

@[expose] public section

noncomputable section

open Set MeasureTheory Module
open scoped Pointwise

namespace VolumePolynomials.QuadraticLift

open ConvexFibers FiberVolume PlanarExtrusion HigherLift

variable {n d k : ℕ} {G H J : (Fin n → ℝ) → ℝ}

private theorem descend_in {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasureSpace E] [BorelSpace E]
    [Measure.IsAddHaarMeasure (volume : Measure E)]
    (hd : 0 < d) {e : ℕ} (he : finrank ℝ E + e = d)
    (K : Body (d + k)) (L : Fin n → Body (d + k))
    (hK : (0 : Space (d + k)) ∈ K) (hL : ∀ i, (0 : Space (d + k)) ∈ L i)
    (hp : 0 < bodyVolume (K + ∑ i, L i))
    (h : ∀ t : Fin n → ℝ, (∀ i, 0 ≤ t i) → ∀ x : ℝ, 0 ≤ x →
      bodyVolume (x • K + weightedSum L t) = lifted k G H J x t)
    (hV : finrank ℝ (linearHull (∑ i, L i)) ≤ d)
    (hH : finrank ℝ (linearHull K) ≤ finrank ℝ E + k)
    (hav : ∀ C : ConvexBody (E × Space k), 0 < volume.real (projection C) →
      (0 : E × Space k) ∈ C →
      (finrank ℝ (linearHull K) = finrank ℝ E + k → linearHull C = ⊤) →
      ∃ (A : ConvexBody E) (τ : ℝ), 1 ≤ τ ∧ Replaces e C A τ) :
    ∃ τ : ℝ, 1 ≤ τ ∧ Represented d (fun x t => G t + x * H t + τ * x ^ 2 * J t) := by
  have he' : finrank ℝ E + finrank ℝ (Space e) = d := by simpa [Space] using he
  obtain ⟨C, B, r, hr, hZ, hc, hfull, hs⟩ := slices K L hK hL hp h hV hH he'
  obtain ⟨A, τ, hτ, ha⟩ := hav C hZ hc hfull
  refine ⟨τ, hτ, of_product hd (finrank_prod.trans he') (embedBody A) B
    (inv_pos.mpr (mul_pos hr hZ)) ?_⟩
  intro t ht x hx
  have hv := ha (∑ i, t i • B i) r (G t) (H t) (J t) (hs t ht) x hx
  rw [← hv, inv_mul_cancel_left₀ (mul_pos hr hZ).ne', sliceVolume,
    add_comm (x • embedBody (U := Space e) A)]
  simp only [embedBody, mapBody_smul]

/-- Second implication of Lemma 4.3. The loss is a single scalar independent
of both the distinguished variable and the other weights. -/
theorem lower_degree (hd : 0 < d) (h : Represented (d + k) (lifted k G H J)) :
    ∃ τ : ℝ, 1 ≤ τ ∧ Represented d (fun x t => G t + x * H t + τ * x ^ 2 * J t) := by
  obtain ⟨K, L, hK, hL, h⟩ := centered h
  rcases (bodyVolume_nonneg (K + ∑ i, L i)).eq_or_lt with hz | hp
  · exact ⟨1, le_rfl, by simpa only [one_mul] using of_null_total hd K L h hz.symm⟩
  have hs : (0 : Space (d + k)) ∈ ∑ i, L i :=
    (mem_sum_body L 0).mpr ⟨fun _ => 0, hL, Finset.sum_const_zero⟩
  have he (x : ℝ) (hx : 0 ≤ x) :
      bodyVolume (x • K + ∑ i, L i) =
        x ^ k * (G 1 + x * H 1 + correction k * J 1 * x ^ 2) := by
    have hu := h (fun _ => 1) (fun _ => zero_le_one) x hx
    rw [weightedSum_one, lifted] at hu
    change bodyVolume (x • K + ∑ i, L i) =
      x ^ k * (G 1 + x * H 1 + correction k * x ^ 2 * J 1) at hu
    rw [hu]
    ring
  obtain ⟨hU, hV⟩ := dimension_bounds K _ hK hs hp he
  by_cases hm : finrank ℝ (linearHull K) ≤ 1 + k
  · have h₁ : finrank ℝ (Space 1) = 1 := by simp [Space]
    apply descend_in (E := Space 1) hd (e := d - 1) (by omega) K L hK hL hp h hV (by omega)
    intro C hZ _ _
    obtain ⟨A, ha⟩ := line_average (d - 1) C hZ
    exact ⟨A, 1, le_rfl, ha⟩
  · have hd' := Submodule.finrank_le (linearHull K)
    rw [show finrank ℝ (Space (d + k)) = d + k by simp [Space]] at hd'
    have h₂ := plane_rank
    apply descend_in (E := Plane) hd (e := d - 2) (by omega) K L hK hL hp h hV (by omega)
    intro C hZ hc hfull
    exact plane_average _ C hZ hc (hfull (by omega))

/-- Lemma 4.3, both implications. The distinguished variable has index zero.
The number `n` counts all remaining variables. -/
theorem lemma_4_3 (hd : 0 < d) (hk : 0 < k) (G H J : (Fin n → ℝ) → ℝ) :
    (Represented d (fun x t => G t + x * H t + x ^ 2 * J t) →
      Represented (d + k) (lifted k G H J)) ∧
    (Represented (d + k) (lifted k G H J) →
      ∃ τ : ℝ, 1 ≤ τ ∧ Represented d (fun x t => G t + x * H t + τ * x ^ 2 * J t)) :=
  ⟨raise_degree hk, lower_degree hd⟩

/-- Lemma 4.3, last sentence. -/
theorem linear_iff (hd : 0 < d) (hk : 0 < k) (G H : (Fin n → ℝ) → ℝ) :
    Represented d (fun x t => G t + x * H t) ↔
      Represented (d + k) (fun x t => x ^ k * (G t + x * H t)) := by
  have h := lemma_4_3 hd hk G H 0
  have hz : lifted k G H 0 = fun x t => x ^ k * (G t + x * H t) := by
    funext x t
    simp [lifted]
  simp only [hz, Pi.zero_apply, mul_zero, add_zero] at h
  exact ⟨h.1, fun he => (h.2 he).choose_spec.2⟩

end VolumePolynomials.QuadraticLift

end

end

end Papers.HeineShephard
