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

public import Papers.HeineShephard.Five.FaceUnits
public import Papers.HeineShephard.Five.Sums
public import Papers.HeineShephard.Five.VariationSteps

/-!
# Reduction to face volumes

For each term of the mixed area formula, repeatedly apply the same
formula to its remaining mixed volume. Each step removes a copy of Y
and introduces one variable and a nonnegative factor. The final tuple
consists solely of copies of a projected face of P. This proof works
without putting the two normal fans in general position.
-/

@[expose] public section

noncomputable section

namespace Papers.HeineShephard.Comparison

open VolumePolynomials BodySupport PolytopeGeometry Finset
open Set MeasureTheory Module
open scoped Pointwise Topology

variable {n d : ℕ} {Q : Fan d} (K : Fin n → Body d) {u : Normal d}

section LastFace

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasureSpace E] [BorelSpace E]
  [Measure.IsAddHaarMeasure (volume : Measure E)]

private theorem last_face {F : Q.Face} {T : Space d →L[ℝ] E} (hi : Set.InjOn T F.directions)
    {a : Fin n → ℕ} (ha : (∑ i, a i) + finrank ℝ E + 1 = d) (hu : u ∈ F.cone) :
    Generated Q K (fun x P => power a x * supportGap (weightedSum K x) P u *
      volume.real (F.projected T P : Set E)) := by
  by_cases hd : finrank ℝ F.directions = finrank ℝ E
  · have hs : (∑ i, a i) = F.j - 1 := by unfold Fan.Face.j; omega
    obtain ⟨c, hc, hv⟩ := Fan.Face.projected_volume volume hi hd
    refine ((Generated.monomial F hs hu).scale hc.le).congr ?_
    intro x _ P hP
    rw [hv P hP]
    ring
  · refine Generated.zero.congr ?_
    intro x _ P hP
    rw [Fan.Face.projected_zero volume hi hd hP, mul_zero]

end LastFace

/-- The remaining k copies of Y are removed one at a time. The current
projection is injective on the directions of the current face. The original
normal, at which we evaluate the support difference, stays in its cone. -/
theorem descend_mixed (k : ℕ) :
    ∀ {m : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
      [MeasureSpace E] [BorelSpace E] [Measure.IsAddHaarMeasure (volume : Measure E)]
      {F : Q.Face} {T : Space d →L[ℝ] E} {a : Fin n → ℕ} (A : Fin n → ConvexBody E),
      finrank ℝ E = m → k ≤ m → (∑ i, a i) + m + 1 = d →
      (∀ i, IsFiniteHull (A i : Set E)) → Set.InjOn T F.directions → u ∈ F.cone →
      Generated Q K (fun x P => power a x * supportGap (weightedSum K x) P u *
        mixedVolume volume (blend m k (combination A x) (F.projected T P))) := by
  induction k with
  | zero =>
    intro m E _ _ _ _ _ _ F T a A hm _ ha _ hi hu
    simp only [blend_zero, mixedVolume_diagonal volume hm]
    exact last_face K hi (hm.symm ▸ ha) hu
  | succ k ih =>
    intro m E _ _ _ _ _ _ F T a A hm hk ha hf hi hu
    cases m with
    | zero => omega
    | succ m =>
      have : Nontrivial E := finrank_pos_iff.mp (by omega : 0 < finrank ℝ E)
      obtain ⟨R, hR, h0, hA, hB⟩ := common_reference A (F.projected T Q.body) hf
        (F.projected_finite T)
      obtain ⟨D⟩ := frame_exists hR h0
      choose p hp using fun j => (A j).nonempty
      let term (i : Fin D.facets.count) (j : Fin n) (x : Fin n → ℝ) (P : Body d) : ℝ :=
        D.factor m i * (support (A j) (D.facets.normal i) - D.facets.normal i (p j)) *
        (power (a + Pi.single j 1) x * supportGap (weightedSum K x) P u *
          mixedVolume (kernelMeasure (D.facets.normal i))
            (blend m k
              (combination (fun l => kernelBody (A l) (D.facets.normal i) (D.v i) (D.unit i)) x)
              (kernelBody (F.projected T P) (D.facets.normal i) (D.v i) (D.unit i))))
      have gen (i : Fin D.facets.count) (j : Fin n) : Generated Q K (term i j) := by
        let w := D.facets.normal i
        let B (l : Fin n) := kernelBody (A l) w (D.v i) (D.unit i)
        obtain ⟨G, S, hG, hS, he⟩ := F.descend hi w (D.v i) (D.unit i)
        have hdim : finrank ℝ (LinearMap.ker w.toLinearMap) = m :=
          Nat.succ.inj ((LinearFrame.finrank_kernel_add_one w (D.v i) (D.unit i)).trans hm)
        have hb (l : Fin n) : IsFiniteHull (B l : Set (LinearMap.ker w.toLinearMap)) :=
          kernelBody_isFiniteHull _ (hf l) _ _ _
        have hsum : (∑ l, (a + Pi.single j 1 : Fin n → ℕ) l) + m + 1 = d := by
          rw [power_sum_one]
          omega
        have hcone : u ∈ G.cone := hG.trans hu
        let : MeasureSpace (LinearMap.ker w.toLinearMap) := ⟨kernelMeasure w⟩
        let : Measure.IsAddHaarMeasure (volume : Measure (LinearMap.ker w.toLinearMap)) :=
          kernelMeasure_isAddHaarMeasure w
        have hg := ih B hdim (by omega) hsum hb hS hcone
        refine (hg.scale (mul_nonneg (D.factor_nonneg m i)
          (sub_nonneg.mpr (le_support (A j) w (hp j))))).congr ?_
        intro x _ P hP
        rw [← he P hP]
        rfl
      refine (Generated.sum univ (fun i x P => ∑ j, term i j x P)
        (fun i _ => Generated.sum univ (term i) fun j _ => gen i j)).congr ?_
      intro x hx P hP
      rw [D.step h0 p hA (hB.trans (F.projected_summand T hP)) hx m k, mul_sum]
      refine sum_congr rfl fun i _ => ?_
      rw [mul_sum]
      refine sum_congr rfl fun j _ => ?_
      unfold term
      rw [power_add_one]
      ring

end Papers.HeineShephard.Comparison

end
