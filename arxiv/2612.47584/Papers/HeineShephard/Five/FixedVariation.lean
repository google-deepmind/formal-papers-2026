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

public import Papers.HeineShephard.Five.Summands
public import Papers.HeineShephard.VolumePolynomial.MixedSupportOperator

/-!
# Mixed volumes on a fixed list of rays

Adjoin a reference polytope to a tuple of summands and then set its
coefficient to zero. The first-variation identity for this enlarged tuple
uses the rays of the reference polytope, independently of the summands.
The other bodies may be lower-dimensional, and the tuple may be empty.
-/

@[expose] public section

noncomputable section

namespace Papers.HeineShephard.Comparison

open VolumePolynomials BodySupport PolytopeGeometry
open Set MeasureTheory Module MvPolynomial
open scoped Pointwise Topology

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {m : ℕ}

omit [FiniteDimensional ℝ E] in
theorem support_combination (K : Fin m → ConvexBody E) (u : E →L[ℝ] ℝ)
    {t : Fin m → ℝ} (ht : ∀ i, 0 ≤ t i) :
    support (∑ i, t i • K i) u = ∑ i, t i * support (K i) u := by
  have hz : support (0 : ConvexBody E) u = 0 := by
    have h := support_add (0 : ConvexBody E) 0 u
    rw [zero_add] at h
    linarith
  suffices ∀ s : Finset (Fin m), support (∑ i ∈ s, t i • K i) u =
      ∑ i ∈ s, t i * support (K i) u from this _
  intro s
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty, hz]
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi, BodySupport.support_add, ih,
      BodySupport.support_smul _ _ (ht i)]

theorem kernel_combination (K : Fin m → ConvexBody E) (u : E →L[ℝ] ℝ) (v : E) (hv : u v = 1)
    {t : Fin m → ℝ} (ht : ∀ i, 0 ≤ t i) :
    kernelBody (∑ i, t i • K i) u v hv = ∑ i, t i • kernelBody (K i) u v hv := by
  have hz : kernelBody (0 : ConvexBody E) u v hv = 0 := by
    apply ConvexBody.ext
    change LinearFrame.kernelPart u v hv '' u.toExposed {(0 : E)} =
      {(0 : LinearMap.ker u.toLinearMap)}
    rw [PolytopeFaces.exposed_singleton, Set.image_singleton, map_zero]
  suffices ∀ s : Finset (Fin m), kernelBody (∑ i ∈ s, t i • K i) u v hv =
      ∑ i ∈ s, t i • kernelBody (K i) u v hv from this _
  intro s
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty, hz]
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi, PolyhedralSupport.kernelBody_add, ih]
    rcases (ht i).eq_or_lt with he | hp
    · rw [← he, body_zero_smul, body_zero_smul, hz]
    · rw [PolyhedralSupport.kernelBody_smul _ _ _ _ hp]

theorem kernel_translate (K : ConvexBody E) (u : E →L[ℝ] ℝ) (v : E) (hv : u v = 1) (p : E) :
    kernelBody (translateBody p K) u v hv =
      translateBody (LinearFrame.kernelPart u v hv p) (kernelBody K u v hv) := by
  rw [translateBody, PolyhedralSupport.kernelBody_add, translateBody]
  congr 1
  apply ConvexBody.ext
  change LinearFrame.kernelPart u v hv '' u.toExposed {p} = {_}
  rw [PolytopeFaces.exposed_singleton, Set.image_singleton]

/-- The irredundant list for a reference polytope stays irredundant after
adjoining any family of its summands. -/
private def enlarge {R : ConvexBody E}
    (D : FixedFacets fun _ : Fin 1 => (R : Set E))
    (K : Fin m → ConvexBody E) (hK : ∀ i, IsSummand R (K i)) :
    FixedFacets fun j => ((Fin.cons R K : Fin (m + 1) → ConvexBody E) j : Set E) where
  count := D.count
  normal := D.normal
  normal_ne_zero := D.normal_ne_zero
  positive_ray_injective := D.positive_ray_injective
  body_eq := by
    intro t ht
    let B : Fin (m + 1) → ConvexBody E := Fin.cons R K
    have hs : ∀ i, IsSummand R (B i) := fun i => Fin.cases (.self _) hK i
    have hd : ∀ x : E, x ∈ R ↔ ∀ i, D.normal i x ≤ support R (D.normal i) := by
      have h := D.body_eq (fun _ => 1) (fun _ => one_pos)
      simp only [Fin.sum_univ_one, one_smul, one_mul] at h
      exact fun x => Set.ext_iff.mp h x
    have hp : ∀ i, 0 ≤ t i := fun i => (ht i).le
    have h := IsSummand.weighted hs hp
    have he : (∑ i, t i • (B i : Set E)) = (↑(∑ i, t i • B i) : Set E) := by
      simp only [coe_sum_body, ConvexBody.coe_smul]
    change (∑ i, t i • (B i : Set E)) =
      {x | ∀ j, D.normal j x ≤ ∑ i, t i * support (B i) (D.normal j)}
    rw [he]
    ext x
    exact (h.display hd x).trans (forall_congr' fun j => by rw [support_combination B _ hp])
  strict_face_point := by
    intro i
    obtain ⟨x, hx, hx'⟩ := D.strict_face_point i
    simp only [Fin.sum_univ_one] at hx hx'
    choose y hy hy' using fun j => exists_support (K j) (D.normal i)
    refine ⟨x + ∑ j, y j, ?_, ?_⟩
    · rw [map_add, map_sum, Fin.sum_univ_succ, Fin.cons_zero]
      simp only [Fin.cons_succ, hx, hy']
      rfl
    · intro l hl
      rw [map_add, map_sum, Fin.sum_univ_succ, Fin.cons_zero]
      exact add_lt_add_of_lt_of_le (hx' l hl)
        (Finset.sum_le_sum fun j _ => le_support (K j) (D.normal l) (hy j))

variable [MeasureSpace E] [BorelSpace E] [Measure.IsAddHaarMeasure (volume : Measure E)]

private theorem eval_drop_reference (A R : ConvexBody E)
    (K : Fin m → ConvexBody E) {t : Fin m → ℝ} (ht : ∀ i, 0 ≤ t i) :
    eval t (firstVariableCoefficient (volumePolynomial volume (Fin.cons A K))) =
      eval (Fin.cons (0 : ℝ) t)
        (firstVariableCoefficient (volumePolynomial volume (Fin.cons A (Fin.cons R K)))) := by
  have ht' : ∀ i, 0 ≤ (Fin.cons (0 : ℝ) t : Fin (m + 1) → ℝ) i :=
    fun i => Fin.cases le_rfl ht i
  apply eval_firstVariableCoefficient_eq_of_volume_derivative volume A K t ht
  have h := (hasDerivAt_eval_firstVariableCoefficient
    (volumePolynomial volume (Fin.cons A (Fin.cons R K))) (Fin.cons 0 t)).hasDerivWithinAt
    (s := Ioi (0 : ℝ))
  have he (s : ℝ) (hs : 0 ≤ s) :
      eval (Fin.cons s (Fin.cons (0 : ℝ) t))
          (volumePolynomial volume (Fin.cons A (Fin.cons R K))) =
        volume.real ((↑(∑ i, t i • K i) : Set E) + s • (A : Set E)) := by
    rw [volumePolynomial_eval_cons volume _ _ _ ht' hs, Fin.sum_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ, body_zero_smul, zero_add]
  exact h.congr (fun s hs => (he s hs.le).symm) (he 0 le_rfl).symm

variable [Nontrivial E] {R : ConvexBody E}

/-- A fixed irredundant list for a reference polytope, together with a choice
of unit-height point on each supporting hyperplane. -/
structure Frame (R : ConvexBody E) where
  /-- The complete list of reference facets. -/
  facets : FixedFacets fun _ : Fin 1 => (R : Set E)
  /-- A transverse point for each supporting direction. -/
  v : Fin facets.count → E
  /-- Each transverse point has height one. -/
  unit : ∀ i, facets.normal i (v i) = 1

omit [MeasureSpace E] [BorelSpace E] [Measure.IsAddHaarMeasure (volume : Measure E)]
  [Nontrivial E] in
theorem frame_exists (hR : IsFiniteHull (R : Set E)) (hint : (0 : E) ∈ interior (R : Set E)) :
    Nonempty (Frame R) := by
  obtain ⟨D⟩ := exists_fixedFacets (fun _ : Fin 1 => (R : Set E)) (fun _ => hR)
    (fun _ => R.nonempty) (by simpa only [Fin.sum_univ_one] using
      (show (interior (R : Set E)).Nonempty from ⟨0, hint⟩))
  choose v hv using fun i => LinearFrame.exists_unit_value (D.normal i) (D.normal_ne_zero i)
  exact ⟨D, v, hv⟩

namespace Frame

variable (D : Frame R)

private theorem first_coefficient (hint : (0 : E) ∈ interior (R : Set E))
    (K : Fin m → ConvexBody E) (hK : ∀ i, IsSummand R (K i)) (h0 : ∀ i, (0 : E) ∈ K i)
    (A : ConvexBody E) :
    firstVariableCoefficient (volumePolynomial volume (Fin.cons A K)) =
      ∑ i, C (facetFrameFactor (D.facets.normal i) (D.v i) (D.unit i) *
        support A (D.facets.normal i)) *
        volumePolynomial (kernelMeasure (D.facets.normal i))
          (fun j => kernelBody (K j) (D.facets.normal i) (D.v i) (D.unit i)) := by
  have hm : ∀ j, (0 : E) ∈ (Fin.cons R K : Fin (m + 1) → ConvexBody E) j :=
    fun j => Fin.cases (interior_subset hint) h0 j
  have hh : (0 : E) ∈ interior (∑ j, ((Fin.cons R K : Fin (m + 1) → ConvexBody E) j : Set E)) := by
    rw [← coe_sum_body]
    exact interior_mono (body_le_sum_of_zero_mem (Fin.cons R K) hm 0) hint
  have ht := firstVariableCoefficient_eq_facetPolynomial (Fin.cons R K)
    (enlarge D.facets K hK) hm hh D.v D.unit A
  apply MvPolynomial.funext_set (fun _ => Ici (0 : ℝ)) (fun _ => Ici_infinite 0)
  intro x hx
  have hx' : ∀ i, 0 ≤ x i := fun i => hx i (mem_univ i)
  have hy : ∀ i, 0 ≤ (Fin.cons (0 : ℝ) x : Fin (m + 1) → ℝ) i :=
    fun i => Fin.cases le_rfl hx' i
  rw [eval_drop_reference A R K hx', ht]
  simp only [facetDerivativePolynomial, eval_sum, eval_mul, eval_C]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [volumePolynomial_eval _ _ _ hy, volumePolynomial_eval _ _ _ hx', Fin.sum_univ_succ]
  simp only [Fin.cons_zero, Fin.cons_succ, body_zero_smul, zero_add]
  rfl

private theorem centered_variation (hint : (0 : E) ∈ interior (R : Set E))
    (K : Fin m → ConvexBody E) (hK : ∀ i, IsSummand R (K i)) (h0 : ∀ i, (0 : E) ∈ K i)
    (A : ConvexBody E) :
    ((m + 1 : ℕ) : ℝ) * mixedVolume volume (Fin.cons A K) =
      ∑ i, facetFrameFactor (D.facets.normal i) (D.v i) (D.unit i) *
        support A (D.facets.normal i) *
        mixedVolume (kernelMeasure (D.facets.normal i)) (fun j =>
          kernelBody (K j) (D.facets.normal i) (D.v i) (D.unit i)) := by
  have hc := congrArg (fun p : MvPolynomial (Fin m) ℝ => p.coeff (squarefreeExponent m))
    (D.first_coefficient hint K hK h0 A)
  simp only [firstVariableCoefficient_squarefree, coeff_sum, coeff_C_mul] at hc
  have hn : (m.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
  have hn1 : (((m + 1 : ℕ) : ℝ)) ≠ 0 := by positivity
  rw [mixedVolume, hc, Nat.factorial_succ, Nat.cast_mul]
  simp_rw [mixedVolume]
  rw [Finset.sum_div, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  field_simp

/-- The fixed-list version of the mixed area formula. The identity still
holds if a face of a summand has smaller dimension than the reference face. -/
theorem variation (hint : (0 : E) ∈ interior (R : Set E))
    (K : Fin m → ConvexBody E) (hK : ∀ i, IsSummand R (K i)) (A : ConvexBody E) :
    mixedVolume volume (Fin.cons A K) =
      ∑ i, (facetFrameFactor (D.facets.normal i) (D.v i) (D.unit i) / ((m + 1 : ℕ) : ℝ)) *
        support A (D.facets.normal i) *
        mixedVolume (kernelMeasure (D.facets.normal i)) (fun j =>
          kernelBody (K j) (D.facets.normal i) (D.v i) (D.unit i)) := by
  choose p hp using fun j => (K j).nonempty
  let L : Fin m → ConvexBody E := fun j => translateBody (-p j) (K j)
  have hL : ∀ j, IsSummand R (L j) := fun j => (hK j).translate _
  have h0 : ∀ j, (0 : E) ∈ L j := fun j => zero_mem_translateBody_neg (hp j)
  have he := D.centered_variation hint L hL h0 A
  have ht : mixedVolume volume (Fin.cons A L) = mixedVolume volume (Fin.cons A K) := by
    rw [← mixedVolume_translate volume (Fin.cons A K) (Fin.cons (0 : E) (fun i => -p i))]
    congr 1
    funext j
    refine Fin.cases ?_ (fun _ => rfl) j
    exact (translateBody_zero A).symm
  rw [ht] at he
  apply mul_left_cancel₀ (by positivity : (((m + 1 : ℕ) : ℝ)) ≠ 0)
  rw [he, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [L, kernel_translate, mixedVolume_translate]
  field_simp

end Frame

end Papers.HeineShephard.Comparison

end
