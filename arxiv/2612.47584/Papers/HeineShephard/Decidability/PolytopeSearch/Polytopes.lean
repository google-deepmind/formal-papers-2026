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

public import Papers.HeineShephard.Decidability.PolytopeSearch.Volume
public import Papers.HeineShephard.VolumePolynomial.RationalPolytopeRepresentation
public import Papers.HeineShephard.VolumePolynomial.RationalInterpolation

/-!
# Real vertices and finite volume samples

Candidate vertices are unrestricted real points. Repetition allows all
nonempty polytopes with at most the specified number of vertices. The
sample points are positive integer vectors from rational interpolation.
-/

@[expose] public section
noncomputable section

namespace Papers.HeineShephard.PolytopeSearch
open VolumePolynomials PolytopeGeometry Set
open scoped Pointwise

variable {W : Context} {n d k : ℕ} {m : Point W → ℕ}

/-- A candidate polytope, allowing repeated vertices. -/
def hull (u : Fin (k + 1) → Space d) : Body d where
  carrier := convexHull ℝ (range u)
  convex' := convex_convexHull ℝ _
  isCompact' := (Set.finite_range u).isCompact_convexHull ℝ
  nonempty' := ⟨u 0, subset_convexHull ℝ _ ⟨_, rfl⟩⟩

theorem hull_finite (u : Fin (k + 1) → Space d) :
    IsFiniteHull (hull u : Set (Space d)) := ⟨_, Set.finite_range u, rfl⟩

theorem hull_complete {K : Body d} (h : IsFiniteHull (K : Set (Space d))) :
    ∃ b, ∀ k ≥ b, ∃ u : Fin (k + 1) → Space d, hull u = K := by
  obtain ⟨S, hf, he⟩ := h
  have hn : S.Nonempty := by
    by_contra! h
    have hu := K.nonempty
    simp [he, h] at hu
  let := hf.fintype
  let e := Fintype.equivFin S
  let a := hn.some
  refine ⟨Fintype.card S, fun k hk => ?_⟩
  let u := fun i : Fin (k + 1) =>
    if h : i.val < Fintype.card S then (e.symm ⟨i.val, h⟩).val else a
  refine ⟨u, ConvexBody.ext ?_⟩
  have hr : range u = S := by
    ext x
    constructor
    · rintro ⟨i, rfl⟩
      unfold u
      split
      · exact Subtype.property _
      · exact hn.some_mem
    · intro hx
      let i := e ⟨x, hx⟩
      exact ⟨i.castLE (hk.trans (Nat.le_succ k)), by
        simp only [u, Fin.val_castLE, dite_eq_left i.isLt]
        exact congrArg Subtype.val (e.symm_apply_apply ⟨x, hx⟩)⟩
  change convexHull ℝ (range u) = _
  rw [hr, he]

theorem query_hull {u : ∀ p : Point W, Fin (m p + 1) → Space d}
    (hm : Index m) (hu : Grid u) : Query (fun p => (hull (u p) : Set (Space d))) := by
  intro V f hf x hx
  change Test (fun p => x p ∈ convexHull ℝ (range (u (f p))))
  simp only [RationalElimination.convexHull_range_finiteWeights, Set.mem_ofPred_eq]
  apply Test.existsBlock (hm.comp hf).succ
  intro U g hg w hw
  have hh := hf.comp hg
  have hm' := hm.comp hh
  have hw' : Scalar (fun p => ∑ i, w p i) := by
    apply Scalar.sum_fin hm'
    intro _ _ hr
    exact hw hr
  refine Test.and ?_ ((hw'.eq .one).and ?_)
  · apply Test.all_fin hm'
    intro B r hr i hi
    exact Scalar.zero.le (hw hr i hi)
  · refine Coordinates.eq ?_ (hx.comp hg)
    intro j
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    apply Scalar.sum_fin hm'
    intro B r hr i hi
    exact (hw hr i hi).mul (hu j (hh.comp hr) i hi)

/-- All generating points, with the body and coordinate indices paired. -/
abbrev Vertices (n d k : ℕ) := Fin (k + 1) → Fin n × Fin d → ℝ

/-- Polytopes represented by a table of vertices. -/
def bodies (u : Vertices n d k) (i : Fin n) : Body d :=
  hull (fun j l => u j (i,l))

theorem bodies_finite (u : Vertices n d k) (i : Fin n) :
    IsFiniteHull (bodies u i : Set (Space d)) := hull_finite _

theorem bodies_complete {K : Fin n → Body d} (h : ∀ i, IsFiniteHull (K i : Set (Space d))) :
    ∃ b, ∀ k ≥ b, ∃ u : Vertices n d k, bodies u = K := by
  choose b hb using fun i => hull_complete (h i)
  refine ⟨Finset.univ.sup b, fun k hk => ?_⟩
  choose u hu using fun i => hb i k ((Finset.le_sup (f := b) (Finset.mem_univ _)).trans hk)
  exact ⟨fun j p => u p.1 j p.2, funext hu⟩

theorem weighted_finite {K : Fin n → Body d}
    (h : ∀ i, IsFiniteHull (K i : Set (Space d))) (t : Fin n → ℝ) :
    IsFiniteHull (weightedSum K t : Set (Space d)) := by
  rw [weightedSum, coe_sum_body]
  exact IsFiniteHull.weighted_sum _ (fun i => (K i : Set (Space d))) (fun i _ => h i) t

theorem hull_vertexBound (u : Fin (k + 1) → Space d) :
    VertexBound (hull u : Set (Space d)) (k + 1) := by
  refine VertexBound.of_hull (finite_range u) ?_
  rw [← Set.image_univ]
  exact (ncard_image_le (finite_univ : (Set.univ : Set (Fin (k + 1))).Finite)).trans (by
    simp [Set.ncard_univ])

theorem hull_representation {K : Body d} (h : VertexBound (K : Set (Space d)) (k + 1)) :
    ∃ u : Fin (k + 1) → Space d, hull u = K := by
  classical
  let V := (K : Set (Space d)).extremePoints ℝ
  let _ := h.finite.finite_extremePoints.fintype
  have hn : V.Nonempty := by
    by_contra! hz
    have hh := h.hull_eq
    change (K : Set (Space d)) = convexHull ℝ V at hh
    have hk : (K : Set (Space d)).Nonempty := K.nonempty
    simp [hh, hz] at hk
  let _ : Nonempty V := hn.to_subtype
  have hcard : Fintype.card V ≤ Fintype.card (Fin (k + 1)) := by
    rw [Fintype.card_fin, ← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
    exact h.card
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le hcard
  have hf := (Function.leftInverse_invFun e.injective).surjective
  refine ⟨Subtype.val ∘ Function.invFun e, ConvexBody.ext ?_⟩
  change convexHull ℝ (range (Subtype.val ∘ Function.invFun e)) = _
  rw [hf.range_comp, Subtype.range_coe]
  exact h.hull_eq.symm

theorem weighted_vertexBound (u : Vertices n d k) (t : Fin n → ℝ) :
    VertexBound (weightedSum (bodies u) t : Set (Space d)) ((k + 1) ^ n) := by
  have hs (s : Finset (Fin n)) :
      VertexBound (∑ i ∈ s, t i • (bodies u i : Set (Space d))) ((k + 1) ^ s.card) := by
    induction s using Finset.induction_on with
    | empty =>
      rw [Finset.sum_empty, Finset.card_empty, pow_zero]
      exact VertexBound.singleton 0
    | @insert i s hi ih =>
      rw [Finset.sum_insert hi, Finset.card_insert_of_notMem hi, pow_succ']
      exact ((hull_vertexBound (fun j l => u j (i,l))).smul (t i)).add ih
  rw [weightedSum, coe_sum_body]
  simpa only [Finset.card_univ, Fintype.card_fin, ConvexBody.coe_smul] using hs Finset.univ

private theorem weighted_iff (K : Fin n → Body d) (t : Fin n → ℝ) (x : Space d) :
    x ∈ (weightedSum K t : Set (Space d)) ↔
      ∃ y : Fin n × Fin d → ℝ, (∀ i, (fun j => y (i, j)) ∈ K i) ∧
        ∀ j, (∑ i, t i * y (i,j)) = x j := by
  change (x ∈ ∑ i, t i • K i) ↔ _
  rw [mem_sum_body]
  constructor
  · rintro ⟨a, ha, rfl⟩
    choose y hy he using fun i => Set.mem_smul_set.mp (ha i)
    refine ⟨fun p => y p.1 p.2, hy, fun j => ?_⟩
    simp [Finset.sum_apply, ← he]
  · rintro ⟨y, hy, he⟩
    refine ⟨fun i => t i • (fun j => y (i, j)), fun i => ⟨_, hy i, rfl⟩, ?_⟩
    ext j
    simpa [Finset.sum_apply] using he j

/-- Fixed positive interpolation points. -/
def node (j : Fin (interpolationSize n d)) (i : Fin n) : ℝ :=
  (interpolationWeight j i : ℝ)

theorem node_nonneg (j : Fin (interpolationSize n d)) (i : Fin n) : 0 ≤ node j i := by
  exact Rat.cast_nonneg.mpr (interpolationWeight_pos j i).le

theorem node_scalar (j : Fin (interpolationSize n d)) (i : Fin n) :
    Scalar (fun _ : Point W => node j i) := by
  refine (Scalar.nat ((j.val + 1) ^ ((d + 2) ^ i.val))).of_eq ?_
  intro p
  simp [node, interpolationWeight, interpolationNode]

theorem query_weighted {u : ∀ p : Point W, Vertices n d (m p)}
    (hm : Index m) (hu : Grid u) (j : Fin (interpolationSize n d)) :
    Query (fun p => (weightedSum (bodies (u p)) (node j) : Set (Space d))) := by
  intro V f hf x hx
  simp only [weighted_iff]
  apply Test.existsCoords
  intro U g hg y hy
  refine Test.and (Test.all ?_) (Test.all ?_)
  · intro i
    have h : Grid (fun p l k => u p l (i,k)) := fun k => hu (i,k)
    exact query_hull hm h (hf.comp hg) _ (fun k => hy (i,k))
  · intro k
    exact (Scalar.sum (x := fun p i => node j i * y p (i,k))
      (fun i => (node_scalar j i).mul (hy (i,k)))).eq ((hx k).comp hg)

theorem sample_scalar {x : Point W → Coefficients n d}
    (hx : Coordinates x) (j : Fin (interpolationSize n d)) :
    Scalar (fun p => evaluate (x p) (node j)) := by
  apply Scalar.sum
  intro a
  refine (hx a).mul ?_
  refine (Scalar.nat (∏ i : Fin n, ((j.val + 1) ^ ((d + 2) ^ i.val)) ^ (a.val i).val)).of_eq ?_
  intro p
  simp [node, interpolationWeight, interpolationNode]

end Papers.HeineShephard.PolytopeSearch

end
