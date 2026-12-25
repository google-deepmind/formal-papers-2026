/-
Copyright 2026 Caius Folkerts.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Caius Folkerts, The lower bound theorem for cubical polytopes.
   arXiv:2612.40165v1, 24 December 2026.
   https://arxiv.org/abs/2612.40165v1
   The author retains copyright in the paper.
   Adapted from the author's Lean project at caiusdfolkerts/research,
   4b455f80df437627864bbf3b44ccd44e03a92de8. See README.md for changes and credit.
-/

public import Papers.arxiv_2612_40165.Geometry.VertexSliceCounts

@[expose] public section

namespace Papers.arxiv_2612_40165

/-!
# Euler characteristic of the lower faces of a convex polytope

Assign a face to its highest vertex, breaking ties by perturbing the
functional. At a vertex other than the global minimum, the contribution of
the singleton cancels against the negative of the contribution of the
lower faces of its vertex figure. This proves Euler's relation without
assuming any topological facts about the boundary complex.
-/

open Set Filter Topology

noncomputable section

namespace PolytopeGeometry.LowerEuler

open ConvexPolytope

variable {n : ℕ} {P : ConvexPolytope n}

/-- Break ties on finitely many vertices while preserving all strict comparisons. -/
theorem exists_refinement (P : ConvexPolytope n) (l : E n →L[ℝ] ℝ) :
    ∃ g : E n →L[ℝ] ℝ, Set.InjOn g (P.vertices : Set (E n)) ∧
      ∀ x ∈ P.vertices, ∀ y ∈ P.vertices, l x < l y → g x < g y := by
  obtain ⟨f, hf⟩ := exists_separating_functional P.vertices
  let g (t : ℝ) := l + t • f
  have he : ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ x y : VertexType P,
      l x.val < l y.val → g t x.val < g t y.val := by
    refine eventually_all.mpr fun x => eventually_all.mpr fun y => ?_
    by_cases h : l x.val < l y.val
    · have hcont (z : E n) : Continuous (fun t => g t z) := by
        change Continuous (fun t : ℝ => l z + t * f z)
        fun_prop
      have ht (z : E n) : Tendsto (fun t => g t z) (𝓝[>] 0) (𝓝 (l z)) := by
        simpa [g] using (hcont z).continuousWithinAt (s := Set.Ioi 0) (x := 0)
          |>.tendsto
      exact ((ht x.val).eventually_lt (ht y.val) h).mono (fun _ h' _ => h')
    exact Eventually.of_forall fun _ h' => (h h').elim
  obtain ⟨t, hg, ht⟩ := (he.and (eventually_mem_set.mpr self_mem_nhdsWithin)).exists
  have ht0 : t ≠ 0 := (show 0 < t from ht).ne'
  have hs : ∀ x ∈ P.vertices, ∀ y ∈ P.vertices, l x < l y → g t x < g t y :=
    fun x hx y hy => hg ⟨x, hx⟩ ⟨y, hy⟩
  refine ⟨g t, ?_, hs⟩
  intro x hx y hy hxy
  rcases lt_trichotomy (l x) (l y) with h | h | h
  · exact ((hs x hx y hy h).ne hxy).elim
  · change l x + t * f x = l y + t * f y at hxy
    rw [h, add_right_inj] at hxy
    exact hf hx hy (mul_left_cancel₀ ht0 hxy)
  · exact ((hs y hy x hx h).ne hxy.symm).elim

/-- Only the vertices are used to test a strict cut. -/
def Below (l : E n →L[ℝ] ℝ) (c : ℝ) (F : FaceType P) : Prop :=
  ∀ x ∈ P.vertices, x ∈ F.val → l x < c

open Classical in
/-- The subcomplex of faces that lie strictly below a cut. -/
def lowerSum (P : ConvexPolytope n) (l : E n →L[ℝ] ℝ) (c : ℝ) : ℝ :=
  ∑ F : FaceType P, if Below l c F then (-1 : ℝ) ^ faceDim F.val else 0

/-- A face assigned to a vertex by a height function. -/
def AtTop (g : E n →L[ℝ] ℝ) (v : VertexType P) (F : FaceType P) : Prop :=
  v.val ∈ F.val ∧ ∀ x ∈ P.vertices, x ∈ F.val → g x ≤ g v.val

open Classical in
/-- The local contribution at one vertex. -/
def atVertex (g : E n →L[ℝ] ℝ) (v : VertexType P) : ℝ :=
  ∑ F : FaceType P, if AtTop g v F then (-1 : ℝ) ^ faceDim F.val else 0

private theorem top_vertex (g : E n →L[ℝ] ℝ) (F : FaceType P) :
    ∃ v : VertexType P, AtTop g v F := by
  classical
  obtain ⟨x, hx, hmax⟩ := (facePolytope P F.property).vertices.exists_max_image g
    (facePolytope P F.property).vertices_nonempty
  refine ⟨⟨x, (Finset.mem_filter.mp hx).1⟩, (Finset.mem_filter.mp hx).2, ?_⟩
  exact fun y hy hyF => hmax y (Finset.mem_filter.mpr ⟨hy, hyF⟩)

/-- Partition the alternating sum by the maximizing vertex of the refinement. -/
theorem lowerSum_eq (P : ConvexPolytope n) (l g : E n →L[ℝ] ℝ) (c : ℝ)
    (hi : Set.InjOn g (P.vertices : Set (E n)))
    (hs : ∀ x ∈ P.vertices, ∀ y ∈ P.vertices, l x < l y → g x < g y) :
    lowerSum P l c =
      ∑ v : VertexType P, if l v.val < c then atVertex g v else 0 := by
  classical
  have ht (v : VertexType P) : (if l v.val < c then atVertex g v else 0) =
      ∑ F : FaceType P, if l v.val < c ∧ AtTop g v F then (-1 : ℝ) ^ faceDim F.val else 0 := by
    by_cases h : l v.val < c <;> simp [atVertex, h]
  simp_rw [ht]
  unfold lowerSum
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun F _ => ?_
  obtain ⟨v, hv⟩ := top_vertex g F
  have hb : Below l c F ↔ l v.val < c := by
    refine ⟨fun h => h _ v.property hv.1, fun h x hx hxF => lt_of_le_of_lt ?_ h⟩
    exact le_of_not_gt (fun h' => (hv.2 x hx hxF).not_gt (hs _ v.property x hx h'))
  rw [Finset.sum_eq_single v]
  · simp [hb, hv]
  · intro w _ hw
    have hn : ¬AtTop g w F := by
      intro h
      exact hw (Subtype.ext (hi w.property v.property
        (le_antisymm (hv.2 _ w.property h.1) (h.2 _ v.property hv.1))))
    simp [hn]
  · simp

/-- The minimum vertex carries just the face consisting of the point itself. -/
theorem atVertex_min {g : E n →L[ℝ] ℝ} (v : VertexType P)
    (hi : Set.InjOn g (P.vertices : Set (E n)))
    (hmin : ∀ x ∈ P.vertices, g v.val ≤ g x) :
    atVertex g v = 1 := by
  classical
  let T : FaceType P := ⟨{v.val}, vertex_isFace P v.property⟩
  have ht : AtTop g v T := by
    refine ⟨Set.mem_singleton v.val, fun x _ hx => ?_⟩
    rw [Set.mem_singleton_iff.mp hx]
  unfold atVertex
  rw [Finset.sum_eq_single T]
  · rw [ite_eq_left_iff.mpr (by simp [ht])]
    change (-1 : ℝ) ^ faceDim {v.val} = 1
    rw [faceDim_singleton, pow_zero]
  · intro F _ hF
    apply ite_eq_right_iff.mpr
    intro h
    exfalso
    apply hF
    apply Subtype.ext
    apply (face_eq_iff_vertices_eq P F.property T.property).mpr
    intro x hx
    constructor
    · intro hxF
      exact hi hx v.property (le_antisymm (h.2 _ hx hxF) (hmin _ hx))
    · intro hxT
      rw [Set.mem_singleton_iff.mp hxT]
      exact h.1
  · simp

open Classical in
private theorem atVertex_split (g : E n →L[ℝ] ℝ) (v : VertexType P) :
    atVertex g v = 1 + ∑ F : PositiveFaceStar P v,
      if AtTop g v F.val then (-1 : ℝ) ^ faceDim F.val.val else 0 := by
  let T : FaceType P := ⟨{v.val}, vertex_isFace P v.property⟩
  let f (F : FaceType P) := if AtTop g v F then (-1 : ℝ) ^ faceDim F.val else 0
  let p (F : FaceType P) := v.val ∈ F.val ∧ 1 ≤ faceDim F.val
  have ht : AtTop g v T := by
    refine ⟨Set.mem_singleton v.val, fun x _ hx => ?_⟩
    rw [Set.mem_singleton_iff.mp hx]
  have hsub : (∑ F : PositiveFaceStar P v, f F.val) =
      ∑ F : FaceType P, if p F then f F else 0 := by
    rw [← Finset.sum_filter p f]
    exact (Finset.sum_subtype _ (fun F => by simp [p]) f).symm
  have h1 : (1 : ℝ) = ∑ F : FaceType P, if F = T then 1 else 0 := by simp
  change (∑ F : FaceType P, f F) = 1 + ∑ F : PositiveFaceStar P v, f F.val
  rw [hsub, h1, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun F _ => ?_
  by_cases h : F = T
  · subst F
    have hd : faceDim T.val = 0 := faceDim_singleton v.val
    simp [f, p, ht, hd]
  rw [ite_eq_right h, zero_add]
  by_cases hp : p F
  · simp [hp]
  have hn : ¬AtTop g v F := by
    intro hF
    apply hp
    refine ⟨hF.1, ?_⟩
    have hlt := faceDim_lt_of_ssubset P T.property F.property
      ((Set.singleton_subset_iff.mpr hF.1).ssubset_of_ne
        (fun he => h (Subtype.ext he.symm)))
    exact Nat.le_trans (Nat.succ_le_succ (Nat.zero_le _)) hlt
  simp [hp, hn, f]

/-- A positive-dimensional face has maximum at the base vertex exactly
when its slice lies below the height there. -/
theorem below_slice_iff {g : E n →L[ℝ] ℝ} {v : VertexType P} (D : DatiFetta P v.val)
    (hi : Set.InjOn g (P.vertices : Set (E n))) (F : PositiveFaceStar P v) :
    Below g (g v.val) (D.sliceFaceOrderIso F) ↔ AtTop g v F.val := by
  classical
  constructor
  · intro h
    refine ⟨F.property.1, fun x hx hxF => ?_⟩
    by_cases hne : x = v.val
    · exact le_of_eq (congrArg g hne)
    have hmem : D.attra x ∈ (D.sliceFaceOrderIso F).val :=
      ⟨D.attra_mem_face F.val.property F.property.1 hx hxF hne,
        D.attra_level (D.hsep _ hx hne)⟩
    have ha : g (D.attra x) < g v.val := by
      rw [face_eq_hull_vertices _ (D.sliceFaceOrderIso F).property] at hmem
      refine convexHull_min ?_ (convex_halfSpace_lt g.toLinearMap.isLinear (g v.val)) hmem
      intro y hy
      exact h y (Finset.mem_filter.mp hy).1 (Finset.mem_filter.mp hy).2
    exact ((D.attra_lt_base_iff g hx hne).mp ha).le
  · intro h x hx hxF
    obtain ⟨a, ha⟩ := D.neighborEquiv.surjective ⟨x, hx⟩
    have hax : (D.neighborEquiv a).val = x := congrArg Subtype.val ha
    rw [← hax] at hxF ⊢
    obtain ⟨A, hA, hdA, hvA, haA⟩ := a.property.2
    have he := (D.edge_slice_data hA hdA hvA a.val.property haA (DatiFetta.neighbor_ne_base a)).1
    have hAF : A ⊆ F.val.val := D.fetta_mono hA hvA F.val.property F.property.1 (by
      rw [he]
      exact Set.singleton_subset_iff.mpr hxF)
    apply (D.neighborEquiv_lt_base_iff g a).mpr
    exact lt_of_le_of_ne (h.2 _ a.val.property (hAF haA))
      (fun heq => DatiFetta.neighbor_ne_base a (hi a.val.property v.property heq))

/-- The sign change comes from the dimension shift in the vertex figure. -/
theorem atVertex_eq {g : E n →L[ℝ] ℝ} {v : VertexType P} (D : DatiFetta P v.val)
    (hi : Set.InjOn g (P.vertices : Set (E n))) :
    atVertex g v = 1 - lowerSum D.politopo g (g v.val) := by
  classical
  rw [atVertex_split, sub_eq_add_neg, lowerSum, ← Finset.sum_neg_distrib]
  congr 1
  refine Fintype.sum_equiv D.sliceFaceOrderIso.toEquiv _ _ fun F => ?_
  change _ = -(if Below g (g v.val) (D.sliceFaceOrderIso F) then
    (-1 : ℝ) ^ faceDim (D.sliceFaceOrderIso F).val else 0)
  rw [below_slice_iff D hi, ← D.sliceFaceOrderIso_dimension F, pow_succ]
  split <;> simp

/-- Euler characteristic one for the entire nonempty lower complex,
including cuts through vertices and functionals with repeated values. -/
theorem lowerSum_eq_one (P : ConvexPolytope n) (l : E n →L[ℝ] ℝ) (c : ℝ)
    (hne : ∃ x ∈ P.vertices, l x < c) : lowerSum P l c = 1 := by
  obtain ⟨g, hi, hs⟩ := exists_refinement P l
  obtain ⟨u, hu, hmin⟩ := P.vertices.exists_min_image g P.vertices_nonempty
  have hul : l u < c := by
    obtain ⟨x, hx, hxc⟩ := hne
    exact lt_of_le_of_lt (le_of_not_gt fun h => (hmin x hx).not_gt (hs x hx u hu h)) hxc
  let w : VertexType P := ⟨u, hu⟩
  rw [lowerSum_eq P l g c hi hs, Finset.sum_eq_single w]
  · have hw : l w.val < c := hul
    simp [hw, atVertex_min w hi hmin]
  · intro v _ hv
    have huv : g u < g v.val := lt_of_le_of_ne (hmin v.val v.property)
      (fun he => hv (Subtype.ext (hi hu v.property he).symm))
    have hup : ∃ z ∈ P.vertices, (-g) v.val < (-g) z :=
      ⟨u, hu, by simpa using huv⟩
    obtain ⟨y, ⟨hy, hvy, A, hA, hdA, hvA, hyA⟩, hyl⟩ :=
      exists_improving_step P (-g) v.property hup
    have hd : 1 ≤ P.dim := by
      have ha := face_subset_toSet P hA
      rcases ha.eq_or_ssubset with he | hne'
      · rw [he] at hdA
        exact hdA.ge
      exact hdA ▸ (faceDim_lt_of_ssubset P hA (toSet_isFace P) hne').le
    let a : NeighborOf v := ⟨⟨y, hy⟩, fun h => hvy (congrArg Subtype.val h),
      A, hA, hdA, hvA, hyA⟩
    let D : DatiFetta P v.val := Classical.choice (esiste_datiFetta P v.property hd)
    have hlow : g (D.neighborEquiv a).val < g v.val :=
      (D.neighborEquiv_lt_base_iff g a).mpr (by simpa [a] using hyl)
    have hrec := lowerSum_eq_one D.politopo g (g v.val)
      ⟨_, (D.neighborEquiv a).property, hlow⟩
    simp [atVertex_eq D hi, hrec]
  · simp
termination_by P.dim
decreasing_by
  have := D.politopo_dim_add_one hd
  omega

/-- All faces, including the whole polytope and excluding the empty face. -/
theorem face_sum (P : ConvexPolytope n) :
    ∑ F : FaceType P, (-1 : ℝ) ^ faceDim F.val = 1 := by
  have hb (F : FaceType P) : Below 0 1 F := fun _ _ _ => by simp
  obtain ⟨x, hx⟩ := P.vertices_nonempty
  simpa [lowerSum, hb] using lowerSum_eq_one P 0 1 ⟨x, hx, by simp⟩

private theorem dim_le (F : FaceType P) : faceDim F.val ≤ P.dim := by
  rcases (face_subset_toSet P F.property).eq_or_ssubset with heq | hlt
  · rw [heq]
    exact le_rfl
  exact (faceDim_lt_of_ssubset P F.property (toSet_isFace P) hlt).le

/-- The full-dimensional face is unique. -/
theorem top_face_number (P : ConvexPolytope n) : faceNumber P P.dim = 1 := by
  let T : DimFaceType P P.dim := ⟨⟨P.toSet, toSet_isFace P⟩, rfl⟩
  rw [← card_dimFaceType]
  apply Fintype.card_eq_one_iff.mpr
  refine ⟨T, fun F => ?_⟩
  apply Subtype.ext
  apply Subtype.ext
  rcases (face_subset_toSet P F.val.property).eq_or_ssubset with heq | hlt
  · exact heq
  exact ((faceDim_lt_of_ssubset P F.val.property (toSet_isFace P) hlt).ne F.property).elim

/-- Euler's relation, in the face-number convention used in this package. -/
theorem alternating_face_numbers (P : ConvexPolytope n) :
    ∑ i ∈ Finset.range (P.dim + 1), (-1 : ℝ) ^ i * faceNumber P i = 1 := by
  have hf (i : ℕ) : (-1 : ℝ) ^ i * faceNumber P i =
      ∑ F : FaceType P, if faceDim F.val = i then (-1 : ℝ) ^ i else 0 := by
    rw [← Finset.sum_filter, Finset.sum_subtype _ (p := fun F : FaceType P => faceDim F.val = i)
      (F := dimFaceTypeFintype P i) (by simp)]
    simp [card_dimFaceType, mul_comm]
  simp_rw [hf]
  rw [Finset.sum_comm]
  refine Eq.trans ?_ (face_sum P)
  refine Finset.sum_congr rfl fun F _ => ?_
  rw [Finset.sum_ite_eq, ite_eq_left (Finset.mem_range.mpr (Nat.lt_succ_of_le (dim_le F)))]

/-- The Euler relation on the boundary of a seven-polytope. -/
theorem seven (P : ConvexPolytope n) (hd : P.dim = 7) :
    (faceNumber P 0 : ℝ) - faceNumber P 1 + faceNumber P 2 - faceNumber P 3 +
      faceNumber P 4 - faceNumber P 5 + faceNumber P 6 = 2 := by
  have h := alternating_face_numbers P
  have ht := top_face_number P
  rw [hd] at h ht
  norm_num [Finset.sum_range_succ, ht] at h
  linarith

end PolytopeGeometry.LowerEuler

end
end Papers.arxiv_2612_40165
