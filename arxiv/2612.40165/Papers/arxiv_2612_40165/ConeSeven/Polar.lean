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

public import Papers.arxiv_2612_40165.Geometry.SimplicialPolytope

@[expose] public section

namespace Papers.arxiv_2612_40165

/-!
# The polar in intrinsic coordinates

A geometric vertex figure is usually contained in a proper affine subspace
of the ambient space. We choose coordinates only on its direction space,
then centre its vertices. The normals below are multiplied by the number of
vertices, which avoids division by that number. The common bound is one.

The two maps in `Chart` need only be inverse on the direction space.
-/

open Set

noncomputable section

namespace PolytopeGeometry.Polar

open ConvexPolytope

variable {n d : ℕ} {P : ConvexPolytope n}

/-- Coordinates on the direction space, extended linearly to ambient space. -/
structure Chart (P : ConvexPolytope n) (d : ℕ) where
  /-- Linear coordinates on the direction space, extended to the ambient space. -/
  proj : E n →ₗ[ℝ] (Fin d → ℝ)
  /-- Return intrinsic coordinates to the ambient vector space. -/
  lift : (Fin d → ℝ) →ₗ[ℝ] E n
  /-- Recover every vector parallel to the affine span. -/
  lift_proj : ∀ v ∈ vectorSpan ℝ (P.vertices : Set (E n)), lift (proj v) = v
  /-- Every intrinsic coordinate vector is represented. -/
  proj_lift : ∀ x, proj (lift x) = x
  /-- The lifted coordinates lie in the direction space of the polytope. -/
  lift_mem : ∀ x, lift x ∈ vectorSpan ℝ (P.vertices : Set (E n))

theorem chart_nonempty (hd : P.dim = d) : Nonempty (Chart P d) := by
  let W := vectorSpan ℝ (P.vertices : Set (E n))
  let e : W ≃ₗ[ℝ] (Fin d → ℝ) := LinearEquiv.ofFinrankEq _ _ (by
    simp only [W, Module.finrank_pi, Fintype.card_fin, ← dim_eq_vertices_span, hd])
  obtain ⟨r, hr⟩ := W.subtype.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr W.subtype_injective)
  have he (v : W) : r v.val = v := LinearMap.congr_fun hr v
  refine ⟨⟨e.toLinearMap.comp r, W.subtype.comp e.symm.toLinearMap, ?_, ?_, ?_⟩⟩
  · intro v hv
    change (e.symm (e (r v))).val = v
    rw [e.symm_apply_apply, he ⟨v, hv⟩]
  · intro x
    change e (r (e.symm x).val) = x
    rw [he, e.apply_symm_apply]
  · intro x
    exact (e.symm x).property

namespace Chart

variable (D : Chart P d)

/-- Centred vertex vectors in intrinsic coordinates with a common scale. -/
def normal (v : VertexType P) : Fin d → ℝ :=
  ∑ w : VertexType P, D.proj (v.val - w.val)

/-- The closed polar body. -/
def body : Set (Fin d → ℝ) := {x | ∀ v, D.normal v ⬝ᵥ x ≤ 1}

/-- The intersection of the boundary planes corresponding to `s`, inside
the polar. The empty family gives the whole body. -/
def sectionSet (s : Finset (VertexType P)) : Set (Fin d → ℝ) :=
  {x ∈ D.body | ∀ v ∈ s, D.normal v ⬝ᵥ x = 1}

theorem zero_mem : (0 : Fin d → ℝ) ∈ D.body := fun _ => by simp

theorem card_pos (P : ConvexPolytope n) : (0 : ℝ) < Fintype.card (VertexType P) := by
  simpa [VertexType] using Finset.card_pos.mpr P.vertices_nonempty

theorem lift_normal (v : VertexType P) :
    D.lift (D.normal v) = (Fintype.card (VertexType P) : ℝ) • v.val -
      ∑ w : VertexType P, w.val := by
  rw [normal, map_sum]
  have h (w : VertexType P) : D.lift (D.proj (v.val - w.val)) = v.val - w.val :=
    D.lift_proj _ (vsub_mem_vectorSpan ℝ v.property w.property)
  simp only [h, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Nat.cast_smul_eq_nsmul]

theorem normal_sub (v w : VertexType P) :
    D.normal v - D.normal w = (Fintype.card (VertexType P) : ℝ) • D.proj (v.val - w.val) := by
  unfold normal
  rw [← Finset.sum_sub_distrib]
  simp only [← map_sub, sub_sub_sub_cancel_right, Finset.sum_const, Finset.card_univ,
    Nat.cast_smul_eq_nsmul]

theorem sum_normal : ∑ v : VertexType P, D.normal v = 0 := by
  unfold normal
  simp_rw [map_sub]
  simp only [Finset.sum_sub_distrib, Finset.sum_const, ← Finset.smul_sum, sub_self]

theorem sum_dot (x : Fin d → ℝ) : ∑ v : VertexType P, D.normal v ⬝ᵥ x = 0 := by
  rw [← sum_dotProduct, D.sum_normal, zero_dotProduct]

/-- The polar contains no line. Here the conclusion uses the entire
direction space, rather than a full-dimensionality assumption in `E n`. -/
theorem eq_zero_of_all_dot_zero {x : Fin d → ℝ}
    (h : ∀ v, D.normal v ⬝ᵥ x = 0) : x = 0 := by
  obtain ⟨w, hw⟩ := P.vertices_nonempty
  have hs : ∀ z ∈ vectorSpan ℝ (P.vertices : Set (E n)), D.proj z ⬝ᵥ x = 0 := by
    rw [vectorSpan_eq_span_vsub_set_right ℝ (show w ∈ (P.vertices : Set (E n)) from hw)]
    intro z hz
    induction hz using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨u, hu, rfl⟩ := hy
      have he := congrArg (fun y => y ⬝ᵥ x) (D.normal_sub ⟨u, hu⟩ ⟨w, hw⟩)
      simp only [sub_dotProduct, h, sub_zero, smul_dotProduct, smul_eq_mul] at he
      exact (mul_eq_zero.mp he.symm).resolve_left (card_pos P).ne'
    | zero => simp
    | add z t _ _ ih ih' => simp [add_dotProduct, ih, ih']
    | smul a z _ ih => simp [smul_dotProduct, ih]
  have he := hs _ (D.lift_mem x)
  rw [D.proj_lift] at he
  exact dotProduct_self_eq_zero.mp he

/-- Embed the polar in a finite box by evaluating all its inequalities. -/
theorem isBounded : Bornology.IsBounded D.body := by
  let A : (Fin d → ℝ) →ₗ[ℝ] (VertexType P → ℝ) := {
    toFun := fun x v => D.normal v ⬝ᵥ x
    map_add' := fun x y => funext (fun v => dotProduct_add _ _ _)
    map_smul' := fun a x => funext (fun v => dotProduct_smul _ _ _) }
  have hk : A.ker = ⊥ := by
    apply LinearMap.ker_eq_bot'.mpr
    intro x hx
    exact D.eq_zero_of_all_dot_zero fun v => congrFun hx v
  obtain ⟨B, hB⟩ := A.exists_leftInverse_of_injective hk
  let box : Set (VertexType P → ℝ) :=
    Set.Icc (fun _ => -(Fintype.card (VertexType P) : ℝ)) (fun _ => 1)
  have hc : IsCompact box := isCompact_Icc
  apply (hc.image B.toContinuousLinearMap.continuous).isBounded.subset
  intro x hx
  refine ⟨A x, ⟨?_, hx⟩, LinearMap.congr_fun hB x⟩
  intro v
  have hs := Finset.sum_le_sum (s := Finset.univ.erase v) (fun w _ => hx w)
  have he := D.sum_dot x
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ v)] at he
  have hcard : ((Finset.univ.erase v).card : ℝ) ≤ Fintype.card (VertexType P) := by
    exact_mod_cast Finset.card_le_univ _
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one] at hs
  change -(Fintype.card (VertexType P) : ℝ) ≤ D.normal v ⬝ᵥ x
  linarith

/-- Every functional on the coordinate space is a dot product. -/
theorem exists_dot (l : (Fin d → ℝ) →ₗ[ℝ] ℝ) :
    ∃ x : Fin d → ℝ, ∀ z, z ⬝ᵥ x = l z := by
  refine ⟨fun i => l (Pi.single i 1), fun z => ?_⟩
  have he : ∑ i, z i • (Pi.single i 1 : Fin d → ℝ) = z := by
    ext j
    simp [Finset.sum_apply, Pi.single_apply]
  calc
    _ = l (∑ i, z i • (Pi.single i 1 : Fin d → ℝ)) := by
      simp only [map_sum, map_smul, smul_eq_mul, dotProduct]
    _ = _ := congrArg l he

/-- Each proper face of the original polytope is exactly the active set at
a point of the polar. The strict gap in the denominator follows from a
vertex outside the given face. -/
theorem expose {A : Set (E n)} (hA : P.IsFace A) (ha : A ≠ P.toSet) :
    ∃ x ∈ D.body, ∀ v, D.normal v ⬝ᵥ x = 1 ↔ v.val ∈ A := by
  obtain ⟨l, hl⟩ := hA.1 hA.2
  obtain ⟨u, hu⟩ := hA.2
  have hu' := hu
  rw [hl] at hu'
  have huP : u ∈ P.toSet := hu'.1
  have hmax : ∀ w ∈ P.toSet, l w ≤ l u := hu'.2
  have hv (v : VertexType P) : v.val ∈ P.toSet := subset_convexHull ℝ _ v.property
  have he (v : VertexType P) : l v.val = l u ↔ v.val ∈ A := by
    rw [hl]
    refine ⟨fun h => ⟨hv v, fun z hz => (hmax z hz).trans_eq h.symm⟩, ?_⟩
    exact fun h => le_antisymm (hmax _ (hv v)) (h.2 _ huP)
  have hout : ∃ w : VertexType P, w.val ∉ A := by
    by_contra! h
    exact ha ((face_eq_iff_vertices_eq P hA (toSet_isFace P)).mpr
      fun w hw => iff_of_true (h ⟨w, hw⟩) (hv ⟨w, hw⟩))
  obtain ⟨w, hw⟩ := hout
  let t := (Fintype.card (VertexType P) : ℝ) * l u - ∑ v : VertexType P, l v.val
  have ht : 0 < t := by
    have hs := Finset.sum_lt_sum (s := Finset.univ)
      (fun v _ => hmax _ (hv v))
      ⟨w, Finset.mem_univ _, lt_of_le_of_ne (hmax _ (hv w)) (fun h => hw ((he w).mp h))⟩
    simpa only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] using sub_pos.mpr hs
  obtain ⟨x, hx⟩ := exists_dot (l.toLinearMap.comp D.lift)
  have hval (v : VertexType P) :
      D.normal v ⬝ᵥ (t⁻¹ • x) =
        ((Fintype.card (VertexType P) : ℝ) * l v.val - ∑ w : VertexType P, l w.val) / t := by
    rw [dotProduct_smul, hx, LinearMap.comp_apply, D.lift_normal, map_sub, map_smul, map_sum,
      smul_eq_mul, smul_eq_mul, inv_mul_eq_div]
    rfl
  refine ⟨t⁻¹ • x, ?_, ?_⟩
  · intro v
    rw [hval, div_le_one ht]
    exact sub_le_sub (mul_le_mul_of_nonneg_left (hmax _ (hv v)) (card_pos P).le) le_rfl
  · intro v
    rw [hval, div_eq_one_iff_eq ht.ne', he v |>.symm]
    unfold t
    exact (sub_left_inj.trans (mul_right_inj' (card_pos P).ne'))

/-- Each nonempty active set consists of vertices of a proper face. -/
theorem active_face {x : Fin d → ℝ} (hx : x ∈ D.body)
    {v : VertexType P} (hv : D.normal v ⬝ᵥ x = 1) :
    ∃ A : Set (E n), P.IsFace A ∧ A ≠ P.toSet ∧
      ∀ w, D.normal w ⬝ᵥ x = 1 ↔ w.val ∈ A := by
  let g : E n →ₗ[ℝ] ℝ := {
    toFun := fun y => D.proj y ⬝ᵥ x
    map_add' := fun a b => by simp [add_dotProduct]
    map_smul' := fun a b => by simp [smul_dotProduct] }
  let l := g.toContinuousLinearMap
  have hval (w : VertexType P) :
      D.normal w ⬝ᵥ x - 1 = (Fintype.card (VertexType P) : ℝ) * (l w.val - l v.val) := by
    rw [← hv, ← sub_dotProduct, D.normal_sub, smul_dotProduct, smul_eq_mul, map_sub,
      sub_dotProduct]
    rfl
  have hm : ∀ y ∈ P.toSet, l y ≤ l v.val := by
    apply le_su_toSet
    intro w hw
    have he := sub_nonpos.mpr (hx ⟨w, hw⟩)
    rw [hval] at he
    exact sub_nonpos.mp (nonpos_of_mul_nonpos_right he (card_pos P))
  have hvP : v.val ∈ P.toSet := subset_convexHull ℝ _ v.property
  let A := l.toExposed P.toSet
  have ha (w : VertexType P) : D.normal w ⬝ᵥ x = 1 ↔ w.val ∈ A := by
    have hw : w.val ∈ P.toSet := subset_convexHull ℝ _ w.property
    rw [← sub_eq_zero, hval, mul_eq_zero, or_iff_right (card_pos P).ne', sub_eq_zero]
    refine ⟨fun h => ⟨hw, fun z hz => (hm z hz).trans_eq h.symm⟩, ?_⟩
    exact fun h => le_antisymm (hm _ hw) (h.2 _ hvP)
  refine ⟨A, ⟨ContinuousLinearMap.toExposed.isExposed, v.val, hvP, hm⟩, ?_, ha⟩
  intro hall
  have he (w : VertexType P) : D.normal w ⬝ᵥ x = 1 := (ha w).mpr (by
    rw [hall]
    exact subset_convexHull ℝ _ w.property)
  have hs := D.sum_dot x
  simp only [he, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one] at hs
  exact (card_pos P).ne' hs

/-- Every label occurs by itself at a contact point of the polar. -/
theorem irredundant (hd : 1 ≤ P.dim) (v : VertexType P) :
    ∃ x ∈ D.body, ∀ w, D.normal w ⬝ᵥ x = 1 ↔ w = v := by
  have hn : {v.val} ≠ P.toSet := by
    intro he
    have h : faceDim P.toSet = 0 := he ▸ faceDim_singleton v.val
    exact (Nat.not_lt_of_ge h.le hd)
  obtain ⟨x, hx, hw⟩ := D.expose (vertex_isFace P v.property) hn
  exact ⟨x, hx, fun w => (hw w).trans (Set.mem_singleton_iff.trans Subtype.val_inj)⟩

/-- On a supporting plane with bound one, affine independence of the
primal vertices implies linear independence of the polar normals. -/
theorem linearIndependent_of_affineIndependent {s : Finset (VertexType P)}
    (hs : (D.sectionSet s).Nonempty)
    (hi : AffineIndependent ℝ (fun v : s => v.val.val)) :
    LinearIndependent ℝ (fun v : s => D.normal v.val) := by
  obtain ⟨x, _, hx⟩ := hs
  rw [Fintype.linearIndependent_iff]
  intro a ha i
  have hz : ∑ v : s, a v = 0 := by
    have he := congrArg (fun z => z ⬝ᵥ x) ha
    simpa only [sum_dotProduct, smul_dotProduct, smul_eq_mul,
      show ∀ v : s, D.normal v.val ⬝ᵥ x = 1 from fun v => hx _ v.property,
      mul_one, zero_dotProduct] using he
  have hsum : ∑ v : s, a v • v.val.val = 0 := by
    have he := congrArg D.lift ha
    simp only [map_sum, map_smul, D.lift_normal, smul_sub, Finset.sum_sub_distrib,
      ← Finset.sum_smul, hz, zero_smul, sub_zero, map_zero] at he
    apply (smul_eq_zero.mp (show (Fintype.card (VertexType P) : ℝ) •
      (∑ v : s, a v • v.val.val) = 0 from ?_)).resolve_left (card_pos P).ne'
    rw [Finset.smul_sum]
    simpa only [smul_comm (Fintype.card (VertexType P) : ℝ)] using he
  exact affineIndependent_iff.mp hi Finset.univ a hz hsum i (Finset.mem_univ _)

end Chart

end PolytopeGeometry.Polar

end
end Papers.arxiv_2612_40165
