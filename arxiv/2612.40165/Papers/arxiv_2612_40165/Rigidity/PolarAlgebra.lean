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

public import PaperLib.Combinatorics.Polytope.SimplePolytope.HardLefschetz

@[expose] public section

namespace Papers.arxiv_2612_40165

/-!
# The radial part of an infinitesimal motion

A simplicial polytope has a simple polar. Write `h` for the support numbers
of the polar and `p` for the original vertices after centring. Its unit
normals are `h i • p i`. For velocities `u` define `z i = ⟪u i, h i • p i⟫`.

In the polar algebra the product of the linear forms of `h` and `z` is zero.
Indeed the coefficient at each adjacent pair is the corresponding bar
equation after subtracting translation relations. Nonadjacent pairs vanish
by the nonface relations. Hard Lefschetz in degree one now says that the
radial components come from a single translation.
-/

open _root_.Convex _root_.Convex.SimplePolytopeType
open PaperLib.Convex PaperLib.Convex.SimplePolytopeType
open scoped RealInnerProductSpace

namespace Cubical.Rigidity

variable {n m : ℕ} (T : SimplePolytopeType n (m + 1)) {h : Fin (m + 1) → ℝ}
  (p u : Fin (m + 1) → EuclideanSpace ℝ (Fin n))

private theorem sum_mem_of_pairwise {ι R : Type*} [Fintype ι] [CommRing R] [Algebra ℝ R]
    (I : Ideal R) (F : ι → ι → R) (hF : ∀ i j, F i j + F j i ∈ I) :
    ∑ i, ∑ j, F i j ∈ I := by
  have hm : ∑ i, ∑ j, (F i j + F j i) ∈ I :=
    I.sum_mem fun i _ => I.sum_mem fun j _ => hF i j
  simp only [Finset.sum_add_distrib] at hm
  rw [Finset.sum_comm (f := fun i j => F j i), ← two_smul ℝ] at hm
  have hdiv := I.smul_of_tower_mem (2 : ℝ)⁻¹ hm
  rwa [inv_smul_smul₀ (by norm_num : (2 : ℝ) ≠ 0)] at hdiv

private theorem radial_product (hd : 3 ≤ n) (hh : h ∈ T.cone)
    (hp : ∀ i, T.normals i = h i • p i)
    (hu : ∀ i j, (∃ J ∈ T.vertices, ({i, j} : Finset _) ⊆ J) →
      ⟪p i - p j, u i - u j⟫ = 0) :
    supportLinearForm h * supportLinearForm (fun i => ⟪u i, T.normals i⟫) ∈
      polytopeAnnIdeal T := by
  let z i := ⟪u i, T.normals i⟫
  let X (i : Fin (m + 1)) := (MvPolynomial.X i : MvPolynomial (Fin (m + 1)) ℝ)
  let F i j := (h i • X i) * ((z j - ⟪u i, T.normals j⟫) • X j)
  have he (i j) : F i j =
      (h i * (z j - ⟪u i, T.normals j⟫)) • (X i * X j) := by
    rw [← smul_smul, ← mul_smul_comm, ← smul_mul_assoc]
  have hF (i j) : F i j + F j i ∈ polytopeAnnIdeal T := by
    rw [he, he, mul_comm (X j), ← add_smul]
    by_cases hface : ∃ J ∈ T.vertices, ({i, j} : Finset _) ⊆ J
    · have hbar := hu i j hface
      rw [real_inner_comm, inner_sub_left, inner_sub_right, inner_sub_right] at hbar
      have hz : h i * (z j - ⟪u i, T.normals j⟫) +
          h j * (z i - ⟪u j, T.normals i⟫) = 0 := by
        simp only [z, hp, real_inner_smul_right]
        linear_combination h i * h j * hbar
      rw [hz, zero_smul]
      exact (polytopeAnnIdeal T).zero_mem
    · have hij : i ≠ j := by
        rintro rfl
        obtain ⟨J, hJ, hi⟩ := T.incident_facet i
        exact hface ⟨J, hJ, by simpa using hi⟩
      have hxy := prod_X_mem_polytopeAnnIdeal_of_not_face T (by omega) ⟨h, hh⟩ hface
      rw [Finset.prod_pair hij] at hxy
      exact (polytopeAnnIdeal T).smul_of_tower_mem _ hxy
  have hm := sum_mem_of_pairwise _ F hF
  have hr : ∑ i, ∑ j, F i j =
      supportLinearForm h * supportLinearForm z -
        ∑ i, (h i • X i) * ∑ j, ⟪u i, T.normals j⟫ • X j := by
    simp only [F, sub_smul, mul_sub, Finset.sum_sub_distrib, supportLinearForm_def,
      Finset.sum_mul, Finset.mul_sum, X]
    congr 1
    exact Finset.sum_comm
  rw [hr] at hm
  have ht : ∑ i, (h i • X i) * ∑ j, ⟪u i, T.normals j⟫ • X j ∈ polytopeAnnIdeal T :=
    (polytopeAnnIdeal T).sum_mem fun i _ => Ideal.mul_mem_left _ _
      (translationForm_mem_polytopeAnnIdeal T (by omega) ⟨h, hh⟩ (u i))
  have hsum := (polytopeAnnIdeal T).add_mem hm ht
  rw [sub_add_cancel] at hsum
  exact hsum

/-- At the given realization, one translation agrees with all radial
components of the velocity field. -/
theorem radial_translation (hd : 3 ≤ n) (hh : h ∈ T.cone)
    (hp : ∀ i, T.normals i = h i • p i)
    (hu : ∀ i j, (∃ J ∈ T.vertices, ({i, j} : Finset _) ⊆ J) →
      ⟪p i - p j, u i - u j⟫ = 0) :
    ∃ t, ∀ i, ⟪p i, u i - t⟫ = 0 := by
  let z i := ⟪u i, T.normals i⟫
  let Z : MvPolynomial.homogeneousSubmodule (Fin (m + 1)) ℝ 1 :=
    ⟨supportLinearForm z, isHomogeneous_supportLinearForm z⟩
  have hHL := PaperLib.SimplePolytope.satisfiesHardLefschetz_of_cone (by omega) T hh
  have hz : supportLinearForm z ∈ polytopeAnnIdeal T := by
    have hzero : lefschetzMulMap T h 1 (Submodule.Quotient.mk Z) = 0 := by
      rw [lefschetzMulMap_apply, Submodule.Quotient.mk_eq_zero]
      exact radial_product T p u hd hh hp hu
    have hinj := hHL.injective_lefschetzMulMap (k := 1) (by omega)
    rw [injective_iff_map_eq_zero] at hinj
    have hZ := hinj _ hzero
    rw [Submodule.Quotient.mk_eq_zero] at hZ
    exact hZ
  obtain ⟨t, ht⟩ := mem_translationSubspace_iff.mp
    ((supportLinearForm_mem_polytopeAnnIdeal_iff T (by omega) ⟨h, hh⟩ z).mp hz)
  refine ⟨t, fun i => ?_⟩
  have hn : h i ≠ 0 := by
    intro he
    have ht' := T.norm_normals i
    simp [hp, he] at ht'
  have he : ⟪t, T.normals i⟫ = ⟪u i, T.normals i⟫ := ht i
  rw [hp, real_inner_smul_right, real_inner_smul_right] at he
  rw [real_inner_comm, inner_sub_left, mul_left_cancel₀ hn he, sub_self]

end Cubical.Rigidity

end Papers.arxiv_2612_40165
