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

public import Papers.HeineShephard.VolumePolynomial.BodyNormalization
public import Papers.HeineShephard.VolumePolynomial.Foundation
public import Papers.HeineShephard.VolumePolynomial.HigherLiftFrame
public import Papers.HeineShephard.VolumePolynomial.PolynomialCoordinates
public import Papers.HeineShephard.VolumePolynomial.SlopeAtomKernel

namespace Papers.HeineShephard

@[expose] public section HigherLiftFiberFrame

noncomputable section

/-!
# The actual fiber frame of an arbitrary lifted realization

The planes, total fiber body, quotient measure, and positive Jacobian are
constructed from the realizing tuple. The volume identity is a transported
identity of the original bodies, before any independence of the three
planes is proved.
-/

open Set MeasureTheory Module
open scoped Pointwise BigOperators

namespace VolumePolynomials.HigherLift

open ConvexFibers FiberVolume

/-- Lifted cubic-slice realization in a frame with three pairwise spanning planes. -/
structure FiberFrameData (k : ℕ) (α s z : ℝ) where
  /-- First body decomposed into three-coordinate fibres over the k-dimensional base. -/
  F : ConvexBody (Space 3 × Space k)
  /-- Second body in the common three-dimensional frame. -/
  B : Body 3
  /-- Third body in the common three-dimensional frame. -/
  C : Body 3
  /-- Positive Jacobian factor in the lifted cubic-slice volume identity. -/
  J : ℝ
  J_pos : 0 < J
  /-- Three two-dimensional subspaces whose distinct pairs span three-space. -/
  P : Fin 3 → Submodule ℝ (Space 3)
  planes : ∀ i, finrank ℝ (P i) = 2
  pair_spans : ∀ i j, i ≠ j → P i ⊔ P j = ⊤
  fibers_in_plane : ∀ y, fiberSet F y ⊆ P 0
  B_in_plane : (B : Set (Space 3)) ⊆ P 1
  C_in_plane : (C : Set (Space 3)) ⊆ P 2
  projection_pos : 0 < volume.real (projection F)
  volume_identity : ∀ t : Fin 3 → ℝ, (∀ i, 0 ≤ t i) →
    J * volume.real ((t 0 • F + embedBody (U := Space k) (t 1 • B + t 2 • C) :
      ConvexBody (Space 3 × Space k)) : Set (Space 3 × Space k)) =
      evaluate (coefficients k α s z) t

theorem sectionPlane_finrank_of_le {k : ℕ}
    (V W : Submodule ℝ (Space (3 + k))) (hVW : V ≤ W)
    (hdW : finrank ℝ W = 3) (hdV : finrank ℝ V = 2) :
    finrank ℝ (sectionPlane V W hdW) = 2 := by
  apply sectionPlane_finrank
  exact (congrArg (fun S : Submodule ℝ (Space (3 + k)) => finrank ℝ S)
    (inf_eq_left.mpr hVW)).trans hdV

theorem sectionPlane_sup_eq_top {k : ℕ}
    (H V W : Submodule ℝ (Space (3 + k))) (hVW : V ≤ W)
    (hspan : W ≤ H ⊔ V) (hdW : finrank ℝ W = 3) :
    sectionPlane H W hdW ⊔ sectionPlane V W hdW = ⊤ := by
  apply top_unique
  intro x _
  let w : W := (threeFrameLeft W hdW).symm x
  obtain ⟨u, hu, v, hv, huv⟩ := Submodule.mem_sup.mp (hspan w.property)
  have huW : u ∈ W := by
    have heq : u = (w : Space (3 + k)) - v := by rw [← huv]; abel
    rw [heq]
    exact W.sub_mem w.property (hVW hv)
  let u' : W := ⟨u, huW⟩
  let v' : W := ⟨v, hVW hv⟩
  apply Submodule.mem_sup.mpr
  refine ⟨threeFrameLeft W hdW u', ⟨u', hu, rfl⟩,
    threeFrameLeft W hdW v', ⟨v', hv, rfl⟩, ?_⟩
  rw [← map_add]
  have heq : u' + v' = w := Subtype.ext huv
  rw [heq]
  exact (threeFrameLeft W hdW).apply_symm_apply x

theorem coordinate_body_in_plane {k : ℕ}
    (V W U : Submodule ℝ (Space (3 + k))) (hVW : V ≤ W)
    (hWU : IsCompl W U) (hdW : finrank ℝ W = 3) (hdU : finrank ℝ U = k)
    (K : Body (3 + k)) (hKV : (K : Set (Space (3 + k))) ⊆ V) :
    (mapBody (ContinuousLinearMap.fst ℝ (Space 3) (Space k))
      (mapBody (threeFrame W U hWU hdW hdU).toContinuousLinearMap K) : Set (Space 3)) ⊆
      sectionPlane V W hdW := by
  rintro x ⟨_, ⟨p, hp, rfl⟩, hpx⟩
  refine ⟨(⟨p, hVW (hKV hp)⟩ : W), hKV hp, ?_⟩
  have ht := congrArg Prod.fst
    (threeFrame_on_left W U hWU hdW hdU ⟨p, hVW (hKV hp)⟩)
  exact ht.symm.trans hpx

theorem threeFrame_projection_positive {k : ℕ}
    (W U : Submodule ℝ (Space (3 + k)))
    (hWU : IsCompl W U) (hdW : finrank ℝ W = 3) (hdU : finrank ℝ U = k)
    (A B : Body (3 + k)) (hA0 : (0 : Space (3 + k)) ∈ A)
    (hBW : (B : Set (Space (3 + k))) ⊆ W)
    (hfull : linearHull (A + B) = ⊤) :
    0 < volume.real (projection (mapBody
      (threeFrame W U hWU hdW hdU).toContinuousLinearMap A)) := by
  let T := threeFrame W U hWU hdW hdU
  let snd := ContinuousLinearMap.snd ℝ (Space 3) (Space k)
  let F := mapBody T.toContinuousLinearMap A
  let Z := mapBody snd F
  have hfullT := SubspaceCoordinates.linearHull_map_eq_top T.toContinuousLinearMap T.surjective
    (A + B) hfull
  have hfullZ := SubspaceCoordinates.linearHull_map_eq_top snd
    (show Function.Surjective snd from fun y => ⟨(0, y), rfl⟩)
    (mapBody T.toContinuousLinearMap (A + B)) hfullT
  have hmapB : mapBody snd (mapBody T.toContinuousLinearMap B) = 0 := by
    rw [frame_body_in_threeSpace W U hWU hdW hdU B hBW]
    exact FiberGrowth.map_snd_embedBody _
  rw [mapBody_add, mapBody_add, hmapB, add_zero] at hfullZ
  have hZ0 : (0 : Space k) ∈ Z := ⟨0, ⟨0, hA0, map_zero _⟩, map_zero _⟩
  have hp := (bodyVolume_pos_iff_linearHull_eq_top hZ0).mpr hfullZ
  exact hp

theorem exists_fiberFrameData {k : ℕ} {α s z : ℝ} (hα : 0 < α) (hs : 0 < s)
    {K : Fin 3 → Body (3 + k)} (hK : Realizes K (coefficients k α s z)) :
    Nonempty (FiberFrameData k α s z) := by
  classical
  choose p hp using fun i => (K i).nonempty
  let L : Fin 3 → Body (3 + k) := fun i => translateBody (-p i) (K i)
  have hL : Realizes L (coefficients k α s z) := hK.translate (fun i => -p i)
  have h0 (i : Fin 3) : (0 : Space (3 + k)) ∈ L i := zero_mem_translateBody_neg (hp i)
  obtain ⟨hdH, hdB, hdC, hdW, hHB, hHC⟩ := centered_dimensions hα hs hL h0
  obtain ⟨U, hUH, hWU, hdU, hdE, hsplit⟩ := lifted_subspaces hα hs hL h0
  let H := linearHull (L 0)
  let W := linearHull (L 1) ⊔ linearHull (L 2)
  let T := threeFrame W U hWU hdW hdU
  let F := mapBody T.toContinuousLinearMap (L 0)
  let B := mapBody (ContinuousLinearMap.fst ℝ (Space 3) (Space k))
    (mapBody T.toContinuousLinearMap (L 1))
  let C := mapBody (ContinuousLinearMap.fst ℝ (Space 3) (Space k))
    (mapBody T.toContinuousLinearMap (L 2))
  let P : Fin 3 → Submodule ℝ (Space 3) :=
    ![sectionPlane H W hdW, sectionPlane (linearHull (L 1)) W hdW,
      sectionPlane (linearHull (L 2)) W hdW]
  have hBW : (L 1 : Set (Space (3 + k))) ⊆ W :=
    fun _ hx => (le_sup_left : linearHull (L 1) ≤ W) (mem_linearHull hx)
  have hCW : (L 2 : Set (Space (3 + k))) ⊆ W :=
    fun _ hx => (le_sup_right : linearHull (L 2) ≤ W) (mem_linearHull hx)
  have hBembed : mapBody T.toContinuousLinearMap (L 1) = embedBody B :=
    frame_body_in_threeSpace W U hWU hdW hdU (L 1) hBW
  have hCembed : mapBody T.toContinuousLinearMap (L 2) = embedBody C :=
    frame_body_in_threeSpace W U hWU hdW hdU (L 2) hCW
  refine ⟨⟨F, B, C, LinearFrame.volumeFactor T, ?_, P, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · exact_mod_cast LinearFrame.volumeFactor_pos T
  · intro i
    fin_cases i
    · exact sectionPlane_finrank H W hdW hdE
    · exact sectionPlane_finrank_of_le (linearHull (L 1)) W le_sup_left hdW hdB
    · exact sectionPlane_finrank_of_le (linearHull (L 2)) W le_sup_right hdW hdC
  · have h01 : P 0 ⊔ P 1 = ⊤ := by
      apply sectionPlane_sup_eq_top H (linearHull (L 1)) W le_sup_left _ hdW
      change W ≤ linearHull (L 0) ⊔ linearHull (L 1)
      rw [hHB]
      exact le_top
    have h02 : P 0 ⊔ P 2 = ⊤ := by
      apply sectionPlane_sup_eq_top H (linearHull (L 2)) W le_sup_right _ hdW
      change W ≤ linearHull (L 0) ⊔ linearHull (L 2)
      rw [hHC]
      exact le_top
    have h12 : P 1 ⊔ P 2 = ⊤ :=
      sectionPlane_sup_eq_top (linearHull (L 1)) (linearHull (L 2)) W le_sup_right le_rfl hdW
    intro i j hij
    fin_cases i <;> fin_cases j
    all_goals first | exact (hij rfl).elim | exact h01 | exact h02 | exact h12 |
      exact (sup_comm _ _).trans h01 | exact (sup_comm _ _).trans h02 |
      exact (sup_comm _ _).trans h12
  · intro y
    exact frame_fiber_subset_plane H W U hWU hUH hdW hdU (L 0)
      (fun _ hx => mem_linearHull hx) y
  · exact coordinate_body_in_plane (linearHull (L 1)) W U le_sup_left hWU hdW hdU
      (L 1) (fun _ hx => mem_linearHull hx)
  · exact coordinate_body_in_plane (linearHull (L 2)) W U le_sup_right hWU hdW hdU
      (L 2) (fun _ hx => mem_linearHull hx)
  · apply threeFrame_projection_positive W U hWU hdW hdU (L 0) (L 1) (h0 0) hBW
    rw [linearHull_add (h0 0) (h0 1)]
    exact hHB
  · intro t ht
    have hsum : mapBody T.toContinuousLinearMap (weightedSum L t) =
        t 0 • F + embedBody (t 1 • B + t 2 • C) := by
      simp only [weightedSum, Fin.sum_univ_three, mapBody_add, mapBody_smul,
        hBembed, hCembed, embedBody, mapBody_add, mapBody_smul]
      exact add_assoc _ _ _
    have hv := LinearFrame.realVolume_eq_factor_mul_image T
      (weightedSum L t : Set (Space (3 + k)))
    have heq : volume.real (T '' (weightedSum L t : Set (Space (3 + k)))) =
        volume.real ((t 0 • F + embedBody (U := Space k) (t 1 • B + t 2 • C) :
          ConvexBody (Space 3 × Space k)) : Set (Space 3 × Space k)) := by
      exact congrArg (fun S : ConvexBody (Space 3 × Space k) =>
        volume.real (S : Set (Space 3 × Space k))) hsum
    rw [heq] at hv
    exact hv.symm.trans (hL t ht).symm

end VolumePolynomials.HigherLift

end
end HigherLiftFiberFrame

@[expose] public section PlaneCoordinates

noncomputable section

/-!
# Coordinates for three planes in general position

A nonzero vector on each pairwise intersection gives a basis. The vanishing
of the corresponding coordinate characterizes each original plane exactly.
The construction applies to every real three-dimensional normed space and
does not assume preselected normals or an orthogonal configuration.
-/

open Set Module
open scoped BigOperators

namespace VolumePolynomials.PlaneCoordinates

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

theorem pair_intersection_nonzero (hdim : finrank ℝ E = 3)
    (P Q : Submodule ℝ E) (hP : finrank ℝ P = 2) (hQ : finrank ℝ Q = 2) :
    P ⊓ Q ≠ ⊥ := by
  intro hzero
  have h := Submodule.finrank_sup_add_finrank_inf_eq P Q
  have hle := (P ⊔ Q).finrank_le
  rw [hzero, finrank_bot, hP, hQ, add_zero] at h
  rw [hdim] at hle
  omega

theorem exists_coordinate_vectors (hdim : finrank ℝ E = 3)
    (P : Fin 3 → Submodule ℝ E) (hP : ∀ i, finrank ℝ (P i) = 2)
    (htriple : P 0 ⊓ P 1 ⊓ P 2 = ⊥) :
    ∃ v : Fin 3 → E, (∀ i, v i ∉ P i) ∧ ∀ i j, i ≠ j → v i ∈ P j := by
  obtain ⟨v0, hv0, hn0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (pair_intersection_nonzero hdim (P 1) (P 2) (hP 1) (hP 2))
  obtain ⟨v1, hv1, hn1⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (pair_intersection_nonzero hdim (P 0) (P 2) (hP 0) (hP 2))
  obtain ⟨v2, hv2, hn2⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (pair_intersection_nonzero hdim (P 0) (P 1) (hP 0) (hP 1))
  have hnP0 : v0 ∉ P 0 := by
    intro h0
    have hmem : v0 ∈ P 0 ⊓ P 1 ⊓ P 2 := ⟨⟨h0, hv0.1⟩, hv0.2⟩
    rw [htriple, Submodule.mem_bot] at hmem
    exact hn0 hmem
  have hnP1 : v1 ∉ P 1 := by
    intro h1
    have hmem : v1 ∈ P 0 ⊓ P 1 ⊓ P 2 := ⟨⟨hv1.1, h1⟩, hv1.2⟩
    rw [htriple, Submodule.mem_bot] at hmem
    exact hn1 hmem
  have hnP2 : v2 ∉ P 2 := by
    intro h2
    have hmem : v2 ∈ P 0 ⊓ P 1 ⊓ P 2 := ⟨hv2, h2⟩
    rw [htriple, Submodule.mem_bot] at hmem
    exact hn2 hmem
  refine ⟨![v0, v1, v2], ?_, ?_⟩
  · intro i
    fin_cases i <;> assumption
  · intro i j hij
    fin_cases i
    · fin_cases j
      · exact (hij rfl).elim
      · exact hv0.1
      · exact hv0.2
    · fin_cases j
      · exact hv1.1
      · exact (hij rfl).elim
      · exact hv1.2
    · fin_cases j
      · exact hv2.1
      · exact hv2.2
      · exact (hij rfl).elim

omit [FiniteDimensional ℝ E] in
theorem independent_coordinate_vectors (P : Fin 3 → Submodule ℝ E)
    (v : Fin 3 → E) (hnot : ∀ i, v i ∉ P i)
    (hmem : ∀ i j, i ≠ j → v i ∈ P j) : LinearIndependent ℝ v := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro a ha i
  have hrest : (∑ j ∈ Finset.univ.erase i, a j • v j) ∈ P i := by
    apply Submodule.sum_mem
    intro j hj
    exact (P i).smul_mem (a j) (hmem j i (Finset.ne_of_mem_erase hj))
  have hsplit : a i • v i + ∑ j ∈ Finset.univ.erase i, a j • v j = 0 := by
    rw [Finset.add_sum_erase Finset.univ (fun j => a j • v j) (Finset.mem_univ i)]
    exact ha
  have hai : a i • v i ∈ P i := by
    have heq : a i • v i = -(∑ j ∈ Finset.univ.erase i, a j • v j) := by
      exact eq_neg_of_add_eq_zero_left hsplit
    rw [heq]
    exact (P i).neg_mem hrest
  by_contra hne
  exact hnot i ((P i).smul_mem_iff hne |>.mp hai)

omit [FiniteDimensional ℝ E] in
theorem coordinate_zero_iff_mem (P : Fin 3 → Submodule ℝ E)
    (b : Basis (Fin 3) ℝ E) (hnot : ∀ i, b i ∉ P i)
    (hmem : ∀ i j, i ≠ j → b i ∈ P j) (i : Fin 3) (x : E) :
    b.equivFun x i = 0 ↔ x ∈ P i := by
  classical
  constructor
  · intro hz
    rw [← b.sum_equivFun x]
    apply Submodule.sum_mem
    intro j _
    by_cases hji : j = i
    · subst j
      rw [hz, zero_smul]
      exact (P i).zero_mem
    · exact (P i).smul_mem _ (hmem j i hji)
  · intro hx
    have hrest : (∑ j ∈ Finset.univ.erase i, b.equivFun x j • b j) ∈ P i := by
      apply Submodule.sum_mem
      intro j hj
      exact (P i).smul_mem _ (hmem j i (Finset.ne_of_mem_erase hj))
    have hsplit : b.equivFun x i • b i +
        ∑ j ∈ Finset.univ.erase i, b.equivFun x j • b j = x := by
      rw [Finset.add_sum_erase Finset.univ
        (fun j => b.equivFun x j • b j) (Finset.mem_univ i)]
      exact b.sum_equivFun x
    have hi : b.equivFun x i • b i ∈ P i := by
      have heq : b.equivFun x i • b i = x -
          ∑ j ∈ Finset.univ.erase i, b.equivFun x j • b j := by
        exact eq_sub_iff_add_eq.mpr hsplit
      rw [heq]
      exact (P i).sub_mem hx hrest
    by_contra hne
    exact hnot i ((P i).smul_mem_iff hne |>.mp hi)

/-- The geometric planes become the three coordinate planes, with both
directions of the membership equivalence retained. -/
theorem exists_plane_coordinates (hdim : finrank ℝ E = 3)
    (P : Fin 3 → Submodule ℝ E) (hP : ∀ i, finrank ℝ (P i) = 2)
    (htriple : P 0 ⊓ P 1 ⊓ P 2 = ⊥) :
    ∃ T : E ≃L[ℝ] Space 3, ∀ i : Fin 3, ∀ x : E, x ∈ P i ↔ T x i = 0 := by
  obtain ⟨v, hnot, hmem⟩ := exists_coordinate_vectors hdim P hP htriple
  have hli := independent_coordinate_vectors P v hnot hmem
  let b : Basis (Fin 3) ℝ E := basisOfLinearIndependentOfCardEqFinrank hli
    (by simpa using hdim.symm)
  have hb : ∀ i, b i = v i := by
    intro i
    exact congrFun (coe_basisOfLinearIndependentOfCardEqFinrank hli
      (by simpa using hdim.symm)) i
  refine ⟨b.equivFun.toContinuousLinearEquiv, ?_⟩
  intro i x
  exact (coordinate_zero_iff_mem P b (by simpa only [hb] using hnot)
    (by simpa only [hb] using hmem) i x).symm

end VolumePolynomials.PlaneCoordinates

end
end PlaneCoordinates

@[expose] public section TrivariateMixedVolume

noncomputable section

/-! The exact ten-term cubic expansion of actual three-dimensional volume.
The factors three and six come from expanding the genuine multilinear map.
The planar seven-term specialization is a consequence of zero pure volumes. -/

open Set MeasureTheory Module
open scoped BigOperators Pointwise

namespace VolumePolynomials

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  (μ : Measure E) [Measure.IsAddHaarMeasure μ]

/-- Mixed volume of the ordered triple under the given measure. -/
def mixedVolume3 (A B C : ConvexBody E) : ℝ := mixedVolume μ ![A, B, C]

theorem mixedVolume3_swap_first (A B C : ConvexBody E) :
    mixedVolume3 μ B A C = mixedVolume3 μ A B C := by
  have h := mixedVolume_reindex μ (![A, B, C] : Fin 3 → ConvexBody E) (Equiv.swap 0 1)
  have heq : (fun i => (![A, B, C] : Fin 3 → ConvexBody E) ((Equiv.swap 0 1) i)) =
      ![B, A, C] := by
    funext i
    fin_cases i <;> simp [Equiv.swap_apply_def]
  simpa only [heq, mixedVolume3] using h

theorem mixedVolume3_swap_last (A B C : ConvexBody E) :
    mixedVolume3 μ A C B = mixedVolume3 μ A B C := by
  have h := mixedVolume_reindex μ (![A, B, C] : Fin 3 → ConvexBody E) (Equiv.swap 1 2)
  have heq : (fun i => (![A, B, C] : Fin 3 → ConvexBody E) ((Equiv.swap 1 2) i)) =
      ![A, C, B] := by
    funext i
    fin_cases i <;> simp [Equiv.swap_apply_def]
  simpa only [heq, mixedVolume3] using h

theorem mixedVolume3_cycle (A B C : ConvexBody E) :
    mixedVolume3 μ B C A = mixedVolume3 μ A B C := by
  rw [mixedVolume3_swap_last μ B A C, mixedVolume3_swap_first μ A B C]

theorem mixedVolume3_diagonal (hdim : finrank ℝ E = 3) (A : ConvexBody E) :
    mixedVolume3 μ A A A = μ.real (A : Set E) := by
  have heq : (![A, A, A] : Fin 3 → ConvexBody E) = fun _ => A := by
    funext i
    fin_cases i <;> rfl
  simpa only [mixedVolume3, heq] using mixedVolume_diagonal μ hdim A

/-- Equivalence between a family of three entries and an ordered triple. -/
def tripleTupleEquiv (ι : Type*) : (Fin 3 → ι) ≃ ι × (ι × ι) where
  toFun f := (f 0, f 1, f 2)
  invFun p := ![p.1, p.2.1, p.2.2]
  left_inv f := by funext i; fin_cases i <;> rfl
  right_inv p := by cases p; rfl

theorem sum_three_functions {ι : Type*} [Fintype ι] (f : (Fin 3 → ι) → ℝ) :
    (∑ p : Fin 3 → ι, f p) = ∑ a, ∑ b, ∑ c, f ![a, b, c] := by
  classical
  calc
    _ = ∑ p : ι × (ι × ι), f ![p.1, p.2.1, p.2.2] :=
      Fintype.sum_equiv (tripleTupleEquiv ι) _ _ (fun p =>
        congrArg f ((tripleTupleEquiv ι).left_inv p).symm)
    _ = _ := by simp only [Fintype.sum_prod_type]

theorem mixedVolume_weighted_sum_expansion {n d : ℕ}
    (K : Fin n → ConvexBody E) (t : Fin n → ℝ) (ht : ∀ i, 0 ≤ t i) :
    mixedVolume μ (fun _ : Fin d => ∑ i, t i • K i) =
      ∑ p : Fin d → Fin n, (∏ j, t (p j)) * mixedVolume μ (fun j => K (p j)) := by
  have h := (mixedVolumeMultilinear μ d).map_sum (fun (_ : Fin d) (i : Fin n) => t i • K i)
  rw [mixedVolumeMultilinear_apply] at h
  rw [h]
  apply Finset.sum_congr rfl
  intro p _
  exact mixedVolume_independent_smul μ (fun j => K (p j)) (fun j => t (p j)) (fun j => ht (p j))

theorem trivariate_volume_formula (hdim : finrank ℝ E = 3)
    (A B C : ConvexBody E) {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    μ.real (a • A + b • B + c • C : Set E) =
      a ^ 3 * μ.real (A : Set E) + b ^ 3 * μ.real (B : Set E) + c ^ 3 * μ.real (C : Set E) +
      3 * a ^ 2 * b * mixedVolume3 μ A A B +
      3 * a ^ 2 * c * mixedVolume3 μ A A C +
      3 * a * b ^ 2 * mixedVolume3 μ B B A +
      3 * b ^ 2 * c * mixedVolume3 μ B B C +
      3 * a * c ^ 2 * mixedVolume3 μ C C A +
      3 * b * c ^ 2 * mixedVolume3 μ C C B +
      6 * a * b * c * mixedVolume3 μ A B C := by
  let K : Fin 3 → ConvexBody E := ![A, B, C]
  let t : Fin 3 → ℝ := ![a, b, c]
  have ht : ∀ i, 0 ≤ t i := by intro i; fin_cases i <;> assumption
  have h := mixedVolume_weighted_sum_expansion μ (d := 3) K t ht
  rw [mixedVolume_diagonal μ hdim] at h
  rw [sum_three_functions] at h
  have htuple (i j l : Fin 3) : (fun r => K (![i, j, l] r)) = ![K i, K j, K l] := by
    funext r
    fin_cases r <;> rfl
  simp only [Fin.sum_univ_three, Fin.prod_univ_three, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, htuple] at h
  change μ.real (a • A + b • B + c • C : Set E) = _ at h
  have hAAA := mixedVolume3_diagonal μ hdim A
  have hBBB := mixedVolume3_diagonal μ hdim B
  have hCCC := mixedVolume3_diagonal μ hdim C
  have hABA := mixedVolume3_swap_last μ A A B
  have hBAA := (mixedVolume3_cycle μ A B A).trans hABA
  have hACA := mixedVolume3_swap_last μ A A C
  have hCAA := (mixedVolume3_cycle μ A C A).trans hACA
  have hBAB := mixedVolume3_swap_last μ B B A
  have hABB := (mixedVolume3_cycle μ B A B).trans hBAB
  have hBCB := mixedVolume3_swap_last μ B B C
  have hCBB := (mixedVolume3_cycle μ B C B).trans hBCB
  have hCAC := mixedVolume3_swap_last μ C C A
  have hACC := (mixedVolume3_cycle μ C A C).trans hCAC
  have hCBC := mixedVolume3_swap_last μ C C B
  have hBCC := (mixedVolume3_cycle μ C B C).trans hCBC
  have hACB := mixedVolume3_swap_last μ A B C
  have hBAC := mixedVolume3_swap_first μ A B C
  have hBCA := mixedVolume3_cycle μ A B C
  have hCAB : mixedVolume3 μ C A B = mixedVolume3 μ A B C :=
    (mixedVolume3_cycle μ B C A).trans hBCA
  have hCBA : mixedVolume3 μ C B A = mixedVolume3 μ A B C :=
    (mixedVolume3_swap_first μ B C A).trans hBCA
  change mixedVolume μ ![A, A, A] = μ.real (A : Set E) at hAAA
  dsimp only [mixedVolume3] at hBBB hCCC hABA hBAA hACA hCAA hBAB hABB hBCB hCBB
  dsimp only [mixedVolume3] at hCAC hACC hCBC hBCC hACB hBAC hBCA hCAB hCBA ⊢
  dsimp only [K, t, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons] at h
  simp only [Matrix.head_cons, Matrix.tail_cons] at h
  rw [hAAA, hBBB, hCCC, hABA, hBAA, hACA, hCAA, hBAB, hABB, hBCB, hCBB,
    hCAC, hACC, hCBC, hBCC, hACB, hBAC, hBCA, hCAB, hCBA] at h
  rw [h]
  ring

theorem trivariate_volume_formula_planar (hdim : finrank ℝ E = 3)
    (A B C : ConvexBody E) (hA : μ.real (A : Set E) = 0)
    (hB : μ.real (B : Set E) = 0) (hC : μ.real (C : Set E) = 0)
    {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    μ.real (a • A + b • B + c • C : Set E) =
      3 * a ^ 2 * b * mixedVolume3 μ A A B +
      3 * a ^ 2 * c * mixedVolume3 μ A A C +
      3 * a * b ^ 2 * mixedVolume3 μ B B A +
      3 * b ^ 2 * c * mixedVolume3 μ B B C +
      3 * a * c ^ 2 * mixedVolume3 μ C C A +
      3 * b * c ^ 2 * mixedVolume3 μ C C B +
      6 * a * b * c * mixedVolume3 μ A B C := by
  simpa only [hA, hB, hC, mul_zero, zero_add] using
    trivariate_volume_formula μ hdim A B C ha hb hc

end VolumePolynomials

end
end TrivariateMixedVolume

@[expose] public section Holonomy
noncomputable section

/-!
Algebraic lemmas for the return map.
This file does not assert the geometric realization theorem or the natural-boundary theorem.
-/

namespace VolumePolynomials.Holonomy

/-- The return map expressed in planar coordinates. -/
def returnMap (p : ℝ × ℝ) : ℝ × ℝ := (p.2, -p.1 + (2 / 3 : ℝ) * p.2)

/-- The positive quadratic form preserved by the return map. -/
def preservedForm (p : ℝ × ℝ) : ℝ := p.1 ^ 2 - (2 / 3 : ℝ) * p.1 * p.2 + p.2 ^ 2

theorem preservedForm_eq_squares (p : ℝ × ℝ) :
    preservedForm p = (p.1 - p.2 / 3)^2 + (8 / 9 : ℝ) * p.2^2 := by
  dsimp [preservedForm]
  ring

theorem preservedForm_nonneg (p : ℝ × ℝ) : 0 ≤ preservedForm p := by
  rw [preservedForm_eq_squares]
  positivity

theorem preservedForm_eq_zero_iff (p : ℝ × ℝ) : preservedForm p = 0 ↔ p = 0 := by
  constructor
  · intro h
    rw [preservedForm_eq_squares] at h
    have hy : p.2 = 0 := by nlinarith [sq_nonneg (p.1 - p.2 / 3), sq_nonneg p.2]
    have hx : p.1 = 0 := by simpa [hy] using h
    exact Prod.ext hx hy
  · rintro rfl
    norm_num [preservedForm]

theorem preservedForm_pos {p : ℝ × ℝ} (hp : p ≠ 0) : 0 < preservedForm p := by
  exact lt_of_le_of_ne (preservedForm_nonneg p)
    (fun h => hp ((preservedForm_eq_zero_iff p).mp h.symm))

theorem returnMap_preserves (p : ℝ × ℝ) :
    preservedForm (returnMap p) = preservedForm p := by
  dsimp [returnMap, preservedForm]
  ring

/-- `I - lam M` has positive determinant for every real parameter lam. -/
theorem fixed_translation_determinant_pos (lam : ℝ) :
    0 < 1 - (2 / 3 : ℝ) * lam + lam ^ 2 := by
  nlinarith [sq_nonneg (lam - 1/3)]

/-- Integral recurrence obtained from `3 M`; `b(n+1)` has no factors of three. -/
def b : ℕ → ℤ
  | 0 => 0
  | 1 => 1
  | n + 2 => 2 * b (n + 1) - 9 * b n

@[simp] theorem b_zero : b 0 = 0 := rfl
@[simp] theorem b_one : b 1 = 1 := rfl
@[simp] theorem b_recurrence (n : ℕ) : b (n + 2) = 2 * b (n + 1) - 9 * b n := rfl

theorem b_mod_three (n : ℕ) : (b (n + 1) : ZMod 3) = (2 : ZMod 3)^n := by
  induction n with
  | zero => norm_num
  | succ n ih =>
      rw [show n + 1 + 1 = n + 2 by omega, b_recurrence]
      push_cast
      rw [show (9 : ZMod 3) = 0 by decide, zero_mul, sub_zero, ih, pow_succ]
      ring

theorem b_succ_ne_zero (n : ℕ) : b (n + 1) ≠ 0 := by
  intro h
  have hm := b_mod_three n
  rw [h] at hm
  simp only [Int.cast_zero] at hm
  have hunit : IsUnit (2 : ZMod 3) := ⟨⟨2, 2, by decide, by decide⟩, rfl⟩
  exact (hunit.pow n).ne_zero hm.symm

/-- The return map bundled as a continuous linear map. -/
def returnContinuous : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) where
  toFun := returnMap
  map_add' := by
    intro p q
    ext <;> simp only [returnMap, Prod.fst_add, Prod.snd_add]; ring
  map_smul' := by
    intro c p
    ext <;> simp only [returnMap, Prod.smul_fst, Prod.smul_snd, smul_eq_mul,
      RingHom.id_apply]; ring
  cont := continuous_snd.prodMk
    (continuous_fst.neg.add (continuous_const.mul continuous_snd))

@[simp] theorem returnContinuous_apply (p : ℝ × ℝ) : returnContinuous p = returnMap p := rfl

/-- Orbit of the generating vector e₁ under the actual matrix M. -/
def orbit : ℕ → ℝ × ℝ
  | 0 => (1, 0)
  | n + 1 => returnMap (orbit n)

@[simp] theorem orbit_zero : orbit 0 = (1, 0) := rfl
@[simp] theorem orbit_succ (n : ℕ) : orbit (n + 1) = returnMap (orbit n) := rfl

theorem orbit_form (n : ℕ) : preservedForm (orbit n) = 1 := by
  induction n with
  | zero => norm_num [orbit, preservedForm]
  | succ n ih => rw [orbit_succ, returnMap_preserves, ih]

theorem orbit_norm_le (n : ℕ) : ‖orbit n‖ ≤ 2 := by
  have hq := orbit_form n
  have hx : (8/9 : ℝ) * (orbit n).1^2 ≤ preservedForm (orbit n) := by
    dsimp [preservedForm]
    nlinarith [sq_nonneg ((orbit n).2 - (orbit n).1/3)]
  have hy : (8/9 : ℝ) * (orbit n).2^2 ≤ preservedForm (orbit n) := by
    dsimp [preservedForm]
    nlinarith [sq_nonneg ((orbit n).1 - (orbit n).2/3)]
  rw [Prod.norm_def, max_le_iff, Real.norm_eq_abs, Real.norm_eq_abs]
  constructor <;> rw [abs_le] <;> constructor <;> nlinarith

theorem orbit_eq_rational (n : ℕ) :
    orbit (n + 1) =
      (-3 * (b n : ℝ) / (3 : ℝ)^n, -(b (n + 1) : ℝ) / (3 : ℝ)^n) := by
  induction n with
  | zero => norm_num [orbit, returnMap, b]
  | succ n ih =>
      rw [orbit_succ, ih]
      ext <;> simp only [returnMap]
      · rw [pow_succ]
        field_simp
      · rw [show n + 1 + 1 = n + 2 by omega, b_recurrence, pow_succ]
        push_cast
        field_simp
        ring

theorem orbit_succ_snd_ne_zero (n : ℕ) : (orbit (n + 1)).2 ≠ 0 := by
  rw [orbit_eq_rational]
  dsimp
  exact div_ne_zero (neg_ne_zero.mpr (by exact_mod_cast b_succ_ne_zero n))
    (pow_ne_zero n (by norm_num))

/-- The standard oriented determinant on the plane. -/
def det (p q : ℝ × ℝ) : ℝ := p.1 * q.2 - p.2 * q.1

theorem det_returnMap (p q : ℝ × ℝ) :
    det (returnMap p) (returnMap q) = det p q := by
  dsimp [returnMap, det]
  ring

theorem det_orbit_add (i n : ℕ) : det (orbit i) (orbit (i + n)) = (orbit n).2 := by
  induction i with
  | zero => simp [det, orbit_zero]
  | succ i ih =>
      rw [show i + 1 + n = (i + n) + 1 by omega, orbit_succ, orbit_succ,
        det_returnMap, ih]

theorem det_orbit_ne_zero {i j : ℕ} (hij : i ≠ j) : det (orbit i) (orbit j) ≠ 0 := by
  rcases lt_or_gt_of_ne hij with hlt | hgt
  · obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_lt hlt
    simpa [Nat.add_assoc] using
      (show det (orbit i) (orbit (i + (n + 1))) ≠ 0 by
        rw [det_orbit_add]
        exact orbit_succ_snd_ne_zero n)
  · have hswap : det (orbit j) (orbit i) ≠ 0 := by
      obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_lt hgt
      simpa [Nat.add_assoc] using
        (show det (orbit j) (orbit (j + (n + 1))) ≠ 0 by
          rw [det_orbit_add]
          exact orbit_succ_snd_ne_zero n)
    intro h
    apply hswap
    dsimp [det] at *
    linarith

end VolumePolynomials.Holonomy

end
end Holonomy

end Papers.HeineShephard
