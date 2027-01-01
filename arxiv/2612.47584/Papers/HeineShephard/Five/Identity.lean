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

public import Papers.HeineShephard.Five.Compactness
public import Papers.HeineShephard.Five.Descent
public import Papers.HeineShephard.VolumePolynomial.MainSemialgebraicity

/-!
# Lemma 5.1. Comparison with a variable polytope

Telescope as in (5.2) and apply the mixed area formula at a common
refinement. Descending along flags gives the required face volumes even
when the normal fans are not in general position. A compactness argument
then removes the assumption that the summands are polytopes.
-/

@[expose] public section

noncomputable section

namespace Papers.HeineShephard.Comparison

open VolumePolynomials BodySupport PolytopeGeometry Finset
open Set MeasureTheory Module Filter
open scoped Pointwise Topology

variable {m n d : ℕ}

private theorem first_face (Q : Fan d) (K : Fin n → Body d)
    (hK : ∀ i, IsFiniteHull (K i : Set (Space d)))
    (u : Normal d) (v : Space d) (hv : u v = 1)
    (hd : m + 1 = d) {k : ℕ} (hk : k ≤ m) :
    Generated Q K (fun x P =>
      supportGap (weightedSum K x) P u *
        mixedVolume (kernelMeasure u)
          (fun j => kernelBody (blend m k (weightedSum K x) P j) u v hv)) := by
  have hn : u ≠ 0 := by
    intro he
    rw [he] at hv
    exact zero_ne_one hv
  let F := Q.face u hn
  let T := (LinearFrame.kernelPart u v hv).toContinuousLinearMap
  have hu : u ∈ F.cone := fun _ h => h
  have hi : Set.InjOn T F.directions := by
    have hz : ∀ x ∈ F.directions, u x = 0 := by
      intro x hx
      exact (Submodule.mem_dualAnnihilator _).mp (F.annihilates hu) _ hx
    intro x hx y hy he
    have hh := congrArg Subtype.val he
    change x - u x • v = y - u y • v at hh
    simpa only [hz x hx, hz y hy, zero_smul, sub_zero] using hh
  have he (P : Body d) (hP : Q.IsTest P) : F.projected T P = kernelBody P u v hv := by
    apply ConvexBody.ext
    change T '' (F.part P : Set (Space d)) =
      LinearFrame.kernelPart u v hv '' u.toExposed (P : Set (Space d))
    rw [Fan.Face.coe_part, F.test_face_eq hP (u := u) rfl]
    rfl
  have hdim : finrank ℝ (LinearMap.ker u.toLinearMap) = m := by
    apply Nat.succ.inj
    change finrank ℝ (LinearMap.ker u.toLinearMap) + 1 = m + 1
    rw [LinearFrame.finrank_kernel_add_one u v hv, hd]
    simp
  let A (i : Fin n) := kernelBody (K i) u v hv
  have hf (i : Fin n) : IsFiniteHull (A i : Set (LinearMap.ker u.toLinearMap)) :=
    kernelBody_isFiniteHull _ (hK i) _ _ _
  let : MeasureSpace (LinearMap.ker u.toLinearMap) := ⟨kernelMeasure u⟩
  let : Measure.IsAddHaarMeasure (volume : Measure (LinearMap.ker u.toLinearMap)) :=
    kernelMeasure_isAddHaarMeasure u
  have hg := descend_mixed K (u := u) k (a := 0) A hdim hk (by simpa using hd) hf hi hu
  refine hg.congr ?_
  intro x hx P hP
  rw [he P hP, show power (0 : Fin n → ℕ) x = 1 by simp [power], one_mul]
  congr 2
  funext j
  unfold blend
  split
  · exact (kernel_combination K u v hv hx).symm
  · rfl

/-- Each difference in (5.2) has its own comparison sum. -/
theorem Fan.mixed_difference (Q : Fan (m + 1)) (K : Fin n → Body (m + 1))
    (hK : ∀ i, IsFiniteHull (K i : Set (Space (m + 1)))) {k : ℕ} (hk : k ≤ m) :
    Generated Q K (fun x P =>
      mixedVolume volume (blend (m + 1) (k + 1) (weightedSum K x) P) -
      mixedVolume volume (blend (m + 1) k (weightedSum K x) P)) := by
  obtain ⟨R, hf, h0, hR, hQ⟩ := common_reference K Q.body hK Q.finite
  obtain ⟨D⟩ := frame_exists hf h0
  let term (i : Fin D.facets.count) (x : Fin n → ℝ) (P : Body (m + 1)) :=
    D.factor m i * (supportGap (weightedSum K x) P (D.facets.normal i) *
      mixedVolume (kernelMeasure (D.facets.normal i))
        (fun j => kernelBody (blend m k (weightedSum K x) P j)
          (D.facets.normal i) (D.v i) (D.unit i)))
  have ht (i : Fin D.facets.count) : Generated Q K (term i) :=
    (first_face Q K hK _ _ (D.unit i) rfl hk).scale (D.factor_nonneg m i)
  refine (Generated.sum univ term (fun i _ => ht i)).congr ?_
  intro x hx P hP
  have hs : IsSummand R (weightedSum K x) := IsSummand.weighted hR hx
  have hp := hQ.trans (hP.summand (Nat.succ_pos m))
  have hb : ∀ i, IsSummand R (blend m k (weightedSum K x) P i) := blend_summand hs hp
  rw [blend_succ, blend_permute_mixed _ _ hk,
    D.variation h0 _ hb, D.variation h0 _ hb, ← sum_sub_distrib]
  refine sum_congr rfl fun i _ => ?_
  unfold term Frame.factor supportGap
  ring

/-- Lemma 5.1 for polytopal inputs, with arbitrary nonnegative weights. -/
theorem Fan.generated (Q : Fan d) (hd : 0 < d) (K : Fin n → Body d)
    (hK : ∀ i, IsFiniteHull (K i : Set (Space d))) :
    Generated Q K (fun x P => volumeFunction K x - bodyVolume P) := by
  cases d with
  | zero => omega
  | succ m =>
    let f (k : ℕ) (x : Fin n → ℝ) (P : Body (m + 1)) :=
      mixedVolume volume (blend (m + 1) k (weightedSum K x) P)
    refine (Generated.sum (Finset.range (m + 1)) (fun k x P => f (k + 1) x P - f k x P)
      (fun _ hk => Q.mixed_difference K hK (Nat.le_of_lt_succ (mem_range.mp hk)))).congr ?_
    intro x _ P _
    rw [sum_range_sub (fun k => f k x P)]
    have he : finrank ℝ (Space (m + 1)) = m + 1 := by simp
    simp only [f, blend_full, blend_zero, mixedVolume_diagonal volume he]
    rfl

/-- Lemma 5.1. The normals in (5.1) are chosen before the weights and
the test polytope, with at most n + j entries per cone and monomial.
The fixed coordinate volume unit is the one used in §5.3. -/
theorem Fan.hasComparison (Q : Fan d) (hd : 0 < d) (K : Fin n → Body d) :
    HasComparison Q K (coefficientMap K) := by
  obtain ⟨L, hL, ht⟩ := mem_closure_iff_seq_limit.mp
    (dense_finiteHullBodyTuples (E := Space d) n K)
  refine HasComparison.limit ht ((continuous_coefficientMap n d).continuousAt.tendsto.comp ht)
    (fun l => (coefficientMap_realizes (L l)).evaluate_nonneg (fun _ => zero_le_one))
    (fun l => ?_)
  obtain ⟨A, hA, he⟩ := Q.generated hd (L l) (hL l)
  exact ⟨A, hA, fun x hx P hP => by
    rw [Function.comp_apply, coefficientMap_realizes (L l) x hx]
    exact he x hx P hP⟩

end Papers.HeineShephard.Comparison

end
