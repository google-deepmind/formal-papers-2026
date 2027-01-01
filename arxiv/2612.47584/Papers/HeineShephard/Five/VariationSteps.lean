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

public import Papers.HeineShephard.Five.FixedVariation

/-!
# Successive mixed differences

Start with k copies of Y and fill the remaining slots by P. Successive
mixed volumes differ in one slot. After the first step, translate the
summands in that slot to make every support coefficient nonnegative.
-/

@[expose] public section

noncomputable section

namespace Papers.HeineShephard.Comparison

open VolumePolynomials BodySupport PolytopeGeometry Finset
open Set MeasureTheory Module
open scoped Pointwise Topology

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {m n k : ℕ}

/-- A mixed-volume tuple, with k copies of the first body. -/
def blend (m k : ℕ) (Y P : ConvexBody E) : Fin m → ConvexBody E :=
  fun i => if i.val < k then Y else P

@[simp] theorem blend_zero (Y P : ConvexBody E) : blend m 0 Y P = fun _ => P := by
  funext i
  simp [blend]

@[simp] theorem blend_full (Y P : ConvexBody E) : blend m m Y P = fun _ => Y := by
  funext i
  simp [blend, i.isLt]

theorem blend_succ (Y P : ConvexBody E) :
    blend (m + 1) (k + 1) Y P = Fin.cons Y (blend m k Y P) := by
  funext i
  refine Fin.cases ?_ (fun j => ?_) i <;> simp [blend]

theorem blend_summand {R Y P : ConvexBody E} (hY : IsSummand R Y) (hP : IsSummand R P) :
    ∀ i, IsSummand R (blend m k Y P i) := by
  intro i
  unfold blend
  split
  · exact hY
  · exact hP

private theorem blend_permute (Y P : ConvexBody E) (hk : k ≤ m) :
    (fun i => blend (m + 1) k Y P (Equiv.swap (0 : Fin (m + 1)) ⟨k, by omega⟩ i)) =
      Fin.cons P (blend m k Y P) := by
  let j : Fin (m + 1) := ⟨k, by omega⟩
  funext i
  refine Fin.cases ?_ (fun a => ?_) i
  · simp [blend]
  · change blend (m + 1) k Y P (Equiv.swap 0 j a.succ) = _
    rw [Fin.cons_succ]
    by_cases h : a.succ = j
    · have hlt : a.val < k := by
        have hx := congrArg Fin.val h
        change a.val + 1 = k at hx
        omega
      rw [h, Equiv.swap_apply_right]
      simp [blend, hlt, show 0 < k by omega]
    · have hne : a.val + 1 ≠ k := fun he => h (Fin.ext he)
      rw [Equiv.swap_apply_of_ne_of_ne (Fin.succ_ne_zero a) h]
      simp only [blend, Fin.val_succ, show a.val + 1 < k ↔ a.val < k by omega]

/-- A weighted sum in a varying ambient space. -/
def combination (A : Fin n → ConvexBody E) (x : Fin n → ℝ) : ConvexBody E :=
  ∑ j, x j • A j

private theorem translated_support (A : Fin n → ConvexBody E) (p : Fin n → E)
    {x : Fin n → ℝ} (hx : ∀ i, 0 ≤ x i) (u : E →L[ℝ] ℝ) :
    support (translateBody (-(∑ j, x j • p j)) (combination A x)) u =
      ∑ j, x j * (support (A j) u - u (p j)) := by
  have he (z : E) : support (pointBody z) u = u z := by
    obtain ⟨y, hy, he⟩ := exists_support (pointBody z) u
    exact he.symm.trans (congrArg u (show y = z from hy))
  rw [translateBody, support_add, he, map_neg, map_sum, combination, support_combination A _ hx]
  simp only [map_smul, smul_eq_mul, mul_sub, sum_sub_distrib]
  ring

variable [FiniteDimensional ℝ E] [MeasureSpace E] [BorelSpace E]
  [Measure.IsAddHaarMeasure (volume : Measure E)]

theorem blend_permute_mixed (Y P : ConvexBody E) (hk : k ≤ m) :
    mixedVolume volume (blend (m + 1) k Y P) =
      mixedVolume volume (Fin.cons P (blend m k Y P)) := by
  rw [← blend_permute Y P hk, mixedVolume_reindex]

private theorem mixed_translate_first (A : ConvexBody E) (K : Fin m → ConvexBody E) (p : E) :
    mixedVolume volume (Fin.cons (translateBody p A) K) = mixedVolume volume (Fin.cons A K) := by
  rw [← mixedVolume_translate volume (Fin.cons A K)
    (Fin.cons p (fun _ : Fin m => (0 : E)))]
  congr 1
  funext j
  refine Fin.cases ?_ (fun _ => ?_) j <;> simp

variable [Nontrivial E] {R : ConvexBody E}

namespace Frame

/-- The factor 1/d from the mixed area formula includes the choice of
volume unit on the kernel. -/
def factor (D : Frame R) (m : ℕ) (i : Fin D.facets.count) : ℝ :=
  facetFrameFactor (D.facets.normal i) (D.v i) (D.unit i) / ((m + 1 : ℕ) : ℝ)

omit [Nontrivial E] in
theorem factor_nonneg (D : Frame R) (m : ℕ) (i : Fin D.facets.count) : 0 ≤ D.factor m i :=
  div_nonneg (facetFrameFactor_nonneg _ _ _) (by positivity)

/-- Expand the first slot and lower the ambient dimension. -/
theorem step (D : Frame R) (hint : (0 : E) ∈ interior (R : Set E))
    {A : Fin n → ConvexBody E} {P : ConvexBody E} (p : Fin n → E)
    (hA : ∀ i, IsSummand R (A i)) (hP : IsSummand R P)
    {x : Fin n → ℝ} (hx : ∀ i, 0 ≤ x i) (m k : ℕ) :
    mixedVolume volume (blend (m + 1) (k + 1) (combination A x) P) =
      ∑ i, ∑ j, (D.factor m i * (support (A j) (D.facets.normal i) - D.facets.normal i (p j))) *
        (x j * mixedVolume (kernelMeasure (D.facets.normal i))
          (blend m k
            (combination (fun l => kernelBody (A l) (D.facets.normal i) (D.v i) (D.unit i)) x)
            (kernelBody P (D.facets.normal i) (D.v i) (D.unit i)))) := by
  have hY : IsSummand R (combination A x) := IsSummand.weighted hA hx
  rw [blend_succ, ← mixed_translate_first _ _ (-(∑ j, x j • p j)),
    D.variation hint _ (blend_summand hY hP)]
  refine sum_congr rfl fun i _ => ?_
  have he :
      (fun j => kernelBody (blend m k (combination A x) P j) (D.facets.normal i) (D.v i)
        (D.unit i)) = blend m k
          (combination (fun l => kernelBody (A l) (D.facets.normal i) (D.v i) (D.unit i)) x)
          (kernelBody P (D.facets.normal i) (D.v i) (D.unit i)) := by
    funext j
    unfold blend combination
    split
    · exact kernel_combination _ _ _ _ hx
    · rfl
  rw [he, translated_support A p hx, mul_sum, sum_mul]
  refine sum_congr rfl fun j _ => ?_
  unfold factor
  ring

end Frame

end Papers.HeineShephard.Comparison

end
