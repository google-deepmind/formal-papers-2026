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

public import Papers.HeineShephard.Three.Contacts
public import Papers.HeineShephard.Three.Kernel

/-!
# Directional lengths in the column space

In the forward implication of Theorem 3.1 the widths and the two cumulative
lengths belong to the image of the mixed-area matrix. This holds for the
original bodies, even before polygonal approximation. Nonnegative Minkowski
additivity alone suffices, since it forces invariance under translation and
positive homogeneity on each ray.
-/

@[expose] public section

noncomputable section

open Finset Matrix MeasureTheory
open scoped Pointwise

namespace Papers.HeineShephard.Planar

open VolumePolynomials Arithmetic Sections

variable {n : ℕ}

private theorem map_dilate (f : PlanarBody →+ ℝ) (hf : ∀ L, 0 ≤ f L)
    (K : PlanarBody) {a : ℝ} (ha : 0 ≤ a) : f (a • K) = a * f K := by
  have nat (L : PlanarBody) (m : ℕ) : f ((m : ℝ) • L) = m * f L := by
    induction m with
    | zero => simp [body_zero_smul]
    | succ m ih =>
      rw [Nat.cast_succ, body_add_smul _ (by positivity) zero_le_one,
        map_add, one_smul, ih, add_mul, one_mul]
  have mono {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) : f (s • K) ≤ f (t • K) := by
    have e := body_add_smul K hs (sub_nonneg.mpr hst)
    rw [add_sub_cancel] at e
    rw [e, map_add]
    exact le_add_of_nonneg_right (hf _)
  by_contra h
  obtain ⟨m, hm⟩ := exists_nat_gt (f K / |f (a • K) - a * f K|)
  rw [div_lt_iff₀ (abs_pos.mpr (sub_ne_zero.mpr h)),
    ← abs_of_nonneg (show (0 : ℝ) ≤ m by positivity), ← abs_mul] at hm
  let k := ⌊(m : ℝ) * a⌋₊
  have h₁ : (k : ℝ) ≤ m * a := Nat.floor_le (by positivity)
  have h₂ : (m : ℝ) * a < k + 1 := Nat.lt_floor_add_one _
  have low := mono (by positivity) h₁
  have high := mono (by positivity) h₂.le
  rw [mul_smul, nat, nat] at low
  rw [mul_smul, nat, body_add_smul _ (by positivity) zero_le_one, map_add, one_smul, nat] at high
  apply hm.not_ge
  rw [abs_le]
  constructor <;> nlinarith [mul_le_mul_of_nonneg_right h₁ (hf K),
    mul_le_mul_of_nonneg_right h₂.le (hf K)]

/-- Any nonnegative Minkowski-additive quantity evaluated on the original
tuple belongs to the image of its nonzero mixed-area matrix. -/
theorem additive_mem_image (K : Tuple n) (hK : mixedMatrix K ≠ 0)
    (f : PlanarBody → ℝ) (hf : ∀ L, 0 ≤ f L) (ha : ∀ L P, f (L + P) = f L + f P) :
    (fun i => f (K i)) ∈ imageSpace (mixedMatrix K) := by
  let F : PlanarBody →+ ℝ :=
    { toFun := f
      map_zero' := by
        have h := ha 0 0
        rw [zero_add] at h
        exact add_eq_left.mp h.symm
      map_add' := ha }
  have point (v : P2) : F (pointBody v) = 0 := by
    have h : F (pointBody v) + F (pointBody (-v)) = 0 := by
      change F (pointBodyHom v) + F (pointBodyHom (-v)) = 0
      rw [← map_add, ← map_add, add_neg_cancel, map_zero, map_zero]
    exact le_antisymm ((le_add_of_nonneg_right (hf _)).trans_eq h) (hf _)
  by_contra hn
  obtain ⟨g, hg, hker⟩ := Submodule.exists_le_ker_of_notMem hn
  let z : Vec n := fun i => g (Pi.basisFun ℝ (Fin n) i)
  have form (x : Vec n) : x ⬝ᵥ z = g x := by
    simpa only [dotProduct, z, map_sum, map_smul, Pi.basisFun_repr, smul_eq_mul]
      using congrArg g ((Pi.basisFun ℝ (Fin n)).sum_repr x)
  have hz : mixedMatrix K *ᵥ z = 0 := by
    rw [← mixedMatrix_symm K]
    funext j
    change (mixedMatrix K).col j ⬝ᵥ z = 0
    rw [form]
    exact hker (Submodule.subset_span (Set.mem_range_self j))
  obtain ⟨v, hv⟩ := ((mixed_area_kernel K hK).2 z).mp hz
  have he := congrArg F hv
  rw [translateBody, map_add, point, zero_add] at he
  apply hg
  rw [← form, ← sub_eq_zero.mpr he]
  rw [positiveSum, positiveSum, map_sum, map_sum, ← sum_sub_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [map_dilate F hf _ (le_max_right _ _), map_dilate F hf _ (le_max_right _ _),
    Pi.neg_apply, ← sub_mul, max_zero_sub_max_neg_zero_eq_self, mul_comm]
  rfl

/-- The width and both vectors of cumulative lengths from §3.1. -/
theorem cumulative_mem_image (K : Tuple n) (hK : mixedMatrix K ≠ 0) (s : ℝ) :
    (fun i => ht (K i)) ∈ imageSpace (mixedMatrix K) ∧
    (fun i => cumulative (K i) (lower (K i)) s) ∈ imageSpace (mixedMatrix K) ∧
    (fun i => cumulative (K i) (upper (K i)) s) ∈ imageSpace (mixedMatrix K) := by
  refine ⟨additive_mem_image K hK ht ht_nonneg ht_add, ?_, ?_⟩
  · exact additive_mem_image K hK (fun L => cumulative L (lower L) s) (fun _ => measureReal_nonneg)
      (fun L P => (cumulative_add L P s).1)
  · exact additive_mem_image K hK (fun L => cumulative L (upper L) s) (fun _ => measureReal_nonneg)
      (fun L P => (cumulative_add L P s).2)

/-- Length of the face exposed by ℓ, measured in coordinate u.
For a nonzero ℓ and unit coordinate along its kernel this is the edge
length, taken as zero if the supporting line touches at a single point. -/
def exposedLength (ℓ u : L2) (K : PlanarBody) : ℝ :=
  breadth (⟨ℓ.toExposed (K : Set P2),
    ContinuousLinearMap.toExposed.isExposed.convex K.convex,
    ContinuousLinearMap.toExposed.isExposed.isCompact K.isCompact,
    PolytopeFaces.exposed_nonempty ℓ K.isCompact K.nonempty⟩ : PlanarBody) u

/-- Every oriented edge length satisfies all the relations in the kernel. -/
theorem exposedLength_mem_image (K : Tuple n) (hK : mixedMatrix K ≠ 0) (ℓ u : L2) :
    (fun i => exposedLength ℓ u (K i)) ∈ imageSpace (mixedMatrix K) := by
  refine additive_mem_image K hK (exposedLength ℓ u) (fun _ => breadth_nonneg _ _) ?_
  intro L P
  unfold exposedLength
  rw [← breadth_add]
  congr 1
  apply ConvexBody.ext
  exact PolytopeFaces.exposed_add ℓ (L : Set P2) (P : Set P2)

end Papers.HeineShephard.Planar

end
