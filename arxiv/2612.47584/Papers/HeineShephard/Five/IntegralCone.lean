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

public import Mathlib.LinearAlgebra.Matrix.AbsoluteValue
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Papers.HeineShephard.Five.RationalVolume

/-!
# Bounded integer generators for nonnegative kernels

Intersect a nonnegative kernel with the simplex. At extreme points
the equations together with the zero coordinates and the sum determine
the solution uniquely. Apply Cramer's rule to the normal equations
and use the determinant bound to clear denominators.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set Module
open scoped Pointwise
namespace Papers.HeineShephard.Comparison

open VolumePolynomials PolytopeGeometry

variable {d n m s : ℕ} {S : Set (Space d)}

open Matrix
namespace IntegralCone

variable {ι κ : Type} [Fintype ι] [Fintype κ] {H : ℕ}

/-- A bit bound for an integral generator of a nonnegative kernel.
The parameters count columns, rows, and bound the original entries. -/
def bits (n m H : ℕ) := (n + 1 + (m + n + 1) * (H + 1) ^ 2) * n

/-- Regard integer constraints as a real homogeneous system. -/
def realMatrix (M : Matrix κ ι ℤ) := M.map (Int.castRingHom ℝ)

private theorem det_bound [DecidableEq ι] (A : Matrix ι ι ℤ) {B : ℕ}
    (h : ∀ i j, |A i j| ≤ B) :
    |A.det| ≤ (2 : ℤ) ^ ((Fintype.card ι + B) * Fintype.card ι) := by
  let n := Fintype.card ι
  have hh : |A.det| ≤ (n.factorial : ℤ) * (B : ℤ) ^ n := by
    simpa only [nsmul_eq_mul] using!
      (Matrix.det_le (abv := AbsoluteValue.abs) (A := A) (x := (B : ℤ)) h)
  refine hh.trans ?_
  have h₁ := Nat.factorial_le_pow n
  have h₂ : n ^ n * B ^ n ≤ 2 ^ ((n + B) * n) := by
    rw [pow_mul, pow_add, ← mul_pow]
    exact Nat.pow_le_pow_left (Nat.mul_le_mul (show n < 2 ^ n from Nat.lt_two_pow_self).le
      (show B < 2 ^ B from Nat.lt_two_pow_self).le) n
  exact_mod_cast (Nat.mul_le_mul_right (B ^ n) h₁).trans h₂

private theorem cramer_bound [DecidableEq ι] {M : Matrix κ ι ℤ}
    (hm : ∀ i j, |M i j| ≤ H) (i : ι) :
    |(Mᵀ * M).cramer 1 i| ≤
      (2 : ℤ) ^ ((Fintype.card ι + (1 + Fintype.card κ * H ^ 2)) * Fintype.card ι) := by
  rw [cramer_apply]
  apply det_bound
  intro j k
  rw [updateCol_apply]
  split
  · simp only [Pi.one_apply, abs_one, Nat.cast_add, Nat.cast_one, Nat.cast_mul, Nat.cast_pow,
      le_add_iff_nonneg_right]
    positivity
  rw [Matrix.mul_apply]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _ : κ, (H : ℤ) ^ 2 := by
      refine Finset.sum_le_sum fun r _ => ?_
      rw [abs_mul, sq, transpose_apply]
      exact mul_le_mul (hm _ _) (hm _ _) (abs_nonneg _) (Int.natCast_nonneg _)
    _ ≤ _ := by simp

/-- Cramer's rule applied to the Gram matrix. When the normalized
equations determine x uniquely, a positive multiple of x is integral. -/
private theorem determined [DecidableEq ι] {M : Matrix κ ι ℤ}
    (hi : LinearMap.ker (realMatrix M).mulVecLin = ⊥)
    {x : ι → ℝ} (hx : 0 ≤ x) {r : ℝ} (hr : 0 < r)
    (he : (realMatrix M)ᵀ *ᵥ (realMatrix M *ᵥ x) = r • (1 : ι → ℝ)) :
    ∃ t : ℝ, 0 < t ∧ ∀ i, t * x i = ((|(Mᵀ * M).cramer 1 i| : ℤ) : ℝ) := by
  let G := Mᵀ * M
  have hG : realMatrix G = (realMatrix M)ᵀ * realMatrix M := by
    rw [realMatrix, Matrix.map_mul]
    rfl
  have hk : LinearMap.ker (realMatrix G).mulVecLin = ⊥ := by
    rw [hG, Matrix.ker_mulVecLin_transpose_mul_self, hi]
  have hd : (realMatrix G).det ≠ 0 := by
    rw [← Matrix.toMatrix'_mulVecLin (realMatrix G), LinearMap.det_toMatrix']
    exact fun h => LinearMap.det_eq_zero_iff_ker_ne_bot.mp h hk
  let v := (realMatrix G).cramer 1
  have hgv : (realMatrix G).det • x = r • v := by
    apply LinearMap.ker_eq_bot.mp hk
    simp only [map_smul, mulVecLin_apply, v, mulVec_cramer, hG]
    rw [← mulVec_mulVec, he, smul_comm]
  have hv (i : ι) : v i = ((G.cramer 1 i : ℤ) : ℝ) := by
    change (realMatrix G).cramer _ _ = Int.castRingHom ℝ (G.cramer _ _)
    rw [cramer_apply, cramer_apply, RingHom.map_det]
    congr 1
    ext j k
    simp [realMatrix, updateCol_apply]
  refine ⟨|(realMatrix G).det| / r, div_pos (abs_pos.mpr hd) hr, fun i => ?_⟩
  have h := congrArg abs (congrFun hgv i)
  simp only [Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_nonneg (hx i), abs_of_pos hr, hv] at h
  rw [Int.cast_abs, div_mul_eq_mul_div, h, mul_div_cancel_left₀ _ hr.ne']

/-- Add one equation for each designated zero coordinate, then a final
row of ones fixing the normalization. -/
def addRows [DecidableEq ι] (M : Matrix κ ι ℤ) (δ : ι → Bool) :
    Matrix ((κ ⊕ ι) ⊕ Unit) ι ℤ :=
  Matrix.of fun i j => Sum.elim (Sum.elim (fun k => M k j)
    (fun k => if δ k then if k = j then 1 else 0 else 0)) (fun _ => 1) i

/-- An integral candidate for each choice of the zero coordinates. -/
def candidate [DecidableEq ι] (M : Matrix κ ι ℤ) (δ : ι → Bool) (i : ι) :=
  |((addRows M δ)ᵀ * addRows M δ).cramer 1 i|

theorem candidate_bound [DecidableEq ι] {M : Matrix κ ι ℤ}
    (hm : ∀ i j, |M i j| ≤ H) (δ : ι → Bool) (k : ι) :
    |candidate M δ k| ≤ (2 : ℤ) ^ bits (Fintype.card ι) (Fintype.card κ) H := by
  have hb (i j) : |addRows M δ i j| ≤ ((H + 1 : ℕ) : ℤ) := by
    rcases i with (k | k) | k
    · exact (hm k j).trans (by omega)
    · simp only [addRows, Matrix.of_apply, Sum.elim_inl, Sum.elim_inr]
      split_ifs <;> simp only [abs_zero, abs_one] <;> omega
    · simp [addRows]
  rw [candidate, abs_abs]
  simpa only [Fintype.card_sum, Fintype.card_unit, bits, ← add_assoc] using cramer_bound hb k

private def mask (x : ι → ℝ) (i : ι) : Bool := decide (x i = 0)

private abbrev augment [DecidableEq ι] (M : Matrix κ ι ℤ) (x : ι → ℝ) :=
  addRows M (mask x)

omit [Fintype κ] in
private theorem augment_mul [DecidableEq ι] (M : Matrix κ ι ℤ) (x y : ι → ℝ) :
    realMatrix (augment M x) *ᵥ y =
      Sum.elim (Sum.elim (realMatrix M *ᵥ y) (fun i => if x i = 0 then y i else 0))
        (fun _ => ∑ i, y i) := by
  ext i
  rcases i with (i | i) | i
  · rfl
  · by_cases h : x i = 0 <;> simp [realMatrix, augment, addRows, mask, h, mulVec, dotProduct]
  · simp [realMatrix, augment, addRows, mask, mulVec, dotProduct]

private theorem determined_augment [DecidableEq ι] {M : Matrix κ ι ℤ}
    {x : ι → ℝ} (hx : 0 ≤ x) (h : realMatrix M *ᵥ x = 0)
    (hp : 0 < ∑ i, x i) (hi : LinearMap.ker (realMatrix (augment M x)).mulVecLin = ⊥) :
    ∃ t : ℝ, 0 < t ∧ ∀ i, t * x i = (candidate M (mask x) i : ℝ) := by
  have he : (realMatrix (augment M x))ᵀ *ᵥ (realMatrix (augment M x) *ᵥ x) =
      (∑ i, x i) • (1 : ι → ℝ) := by
    have hz (i) : (if x i = 0 then x i else 0) = 0 := by split <;> simp_all only
    rw [augment_mul, h]
    ext i
    simp [realMatrix, augment, addRows, mask, mulVec, dotProduct, Fintype.sum_sum_type, hz]
  exact determined hi hx hp he

private theorem smaller {x y : ι → ℝ} (hx : 0 ≤ x) (hy : ∃ i, 0 < y i)
    (hz : ∀ i, x i = 0 → y i = 0) :
    ∃ t : ℝ, 0 < t ∧ 0 ≤ x - t • y ∧
      (Finset.univ.filter fun i => (x - t • y) i ≠ 0).card <
      (Finset.univ.filter fun i => x i ≠ 0).card := by
  let S := Finset.univ.filter fun i => 0 < y i
  have hS : S.Nonempty := by
    obtain ⟨i, hi⟩ := hy
    exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩
  obtain ⟨j, hj, hm⟩ := S.exists_min_image (fun i => x i / y i) hS
  have hj' := (Finset.mem_filter.mp hj).2
  have hxj : 0 < x j := lt_of_le_of_ne (hx j) (fun he => hj'.ne (hz j he.symm).symm)
  let t := x j / y j
  have ht := div_pos hxj hj'
  refine ⟨t, ht, fun i => sub_nonneg.mpr ?_, Finset.card_lt_card ⟨?_, ?_⟩⟩
  · change t * y i ≤ x i
    rcases le_or_gt (y i) 0 with hi | hi
    · exact (mul_nonpos_of_nonneg_of_nonpos ht.le hi).trans (hx i)
    · exact (le_div_iff₀ hi).mp (hm i (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩))
  · intro i hi
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun he => (Finset.mem_filter.mp hi).2 ?_⟩
    simp [hz i he, he]
  · intro hu
    have hne := (Finset.mem_filter.mp (hu (Finset.mem_filter.mpr
      ⟨Finset.mem_univ j, hxj.ne'⟩))).2
    exact hne (by simp [t, div_mul_cancel₀ _ hj'.ne'])

/-- The nonnegative kernel is spanned by the feasible Cramer candidates.
The proof minimizes the support of a counterexample and splits it along
a null direction whenever the augmented equations fail to determine it. -/
theorem span_candidates [DecidableEq ι] (M : Matrix κ ι ℤ)
    (U : Submodule ℝ (ι → ℝ))
    (small : ∀ δ, realMatrix M *ᵥ (fun i => (candidate M δ i : ℝ)) = 0 →
      (fun i => (candidate M δ i : ℝ)) ∈ U)
    (x : ι → ℝ) (hx : 0 ≤ x) (h : realMatrix M *ᵥ x = 0) : x ∈ U := by
  classical
  by_contra hn
  let size (x : ι → ℝ) := (Finset.univ.filter fun i => x i ≠ 0).card
  let S := {x : ι → ℝ | 0 ≤ x ∧ realMatrix M *ᵥ x = 0 ∧ x ∉ U}
  obtain ⟨z, ⟨hz, hk, hnu⟩, hmin⟩ := (measure size).wf.has_min S ⟨x, hx, h, hn⟩
  have hp : 0 < ∑ i, z i := by
    have hn' : z ≠ 0 := fun he => hnu (he.symm ▸ U.zero_mem)
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hn'
    exact lt_of_lt_of_le (lt_of_le_of_ne (hz i) (Ne.symm hi))
      (Finset.single_le_sum (f := z) (fun i _ => hz i) (Finset.mem_univ _))
  by_cases hi : LinearMap.ker (realMatrix (augment M z)).mulVecLin = ⊥
  · obtain ⟨t, ht, ht'⟩ := determined_augment hz hk hp hi
    have he : t • z = fun i => (candidate M (mask z) i : ℝ) := funext ht'
    have hu : t • z ∈ U := by
      rw [he]
      exact small _ (by rw [← he, mulVec_smul, hk, smul_zero])
    exact hnu (by simpa only [inv_smul_smul₀ ht.ne'] using U.smul_mem t⁻¹ hu)
  obtain ⟨y, hy, hny⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hi
  rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, augment_mul] at hy
  have h₀ : realMatrix M *ᵥ y = 0 :=
    funext fun i => congrFun hy (Sum.inl (Sum.inl i))
  have h₁ (i) (hz : z i = 0) : y i = 0 := by
    simpa only [Sum.elim_inl, Sum.elim_inr, ite_eq_left hz, Pi.zero_apply] using
      congrFun hy (Sum.inl (Sum.inr i))
  have h₂ : (∑ i, y i) = 0 := congrFun hy (Sum.inr ())
  have pos (v : ι → ℝ) (hn : v ≠ 0) (hs : (∑ i, v i) = 0) : ∃ i, 0 < v i := by
    by_contra! h
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hn
    have hi' : v i < 0 := lt_of_le_of_ne (h i) hi
    have hh := Finset.sum_neg' (s := Finset.univ) (f := v) (fun i _ => h i)
      ⟨i, Finset.mem_univ _, hi'⟩
    exact hh.ne hs
  have reduce (v : ι → ℝ) (hv : realMatrix M *ᵥ v = 0)
      (hs : ∀ i, z i = 0 → v i = 0) (hp : ∃ i, 0 < v i) :
      ∃ t : ℝ, 0 < t ∧ z - t • v ∈ U := by
    obtain ⟨t, ht, h₁, h₂⟩ := smaller hz hp hs
    refine ⟨t, ht, Classical.byContradiction fun h => hmin _ ⟨h₁, ?_, h⟩ h₂⟩
    rw [Matrix.mulVec_sub, Matrix.mulVec_smul, hv, hk, smul_zero, sub_zero]
  obtain ⟨a, ha, hu⟩ := reduce y h₀ h₁ (pos y hny h₂)
  obtain ⟨b, hb, hv⟩ := reduce (-y) (by simp [Matrix.mulVec_neg, h₀])
    (fun i hi => by simp [h₁ i hi]) (pos _ (neg_ne_zero.mpr hny) (by simp [h₂]))
  have he : b • (z - a • y) + a • (z - b • -y) = (a + b) • z := by module
  have hm := U.add_mem (U.smul_mem b hu) (U.smul_mem a hv)
  rw [he] at hm
  exact hnu (by simpa only [inv_smul_smul₀ (add_pos ha hb).ne'] using U.smul_mem (a+b)⁻¹ hm)

end IntegralCone

end Papers.HeineShephard.Comparison

end

end
