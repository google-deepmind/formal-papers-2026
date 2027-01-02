/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2612_50207.DeletedRoots
import Mathlib.Tactic

/-! # Comparing ridge roots after omitting two distinct rows

With known means, setting a row to zero retains the original covariance divisor.
This lets us apply the single-row Rayleigh inequality twice to the same test vector.
The eigenvalue comparison uses only the full and doubly deleted trial spaces.
-/

@[expose] public section
namespace Papers.arxiv_2612_50207

open Matrix WithLp

variable {n p q : ℕ}
local notation "I" => Fin p ⊕ Fin q
local notation "M" => Matrix I I ℝ
local notation "Data" => Matrix (Fin n) I ℝ
local notation "keep" i "," j => Finset.erase (Finset.erase Finset.univ i) j

/-- Joint Gram on the rows other than i and j, divided by the original n. -/
noncomputable def leaveTwoOutGram {κ : Type*} (Z : Matrix (Fin n) κ ℝ) (i j : Fin n) :=
  retainedGram (keep i,j) (fun k ↦ Z k.val) id

/-- Each entry sums the retained products and uses the original sample size. -/
theorem leaveTwoOutGram_apply {κ : Type*} (Z : Matrix (Fin n) κ ℝ) (i j : Fin n) (a b : κ) :
    leaveTwoOutGram Z i j a b = (n:ℝ)⁻¹ * ∑ k ∈ (keep i,j), Z k a * Z k b := by
  change (n:ℝ)⁻¹ * (∑ k : ↥(keep i,j), Z k.val a * Z k.val b) = _
  rw [Finset.sum_coe_sort (keep i,j) (fun k ↦ Z k a * Z k b)]

theorem leaveTwoOutGram_comm {κ : Type*} (Z : Matrix (Fin n) κ ℝ) (i j : Fin n) :
    leaveTwoOutGram Z i j = leaveTwoOutGram Z j i := by
  exact congrArg (fun s : Finset (Fin n) ↦ retainedGram s (fun k ↦ Z k.val) id)
    Finset.erase_right_comm

private def zeroRow {κ : Type*} (Z : Matrix (Fin n) κ ℝ) (i : Fin n) : Matrix (Fin n) κ ℝ :=
  fun k ↦ if k = i then 0 else Z k

private theorem zeroRow_sum {κ : Type*} (Z : Matrix (Fin n) κ ℝ) (i : Fin n)
    (s : Finset (Fin n)) (hi : i ∈ s) (a b : κ) :
    ∑ k ∈ s, zeroRow Z i k a * zeroRow Z i k b = ∑ k ∈ s.erase i, Z k a * Z k b := by
  rw [← Finset.sum_erase_add _ _ hi]
  rw [show zeroRow Z i i = 0 by simp [zeroRow]]
  simp only [Pi.zero_apply, zero_mul, add_zero]
  apply Finset.sum_congr rfl
  intro k hk
  simp [zeroRow, (Finset.mem_erase.mp hk).1]

private theorem gram_zeroRow {κ : Type*} (Z : Matrix (Fin n) κ ℝ) (i : Fin n) :
    empiricalGram (zeroRow Z i) = leaveOneOutGram Z i := by
  ext a b
  change (n:ℝ)⁻¹ * (∑ k, zeroRow Z i k a * zeroRow Z i k b) =
    (n:ℝ)⁻¹ * ∑ k : ↥(Finset.univ.erase i), Z k.val a * Z k.val b
  rw [Finset.sum_coe_sort (Finset.univ.erase i) (fun k ↦ Z k a * Z k b)]
  exact congrArg ((n:ℝ)⁻¹ * ·) (zeroRow_sum Z i _ (Finset.mem_univ _) a b)

private theorem deletedGram_zeroRow {κ : Type*} (Z : Matrix (Fin n) κ ℝ) {i j : Fin n}
    (hij : i ≠ j) : leaveOneOutGram (zeroRow Z i) j = leaveTwoOutGram Z i j := by
  rw [leaveTwoOutGram_comm Z i j]
  ext a b
  let s := Finset.univ.erase j
  change (n:ℝ)⁻¹ * (∑ k : s, zeroRow Z i k.val a * zeroRow Z i k.val b) =
    (n:ℝ)⁻¹ * ∑ k : ↥(s.erase i), Z k.val a * Z k.val b
  rw [Finset.sum_coe_sort s (fun k ↦ zeroRow Z i k a * zeroRow Z i k b),
    Finset.sum_coe_sort (s.erase i) (fun k ↦ Z k a * Z k b)]
  exact congrArg ((n:ℝ)⁻¹ * ·) (zeroRow_sum Z i s (Finset.mem_erase.mpr
    ⟨hij, Finset.mem_univ _⟩) a b)

local notation "metric" S "," x "," y => ridgeMatrix (Matrix.toBlocks₁₁ S) (Matrix.toBlocks₂₂ S) x y
local notation "score" Z "," i "," v =>
  rowScore (Matrix.submatrix Z id Sum.inl) (Matrix.submatrix Z id Sum.inr) v i

private theorem rowDeletionMatrix_zeroRow (Z : Data) {i j : Fin n} (hij : i ≠ j) :
    rowDeletionMatrix ((zeroRow Z i).submatrix id Sum.inl) ((zeroRow Z i).submatrix id Sum.inr) j =
      rowDeletionMatrix (Z.submatrix id Sum.inl) (Z.submatrix id Sum.inr) j := by
  have same {K : Type} (f : K → I) :
      ((zeroRow Z i).submatrix id f) j = (Z.submatrix id f) j := by
    funext a
    change (zeroRow Z i j) (f a) = Z j (f a)
    simp [zeroRow, hij.symm]
  simp only [rowDeletionMatrix, same Sum.inl, same Sum.inr]

/-- Each omitted observation subtracts its own term from both pencil matrices.
All three fits use the same divisor, and the rows have distinct indices. -/
theorem leaveTwoOut_pencil_eq_sub (Z : Data) {i j : Fin n} (hij : i ≠ j) (x y : ℝ) :
    let S := empiricalGram Z
    let T := leaveTwoOutGram Z i j
    let U := rowDeletionMatrix (Z.submatrix id Sum.inl) (Z.submatrix id Sum.inr)
    ridgeCrossMatrix T = ridgeCrossMatrix S - U i * scoreExchange * (U i)ᵀ -
      U j * scoreExchange * (U j)ᵀ ∧
      (metric T,x,y) = (metric S,x,y) - U i * (U i)ᵀ - U j * (U j)ᵀ := by
  obtain ⟨hC, hB⟩ := leaveOneOut_pencil_eq_sub Z i x y
  obtain ⟨hC', hB'⟩ := leaveOneOut_pencil_eq_sub (zeroRow Z i) j x y
  rw [gram_zeroRow, deletedGram_zeroRow Z hij, rowDeletionMatrix_zeroRow Z hij, hC] at hC'
  rw [gram_zeroRow, deletedGram_zeroRow Z hij, rowDeletionMatrix_zeroRow Z hij, hB] at hB'
  exact ⟨hC', hB'⟩

/-- The denominator loses the sum of the two squared scores. Multiplying by the
doubly deleted denominator bounds the Rayleigh error by twice this same sum. -/
theorem leaveTwoOut_rayleigh_bounds (Z : Data) {i j : Fin n} (hij : i ≠ j)
    {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (v : I → ℝ) (hv : v ≠ 0) :
    let S := empiricalGram Z
    let T := leaveTwoOutGram Z i j
    let b := fun A : M ↦ v ⬝ᵥ ((metric A,x,y) *ᵥ v)
    let r := fun A : M ↦ generalizedRayleighQuotient (ridgeCrossMatrix A) (metric A,x,y) v
    let e := ‖score Z,i,v‖^2 + ‖score Z,j,v‖^2
    b T = b S - e ∧ |r T - r S| * b T ≤ 2*e := by
  intro S T b r e
  let U := leaveOneOutGram Z i
  have hj : (score (zeroRow Z i),j,v) = (score Z,j,v) := by
    simp only [rowScore, rowDeletionMatrix_zeroRow Z hij]
  have hi' := leaveOneOut_denominator_eq_sub_score Z i (x := x) (y := y) v
  have hj' := leaveOneOut_denominator_eq_sub_score (zeroRow Z i) j (x := x) (y := y) v
  dsimp only at hi' hj'
  rw [gram_zeroRow, deletedGram_zeroRow Z hij, hj] at hj'
  change b U = b S - ‖score Z,i,v‖^2 at hi'
  change b T = b U - ‖score Z,j,v‖^2 at hj'
  have hpos : 0 < b T := by
    have hT : T.PosSemidef := retainedGram_posSemidef _ (fun k ↦ Z k.val) id
    simpa only [star_trivial] using ((orderedRidgeBasis T hT hx hy).metric_pos.dotProduct_mulVec_pos hv)
  have hle : b T ≤ b U := by linarith only [hj', sq_nonneg ‖score Z,j,v‖]
  have h₁ := leaveOneOut_abs_rayleighQuotient_sub_le Z i hx hy v hv
  have h₂ := leaveOneOut_abs_rayleighQuotient_sub_le (zeroRow Z i) j hx hy v hv
  dsimp only at h₁ h₂
  rw [gram_zeroRow, deletedGram_zeroRow Z hij, hj] at h₂
  change |r U - r S| ≤ 2*‖score Z,i,v‖^2 / b U at h₁
  change |r T - r U| ≤ 2*‖score Z,j,v‖^2 / b T at h₂
  refine ⟨by dsimp only [e]; linarith only [hi', hj'], ?_⟩
  have h₁' := (mul_le_mul_of_nonneg_left hle (abs_nonneg (r U - r S))).trans
    ((le_div_iff₀ (hpos.trans_le hle)).mp h₁)
  have h₂' := (le_div_iff₀ hpos).mp h₂
  have htri := mul_le_mul_of_nonneg_right (abs_sub_le (r T) (r U) (r S)) hpos.le
  dsimp only [e]
  linarith only [h₁', h₂', htri]

private theorem two_scores_on_span {m : ℕ} (Z : Data) (i j : Fin n) (B : M)
    (w : Fin m → I → ℝ) (hw : ∀ k l, w k ⬝ᵥ (B *ᵥ w l) = if k = l then 1 else 0)
    (v : I → ℝ) (hs : v ∈ Submodule.span ℝ (Set.range w)) :
    ‖score Z,i,v‖^2 + ‖score Z,j,v‖^2 ≤ (v ⬝ᵥ (B *ᵥ v)) *
      ((∑ k, ‖score Z,i,(w k)‖^2) + ∑ k, ‖score Z,j,(w k)‖^2) := by
  rw [mul_add]
  let U := rowDeletionMatrix (Z.submatrix id Sum.inl) (Z.submatrix id Sum.inr)
  exact add_le_add (score_normSq_le_on_orthonormal_span B (U i)ᵀ w hw v hs)
    (score_normSq_le_on_orthonormal_span B (U j)ᵀ w hw v hs)

/-- For each ordered root, compare on its full and doubly deleted leading subspaces.
The two error sums count the scores of both removed rows in their respective bases. -/
theorem leaveTwoOut_ordered_root_comparison (Z : Data) {i j : Fin n} (hij : i ≠ j)
    {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (k : Fin (Fintype.card I)) :
    let S := empiricalGram Z
    let T := leaveTwoOutGram Z i j
    ∀ (F : OrderedPencilBasis (ridgeCrossMatrix S) (metric S,x,y))
      (D : OrderedPencilBasis (ridgeCrossMatrix T) (metric T,x,y)),
      let δ := (∑ a, ‖score Z,i,(F.leading k a)‖^2) + ∑ a, ‖score Z,j,(F.leading k a)‖^2
      let η := (∑ a, ‖score Z,i,(D.leading k a)‖^2) + ∑ a, ‖score Z,j,(D.leading k a)‖^2
      δ < 1 → F.root k - 2*δ/(1-δ) ≤ D.root k ∧ D.root k ≤ F.root k + 2*η := by
  intro S T F D δ η hδ
  apply F.compare D k
  · intro v hs hv
    let b := v ⬝ᵥ ((metric S,x,y) *ᵥ v)
    let d := v ⬝ᵥ ((metric T,x,y) *ᵥ v)
    let e := ‖score Z,i,v‖^2 + ‖score Z,j,v‖^2
    have he : e ≤ b*δ := two_scores_on_span Z i j _ _ (F.leading_orth k) v hs
    obtain ⟨heq, hr⟩ := leaveTwoOut_rayleigh_bounds Z hij hx hy v hv
    change d = b-e at heq
    change _ * d ≤ 2*e at hr
    have hb : 0 < b := by simpa only [star_trivial] using F.metric_pos.dotProduct_mulVec_pos hv
    have hd : b*(1-δ) ≤ d := by rw [heq, mul_sub, mul_one]; linarith only [he]
    have hbd := mul_pos hb (sub_pos.mpr hδ)
    apply ((le_div_iff₀ (hbd.trans_le hd)).2 hr).trans
    calc
      _ ≤ 2*(b*δ)/(b*(1-δ)) := div_le_div₀
        (mul_nonneg zero_le_two ((show 0 ≤ e by dsimp [e]; positivity).trans he))
        (mul_le_mul_of_nonneg_left he zero_le_two) hbd hd
      _ = _ := by field_simp
  · intro v hs hv
    let d := v ⬝ᵥ ((metric T,x,y) *ᵥ v)
    have hd : 0 < d := by simpa only [star_trivial] using D.metric_pos.dotProduct_mulVec_pos hv
    have he := two_scores_on_span Z i j _ _ (D.leading_orth k) v hs
    have hr := (leaveTwoOut_rayleigh_bounds Z hij hx hy v hv).2
    apply le_of_mul_le_mul_right _ hd
    calc
      _ ≤ _ := hr
      _ ≤ _ := mul_le_mul_of_nonneg_left he zero_le_two
      _ = 2*η*d := by change 2*(d*η) = _; ring

end Papers.arxiv_2612_50207
