/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2612_50207.DeletedGap
public import Mathlib.Analysis.Normed.Module.Normalize
import Mathlib.Tactic

/-! # Separate Euclidean normalization of the two ridge coefficient blocks

The same sign acts on both blocks. A lower bound on the two full block lengths
suffices, since a nearby vector also has nonzero blocks. A positive full root
gives this lower bound through its cross-covariance quadratic form.
-/

@[expose] public section
namespace Papers.arxiv_2612_50207

open Matrix WithLp Real NormedSpace
open scoped Matrix.Norms.L2Operator RealInnerProductSpace MatrixOrder

variable {p q : ℕ}
local notation "I" => Fin p ⊕ Fin q
local notation:max "leftVec " w:arg => toLp 2 ((w) ∘ Sum.inl)
local notation:max "rightVec " w:arg => toLp 2 ((w) ∘ Sum.inr)

private theorem normSq_blocks (w : I → ℝ) :
    ‖toLp 2 w‖^2 = ‖leftVec w‖^2 + ‖rightVec w‖^2 := by
  simp only [← dot_self_eq_normSq]
  exact dotProduct_block _ _

/-- Normalize the two coefficient blocks separately. The value at a zero block is zero. -/
noncomputable def normalizeBlocks (w : I → ℝ) : I → ℝ :=
  Sum.elim (ofLp (normalize (leftVec w))) (ofLp (normalize (rightVec w)))

/-- Each block has Euclidean norm one. -/
def HasUnitBlocks (w : I → ℝ) : Prop := ‖leftVec w‖ = 1 ∧ ‖rightVec w‖ = 1

/-- Both normalized pairs have unit blocks. The sign in the distance is shared by both blocks. -/
def normalizedBlocksWithin (v w : I → ℝ) (t : ℝ) : Prop :=
  let V := normalizeBlocks v
  let W := normalizeBlocks w
  HasUnitBlocks V ∧ HasUnitBlocks W ∧ min ‖toLp 2 (V-W)‖ ‖toLp 2 (V+W)‖ ≤ t

private theorem normalizeBlocks_neg (w : I → ℝ) : normalizeBlocks (-w) = -normalizeBlocks w := by
  funext j
  rcases j with j | j
  · exact congrArg (fun v : EuclideanSpace ℝ (Fin p) ↦ v j) (normalize_neg (leftVec w))
  · exact congrArg (fun v : EuclideanSpace ℝ (Fin q) ↦ v j) (normalize_neg (rightVec w))

private theorem normalized_sub_bound {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (v w : V) {m : ℝ} (hm : 0 < m) (hw : m ≤ ‖w‖) (h : ‖v-w‖ < m) :
    ‖normalize v‖ = 1 ∧ ‖normalize w‖ = 1 ∧ ‖normalize v-normalize w‖ ≤ (2/m)*‖v-w‖ := by
  have hv : v ≠ 0 := by
    rintro rfl
    simpa using (not_lt_of_ge hw) (by simpa using h)
  have hunit := norm_normalize hv
  refine ⟨hunit, norm_normalize (norm_pos_iff.mp (hm.trans_le hw)), ?_⟩
  have he : ‖w‖ • (normalize v - normalize w) =
      (‖w‖-‖v‖) • normalize v + (v-w) := by
    rw [smul_sub, sub_smul, norm_smul_normalize, norm_smul_normalize]
    abel
  have hlen : ‖w‖ * ‖normalize v-normalize w‖ ≤ 2*‖v-w‖ := by
    calc
      _ = ‖‖w‖ • (normalize v-normalize w)‖ := by simp [norm_smul]
      _ ≤ ‖(‖w‖-‖v‖) • normalize v‖ + ‖v-w‖ := he ▸ norm_add_le _ _
      _ ≤ _ := by
        rw [norm_smul, Real.norm_eq_abs, hunit, mul_one, abs_sub_comm]
        linarith only [abs_norm_sub_norm_le v w]
  calc
    _ ≤ (2*‖v-w‖)/m := (le_div_iff₀ hm).2 (by
      nlinarith only [hlen, mul_nonneg (sub_nonneg.mpr hw) (norm_nonneg (normalize v-normalize w))])
    _ = _ := by ring

private theorem normalized_blocks_sub (v w : I → ℝ) {m t : ℝ} (hm : 0 < m) (ht : t < m)
    (hL : m ≤ ‖leftVec w‖) (hR : m ≤ ‖rightVec w‖) (h : ‖toLp 2 (v-w)‖ ≤ t) :
    HasUnitBlocks (normalizeBlocks v) ∧ HasUnitBlocks (normalizeBlocks w) ∧
      ‖toLp 2 (normalizeBlocks v-normalizeBlocks w)‖ ≤ (2/m)*t := by
  have he := normSq_blocks (v-w)
  change ‖toLp 2 (v-w)‖^2 =
    ‖leftVec v - leftVec w‖^2 + ‖rightVec v - rightVec w‖^2 at he
  have hL' : ‖leftVec v - leftVec w‖ ≤ ‖toLp 2 (v-w)‖ :=
    (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by linarith only [he, sq_nonneg ‖rightVec v - rightVec w‖])
  have hR' : ‖rightVec v - rightVec w‖ ≤ ‖toLp 2 (v-w)‖ :=
    (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by linarith only [he, sq_nonneg ‖leftVec v - leftVec w‖])
  obtain ⟨hv₁, hw₁, hd₁⟩ := normalized_sub_bound (leftVec v) (leftVec w) hm hL (hL'.trans_lt (h.trans_lt ht))
  obtain ⟨hv₂, hw₂, hd₂⟩ := normalized_sub_bound (rightVec v) (rightVec w) hm hR (hR'.trans_lt (h.trans_lt ht))
  refine ⟨⟨hv₁, hv₂⟩, ⟨hw₁, hw₂⟩, ?_⟩
  apply le_trans _ (mul_le_mul_of_nonneg_left h (show 0 ≤ 2/m by positivity))
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [normSq_blocks, mul_pow, he, mul_add]
  have hl : leftVec (normalizeBlocks v-normalizeBlocks w) =
      normalize (leftVec v) - normalize (leftVec w) := by ext j; rfl
  have hr : rightVec (normalizeBlocks v-normalizeBlocks w) =
      normalize (rightVec v) - normalize (rightVec w) := by ext j; rfl
  rw [hl, hr, ← mul_pow, ← mul_pow]
  exact add_le_add (pow_le_pow_left₀ (norm_nonneg _) hd₁ 2)
    (pow_le_pow_left₀ (norm_nonneg _) hd₂ 2)

/-- A single sign works both before and after separate block normalization.
The two tolerances may differ, and all four normalized blocks have norm one. -/
def commonSignDirectionsWithin (v w : I → ℝ) (t u : ℝ) : Prop :=
  let V := normalizeBlocks v
  let W := normalizeBlocks w
  HasUnitBlocks V ∧ HasUnitBlocks W ∧
    ((‖toLp 2 (v-w)‖ ≤ t ∧ ‖toLp 2 (V-W)‖ ≤ u) ∨
     (‖toLp 2 (v+w)‖ ≤ t ∧ ‖toLp 2 (V+W)‖ ≤ u))

/-- Separate normalization carries the same choice of sign through both comparisons. -/
theorem commonSignDirectionsWithin_of_distance (v w : I → ℝ) {m t : ℝ} (hm : 0 < m) (ht : t < m)
    (hL : m ≤ ‖leftVec w‖) (hR : m ≤ ‖rightVec w‖)
    (hd : min ‖toLp 2 (v-w)‖ ‖toLp 2 (v+w)‖ ≤ t) :
    commonSignDirectionsWithin v w t ((2/m)*t) := by
  rcases min_le_iff.mp hd with h | h
  · obtain ⟨hv, hw, d⟩ := normalized_blocks_sub v w hm ht hL hR h
    exact ⟨hv, hw, Or.inl ⟨h, d⟩⟩
  · have h₁ : m ≤ ‖leftVec (-w)‖ := by simpa only [show leftVec (-w) = -(leftVec w) from rfl, norm_neg] using hL
    have h₂ : m ≤ ‖rightVec (-w)‖ := by simpa only [show rightVec (-w) = -(rightVec w) from rfl, norm_neg] using hR
    obtain ⟨hv, hw, d⟩ := normalized_blocks_sub v (-w) hm ht h₁ h₂ (by simpa using h)
    rw [normalizeBlocks_neg, sub_neg_eq_add] at d
    have hn (a : I → ℝ) : HasUnitBlocks (-a) ↔ HasUnitBlocks a := by
      change (‖-(leftVec a)‖ = 1 ∧ ‖-(rightVec a)‖ = 1) ↔ _
      simp only [norm_neg, HasUnitBlocks]
    exact ⟨hv, (hn _).1 (normalizeBlocks_neg w ▸ hw), Or.inr ⟨h, d⟩⟩

/-- A distance at most t<m before normalization gives joint unit blocks and distance
at most 2t/m afterward, using a single sign for the entire vector. -/
theorem normalizedBlocksWithin_of_distance (v w : I → ℝ) {m t : ℝ} (hm : 0 < m) (ht : t < m)
    (hL : m ≤ ‖leftVec w‖) (hR : m ≤ ‖rightVec w‖)
    (hd : min ‖toLp 2 (v-w)‖ ‖toLp 2 (v+w)‖ ≤ t) :
    normalizedBlocksWithin v w ((2/m)*t) := by
  obtain ⟨hv, hw, hs⟩ := commonSignDirectionsWithin_of_distance v w hm ht hL hR hd
  exact ⟨hv, hw, hs.elim (fun h ↦ (min_le_left _ _).trans h.2)
    (fun h ↦ (min_le_right _ _).trans h.2)⟩

private theorem bilinear_le (S : Matrix I I ℝ) (a b : I → ℝ) :
    a ⬝ᵥ (S *ᵥ b) ≤ ‖toLp 2 a‖ * (‖S‖ * ‖toLp 2 b‖) := by
  rw [← inner_toEuclideanCLM S (toLp 2 a) (toLp 2 b)]
  exact (real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left
    ((toEuclideanCLM (𝕜 := ℝ) S).le_opNorm _) (norm_nonneg _))

/-- A positive full gap forces both coefficient blocks away from zero. C bounds the
joint Gram norm and ℓ bounds both penalties below. -/
theorem leadingDirection_block_norm_floor (S : Matrix I I ℝ) (hS : S.PosSemidef)
    (dim : 2 ≤ Fintype.card I) {x y ℓ g C : ℝ} (hx : ℓ ≤ x) (hy : ℓ ≤ y)
    (hℓ : 0 < ℓ) (hC : 0 < C) (hS' : ‖S‖ ≤ C) (hgap : g ≤ leadingRidgeGap dim x y S) :
    let w := selectedRidgeDirection x y ((0 : Fin 2).castLE dim) S
    let m := g / (4*C*√(1/ℓ))
    m ≤ ‖leftVec w‖ ∧ m ≤ ‖rightVec w‖ := by
  intro w m
  let k := (0 : Fin 2).castLE dim
  let B := ridgeMatrix S.toBlocks₁₁ S.toBlocks₂₂ x y
  let t := selectedRidgeRoot x y k S
  obtain ⟨F, hr, hw⟩ := selectedRidgeBasis_spec S hS (hℓ.trans_le hx) (hℓ.trans_le hy)
  have hnormal : w ⬝ᵥ (B *ᵥ w) = 1 := by simpa only [hw, ite_true, eq_self] using F.orth k k
  have he := F.eigen k
  rw [hw, hr] at he
  have ht : w ⬝ᵥ (ridgeCrossMatrix S *ᵥ w) = t := by
    change (ridgeCrossMatrix S *ᵥ w) = t • (B *ᵥ w) at he
    rw [he, dotProduct_smul, hnormal, smul_eq_mul, mul_one]
  let A : I → ℝ := Sum.elim (w ∘ Sum.inl) 0
  let D : I → ℝ := Sum.elim 0 (w ∘ Sum.inr)
  have hcross : w ⬝ᵥ (ridgeCrossMatrix S *ᵥ w) = A ⬝ᵥ (S *ᵥ D) + D ⬝ᵥ (S *ᵥ A) := by
    conv_rhs => rw [← fromBlocks_toBlocks S]
    have z (j : ℕ) : (fun _ : Fin j ↦ (0 : ℝ)) = 0 := rfl
    simp [A, D, ridgeCrossMatrix, fromBlocks_mulVec, dotProduct_block, Function.comp_def, z]
  let α := ‖leftVec w‖
  let β := ‖rightVec w‖
  have hnA : ‖toLp 2 A‖ = α := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [normSq_blocks]
    change α^2 + ‖(0 : EuclideanSpace ℝ (Fin q))‖^2 = α^2
    simp
  have hnD : ‖toLp 2 D‖ = β := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [normSq_blocks]
    change ‖(0 : EuclideanSpace ℝ (Fin p))‖^2 + β^2 = β^2
    simp
  have hab := add_le_add (bilinear_le S A D) (bilinear_le S D A)
  rw [← hcross, ht, hnA, hnD] at hab
  have htlow := half_leadingRidgeGap_le_root S hS dim (hℓ.trans_le hx) (hℓ.trans_le hy)
  have hprod : g ≤ 4*C*α*β := by
    nlinarith only [hab, hgap, htlow, mul_nonneg (sub_nonneg.mpr hS') (mul_nonneg (norm_nonneg (leftVec w)) (norm_nonneg (rightVec w)))]
  have hlo : ℓ • 1 ≤ B := ridgeMatrix_lower_bound _ _ (hS.submatrix Sum.inl) (hS.submatrix Sum.inr) hx hy
  have hlen := (Matrix.le_iff.mp hlo).dotProduct_mulVec_nonneg w
  simp only [star_trivial, sub_mulVec, smul_mulVec, one_mulVec, dotProduct_sub, dotProduct_smul,
    smul_eq_mul, dot_self_eq_normSq, hnormal, sub_nonneg] at hlen
  have hsq : α^2 + β^2 ≤ 1/ℓ := by
    rw [← normSq_blocks]
    exact (le_div_iff₀ hℓ).2 (by linarith only [hlen])
  have ha : α ≤ √(1/ℓ) := Real.le_sqrt_of_sq_le (by linarith only [hsq, sq_nonneg β])
  have hb : β ≤ √(1/ℓ) := Real.le_sqrt_of_sq_le (by linarith only [hsq, sq_nonneg α])
  have hden : 0 < 4*C*√(1/ℓ) := by positivity
  constructor
  · apply (div_le_iff₀ hden).2
    nlinarith only [hprod, mul_nonneg (mul_nonneg hC.le (norm_nonneg (leftVec w))) (sub_nonneg.mpr hb)]
  · apply (div_le_iff₀ hden).2
    nlinarith only [hprod, mul_nonneg (mul_nonneg hC.le (norm_nonneg (rightVec w))) (sub_nonneg.mpr ha)]

end Papers.arxiv_2612_50207
