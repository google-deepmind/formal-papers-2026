/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2612_50207.LeadingAngleBound
public import Papers.arxiv_2612_50207.WhitenedLeadingDirection
public import Papers.arxiv_2612_50207.PencilPenaltyBounds
import Mathlib.Topology.MetricSpace.Lipschitz
import Mathlib.Tactic

/-! # Perturbation of the leading ridge projector in Appendix B.1 -/

@[expose] public section
namespace Papers.arxiv_2612_50207
open Matrix WithLp
open scoped Matrix.Norms.L2Operator NNReal

variable {d : Type*} [Fintype d] [DecidableEq d]

/-- A gap at the reference matrix controls its leading projector under an arbitrary
symmetric perturbation. Each projector is formed from the selected first basis vector. -/
theorem OrderedPencilBasis.leadingProjector_sub_opNorm_le {A D : Matrix d d ℝ}
    (F : OrderedPencilBasis A 1) (G : OrderedPencilBasis D 1) (dim : 2 ≤ Fintype.card d)
    {g : ℝ} (hg : 0 < g)
    (hgap : g ≤ F.root ((0 : Fin 2).castLE dim) - F.root ((1 : Fin 2).castLE dim)) :
    let k := (0 : Fin 2).castLE dim
    ‖unitVectorProjector (F.basis k) - unitVectorProjector (G.basis k)‖ ≤ 2*‖A-D‖/g := by
  intro k
  have hF : F.basis k ⬝ᵥ F.basis k = 1 := by simpa using F.orth k k
  have hG : G.basis k ⬝ᵥ G.basis k = 1 := by simpa using G.orth k k
  exact (unitVectorProjector_sub_opNorm_le _ _ hF hG).trans
    (F.leading_orthogonal_component_le G dim hg hgap)

variable {p q : ℕ}
local notation "I" => Fin p ⊕ Fin q
local notation "N" => Fintype.card I
local notation "M" => Matrix I I ℝ

/-- P is a self-adjoint idempotent even if the selected leading root is tied. -/
theorem ridgeLeadingProjector_isStarProjection (S : M) (hS : S.PosSemidef) (dim : 2 ≤ N)
    {x y : ℝ} (hx : 0 < x) (hy : 0 < y) : IsStarProjection (ridgeLeadingProjector S dim x y) := by
  obtain ⟨F, _, hu⟩ := exists_selectedWhitenedBasis S hS dim hx hy
  rw [ridgeLeadingProjector, ← hu]
  let k := (0 : Fin 2).castLE dim
  have hunit : F.basis k ⬝ᵥ F.basis k = 1 := by simpa using F.orth k k
  exact ⟨unitVectorProjector_mul_self _ hunit, (unitVectorProjector_isHermitian _).eq⟩

/-- At a positive gap the vectors fixed by P are exactly the vectors in the leading
eigenspace of H, including the zero vector. -/
theorem ridgeLeadingProjector_mulVec_eq_self_iff (S : M) (hS : S.PosSemidef) (dim : 2 ≤ N)
    {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (hgap : 0 < leadingRidgeGap dim x y S)
    (v : I → ℝ) :
    ridgeLeadingProjector S dim x y *ᵥ v = v ↔
      whitenedRidgePencil S x y *ᵥ v = selectedRidgeRoot x y ((0 : Fin 2).castLE dim) S • v := by
  let H := whitenedRidgePencil S x y
  let k := (0 : Fin 2).castLE dim
  obtain ⟨F, hr, hu⟩ := exists_selectedWhitenedBasis S hS dim hx hy
  let u := F.basis k
  have he : H *ᵥ u = F.root k • u := by simpa only [one_mulVec] using F.eigen k
  change unitVectorProjector (whitenedLeadingDirection S dim x y) *ᵥ v = v ↔ _
  rw [← hu, unitVectorProjector_mulVec, ← hr]
  change (u ⬝ᵥ v) • u = v ↔ H *ᵥ v = F.root k • v
  constructor
  · intro hv
    calc
      H *ᵥ v = H *ᵥ ((u ⬝ᵥ v) • u) := congrArg (H *ᵥ ·) hv.symm
      _ = F.root k • ((u ⬝ᵥ v) • u) := by rw [mulVec_smul, he, smul_comm]
      _ = _ := congrArg (F.root k • ·) hv
  · intro hv
    have hz : pencilResidual H 1 (F.root k) v = 0 := by
      simp only [pencilResidual, sub_mulVec, smul_mulVec, one_mulVec, hv, sub_self]
    have h := F.leading_orthogonal_component_le_residual dim hgap
      (by simp only [hr, leadingRidgeGap, le_refl]) v
    change ‖toLp 2 (v - (u ⬝ᵥ v) • u)‖ ≤ ‖toLp 2 (pencilResidual H 1 (F.root k) v)‖ / _ at h
    rw [hz] at h
    have hzero : toLp 2 (v - (u ⬝ᵥ v) • u) = 0 := norm_le_zero_iff.mp (by simpa using h)
    exact (sub_eq_zero.mp (congrArg ofLp hzero)).symm

/-- The actual fitted ridge projectors satisfy the one-sided gap bound in the operator norm. -/
theorem ridgeLeadingProjector_sub_opNorm_le_whitened (S : M) (hS : S.PosSemidef) (dim : 2 ≤ N)
    {g x y x' y' : ℝ} (hg : 0 < g) (hx : 0 < x) (hy : 0 < y) (hx' : 0 < x') (hy' : 0 < y')
    (hgap : g ≤ leadingRidgeGap dim x y S) :
    ‖ridgeLeadingProjector S dim x y - ridgeLeadingProjector S dim x' y'‖ ≤
      2 * ‖whitenedRidgePencil S x y - whitenedRidgePencil S x' y'‖ / g := by
  obtain ⟨F, hr, hu⟩ := exists_selectedWhitenedBasis S hS dim hx hy
  obtain ⟨G, _, hv⟩ := exists_selectedWhitenedBasis S hS dim hx' hy'
  have h := F.leadingProjector_sub_opNorm_le G dim hg (by simpa only [hr, leadingRidgeGap] using hgap)
  dsimp only at h
  rw [hu, hv] at h
  exact h

/-- On a joint Gram norm bound M₀ the same penalty modulus works in every dimension. -/
theorem ridgeLeadingProjector_sub_opNorm_le_penalty (S : M) (hS : S.PosSemidef) (dim : 2 ≤ N)
    {M₀ g ℓ x y x' y' : ℝ} (hM : ‖S‖ ≤ M₀) (hg : 0 < g) (hℓ : 0 < ℓ)
    (hx : ℓ ≤ x) (hy : ℓ ≤ y) (hx' : ℓ ≤ x') (hy' : ℓ ≤ y')
    (hgap : g ≤ leadingRidgeGap dim x y S) :
    ‖ridgeLeadingProjector S dim x y - ridgeLeadingProjector S dim x' y'‖ ≤
      (2*M₀/(g*ℓ^2)) * max |x-x'| |y-y'| := by
  have h := ridgeLeadingProjector_sub_opNorm_le_whitened S hS dim hg (hℓ.trans_le hx)
    (hℓ.trans_le hy) (hℓ.trans_le hx') (hℓ.trans_le hy') hgap
  have hH := whitenedRidgePencil_sub_opNorm_le_of_gram_bound S hS hM hℓ hx hy hx' hy'
  apply h.trans
  apply (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hH (by norm_num)) hg.le).trans_eq
  ring

/-- The Lipschitz conclusion in Appendix B.1 holds on every set of positive
penalty pairs on which the leading sample gap is uniformly bounded below. -/
theorem ridgeLeadingProjector_lipschitzOnWith (S : M) (hS : S.PosSemidef) (dim : 2 ≤ N)
    {M₀ g ℓ : ℝ} (hM : ‖S‖ ≤ M₀) (hg : 0 < g) (hℓ : 0 < ℓ) (K : Set (ℝ × ℝ))
    (hk : ∀ z ∈ K, ℓ ≤ z.1 ∧ ℓ ≤ z.2 ∧ g ≤ leadingRidgeGap dim z.1 z.2 S) :
    LipschitzOnWith (Real.toNNReal (2*M₀/(g*ℓ^2)))
      (fun z : ℝ × ℝ ↦ ridgeLeadingProjector S dim z.1 z.2) K := by
  apply LipschitzOnWith.of_dist_le_mul
  intro z hz t ht
  obtain ⟨hx, hy, hgap⟩ := hk z hz
  obtain ⟨hx', hy', _⟩ := hk t ht
  have hM₀ := (norm_nonneg S).trans hM
  rw [dist_eq_norm, Prod.dist_eq, Real.dist_eq, Real.dist_eq,
    Real.coe_toNNReal _ (by positivity : 0 ≤ 2*M₀/(g*ℓ^2))]
  exact ridgeLeadingProjector_sub_opNorm_le_penalty S hS dim hM hg hℓ hx hy hx' hy' hgap

/-- The rank of a difference of two fitted leading projectors is at most two. -/
theorem rank_ridgeLeadingProjector_sub_le_two (S : M) (dim : 2 ≤ N) (x y x' y' : ℝ) :
    (ridgeLeadingProjector S dim x y - ridgeLeadingProjector S dim x' y').rank ≤ 2 :=
  rank_unitVectorProjector_sub_le_two _ _

end Papers.arxiv_2612_50207
