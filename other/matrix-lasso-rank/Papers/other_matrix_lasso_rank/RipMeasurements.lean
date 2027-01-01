/-
Copyright (c) 2026 Samuil Petkov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuil Petkov
-/
module

/- Source paper attribution (adapted work):
Samuil Petkov, A Sharp Rank Bound for the Matrix LASSO (29 December 2026).
Manuscript at paper/main.pdf in the following revision:
https://github.com/SamPetkov/matrix-lasso-rank/tree/b1409641268527b05988c5a1c278e4d99e47a3d0
CC BY 4.0, https://creativecommons.org/licenses/by/4.0/
Adapted from the author's Apache-2.0 Lean proofs in the lean directory of
https://github.com/SamPetkov/matrix-lasso-rank at the same revision.
Changes cover module declarations, namespaces, public imports and line wrapping.
-/

public import Papers.other_matrix_lasso_rank.RipSharpness

/-!
# Finite matrix measurements for the noisy rank threshold

A sensing matrix Mᵢ returns its Frobenius pairing with the unknown. The
observations add scalar errors to these readings. The sum of squared residuals
has its original normalization and the dual noise is divided by the penalty.

Symmetric positive semidefinite metrics are factored on a complement of their
kernel. Exactly rank(H) sensing matrices suffice, and the tilt is realizable
precisely when it vanishes on the kernel. This includes the positive definite
metrics from the two-block examples.
-/

namespace Papers.other_matrix_lasso_rank

@[expose] public section

namespace RipMeasurements

open RipContact RipContinuation RipPathBound
open scoped InnerProductSpace

variable {V U ι : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [NormedAddCommGroup U] [InnerProductSpace ℝ U] [Fintype ι]
variable {m r k : ℕ} {e : ι → V} {H : (V →ₗ[ℝ] U) →ₗ[ℝ] (V →ₗ[ℝ] U)}
  {E X Y : V →ₗ[ℝ] U} {lam δ η : ℝ} {M : Fin m → (V →ₗ[ℝ] U)} {ξ : Fin m → ℝ}

local notation "F" => RipContact.frobenius
local notation "dim" => Module.finrank ℝ

/-- Raw readings with additive observation errors. -/
noncomputable def observations (e : ι → V) (M : Fin m → (V →ₗ[ℝ] U))
    (Y : V →ₗ[ℝ] U) (ξ : Fin m → ℝ) (i : Fin m) : ℝ := F e (M i) Y + ξ i

/-- Least squares against the supplied readings, with nuclear regularization. -/
noncomputable def dataLoss (e : ι → V) (M : Fin m → (V →ₗ[ℝ] U))
    (lam : ℝ) (y : Fin m → ℝ) (Z : V →ₗ[ℝ] U) : ℝ :=
  (∑ i, (F e (M i) Z - y i) ^ 2) / 2 + lam * nuclear e Z

/-- Adjoint applied to a scalar vector, divided by the regularization scale. -/
noncomputable def backproject (M : Fin m → (V →ₗ[ℝ] U)) (lam : ℝ)
    (ξ : Fin m → ℝ) : V →ₗ[ℝ] U :=
  lam⁻¹ • ∑ i, ξ i • M i

/-- Dual certificate formed from measured residuals. -/
noncomputable def residual (e : ι → V) (M : Fin m → (V →ₗ[ℝ] U))
    (lam : ℝ) (y : Fin m → ℝ) (X : V →ₗ[ℝ] U) : V →ₗ[ℝ] U :=
  backproject M lam fun i => y i - F e (M i) X

private lemma addL (e : ι → V) (A B X : V →ₗ[ℝ] U) :
    F e (A + B) X = F e A X + F e B X := by
  simp only [RipContact.frobenius, LinearMap.add_apply, inner_add_left, Finset.sum_add_distrib]

private lemma addR (e : ι → V) (X A B : V →ₗ[ℝ] U) :
    F e X (A + B) = F e X A + F e X B := by
  simp only [RipContact.frobenius, LinearMap.add_apply, inner_add_right, Finset.sum_add_distrib]

private lemma subL (e : ι → V) (A B X : V →ₗ[ℝ] U) :
    F e (A - B) X = F e A X - F e B X := by
  simp only [RipContact.frobenius, LinearMap.sub_apply, inner_sub_left, Finset.sum_sub_distrib]

private lemma smL (e : ι → V) (c : ℝ) (A X : V →ₗ[ℝ] U) :
    F e (c • A) X = c * F e A X := by
  simp only [RipContact.frobenius, LinearMap.smul_apply, real_inner_smul_left, Finset.mul_sum]

private lemma smR (e : ι → V) (c : ℝ) (A X : V →ₗ[ℝ] U) :
    F e A (c • X) = c * F e A X := by
  simp only [RipContact.frobenius, LinearMap.smul_apply, real_inner_smul_right, Finset.mul_sum]

private lemma sumL (e : ι → V) (M : Fin m → (V →ₗ[ℝ] U)) (a : Fin m → ℝ) (X : V →ₗ[ℝ] U) :
    F e (∑ i, a i • M i) X = ∑ i, a i * F e (M i) X := by
  simp only [RipContact.frobenius, LinearMap.sum_apply, LinearMap.smul_apply,
    sum_inner, real_inner_smul_left, Finset.mul_sum]
  rw [Finset.sum_comm]

private lemma sumR (e : ι → V) (M : Fin m → (V →ₗ[ℝ] U)) (a : Fin m → ℝ) (X : V →ₗ[ℝ] U) :
    F e X (∑ i, a i • M i) = ∑ i, a i * F e X (M i) := by
  simp only [RipContact.frobenius, LinearMap.sum_apply, LinearMap.smul_apply,
    inner_sum, real_inner_smul_right, Finset.mul_sum]
  rw [Finset.sum_comm]

/-- Normal operator of the sensing matrices. -/
noncomputable def gram (e : ι → V) (M : Fin m → (V →ₗ[ℝ] U)) :
    (V →ₗ[ℝ] U) →ₗ[ℝ] (V →ₗ[ℝ] U) where
  toFun X := ∑ i, F e (M i) X • M i
  map_add' A B := by simp only [addR, add_smul, Finset.sum_add_distrib]
  map_smul' c A := by simp only [smR, RingHom.id_apply, Finset.smul_sum, mul_smul]

private lemma gram_apply (e : ι → V) (M : Fin m → (V →ₗ[ℝ] U)) (X : V →ₗ[ℝ] U) :
    gram e M X = ∑ i, F e (M i) X • M i := rfl

theorem gram_energy (e : ι → V) (M : Fin m → (V →ₗ[ℝ] U)) (X : V →ₗ[ℝ] U) :
    F e (gram e M X) X = ∑ i, F e (M i) X ^ 2 := by
  rw [gram_apply, sumL]
  exact Finset.sum_congr rfl fun _ _ => (sq _).symm

private lemma gram_symm (e : ι → V) (M : Fin m → (V →ₗ[ℝ] U)) (A B : V →ₗ[ℝ] U) :
    F e (gram e M A) B = F e (gram e M B) A := by
  rw [gram_apply, gram_apply, sumL, sumL]
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

private lemma gram_nonneg (e : ι → V) (M : Fin m → (V →ₗ[ℝ] U)) (A : V →ₗ[ℝ] U) :
    0 ≤ F e (gram e M A) A := by
  rw [gram_energy]
  exact Finset.sum_nonneg fun _ _ => sq_nonneg _

private lemma backproject_pair (hl : 0 < lam) (e : ι → V) (M : Fin m → (V →ₗ[ℝ] U))
    (ξ : Fin m → ℝ) (A : V →ₗ[ℝ] U) :
    lam * F e (backproject M lam ξ) A = ∑ i, ξ i * F e (M i) A := by
  rw [backproject, smL, mul_inv_cancel_left₀ hl.ne', sumL]

/-- The measured loss differs from the tilted objective by a constant in Z. -/
theorem dataLoss_eq (hl : 0 < lam) (e : ι → V) (M : Fin m → (V →ₗ[ℝ] U))
    (ξ : Fin m → ℝ) (Y Z : V →ₗ[ℝ] U) :
    dataLoss e M lam (observations e M Y ξ) Z =
      objective e (gram e M) lam (backproject M lam ξ) Y Z +
        ((∑ i, ξ i ^ 2) / 2 + lam * F e (backproject M lam ξ) Y) := by
  have hh : (∑ i, (F e (M i) Z - observations e M Y ξ i) ^ 2) =
      (∑ i, F e (M i) (Z - Y) ^ 2) + (∑ i, ξ i ^ 2) -
        2 * ∑ i, ξ i * F e (M i) (Z - Y) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [observations, frobenius_sub_right]
    ring
  rw [← backproject_pair hl, frobenius_sub_right e (backproject M lam ξ)] at hh
  rw [dataLoss, objective, hh, gram_energy]
  ring

/-- Equality of the directly measured and tilted certificates. -/
theorem residual_eq (e : ι → V) (M : Fin m → (V →ₗ[ℝ] U))
    (lam : ℝ) (ξ : Fin m → ℝ) (Y X : V →ₗ[ℝ] U) :
    residual e M lam (observations e M Y ξ) X =
      certificate (gram e M) lam (backproject M lam ξ) Y X := by
  have h (i : Fin m) : observations e M Y ξ i - F e (M i) X =
      F e (M i) (Y - X) + ξ i := by
    rw [observations, frobenius_sub_right]
    ring
  simp only [residual, certificate, backproject, gram_apply, h, add_smul,
    Finset.sum_add_distrib, smul_add]

/-- If the normal operator kills a matrix, all readings vanish on it. -/
private lemma noise_ker (e : ι → V) (M : Fin m → (V →ₗ[ℝ] U)) (lam : ℝ)
    (ξ : Fin m → ℝ) (D : V →ₗ[ℝ] U) (hd : gram e M D = 0) :
    F e (backproject M lam ξ) D = 0 := by
  have hz : (∑ i, F e (M i) D ^ 2) = 0 := by
    rw [← gram_energy, hd]
    simp [RipContact.frobenius]
  have hi := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => sq_nonneg (F e (M i) D)).mp hz
  have ha (i : Fin m) : F e (M i) D = 0 := sq_eq_zero_iff.mp (hi i (Finset.mem_univ _))
  simp only [backproject, smL, sumL, ha, mul_zero, Finset.sum_const_zero]

private lemma self_eq_zero (he : ∀ x, ∑ i, ⟪x, e i⟫_ℝ • e i = x)
    {A : V →ₗ[ℝ] U} (hz : F e A A = 0) : A = 0 := by
  unfold RipContact.frobenius at hz
  have hi := (Finset.sum_eq_zero_iff_of_nonneg fun i _ =>
    (show 0 ≤ ⟪A (e i), A (e i)⟫_ℝ from real_inner_self_nonneg)).mp hz
  have ha (i : ι) : A (e i) = 0 :=
    (inner_self_eq_zero (𝕜 := ℝ)).mp (hi i (Finset.mem_univ _))
  apply LinearMap.ext
  intro x
  rw [← he x, map_sum]
  simp [map_smul, ha]

private lemma pair_ext (he : ∀ x, ∑ i, ⟪x, e i⟫_ℝ • e i = x)
    {A B : V →ₗ[ℝ] U} (h : ∀ X, F e A X = F e B X) : A = B := by
  apply sub_eq_zero.mp
  apply self_eq_zero he
  rw [subL, h, sub_self]

private lemma null (he : ∀ x, ∑ i, ⟪x, e i⟫_ℝ • e i = x)
    (hs : ∀ A B, F e (H A) B = F e (H B) A) (hp : ∀ A, 0 ≤ F e (H A) A)
    {D : V →ₗ[ℝ] U} (hd : F e (H D) D = 0) : H D = 0 := by
  apply self_eq_zero he
  by_contra hn
  let A := H D
  let t := (F e (H A) A + 1) / F e (H D) A
  have ht : t * F e (H D) A = F e (H A) A + 1 := div_mul_cancel₀ _ hn
  have h := hp (A - t • D)
  rw [map_sub, map_smul, subL, smL, frobenius_sub_right, frobenius_sub_right,
    smR, smR, hs A D, hd, mul_zero, sub_zero, ht] at h
  linarith only [h, hp A]

/-- On a complement of the kernel the form defines an inner product. -/
@[instance_reducible] private noncomputable def form
    (he : ∀ x, ∑ i, ⟪x, e i⟫_ℝ • e i = x)
    (hs : ∀ A B, F e (H A) B = F e (H B) A) (hp : ∀ A, 0 ≤ F e (H A) A)
    (S : Submodule ℝ (V →ₗ[ℝ] U)) (hd : Disjoint S (LinearMap.ker H)) :
    InnerProductSpace.Core ℝ S where
  inner A B := F e (H A.val) B.val
  conj_inner_symm A B := hs B.val A.val
  re_inner_nonneg A := hp A.val
  add_left A B Z := by
    change F e (H (A.val + B.val)) Z.val = _
    rw [map_add, addL]
  smul_left A Z c := by
    change F e (H (c • A.val)) Z.val = c * F e (H A.val) Z.val
    rw [map_smul, smL]
  definite A h := by
    apply Subtype.ext
    exact Submodule.disjoint_def.mp hd A.val A.property
      (LinearMap.mem_ker.mpr (null he hs hp h))

private lemma frame {T : Type*} [AddCommGroup T] [Module ℝ T] [FiniteDimensional ℝ T]
    (c : InnerProductSpace.Core ℝ T) :
    ∃ b : Fin (dim T) → T, ∀ A : T, ∑ i, c.inner (b i) A • b i = A := by
  classical
  let innerCore : InnerProductSpace.Core ℝ T := c
  let : NormedAddCommGroup T := innerCore.toNormedAddCommGroup
  let : InnerProductSpace ℝ T := InnerProductSpace.ofCore
    (inferInstance : PreInnerProductSpace.Core ℝ T)
  obtain ⟨t, _, ht, hm⟩ := exists_maximal_orthonormal (orthonormal_empty ℝ T)
  obtain ⟨b, hb⟩ := (maximal_orthonormal_iff_basis_of_finiteDimensional ht).mp hm
  let : Finite t := b.finite_index_of_rank_lt_aleph0 (Module.rank_lt_aleph0 ℝ T)
  let : Fintype t := Fintype.ofFinite t
  let f : t ≃ Fin (dim T) := Fintype.equivFinOfCardEq (Module.finrank_eq_card_basis b).symm
  let v := b.reindex f
  have ho : Orthonormal ℝ v := by
    unfold v
    rw [Module.Basis.coe_reindex, hb]
    exact ht.comp f.symm f.symm.injective
  refine ⟨v, ?_⟩
  intro A
  have hc (i : Fin (dim T)) : c.inner (v i) A = v.repr A i := by
    have h := ho.inner_right_fintype (v.repr A) i
    rw [v.sum_repr] at h
    exact h
  simp only [hc, v.sum_repr]

/-- The sensing count cannot be smaller than the rank of the normal operator. -/
theorem rank_gram_le (e : ι → V) (M : Fin m → (V →ₗ[ℝ] U)) :
    dim (LinearMap.range (gram e M)) ≤ m := by
  let : Module.Finite ℝ (Submodule.span ℝ (Set.range M)) :=
    Module.Finite.span_of_finite ℝ (Set.finite_range M)
  have h : LinearMap.range (gram e M) ≤ Submodule.span ℝ (Set.range M) := by
    rintro _ ⟨A, rfl⟩
    rw [gram_apply]
    refine Submodule.sum_mem _ fun i _ => ?_
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  exact (Submodule.finrank_mono h).trans
    ((finrank_range_le_card (R := ℝ) M).trans_eq (Fintype.card_fin m))

variable [FiniteDimensional ℝ V] [FiniteDimensional ℝ U]

private lemma finite_maps : FiniteDimensional ℝ (V →ₗ[ℝ] U) := by
  let f : (Fin (dim V) → U) ≃ₗ[ℝ] (V →ₗ[ℝ] U) := (Module.finBasis ℝ V).constr ℝ
  exact Module.Finite.of_surjective f.toLinearMap f.surjective

private lemma dim_maps : dim (V →ₗ[ℝ] U) = dim V * dim U := by
  let f : (Fin (dim V) → U) ≃ₗ[ℝ] (V →ₗ[ℝ] U) := (Module.finBasis ℝ V).constr ℝ
  rw [← f.finrank_eq, Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, Nat.cast_id]

/-- A rank-minimal factorization of any symmetric positive semidefinite form.
The same sensors realize every tilt orthogonal to its kernel. -/
theorem factor (he : ∀ x, ∑ i, ⟪x, e i⟫_ℝ • e i = x)
    (hs : ∀ A B, F e (H A) B = F e (H B) A) (hp : ∀ A, 0 ≤ F e (H A) A) :
    ∃ M : Fin (dim (LinearMap.range H)) → (V →ₗ[ℝ] U), gram e M = H ∧
      ∀ (lam : ℝ), 0 < lam → ∀ E : V →ₗ[ℝ] U,
        (∀ D, H D = 0 → F e E D = 0) →
        ∃ ξ, backproject M lam ξ = E := by
  let : FiniteDimensional ℝ (V →ₗ[ℝ] U) := finite_maps
  obtain ⟨S, hS⟩ := Submodule.exists_isCompl (LinearMap.ker H)
  have hdim : dim S = dim (LinearMap.range H) := by
    exact Nat.add_right_cancel ((Submodule.finrank_add_eq_of_isCompl hS.symm).trans
      (LinearMap.finrank_range_add_finrank_ker H).symm)
  rw [← hdim]
  obtain ⟨b, hb⟩ := frame (form he hs hp S hS.symm.disjoint)
  let B (i : Fin (dim S)) := (b i).val
  let M (i : Fin (dim S)) := H (B i)
  have decomp (X : V →ₗ[ℝ] U) : H (∑ i, F e (M i) X • B i) = H X ∧
      ∀ E : V →ₗ[ℝ] U, (∀ D, H D = 0 → F e E D = 0) →
        F e E (∑ i, F e (M i) X • B i) = F e E X := by
    obtain ⟨A, D, rfl, _⟩ := Submodule.existsUnique_add_of_isCompl hS.symm X
    have hd : H D.val = 0 := D.property
    have hM (i : Fin (dim S)) : F e (M i) (A.val + D.val) = F e (M i) A.val := by
      have hz : F e (M i) D.val = 0 := by
        unfold M
        rw [hs, hd]
        simp [RipContact.frobenius]
      rw [addR, hz, add_zero]
    have ha : (∑ i, F e (M i) A.val • B i) = A.val := by
      have h := congrArg S.subtype (hb A)
      rw [map_sum] at h
      simp only [map_smul] at h
      exact h
    simp only [hM, ha]
    constructor
    · rw [map_add, hd, add_zero]
    · intro E hE
      rw [addR, hE D.val hd, add_zero]
  refine ⟨M, ?_, ?_⟩
  · apply LinearMap.ext
    intro X
    have h := (decomp X).1
    rw [map_sum] at h
    simp only [map_smul] at h
    exact h
  · intro l hl A hA
    let ξ (i : Fin (dim S)) := l * F e A (B i)
    refine ⟨ξ, pair_ext he ?_⟩
    intro X
    apply mul_left_cancel₀ hl.ne'
    rw [backproject_pair hl, ← (decomp X).2 A hA, sumR, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    unfold ξ
    ring

/-- Exact compatibility with a noisy measurement model, including singular H. -/
theorem realizable_iff (he : ∀ x, ∑ i, ⟪x, e i⟫_ℝ • e i = x) (hl : 0 < lam) :
    (∃ (m : ℕ) (M : Fin m → (V →ₗ[ℝ] U)) (ξ : Fin m → ℝ),
      gram e M = H ∧ backproject M lam ξ = E) ↔
      (∀ A B, F e (H A) B = F e (H B) A) ∧ (∀ A, 0 ≤ F e (H A) A) ∧
        ∀ D, H D = 0 → F e E D = 0 := by
  constructor
  · rintro ⟨m, M, ξ, rfl, rfl⟩
    exact ⟨gram_symm e M, gram_nonneg e M, noise_ker e M lam ξ⟩
  · rintro ⟨hs, hp, hE⟩
    obtain ⟨M, hm, hξ⟩ := factor he hs hp
    obtain ⟨ξ, h⟩ := hξ lam hl E hE
    exact ⟨_, M, ξ, hm, h⟩

private lemma positive_factor (he : ∀ x, ∑ i, ⟪x, e i⟫_ℝ • e i = x) (hl : 0 < lam)
    (hs : ∀ A B, F e (H A) B = F e (H B) A)
    (hp : ∀ A, A ≠ 0 → 0 < F e (H A) A) (E : V →ₗ[ℝ] U) :
    ∃ (M : Fin (dim V * dim U) → (V →ₗ[ℝ] U)) (ξ : Fin (dim V * dim U) → ℝ),
      gram e M = H ∧ backproject M lam ξ = E := by
  have hn (D : V →ₗ[ℝ] U) (hd : H D = 0) : D = 0 := by
    by_contra hD
    have h := hp D hD
    rw [hd] at h
    simp [RipContact.frobenius] at h
  have hi : Function.Injective H := by
    intro A B h
    exact sub_eq_zero.mp (hn (A - B) (by rw [map_sub, h, sub_self]))
  have hnn (A : V →ₗ[ℝ] U) : 0 ≤ F e (H A) A := by
    by_cases hA : A = 0
    · simp [hA, RipContact.frobenius]
    · exact (hp A hA).le
  obtain ⟨M, hm, hξ⟩ := factor he hs hnn
  obtain ⟨ξ, h⟩ := hξ lam hl E (by
    intro D hd
    rw [hn D hd]
    simp [RipContact.frobenius])
  have hd := (LinearMap.finrank_range_of_inj hi).trans dim_maps
  rw [← hd]
  exact ⟨M, ξ, hm, h⟩

omit [FiniteDimensional ℝ V] [FiniteDimensional ℝ U] in
/-- The measured and tilted formulations have precisely the same optimizers. -/
theorem minimizes_iff (hl : 0 < lam) (e : ι → V) (M : Fin m → (V →ₗ[ℝ] U))
    (ξ : Fin m → ℝ) (Y X : V →ₗ[ℝ] U) :
    (∀ Z, dataLoss e M lam (observations e M Y ξ) X ≤
      dataLoss e M lam (observations e M Y ξ) Z) ↔
    (∀ Z, objective e (gram e M) lam (backproject M lam ξ) Y X ≤
      objective e (gram e M) lam (backproject M lam ξ) Y Z) := by
  simp only [dataLoss_eq hl, add_le_add_iff_right]

/-- Sharp rank exclusion from the readings, for every number of sensors. -/
theorem measured_rank_bound (he : ∀ x, ∑ i, ⟪x, e i⟫_ℝ • e i = x) (hl : 0 < lam)
    (hr : 0 < r) (hk : r < k) (hη1 : η < 1)
    (hrip : ∀ A : V →ₗ[ℝ] U, dim (LinearMap.range A) ≤ r + k →
      |(∑ i, F e (M i) A ^ 2) - F e A A| ≤ δ * F e A A)
    (hξ : ∀ x, ‖backproject M lam ξ x‖ ≤ η * ‖x‖) (hY : dim (LinearMap.range Y) = r)
    (hth : δ ^ 2 * ((1 - η) ^ 2 * ((k - r : ℕ) : ℝ) + (1 + η) ^ 2 * (r : ℝ)) ≤
      (1 - η) ^ 2 * ((k - r : ℕ) : ℝ)) :
    ∃ X : V →ₗ[ℝ] U, dim (LinearMap.range X) < k ∧
      (∀ Z, dataLoss e M lam (observations e M Y ξ) X ≤
        dataLoss e M lam (observations e M Y ξ) Z) ∧
      ∀ Z, (∀ A, dataLoss e M lam (observations e M Y ξ) Z ≤
        dataLoss e M lam (observations e M Y ξ) A) → Z = X := by
  have h : Restricted e (gram e M) (r + k) δ := by
    intro A hA
    rw [gram_energy]
    exact hrip A hA
  obtain ⟨X, hx, hm, hu⟩ := RipNoise.noisy_rank_bound he hl (gram_symm e M)
    (gram_nonneg e M) h hη1 hξ hY hr hk hth
  exact ⟨X, hx, (minimizes_iff hl e M ξ Y X).mpr hm,
    fun Z hz => hu Z ((minimizes_iff hl e M ξ Y Z).mp hz)⟩

/-- Sharpness realized by actual rectangular sensing matrices and scalar
errors, including equality, exact distortion and exact noise budget. -/
theorem measured_rank_sharp
    (he : ∀ x, ∑ i, ⟪x, e i⟫_ℝ • e i = x) (hl : 0 < lam)
    (hr : 0 < r) (hk : r < k) (hV : k ≤ dim V) (hU : k ≤ dim U)
    (hη : 0 ≤ η) (hη1 : η < 1) (hδ : 0 ≤ δ) (hδ1 : δ < 1)
    (hth : (1 - η) ^ 2 * ((k - r : ℕ) : ℝ) ≤
      δ ^ 2 * ((1 - η) ^ 2 * ((k - r : ℕ) : ℝ) + (1 + η) ^ 2 * (r : ℝ))) :
    ∃ (M : Fin (dim V * dim U) → (V →ₗ[ℝ] U)) (ξ : Fin (dim V * dim U) → ℝ)
      (Y X : V →ₗ[ℝ] U),
      (∀ A, |(∑ i, F e (M i) A ^ 2) - F e A A| ≤ δ * F e A A) ∧
      (∃ n : V →ₗ[ℝ] U, dim (LinearMap.range n) ≤ k ∧ n ≠ 0 ∧
        ∀ ρ < δ, (∑ i, F e (M i) n ^ 2) < (1 - ρ) * F e n n) ∧
      (∀ x, ‖backproject M lam ξ x‖ ≤ η * ‖x‖) ∧
      (∃ x, ‖x‖ = 1 ∧ ‖backproject M lam ξ x‖ = η) ∧
      dim (LinearMap.range Y) = r ∧
      (∀ Z, Z ≠ X → dataLoss e M lam (observations e M Y ξ) X <
        dataLoss e M lam (observations e M Y ξ) Z) ∧
      dim (LinearMap.ker (defect e
        (residual e M lam (observations e M Y ξ) X).toContinuousLinearMap).toLinearMap) = k ∧
      dim (LinearMap.range X) =
        if δ ^ 2 * ((1 - η) ^ 2 * ((k - r : ℕ) : ℝ) + (1 + η) ^ 2 * (r : ℝ)) =
            (1 - η) ^ 2 * ((k - r : ℕ) : ℝ) then r else k := by
  obtain ⟨H, E, Y, X, hs, hp, hall, ⟨n, hn, hn0, hnρ⟩, hE, hunit, hY, hmin, hsat, hX⟩ :=
    RipSharpness.noisy_rank_sharp he hl hr hk hV hU hη hη1 hδ hδ1 hth
  obtain ⟨M, ξ, hM, hξ⟩ := positive_factor he hl hs hp E
  refine ⟨M, ξ, Y, X, ?_, ⟨n, hn, hn0, ?_⟩, ?_, ?_, hY, ?_, ?_, hX⟩
  · intro A
    rw [← gram_energy, hM]
    exact hall A
  · intro ρ hρ
    rw [← gram_energy, hM]
    exact hnρ ρ hρ
  · rw [hξ]
    exact hE
  · rw [hξ]
    exact hunit
  · intro Z hZ
    rw [dataLoss_eq hl, dataLoss_eq hl, hM, hξ]
    exact add_lt_add_left (hmin Z hZ) _
  · rw [residual_eq, hM, hξ]
    exact hsat

/-- Uniform uniqueness and rank exclusion for arbitrary finite measurement
designs are equivalent to the closed scalar threshold. -/
theorem measured_rank_bound_iff
    (he : ∀ x, ∑ i, ⟪x, e i⟫_ℝ • e i = x) (hl : 0 < lam)
    (hr : 0 < r) (hk : r < k) (hV : k ≤ dim V) (hU : k ≤ dim U)
    (hη : 0 ≤ η) (hη1 : η < 1) (hδ : 0 ≤ δ) (hδ1 : δ < 1) :
    (∀ (m : ℕ) (M : Fin m → (V →ₗ[ℝ] U)) (ξ : Fin m → ℝ) (Y : V →ₗ[ℝ] U),
      (∀ A : V →ₗ[ℝ] U, dim (LinearMap.range A) ≤ r + k →
        |(∑ i, F e (M i) A ^ 2) - F e A A| ≤ δ * F e A A) →
      (∀ x, ‖backproject M lam ξ x‖ ≤ η * ‖x‖) → dim (LinearMap.range Y) = r →
      ∃ X : V →ₗ[ℝ] U, dim (LinearMap.range X) < k ∧
        (∀ Z, dataLoss e M lam (observations e M Y ξ) X ≤
          dataLoss e M lam (observations e M Y ξ) Z) ∧
        ∀ Z, (∀ A, dataLoss e M lam (observations e M Y ξ) Z ≤
          dataLoss e M lam (observations e M Y ξ) A) → Z = X) ↔
      δ ^ 2 * ((1 - η) ^ 2 * ((k - r : ℕ) : ℝ) + (1 + η) ^ 2 * (r : ℝ)) ≤
        (1 - η) ^ 2 * ((k - r : ℕ) : ℝ) := by
  constructor
  · intro h
    by_contra hn
    have hlt := lt_of_not_ge hn
    obtain ⟨M, ξ, Y, X, hall, _, hξ, _, hY, hm, _, hX⟩ :=
      measured_rank_sharp he hl hr hk hV hU hη hη1 hδ hδ1 hlt.le
    rw [ite_eq_right hlt.ne'] at hX
    obtain ⟨Z, hz, hmin, _⟩ := h _ M ξ Y (fun A _ => hall A) hξ hY
    have hne : Z ≠ X := by
      intro heq
      rw [heq, hX] at hz
      exact lt_irrefl _ hz
    exact (hm Z hne).not_ge (hmin X)
  · intro ht m M ξ Y hrip hξ hY
    exact measured_rank_bound he hl hr hk hη1 hrip hξ hY ht

end RipMeasurements

end

end Papers.other_matrix_lasso_rank
