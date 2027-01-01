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

public import Papers.other_matrix_lasso_rank.RipNoise
public import Papers.other_matrix_lasso_rank.RipWitness
public import Mathlib.Tactic.Abel

/-!
# Sharpness of the noisy rank bound

For every admissible pair of ambient dimensions and every Parseval frame,
the same rectangular objective has examples with the prescribed noise and
isometry constants. At equality the optimum has rank r and its certificate
has k isometric directions. Strictly above the threshold its rank is k.
-/

namespace Papers.other_matrix_lasso_rank

@[expose] public section

namespace RipFrobWitness

open RipContact
open scoped InnerProductSpace

variable {V U ι : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [NormedAddCommGroup U] [InnerProductSpace ℝ U] [Fintype ι]
variable {e : ι → V} {H : (V →ₗ[ℝ] U) →ₗ[ℝ] (V →ₗ[ℝ] U)}
  {X Y W E P Q : V →ₗ[ℝ] U} {lam δ η r j : ℝ}

local notation "F" => RipContact.frobenius

private lemma comm (e : ι → V) (A B : V →ₗ[ℝ] U) : F e A B = F e B A := by
  unfold RipContact.frobenius
  exact Finset.sum_congr rfl fun _ _ => real_inner_comm _ _

private lemma addL (e : ι → V) (A B X : V →ₗ[ℝ] U) :
    F e (A + B) X = F e A X + F e B X := by
  simp only [RipContact.frobenius, LinearMap.add_apply, inner_add_left, Finset.sum_add_distrib]

private lemma addR (e : ι → V) (X A B : V →ₗ[ℝ] U) :
    F e X (A + B) = F e X A + F e X B := by
  rw [comm, addL, comm e A X, comm e B X]

private lemma smL (e : ι → V) (c : ℝ) (A X : V →ₗ[ℝ] U) :
    F e (c • A) X = c * F e A X := by
  simp only [RipContact.frobenius, LinearMap.smul_apply, real_inner_smul_left, Finset.mul_sum]

@[instance_reducible] private noncomputable def frobeniusCore
    (he : ∀ x, ∑ i, ⟪x, e i⟫_ℝ • e i = x) :
    InnerProductSpace.Core ℝ (V →ₗ[ℝ] U) where
  inner := F e
  conj_inner_symm A B := comm e B A
  re_inner_nonneg A := Finset.sum_nonneg fun _ _ => real_inner_self_nonneg
  add_left A B Z := addL e A B Z
  smul_left A Z c := smL e c A Z
  definite A h := by
    have hz : ∑ i, ⟪A (e i), A (e i)⟫_ℝ = 0 := h
    have hi := (Finset.sum_eq_zero_iff_of_nonneg fun i _ =>
      (show 0 ≤ ⟪A (e i), A (e i)⟫_ℝ from real_inner_self_nonneg)).mp hz
    have ha (i : ι) : A (e i) = 0 :=
      (inner_self_eq_zero (𝕜 := ℝ)).mp (hi i (Finset.mem_univ _))
    apply LinearMap.ext
    intro x
    rw [← he x, map_sum]
    simp [map_smul, ha]

/-- A maximizing contraction satisfying stationarity gives a strict global
minimum whenever the metric is positive definite. -/
theorem strict_of_stationary
    (hl : 0 < lam) (hs : ∀ A B, F e (H A) B = F e (H B) A)
    (hp : ∀ A, A ≠ 0 → 0 < F e (H A) A)
    (hc : ∀ x, ‖W x‖ ≤ ‖x‖) (hmax : nuclear e X ≤ F e W X)
    (hstat : H (Y - X) + lam • E = lam • W) :
    ∀ Z, Z ≠ X → objective e H lam E Y X < objective e H lam E Y Z := by
  intro Z hZ
  have hh := hp (Z - X) (sub_ne_zero.mpr hZ)
  have hlin : F e (H (X - Y)) (Z - X) =
      lam * F e E (Z - X) - lam * F e W (Z - X) := by
    have h : H (X - Y) + lam • W = lam • E := by
      rw [← neg_sub Y X, map_neg, ← hstat, neg_add_cancel_left]
    apply eq_sub_of_add_eq
    calc
      _ = F e (H (X - Y) + lam • W) (Z - X) := by rw [addL, smL]
      _ = _ := by rw [h, smL]
  have hquad : F e (H (Z - Y)) (Z - Y) =
      F e (H (X - Y)) (X - Y) + 2 * F e (H (X - Y)) (Z - X) +
        F e (H (Z - X)) (Z - X) := by
    rw [show Z - Y = X - Y + (Z - X) by abel,
      map_add, addL, addR, addR, hs (Z - X) (X - Y)]
    ring
  rw [hlin, frobenius_sub_right e E Z X, frobenius_sub_right e W Z X] at hquad
  unfold objective
  linarith only [hquad, hh, mul_le_mul_of_nonneg_left hmax hl.le,
    mul_le_mul_of_nonneg_left (frobenius_le_nuclear e hc Z) hl.le]

/-- Realize the exact prescribed distortion on two Frobenius-orthogonal blocks.
The witness against every smaller constant belongs to the same block span. -/
theorem metric_of_blocks (he : ∀ x, ∑ i, ⟪x, e i⟫_ℝ • e i = x)
    (hP : F e P P = r) (hQ : F e Q Q = j) (hPQ : F e P Q = 0)
    (hr : 0 < r) (hj : 0 < j) (hη : 0 ≤ η) (hη1 : η < 1)
    (hδ : 0 ≤ δ) (hδ1 : δ < 1) (hl : 0 < lam)
    (hth : j * (1 - η) ^ 2 ≤ δ ^ 2 * (r * (1 + η) ^ 2 + j * (1 - η) ^ 2)) :
    ∃ (s μ : ℝ) (H : (V →ₗ[ℝ] U) →ₗ[ℝ] (V →ₗ[ℝ] U)),
      0 ≤ s ∧ 0 < μ ∧
      (s = 0 ↔ j * (1 - η) ^ 2 = δ ^ 2 * (r * (1 + η) ^ 2 + j * (1 - η) ^ 2)) ∧
      (∀ A B, F e (H A) B = F e (H B) A) ∧
      (∀ A, A ≠ 0 → 0 < F e (H A) A) ∧
      (∀ A, |F e (H A) A - F e A A| ≤ δ * F e A A) ∧
      (∃ n ∈ Submodule.span ℝ ({P, Q} : Set (V →ₗ[ℝ] U)), n ≠ 0 ∧
        ∀ ρ < δ, F e (H n) n < (1 - ρ) * F e n n) ∧
      H (μ • P - lam • (P + s • Q)) + lam • ((-η) • P + η • Q) = lam • (P + Q) := by
  let c : InnerProductSpace.Core ℝ (V →ₗ[ℝ] U) := frobeniusCore he
  let : NormedAddCommGroup (V →ₗ[ℝ] U) := c.toNormedAddCommGroup
  let : InnerProductSpace ℝ (V →ₗ[ℝ] U) := InnerProductSpace.ofCore
    (inferInstance : PreInnerProductSpace.Core ℝ (V →ₗ[ℝ] U))
  have hnorm (A : V →ₗ[ℝ] U) : ‖A‖ ^ 2 = F e A A :=
    (real_inner_self_eq_norm_sq A).symm
  obtain ⟨s, hs, hs0, _, hn, hspan, _, _, _, _, _, hstat, _⟩ :=
    RipWitness.matching_instance (P := P) (Q := Q) ((hnorm P).trans hP) ((hnorm Q).trans hQ)
      hPQ hr hj hη hη1 hδ hδ1 hth lam
  let w := (r * (1 + η) ^ 2 + j * (1 - η) ^ 2) / (r * (1 + η))
  have ha := add_pos_of_pos_of_nonneg one_pos hη
  have hw : 0 < w := div_pos (add_pos (mul_pos hr (sq_pos_of_pos ha))
    (mul_pos hj (sq_pos_of_pos (sub_pos.mpr hη1)))) (mul_pos hr ha)
  let D := w • P - s • Q
  let n := D - δ⁻¹ • ((1 + η) • P + (1 - η) • Q - D)
  let H := RipWitness.metric δ n
  have hswap (A B : V →ₗ[ℝ] U) : F e (H A) B = ⟪B, H A⟫_ℝ := comm e (H A) B
  refine ⟨s, lam * (1 + w), H, hs, mul_pos hl (add_pos one_pos hw), hs0,
    ?_, ?_, ?_, ⟨n, hspan, hn, ?_⟩, hstat⟩
  · intro A B
    rw [hswap B A]
    exact RipWitness.metric_symmetric δ n A B
  · intro A hA
    rw [hswap]
    exact RipWitness.metric_positive hδ hδ1 n hA
  · intro A
    have h := RipWitness.global_bounds hδ n A
    rw [hnorm] at h
    rw [hswap, abs_le]
    unfold H
    constructor <;> linarith only [h.1, h.2]
  · intro ρ hρ
    rw [hswap, ← hnorm]
    exact RipWitness.smaller_constant_fails hn hρ

end RipFrobWitness


namespace RipBlocks

open RipContact RipContinuation
open scoped InnerProductSpace

variable {V U ι : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [NormedAddCommGroup U] [InnerProductSpace ℝ U] [Fintype ι]
variable {e : ι → V} {k r : ℕ} {u : Fin k → V} {v : Fin k → U}
  {lam s η : ℝ}

local notation "F" => RipContact.frobenius
local notation "dim" => Module.finrank ℝ

private lemma family [FiniteDimensional ℝ V] (hk : k ≤ dim V) :
    ∃ u : Fin k → V, Orthonormal ℝ u := by
  classical
  obtain ⟨t, _, ht, hm⟩ := exists_maximal_orthonormal (orthonormal_empty ℝ V)
  obtain ⟨b, _⟩ := (maximal_orthonormal_iff_basis_of_finiteDimensional ht).mp hm
  let : Finite t := b.finite_index_of_rank_lt_aleph0 (Module.rank_lt_aleph0 ℝ V)
  let : Fintype t := Fintype.ofFinite t
  have hc : Fintype.card (Fin k) ≤ Fintype.card t := by
    rw [Fintype.card_fin, ← Module.finrank_eq_card_basis b]
    exact hk
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le hc
  exact ⟨_, ht.comp f f.injective⟩

private noncomputable def block (u : Fin k → V) (v : Fin k → U)
    (A : Finset (Fin k)) : V →ₗ[ℝ] U :=
  ∑ i ∈ A, (innerₛₗ ℝ (u i)).smulRight (v i)

private lemma apply_block (A : Finset (Fin k)) (x : V) :
    block u v A x = ∑ i ∈ A, ⟪u i, x⟫_ℝ • v i := by
  simp only [block, LinearMap.sum_apply, LinearMap.smulRight_apply, innerₛₗ_apply_apply]

private lemma column (hu : Orthonormal ℝ u) (v : Fin k → U) (A : Finset (Fin k)) (i : Fin k) :
    block u v A (u i) = if i ∈ A then v i else 0 := by
  rw [apply_block]
  by_cases hi : i ∈ A
  · rw [ite_eq_left hi, Finset.sum_eq_single_of_mem i hi]
    · rw [real_inner_self_eq_norm_sq, hu.1, one_pow, one_smul]
    · intro j _ hj
      rw [hu.inner_eq_zero hj, zero_smul]
  · rw [ite_eq_right hi]
    refine Finset.sum_eq_zero fun j hj => ?_
    have hji : j ≠ i := fun h => hi (h ▸ hj)
    rw [hu.inner_eq_zero hji, zero_smul]

private lemma pair (he : ∀ x, ∑ i, ⟪x, e i⟫_ℝ • e i = x)
    (R : V →ₗ[ℝ] U) (u : Fin k → V) (v : Fin k → U) (A : Finset (Fin k)) :
    F e R (block u v A) = ∑ i ∈ A, ⟪R (u i), v i⟫_ℝ := by
  unfold RipContact.frobenius
  simp only [apply_block, inner_sum, real_inner_smul_right]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  calc
    _ = ⟪R (∑ i, ⟪u j, e i⟫_ℝ • e i), v j⟫_ℝ := by
      simp only [map_sum, map_smul, sum_inner, real_inner_smul_left]
    _ = _ := by rw [he]

private lemma self_pair (he : ∀ x, ∑ i, ⟪x, e i⟫_ℝ • e i = x)
    (hu : Orthonormal ℝ u) (hv : Orthonormal ℝ v) (A : Finset (Fin k)) :
    F e (block u v A) (block u v A) = (A.card : ℝ) := by
  rw [pair he]
  calc
    _ = ∑ _i ∈ A, (1 : ℝ) := by
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [column hu, ite_eq_left hi, real_inner_self_eq_norm_sq, hv.1, one_pow]
    _ = _ := by rw [Finset.sum_const, nsmul_eq_mul, mul_one]

private lemma pair_bound (he : ∀ x, ∑ i, ⟪x, e i⟫_ℝ • e i = x)
    (hu : Orthonormal ℝ u) (hv : Orthonormal ℝ v) (A : Finset (Fin k))
    {R W : V →ₗ[ℝ] U} (hR : ∀ x, ‖R x‖ ≤ ‖x‖) (hW : ∀ i, W (u i) = v i) :
    F e R (block u v A) ≤ F e W (block u v A) := by
  rw [pair he, pair he]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [hW, real_inner_self_eq_norm_sq]
  refine (real_inner_le_norm _ _).trans ?_
  rw [hv.1, mul_one, one_pow]
  exact (hR _).trans_eq (hu.1 i)

private lemma split_apply (u : Fin k → V) (v : Fin k → U) (A : Finset (Fin k))
    (a b : ℝ) (x : V) :
    (a • block u v A + b • block u v Aᶜ) x =
      ∑ i, ((if i ∈ A then a else b) * ⟪u i, x⟫_ℝ) • v i := by
  rw [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.smul_apply,
    apply_block, apply_block, Finset.smul_sum, Finset.smul_sum,
    ← Finset.sum_add_sum_compl A]
  congr 1
  · refine Finset.sum_congr rfl fun i hi => ?_
    rw [ite_eq_left hi, mul_smul]
  · refine Finset.sum_congr rfl fun i hi => ?_
    rw [ite_eq_right (Finset.mem_compl.mp hi), mul_smul]

private lemma split_bound (hu : Orthonormal ℝ u) (hv : Orthonormal ℝ v)
    (A : Finset (Fin k)) {a b : ℝ} (ha : |a| ≤ η) (hb : |b| ≤ η) (x : V) :
    ‖(a • block u v A + b • block u v Aᶜ) x‖ ≤ η * ‖x‖ := by
  let c (i : Fin k) := if i ∈ A then a else b
  have hc (i : Fin k) : |c i| ≤ η := by unfold c; split <;> assumption
  have hη := (abs_nonneg a).trans ha
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hη (norm_nonneg _))).mp
  rw [split_apply, ← real_inner_self_eq_norm_sq, hv.inner_sum, mul_pow]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (hu.sum_inner_products_le (s := Finset.univ) x)
    (sq_nonneg η))
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  change (c i * ⟪u i, x⟫_ℝ) * (c i * ⟪u i, x⟫_ℝ) ≤ _
  rw [← sq, mul_pow, Real.norm_eq_abs, sq_abs]
  exact mul_le_mul_of_nonneg_right ((sq_le_sq).mpr ((hc i).trans (le_abs_self _))) (sq_nonneg _)

private lemma mem_range_of_column {T : V →ₗ[ℝ] U} (x : V) (y : U) {a : ℝ}
    (ha : a ≠ 0) (h : T x = a • y) : y ∈ LinearMap.range T := by
  exact ⟨a⁻¹ • x, by rw [map_smul, h, inv_smul_smul₀ ha]⟩

private lemma rank_smul_block (hu : Orthonormal ℝ u) (hv : Orthonormal ℝ v)
    (A : Finset (Fin k)) {a : ℝ} (ha : a ≠ 0) :
    dim (LinearMap.range (a • block u v A)) = A.card := by
  let w := v ∘ (Subtype.val : A → Fin k)
  have hw : Orthonormal ℝ w := hv.comp _ Subtype.val_injective
  have hr : LinearMap.range (a • block u v A) = Submodule.span ℝ (Set.range w) := by
    apply le_antisymm
    · rintro _ ⟨x, rfl⟩
      rw [LinearMap.smul_apply, apply_block]
      refine Submodule.smul_mem _ _ (Submodule.sum_mem _ fun i hi => ?_)
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨i, hi⟩, rfl⟩)
    · apply Submodule.span_le.mpr
      rintro _ ⟨i, rfl⟩
      apply mem_range_of_column (u i) _ ha
      change (a • block u v A) (u i) = a • v i
      rw [LinearMap.smul_apply, column hu, ite_eq_left i.property]
  rw [hr, finrank_span_eq_card hw.linearIndependent, Fintype.card_coe]

private lemma range_split (u : Fin k → V) (v : Fin k → U) (A : Finset (Fin k)) (a b : ℝ) :
    LinearMap.range (a • block u v A + b • block u v Aᶜ) ≤ Submodule.span ℝ (Set.range v) := by
  rintro _ ⟨x, rfl⟩
  rw [split_apply]
  refine Submodule.sum_mem _ fun i _ => ?_
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)

private lemma rank_split (hu : Orthonormal ℝ u) (hv : Orthonormal ℝ v)
    (A : Finset (Fin k)) {a b : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) :
    dim (LinearMap.range (a • block u v A + b • block u v Aᶜ)) = k := by
  have hr : LinearMap.range (a • block u v A + b • block u v Aᶜ) =
      Submodule.span ℝ (Set.range v) := by
    apply le_antisymm (range_split _ _ _ _ _)
    apply Submodule.span_le.mpr
    rintro _ ⟨i, rfl⟩
    by_cases hi : i ∈ A
    · apply mem_range_of_column (u i) _ ha
      simp [column hu, hi]
    · apply mem_range_of_column (u i) _ hb
      simp [column hu, hi]
  rw [hr, finrank_span_eq_card hv.linearIndependent, Fintype.card_fin]

variable [FiniteDimensional ℝ V] [FiniteDimensional ℝ U]

omit [FiniteDimensional ℝ U] in
private lemma saturation (he : ∀ x, ∑ i, ⟪x, e i⟫_ℝ • e i = x)
    {W : V →ₗ[ℝ] U} (hc : ∀ x, ‖W x‖ ≤ ‖x‖) (hu : Orthonormal ℝ u)
    (hi : ∀ i, ‖W (u i)‖ = 1) (hr : dim (LinearMap.range W) = k) :
    dim (LinearMap.ker (defect e W.toContinuousLinearMap).toLinearMap) = k := by
  let S := LinearMap.ker (defect e W.toContinuousLinearMap).toLinearMap
  have hm (x : V) : x ∈ S ↔ ‖W x‖ = ‖x‖ :=
    mem_defect (W := W.toContinuousLinearMap) he hc x
  have hsub : Submodule.span ℝ (Set.range u) ≤ S := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i, rfl⟩
    exact (hm _).mpr ((hi i).trans (hu.1 i).symm)
  have hinj : Function.Injective (W.comp S.subtype) := by
    intro x y heq
    apply sub_eq_zero.mp
    apply Subtype.ext
    have hz : W (↑(x - y)) = 0 := by
      change W (↑x - ↑y) = 0
      rw [map_sub]
      exact sub_eq_zero.mpr heq
    have hn := (hm _).mp (x - y).property
    rw [hz, norm_zero] at hn
    exact norm_eq_zero.mp hn.symm
  have hle := Submodule.finrank_mono (show LinearMap.range (W.comp S.subtype) ≤
      LinearMap.range W by
    rintro _ ⟨x, rfl⟩
    exact ⟨x.val, rfl⟩)
  rw [LinearMap.finrank_range_of_inj hinj, hr] at hle
  have hge := Submodule.finrank_mono hsub
  rw [finrank_span_eq_card hu.linearIndependent, Fintype.card_fin] at hge
  exact le_antisymm hle hge

omit [FiniteDimensional ℝ V] [FiniteDimensional ℝ U] in
private lemma nuclear_bound (he : ∀ x, ∑ i, ⟪x, e i⟫_ℝ • e i = x)
    (hu : Orthonormal ℝ u) (hv : Orthonormal ℝ v) (A : Finset (Fin k))
    {W : V →ₗ[ℝ] U} (hW : ∀ i, W (u i) = v i) (hl : 0 < lam) (hs : 0 ≤ s) :
    nuclear e (lam • (block u v A + s • block u v Aᶜ)) ≤
      F e W (lam • (block u v A + s • block u v Aᶜ)) := by
  have hform (B : V →ₗ[ℝ] U) :
      F e B (lam • (block u v A + s • block u v Aᶜ)) =
        lam * (F e B (block u v A) + s * F e B (block u v Aᶜ)) := by
    simp only [RipContact.frobenius, LinearMap.add_apply, LinearMap.smul_apply,
      real_inner_smul_right, inner_add_right, Finset.mul_sum, Finset.sum_add_distrib, mul_add]
  have hz : ∀ x, ‖(0 : V →ₗ[ℝ] U) x‖ ≤ ‖x‖ := by simp
  unfold nuclear
  refine csSup_le ⟨_, 0, hz, rfl⟩ ?_
  rintro _ ⟨B, hB, rfl⟩
  rw [hform, hform]
  exact mul_le_mul_of_nonneg_left (add_le_add (pair_bound he hu hv A hB hW)
    (mul_le_mul_of_nonneg_left (pair_bound he hu hv Aᶜ hB hW) hs)) hl.le

/-- Two disjoint rectangular partial identities. The dual noise bound is attained
on a unit vector and the certificate has exactly k isometric directions. -/
theorem exists_blocks (he : ∀ x, ∑ i, ⟪x, e i⟫_ℝ • e i = x)
    (hr : 0 < r) (hk : r < k) (hV : k ≤ dim V) (hU : k ≤ dim U)
    (hη : 0 ≤ η) (hl : 0 < lam) :
    ∃ P Q : V →ₗ[ℝ] U, F e P P = (r : ℝ) ∧ F e Q Q = ((k - r : ℕ) : ℝ) ∧ F e P Q = 0 ∧
      (∀ n ∈ Submodule.span ℝ ({P, Q} : Set (V →ₗ[ℝ] U)), dim (LinearMap.range n) ≤ k) ∧
      (∀ μ : ℝ, 0 < μ → dim (LinearMap.range (μ • P)) = r) ∧
      (∀ s : ℝ, s ≠ 0 → dim (LinearMap.range (lam • (P + s • Q))) = k) ∧
      (∀ x, ‖((-η) • P + η • Q) x‖ ≤ η * ‖x‖) ∧
      (∃ x, ‖x‖ = 1 ∧ ‖((-η) • P + η • Q) x‖ = η) ∧
      (∀ x, ‖(P + Q) x‖ ≤ ‖x‖) ∧
      dim (LinearMap.ker (defect e (P + Q).toContinuousLinearMap).toLinearMap) = k ∧
      ∀ s : ℝ, 0 ≤ s → nuclear e (lam • (P + s • Q)) ≤ F e (P + Q) (lam • (P + s • Q)) := by
  obtain ⟨u, hu⟩ := family hV
  obtain ⟨v, hv⟩ := family hU
  obtain ⟨A, _, hA⟩ := Finset.exists_subset_card_eq
    (show r ≤ (Finset.univ : Finset (Fin k)).card by
      rw [Finset.card_univ, Fintype.card_fin]
      exact hk.le)
  let P := block u v A
  let Q := block u v Aᶜ
  have hW (i : Fin k) : (P + Q) (u i) = v i := by
    by_cases hi : i ∈ A <;> simp [P, Q, column hu, hi]
  have hc (x : V) : ‖(P + Q) x‖ ≤ ‖x‖ := by
    simpa only [one_smul, one_mul] using
      split_bound hu hv A (a := 1) (b := 1) (η := 1) (by simp) (by simp) x
  refine ⟨P, Q, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hc, ?_, ?_⟩
  · rw [← hA]
    exact self_pair he hu hv A
  · have hAc : (Aᶜ).card = k - r := by rw [Finset.card_compl, Fintype.card_fin, hA]
    rw [← hAc]
    exact self_pair he hu hv Aᶜ
  · unfold P Q
    rw [pair he]
    refine Finset.sum_eq_zero fun i hi => ?_
    rw [column hu, ite_eq_right (Finset.mem_compl.mp hi), inner_zero_left]
  · intro n hn
    obtain ⟨a, b, rfl⟩ := Submodule.mem_span_pair.mp hn
    have h := Submodule.finrank_mono (range_split u v A a b)
    rw [finrank_span_eq_card hv.linearIndependent, Fintype.card_fin] at h
    exact h
  · intro μ hμ
    exact (rank_smul_block hu hv A hμ.ne').trans hA
  · intro s hs
    rw [smul_add, smul_smul]
    exact rank_split hu hv A hl.ne' (mul_ne_zero hl.ne' hs)
  · exact split_bound hu hv A (by rw [abs_neg, abs_of_nonneg hη]) (abs_of_nonneg hη).le
  · obtain ⟨i, hi⟩ := Finset.card_pos.mp (show 0 < A.card by rw [hA]; exact hr)
    refine ⟨u i, hu.1 i, ?_⟩
    simp [P, Q, column hu, hi, norm_smul, hv.1, abs_of_nonneg hη]
  · apply saturation he hc hu
    · intro i
      rw [hW, hv.1]
    · have hmap : P + Q = (1 : ℝ) • block u v A + (1 : ℝ) • block u v Aᶜ := by
        simp only [one_smul, P, Q]
      exact (congrArg (fun T : V →ₗ[ℝ] U => dim (LinearMap.range T)) hmap).trans
        (rank_split hu hv A one_ne_zero one_ne_zero)
  · exact fun _ hs => nuclear_bound he hu hv A hW hl hs

end RipBlocks


namespace RipSharpness

open RipContact RipContinuation RipPathBound
open scoped InnerProductSpace

variable {V U ι : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [NormedAddCommGroup U] [InnerProductSpace ℝ U] [Fintype ι]
  [FiniteDimensional ℝ V] [FiniteDimensional ℝ U]
variable {e : ι → V} {lam δ η : ℝ} {k r : ℕ}

local notation "F" => RipContact.frobenius
local notation "dim" => Module.finrank ℝ

omit [FiniteDimensional ℝ V] [FiniteDimensional ℝ U] in
private lemma certificate_eq {H : (V →ₗ[ℝ] U) →ₗ[ℝ] (V →ₗ[ℝ] U)}
    {X Y E W : V →ₗ[ℝ] U} (hl : 0 < lam)
    (h : H (Y - X) + lam • E = lam • W) :
    certificate H lam E Y X = W := by
  have h' := congrArg (fun A : V →ₗ[ℝ] U => lam⁻¹ • A) h
  simpa only [smul_add, inv_smul_smul₀ hl.ne', certificate] using h'

/-- The matching construction, with exact noise, global quadratic bounds,
and a low-rank test ruling out every smaller isometry constant. -/
theorem noisy_rank_sharp
    (he : ∀ x, ∑ i, ⟪x, e i⟫_ℝ • e i = x) (hl : 0 < lam)
    (hr : 0 < r) (hk : r < k) (hV : k ≤ dim V) (hU : k ≤ dim U)
    (hη : 0 ≤ η) (hη1 : η < 1) (hδ : 0 ≤ δ) (hδ1 : δ < 1)
    (hth : (1 - η) ^ 2 * ((k - r : ℕ) : ℝ) ≤
      δ ^ 2 * ((1 - η) ^ 2 * ((k - r : ℕ) : ℝ) + (1 + η) ^ 2 * (r : ℝ))) :
    ∃ (H : (V →ₗ[ℝ] U) →ₗ[ℝ] (V →ₗ[ℝ] U)) (E Y X : V →ₗ[ℝ] U),
      (∀ A B, F e (H A) B = F e (H B) A) ∧
      (∀ A, A ≠ 0 → 0 < F e (H A) A) ∧
      (∀ A, |F e (H A) A - F e A A| ≤ δ * F e A A) ∧
      (∃ n : V →ₗ[ℝ] U, dim (LinearMap.range n) ≤ k ∧ n ≠ 0 ∧
        ∀ ρ < δ, F e (H n) n < (1 - ρ) * F e n n) ∧
      (∀ x, ‖E x‖ ≤ η * ‖x‖) ∧ (∃ x, ‖x‖ = 1 ∧ ‖E x‖ = η) ∧
      dim (LinearMap.range Y) = r ∧
      (∀ Z, Z ≠ X → objective e H lam E Y X < objective e H lam E Y Z) ∧
      dim (LinearMap.ker (defect e (certificate H lam E Y X).toContinuousLinearMap).toLinearMap)
        = k ∧
      dim (LinearMap.range X) =
        if δ ^ 2 * ((1 - η) ^ 2 * ((k - r : ℕ) : ℝ) + (1 + η) ^ 2 * (r : ℝ)) =
            (1 - η) ^ 2 * ((k - r : ℕ) : ℝ) then r else k := by
  obtain ⟨P, Q, hP, hQ, hPQ, hspan, hμ, hrank, hE, hunit, hc, hsat, hmax⟩ :=
    RipBlocks.exists_blocks he hr hk hV hU hη hl
  have hden : ((r : ℝ) * (1 + η) ^ 2 + ((k - r : ℕ) : ℝ) * (1 - η) ^ 2) =
      (1 - η) ^ 2 * ((k - r : ℕ) : ℝ) + (1 + η) ^ 2 * (r : ℝ) := by ring
  have hnum := mul_comm ((k - r : ℕ) : ℝ) ((1 - η) ^ 2)
  obtain ⟨s, μ, H, hs, hpos, hs0, hsym, hp, hall, ⟨n, hn, hn0, hnρ⟩, hstat⟩ :=
    RipFrobWitness.metric_of_blocks he hP hQ hPQ (Nat.cast_pos.mpr hr)
      (Nat.cast_pos.mpr (Nat.sub_pos_of_lt hk)) hη hη1 hδ hδ1 hl
      (by rw [hden, hnum]; exact hth)
  refine ⟨H, (-η) • P + η • Q, μ • P, lam • (P + s • Q), hsym, hp, hall,
    ⟨n, hspan n hn, hn0, hnρ⟩, hE, hunit, hμ μ hpos,
    RipFrobWitness.strict_of_stationary hl hsym hp hc (hmax s hs) hstat, ?_, ?_⟩
  · rw [certificate_eq hl hstat]
    exact hsat
  · rw [hden, hnum] at hs0
    by_cases hz : s = 0
    · rw [ite_eq_left (hs0.mp hz).symm, hz, zero_smul, add_zero, hμ lam hl]
    · rw [ite_eq_right (fun h => hz (hs0.mpr h.symm))]
      exact hrank s hz

/-- At fixed dimensions, penalty and noise budget, the threshold is necessary
and sufficient for uniform uniqueness and exclusion of ranks at least k.
The operator is assumed to obey the restricted test only at order r + k. -/
theorem noisy_rank_bound_iff
    (he : ∀ x, ∑ i, ⟪x, e i⟫_ℝ • e i = x) (hl : 0 < lam)
    (hr : 0 < r) (hk : r < k) (hV : k ≤ dim V) (hU : k ≤ dim U)
    (hη : 0 ≤ η) (hη1 : η < 1) (hδ : 0 ≤ δ) (hδ1 : δ < 1) :
    (∀ (H : (V →ₗ[ℝ] U) →ₗ[ℝ] (V →ₗ[ℝ] U)) (E Y : V →ₗ[ℝ] U),
      (∀ A B, F e (H A) B = F e (H B) A) →
      (∀ A, 0 ≤ F e (H A) A) → Restricted e H (r + k) δ →
      (∀ x, ‖E x‖ ≤ η * ‖x‖) → dim (LinearMap.range Y) = r →
      ∃ X : V →ₗ[ℝ] U, dim (LinearMap.range X) < k ∧
        (∀ Z, objective e H lam E Y X ≤ objective e H lam E Y Z) ∧
        ∀ Z, (∀ A, objective e H lam E Y Z ≤ objective e H lam E Y A) → Z = X) ↔
      δ ^ 2 * ((1 - η) ^ 2 * ((k - r : ℕ) : ℝ) + (1 + η) ^ 2 * (r : ℝ)) ≤
        (1 - η) ^ 2 * ((k - r : ℕ) : ℝ) := by
  constructor
  · intro h
    by_contra hn
    have hlt := lt_of_not_ge hn
    obtain ⟨H, E, Y, X, hs, hp, hall, _, hE, _, hY, hmin, _, hX⟩ :=
      noisy_rank_sharp he hl hr hk hV hU hη hη1 hδ hδ1 hlt.le
    rw [ite_eq_right hlt.ne'] at hX
    have hnn (A : V →ₗ[ℝ] U) : 0 ≤ F e (H A) A := by
      by_cases hA : A = 0
      · simp [hA, RipContact.frobenius]
      · exact (hp A hA).le
    obtain ⟨Z, hz, hm, _⟩ := h H E Y hs hnn (fun A _ => hall A) hE hY
    have hne : Z ≠ X := by
      intro heq
      rw [heq, hX] at hz
      exact lt_irrefl _ hz
    exact (hmin Z hne).not_ge (hm X)
  · intro h H E Y hs hp hrip hE hY
    exact RipNoise.noisy_rank_bound he hl hs hp hrip hη1 hE hY hr hk h

end RipSharpness

end

end Papers.other_matrix_lasso_rank
