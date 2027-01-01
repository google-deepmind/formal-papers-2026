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

public import Papers.other_matrix_lasso_rank.RipPathBound
public import Mathlib.Tactic.Abel

/-!
# Additive-noise rank control at order r + k

Extends the noiseless longitudinal estimate and contact-point RIP obstruction
of `RipPathBound` to an additive dual perturbation `E` with `‖E x‖ ≤ η * ‖x‖`
and `0 ≤ η < 1`.

* `noisy_longitudinal` replaces `RipPathBound.longitudinal` using an explicit
  two-sided orthogonal-projection contraction `Q W P + Q_⊥ E P_⊥` tested against
  dual maximality of `W ∈ ∂‖X‖_*`. It achieves the sharp bound
  `2 * F e (W - E) D ≤ a * F e D D + (1 + η)^2 * r / a` and retains equality
  rigidity `ker Y ≤ ker D`.
* `noisy_obstruction`, `noisy_endpoint`, and `noisy_endpoint_of_le` establish
  the sharp noisy RIP boundary
  `δ^2 * ((1 - η)^2 * (k - r) + (1 + η)^2 * r) ≤ (1 - η)^2 * (k - r)`.
* `noisy_rank_bound` proves existence, uniqueness and the strict rank
  bound at equality as well as below the threshold. The definition of
  the certificate and the optimality condition supply the two intermediate
  identities used along the continuation path.
-/

namespace Papers.other_matrix_lasso_rank

@[expose] public section

namespace RipNoise

open RipContact RipContinuation RipPathBound
open scoped InnerProductSpace

variable {V U ι : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [NormedAddCommGroup U] [InnerProductSpace ℝ U] [Fintype ι]
variable {e : ι → V} {H : (V →ₗ[ℝ] U) →ₗ[ℝ] (V →ₗ[ℝ] U)}
  {X Y W D E A B : V →ₗ[ℝ] U} {lam δ η : ℝ} {r k : ℕ}

local notation "F" => RipContact.frobenius
local notation "dim" => Module.finrank ℝ

private lemma comm (e : ι → V) (A B : V →ₗ[ℝ] U) : F e A B = F e B A := by
  unfold RipContact.frobenius
  exact Finset.sum_congr rfl fun _ _ => real_inner_comm _ _

private lemma nn (e : ι → V) (A : V →ₗ[ℝ] U) : 0 ≤ F e A A := by
  unfold RipContact.frobenius
  exact Finset.sum_nonneg fun _ _ => real_inner_self_nonneg

private lemma null (he : ∀ x, ∑ i, ⟪x, e i⟫_ℝ • e i = x) (h : F e A A ≤ 0) : A = 0 := by
  have hz := le_antisymm h (nn e A)
  unfold RipContact.frobenius at hz
  have hp (i : ι) : 0 ≤ ⟪A (e i), A (e i)⟫_ℝ := real_inner_self_nonneg
  have hi := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => hp i).mp hz
  have ha (i : ι) : A (e i) = 0 :=
    (inner_self_eq_zero (𝕜 := ℝ)).mp (hi i (Finset.mem_univ _))
  apply LinearMap.ext
  intro x
  rw [← he x, map_sum]
  simp [map_smul, ha]

private lemma addL (e : ι → V) (A B X : V →ₗ[ℝ] U) :
    F e (A + B) X = F e A X + F e B X := by
  simp only [RipContact.frobenius, LinearMap.add_apply, inner_add_left, Finset.sum_add_distrib]

private lemma addR (e : ι → V) (X A B : V →ₗ[ℝ] U) :
    F e X (A + B) = F e X A + F e X B := by
  rw [comm, addL, comm e A X, comm e B X]

private lemma subL (e : ι → V) (A B X : V →ₗ[ℝ] U) :
    F e (A - B) X = F e A X - F e B X := by
  simp only [RipContact.frobenius, LinearMap.sub_apply, inner_sub_left, Finset.sum_sub_distrib]

private lemma smL (e : ι → V) (c : ℝ) (A X : V →ₗ[ℝ] U) :
    F e (c • A) X = c * F e A X := by
  simp only [RipContact.frobenius, LinearMap.smul_apply, real_inner_smul_left, Finset.mul_sum]

private lemma smR (e : ι → V) (c : ℝ) (A X : V →ₗ[ℝ] U) :
    F e X (c • A) = c * F e X A := by
  simp only [RipContact.frobenius, LinearMap.smul_apply, real_inner_smul_right, Finset.mul_sum]

private lemma quad (e : ι → V) (D B : V →ₗ[ℝ] U) (c : ℝ) :
    F e (D - c • B) (D - c • B) = F e D D - 2 * c * F e D B + c ^ 2 * F e B B := by
  rw [subL, smL, frobenius_sub_right, frobenius_sub_right, smR, smR, comm e B D]
  ring

private lemma quadH (hs : ∀ A B, F e (H A) B = F e (H B) A)
    (D B : V →ₗ[ℝ] U) (c : ℝ) :
    F e (H (D - c • B)) (D - c • B) =
      F e (H D) D - 2 * c * F e (H D) B + c ^ 2 * F e (H B) B := by
  rw [map_sub, map_smul, subL, smL, frobenius_sub_right, frobenius_sub_right,
    smR, smR, hs B D]
  ring

private lemma pyth_frob (e : ι → V) {A B : V →ₗ[ℝ] U} (h : F e A B = 0) :
    F e (A + B) (A + B) = F e A A + F e B B := by
  rw [addL, addR, addR, comm e B A, h]
  ring

private lemma pyth_frob_sub (e : ι → V) {A B : V →ₗ[ℝ] U} (h : F e A B = 0) :
    F e (A - B) (A - B) = F e A A + F e B B := by
  rw [subL, frobenius_sub_right, frobenius_sub_right, comm e B A, h]
  ring

private lemma inner_le_mul_norm {M : Type*} [NormedAddCommGroup M] [InnerProductSpace ℝ M]
    (u v : M) : ⟪u, v⟫_ℝ ≤ ‖u‖ * ‖v‖ := by
  by_cases hu : ‖u‖ = 0
  · simp [norm_eq_zero.mp hu]
  by_cases hv : ‖v‖ = 0
  · simp [norm_eq_zero.mp hv]
  have hu0 : 0 < ‖u‖ := lt_of_le_of_ne (norm_nonneg u) (Ne.symm hu)
  have hv0 : 0 < ‖v‖ := lt_of_le_of_ne (norm_nonneg v) (Ne.symm hv)
  have hnn : 0 ≤ ⟪‖v‖ • u - ‖u‖ • v, ‖v‖ • u - ‖u‖ • v⟫_ℝ := real_inner_self_nonneg
  have hfac : 2 * (‖u‖ * ‖v‖) * (‖u‖ * ‖v‖ - ⟪u, v⟫_ℝ) =
      ⟪‖v‖ • u - ‖u‖ • v, ‖v‖ • u - ‖u‖ • v⟫_ℝ := by
    simp only [inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right]
    rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, real_inner_comm u v]
    ring
  rw [← hfac] at hnn
  have hpos : 0 < 2 * (‖u‖ * ‖v‖) := by linarith only [mul_pos hu0 hv0]
  exact sub_nonneg.mp (nonneg_of_mul_nonneg_right hnn hpos)

private lemma norm_add_sq_of_orth {M : Type*} [NormedAddCommGroup M] [InnerProductSpace ℝ M]
    {u v : M} (h : ⟪u, v⟫_ℝ = 0) :
    ‖u + v‖ ^ 2 = ‖u‖ ^ 2 + ‖v‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
    ← real_inner_self_eq_norm_sq, inner_add_left,
    real_inner_comm (u + v) u, real_inner_comm (u + v) v,
    inner_add_left, inner_add_left, real_inner_comm u v, h]
  ring

private lemma proj_mem {M : Type*} [NormedAddCommGroup M] [InnerProductSpace ℝ M]
    [FiniteDimensional ℝ M] (S : Submodule ℝ M) (x : M) :
    S.starProjection x ∈ S :=
  (S.orthogonalProjectionOnto x).property

private lemma inner_proj_orth {M : Type*} [NormedAddCommGroup M] [InnerProductSpace ℝ M]
    [FiniteDimensional ℝ M] (S : Submodule ℝ M) (x y : M) :
    ⟪S.starProjection x, (Sᗮ).starProjection y⟫_ℝ = 0 :=
  Submodule.inner_right_of_mem_orthogonal (proj_mem S x) (proj_mem Sᗮ y)

private lemma inner_proj_left {M : Type*} [NormedAddCommGroup M] [InnerProductSpace ℝ M]
    [FiniteDimensional ℝ M] (S : Submodule ℝ M) (x y : M) :
    ⟪S.starProjection x, y⟫_ℝ = ⟪x, S.starProjection y⟫_ℝ := by
  have hx : S.starProjection x + (Sᗮ).starProjection x = x := by
    rw [Submodule.starProjection_orthogonal_val]
    abel
  have hy : S.starProjection y + (Sᗮ).starProjection y = y := by
    rw [Submodule.starProjection_orthogonal_val]
    abel
  calc
    ⟪S.starProjection x, y⟫_ℝ
        = ⟪S.starProjection y + (Sᗮ).starProjection y, S.starProjection x⟫_ℝ := by
          rw [hy, real_inner_comm]
    _ = ⟪S.starProjection y, S.starProjection x⟫_ℝ +
        ⟪(Sᗮ).starProjection y, S.starProjection x⟫_ℝ := inner_add_left _ _ _
    _ = ⟪S.starProjection x, S.starProjection y⟫_ℝ := by
          rw [real_inner_comm (S.starProjection x) (S.starProjection y),
            real_inner_comm (S.starProjection x) ((Sᗮ).starProjection y),
            inner_proj_orth S x y, add_zero]
    _ = ⟪S.starProjection x, S.starProjection y⟫_ℝ +
        ⟪(Sᗮ).starProjection x, S.starProjection y⟫_ℝ := by
          rw [real_inner_comm (S.starProjection y) ((Sᗮ).starProjection x),
            inner_proj_orth S y x, add_zero]
    _ = ⟪S.starProjection x + (Sᗮ).starProjection x, S.starProjection y⟫_ℝ :=
          (inner_add_left _ _ _).symm
    _ = ⟪x, S.starProjection y⟫_ℝ := by rw [hx]

private lemma norm_proj_sq_add {M : Type*} [NormedAddCommGroup M] [InnerProductSpace ℝ M]
    [FiniteDimensional ℝ M] (S : Submodule ℝ M) (x : M) :
    ‖S.starProjection x‖ ^ 2 + ‖(Sᗮ).starProjection x‖ ^ 2 = ‖x‖ ^ 2 := by
  have hsum : S.starProjection x + (Sᗮ).starProjection x = x := by
    rw [Submodule.starProjection_orthogonal_val]
    abel
  rw [← norm_add_sq_of_orth (inner_proj_orth S x x), hsum]

private lemma norm_proj_le {M : Type*} [NormedAddCommGroup M] [InnerProductSpace ℝ M]
    [FiniteDimensional ℝ M] (S : Submodule ℝ M) (x : M) :
    ‖S.starProjection x‖ ≤ ‖x‖ := by
  have hsq : ‖S.starProjection x‖ ^ 2 ≤ ‖x‖ ^ 2 := by
    linarith only [norm_proj_sq_add S x, sq_nonneg ‖(Sᗮ).starProjection x‖]
  exact (le_abs_self _).trans ((sq_le_sq.mp hsq).trans_eq (abs_of_nonneg (norm_nonneg x)))

private lemma frob_sq_le (e : ι → V) (A B : V →ₗ[ℝ] U) :
    (F e A B) ^ 2 ≤ F e A A * F e B B := by
  by_cases hB : F e B B = 0
  · unfold RipContact.frobenius at hB
    have hp (i : ι) : 0 ≤ ⟪B (e i), B (e i)⟫_ℝ := real_inner_self_nonneg
    have hi := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => hp i).mp hB
    have hb (i : ι) : B (e i) = 0 :=
      (inner_self_eq_zero (𝕜 := ℝ)).mp (hi i (Finset.mem_univ _))
    have hAB : F e A B = 0 := by simp [RipContact.frobenius, hb]
    rw [hAB, show F e B B = 0 from hB]
    simp
  · have hBpos : 0 < F e B B := lt_of_le_of_ne (nn e B) (Ne.symm hB)
    have hnn := nn e (F e B B • A - F e A B • B)
    rw [subL, smL, smL, frobenius_sub_right, frobenius_sub_right, smR, smR, smR, smR,
      comm e B A] at hnn
    have hfac : F e B B * (F e A A * F e B B - (F e A B) ^ 2) =
        F e B B * (F e B B * F e A A - F e A B * F e A B) -
        F e A B * (F e B B * F e A B - F e A B * F e B B) := by ring
    rw [← hfac] at hnn
    exact sub_nonneg.mp (nonneg_of_mul_nonneg_right hnn hBpos)

private lemma frob_abs_le (e : ι → V) (A B : V →ₗ[ℝ] U) :
    |F e A B| ≤ Real.sqrt (F e A A) * Real.sqrt (F e B B) := by
  have hsq : (F e A B) ^ 2 ≤ (Real.sqrt (F e A A) * Real.sqrt (F e B B)) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (nn e A), Real.sq_sqrt (nn e B)]
    exact frob_sq_le e A B
  have hnn : 0 ≤ Real.sqrt (F e A A) * Real.sqrt (F e B B) :=
    mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  exact (sq_le_sq.mp hsq).trans_eq (abs_of_nonneg hnn)

private lemma scalar_noisy {d v t m w x q g a c η : ℝ}
    (hd0 : 0 < d) (hd1 : d < 1) (hv : d * v = 1 - η) (ha : a = 1 - d)
    (hη : η < 1) (ht : t ≤ 1) (hc0 : 0 < c)
    (hm : c ≤ (1 - η) * v * m) (hw : (1 - η) * m ≤ w) (hx : x ≤ 0)
    (hq : 0 ≤ q) (hg : 2 * g ≤ a * q + c)
    (h : 2 * (v * (w - x) + q - g) ≤ t * (q + d * (v ^ 2 * m - 2 * v * x + q))) :
    t = 1 ∧ (1 - η) * v * m = c ∧ 2 * g = a * q + c := by
  have h1η : 0 < 1 - η := sub_pos.mpr hη
  have hvd : 0 < v * d := by rw [mul_comm, hv]; exact h1η
  have hv0 : 0 < v := pos_of_mul_pos_left hvd hd0.le
  have he : q + d * (v ^ 2 * m - 2 * v * x + q) =
      q + d * q + (1 - η) * v * m - 2 * (1 - η) * x := by
    calc
      _ = q + d * q + (d * v) * (v * m - 2 * x) := by ring
      _ = _ := by rw [hv]; ring
  rw [he] at h
  have hηx : (1 - η) * x ≤ 0 := mul_nonpos_of_nonneg_of_nonpos h1η.le hx
  have h2ηx : 2 * (1 - η) * x = 2 * ((1 - η) * x) := by ring
  have hp : 0 < q + d * q + (1 - η) * v * m - 2 * (1 - η) * x := by
    linarith only [hq, mul_nonneg hd0.le hq, hc0, hm, hηx, h2ηx]
  have hsub : v - (1 - η) = (1 - d) * v := by rw [← hv]; ring
  have hsub0 : 0 ≤ v - (1 - η) := by
    rw [hsub]
    exact mul_nonneg (sub_nonneg.mpr hd1.le) hv0.le
  have hn : v * x - (1 - η) * x ≤ 0 := by
    rw [← sub_mul]
    exact mul_nonpos_of_nonneg_of_nonpos hsub0 hx
  have hvw : (1 - η) * v * m ≤ v * w := by
    have h1 := mul_le_mul_of_nonneg_left hw hv0.le
    have h2 : v * ((1 - η) * m) = (1 - η) * v * m := by ring
    linarith only [h1, h2]
  have hu := mul_le_of_le_one_left hp.le ht
  rw [mul_sub] at h
  rw [ha, sub_mul, one_mul] at hg
  have heq : t = 1 := by
    by_contra hne
    have hl := mul_lt_of_lt_one_left hp (lt_of_le_of_ne ht hne)
    linarith only [hl, h, hg, hm, hn, hvw, h2ηx]
  rw [ha, sub_mul, one_mul]
  exact ⟨heq, by linarith only [h, hu, hg, hm, hn, hvw, h2ηx],
    by linarith only [h, hu, hg, hm, hn, hvw, h2ηx]⟩

private lemma path_optimal_noisy
    {p : Set.Icc (0 : ℝ) 1 × (V →L[ℝ] U)} (hm : p ∈ graph e H lam E Y) :
    ∀ Z, objective e (path H p.1) lam E Y p.2.toLinearMap ≤
      objective e (path H p.1) lam E Y Z :=
  hm

variable [FiniteDimensional ℝ V]

private lemma row_dim (A : V →ₗ[ℝ] U) :
    dim ((LinearMap.ker A)ᗮ) = dim (LinearMap.range A) := by
  have h := LinearMap.finrank_range_add_finrank_ker A
  have h' := Submodule.finrank_add_finrank_orthogonal (LinearMap.ker A)
  omega

private lemma extend {S T : Submodule ℝ V} {n : ℕ} (h : S ≤ T)
    (hs : dim S ≤ n) (ht : n ≤ dim T) :
    ∃ L : Submodule ℝ V, S ≤ L ∧ L ≤ T ∧ dim L = n := by
  suffices ∀ d : ℕ, ∀ P : Submodule ℝ V, P ≤ T → dim P + d = n →
      ∃ L : Submodule ℝ V, P ≤ L ∧ L ≤ T ∧ dim L = n from
    this (n - dim S) S h (by omega)
  intro d
  induction d with
  | zero =>
    intro P hP hn
    exact ⟨P, le_rfl, hP, by omega⟩
  | succ d ih =>
    intro P hP hn
    have hne : ¬(T : Set V) ⊆ (P : Set V) := by
      intro hp
      have hm : T ≤ P := fun _ hx => hp hx
      have := Submodule.finrank_mono hm
      omega
    obtain ⟨v, hv, hv'⟩ := Set.not_subset.mp hne
    let Q := P ⊔ Submodule.span ℝ {v}
    have hq : Q ≤ T := sup_le hP ((Submodule.span_singleton_le_iff_mem v T).mpr hv)
    have hd : dim Q = dim P + 1 := Submodule.finrank_sup_span_singleton hv'
    obtain ⟨L, hl, ht', hn'⟩ := ih Q hq (by omega)
    have hpq : P ≤ Q := le_sup_left
    exact ⟨L, hpq.trans hl, ht', hn'⟩

private lemma rank_of_support {S : Submodule ℝ V} (ha : ∀ x ∈ Sᗮ, A x = 0) :
    dim (LinearMap.range A) ≤ dim S := by
  have h : Sᗮ ≤ LinearMap.ker A := fun x hx => LinearMap.mem_ker.mpr (ha x hx)
  have ho := Submodule.orthogonal_le h
  rw [Submodule.orthogonal_orthogonal] at ho
  rw [← row_dim]
  exact Submodule.finrank_mono ho

private lemma kills {S : Submodule ℝ V} (h : (LinearMap.ker A)ᗮ ≤ S)
    {x : V} (hx : x ∈ Sᗮ) : A x = 0 := by
  have ho := Submodule.orthogonal_le h
  rw [Submodule.orthogonal_orthogonal] at ho
  exact LinearMap.mem_ker.mp (ho hx)

private noncomputable def cut (A : V →ₗ[ℝ] U) (S : Submodule ℝ V) : V →ₗ[ℝ] U :=
  A.comp S.starProjection.toLinearMap

private lemma cut_zero {S : Submodule ℝ V} (A : V →ₗ[ℝ] U) {x : V} (hx : x ∈ Sᗮ) :
    cut A S x = 0 := by
  have hp : x ∈ LinearMap.ker S.starProjection.toLinearMap := by
    rw [Submodule.ker_starProjection]
    exact hx
  change A (S.starProjection.toLinearMap x) = 0
  rw [LinearMap.mem_ker.mp hp, map_zero]

private lemma cut_self {S : Submodule ℝ V} (A : V →ₗ[ℝ] U) {x : V} (hx : x ∈ S) :
    cut A S x = A x := by
  change A (S.starProjection x) = _
  rw [Submodule.starProjection_eq_self_iff.mpr hx]

private lemma cut_eval {α : Type*} [Fintype α] {S : Submodule ℝ V}
    (b : Module.Basis α ℝ S) (hb : Orthonormal ℝ b)
    (he : ∀ x, ∑ i, ⟪x, e i⟫_ℝ • e i = x) (A B : V →ₗ[ℝ] U) :
    F e (cut A S) B = ∑ j, ⟪A (b j), B (b j)⟫_ℝ := by
  have hp (x : V) : cut A S x = ∑ j, ⟪(b j : V), x⟫_ℝ • A (b j) := by
    let y := S.orthogonalProjectionOnto x
    have hc (j : α) : b.repr y j = ⟪(b j : V), x⟫_ℝ := by
      have hh := hb.inner_right_fintype (b.repr y) j
      rw [b.sum_repr] at hh
      have hz := Submodule.inner_right_of_mem_orthogonal (b j).property
        (Submodule.sub_starProjection_mem_orthogonal (K := S) x)
      rw [inner_sub_right] at hz
      exact hh.symm.trans (sub_eq_zero.mp hz).symm
    have h := congrArg (A.comp S.subtype) (b.sum_repr y)
    rw [map_sum] at h
    simp only [map_smul, hc] at h
    exact h.symm
  unfold RipContact.frobenius
  simp only [hp, sum_inner, real_inner_smul_left]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  calc
    _ = ⟪A (b j), B (∑ i, ⟪(b j : V), e i⟫_ℝ • e i)⟫_ℝ := by
      simp only [map_sum, map_smul, inner_sum, real_inner_smul_right]
    _ = _ := by rw [he]

private lemma cut_bound (he : ∀ x, ∑ i, ⟪x, e i⟫_ℝ • e i = x)
    {S : Submodule ℝ V} {a : ℝ}
    (h : ∀ x ∈ S, ‖x‖ = 1 → ⟪A x, B x⟫_ℝ ≤ a) :
    F e (cut A S) B ≤ (dim S : ℝ) * a := by
  classical
  obtain ⟨s, _, hs, hm⟩ := exists_maximal_orthonormal (orthonormal_empty ℝ S)
  obtain ⟨b, hb⟩ := (maximal_orthonormal_iff_basis_of_finiteDimensional hs).mp hm
  let : Finite s := b.finite_index_of_rank_lt_aleph0 (Module.rank_lt_aleph0 ℝ S)
  let : Fintype s := Fintype.ofFinite s
  have ho : Orthonormal ℝ b := by rw [hb]; exact hs
  rw [cut_eval b ho he, Module.finrank_eq_card_basis b]
  calc
    _ ≤ ∑ _ : s, a := Finset.sum_le_sum fun i _ => h _ (b i).property (ho.1 i)
    _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

private lemma cut_eq (he : ∀ x, ∑ i, ⟪x, e i⟫_ℝ • e i = x)
    {S : Submodule ℝ V} (h : ∀ x ∈ S, ‖x‖ = 1 → ⟪A x, B x⟫_ℝ = 1) :
    F e (cut A S) B = (dim S : ℝ) := by
  have hu := cut_bound (A := A) (B := B) (S := S) (a := 1) he
    (fun x hx hn => (h x hx hn).le)
  have hl := cut_bound (A := A) (B := -B) (S := S) (a := -1) he (by
    intro x hx hn
    rw [LinearMap.neg_apply, inner_neg_right, h x hx hn])
  have hn : F e (cut A S) (-B) = -F e (cut A S) B := by
    simp only [RipContact.frobenius, LinearMap.neg_apply, inner_neg_right, Finset.sum_neg_distrib]
  linarith only [hu, hl, hn]

private lemma cut_orth (he : ∀ x, ∑ i, ⟪x, e i⟫_ℝ • e i = x)
    (S : Submodule ℝ V) (A B : V →ₗ[ℝ] U) :
    F e (cut A Sᗮ) (cut B S) = 0 := by
  have hu := cut_bound (A := A) (B := cut B S) (S := Sᗮ) (a := 0) he (by
    intro x hx _
    rw [cut_zero B hx, inner_zero_right])
  have hl := cut_bound (A := A) (B := -(cut B S)) (S := Sᗮ) (a := 0) he (by
    intro x hx _
    rw [LinearMap.neg_apply, cut_zero B hx, neg_zero, inner_zero_right])
  have hn : F e (cut A Sᗮ) (-(cut B S)) = -F e (cut A Sᗮ) (cut B S) := by
    simp only [RipContact.frobenius, LinearMap.neg_apply, inner_neg_right, Finset.sum_neg_distrib]
  rw [mul_zero] at hu hl
  linarith only [hu, hl, hn]

private lemma ripple {m : ℕ} (hs : ∀ A B, F e (H A) B = F e (H B) A)
    (hrip : Restricted e H m δ) (hd : 0 < δ)
    (t : Set.Icc (0 : ℝ) 1) {L : Submodule ℝ V} (hl : dim L ≤ m)
    (hdL : ∀ x ∈ Lᗮ, D x = 0) (hbL : ∀ x ∈ Lᗮ, B x = 0) :
    2 * (F e (path H t D) B - F e D B) ≤ t.val * (F e D D + δ ^ 2 * F e B B) := by
  have bound (c : ℝ) : dim (LinearMap.range (D - c • B)) ≤ m := by
    refine le_trans (rank_of_support (S := L) ?_) hl
    intro x hx
    rw [LinearMap.sub_apply, LinearMap.smul_apply, hdL x hx, hbL x hx, smul_zero, sub_zero]
  have hp := (abs_le.mp (hrip _ (bound (-δ)))).2
  have hm := (abs_le.mp (hrip _ (bound δ))).1
  rw [quadH hs, quad] at hp hm
  have hu : 2 * (F e (H D) B - F e D B) ≤ F e D D + δ ^ 2 * F e B B := by
    apply le_of_mul_le_mul_left _ hd
    linarith only [hp, hm]
  have hf : F e (path H t D) B = (1 - t.val) * F e D B + t.val * F e (H D) B := by
    simp only [path, RipContact.frobenius, LinearMap.add_apply, LinearMap.smul_apply,
      LinearMap.id_apply, inner_add_left, real_inner_smul_left,
      Finset.sum_add_distrib, Finset.mul_sum]
  rw [hf]
  linarith only [mul_le_mul_of_nonneg_left hu t.property.1]

private lemma enough (Y : V →ₗ[ℝ] U) (S : Submodule ℝ V) :
    dim S - dim (LinearMap.range Y) ≤ dim (S ⊓ LinearMap.ker Y : Submodule ℝ V) := by
  have h₁ := Submodule.finrank_sup_add_finrank_inf_eq S (LinearMap.ker Y)
  have h₂ := Submodule.finrank_le (S ⊔ LinearMap.ker Y : Submodule ℝ V)
  have h₃ := LinearMap.finrank_range_add_finrank_ker Y
  omega

omit [FiniteDimensional ℝ V] in
private lemma noise_nonneg (hr : dim (LinearMap.range Y) = r) (hr0 : 0 < r)
    (hE : ∀ x, ‖E x‖ ≤ η * ‖x‖) : 0 ≤ η := by
  have hne : LinearMap.range Y ≠ ⊥ := by
    intro h
    rw [h, finrank_bot] at hr
    omega
  have hne' : ∃ y, y ∈ LinearMap.range Y ∧ y ≠ 0 := by
    by_contra hall
    apply hne
    ext y
    simp only [Submodule.mem_bot]
    constructor
    · intro hy
      by_contra hy0
      exact hall ⟨y, hy, hy0⟩
    · intro hy0
      rw [hy0]
      exact (LinearMap.range Y).zero_mem
  obtain ⟨y, hy, hy0⟩ := hne'
  obtain ⟨x, rfl⟩ := LinearMap.mem_range.mp hy
  have hx0 : x ≠ 0 := by
    intro hx
    rw [hx, map_zero] at hy0
    exact hy0 rfl
  have hnx : 0 < ‖x‖ :=
    lt_of_le_of_ne (norm_nonneg x) (Ne.symm (mt norm_eq_zero.mp hx0))
  have hle : 0 ≤ η * ‖x‖ := (norm_nonneg (E x)).trans (hE x)
  have hmul : 0 ≤ ‖x‖ * η := by rw [mul_comm]; exact hle
  exact nonneg_of_mul_nonneg_right hmul hnx

private lemma inner_nonneg_of_max
    (he : ∀ x, ∑ i, ⟪x, e i⟫_ℝ • e i = x)
    (hc : ∀ x, ‖W x‖ ≤ ‖x‖)
    (hmax : ∀ A : V →ₗ[ℝ] U, (∀ x, ‖A x‖ ≤ ‖x‖) → F e A X ≤ F e W X)
    (x : V) :
    0 ≤ ⟪W x, X x⟫_ℝ := by
  by_cases hx : x = 0
  · simp [hx]
  let S : Submodule ℝ V := Submodule.span ℝ {x}
  let T : V →ₗ[ℝ] V := (Sᗮ).starProjection.toLinearMap - S.starProjection.toLinearMap
  have hT (v : V) : ‖T v‖ ≤ ‖v‖ := by
    have hTv : T v = (Sᗮ).starProjection v + -(S.starProjection v) := by
      change (Sᗮ).starProjection v - S.starProjection v =
        (Sᗮ).starProjection v + -(S.starProjection v)
      abel
    have horth : ⟪(Sᗮ).starProjection v, -(S.starProjection v)⟫_ℝ = 0 := by
      rw [inner_neg_right, real_inner_comm, inner_proj_orth S v v, neg_zero]
    have hsq : ‖T v‖ ^ 2 ≤ ‖v‖ ^ 2 := by
      rw [hTv, norm_add_sq_of_orth horth, norm_neg]
      linarith only [norm_proj_sq_add S v]
    exact (le_abs_self _).trans ((sq_le_sq.mp hsq).trans_eq (abs_of_nonneg (norm_nonneg v)))
  have hWT : ∀ v, ‖(W.comp T) v‖ ≤ ‖v‖ := fun v => (hc (T v)).trans (hT v)
  have hdiff : W - W.comp T = cut W S + cut W S := by
    apply LinearMap.ext
    intro v
    have hv : v - T v = S.starProjection v + S.starProjection v := by
      change v - ((Sᗮ).starProjection v - S.starProjection v) =
        S.starProjection v + S.starProjection v
      rw [Submodule.starProjection_orthogonal_val]
      abel
    calc
      (W - W.comp T) v = W v - W (T v) := rfl
      _ = W (v - T v) := (map_sub W v (T v)).symm
      _ = W (S.starProjection v + S.starProjection v) := by rw [hv]
      _ = W (S.starProjection v) + W (S.starProjection v) := map_add W _ _
      _ = (cut W S + cut W S) v := rfl
  have hcut_nn : 0 ≤ F e (cut W S) X := by
    have hle := hmax (W.comp T) hWT
    have hsub : F e (W - W.comp T) X = 2 * F e (cut W S) X := by
      rw [hdiff, addL]
      ring
    rw [subL] at hsub
    linarith only [hle, hsub]
  have hxbot : x ∉ (⊥ : Submodule ℝ V) := by simp [hx]
  have hdimS : dim S = 1 := by
    have h := Submodule.finrank_sup_span_singleton hxbot
    rw [bot_sup_eq, finrank_bot, zero_add] at h
    exact h
  have hxpos : 0 < ‖x‖ ^ 2 :=
    sq_pos_of_pos (lt_of_le_of_ne (norm_nonneg x) (Ne.symm (mt norm_eq_zero.mp hx)))
  have hbd := cut_bound (A := W) (B := X) (S := S) (a := (‖x‖ ^ 2)⁻¹ * ⟪W x, X x⟫_ℝ) he (by
    intro v hv hv1
    obtain ⟨c, hc'⟩ := Submodule.mem_span_singleton.mp hv
    rw [← hc'] at hv1 ⊢
    have hc2 : c ^ 2 * ‖x‖ ^ 2 = 1 := by
      have h1 : ⟪c • x, c • x⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, hv1, one_pow]
      rw [real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq] at h1
      have hmul : c ^ 2 * ‖x‖ ^ 2 = c * (c * ‖x‖ ^ 2) := by ring
      linarith only [h1, hmul]
    have hc_inv : c ^ 2 = (‖x‖ ^ 2)⁻¹ := by
      apply mul_left_cancel₀ hxpos.ne'
      rw [mul_inv_cancel₀ hxpos.ne', mul_comm, hc2]
    rw [map_smul, map_smul, real_inner_smul_left, real_inner_smul_right]
    have hprod : c * (c * ⟪W x, X x⟫_ℝ) = c ^ 2 * ⟪W x, X x⟫_ℝ := by ring
    rw [hprod, hc_inv])
  rw [hdimS, Nat.cast_one, one_mul] at hbd
  exact nonneg_of_mul_nonneg_right (hcut_nn.trans hbd) (inv_pos.mpr hxpos)

private noncomputable def sat (e : ι → V) (W : V →L[ℝ] U) : Submodule ℝ V :=
  LinearMap.ker (defect e W).toLinearMap

private lemma supported_noisy (he : ∀ x, ∑ i, ⟪x, e i⟫_ℝ • e i = x) (hl : 0 < lam)
    (hs : ∀ A B, F e (H A) B = F e (H B) A)
    (hm : ∀ Z, objective e H lam E Y X ≤ objective e H lam E Y Z)
    {C : V →L[ℝ] U} (hC : C.toLinearMap = certificate H lam E Y X) :
    (LinearMap.ker X)ᗮ ≤ sat e C := by
  have hc := (subgradient_of_minimum he hl hs hm).1
  have hi := (support_of_minimum he hl hs hm).1
  rw [← hC] at hc hi
  intro x hx
  exact (mem_defect (W := C) he hc x).mpr (hi x hx)

private lemma sat_rank_noisy (he : ∀ x, ∑ i, ⟪x, e i⟫_ℝ • e i = x) (hl : 0 < lam)
    (hs : ∀ A B, F e (H A) B = F e (H B) A)
    {p : Set.Icc (0 : ℝ) 1 × (V →L[ℝ] U)} (hm : p ∈ graph e H lam E Y) :
    dim (LinearMap.range p.2.toLinearMap) ≤ dim (sat e (dual H lam E Y p)) := by
  have h := path_optimal_noisy (p := p) (e := e) (H := H) (lam := lam) (E := E) (Y := Y) hm
  rw [← row_dim]
  exact Submodule.finrank_mono (supported_noisy he hl (symmetric hs p.1) h
    (C := dual H lam E Y p) (by unfold dual; rw [LinearMap.coe_toContinuousLinearMap]))

private lemma uniqueness_noisy (he : ∀ x, ∑ i, ⟪x, e i⟫_ℝ • e i = x) (hl : 0 < lam)
    (hs : ∀ A B, F e (H A) B = F e (H B) A)
    (hp : ∀ A, 0 ≤ F e (H A) A)
    (hrip : Restricted e H (r + k) δ) (hd : δ < 1)
    (hm : ∀ Z, objective e H lam E Y X ≤ objective e H lam E Y Z)
    {C : V →L[ℝ] U} (hC : C.toLinearMap = certificate H lam E Y X)
    (hc : dim (sat e C) ≤ k)
    {Z : V →ₗ[ℝ] U} (hz : ∀ A, objective e H lam E Y Z ≤ objective e H lam E Y A) :
    Z = X := by
  obtain ⟨h0, hu⟩ := common_certificate he hl hs hp hm hz
  have hx := supported_noisy he hl hs hm hC
  have hz' := supported_noisy he hl hs hz (C := C) (hC.trans hu)
  have hZ : dim (LinearMap.range (Z - X)) ≤ r + k := by
    refine le_trans (rank_of_support (S := sat e C) ?_) (by omega)
    intro x h
    rw [LinearMap.sub_apply, kills hz' h, kills hx h, sub_self]
  have hb := (abs_le.mp (hrip _ hZ)).1
  rw [h0] at hb
  have hn : F e (0 : V →ₗ[ℝ] U) (Z - X) = 0 := by simp [RipContact.frobenius]
  rw [hn] at hb
  apply sub_eq_zero.mp
  apply null he
  apply nonpos_of_mul_nonpos_right _ (sub_pos.mpr hd)
  linarith only [hb]

variable [FiniteDimensional ℝ U]

private noncomputable def lcut (R : Submodule ℝ U) (A : V →ₗ[ℝ] U) : V →ₗ[ℝ] U :=
  R.starProjection.toLinearMap.comp A

omit [FiniteDimensional ℝ V] in
private lemma lcut_orth (e : ι → V) (R : Submodule ℝ U) (A B : V →ₗ[ℝ] U) :
    F e (lcut R A) (lcut Rᗮ B) = 0 := by
  unfold RipContact.frobenius
  refine Finset.sum_eq_zero fun i _ => ?_
  change ⟪R.starProjection (A (e i)), (Rᗮ).starProjection (B (e i))⟫_ℝ = 0
  exact inner_proj_orth R (A (e i)) (B (e i))

omit [FiniteDimensional ℝ V] in
private lemma lcut_norm_sq_bound (he : ∀ x, ∑ i, ⟪x, e i⟫_ℝ • e i = x)
    {R : Submodule ℝ U} (hE : ∀ x, ‖E x‖ ≤ η * ‖x‖) :
    F e (lcut R E) (lcut R E) ≤ (dim R : ℝ) * η ^ 2 := by
  classical
  obtain ⟨s, _, hs, hm⟩ := exists_maximal_orthonormal (orthonormal_empty ℝ R)
  obtain ⟨b, hb⟩ := (maximal_orthonormal_iff_basis_of_finiteDimensional hs).mp hm
  let : Finite s := b.finite_index_of_rank_lt_aleph0 (Module.rank_lt_aleph0 ℝ R)
  let : Fintype s := Fintype.ofFinite s
  have ho : Orthonormal ℝ b := by rw [hb]; exact hs
  have hproj (u : U) : R.starProjection u = ∑ j : s, ⟪(b j : U), u⟫_ℝ • (b j : U) := by
    let y := R.orthogonalProjectionOnto u
    have hc (j : s) : b.repr y j = ⟪(b j : U), u⟫_ℝ := by
      have hh := ho.inner_right_fintype (b.repr y) j
      rw [b.sum_repr] at hh
      have hz := Submodule.inner_right_of_mem_orthogonal (b j).property
        (Submodule.sub_starProjection_mem_orthogonal (K := R) u)
      rw [inner_sub_right] at hz
      exact hh.symm.trans (sub_eq_zero.mp hz).symm
    have h := congrArg R.subtype (b.sum_repr y)
    rw [map_sum] at h
    simp only [map_smul, hc] at h
    exact h.symm
  have hnorm (u : U) :
      ⟪R.starProjection u, R.starProjection u⟫_ℝ = ∑ j : s, ⟪(b j : U), u⟫_ℝ ^ 2 := by
    calc
      ⟪R.starProjection u, R.starProjection u⟫_ℝ
          = ⟪u, R.starProjection (R.starProjection u)⟫_ℝ := inner_proj_left R u _
      _ = ⟪R.starProjection u, u⟫_ℝ := by
            rw [Submodule.starProjection_eq_self_iff.mpr (proj_mem R u), real_inner_comm]
      _ = ⟪∑ j : s, ⟪(b j : U), u⟫_ℝ • (b j : U), u⟫_ℝ := by rw [hproj u]
      _ = ∑ j : s, ⟪(b j : U), u⟫_ℝ ^ 2 := by
            simp only [sum_inner, real_inner_smul_left]
            exact Finset.sum_congr rfl fun j _ => (sq _).symm
  have heval : F e (lcut R E) (lcut R E) = ∑ j : s, ∑ i : ι, ⟪(b j : U), E (e i)⟫_ℝ ^ 2 := by
    calc
      F e (lcut R E) (lcut R E)
          = ∑ i : ι, ⟪R.starProjection (E (e i)), R.starProjection (E (e i))⟫_ℝ := rfl
      _ = ∑ i : ι, ∑ j : s, ⟪(b j : U), E (e i)⟫_ℝ ^ 2 :=
            Finset.sum_congr rfl fun i _ => hnorm (E (e i))
      _ = ∑ j : s, ∑ i : ι, ⟪(b j : U), E (e i)⟫_ℝ ^ 2 := Finset.sum_comm
  have hvec (u : U) (hu : ‖u‖ = 1) : ∑ i : ι, ⟪u, E (e i)⟫_ℝ ^ 2 ≤ η ^ 2 := by
    let c : ι → ℝ := fun i => ⟪u, E (e i)⟫_ℝ
    let z : V := ∑ i : ι, c i • e i
    let S : ℝ := ∑ i : ι, c i ^ 2
    have hS0 : 0 ≤ S := Finset.sum_nonneg fun i _ => sq_nonneg (c i)
    have hEz : ⟪u, E z⟫_ℝ = S := by
      unfold z S
      simp only [map_sum, map_smul, inner_sum, real_inner_smul_right]
      exact Finset.sum_congr rfl fun i _ => (sq (c i)).symm
    have hparseval : ∑ i : ι, ⟪z, e i⟫_ℝ ^ 2 = ‖z‖ ^ 2 := by
      calc
        ∑ i : ι, ⟪z, e i⟫_ℝ ^ 2
            = ∑ i : ι, ⟪z, e i⟫_ℝ * ⟪z, e i⟫_ℝ := Finset.sum_congr rfl fun i _ => sq _
        _ = ⟪z, ∑ i : ι, ⟪z, e i⟫_ℝ • e i⟫_ℝ := by
              simp only [inner_sum, real_inner_smul_right]
        _ = ⟪z, z⟫_ℝ := by rw [he z]
        _ = ‖z‖ ^ 2 := real_inner_self_eq_norm_sq z
    have hcross : ∑ i : ι, c i * ⟪z, e i⟫_ℝ = ‖z‖ ^ 2 := by
      calc
        ∑ i : ι, c i * ⟪z, e i⟫_ℝ
            = ⟪z, ∑ i : ι, c i • e i⟫_ℝ := by
              simp only [inner_sum, real_inner_smul_right]
        _ = ⟪z, z⟫_ℝ := rfl
        _ = ‖z‖ ^ 2 := real_inner_self_eq_norm_sq z
    have hz_le : ‖z‖ ^ 2 ≤ S := by
      have hnn : 0 ≤ ∑ i : ι, (c i - ⟪z, e i⟫_ℝ) ^ 2 :=
        Finset.sum_nonneg fun i _ => sq_nonneg _
      have hexp : ∑ i : ι, (c i - ⟪z, e i⟫_ℝ) ^ 2 =
          S - 2 * ∑ i : ι, c i * ⟪z, e i⟫_ℝ + ∑ i : ι, ⟪z, e i⟫_ℝ ^ 2 := by
        have h1 (i : ι) : (c i - ⟪z, e i⟫_ℝ) ^ 2 =
            c i ^ 2 - 2 * (c i * ⟪z, e i⟫_ℝ) + ⟪z, e i⟫_ℝ ^ 2 := by ring
        unfold S
        simp only [h1, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
      linarith only [hnn, hexp, hcross, hparseval]
    have hS_le : S ≤ η * ‖z‖ := by
      calc
        S = ⟪u, E z⟫_ℝ := hEz.symm
        _ ≤ ‖u‖ * ‖E z‖ := inner_le_mul_norm u (E z)
        _ = ‖E z‖ := by rw [hu, one_mul]
        _ ≤ η * ‖z‖ := hE z
    have hS2 : S ^ 2 ≤ η ^ 2 * S := by
      have h1 : S ^ 2 ≤ (η * ‖z‖) ^ 2 := pow_le_pow_left₀ hS0 hS_le 2
      calc
        S ^ 2 ≤ (η * ‖z‖) ^ 2 := h1
        _ = η ^ 2 * ‖z‖ ^ 2 := by ring
        _ ≤ η ^ 2 * S := mul_le_mul_of_nonneg_left hz_le (sq_nonneg η)
    change S ≤ η ^ 2
    by_cases hSz : S = 0
    · rw [hSz]
      exact sq_nonneg η
    · have hSpos : 0 < S := lt_of_le_of_ne hS0 (Ne.symm hSz)
      have hmul : S * S ≤ η ^ 2 * S := by rw [← sq]; exact hS2
      exact le_of_mul_le_mul_right hmul hSpos
  rw [heval, Module.finrank_eq_card_basis b]
  calc
    ∑ j : s, ∑ i : ι, ⟪(b j : U), E (e i)⟫_ℝ ^ 2
        ≤ ∑ _ : s, η ^ 2 := Finset.sum_le_sum fun j _ => hvec (b j : U) (ho.1 j)
    _ = (Fintype.card s : ℝ) * η ^ 2 := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

-- Split the residual into orthogonal blocks and bound the projected noise energies.
private lemma projected_noise_energies
    (Y : V →ₗ[ℝ] U)
    (he : ∀ x, ∑ i, ⟪x, e i⟫_ℝ • e i = x)
    (hc : ∀ x, ‖W x‖ ≤ ‖x‖)
    (hE : ∀ x, ‖E x‖ ≤ η * ‖x‖) :
    let R := LinearMap.range Y
    let K := LinearMap.ker Y
    let W0 := lcut R (cut W Kᗮ)
    let E0 := lcut R (cut E Kᗮ)
    let E1 := lcut R (cut E K)
    let E2 := lcut Rᗮ (cut E Kᗮ)
    let E3 := lcut Rᗮ (cut E K)
    let A := W0 + E3
    let M := A - E
    let r_real : ℝ := (dim R : ℝ)
    M = (W0 - E0) - E1 - E2 ∧
    F e M M = F e W0 W0 - 2 * F e W0 E0 + F e E0 E0 + F e E1 E1 + F e E2 E2 ∧
    F e W0 W0 ≤ r_real ∧
    F e E0 E0 + F e E1 E1 ≤ η ^ 2 * r_real ∧
    F e E0 E0 + F e E2 E2 ≤ η ^ 2 * r_real := by
  let R := LinearMap.range Y
  let K := LinearMap.ker Y
  let W0 := lcut R (cut W Kᗮ)
  let E0 := lcut R (cut E Kᗮ)
  let E1 := lcut R (cut E K)
  let E2 := lcut Rᗮ (cut E Kᗮ)
  let E3 := lcut Rᗮ (cut E K)
  let A := W0 + E3
  let M := A - E
  have hE_split : E = E0 + E1 + E2 + E3 := by
    apply LinearMap.ext
    intro x
    have hx : (Kᗮ).starProjection x + K.starProjection x = x := by
      rw [Submodule.starProjection_orthogonal_val]
      abel
    have hR1 : R.starProjection (E ((Kᗮ).starProjection x)) +
        (Rᗮ).starProjection (E ((Kᗮ).starProjection x)) = E ((Kᗮ).starProjection x) := by
      have hR (u : U) : R.starProjection u + (Rᗮ).starProjection u = u := by
        rw [Submodule.starProjection_orthogonal_val]
        abel
      exact hR _
    have hR2 : R.starProjection (E (K.starProjection x)) +
        (Rᗮ).starProjection (E (K.starProjection x)) = E (K.starProjection x) := by
      rw [Submodule.starProjection_orthogonal_val]
      abel
    calc
      E x = E ((Kᗮ).starProjection x + K.starProjection x) := by rw [hx]
      _ = E ((Kᗮ).starProjection x) + E (K.starProjection x) := map_add E _ _
      _ = (R.starProjection (E ((Kᗮ).starProjection x)) +
            (Rᗮ).starProjection (E ((Kᗮ).starProjection x))) +
          (R.starProjection (E (K.starProjection x)) +
            (Rᗮ).starProjection (E (K.starProjection x))) := by
            rw [hR1, hR2]
      _ = (E0 + E1 + E2 + E3) x := by
            change _ = R.starProjection (E ((Kᗮ).starProjection x)) +
              R.starProjection (E (K.starProjection x)) +
              (Rᗮ).starProjection (E ((Kᗮ).starProjection x)) +
              (Rᗮ).starProjection (E (K.starProjection x))
            abel
  have hM_split : M = (W0 - E0) - E1 - E2 := by
    unfold M A
    rw [hE_split]
    abel
  have hlcutE : lcut R E = E0 + E1 := by
    apply LinearMap.ext
    intro x
    have hx : (Kᗮ).starProjection x + K.starProjection x = x := by
      rw [Submodule.starProjection_orthogonal_val]
      abel
    change R.starProjection (E x) =
      R.starProjection (E ((Kᗮ).starProjection x)) + R.starProjection (E (K.starProjection x))
    calc
      R.starProjection (E x)
          = R.starProjection (E ((Kᗮ).starProjection x + K.starProjection x)) := by rw [hx]
      _ = R.starProjection (E ((Kᗮ).starProjection x) + E (K.starProjection x)) := by rw [map_add]
      _ = R.starProjection (E ((Kᗮ).starProjection x)) +
          R.starProjection (E (K.starProjection x)) := map_add R.starProjection _ _
  have hcutE : cut E Kᗮ = E0 + E2 := by
    apply LinearMap.ext
    intro x
    change E ((Kᗮ).starProjection x) =
      R.starProjection (E ((Kᗮ).starProjection x)) +
      (Rᗮ).starProjection (E ((Kᗮ).starProjection x))
    have hR (u : U) : R.starProjection u + (Rᗮ).starProjection u = u := by
      rw [Submodule.starProjection_orthogonal_val]
      abel
    exact (hR _).symm
  have h01 : F e E0 E1 = 0 := by
    rw [show E0 = cut (lcut R E) Kᗮ from LinearMap.ext fun _ => rfl,
      show E1 = cut (lcut R E) K from LinearMap.ext fun _ => rfl]
    exact cut_orth he K (lcut R E) (lcut R E)
  have h02 : F e E0 E2 = 0 := lcut_orth e R (cut E Kᗮ) (cut E Kᗮ)
  have hW0E0_cut : W0 - E0 = cut (lcut R (W - E)) Kᗮ := by
    apply LinearMap.ext
    intro x
    change R.starProjection (W ((Kᗮ).starProjection x)) -
      R.starProjection (E ((Kᗮ).starProjection x)) =
      R.starProjection (W ((Kᗮ).starProjection x) - E ((Kᗮ).starProjection x))
    rw [map_sub]
  have hWE_E1 : F e (W0 - E0) E1 = 0 := by
    rw [hW0E0_cut, show E1 = cut (lcut R E) K from LinearMap.ext fun _ => rfl]
    exact cut_orth he K (lcut R (W - E)) (lcut R E)
  have h12_lcut : (W0 - E0) - E1 = lcut R (cut (W - E) Kᗮ - cut E K) := by
    apply LinearMap.ext
    intro x
    change R.starProjection (W ((Kᗮ).starProjection x)) -
      R.starProjection (E ((Kᗮ).starProjection x)) -
      R.starProjection (E (K.starProjection x)) =
      R.starProjection ((W ((Kᗮ).starProjection x) - E ((Kᗮ).starProjection x)) -
        E (K.starProjection x))
    rw [map_sub, map_sub]
  have hWE_E2 : F e ((W0 - E0) - E1) E2 = 0 := by
    rw [h12_lcut]
    exact lcut_orth e R (cut (W - E) Kᗮ - cut E K) (cut E Kᗮ)
  have hMM : F e M M = F e W0 W0 - 2 * F e W0 E0 + F e E0 E0 + F e E1 E1 + F e E2 E2 := by
    rw [hM_split, pyth_frob_sub e hWE_E2, pyth_frob_sub e hWE_E1,
      subL, frobenius_sub_right, frobenius_sub_right, comm e E0 W0]
    ring
  let r_real : ℝ := (dim R : ℝ)
  have hW0 : F e W0 W0 ≤ r_real := by
    have hW0_eq : W0 = cut (lcut R W) Kᗮ := LinearMap.ext fun _ => rfl
    have hu := cut_bound (A := lcut R W) (B := W0) (S := Kᗮ) (a := 1) he (by
      intro x hx h1
      rw [hW0_eq, cut_self (lcut R W) hx, real_inner_self_eq_norm_sq]
      have hn : ‖lcut R W x‖ ≤ 1 := by
        change ‖R.starProjection (W x)‖ ≤ 1
        calc
          ‖R.starProjection (W x)‖ ≤ ‖W x‖ := norm_proj_le R (W x)
          _ ≤ ‖x‖ := hc x
          _ = 1 := h1
      simpa only [one_pow] using pow_le_pow_left₀ (norm_nonneg _) hn 2)
    rw [← hW0_eq, mul_one, show dim (Kᗮ) = dim R from row_dim Y] at hu
    exact hu
  have hE01 : F e E0 E0 + F e E1 E1 ≤ η ^ 2 * r_real := by
    have hu := lcut_norm_sq_bound (R := R) he hE
    rw [hlcutE, pyth_frob e h01, mul_comm] at hu
    exact hu
  have hE02 : F e E0 E0 + F e E2 E2 ≤ η ^ 2 * r_real := by
    have hu := cut_bound (A := E) (B := cut E Kᗮ) (S := Kᗮ) (a := η ^ 2) he (by
      intro x hx h1
      rw [cut_self E hx, real_inner_self_eq_norm_sq]
      have hn : ‖E x‖ ≤ η := by
        calc
          ‖E x‖ ≤ η * ‖x‖ := hE x
          _ = η := by rw [h1, mul_one]
      exact pow_le_pow_left₀ (norm_nonneg _) hn 2)
    rw [hcutE, pyth_frob e h02, show dim (Kᗮ) = dim R from row_dim Y, mul_comm] at hu
    exact hu
  exact ⟨hM_split, hMM, hW0, hE01, hE02⟩

/-- Sharp additive-noise longitudinal estimate and equality rigidity.
Replaces the noiseless longitudinal bound by testing dual maximality of `W`
against the two-sided block contraction `Q W P + Q_⊥ E P_⊥`. -/
theorem noisy_longitudinal
    (he : ∀ x, ∑ i, ⟪x, e i⟫_ℝ • e i = x)
    (hc : ∀ x, ‖W x‖ ≤ ‖x‖)
    (hmax : ∀ A : V →ₗ[ℝ] U, (∀ x, ‖A x‖ ≤ ‖x‖) → F e A X ≤ F e W X)
    (hE : ∀ x, ‖E x‖ ≤ η * ‖x‖) (hη0 : 0 ≤ η) (hη1 : η ≤ 1)
    (hlam : 0 < lam) (hdx : D = lam⁻¹ • (Y - X))
    {a c : ℝ} (ha : 0 < a)
    (har : a * c = (1 + η) ^ 2 * (dim (LinearMap.range Y) : ℝ)) :
    2 * F e (W - E) D ≤ a * F e D D + c ∧
    (2 * F e (W - E) D = a * F e D D + c → LinearMap.ker Y ≤ LinearMap.ker D) := by
  let R := LinearMap.range Y
  let K := LinearMap.ker Y
  let W0 := lcut R (cut W Kᗮ)
  let E0 := lcut R (cut E Kᗮ)
  let E1 := lcut R (cut E K)
  let E2 := lcut Rᗮ (cut E Kᗮ)
  let E3 := lcut Rᗮ (cut E K)
  let A := W0 + E3
  let M := A - E
  have hA : ∀ x, ‖A x‖ ≤ ‖x‖ := by
    intro x
    have horth : ⟪W0 x, E3 x⟫_ℝ = 0 := by
      change ⟪R.starProjection (W ((Kᗮ).starProjection x)),
        (Rᗮ).starProjection (E (K.starProjection x))⟫_ℝ = 0
      exact inner_proj_orth R _ _
    have hW0x : ‖W0 x‖ ≤ ‖(Kᗮ).starProjection x‖ := by
      change ‖R.starProjection (W ((Kᗮ).starProjection x))‖ ≤ ‖(Kᗮ).starProjection x‖
      exact (norm_proj_le R _).trans (hc _)
    have hE3x : ‖E3 x‖ ≤ ‖K.starProjection x‖ := by
      change ‖(Rᗮ).starProjection (E (K.starProjection x))‖ ≤ ‖K.starProjection x‖
      calc
        ‖(Rᗮ).starProjection (E (K.starProjection x))‖
            ≤ ‖E (K.starProjection x)‖ := norm_proj_le Rᗮ _
        _ ≤ η * ‖K.starProjection x‖ := hE _
        _ ≤ 1 * ‖K.starProjection x‖ := mul_le_mul_of_nonneg_right hη1 (norm_nonneg _)
        _ = ‖K.starProjection x‖ := one_mul _
    have hsq : ‖A x‖ ^ 2 ≤ ‖x‖ ^ 2 := by
      have hsum : ‖A x‖ ^ 2 = ‖W0 x‖ ^ 2 + ‖E3 x‖ ^ 2 := by
        change ‖W0 x + E3 x‖ ^ 2 = ‖W0 x‖ ^ 2 + ‖E3 x‖ ^ 2
        exact norm_add_sq_of_orth horth
      have hw2 : ‖W0 x‖ ^ 2 ≤ ‖(Kᗮ).starProjection x‖ ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hW0x 2
      have he2 : ‖E3 x‖ ^ 2 ≤ ‖K.starProjection x‖ ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hE3x 2
      have hpyth := norm_proj_sq_add K x
      linarith only [hsum, hw2, he2, hpyth]
    exact (le_abs_self _).trans ((sq_le_sq.mp hsq).trans_eq (abs_of_nonneg (norm_nonneg x)))
  have hE3Y : F e E3 Y = 0 := by
    unfold RipContact.frobenius
    refine Finset.sum_eq_zero fun i _ => ?_
    change ⟪(Rᗮ).starProjection (E (K.starProjection (e i))), Y (e i)⟫_ℝ = 0
    rw [real_inner_comm]
    exact Submodule.inner_right_of_mem_orthogonal (LinearMap.mem_range_self Y (e i)) (proj_mem Rᗮ _)
  have hW0Y : F e W0 Y = F e (cut W Kᗮ) Y := by
    unfold RipContact.frobenius
    refine Finset.sum_congr rfl fun i _ => ?_
    change ⟪R.starProjection (cut W Kᗮ (e i)), Y (e i)⟫_ℝ = ⟪cut W Kᗮ (e i), Y (e i)⟫_ℝ
    rw [inner_proj_left, Submodule.starProjection_eq_self_iff.mpr
      (LinearMap.mem_range_self Y (e i))]
  have hcutKY : F e (cut W K) Y = 0 := by
    have hu := cut_bound (A := W) (B := Y) (S := K) (a := 0) he (by
      intro x hx _
      rw [LinearMap.mem_ker.mp hx, inner_zero_right])
    have hl := cut_bound (A := W) (B := -Y) (S := K) (a := 0) he (by
      intro x hx _
      rw [LinearMap.neg_apply, LinearMap.mem_ker.mp hx, neg_zero, inner_zero_right])
    have hn : F e (cut W K) (-Y) = -F e (cut W K) Y := by
      simp only [RipContact.frobenius, LinearMap.neg_apply, inner_neg_right, Finset.sum_neg_distrib]
    rw [mul_zero] at hu hl
    linarith only [hu, hl, hn]
  have hcutW : cut W Kᗮ = W - cut W K := by
    apply LinearMap.ext
    intro x
    change W ((Kᗮ).starProjection x) = W x - W (K.starProjection x)
    rw [Submodule.starProjection_orthogonal_val, map_sub]
  have hAY : F e A Y = F e W Y := by
    unfold A
    rw [addL, hE3Y, add_zero, hW0Y, hcutW, subL, hcutKY, sub_zero]
  have hAX : F e A X ≤ F e W X := hmax A hA
  have hYX : Y - X = lam • D := by
    rw [hdx, smul_smul, mul_inv_cancel₀ hlam.ne', one_smul]
  have hWA_D : F e (W - A) D ≤ 0 := by
    have hmul : lam * F e (W - A) D ≤ 0 := by
      rw [← smR, ← hYX, frobenius_sub_right, subL, subL]
      linarith only [hAY, hAX]
    exact nonpos_of_mul_nonpos_right hmul hlam
  have hMD : F e (W - E) D ≤ F e M D := by
    unfold M
    rw [subL, subL]
    rw [subL] at hWA_D
    linarith only [hWA_D]
  let r_real : ℝ := (dim R : ℝ)
  have hr_nn : 0 ≤ r_real := Nat.cast_nonneg _
  obtain ⟨hM_split, hMM, hW0, hE01, hE02⟩ :
      M = (W0 - E0) - E1 - E2 ∧
      F e M M = F e W0 W0 - 2 * F e W0 E0 + F e E0 E0 + F e E1 E1 + F e E2 E2 ∧
      F e W0 W0 ≤ r_real ∧
      F e E0 E0 + F e E1 E1 ≤ η ^ 2 * r_real ∧
      F e E0 E0 + F e E2 E2 ≤ η ^ 2 * r_real :=
    projected_noise_energies (W := W) (E := E) (η := η) Y he hc hE
  let sr : ℝ := Real.sqrt r_real
  have hsr0 : 0 ≤ sr := Real.sqrt_nonneg _
  have hsr2 : sr ^ 2 = r_real := Real.sq_sqrt hr_nn
  let α : ℝ := Real.sqrt (F e E0 E0)
  have hα0 : 0 ≤ α := Real.sqrt_nonneg _
  have hα2 : α ^ 2 = F e E0 E0 := Real.sq_sqrt (nn e E0)
  have hα_le : α ≤ η * sr := by
    have hsq : α ^ 2 ≤ (η * sr) ^ 2 := by
      rw [hα2, mul_pow, hsr2]
      linarith only [hE01, nn e E1]
    exact (le_abs_self _).trans
      ((sq_le_sq.mp hsq).trans_eq (abs_of_nonneg (mul_nonneg hη0 hsr0)))
  have hsw0 : Real.sqrt (F e W0 W0) ≤ sr := by
    have hsq : (Real.sqrt (F e W0 W0)) ^ 2 ≤ sr ^ 2 := by
      rw [Real.sq_sqrt (nn e W0), hsr2]
      exact hW0
    exact (le_abs_self _).trans ((sq_le_sq.mp hsq).trans_eq (abs_of_nonneg hsr0))
  have hW0E0 : -F e W0 E0 ≤ sr * α := by
    have hcs : -(Real.sqrt (F e W0 W0) * α) ≤ F e W0 E0 := (abs_le.mp (frob_abs_le e W0 E0)).1
    have hmul := mul_le_mul_of_nonneg_right hsw0 hα0
    linarith only [hcs, hmul]
  let s : ℝ := η * sr - α
  have hs0 : 0 ≤ s := sub_nonneg.mpr hα_le
  have hgap_id :
      r_real + 2 * (sr * α) - α ^ 2 + 2 * (η ^ 2 * r_real) +
        2 * (1 - η) * sr * s + s ^ 2 = (1 + η) ^ 2 * r_real := by
    unfold s
    rw [← hsr2]
    ring
  have hM_gap :
      F e M M + 2 * (1 - η) * sr * s + s ^ 2 +
        (η ^ 2 * r_real - (F e E0 E0 + F e E1 E1)) +
        (η ^ 2 * r_real - (F e E0 E0 + F e E2 E2)) ≤ (1 + η) ^ 2 * r_real := by
    linarith only [hMM, hW0, hW0E0, hα2, hgap_id]
  have hslack1 : 0 ≤ 2 * (1 - η) * sr * s :=
    mul_nonneg (mul_nonneg (mul_nonneg (by linarith) (sub_nonneg.mpr hη1)) hsr0) hs0
  have hslack2 : 0 ≤ s ^ 2 := sq_nonneg s
  have hslack3 : 0 ≤ η ^ 2 * r_real - (F e E0 E0 + F e E1 E1) := sub_nonneg.mpr hE01
  have hslack4 : 0 ≤ η ^ 2 * r_real - (F e E0 E0 + F e E2 E2) := sub_nonneg.mpr hE02
  have heq :
      F e (M - a • D) (M - a • D) +
        2 * (1 - η) * sr * s + s ^ 2 +
        (η ^ 2 * r_real - (F e E0 E0 + F e E1 E1)) +
        (η ^ 2 * r_real - (F e E0 E0 + F e E2 E2)) ≤
      a * (a * F e D D + c - 2 * F e (W - E) D) := by
    have hq := quad e M D a
    have har' : a * c = (1 + η) ^ 2 * r_real := har
    have hMD' := mul_le_mul_of_nonneg_left hMD ha.le
    have halg : a * (a * F e D D + c - 2 * F e (W - E) D) =
        a * c - 2 * (a * F e (W - E) D) + a ^ 2 * F e D D := by ring
    have hq' : F e (M - a • D) (M - a • D) =
        F e M M - 2 * (a * F e M D) + a ^ 2 * F e D D := by
      rw [hq]
      ring
    linarith only [hM_gap, har', hMD', halg, hq']
  constructor
  · have hnn : 0 ≤ a * (a * F e D D + c - 2 * F e (W - E) D) := by
      linarith only [nn e (M - a • D), hslack1, hslack2, hslack3, hslack4, heq]
    exact sub_nonneg.mp (nonneg_of_mul_nonneg_right hnn ha)
  intro hh
  rw [hh, sub_self, mul_zero] at heq
  have hMD0 : F e (M - a • D) (M - a • D) ≤ 0 := by
    linarith only [hslack1, hslack2, hslack3, hslack4, heq]
  have hs_sq0 : s ^ 2 ≤ 0 := by
    linarith only [nn e (M - a • D), hslack1, hslack3, hslack4, heq]
  have hs_eq0 : s = 0 := by
    by_contra hne
    have hpos : 0 < s ^ 2 := sq_pos_of_pos (lt_of_le_of_ne hs0 (Ne.symm hne))
    linarith only [hs_sq0, hpos]
  have hE0_eq : F e E0 E0 = η ^ 2 * r_real := by
    have hα_eq : α = η * sr := by
      unfold s at hs_eq0
      linarith only [hs_eq0]
    calc
      F e E0 E0 = α ^ 2 := hα2.symm
      _ = (η * sr) ^ 2 := by rw [hα_eq]
      _ = η ^ 2 * sr ^ 2 := mul_pow η sr 2
      _ = η ^ 2 * r_real := by rw [hsr2]
  have hE1_le : F e E1 E1 ≤ 0 := by linarith only [hE01, hE0_eq]
  have hE2_le : F e E2 E2 ≤ 0 := by linarith only [hE02, hE0_eq]
  have hMaD : M = a • D := sub_eq_zero.mp (null he hMD0)
  have hE1_0 : E1 = 0 := null he hE1_le
  have hE2_0 : E2 = 0 := null he hE2_le
  intro x hx
  have hm : x ∈ Kᗮᗮ := K.le_orthogonal_orthogonal hx
  have hW0x : W0 x = 0 := by
    change R.starProjection (cut W Kᗮ x) = 0
    rw [cut_zero W hm, map_zero]
  have hE0x : E0 x = 0 := by
    change R.starProjection (cut E Kᗮ x) = 0
    rw [cut_zero E hm, map_zero]
  have hMx : M x = 0 := by
    rw [hM_split, hE1_0, hE2_0, sub_zero, sub_zero, LinearMap.sub_apply, hW0x, hE0x, sub_self]
  rw [hMaD, LinearMap.smul_apply] at hMx
  exact LinearMap.mem_ker.mpr ((smul_eq_zero.mp hMx).resolve_left ha.ne')

/-- Sharp noisy RIP obstruction at the exact critical threshold
`δ^2 * ((1 - η)^2 * (k - r) + (1 + η)^2 * r) = (1 - η)^2 * (k - r)`. -/
theorem noisy_obstruction
    (he : ∀ x, ∑ i, ⟪x, e i⟫_ℝ • e i = x)
    (hs : ∀ A B, F e (H A) B = F e (H B) A)
    (hrip : Restricted e H (r + k) δ)
    (hd : 0 < δ) (hd1 : δ ^ 2 < 1)
    (hη0 : 0 ≤ η) (hη1 : η < 1)
    (hk : r < k)
    (hδ : δ ^ 2 * ((1 - η) ^ 2 * ((k - r : ℕ) : ℝ) + (1 + η) ^ 2 * (r : ℝ)) =
      (1 - η) ^ 2 * ((k - r : ℕ) : ℝ))
    (hr : dim (LinearMap.range Y) = r) (hlam : 0 < lam)
    (hdx : D = lam⁻¹ • (Y - X))
    (t : Set.Icc (0 : ℝ) 1) (hw : W = path H t D + E)
    (hc : ∀ x, ‖W x‖ ≤ ‖x‖)
    (hmax : ∀ A : V →ₗ[ℝ] U, (∀ x, ‖A x‖ ≤ ‖x‖) → F e A X ≤ F e W X)
    (hE : ∀ x, ‖E x‖ ≤ η * ‖x‖)
    {J L : Submodule ℝ V} (hj : k - r ≤ dim J)
    (hy : J ≤ LinearMap.ker Y) (hi : ∀ x ∈ J, ‖W x‖ = ‖x‖)
    (hjl : J ≤ L) (hl : dim L ≤ r + k)
    (hdL : ∀ x ∈ Lᗮ, D x = 0) :
    t.val = 1 ∧ dim J = k - r ∧ LinearMap.ker Y ≤ LinearMap.ker D := by
  have hd0 := sq_pos_of_pos hd
  have h1η : 0 < 1 - η := sub_pos.mpr hη1
  let v : ℝ := (1 - η) * (δ ^ 2)⁻¹
  let c : ℝ := (1 - η) ^ 2 * ((k - r : ℕ) : ℝ) * (δ ^ 2)⁻¹
  have hv : δ ^ 2 * v = 1 - η := by
    unfold v
    calc
      δ ^ 2 * ((1 - η) * (δ ^ 2)⁻¹) = (1 - η) * (δ ^ 2 * (δ ^ 2)⁻¹) := by ring
      _ = 1 - η := by rw [mul_inv_cancel₀ hd0.ne', mul_one]
  have hkr0 : (0 : ℝ) < ((k - r : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.sub_pos_of_lt hk)
  have hc0 : 0 < c := mul_pos (mul_pos (sq_pos_of_pos h1η) hkr0) (inv_pos.mpr hd0)
  have ha : (1 - δ ^ 2) * c = (1 + η) ^ 2 * (dim (LinearMap.range Y) : ℝ) := by
    rw [hr]
    have hmul : δ ^ 2 * ((1 - δ ^ 2) * c) = δ ^ 2 * ((1 + η) ^ 2 * (r : ℝ)) := by
      unfold c
      have hcancel :
          δ ^ 2 * ((1 - δ ^ 2) * ((1 - η) ^ 2 * ((k - r : ℕ) : ℝ) * (δ ^ 2)⁻¹)) =
          (1 - δ ^ 2) * ((1 - η) ^ 2 * ((k - r : ℕ) : ℝ)) * (δ ^ 2 * (δ ^ 2)⁻¹) := by ring
      rw [hcancel, mul_inv_cancel₀ hd0.ne', mul_one]
      have hδ' :
          (1 - δ ^ 2) * ((1 - η) ^ 2 * ((k - r : ℕ) : ℝ)) - δ ^ 2 * ((1 + η) ^ 2 * (r : ℝ)) =
          (1 - η) ^ 2 * ((k - r : ℕ) : ℝ) -
            δ ^ 2 * ((1 - η) ^ 2 * ((k - r : ℕ) : ℝ) + (1 + η) ^ 2 * (r : ℝ)) := by ring
      linarith only [hδ, hδ']
    exact mul_left_cancel₀ hd0.ne' hmul
  obtain ⟨hg, hrigid⟩ :=
    noisy_longitudinal he hc hmax hE hη0 hη1.le hlam hdx (sub_pos.mpr hd1) ha
  let R := cut W J
  have hWR : F e W R = (dim J : ℝ) := by
    rw [comm]
    apply cut_eq (A := W) (B := W) (S := J) he
    intro x hx h1
    rw [real_inner_self_eq_norm_sq, hi x hx, h1, one_pow]
  have hRR : F e R R = (dim J : ℝ) := by
    apply cut_eq (A := W) (B := R) (S := J) he
    intro x hx h1
    unfold R
    rw [cut_self W hx, real_inner_self_eq_norm_sq, hi x hx, h1, one_pow]
  have hER : F e E R ≤ (dim J : ℝ) * η := by
    rw [comm]
    apply cut_bound (A := W) (B := E) (S := J) (a := η) he
    intro x _ h1
    calc
      ⟪W x, E x⟫_ℝ ≤ ‖W x‖ * ‖E x‖ := inner_le_mul_norm (W x) (E x)
      _ ≤ ‖x‖ * (η * ‖x‖) := mul_le_mul (hc x) (hE x) (norm_nonneg _) (norm_nonneg _)
      _ = η := by rw [h1]; ring
  have hWER : (1 - η) * (dim J : ℝ) ≤ F e (W - E) R := by
    rw [subL]
    have halg : (1 - η) * (dim J : ℝ) = (dim J : ℝ) - (dim J : ℝ) * η := by ring
    linarith only [hWR, hER, halg]
  have hDR : F e D R ≤ 0 := by
    rw [comm]
    have h := cut_bound (S := J) (A := W) (B := D) (a := 0) he (by
      intro x hx _
      have hyx : Y x = 0 := LinearMap.mem_ker.mp (hy hx)
      rw [hdx, LinearMap.smul_apply, LinearMap.sub_apply, hyx, zero_sub,
        real_inner_smul_right, inner_neg_right]
      exact mul_nonpos_of_nonneg_of_nonpos (inv_pos.mpr hlam).le
        (neg_nonpos.mpr (inner_nonneg_of_max he hc hmax x)))
    rwa [mul_zero] at h
  let B := v • R - D
  have hb (x : V) (hx : x ∈ Lᗮ) : B x = 0 := by
    have hrx : R x = 0 := cut_zero W (Submodule.orthogonal_le hjl hx)
    unfold B
    rw [LinearMap.sub_apply, LinearMap.smul_apply, hrx, hdL x hx, smul_zero, sub_zero]
  have hu := ripple hs hrip hd t hl hdL hb
  have hBB : F e B B = v ^ 2 * (dim J : ℝ) - 2 * v * F e D R + F e D D := by
    unfold B
    rw [subL, smL, frobenius_sub_right, frobenius_sub_right, smR, smR,
      comm e R D, hRR]
    ring
  have hw' : path H t D = W - E := by
    rw [hw]
    abel
  rw [hw', hBB] at hu
  have hu' : 2 * (v * (F e (W - E) R - F e D R) + F e D D - F e (W - E) D) ≤
      t.val * (F e D D + δ ^ 2 * (v ^ 2 * (dim J : ℝ) - 2 * v * F e D R + F e D D)) := by
    unfold B at hu
    rw [frobenius_sub_right, frobenius_sub_right, smR, smR] at hu
    rw [mul_sub]
    linarith only [hu]
  have hm : c ≤ (1 - η) * v * (dim J : ℝ) := by
    unfold c v
    have h1 : (1 - η) * ((1 - η) * (δ ^ 2)⁻¹) * (dim J : ℝ) =
        ((1 - η) ^ 2 * (δ ^ 2)⁻¹) * (dim J : ℝ) := by ring
    have h2 : (1 - η) ^ 2 * ((k - r : ℕ) : ℝ) * (δ ^ 2)⁻¹ =
        ((1 - η) ^ 2 * (δ ^ 2)⁻¹) * ((k - r : ℕ) : ℝ) := by ring
    rw [h1, h2]
    exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hj)
      (mul_nonneg (sq_nonneg _) (inv_nonneg.mpr hd0.le))
  obtain ⟨ht, heq, hge⟩ :=
    scalar_noisy hd0 hd1 hv rfl hη1 t.property.2 hc0 hm hWER hDR (nn e D) hg hu'
  refine ⟨ht, ?_, hrigid hge⟩
  have hcoeff : 0 < (1 - η) ^ 2 * (δ ^ 2)⁻¹ :=
    mul_pos (sq_pos_of_pos h1η) (inv_pos.mpr hd0)
  have eqR : (dim J : ℝ) = ((k - r : ℕ) : ℝ) := by
    apply mul_left_cancel₀ hcoeff.ne'
    calc
      (1 - η) ^ 2 * (δ ^ 2)⁻¹ * (dim J : ℝ)
          = (1 - η) * v * (dim J : ℝ) := by unfold v; ring
      _ = c := heq
      _ = (1 - η) ^ 2 * (δ ^ 2)⁻¹ * ((k - r : ℕ) : ℝ) := by unfold c; ring
  exact Nat.cast_inj.mp eqR

/-- Sharp noisy endpoint exclusion at the critical RIP boundary. -/
theorem noisy_endpoint
    (he : ∀ x, ∑ i, ⟪x, e i⟫_ℝ • e i = x)
    (hs : ∀ A B, F e (H A) B = F e (H B) A)
    (hrip : Restricted e H (r + k) δ)
    (hd : 0 < δ) (hd1 : δ ^ 2 < 1)
    (hη1 : η < 1)
    (hk : r < k)
    (hδ : δ ^ 2 * ((1 - η) ^ 2 * ((k - r : ℕ) : ℝ) + (1 + η) ^ 2 * (r : ℝ)) =
      (1 - η) ^ 2 * ((k - r : ℕ) : ℝ))
    (hr : dim (LinearMap.range Y) = r) (hr0 : 0 < r) (hlam : 0 < lam)
    (t : Set.Icc (0 : ℝ) 1) (hw : W = path H t D + E)
    (hc : ∀ x, ‖W x‖ ≤ ‖x‖)
    (hmax : ∀ A : V →ₗ[ℝ] U, (∀ x, ‖A x‖ ≤ ‖x‖) → F e A X ≤ F e W X)
    (hE : ∀ x, ‖E x‖ ≤ η * ‖x‖)
    {S : Submodule ℝ V} (hS : k ≤ dim S) (hi : ∀ x ∈ S, ‖W x‖ = ‖x‖)
    (hX : (LinearMap.ker X)ᗮ ≤ S) (hx : dim (LinearMap.range X) < k)
    (hdx : D = lam⁻¹ • (Y - X)) :
    t.val = 1 ∧ dim S ≤ k ∧ dim (LinearMap.range X) ≤ r := by
  have hη0 : 0 ≤ η := noise_nonneg hr hr0 hE
  have hrow : dim ((LinearMap.ker X)ᗮ) ≤ k := by rw [row_dim]; exact hx.le
  obtain ⟨P, hxP, hPS, hP⟩ := extend hX hrow hS
  let T := (LinearMap.ker Y)ᗮ
  have ht : dim T = r := (row_dim Y).trans hr
  let L := T ⊔ P
  have hl : dim L ≤ r + k := by
    have h := Submodule.finrank_add_le_finrank_add_finrank T P
    rw [ht, hP] at h
    exact h
  have hdL (x : V) (h : x ∈ Lᗮ) : D x = 0 := by
    have hy : Y x = 0 := kills (S := L) le_sup_left h
    have hz : X x = 0 := kills (S := L) (hxP.trans le_sup_right) h
    rw [hdx, LinearMap.smul_apply, LinearMap.sub_apply, hy, hz, sub_self, smul_zero]
  have hj := enough Y P
  rw [hP, hr] at hj
  obtain ⟨h1, _, hker⟩ := noisy_obstruction (L := L) he hs hrip hd hd1 hη0 hη1 hk hδ hr hlam hdx
    t hw hc hmax hE hj inf_le_right (fun x h => hi x (hPS h.1))
    (le_trans inf_le_left le_sup_right) hl hdL
  have hxy : LinearMap.ker Y ≤ LinearMap.ker X := by
    intro x h
    have hu := LinearMap.mem_ker.mp (hker h)
    rw [hdx, LinearMap.smul_apply, LinearMap.sub_apply, LinearMap.mem_ker.mp h, zero_sub,
      smul_neg, neg_eq_zero] at hu
    exact LinearMap.mem_ker.mpr ((smul_eq_zero.mp hu).resolve_left (inv_ne_zero hlam.ne'))
  have hxrank := Submodule.finrank_mono (Submodule.orthogonal_le hxy)
  rw [row_dim, row_dim, hr] at hxrank
  refine ⟨h1, ?_, hxrank⟩
  by_contra hnS
  have hj' := enough Y S
  rw [hr] at hj'
  have hjs : k - r + 1 ≤ dim (S ⊓ LinearMap.ker Y : Submodule ℝ V) := by omega
  have hb : dim (⊥ : Submodule ℝ V) ≤ k - r + 1 := by rw [finrank_bot]; exact Nat.zero_le _
  obtain ⟨J, _, hJ, hdim⟩ := extend bot_le hb hjs
  have hjT : J ≤ S := hJ.trans inf_le_left
  have hl' : dim (T ⊔ J : Submodule ℝ V) ≤ r + k := by
    have h := Submodule.finrank_add_le_finrank_add_finrank T J
    omega
  have hd' (x : V) (h : x ∈ (T ⊔ J : Submodule ℝ V)ᗮ) : D x = 0 :=
    LinearMap.mem_ker.mp (hker (LinearMap.mem_ker.mpr (kills (A := Y) le_sup_left h)))
  have hobs := noisy_obstruction (L := T ⊔ J) he hs hrip hd hd1 hη0 hη1 hk hδ hr hlam hdx
    t hw hc hmax hE (J := J) (by omega) (hJ.trans inf_le_right) (fun x h => hi x (hjT h))
    le_sup_right hl' hd'
  have := hobs.2.1
  omega

/-- Noisy endpoint exclusion under the subcritical-or-boundary RIP inequality
`δ^2 * ((1 - η)^2 * (k - r) + (1 + η)^2 * r) ≤ (1 - η)^2 * (k - r)`. -/
theorem noisy_endpoint_of_le
    (he : ∀ x, ∑ i, ⟪x, e i⟫_ℝ • e i = x)
    (hs : ∀ A B, F e (H A) B = F e (H B) A)
    (hrip : Restricted e H (r + k) δ)
    (hη1 : η < 1) (hk : r < k)
    (hδ : δ ^ 2 * ((1 - η) ^ 2 * ((k - r : ℕ) : ℝ) + (1 + η) ^ 2 * (r : ℝ)) ≤
      (1 - η) ^ 2 * ((k - r : ℕ) : ℝ))
    (hr : dim (LinearMap.range Y) = r) (hr0 : 0 < r) (hlam : 0 < lam)
    (t : Set.Icc (0 : ℝ) 1) (hw : W = path H t D + E)
    (hc : ∀ x, ‖W x‖ ≤ ‖x‖)
    (hmax : ∀ A : V →ₗ[ℝ] U, (∀ x, ‖A x‖ ≤ ‖x‖) → F e A X ≤ F e W X)
    (hE : ∀ x, ‖E x‖ ≤ η * ‖x‖)
    {S : Submodule ℝ V} (hS : k ≤ dim S) (hi : ∀ x ∈ S, ‖W x‖ = ‖x‖)
    (hX : (LinearMap.ker X)ᗮ ≤ S) (hx : dim (LinearMap.range X) < k)
    (hdx : D = lam⁻¹ • (Y - X)) :
    t.val = 1 ∧ dim S ≤ k ∧ dim (LinearMap.range X) ≤ r := by
  have hη0 : 0 ≤ η := noise_nonneg hr hr0 hE
  let num : ℝ := (1 - η) ^ 2 * ((k - r : ℕ) : ℝ)
  let den : ℝ := num + (1 + η) ^ 2 * (r : ℝ)
  have hnum : 0 < num :=
    mul_pos (sq_pos_of_pos (sub_pos.mpr hη1)) (Nat.cast_pos.mpr (Nat.sub_pos_of_lt hk))
  have hr_term : 0 < (1 + η) ^ 2 * (r : ℝ) :=
    mul_pos (sq_pos_of_pos (by linarith only [hη0])) (Nat.cast_pos.mpr hr0)
  have hden : 0 < den := add_pos hnum hr_term
  have hnum_lt : num < den := lt_add_of_pos_right num hr_term
  let d := Real.sqrt (num / den)
  have hd : 0 < d := Real.sqrt_pos.mpr (div_pos hnum hden)
  have hd2 : d ^ 2 = num / den := Real.sq_sqrt (div_pos hnum hden).le
  have hd1 : d ^ 2 < 1 := by
    rw [hd2, div_lt_one hden]
    exact hnum_lt
  have hdk : d ^ 2 * den = num := by rw [hd2, div_mul_cancel₀ _ hden.ne']
  have hle : δ ≤ d := by
    have hsq : δ ^ 2 ≤ d ^ 2 := le_of_mul_le_mul_right (hδ.trans_eq hdk.symm) hden
    exact (le_abs_self _).trans ((sq_le_sq.mp hsq).trans_eq (abs_of_pos hd))
  have hrip' : Restricted e H (r + k) d :=
    fun Z hZ => (hrip Z hZ).trans (mul_le_mul_of_nonneg_right hle (nn e Z))
  exact noisy_endpoint he hs hrip' hd hd1 hη1 hk hdk hr hr0 hlam t hw hc hmax hE hS hi hX hx hdx

private lemma contact_end_noisy
    (he : ∀ x, ∑ i, ⟪x, e i⟫_ℝ • e i = x) (hl : 0 < lam)
    (hs : ∀ A B, F e (H A) B = F e (H B) A)
    (hrip : Restricted e H (r + k) δ)
    (hd : 0 < δ) (hd1 : δ ^ 2 < 1)
    (hη1 : η < 1)
    (hE : ∀ x, ‖E x‖ ≤ η * ‖x‖)
    (hk : r < k)
    (hδ : δ ^ 2 * ((1 - η) ^ 2 * ((k - r : ℕ) : ℝ) + (1 + η) ^ 2 * (r : ℝ)) =
      (1 - η) ^ 2 * ((k - r : ℕ) : ℝ))
    (hr : dim (LinearMap.range Y) = r) (hr0 : 0 < r)
    (hcert : ∀ (t : Set.Icc (0 : ℝ) 1) (X' : V →ₗ[ℝ] U),
      certificate (path H t) lam E Y X' = lam⁻¹ • path H t (Y - X') + E)
    (hsub : ∀ (t : Set.Icc (0 : ℝ) 1) (X' : V →ₗ[ℝ] U),
      (∀ Z, objective e (path H t) lam E Y X' ≤ objective e (path H t) lam E Y Z) →
      ∀ A : V →ₗ[ℝ] U, (∀ x, ‖A x‖ ≤ ‖x‖) →
        F e A X' ≤ F e (certificate (path H t) lam E Y X') X')
    {p : Set.Icc (0 : ℝ) 1 × (V →L[ℝ] U)} (hm : p ∈ graph e H lam E Y)
    (hsat : k ≤ dim (sat e (dual H lam E Y p)))
    (hx : dim (LinearMap.range p.2.toLinearMap) < k) :
    p.1.val = 1 ∧ dim (sat e (dual H lam E Y p)) ≤ k ∧
      dim (LinearMap.range p.2.toLinearMap) ≤ r := by
  let C := dual H lam E Y p
  let D := lam⁻¹ • (Y - p.2.toLinearMap)
  have h := path_optimal_noisy (p := p) (e := e) (H := H) (lam := lam) (E := E) (Y := Y) hm
  have hC : C.toLinearMap = certificate (path H p.1) lam E Y p.2.toLinearMap := by
    unfold C dual
    rw [LinearMap.coe_toContinuousLinearMap]
  have hw : C.toLinearMap = path H p.1 D + E := by
    rw [hC, hcert p.1 p.2.toLinearMap]
    unfold D
    rw [map_smul]
  have hc := (subgradient_of_minimum he hl (symmetric hs p.1) h).1
  rw [← hC] at hc
  have hmax : ∀ A : V →ₗ[ℝ] U, (∀ x, ‖A x‖ ≤ ‖x‖) →
      F e A p.2.toLinearMap ≤ F e C.toLinearMap p.2.toLinearMap := by
    rw [hC]
    exact hsub p.1 p.2.toLinearMap h
  exact noisy_endpoint (X := p.2.toLinearMap) (S := sat e C)
    he hs hrip hd hd1 hη1 hk hδ hr hr0 hl p.1 hw hc hmax hE hsat
    (fun x hx' => (mem_defect (W := C) he hc x).mp hx')
    (supported_noisy he hl (symmetric hs p.1) h hC) hx rfl

private lemma endpoint_choice_noisy
    (he : ∀ x, ∑ i, ⟪x, e i⟫_ℝ • e i = x) (hl : 0 < lam)
    (hs : ∀ A B, F e (H A) B = F e (H B) A)
    (hp : ∀ A, 0 ≤ F e (H A) A)
    (hrip : Restricted e H (r + k) δ)
    (hd : 0 < δ) (hd1 : δ ^ 2 < 1)
    (hη1 : η < 1)
    (hE : ∀ x, ‖E x‖ ≤ η * ‖x‖)
    (hk : r < k)
    (hδ : δ ^ 2 * ((1 - η) ^ 2 * ((k - r : ℕ) : ℝ) + (1 + η) ^ 2 * (r : ℝ)) =
      (1 - η) ^ 2 * ((k - r : ℕ) : ℝ))
    (hr : dim (LinearMap.range Y) = r) (hr0 : 0 < r)
    (hcert : ∀ (t : Set.Icc (0 : ℝ) 1) (X' : V →ₗ[ℝ] U),
      certificate (path H t) lam E Y X' = lam⁻¹ • path H t (Y - X') + E)
    (hsub : ∀ (t : Set.Icc (0 : ℝ) 1) (X' : V →ₗ[ℝ] U),
      (∀ Z, objective e (path H t) lam E Y X' ≤ objective e (path H t) lam E Y Z) →
      ∀ A : V →ₗ[ℝ] U, (∀ x, ‖A x‖ ≤ ‖x‖) →
        F e A X' ≤ F e (certificate (path H t) lam E Y X') X') :
    ∃ p ∈ graph e H lam E Y, p.1.val = 1 ∧
      dim (LinearMap.range p.2.toLinearMap) < k ∧ dim (sat e (dual H lam E Y p)) ≤ k := by
  let C := {p ∈ graph e H lam E Y | k ≤ dim (sat e (dual H lam E Y p))}
  by_cases hc : C.Nonempty
  · have hy : dim (LinearMap.range Y) < k := hr.trans_lt hk
    obtain ⟨p, hm, _, hx, _⟩ :=
      first_contact (H := H) (Y := Y) (E := E) (k := k) he hl hs hp hη1 hE hy hc
    have hu := contact_end_noisy (p := p) he hl hs hrip hd hd1 hη1 hE hk hδ hr hr0
      hcert hsub hm.1 hm.2 hx
    exact ⟨p, hm.1, hu.1, hx, hu.2.1⟩
  let t : Set.Icc (0 : ℝ) 1 := ⟨1, zero_le_one, le_rfl⟩
  obtain ⟨X, hx⟩ := (compact_graph he hl hp hη1 hE Y).2 t
  have hlt : dim (sat e (dual H lam E Y (t, X))) < k := by
    by_contra hn
    exact hc ⟨(t, X), hx, le_of_not_gt hn⟩
  exact ⟨(t, X), hx, rfl, lt_of_le_of_lt (sat_rank_noisy (p := (t, X)) he hl hs hx) hlt, hlt.le⟩

/-- Sharp additive-noise rank exclusion at order `r + k` (equality included),
conditioned on the two `RipContact` bridge properties `hcert` and `hsub`. -/
theorem noisy_rank_bound_of_duality
    (he : ∀ x, ∑ i, ⟪x, e i⟫_ℝ • e i = x) (hl : 0 < lam)
    (hs : ∀ A B, F e (H A) B = F e (H B) A)
    (hp : ∀ A, 0 ≤ F e (H A) A)
    (hrip : Restricted e H (r + k) δ)
    (hη1 : η < 1) (hE : ∀ x, ‖E x‖ ≤ η * ‖x‖)
    (hr : dim (LinearMap.range Y) = r) (hr0 : 0 < r) (hk : r < k)
    (hδ : δ ^ 2 * ((1 - η) ^ 2 * ((k - r : ℕ) : ℝ) + (1 + η) ^ 2 * (r : ℝ)) ≤
      (1 - η) ^ 2 * ((k - r : ℕ) : ℝ))
    (hcert : ∀ (t : Set.Icc (0 : ℝ) 1) (X' : V →ₗ[ℝ] U),
      certificate (path H t) lam E Y X' = lam⁻¹ • path H t (Y - X') + E)
    (hsub : ∀ (t : Set.Icc (0 : ℝ) 1) (X' : V →ₗ[ℝ] U),
      (∀ Z, objective e (path H t) lam E Y X' ≤ objective e (path H t) lam E Y Z) →
      ∀ A : V →ₗ[ℝ] U, (∀ x, ‖A x‖ ≤ ‖x‖) →
        F e A X' ≤ F e (certificate (path H t) lam E Y X') X') :
    ∃ X : V →ₗ[ℝ] U, dim (LinearMap.range X) < k ∧
      (∀ Z, objective e H lam E Y X ≤ objective e H lam E Y Z) ∧
      ∀ Z, (∀ A, objective e H lam E Y Z ≤ objective e H lam E Y A) → Z = X := by
  have hη0 : 0 ≤ η := noise_nonneg hr hr0 hE
  let num : ℝ := (1 - η) ^ 2 * ((k - r : ℕ) : ℝ)
  let den : ℝ := num + (1 + η) ^ 2 * (r : ℝ)
  have hnum : 0 < num :=
    mul_pos (sq_pos_of_pos (sub_pos.mpr hη1)) (Nat.cast_pos.mpr (Nat.sub_pos_of_lt hk))
  have hr_term : 0 < (1 + η) ^ 2 * (r : ℝ) :=
    mul_pos (sq_pos_of_pos (by linarith only [hη0])) (Nat.cast_pos.mpr hr0)
  have hden : 0 < den := add_pos hnum hr_term
  have hnum_lt : num < den := lt_add_of_pos_right num hr_term
  let d := Real.sqrt (num / den)
  have hd : 0 < d := Real.sqrt_pos.mpr (div_pos hnum hden)
  have hd2 : d ^ 2 = num / den := Real.sq_sqrt (div_pos hnum hden).le
  have hd1 : d ^ 2 < 1 := by
    rw [hd2, div_lt_one hden]
    exact hnum_lt
  have hdk : d ^ 2 * den = num := by rw [hd2, div_mul_cancel₀ _ hden.ne']
  have hle : δ ≤ d := by
    have hsq : δ ^ 2 ≤ d ^ 2 := le_of_mul_le_mul_right (hδ.trans_eq hdk.symm) hden
    exact (le_abs_self _).trans ((sq_le_sq.mp hsq).trans_eq (abs_of_pos hd))
  have hrip' : Restricted e H (r + k) d :=
    fun Z hZ => (hrip Z hZ).trans (mul_le_mul_of_nonneg_right hle (nn e Z))
  obtain ⟨p, hm, ht, hx, hsat⟩ :=
    endpoint_choice_noisy he hl hs hp hrip' hd hd1 hη1 hE hk hdk hr hr0 hcert hsub
  have hi : path H p.1 = H := by simp [path, ht]
  have h := path_optimal_noisy (p := p) (H := H) (Y := Y) (E := E) (e := e) (lam := lam) hm
  rw [hi] at h
  have hC : (dual H lam E Y p).toLinearMap = certificate H lam E Y p.2.toLinearMap := by
    unfold dual
    rw [hi, LinearMap.coe_toContinuousLinearMap]
  refine ⟨p.2.toLinearMap, hx, h, ?_⟩
  intro Z hz
  exact uniqueness_noisy he hl hs hp hrip' (by nlinarith only [hd1]) h hC hsat hz

/-- An additive perturbation of norm at most η preserves the strict rank bound
at the stated restricted isometry threshold. The minimizer is unique. -/
theorem noisy_rank_bound
    (he : ∀ x, ∑ i, ⟪x, e i⟫_ℝ • e i = x) (hl : 0 < lam)
    (hs : ∀ A B, F e (H A) B = F e (H B) A)
    (hp : ∀ A, 0 ≤ F e (H A) A)
    (hrip : Restricted e H (r + k) δ)
    (hη1 : η < 1) (hE : ∀ x, ‖E x‖ ≤ η * ‖x‖)
    (hr : dim (LinearMap.range Y) = r) (hr0 : 0 < r) (hk : r < k)
    (hδ : δ ^ 2 * ((1 - η) ^ 2 * ((k - r : ℕ) : ℝ) + (1 + η) ^ 2 * (r : ℝ)) ≤
      (1 - η) ^ 2 * ((k - r : ℕ) : ℝ)) :
    ∃ X : V →ₗ[ℝ] U, dim (LinearMap.range X) < k ∧
      (∀ Z, objective e H lam E Y X ≤ objective e H lam E Y Z) ∧
      ∀ Z, (∀ A, objective e H lam E Y Z ≤ objective e H lam E Y A) → Z = X := by
  refine noisy_rank_bound_of_duality he hl hs hp hrip hη1 hE hr hr0 hk hδ ?_ ?_
  · intro t X'
    rfl
  · intro t X' hmin A hA
    have hsat := (subgradient_of_minimum he hl (symmetric hs t) hmin).2.1
    exact (frobenius_le_nuclear e hA X').trans hsat.le

end RipNoise

end

end Papers.other_matrix_lasso_rank
