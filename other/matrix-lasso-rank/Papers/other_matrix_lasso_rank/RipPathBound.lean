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

public import Papers.other_matrix_lasso_rank.RipContinuation
public import Mathlib.Analysis.Real.Sqrt

/-!
# Noiseless rank control at order r+k

At contact, project the certificate onto the target row space. A completed
square controls the longitudinal term, including its equality case. Two
quadratic RIP tests against the saturated directions in the target kernel
give the sharp obstruction. No assumption on the full operator norm is used.
-/

namespace Papers.other_matrix_lasso_rank

@[expose] public section

namespace RipPathBound

open RipContact RipContinuation
open scoped InnerProductSpace

variable {V U ι : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [NormedAddCommGroup U] [InnerProductSpace ℝ U] [Fintype ι]
variable {e : ι → V} {H : (V →ₗ[ℝ] U) →ₗ[ℝ] (V →ₗ[ℝ] U)}
  {X Y W D A B : V →ₗ[ℝ] U} {lam δ : ℝ} {r k : ℕ}

local notation "F" => RipContact.frobenius
local notation "dim" => Module.finrank ℝ

/-- The order bounds the rank of tests only. -/
def Restricted (e : ι → V) (H : (V →ₗ[ℝ] U) →ₗ[ℝ] (V →ₗ[ℝ] U)) (m : ℕ) (δ : ℝ) : Prop :=
  ∀ Z : V →ₗ[ℝ] U, dim (LinearMap.range Z) ≤ m → |F e (H Z) Z - F e Z Z| ≤ δ * F e Z Z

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

private lemma subL (e : ι → V) (A B X : V →ₗ[ℝ] U) :
    F e (A - B) X = F e A X - F e B X := by
  simp only [RipContact.frobenius, LinearMap.sub_apply, inner_sub_left, Finset.sum_sub_distrib]

private lemma smL (e : ι → V) (c : ℝ) (A X : V →ₗ[ℝ] U) :
    F e (c • A) X = c * F e A X := by
  simp only [RipContact.frobenius, LinearMap.smul_apply, real_inner_smul_left, Finset.mul_sum]

private lemma smR (e : ι → V) (c : ℝ) (A X : V →ₗ[ℝ] U) :
    F e X (c • A) = c * F e X A := by
  simp only [RipContact.frobenius, LinearMap.smul_apply, real_inner_smul_right, Finset.mul_sum]

private lemma row_dim [FiniteDimensional ℝ V] (A : V →ₗ[ℝ] U) :
    dim ((LinearMap.ker A)ᗮ) = dim (LinearMap.range A) := by
  have h := LinearMap.finrank_range_add_finrank_ker A
  have h' := Submodule.finrank_add_finrank_orthogonal (LinearMap.ker A)
  omega

variable [FiniteDimensional ℝ V]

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

/-- Evaluation of a right compression in the supplied Parseval frame. -/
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
  have hn : F e (cut A S) (-B) = - F e (cut A S) B := by
    simp only [RipContact.frobenius, LinearMap.neg_apply, inner_neg_right, Finset.sum_neg_distrib]
  linarith only [hu, hl, hn]

omit [FiniteDimensional ℝ V] in
private lemma quad (e : ι → V) (D B : V →ₗ[ℝ] U) (c : ℝ) :
    F e (D - c • B) (D - c • B) = F e D D - 2 * c * F e D B + c ^ 2 * F e B B := by
  rw [subL, smL, frobenius_sub_right, frobenius_sub_right, smR, smR, comm e B D]
  ring

omit [FiniteDimensional ℝ V] in
private lemma quadH (hs : ∀ A B, F e (H A) B = F e (H B) A)
    (D B : V →ₗ[ℝ] U) (c : ℝ) :
    F e (H (D - c • B)) (D - c • B) =
      F e (H D) D - 2 * c * F e (H D) B + c ^ 2 * F e (H B) B := by
  rw [map_sub, map_smul, subL, smL, frobenius_sub_right, frobenius_sub_right,
    smR, smR, hs B D]
  ring

/-- Only the two indicated quadratic tests are needed for the mixed estimate. -/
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

private lemma scalar {d v t m x q g a k : ℝ} (hd : d * v = 1) (ha : a = 1 - d)
    (hv : 1 < v) (ht : t ≤ 1) (hk : 0 < k) (hm : k ≤ v * m) (hx : x ≤ 0)
    (hq : 0 ≤ q) (hg : 2 * g ≤ a * q + k)
    (h : 2 * (v * (m - x) + q - g) ≤ t * (q + d * (v ^ 2 * m - 2 * v * x + q))) :
    t = 1 ∧ v * m = k ∧ 2 * g = a * q + k := by
  have hdv : 0 < d * v := by rw [hd]; exact one_pos
  have hd0 : 0 < d := pos_of_mul_pos_left hdv (by linarith only [hv])
  have he : q + d * (v ^ 2 * m - 2 * v * x + q) = q + d * q + v * m - 2 * x := by
    calc
      _ = q + d * q + (d * v) * (v * m - 2 * x) := by ring
      _ = _ := by rw [hd]; ring
  rw [he] at h
  have hp : 0 < q + d * q + v * m - 2 * x := by
    linarith only [hq, mul_nonneg hd0.le hq, hk, hm, hx]
  have hn := mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hv.le) hx
  have hu := mul_le_of_le_one_left hp.le ht
  have heq : t = 1 := by
    by_contra hne
    have hl := mul_lt_of_lt_one_left hp (lt_of_le_of_ne ht hne)
    rw [ha] at hg
    linarith only [hl, h, hg, hm, hn]
  rw [ha] at hg ⊢
  exact ⟨heq, by linarith only [h, hu, hg, hn, hm], by linarith only [h, hu, hg, hn, hm]⟩

private lemma longitudinal (he : ∀ x, ∑ i, ⟪x, e i⟫_ℝ • e i = x)
    (hc : ∀ x, ‖W x‖ ≤ ‖x‖)
    (hn : ∀ x, Y x = 0 → ⟪W x, D x⟫_ℝ ≤ 0)
    {a : ℝ} (ha : 0 < a) (har : a * k = (dim (LinearMap.range Y) : ℝ)) :
    2 * F e W D ≤ a * F e D D + k ∧
    (2 * F e W D = a * F e D D + k → LinearMap.ker Y ≤ LinearMap.ker D) := by
  let K := LinearMap.ker Y
  let A := cut W Kᗮ
  have ha2 : F e A A ≤ a * k := by
    have hu := cut_bound (S := Kᗮ) (A := W) (B := A) (a := 1) he (by
      intro x hx h1
      unfold A
      rw [cut_self W hx, real_inner_self_eq_norm_sq]
      simpa only [h1, one_pow] using pow_le_pow_left₀ (norm_nonneg _) (hc x) 2)
    rw [mul_one, show dim (Kᗮ) = dim (LinearMap.range Y) from row_dim Y] at hu
    rw [har]
    exact hu
  have hAD : F e W D ≤ F e A D := by
    have hcut : A = W - cut W K := by
      apply LinearMap.ext
      intro x
      change W ((Kᗮ).starProjection x) = W x - W (K.starProjection x)
      rw [Submodule.starProjection_orthogonal_val, map_sub]
    have hu := cut_bound (S := K) (A := W) (B := D) (a := 0) he
      (fun x hx _ => hn x (LinearMap.mem_ker.mp hx))
    rw [hcut, subL]
    rw [mul_zero] at hu
    linarith only [hu]
  have heq : F e (A - a • D) (A - a • D) ≤
      a * (a * F e D D + k - 2 * F e W D) := by
    rw [quad]
    linarith only [ha2, mul_le_mul_of_nonneg_left hAD ha.le]
  constructor
  · have hh := nonneg_of_mul_nonneg_right ((nn e _).trans heq) ha
    exact sub_nonneg.mp hh
  intro hh
  rw [hh, sub_self, mul_zero] at heq
  have hz := sub_eq_zero.mp (null he heq)
  intro x hx
  have hm : x ∈ Kᗮᗮ := K.le_orthogonal_orthogonal hx
  have hu : A x = 0 := cut_zero W hm
  rw [hz, LinearMap.smul_apply] at hu
  exact LinearMap.mem_ker.mpr ((smul_eq_zero.mp hu).resolve_left ha.ne')

private lemma obstruction
    (he : ∀ x, ∑ i, ⟪x, e i⟫_ℝ • e i = x)
    (hs : ∀ A B, F e (H A) B = F e (H B) A)
    (hrip : Restricted e H (r + k) δ)
    (hd : 0 < δ) (hd1 : δ ^ 2 < 1)
    (hk : r < k) (hδ : δ ^ 2 * k = ((k - r : ℕ) : ℝ))
    (hr : dim (LinearMap.range Y) = r)
    (t : Set.Icc (0 : ℝ) 1) (hw : W = path H t D)
    (hc : ∀ x, ‖W x‖ ≤ ‖x‖)
    (hn : ∀ x, Y x = 0 → ⟪W x, D x⟫_ℝ ≤ 0)
    {J L : Submodule ℝ V} (hj : k - r ≤ dim J)
    (hy : J ≤ LinearMap.ker Y) (hi : ∀ x ∈ J, ‖W x‖ = ‖x‖)
    (hjl : J ≤ L) (hl : dim L ≤ r + k)
    (hdL : ∀ x ∈ Lᗮ, D x = 0) :
    t.val = 1 ∧ dim J = k - r ∧ LinearMap.ker Y ≤ LinearMap.ker D := by
  let v := (δ ^ 2)⁻¹
  have hd0 := sq_pos_of_pos hd
  have hv : 1 < v := (one_lt_inv₀ hd0).mpr hd1
  have hv0 : δ ^ 2 * v = 1 := mul_inv_cancel₀ hd0.ne'
  have hk0 : (0 : ℝ) < k := Nat.cast_pos.mpr (Nat.zero_lt_of_lt hk)
  have ha : (1 - δ ^ 2) * k = (dim (LinearMap.range Y) : ℝ) := by
    rw [hr, sub_mul, one_mul, hδ, Nat.cast_sub hk.le]
    ring
  obtain ⟨hg, hrigid⟩ := longitudinal he hc hn (sub_pos.mpr hd1) ha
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
  have hDR : F e D R ≤ 0 := by
    rw [comm]
    have h := cut_bound (S := J) (A := W) (B := D) (a := 0) he
      (fun x hx _ => hn x (LinearMap.mem_ker.mp (hy hx)))
    rwa [mul_zero] at h
  let B := v • R - D
  have hb (x : V) (hx : x ∈ Lᗮ) : B x = 0 := by
    have hrx : R x = 0 := cut_zero W (Submodule.orthogonal_le hjl hx)
    unfold B
    rw [LinearMap.sub_apply, LinearMap.smul_apply, hrx, hdL x hx, smul_zero, sub_zero]
  have hu := ripple hs hrip hd t hl hdL hb
  have hBB : F e B B = v ^ 2 * dim J - 2 * v * F e D R + F e D D := by
    unfold B
    rw [subL, smL, frobenius_sub_right, frobenius_sub_right, smR, smR,
      comm e R D, hRR]
    ring
  rw [← hw, hBB] at hu
  have hu' : 2 * (v * ((dim J : ℝ) - F e D R) + F e D D - F e W D) ≤
      t.val * (F e D D + δ ^ 2 * (v ^ 2 * dim J - 2 * v * F e D R + F e D D)) := by
    unfold B at hu
    rw [frobenius_sub_right, frobenius_sub_right, smR, smR, hWR] at hu
    linarith only [hu]
  have hm : (k : ℝ) ≤ v * dim J := by
    apply le_of_mul_le_mul_left _ hd0
    rw [← mul_assoc, hv0, one_mul, hδ]
    exact Nat.cast_le.mpr hj
  obtain ⟨ht, heq, hge⟩ := scalar hv0 rfl hv t.property.2 hk0 hm hDR (nn e D) hg hu'
  refine ⟨ht, ?_, hrigid hge⟩
  have eqR : (dim J : ℝ) = ((k - r : ℕ) : ℝ) := by
    rw [← hδ, ← heq, ← mul_assoc, hv0, one_mul]
  exact Nat.cast_inj.mp eqR

private lemma enough (Y : V →ₗ[ℝ] U) (S : Submodule ℝ V) :
    dim S - dim (LinearMap.range Y) ≤ dim (S ⊓ LinearMap.ker Y : Submodule ℝ V) := by
  have h₁ := Submodule.finrank_sup_add_finrank_inf_eq S (LinearMap.ker Y)
  have h₂ := Submodule.finrank_le (S ⊔ LinearMap.ker Y : Submodule ℝ V)
  have h₃ := LinearMap.finrank_range_add_finrank_ker Y
  omega

private lemma endpoint
    (he : ∀ x, ∑ i, ⟪x, e i⟫_ℝ • e i = x)
    (hs : ∀ A B, F e (H A) B = F e (H B) A)
    (hrip : Restricted e H (r + k) δ)
    (hd : 0 < δ) (hd1 : δ ^ 2 < 1)
    (hk : r < k) (hδ : δ ^ 2 * k = ((k - r : ℕ) : ℝ))
    (hr : dim (LinearMap.range Y) = r) (hr0 : 0 < r) (hlam : 0 < lam)
    (t : Set.Icc (0 : ℝ) 1) (hw : W = path H t D)
    (hc : ∀ x, ‖W x‖ ≤ ‖x‖)
    (hn : ∀ x, Y x = 0 → ⟪W x, D x⟫_ℝ ≤ 0)
    {S : Submodule ℝ V} (hS : k ≤ dim S) (hi : ∀ x ∈ S, ‖W x‖ = ‖x‖)
    (hX : (LinearMap.ker X)ᗮ ≤ S) (hx : dim (LinearMap.range X) < k)
    (hdx : D = lam⁻¹ • (Y - X)) :
    t.val = 1 ∧ dim S ≤ k ∧ dim (LinearMap.range X) ≤ r := by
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
  obtain ⟨h1, _, hker⟩ := obstruction (L := L) he hs hrip hd hd1 hk hδ hr t hw hc hn
    hj inf_le_right (fun x h => hi x (hPS h.1)) (le_trans inf_le_left le_sup_right) hl hdL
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
  have hobs := obstruction (L := T ⊔ J) he hs hrip hd hd1 hk hδ hr t hw hc hn
    (J := J) (by omega) (hJ.trans inf_le_right) (fun x h => hi x (hjT h))
    le_sup_right hl' hd'
  have := hobs.2.1
  omega

/-- The subspace on which a contractive certificate preserves lengths. -/
private noncomputable def sat (e : ι → V) (W : V →L[ℝ] U) : Submodule ℝ V :=
  LinearMap.ker (defect e W).toLinearMap

omit [FiniteDimensional ℝ V] in
private lemma path_optimal
    {p : Set.Icc (0 : ℝ) 1 × (V →L[ℝ] U)} (hm : p ∈ graph e H lam 0 Y) :
    ∀ Z, objective e (path H p.1) lam 0 Y p.2.toLinearMap ≤ objective e (path H p.1) lam 0 Y Z :=
  hm

private lemma supported (he : ∀ x, ∑ i, ⟪x, e i⟫_ℝ • e i = x) (hl : 0 < lam)
    (hs : ∀ A B, F e (H A) B = F e (H B) A)
    (hm : ∀ Z, objective e H lam 0 Y X ≤ objective e H lam 0 Y Z)
    {C : V →L[ℝ] U} (hC : C.toLinearMap = certificate H lam 0 Y X) :
    (LinearMap.ker X)ᗮ ≤ sat e C := by
  have hc := (subgradient_of_minimum he hl hs hm).1
  have hi := (support_of_minimum he hl hs hm).1
  rw [← hC] at hc hi
  intro x hx
  exact (mem_defect (W := C) he hc x).mpr (hi x hx)

private lemma sat_rank (he : ∀ x, ∑ i, ⟪x, e i⟫_ℝ • e i = x) (hl : 0 < lam)
    (hs : ∀ A B, F e (H A) B = F e (H B) A)
    {p : Set.Icc (0 : ℝ) 1 × (V →L[ℝ] U)} (hm : p ∈ graph e H lam 0 Y) :
    dim (LinearMap.range p.2.toLinearMap) ≤ dim (sat e (dual H lam 0 Y p)) := by
  have h := path_optimal (p := p) (e := e) (H := H) (lam := lam) (Y := Y) hm
  rw [← row_dim]
  exact Submodule.finrank_mono (supported he hl (symmetric hs p.1) h
    (C := dual H lam 0 Y p) (by unfold dual; rw [LinearMap.coe_toContinuousLinearMap]))

private lemma contact_end
    (he : ∀ x, ∑ i, ⟪x, e i⟫_ℝ • e i = x) (hl : 0 < lam)
    (hs : ∀ A B, F e (H A) B = F e (H B) A)
    (hrip : Restricted e H (r + k) δ)
    (hd : 0 < δ) (hd1 : δ ^ 2 < 1)
    (hk : r < k) (hδ : δ ^ 2 * k = ((k - r : ℕ) : ℝ))
    (hr : dim (LinearMap.range Y) = r) (hr0 : 0 < r)
    {p : Set.Icc (0 : ℝ) 1 × (V →L[ℝ] U)} (hm : p ∈ graph e H lam 0 Y)
    (hsat : k ≤ dim (sat e (dual H lam 0 Y p)))
    (hx : dim (LinearMap.range p.2.toLinearMap) < k) :
    p.1.val = 1 ∧ dim (sat e (dual H lam 0 Y p)) ≤ k ∧
      dim (LinearMap.range p.2.toLinearMap) ≤ r := by
  let C := dual H lam 0 Y p
  let D := lam⁻¹ • (Y - p.2.toLinearMap)
  have h := path_optimal (p := p) (e := e) (H := H) (lam := lam) (Y := Y) hm
  have hC : C.toLinearMap = certificate (path H p.1) lam 0 Y p.2.toLinearMap := by
    unfold C dual
    rw [LinearMap.coe_toContinuousLinearMap]
  have hw : C.toLinearMap = path H p.1 D := by
    rw [hC, certificate, add_zero]
    unfold D
    rw [map_smul]
  have hc := (subgradient_of_minimum he hl (symmetric hs p.1) h).1
  have hp := (support_of_minimum he hl (symmetric hs p.1) h).2
  rw [← hC] at hc hp
  have hn (x : V) (hy : Y x = 0) : ⟪C.toLinearMap x, D x⟫_ℝ ≤ 0 := by
    unfold D
    rw [LinearMap.smul_apply, LinearMap.sub_apply, hy, zero_sub, real_inner_smul_right,
      inner_neg_right]
    exact mul_nonpos_of_nonneg_of_nonpos (inv_pos.mpr hl).le (neg_nonpos.mpr (hp x).1)
  exact endpoint (X := p.2.toLinearMap) (S := sat e C) he hs hrip hd hd1
    hk hδ hr hr0 hl p.1 hw hc hn hsat
    (fun x hx' => (mem_defect (W := C) he hc x).mp hx')
    (supported he hl (symmetric hs p.1) h hC) hx rfl

private lemma uniqueness (he : ∀ x, ∑ i, ⟪x, e i⟫_ℝ • e i = x) (hl : 0 < lam)
    (hs : ∀ A B, F e (H A) B = F e (H B) A)
    (hp : ∀ A, 0 ≤ F e (H A) A)
    (hrip : Restricted e H (r + k) δ) (hd : δ < 1)
    (hm : ∀ Z, objective e H lam 0 Y X ≤ objective e H lam 0 Y Z)
    {C : V →L[ℝ] U} (hC : C.toLinearMap = certificate H lam 0 Y X)
    (hc : dim (sat e C) ≤ k)
    {Z : V →ₗ[ℝ] U} (hz : ∀ A, objective e H lam 0 Y Z ≤ objective e H lam 0 Y A) :
    Z = X := by
  obtain ⟨h0, hu⟩ := common_certificate he hl hs hp hm hz
  have hx := supported he hl hs hm hC
  have hz' := supported he hl hs hz (C := C) (hC.trans hu)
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

private lemma endpoint_choice
    (he : ∀ x, ∑ i, ⟪x, e i⟫_ℝ • e i = x) (hl : 0 < lam)
    (hs : ∀ A B, F e (H A) B = F e (H B) A)
    (hp : ∀ A, 0 ≤ F e (H A) A)
    (hrip : Restricted e H (r + k) δ)
    (hd : 0 < δ) (hd1 : δ ^ 2 < 1)
    (hk : r < k) (hδ : δ ^ 2 * k = ((k - r : ℕ) : ℝ))
    (hr : dim (LinearMap.range Y) = r) (hr0 : 0 < r) :
    ∃ p ∈ graph e H lam 0 Y, p.1.val = 1 ∧
      dim (LinearMap.range p.2.toLinearMap) < k ∧ dim (sat e (dual H lam 0 Y p)) ≤ k := by
  have hE : ∀ x, ‖(0 : V →ₗ[ℝ] U) x‖ ≤ (0 : ℝ) * ‖x‖ := by simp
  let C := {p ∈ graph e H lam 0 Y | k ≤ dim (sat e (dual H lam 0 Y p))}
  by_cases hc : C.Nonempty
  · have hy : dim (LinearMap.range Y) < k := hr.trans_lt hk
    obtain ⟨p, hm, _, hx, _⟩ :=
      first_contact (H := H) (Y := Y) (E := 0) (k := k) he hl hs hp zero_lt_one hE hy hc
    have hu := contact_end (p := p) he hl hs hrip hd hd1 hk hδ hr hr0 hm.1 hm.2 hx
    exact ⟨p, hm.1, hu.1, hx, hu.2.1⟩
  let t : Set.Icc (0 : ℝ) 1 := ⟨1, zero_le_one, le_rfl⟩
  obtain ⟨X, hx⟩ := (compact_graph he hl hp zero_lt_one hE Y).2 t
  have hlt : dim (sat e (dual H lam 0 Y (t,X))) < k := by
    by_contra hn
    exact hc ⟨(t,X), hx, le_of_not_gt hn⟩
  exact ⟨(t,X), hx, rfl, lt_of_le_of_lt (sat_rank (p := (t,X)) he hl hs hx) hlt, hlt.le⟩

/-- Sharp rank exclusion for every noiseless rectangular problem with a
positive penalty and RIP at order r+k. Equality is included. -/
theorem noiseless_rank_bound
    (he : ∀ x, ∑ i, ⟪x, e i⟫_ℝ • e i = x) (hl : 0 < lam)
    (hs : ∀ A B, F e (H A) B = F e (H B) A)
    (hp : ∀ A, 0 ≤ F e (H A) A)
    (hrip : Restricted e H (r + k) δ)
    (hr : dim (LinearMap.range Y) = r) (hr0 : 0 < r) (hk : r < k)
    (hδ : δ ^ 2 * k ≤ ((k - r : ℕ) : ℝ)) :
    ∃ X : V →ₗ[ℝ] U, dim (LinearMap.range X) < k ∧
      (∀ Z, objective e H lam 0 Y X ≤ objective e H lam 0 Y Z) ∧
      ∀ Z, (∀ A, objective e H lam 0 Y Z ≤ objective e H lam 0 Y A) → Z = X := by
  have hk0 : (0 : ℝ) < k := Nat.cast_pos.mpr (Nat.zero_lt_of_lt hk)
  have hj : (0 : ℝ) < ((k - r : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.sub_pos_of_lt hk)
  let d := Real.sqrt (((k - r : ℕ) : ℝ) / k)
  have hd : 0 < d := Real.sqrt_pos.mpr (div_pos hj hk0)
  have hd2 : d ^ 2 = ((k - r : ℕ) : ℝ) / k := Real.sq_sqrt (div_pos hj hk0).le
  have hd1 : d ^ 2 < 1 := by
    rw [hd2, div_lt_one hk0]
    exact Nat.cast_lt.mpr (by omega)
  have hdk : d ^ 2 * k = ((k - r : ℕ) : ℝ) := by rw [hd2, div_mul_cancel₀ _ hk0.ne']
  have hle : δ ≤ d := by
    have hsq : δ ^ 2 ≤ d ^ 2 := le_of_mul_le_mul_right (hδ.trans_eq hdk.symm) hk0
    exact (le_abs_self _).trans ((sq_le_sq.mp hsq).trans_eq (abs_of_pos hd))
  have hrip' : Restricted e H (r + k) d :=
    fun Z hZ => (hrip Z hZ).trans (mul_le_mul_of_nonneg_right hle (nn e Z))
  obtain ⟨p, hm, ht, hx, hsat⟩ := endpoint_choice he hl hs hp hrip' hd hd1 hk hdk hr hr0
  have hi : path H p.1 = H := by simp [path, ht]
  have h := path_optimal (p := p) (H := H) (Y := Y) (e := e) (lam := lam) hm
  rw [hi] at h
  have hC : (dual H lam 0 Y p).toLinearMap = certificate H lam 0 Y p.2.toLinearMap := by
    unfold dual
    rw [hi, LinearMap.coe_toContinuousLinearMap]
  refine ⟨p.2.toLinearMap, hx, h, ?_⟩
  intro Z hz
  exact uniqueness he hl hs hp hrip' (by nlinarith only [hd1]) h hC hsat hz

end RipPathBound

end

end Papers.other_matrix_lasso_rank
