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

public import Papers.other_matrix_lasso_rank.RipMeasurements

/-!
# Exact condition number and the first excluded rank

The noise bound acts on the normalized adjoint error. Multiplying the
metric and the penalty scale by the same positive factor preserves this
normalization. A reflection attains both endpoints of the prescribed
Rayleigh interval, even on directions of rank at most k.
-/

namespace Papers.other_matrix_lasso_rank

@[expose] public section

namespace RipFiniteCondition

open RipContact
open scoped InnerProductSpace

variable {V U ι : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [NormedAddCommGroup U] [InnerProductSpace ℝ U] [Fintype ι]
variable {e : ι → V} {H : (V →ₗ[ℝ] U) →ₗ[ℝ] (V →ₗ[ℝ] U)}
  {lam δ η a κ : ℝ} {k r : ℕ}

local notation "F" => RipContact.frobenius
local notation "dim" => Module.finrank ℝ

/-- Symmetry and global lower and upper Rayleigh bounds. -/
def band (e : ι → V) (H : (V →ₗ[ℝ] U) →ₗ[ℝ] (V →ₗ[ℝ] U)) (lo hi : ℝ) : Prop :=
  (∀ A B, F e (H A) B = F e (H B) A) ∧
  ∀ A, lo * F e A A ≤ F e (H A) A ∧ F e (H A) A ≤ hi * F e A A

/-- A nonzero low-rank matrix attains the stated endpoint. -/
def achieves (e : ι → V) (H : (V →ₗ[ℝ] U) →ₗ[ℝ] (V →ₗ[ℝ] U)) (k : ℕ) (b : ℝ) : Prop :=
  ∃ A : V →ₗ[ℝ] U, A ≠ 0 ∧ dim (LinearMap.range A) ≤ k ∧ F e (H A) A = b * F e A A

private lemma smL (e : ι → V) (c : ℝ) (A X : V →ₗ[ℝ] U) :
    F e (c • A) X = c * F e A X := by
  simp only [RipContact.frobenius, LinearMap.smul_apply, real_inner_smul_left, Finset.mul_sum]

private lemma scale_band {c u v : ℝ} (hc : 0 < c) (hb : band e H u v) :
    band e (c • H) (c * u) (c * v) := by
  constructor
  · intro A B
    rw [LinearMap.smul_apply, LinearMap.smul_apply, smL, smL, hb.1 A B]
  · intro A
    rw [LinearMap.smul_apply, smL, mul_assoc, mul_assoc]
    exact ⟨mul_le_mul_of_nonneg_left (hb.2 A).1 hc.le,
      mul_le_mul_of_nonneg_left (hb.2 A).2 hc.le⟩

private lemma scale_achieves {c b : ℝ} (hb : achieves e H k b) :
    achieves e (c • H) k (c * b) := by
  obtain ⟨A, hn, hr, h⟩ := hb
  refine ⟨A, hn, hr, ?_⟩
  rw [LinearMap.smul_apply, smL, h, mul_assoc]

/-- Joint scaling of the loss and the penalty with fixed normalized noise. -/
theorem scale_objective (c : ℝ) (e : ι → V)
    (H : (V →ₗ[ℝ] U) →ₗ[ℝ] (V →ₗ[ℝ] U)) (lam : ℝ) (E Y X : V →ₗ[ℝ] U) :
    objective e (c • H) (c * lam) E Y X = c * objective e H lam E Y X := by
  unfold objective
  rw [LinearMap.smul_apply, smL]
  ring

private lemma parameters (ha : 0 < a) (hκ : 1 ≤ κ) :
    let c := a * (κ + 1) / 2
    let d := (κ - 1) / (κ + 1)
    0 < c ∧ 0 ≤ d ∧ d < 1 ∧ c * (1 - d) = a ∧ c * (1 + d) = κ * a := by
  intro c d
  have hp : 0 < κ + 1 := by linarith
  have hd : (κ + 1) * d = κ - 1 := mul_div_cancel₀ _ hp.ne'
  have hc : 0 < c := div_pos (mul_pos ha hp) (by norm_num)
  refine ⟨hc, div_nonneg (sub_nonneg.mpr hκ) hp.le,
    (div_lt_one hp).mpr (by linarith), ?_, ?_⟩
  · unfold c
    nlinarith only [congrArg (fun z : ℝ => a * z) hd]
  · unfold c
    nlinarith only [congrArg (fun z : ℝ => a * z) hd]

private lemma comm (e : ι → V) (A B : V →ₗ[ℝ] U) : F e A B = F e B A := by
  unfold RipContact.frobenius
  exact Finset.sum_congr rfl fun _ _ => real_inner_comm _ _

/- Local Frobenius structure, using the same frame identity as RipSharpness. -/
@[instance_reducible] private noncomputable def core (he : ∀ x, ∑ i, ⟪x, e i⟫_ℝ • e i = x) :
    InnerProductSpace.Core ℝ (V →ₗ[ℝ] U) where
  inner := F e
  conj_inner_symm A B := comm e B A
  re_inner_nonneg A := Finset.sum_nonneg fun _ _ => real_inner_self_nonneg
  add_left A B Z := by
    simp only [RipContact.frobenius, LinearMap.add_apply, inner_add_left, Finset.sum_add_distrib]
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

/-- A two-dimensional block contains a nonzero vector fixed by any
Householder reflection. Hence the upper Rayleigh bound is attained there. -/
theorem upper_attained {P Q : V} (hP : 0 < ‖P‖ ^ 2) (hQ : 0 < ‖Q‖ ^ 2)
    (hPQ : ⟪P, Q⟫_ℝ = 0) (n : V) (δ : ℝ) :
    ∃ B ∈ Submodule.span ℝ ({P, Q} : Set V), B ≠ 0 ∧
      ⟪B, RipWitness.metric δ n B⟫_ℝ = (1 + δ) * ‖B‖ ^ 2 := by
  let L := Submodule.span ℝ ({P, Q} : Set V)
  have hp : P ∈ L := Submodule.subset_span (by simp)
  have hq : Q ∈ L := Submodule.subset_span (by simp)
  have ht : ∃ B ∈ L, B ≠ 0 ∧ ⟪n, B⟫_ℝ = 0 := by
    by_cases hz : ⟪n, P⟫_ℝ = 0
    · exact ⟨P, hp, fun h => by simp [h] at hP, hz⟩
    let B := ⟪n, P⟫_ℝ • Q - ⟪n, Q⟫_ℝ • P
    have hB : ⟪B, Q⟫_ℝ = ⟪n, P⟫_ℝ * ‖Q‖ ^ 2 := by
      unfold B
      rw [inner_sub_left, real_inner_smul_left, real_inner_smul_left, hPQ,
        real_inner_self_eq_norm_sq, mul_zero, sub_zero]
    refine ⟨B, L.sub_mem (L.smul_mem _ hq) (L.smul_mem _ hp), ?_, ?_⟩
    · intro heq
      have hh := mul_ne_zero hz hQ.ne'
      rw [heq, inner_zero_left] at hB
      exact hh hB.symm
    · unfold B
      rw [inner_sub_right, real_inner_smul_right, real_inner_smul_right, mul_comm, sub_self]
  obtain ⟨B, hB, hne, horth⟩ := ht
  have hfix : RipWitness.householder n B = B :=
    Submodule.reflection_mem_subspace_eq_self
      (Submodule.mem_orthogonal_singleton_iff_inner_right.mpr horth)
  refine ⟨B,hB,hne,?_⟩
  change ⟪B, B + δ • RipWitness.householder n B⟫_ℝ = _
  rw [hfix, inner_add_right, real_inner_smul_right, real_inner_self_eq_norm_sq]
  ring

variable [FiniteDimensional ℝ V] [FiniteDimensional ℝ U]

private theorem normalized_jump
    (he : ∀ x, ∑ i, ⟪x, e i⟫_ℝ • e i = x) (hl : 0 < lam)
    (hr : 0 < r) (hk : r < k) (hV : k ≤ dim V) (hU : k ≤ dim U)
    (hη : 0 ≤ η) (hη1 : η < 1) (hδ : 0 ≤ δ) (hδ1 : δ < 1)
    (hth : (1 - η) ^ 2 * ((k - r : ℕ) : ℝ) <
      δ ^ 2 * ((1 - η) ^ 2 * ((k - r : ℕ) : ℝ) + (1 + η) ^ 2 * (r : ℝ))) :
    ∃ (H : (V →ₗ[ℝ] U) →ₗ[ℝ] (V →ₗ[ℝ] U)) (E Y X : V →ₗ[ℝ] U),
      band e H (1 - δ) (1 + δ) ∧ achieves e H k (1 - δ) ∧ achieves e H k (1 + δ) ∧
      (∀ x, ‖E x‖ ≤ η * ‖x‖) ∧ (∃ x, ‖x‖ = 1 ∧ ‖E x‖ = η) ∧
      dim (LinearMap.range Y) = r ∧ dim (LinearMap.range X) = k ∧
      ∀ Z, Z ≠ X → objective e H lam E Y X < objective e H lam E Y Z := by
  obtain ⟨P, Q, hP, hQ, hPQ, hspan, hμ, hrank, hE, hunit, hc, _, hmax⟩ :=
    RipBlocks.exists_blocks he hr hk hV hU hη hl
  let core' : InnerProductSpace.Core ℝ (V →ₗ[ℝ] U) := core he
  let : NormedAddCommGroup (V →ₗ[ℝ] U) := core'.toNormedAddCommGroup
  let : InnerProductSpace ℝ (V →ₗ[ℝ] U) := InnerProductSpace.ofCore
    (inferInstance : PreInnerProductSpace.Core ℝ (V →ₗ[ℝ] U))
  have hnorm (A : V →ₗ[ℝ] U) : ‖A‖ ^ 2 = F e A A :=
    (real_inner_self_eq_norm_sq A).symm
  have hden : ((r : ℝ) * (1 + η) ^ 2 + ((k - r : ℕ) : ℝ) * (1 - η) ^ 2) =
      (1 - η) ^ 2 * ((k - r : ℕ) : ℝ) + (1 + η) ^ 2 * (r : ℝ) := by ring
  have hnum := mul_comm ((k - r : ℕ) : ℝ) ((1 - η) ^ 2)
  have hp : 0 < (r : ℝ) := Nat.cast_pos.mpr hr
  have hq : 0 < ((k - r : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.sub_pos_of_lt hk)
  obtain ⟨s, hs, hs0, _, hn, hspan', _, _, _, _, _, hstat, hlo⟩ :=
    RipWitness.matching_instance (P := P) (Q := Q) ((hnorm P).trans hP) ((hnorm Q).trans hQ)
      hPQ hp hq hη hη1 hδ hδ1 (by rw [hden, hnum]; exact hth.le) lam
  have hsne : s ≠ 0 := by
    rw [hden, hnum] at hs0
    exact fun h => hth.ne (hs0.mp h)
  let w := ((r : ℝ) * (1 + η) ^ 2 + ((k - r : ℕ) : ℝ) * (1 - η) ^ 2) / ((r : ℝ) * (1 + η))
  have ha := add_pos_of_pos_of_nonneg one_pos hη
  have hw : 0 < w := div_pos (add_pos (mul_pos hp (sq_pos_of_pos ha))
    (mul_pos hq (sq_pos_of_pos (sub_pos.mpr hη1)))) (mul_pos hp ha)
  let D := w • P - s • Q
  let n := D - δ⁻¹ • ((1 + η) • P + (1 - η) • Q - D)
  let H := RipWitness.metric δ n
  have hsym (A B : V →ₗ[ℝ] U) : F e (H A) B = F e (H B) A := by
    rw [comm e (H B) A]
    exact RipWitness.metric_symmetric δ n A B
  have hpos (A : V →ₗ[ℝ] U) (hne : A ≠ 0) : 0 < F e (H A) A := by
    rw [comm]
    exact RipWitness.metric_positive hδ hδ1 n hne
  obtain ⟨B, hb, hbne, hhi⟩ := upper_attained (P := P) (Q := Q)
    (by rw [hnorm, hP]; exact hp) (by rw [hnorm, hQ]; exact hq) hPQ n δ
  refine ⟨H, (-η) • P + η • Q, (lam * (1 + w)) • P, lam • (P + s • Q),
    ⟨hsym, ?_⟩, ⟨n, hn, hspan n hspan', ?_⟩, ⟨B, hbne, hspan B hb, ?_⟩, hE, hunit,
    hμ _ (mul_pos hl (add_pos one_pos hw)), hrank s hsne,
    RipFrobWitness.strict_of_stationary hl hsym hpos hc (hmax s hs) hstat⟩
  · intro A
    rw [comm e (H A) A, ← hnorm]
    exact RipWitness.global_bounds hδ n A
  · rw [comm e (H n) n, ← hnorm]
    exact hlo
  · rw [comm e (H B) B, ← hnorm]
    exact hhi

/-- The excluded rank bound holds for every metric with the given
global Rayleigh interval. At equality the conclusion remains strict. -/
theorem rank_bound_of_band
    (he : ∀ x, ∑ i, ⟪x, e i⟫_ℝ • e i = x) (hl : 0 < lam)
    (hr : 0 < r) (hk : r < k) (ha : 0 < a) (hκ : 1 ≤ κ)
    (hb : band e H a (κ * a)) {E Y : V →ₗ[ℝ] U}
    (hη1 : η < 1) (hE : ∀ x, ‖E x‖ ≤ η * ‖x‖) (hY : dim (LinearMap.range Y) = r)
    (hth : ((κ - 1) / (κ + 1)) ^ 2 *
        ((1 - η) ^ 2 * ((k - r : ℕ) : ℝ) + (1 + η) ^ 2 * (r : ℝ)) ≤
      (1 - η) ^ 2 * ((k - r : ℕ) : ℝ)) :
    ∃ X : V →ₗ[ℝ] U, dim (LinearMap.range X) < k ∧
      (∀ Z, objective e H lam E Y X ≤ objective e H lam E Y Z) ∧
      ∀ Z, (∀ A, objective e H lam E Y Z ≤ objective e H lam E Y A) → Z = X := by
  let c := a * (κ + 1) / 2
  let d := (κ - 1) / (κ + 1)
  obtain ⟨hc, _, hd, hlo, hhi⟩ := parameters ha hκ
  have ht := scale_band (inv_pos.mpr hc) hb
  have hup : c⁻¹ * (κ * a) = 1 + d := by
    calc
      c⁻¹ * (κ * a) = c⁻¹ * (c * (1 + d)) := congrArg (fun z : ℝ => c⁻¹ * z) hhi.symm
      _ = _ := by rw [← mul_assoc, inv_mul_cancel₀ hc.ne', one_mul]
  have hdown : c⁻¹ * a = 1 - d := by
    calc
      c⁻¹ * a = c⁻¹ * (c * (1 - d)) := congrArg (fun z : ℝ => c⁻¹ * z) hlo.symm
      _ = _ := by rw [← mul_assoc, inv_mul_cancel₀ hc.ne', one_mul]
  rw [hdown, hup] at ht
  have hp (A : V →ₗ[ℝ] U) : 0 ≤ F e ((c⁻¹ • H) A) A :=
    (mul_nonneg (sub_nonneg.mpr hd.le) (show 0 ≤ F e A A from
       Finset.sum_nonneg fun _ _ => real_inner_self_nonneg)).trans (ht.2 A).1
  have hrip : RipPathBound.Restricted e (c⁻¹ • H) (r + k) d := by
    intro A _
    obtain ⟨h₁,h₂⟩ := ht.2 A
    rw [abs_le]
    constructor <;> linarith only [h₁,h₂]
  obtain ⟨X,hx,hm,hu⟩ := RipNoise.noisy_rank_bound he (mul_pos (inv_pos.mpr hc) hl)
    ht.1 hp hrip hη1 hE hY hr hk hth
  refine ⟨X,hx,?_,?_⟩
  · intro Z
    have h := hm Z
    rw [scale_objective, scale_objective] at h
    exact le_of_mul_le_mul_left h (inv_pos.mpr hc)
  · intro Z hZ
    apply hu Z
    intro A
    rw [scale_objective, scale_objective]
    exact mul_le_mul_of_nonneg_left (hZ A) (inv_nonneg.mpr hc.le)

/-- Exact rank-jump criterion at prescribed scale and condition number.
Both endpoints are attained on matrices of rank at most k. -/
theorem condition_jump_iff
    (he : ∀ x, ∑ i, ⟪x, e i⟫_ℝ • e i = x) (hl : 0 < lam)
    (hr : 0 < r) (hk : r < k) (hV : k ≤ dim V) (hU : k ≤ dim U)
    (hη : 0 ≤ η) (hη1 : η < 1) (ha : 0 < a) (hκ : 1 ≤ κ) :
    (∃ (H : (V →ₗ[ℝ] U) →ₗ[ℝ] (V →ₗ[ℝ] U)) (E Y X : V →ₗ[ℝ] U),
      band e H a (κ * a) ∧ achieves e H k a ∧ achieves e H k (κ * a) ∧
      (∀ x, ‖E x‖ ≤ η * ‖x‖) ∧ (∃ x, ‖x‖ = 1 ∧ ‖E x‖ = η) ∧
      dim (LinearMap.range Y) = r ∧ dim (LinearMap.range X) = k ∧
      ∀ Z, Z ≠ X → objective e H lam E Y X < objective e H lam E Y Z) ↔
      (1 - η) ^ 2 * ((k - r : ℕ) : ℝ) < ((κ - 1) / (κ + 1)) ^ 2 *
        ((1 - η) ^ 2 * ((k - r : ℕ) : ℝ) + (1 + η) ^ 2 * (r : ℝ)) := by
  constructor
  · rintro ⟨H, E, Y, X, hb, _, _, hE, _, hY, hX, hmin⟩
    by_contra! h
    obtain ⟨Z,hz,hm,_⟩ := rank_bound_of_band he hl hr hk ha hκ hb hη1 hE hY h
    have hne : Z ≠ X := by
      intro heq
      rw [heq,hX] at hz
      exact lt_irrefl _ hz
    exact (hmin Z hne).not_ge (hm X)
  · intro h
    let c := a * (κ + 1) / 2
    obtain ⟨hc,hδ,hδ1,hlo,hhi⟩ := parameters ha hκ
    obtain ⟨H,E,Y,X,hb,hlow,hhigh,hE,hunit,hY,hX,hmin⟩ :=
      normalized_jump he (div_pos hl hc) hr hk hV hU hη hη1 hδ hδ1 h
    have hb' := scale_band hc hb
    have hl' := scale_achieves (c := c) hlow
    have hh' := scale_achieves (c := c) hhigh
    rw [hlo, hhi] at hb'
    change c * (1 - (κ - 1) / (κ + 1)) = a at hlo
    change c * (1 + (κ - 1) / (κ + 1)) = κ * a at hhi
    rw [hlo] at hl'
    rw [hhi] at hh'
    refine ⟨c • H,E,Y,X,hb',hl',hh',hE,hunit,hY,hX,?_⟩
    intro Z hZ
    have hm := mul_lt_mul_of_pos_left (hmin Z hZ) hc
    rw [← scale_objective, ← scale_objective, mul_div_cancel₀ _ hc.ne'] at hm
    exact hm

/-- In particular, without noise a jump occurs exactly when
k minus r is less than k times the square of the normalized spread. -/
theorem noiseless_condition_jump_iff
    (he : ∀ x, ∑ i, ⟪x, e i⟫_ℝ • e i = x) (hl : 0 < lam)
    (hr : 0 < r) (hk : r < k) (hV : k ≤ dim V) (hU : k ≤ dim U)
    (ha : 0 < a) (hκ : 1 ≤ κ) :
    (∃ (H : (V →ₗ[ℝ] U) →ₗ[ℝ] (V →ₗ[ℝ] U)) (Y X : V →ₗ[ℝ] U),
      band e H a (κ * a) ∧ achieves e H k a ∧ achieves e H k (κ * a) ∧
      dim (LinearMap.range Y) = r ∧ dim (LinearMap.range X) = k ∧
      ∀ Z, Z ≠ X → objective e H lam 0 Y X < objective e H lam 0 Y Z) ↔
      ((k - r : ℕ) : ℝ) < ((κ - 1) / (κ + 1)) ^ 2 * (k : ℝ) := by
  have hrewrite : (1 - (0 : ℝ)) ^ 2 * ((k - r : ℕ) : ℝ) + (1 + (0 : ℝ)) ^ 2 * (r : ℝ) = k := by
    simp [Nat.cast_sub hk.le]
  constructor
  · rintro ⟨H,Y,X,hb,_,_,hY,hX,hmin⟩
    by_contra! h
    have hE (x : V) : ‖(0 : V →ₗ[ℝ] U) x‖ ≤ (0 : ℝ) * ‖x‖ := by simp
    have hth : ((κ - 1) / (κ + 1)) ^ 2 * ((1 - (0 : ℝ)) ^ 2 * ((k - r : ℕ) : ℝ) +
        (1 + (0 : ℝ)) ^ 2 * (r : ℝ)) ≤ (1 - (0 : ℝ)) ^ 2 * ((k - r : ℕ) : ℝ) := by
      rw [hrewrite]
      simpa only [sub_zero, one_pow, one_mul] using h
    obtain ⟨Z,hz,hm,_⟩ := rank_bound_of_band he hl hr hk ha hκ hb zero_lt_one hE hY hth
    have hne : Z ≠ X := by
      intro heq
      rw [heq,hX] at hz
      exact lt_irrefl _ hz
    exact (hmin Z hne).not_ge (hm X)
  · intro h
    have hi := condition_jump_iff he hl hr hk hV hU (le_refl (0 : ℝ)) zero_lt_one ha hκ
    rw [hrewrite] at hi
    obtain ⟨H,E,Y,X,hb,hlo,hhi,hE,_,hY,hX,hmin⟩ :=
      hi.mpr (by simpa only [sub_zero, one_pow, one_mul] using h)
    have hzero : E = 0 := by
      apply LinearMap.ext
      intro x
      have h := hE x
      rw [zero_mul] at h
      exact norm_le_zero_iff.mp h
    rw [hzero] at hmin
    exact ⟨H,Y,X,hb,hlo,hhi,hY,hX,hmin⟩

end RipFiniteCondition

end

end Papers.other_matrix_lasso_rank
