module

/-
Copyright (c) 2026 Jonas Hertner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jonas Hertner
-/

public import Papers.hqc_dfr_lean.HoeffdingEhrenfest

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Perm
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# BlockSlicing: Disjoint Block Slicing & Exact Bridge from `CodeGeometry` to `psiBound`

Formalizes the canonical stride-128 disjoint block slicing (`rmBlockEquiv`, `hqcBlkCoord`,
`hqcBlkSlice`) and the exact uniform-sphere conditional bridge from `CodeGeometry`
(`fBlkVecWorst`, `fBlkVecHalf`) to `psiBlockExp` and `psiBound`.
-/

@[expose] public section

namespace Papers.hqc_dfr_lean

open scoped BigOperators

/-! ### Part 1: Disjoint Block Slicing & Exact Bridge from `CodeGeometry` to `psiBound` -/

/-- Explicit computable little-endian binary enumeration `RM7Domain ≃ Fin 128` matching
NIST Round-4 HQC's `RM(1, 7)` coordinate ordering `x ↦ ∑ i : Fin 7, (x i).val * 2 ^ i`. -/
def rm7DomainEquiv : RM7Domain ≃ Fin 128 where
  toFun x := ⟨∑ i : Fin 7, (x i).val * 2 ^ i.1, by
    have h0 := ZMod.val_lt (x 0)
    have h1 := ZMod.val_lt (x 1)
    have h2 := ZMod.val_lt (x 2)
    have h3 := ZMod.val_lt (x 3)
    have h4 := ZMod.val_lt (x 4)
    have h5 := ZMod.val_lt (x 5)
    have h6 := ZMod.val_lt (x 6)
    simp only [Fin.sum_univ_succ, Fin.val_zero, Fin.val_succ, Finset.univ_eq_empty,
      Finset.sum_empty, add_zero]
    change (x 0).val * 2 ^ 0 + ((x 1).val * 2 ^ 1 + ((x 2).val * 2 ^ 2 +
      ((x 3).val * 2 ^ 3 + ((x 4).val * 2 ^ 4 + ((x 5).val * 2 ^ 5 + (x 6).val * 2 ^ 6))))) < 128
    omega⟩
  invFun k := fun i => (((k.1 / 2 ^ i.1) % 2 : ℕ) : ZMod 2)
  left_inv x := by
    funext i
    have h0 := ZMod.val_lt (x 0)
    have h1 := ZMod.val_lt (x 1)
    have h2 := ZMod.val_lt (x 2)
    have h3 := ZMod.val_lt (x 3)
    have h4 := ZMod.val_lt (x 4)
    have h5 := ZMod.val_lt (x 5)
    have h6 := ZMod.val_lt (x 6)
    have hsum : (∑ j : Fin 7, (x j).val * 2 ^ j.1) =
        (x 0).val * 1 + (x 1).val * 2 + (x 2).val * 4 + (x 3).val * 8 +
        (x 4).val * 16 + (x 5).val * 32 + (x 6).val * 64 := by
      simp only [Fin.sum_univ_succ, Fin.val_zero, Fin.val_succ, Finset.univ_eq_empty,
        Finset.sum_empty, add_zero]
      change (x 0).val * 2 ^ 0 + ((x 1).val * 2 ^ 1 + ((x 2).val * 2 ^ 2 +
        ((x 3).val * 2 ^ 3 + ((x 4).val * 2 ^ 4 + ((x 5).val * 2 ^ 5 + (x 6).val * 2 ^ 6))))) = _
      omega
    dsimp only
    rw [hsum]
    fin_cases i <;> dsimp only [Fin.val_zero, Fin.val_one, Fin.val_two] <;>
      first
      | (rw [show (_ / _ % 2) = (x 0).val by omega]; exact ZMod.natCast_zmod_val (x 0))
      | (rw [show (_ / _ % 2) = (x 1).val by omega]; exact ZMod.natCast_zmod_val (x 1))
      | (rw [show (_ / _ % 2) = (x 2).val by omega]; exact ZMod.natCast_zmod_val (x 2))
      | (rw [show (_ / _ % 2) = (x 3).val by omega]; exact ZMod.natCast_zmod_val (x 3))
      | (rw [show (_ / _ % 2) = (x 4).val by omega]; exact ZMod.natCast_zmod_val (x 4))
      | (rw [show (_ / _ % 2) = (x 5).val by omega]; exact ZMod.natCast_zmod_val (x 5))
      | (rw [show (_ / _ % 2) = (x 6).val by omega]; exact ZMod.natCast_zmod_val (x 6))
  right_inv k := by
    apply Fin.ext
    have hk := k.2
    have hbit : ∀ j : ℕ, ((((k.1 / 2 ^ j) % 2 : ℕ) : ZMod 2)).val = (k.1 / 2 ^ j) % 2 := fun j => by
      rw [ZMod.val_natCast, Nat.mod_eq_of_lt (Nat.mod_lt _ (by decide))]
    dsimp only
    simp only [Fin.sum_univ_succ, Fin.val_zero, Fin.val_succ, Finset.univ_eq_empty,
      Finset.sum_empty, add_zero, hbit]
    omega

/-- Explicit computable NIST Round-4 HQC stride-128 enumeration `Fin m × RM7Domain ≃ Fin (128 * m)`:
repetition `r` of `RM(1, 7)` point `x` sits at offset `128 * r + rm7DomainEquiv x`. -/
def rmBlockEquiv (m : ℕ) : Fin m × RM7Domain ≃ Fin (128 * m) where
  toFun p := ⟨128 * p.1.1 + (rm7DomainEquiv p.2).1, by
    have hr : p.1.1 + 1 ≤ m := p.1.2
    have hx : (rm7DomainEquiv p.2).1 < 128 := (rm7DomainEquiv p.2).2
    have hmul : 128 * (p.1.1 + 1) ≤ 128 * m := Nat.mul_le_mul_left 128 hr
    omega⟩
  invFun q := (⟨q.1 / 128, by
    have hq : q.1 < 128 * m := q.2
    exact Nat.div_lt_of_lt_mul hq⟩,
    rm7DomainEquiv.symm ⟨q.1 % 128, Nat.mod_lt q.1 (by decide)⟩)
  left_inv p := by
    have hx : (rm7DomainEquiv p.2).1 < 128 := (rm7DomainEquiv p.2).2
    refine Prod.ext (Fin.ext (by dsimp only; omega)) ?_
    dsimp only
    have hmod : (⟨(128 * p.1.1 + (rm7DomainEquiv p.2).1) % 128,
        Nat.mod_lt _ (by decide)⟩ : Fin 128) = rm7DomainEquiv p.2 :=
      Fin.ext (by dsimp only; omega)
    rw [hmod, Equiv.symm_apply_apply]
  right_inv q := by
    apply Fin.ext
    dsimp only
    rw [Equiv.apply_symm_apply]
    dsimp only
    omega

/-- Explicit computable NIST Round-4 HQC disjoint block coordinate embedding
`(j, (r, x)) ↦ j * (128 * m) + 128 * r + rm7DomainEquiv x` into `Fin n`. -/
def hqcBlkCoord {n n1 m : ℕ} (h : n1 * (128 * m) ≤ n)
    (j : Fin n1) (p : Fin m × RM7Domain) : Fin n :=
  ⟨j.1 * (128 * m) + (rmBlockEquiv m p).1, by
    have hp : (rmBlockEquiv m p).1 < 128 * m := (rmBlockEquiv m p).2
    have h1 : j.1 * (128 * m) + (rmBlockEquiv m p).1 < (j.1 + 1) * (128 * m) := by
      rw [Nat.add_mul, Nat.one_mul]; omega
    have h2 : (j.1 + 1) * (128 * m) ≤ n1 * (128 * m) :=
      Nat.mul_le_mul_right _ j.2
    omega⟩

/-- Explicit NIST Round-4 HQC stride-128 duplication identity: consecutive repetitions `r` and
`r + 1` of the same `RM(1, 7)` point `x` in block `j` are separated by exact stride `128`. -/
theorem hqcBlkCoord_stride128 {n n1 m : ℕ} (h : n1 * (128 * m) ≤ n)
    (j : Fin n1) (r : Fin m) (hr : r.1 + 1 < m) (x : RM7Domain) :
    (hqcBlkCoord h j (⟨r.1 + 1, hr⟩, x)).1 = (hqcBlkCoord h j (r, x)).1 + 128 := by
  simp only [hqcBlkCoord, rmBlockEquiv, Equiv.coe_fn_mk]
  omega

lemma hqcBlkCoord_inj {n n1 m : ℕ} (h : n1 * (128 * m) ≤ n) :
    Function.Injective (fun x : Fin n1 × (Fin m × RM7Domain) => hqcBlkCoord h x.1 x.2) := by
  rintro ⟨j₁, p₁⟩ ⟨j₂, p₂⟩ heq
  have hv : j₁.1 * (128 * m) + (rmBlockEquiv m p₁).1 =
      j₂.1 * (128 * m) + (rmBlockEquiv m p₂).1 := congrArg Fin.val heq
  have hp1 : (rmBlockEquiv m p₁).1 < 128 * m := (rmBlockEquiv m p₁).2
  have hp2 : (rmBlockEquiv m p₂).1 < 128 * m := (rmBlockEquiv m p₂).2
  have hm_pos : 0 < 128 * m := by omega
  have hj : j₁.1 = j₂.1 := by
    have hq1 := Nat.div_eq_of_lt_le
      (by omega : j₁.1 * (128 * m) ≤ j₁.1 * (128 * m) + (rmBlockEquiv m p₁).1)
      (by rw [Nat.add_mul, Nat.one_mul]; omega)
    have hq2 := Nat.div_eq_of_lt_le
      (by omega : j₂.1 * (128 * m) ≤ j₂.1 * (128 * m) + (rmBlockEquiv m p₂).1)
      (by rw [Nat.add_mul, Nat.one_mul]; omega)
    rw [hv] at hq1; exact hq1.symm.trans hq2
  have hp : (rmBlockEquiv m p₁).1 = (rmBlockEquiv m p₂).1 := by rw [hj] at hv; omega
  exact Prod.ext (Fin.ext hj) ((rmBlockEquiv m).injective (Fin.ext hp))

/-- Extract the `j`-th disjoint `RM(1, 7)^m` block from an ambient length-`n` vector. -/
def hqcBlkSlice {n n1 m : ℕ} (h : n1 * (128 * m) ≤ n)
    (j : Fin n1) (v : Vec n) : RMBlockVec m :=
  fun p => v (hqcBlkCoord h j p)

/-- Unified per-block codeword union bound on a block vector `z` with tie weight `τ ∈ {1, 1/2}`. -/
noncomputable def fBlkVecParam (m : ℕ) (τ : ℝ) (z : RMBlockVec m) : ℝ :=
  Min.min 1 (∑ msg ∈ rmWeight64Msgs,
    ((if 32 * m < restrictedWeight z (rmCodeword m msg) then (1 : ℝ) else 0) +
      (if restrictedWeight z (rmCodeword m msg) = 32 * m then τ else 0)))

lemma fBlkVecWorst_eq_param1 (m : ℕ) (z : RMBlockVec m) :
    fBlkVecWorst m z = fBlkVecParam m 1 z := by
  unfold fBlkVecWorst fBlkVecParam
  congr 1
  refine Finset.sum_congr rfl fun msg _ => ?_
  by_cases h1 : 32 * m < restrictedWeight z (rmCodeword m msg)
  · have h2 : 32 * m ≤ restrictedWeight z (rmCodeword m msg) := h1.le
    have h3 : restrictedWeight z (rmCodeword m msg) ≠ 32 * m := by omega
    simp [h1, h2, h3]
  · by_cases h3 : restrictedWeight z (rmCodeword m msg) = 32 * m
    · simp [h3]
    · have h2 : ¬ 32 * m ≤ restrictedWeight z (rmCodeword m msg) := by omega
      simp [h1, h2, h3]

lemma fBlkVecHalf_eq_paramHalf (m : ℕ) (z : RMBlockVec m) :
    fBlkVecHalf m z = fBlkVecParam m (1 / 2) z := rfl

/-- Exact single-block weight failure function `f_blk^(τ)(b)` for block weight `b`. -/
noncomputable def fBlk (m : ℕ) (τ : ℝ) (b : ℕ) : ℝ :=
  Min.min 1 (254 * hypExp (128 * m) (64 * m) b
    (fun j => (if 32 * m < j then (1 : ℝ) else 0) + (if j = 32 * m then τ else 0)))

lemma fBlk_nonneg {m : ℕ} {τ : ℝ} (hτ : 0 ≤ τ) (b : ℕ) : 0 ≤ fBlk m τ b := by
  unfold fBlk hypExp
  refine le_min zero_le_one (mul_nonneg (by norm_num) (div_nonneg (Finset.sum_nonneg fun j _ => ?_)
    (Nat.cast_nonneg _)))
  refine mul_nonneg (Nat.cast_nonneg _) ?_
  dsimp only
  split_ifs <;> linarith

lemma fBlk_le_one (m : ℕ) (τ : ℝ) (b : ℕ) : fBlk m τ b ≤ 1 := min_le_left 1 _

/-- Split `Vec n` into `t` disjoint blocks of length `128 * m` and the remaining
`n - t * 128 * m` bits. -/
noncomputable def splitBlocksEquiv {n m t : ℕ} (ht : t * (128 * m) ≤ n) :
    Vec n ≃ (Fin t → RMBlockVec m) × Vec (n - t * (128 * m)) :=
  { toFun := fun v =>
      (fun r => hqcBlkSlice ht r v,
       fun i => v ⟨t * (128 * m) + i.1, by have := i.2; omega⟩)
    invFun := fun p idx =>
      if hlt : idx.1 < t * (128 * m) then
        have hm_pos : 0 < 128 * m := by
          by_contra hc; have h0 : 128 * m = 0 := by omega
          rw [h0, Nat.mul_zero] at hlt; omega
        let r : Fin t := ⟨idx.1 / (128 * m), (Nat.div_lt_iff_lt_mul hm_pos).mpr hlt⟩
        let q : Fin (128 * m) := ⟨idx.1 % (128 * m), Nat.mod_lt _ hm_pos⟩
        p.1 r ((rmBlockEquiv m).symm q)
      else
        p.2 ⟨idx.1 - t * (128 * m), by have := idx.2; omega⟩
    left_inv := fun v => by
      funext idx
      dsimp only
      split_ifs with hlt
      · change v (hqcBlkCoord ht ⟨idx.1 / (128 * m), _⟩
            ((rmBlockEquiv m).symm ⟨idx.1 % (128 * m), _⟩)) = v idx
        congr 1
        apply Fin.ext
        change (idx.1 / (128 * m)) * (128 * m) +
          (rmBlockEquiv m ((rmBlockEquiv m).symm ⟨idx.1 % (128 * m), _⟩)).1 = idx.1
        rw [Equiv.apply_symm_apply]
        simpa [Nat.mul_comm] using Nat.div_add_mod idx.1 (128 * m)
      · congr 1; apply Fin.ext; dsimp only; omega
    right_inv := fun ⟨blks, rest⟩ => by
      ext r p
      · change (if hlt : r.1 * (128 * m) + (rmBlockEquiv m p).1 < t * (128 * m) then _ else _) =
          blks r p
        have hp : (rmBlockEquiv m p).1 < 128 * m := (rmBlockEquiv m p).2
        have hlt : r.1 * (128 * m) + (rmBlockEquiv m p).1 < t * (128 * m) := by
          have h1 : r.1 * (128 * m) + (rmBlockEquiv m p).1 < (r.1 + 1) * (128 * m) := by
            rw [Nat.add_mul, Nat.one_mul]; omega
          have h2 : (r.1 + 1) * (128 * m) ≤ t * (128 * m) := Nat.mul_le_mul_right _ r.2
          omega
        dsimp only [hqcBlkCoord]
        simp only [hlt, ↓reduceDIte]
        have hm_pos : 0 < 128 * m := by omega
        have hdiv : (r.1 * (128 * m) + (rmBlockEquiv m p).1) / (128 * m) = r.1 := by
          rw [Nat.add_comm, Nat.add_mul_div_right _ _ hm_pos, Nat.div_eq_of_lt hp, zero_add]
        have hmod : (r.1 * (128 * m) + (rmBlockEquiv m p).1) % (128 * m) =
            (rmBlockEquiv m p).1 := by
          rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hp]
        congr 1
        · exact Fin.ext hdiv
        · have hq_eq : (⟨(r.1 * (128 * m) + (rmBlockEquiv m p).1) % (128 * m),
              Nat.mod_lt _ hm_pos⟩ : Fin (128 * m)) =
              rmBlockEquiv m p := Fin.ext hmod
          rw [hq_eq, Equiv.symm_apply_apply]
      · change (if hlt : t * (128 * m) + r.1 < t * (128 * m) then _ else _) = rest r
        have hnot : ¬ t * (128 * m) + r.1 < t * (128 * m) := by omega
        simp only [hnot, ↓reduceDIte]
        congr 1; apply Fin.ext; dsimp only; omega }

lemma hammingWeight_splitBlocks {n m t : ℕ} (ht : t * (128 * m) ≤ n) (v : Vec n) :
    hammingWeight v =
      (∑ r : Fin t, hammingWeight ((splitBlocksEquiv ht v).1 r)) +
        hammingWeight (splitBlocksEquiv ht v).2 := by
  let eIdx : (Fin t × (Fin m × RM7Domain)) ⊕ Fin (n - t * (128 * m)) ≃ Fin n :=
    { toFun := fun x => match x with
        | Sum.inl (r, p) => hqcBlkCoord ht r p
        | Sum.inr i => ⟨t * (128 * m) + i.1, by have := i.2; omega⟩
      invFun := fun idx =>
        if hlt : idx.1 < t * (128 * m) then
          have hm_pos : 0 < 128 * m := by
            by_contra hc; have h0 : 128 * m = 0 := by omega
            rw [h0, Nat.mul_zero] at hlt; omega
          Sum.inl (⟨idx.1 / (128 * m), (Nat.div_lt_iff_lt_mul hm_pos).mpr hlt⟩,
            (rmBlockEquiv m).symm ⟨idx.1 % (128 * m), Nat.mod_lt _ hm_pos⟩)
        else
          Sum.inr ⟨idx.1 - t * (128 * m), by have := idx.2; omega⟩
      left_inv := fun x => by
        cases x with
        | inl rp =>
          rcases rp with ⟨r, p⟩
          have hp : (rmBlockEquiv m p).1 < 128 * m := (rmBlockEquiv m p).2
          have hlt : r.1 * (128 * m) + (rmBlockEquiv m p).1 < t * (128 * m) := by
            have h1 : r.1 * (128 * m) + (rmBlockEquiv m p).1 < (r.1 + 1) * (128 * m) := by
              rw [Nat.add_mul, Nat.one_mul]; omega
            have h2 : (r.1 + 1) * (128 * m) ≤ t * (128 * m) := Nat.mul_le_mul_right _ r.2
            omega
          dsimp only [hqcBlkCoord]
          simp only [hlt, ↓reduceDIte]
          have hm_pos : 0 < 128 * m := by omega
          have hdiv : (r.1 * (128 * m) + (rmBlockEquiv m p).1) / (128 * m) = r.1 := by
            rw [Nat.add_comm, Nat.add_mul_div_right _ _ hm_pos, Nat.div_eq_of_lt hp, zero_add]
          have hmod : (r.1 * (128 * m) + (rmBlockEquiv m p).1) % (128 * m) =
            (rmBlockEquiv m p).1 := by
            rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hp]
          congr 1; apply Prod.ext (Fin.ext hdiv)
          have hq : (⟨(r.1 * (128 * m) + (rmBlockEquiv m p).1) % (128 * m),
              Nat.mod_lt _ hm_pos⟩ : Fin (128 * m)) =
              rmBlockEquiv m p := Fin.ext hmod
          rw [hq, Equiv.symm_apply_apply]
        | inr i =>
          dsimp only
          have hnot : ¬ t * (128 * m) + i.1 < t * (128 * m) := by omega
          simp only [hnot, ↓reduceDIte]; congr 1; apply Fin.ext; dsimp only; omega
      right_inv := fun idx => by
        dsimp only; split_ifs with hlt
        · apply Fin.ext
          change (idx.1 / (128 * m)) * (128 * m) +
            (rmBlockEquiv m ((rmBlockEquiv m).symm ⟨idx.1 % (128 * m), _⟩)).1 = idx.1
          rw [Equiv.apply_symm_apply]
          simpa [Nat.mul_comm] using Nat.div_add_mod idx.1 (128 * m)
        · apply Fin.ext; dsimp only; omega }
  unfold hammingWeight
  simp only [Finset.card_filter]
  rw [← Equiv.sum_comp eIdx (fun idx : Fin n => if v idx ≠ 0 then 1 else 0)]
  rw [Fintype.sum_sum_type, Fintype.sum_prod_type]
  rfl

/-- Canonical `t`-block product expectation `E_{Unif(S_T)}[prod_{r=1}^t fBlk(wt(V|_{B_r}))]`. -/
noncomputable def psiBlockExp (n m t : ℕ) (ht : t * (128 * m) ≤ n) (τ : ℝ) (T : ℕ) : ℝ :=
  unifSphereExp n T (fun v => ∏ r : Fin t, fBlk m τ (hammingWeight (hqcBlkSlice ht r v)))

/-- Exact per-weight DFR upper bound `Psi_τ(T) = min(1, C(n1, t) * psiBlockExp ...)`. -/
noncomputable def psiBound (n n1 m t : ℕ) (ht : t * (128 * m) ≤ n) (τ : ℝ) (T : ℕ) : ℝ :=
  Min.min 1 ((Nat.choose n1 t : ℝ) * psiBlockExp n m t ht τ T)

lemma psiBound_nonneg {n n1 m t : ℕ} {ht : t * (128 * m) ≤ n} {τ : ℝ} (hτ : 0 ≤ τ) (T : ℕ) :
    0 ≤ psiBound n n1 m t ht τ T := by
  unfold psiBound psiBlockExp
  exact le_min zero_le_one (mul_nonneg (Nat.cast_nonneg _)
    (unifSphereExp_nonneg fun v => Finset.prod_nonneg fun r _ => fBlk_nonneg hτ _))

lemma psiBound_le_one {n n1 m t : ℕ} {ht : t * (128 * m) ≤ n} (τ : ℝ) (T : ℕ) :
    psiBound n n1 m t ht τ T ≤ 1 := min_le_left 1 _

/-- Single-block uniform-sphere bound: averaging `fBlkVecParam m τ` over `weightSphere (128*m) b`
is bounded above by `fBlk m τ b`. -/
lemma sum_rmBlock_fBlkVecParam_le {m b : ℕ} {τ : ℝ} (hb : b ≤ 128 * m) :
    (∑ z ∈ (Finset.univ : Finset (RMBlockVec m)).filter (fun z => hammingWeight z = b),
      fBlkVecParam m τ z) ≤
      (Nat.choose (128 * m) b : ℝ) * fBlk m τ b := by
  let eBlock : RMBlockVec m ≃ Vec (128 * m) :=
    Equiv.arrowCongr (rmBlockEquiv m) (Equiv.refl (ZMod 2))
  have hwt_e : ∀ z : RMBlockVec m, hammingWeight (eBlock z) = hammingWeight z := by
    intro z
    unfold hammingWeight
    refine Finset.card_bij (fun i _ => (rmBlockEquiv m).symm i) ?_ ?_ ?_
    · intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
      exact hi
    · intro i₁ _ i₂ _ h; exact (rmBlockEquiv m).symm.injective h
    · intro p hp
      refine ⟨rmBlockEquiv m p, ?_, (rmBlockEquiv m).symm_apply_apply p⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
      simpa [eBlock] using hp
  have hrest_e : ∀ (z c : RMBlockVec m),
      restrictedWeight (eBlock z) (eBlock c) = restrictedWeight z c := by
    intro z c
    unfold restrictedWeight
    refine Finset.card_bij (fun i _ => (rmBlockEquiv m).symm i) ?_ ?_ ?_
    · intro i hi; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢; exact hi
    · intro i₁ _ i₂ _ h; exact (rmBlockEquiv m).symm.injective h
    · intro p hp
      refine ⟨rmBlockEquiv m p, ?_, (rmBlockEquiv m).symm_apply_apply p⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
      simpa [eBlock] using hp
  have hcard : ((Finset.univ : Finset (RMBlockVec m)).filter (fun z => hammingWeight z = b)).card =
      Nat.choose (128 * m) b := by
    rw [← weightSphere_card (128 * m) b]
    refine Finset.card_bij (fun z _ => eBlock z) ?_ ?_ ?_
    · intro z hz
      rw [weightSphere, Finset.mem_filter]
      exact ⟨Finset.mem_univ _, (hwt_e z).trans (Finset.mem_filter.mp hz).2⟩
    · intro z₁ _ z₂ _ h; exact eBlock.injective h
    · intro v hv
      refine ⟨eBlock.symm v, ?_, eBlock.apply_symm_apply v⟩
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      have h1 := hwt_e (eBlock.symm v)
      rw [eBlock.apply_symm_apply] at h1
      exact h1.symm.trans (Finset.mem_filter.mp hv).2
  have hpos : (0 : ℝ) < (Nat.choose (128 * m) b : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hb)
  rw [← div_le_iff₀' hpos]
  unfold fBlk
  refine le_min ?_ ?_
  · rw [div_le_one hpos]
    calc
      (∑ z ∈ Finset.univ.filter (fun z : RMBlockVec m => hammingWeight z = b), fBlkVecParam m τ z)
          ≤ ∑ _z ∈ Finset.univ.filter (fun z : RMBlockVec m => hammingWeight z = b), (1 : ℝ) :=
            Finset.sum_le_sum fun _ _ => min_le_left 1 _
      _ = (Nat.choose (128 * m) b : ℝ) := by rw [Finset.sum_const, hcard, nsmul_eq_mul, mul_one]
  · have hle_sum :
        (∑ z ∈ Finset.univ.filter (fun z : RMBlockVec m => hammingWeight z = b),
          fBlkVecParam m τ z) ≤
          ∑ msg ∈ rmWeight64Msgs,
            ∑ z ∈ Finset.univ.filter (fun z : RMBlockVec m => hammingWeight z = b),
              ((if 32 * m < restrictedWeight z (rmCodeword m msg) then (1 : ℝ) else 0) +
                (if restrictedWeight z (rmCodeword m msg) = 32 * m then τ else 0)) := by
      rw [Finset.sum_comm]
      exact Finset.sum_le_sum fun z _ => min_le_right 1 _
    have hmsg_eq : ∀ msg ∈ rmWeight64Msgs,
        (∑ z ∈ Finset.univ.filter (fun z : RMBlockVec m => hammingWeight z = b),
          ((if 32 * m < restrictedWeight z (rmCodeword m msg) then (1 : ℝ) else 0) +
            (if restrictedWeight z (rmCodeword m msg) = 32 * m then τ else 0))) /
          (Nat.choose (128 * m) b : ℝ) =
        hypExp (128 * m) (64 * m) b
          (fun j => (if 32 * m < j then (1 : ℝ) else 0) + (if j = 32 * m then τ else 0)) := by
      intro msg hmsg
      set cV : Vec (128 * m) := eBlock (rmCodeword m msg)
      have hcV : hammingWeight cV = 64 * m :=
        (hwt_e (rmCodeword m msg)).trans (hammingWeight_rmCodeword_nonzero m hmsg)
      have hsum_e : (∑ z ∈ Finset.univ.filter (fun z : RMBlockVec m => hammingWeight z = b),
          ((if 32 * m < restrictedWeight z (rmCodeword m msg) then (1 : ℝ) else 0) +
            (if restrictedWeight z (rmCodeword m msg) = 32 * m then τ else 0))) =
          ∑ v ∈ weightSphere (128 * m) b,
            ((if 32 * m < restrictedWeight cV v then (1 : ℝ) else 0) +
              (if restrictedWeight cV v = 32 * m then τ else 0)) := by
        refine Finset.sum_bij (fun z _ => eBlock z) ?_ ?_ ?_ ?_
        · intro z hz
          rw [weightSphere, Finset.mem_filter]
          exact ⟨Finset.mem_univ _, (hwt_e z).trans (Finset.mem_filter.mp hz).2⟩
        · intro z₁ _ z₂ _ h; exact eBlock.injective h
        · intro v hv
          refine ⟨eBlock.symm v, ?_, eBlock.apply_symm_apply v⟩
          rw [Finset.mem_filter]
          refine ⟨Finset.mem_univ _, ?_⟩
          have h1 := hwt_e (eBlock.symm v)
          rw [eBlock.apply_symm_apply] at h1
          exact h1.symm.trans (Finset.mem_filter.mp hv).2
        · intro z _
          have hcomm : restrictedWeight cV (eBlock z) = restrictedWeight (eBlock z) cV := by
            unfold restrictedWeight; congr 1; ext i; simp [and_comm]
          rw [hcomm, hrest_e]
      rw [hsum_e]
      unfold hypExp
      congr 1
      have hmaps : ∀ v ∈ weightSphere (128 * m) b,
          restrictedWeight cV v ∈ Finset.range (b + 1) := by
        intro v hv
        have hwv : hammingWeight v = b := (Finset.mem_filter.mp hv).2
        have hle : restrictedWeight cV v ≤ hammingWeight v :=
          Finset.card_le_card (fun i hi =>
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2.2⟩)
        exact Finset.mem_range.mpr (by omega)
      rw [← Finset.sum_fiberwise_of_maps_to (g := fun v => restrictedWeight cV v) hmaps]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hj_le : j ≤ b := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      have hconst : ∀ v ∈ (weightSphere (128 * m) b).filter (fun v => restrictedWeight cV v = j),
          ((if 32 * m < restrictedWeight cV v then (1 : ℝ) else 0) +
            (if restrictedWeight cV v = 32 * m then τ else 0)) =
          ((if 32 * m < j then (1 : ℝ) else 0) + (if j = 32 * m then τ else 0)) := fun v hv => by
        rw [(Finset.mem_filter.mp hv).2]
      rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]
      congr 1
      exact_mod_cast card_sphere_restrictedWeight hcV hj_le
    calc
      (∑ z ∈ Finset.univ.filter (fun z : RMBlockVec m => hammingWeight z = b), fBlkVecParam m τ z) /
          (Nat.choose (128 * m) b : ℝ)
          ≤ (∑ msg ∈ rmWeight64Msgs,
              ∑ z ∈ Finset.univ.filter (fun z : RMBlockVec m => hammingWeight z = b),
                ((if 32 * m < restrictedWeight z (rmCodeword m msg) then (1 : ℝ) else 0) +
                  (if restrictedWeight z (rmCodeword m msg) = 32 * m then τ else 0))) /
            (Nat.choose (128 * m) b : ℝ) := div_le_div_of_nonneg_right hle_sum hpos.le
      _ = ∑ msg ∈ rmWeight64Msgs,
            ((∑ z ∈ Finset.univ.filter (fun z : RMBlockVec m => hammingWeight z = b),
              ((if 32 * m < restrictedWeight z (rmCodeword m msg) then (1 : ℝ) else 0) +
                (if restrictedWeight z (rmCodeword m msg) = 32 * m then τ else 0))) /
              (Nat.choose (128 * m) b : ℝ)) := Finset.sum_div _ _ _
      _ = ∑ _msg ∈ rmWeight64Msgs,
            hypExp (128 * m) (64 * m) b
              (fun j => (if 32 * m < j then (1 : ℝ) else 0) + (if j = 32 * m then τ else 0)) :=
            Finset.sum_congr rfl hmsg_eq
      _ = 254 * hypExp (128 * m) (64 * m) b
            (fun j => (if 32 * m < j then (1 : ℝ) else 0) + (if j = 32 * m then τ else 0)) := by
            rw [Finset.sum_const, rmWeight64Msgs_card, nsmul_eq_mul]; norm_num

/-- **Uniform-Sphere Conditional Bridge:** For ANY `t`-subset `J ⊆ Fin n1`,
`E_{Unif(S_T)}[prod_{j ∈ J} fBlkVecParam(V|_{B_j})] <= psiBlockExp n m t τ T`. -/
theorem unifSphereExp_prod_fBlkVecParam_le {n n1 m t : ℕ}
    (h : n1 * (128 * m) ≤ n) (ht : t * (128 * m) ≤ n)
    {τ : ℝ} (hτ : 0 ≤ τ) (T : ℕ)
    {J : Finset (Fin n1)} (hJ : J.card = t) :
    unifSphereExp n T (fun v => ∏ j ∈ J, fBlkVecParam m τ (hqcBlkSlice h j v)) ≤
      psiBlockExp n m t ht τ T := by
  -- Step 1: Permute the `t` disjoint blocks of `J` to the first `t` blocks `Fin t`
  let eJ : Fin t ≃ J := (Fintype.equivFinOfCardEq (by simp [hJ])).symm
  let S_src : Finset (Fin n) :=
    Finset.univ.image (fun x : Fin t × (Fin m × RM7Domain) => hqcBlkCoord ht x.1 x.2)
  let S_dst : Finset (Fin n) :=
    Finset.univ.image (fun x : Fin t × (Fin m × RM7Domain) => hqcBlkCoord h (eJ x.1).1 x.2)
  have hdst_inj : Function.Injective
      (fun x : Fin t × (Fin m × RM7Domain) => hqcBlkCoord h (eJ x.1).1 x.2) := by
    intro x₁ x₂ heq
    have h1 : ((eJ x₁.1).1, x₁.2) = ((eJ x₂.1).1, x₂.2) :=
      hqcBlkCoord_inj h (a₁ := ((eJ x₁.1).1, x₁.2)) (a₂ := ((eJ x₂.1).1, x₂.2)) heq
    have hf : (eJ x₁.1).1 = (eJ x₂.1).1 := (Prod.mk.inj h1).1
    exact Prod.ext (eJ.injective (Subtype.ext hf)) (Prod.mk.inj h1).2
  have hS_card : S_src.card = S_dst.card := by
    rw [Finset.card_image_of_injective _ (hqcBlkCoord_inj ht),
      Finset.card_image_of_injective _ hdst_inj]
  let eC : ↥(S_srcᶜ) ≃ ↥(S_dstᶜ) := Fintype.equivOfCardEq (by simp [hS_card])
  let eDom : Fin t × (Fin m × RM7Domain) ≃ S_src :=
    Equiv.ofBijective
      (fun x => ⟨hqcBlkCoord ht x.1 x.2, Finset.mem_image_of_mem _ (Finset.mem_univ x)⟩)
      ((Fintype.bijective_iff_injective_and_card _).mpr
        ⟨fun x₁ x₂ heq => hqcBlkCoord_inj ht (congrArg Subtype.val heq), by
          rw [Fintype.card_coe, Finset.card_image_of_injective _ (hqcBlkCoord_inj ht),
            Finset.card_univ]⟩)
  let π : Equiv.Perm (Fin n) :=
    Equiv.ofBijective
      (fun idx => if hmem : idx ∈ S_src then
          let rp := eDom.symm ⟨idx, hmem⟩
          hqcBlkCoord h (eJ rp.1).1 rp.2
        else (eC ⟨idx, Finset.mem_compl.mpr hmem⟩).1)
      ((Fintype.bijective_iff_injective_and_card _).mpr ⟨by
        intro i₁ i₂ heq
        dsimp only at heq
        split_ifs at heq with h1 h2 h2
        · have hrp := eDom.symm.injective (hdst_inj heq)
          exact congrArg Subtype.val hrp
        · exfalso
          have hm : hqcBlkCoord h (eJ (eDom.symm ⟨i₁, h1⟩).1).1 (eDom.symm ⟨i₁, h1⟩).2 ∈ S_dst :=
            Finset.mem_image_of_mem _ (Finset.mem_univ _)
          rw [heq] at hm
          exact (Finset.mem_compl.mp (eC ⟨i₂, Finset.mem_compl.mpr h2⟩).2) hm
        · exfalso
          have hm : hqcBlkCoord h (eJ (eDom.symm ⟨i₂, h2⟩).1).1 (eDom.symm ⟨i₂, h2⟩).2 ∈ S_dst :=
            Finset.mem_image_of_mem _ (Finset.mem_univ _)
          rw [← heq] at hm
          exact (Finset.mem_compl.mp (eC ⟨i₁, Finset.mem_compl.mpr h1⟩).2) hm
        · exact congrArg Subtype.val (eC.injective (Subtype.ext heq)), rfl⟩)
  have hπ_coord : ∀ (r : Fin t) (p : Fin m × RM7Domain),
      π (hqcBlkCoord ht r p) = hqcBlkCoord h (eJ r).1 p := by
    intro r p
    have hmem : hqcBlkCoord ht r p ∈ S_src := Finset.mem_image_of_mem _ (Finset.mem_univ (r, p))
    change (if hmem' : hqcBlkCoord ht r p ∈ S_src then _ else _) = _
    simp only [hmem, ↓reduceDIte]
    have hsym : eDom.symm ⟨hqcBlkCoord ht r p, hmem⟩ = (r, p) := eDom.symm_apply_apply (r, p)
    rw [hsym]
  have hperm_step :
      unifSphereExp n T (fun v => ∏ j ∈ J, fBlkVecParam m τ (hqcBlkSlice h j v)) =
        unifSphereExp n T (fun v => ∏ r : Fin t, fBlkVecParam m τ (hqcBlkSlice ht r v)) := by
    rw [← unifSphereExp_perm_inv n T π.symm
      (fun v => ∏ j ∈ J, fBlkVecParam m τ (hqcBlkSlice h j v))]
    congr 1; funext v
    rw [← Finset.prod_coe_sort J (fun j => fBlkVecParam m τ (hqcBlkSlice h j (v ∘ π.symm)))]
    rw [← Equiv.prod_comp eJ (fun j : J => fBlkVecParam m τ (hqcBlkSlice h j.1 (v ∘ π.symm)))]
    refine Finset.prod_congr rfl fun r _ => ?_
    congr 1; funext p
    change v (π.symm (hqcBlkCoord h (eJ r).1 p)) = v (hqcBlkCoord ht r p)
    rw [← hπ_coord r p, π.symm_apply_apply]
  rw [hperm_step]
  -- Step 2: Condition on outside vector `v_out` and block weights `b : Fin t → ℕ`
  unfold psiBlockExp unifSphereExp
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  let proj : Vec n → (Fin t → ℕ) × Vec (n - t * (128 * m)) :=
    fun v => (fun r => hammingWeight ((splitBlocksEquiv ht v).1 r), (splitBlocksEquiv ht v).2)
  rw [← Finset.sum_fiberwise_of_maps_to (g := proj) (t := (weightSphere n T).image proj)
    (fun v hv => Finset.mem_image_of_mem proj hv)]
  rw [← Finset.sum_fiberwise_of_maps_to (g := proj) (t := (weightSphere n T).image proj)
    (fun v hv => Finset.mem_image_of_mem proj hv)]
  refine Finset.sum_le_sum fun key _ => ?_
  rcases key with ⟨b, vOut⟩
  by_cases hvalid : (∀ r : Fin t, b r ≤ 128 * m) ∧ (∑ r : Fin t, b r) + hammingWeight vOut = T
  · obtain ⟨hb_le, hsumT⟩ := hvalid
    let blkSph : Fin t → Finset (RMBlockVec m) := fun r =>
      Finset.univ.filter (fun z : RMBlockVec m => hammingWeight z = b r)
    let box : Finset (Fin t → RMBlockVec m) := Fintype.piFinset blkSph
    have hfib_sum : ∀ G : (Fin t → RMBlockVec m) → ℝ,
        (∑ v ∈ (weightSphere n T).filter (fun v => proj v = (b, vOut)),
          G (fun r => hqcBlkSlice ht r v)) = ∑ zs ∈ box, G zs := by
      intro G
      refine Finset.sum_bij (fun v _ => (splitBlocksEquiv ht v).1) ?_ ?_ ?_ (fun _ _ => rfl)
      · intro v hv
        have hv1 := Finset.mem_filter.mp hv
        have hp : proj v = (b, vOut) := hv1.2
        have hbr : (fun r => hammingWeight ((splitBlocksEquiv ht v).1 r)) = b :=
          congrArg Prod.fst hp
        rw [Fintype.mem_piFinset]
        intro r
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, congrFun hbr r⟩
      · intro v₁ hv₁ v₂ hv₂ heq
        have hvo1 : (splitBlocksEquiv ht v₁).2 = vOut :=
          congrArg Prod.snd (Finset.mem_filter.mp hv₁).2
        have hvo2 : (splitBlocksEquiv ht v₂).2 = vOut :=
          congrArg Prod.snd (Finset.mem_filter.mp hv₂).2
        exact (splitBlocksEquiv ht).injective (Prod.ext heq (hvo1.trans hvo2.symm))
      · intro zs hzs
        refine ⟨(splitBlocksEquiv ht).symm (zs, vOut), ?_, by simp⟩
        rw [Finset.mem_filter, weightSphere, Finset.mem_filter]
        have hzs_wt : ∀ r : Fin t, hammingWeight (zs r) = b r := fun r =>
          (Finset.mem_filter.mp ((Fintype.mem_piFinset.mp hzs) r)).2
        refine ⟨⟨Finset.mem_univ _, ?_⟩, ?_⟩
        · rw [hammingWeight_splitBlocks ht]
          simp only [Equiv.apply_symm_apply]
          simp_rw [hzs_wt]; exact hsumT
        · dsimp only [proj]
          simp only [Equiv.apply_symm_apply]
          exact Prod.ext (funext hzs_wt) rfl
    rw [hfib_sum (fun zs => ∏ r : Fin t, fBlkVecParam m τ (zs r)),
      hfib_sum (fun zs => ∏ r : Fin t, fBlk m τ (hammingWeight (zs r)))]
    have hprod_sum : ∀ F : Fin t → RMBlockVec m → ℝ,
        (∑ zs ∈ box, ∏ r : Fin t, F r (zs r)) = ∏ r : Fin t, ∑ z ∈ blkSph r, F r z := by
      intro F
      have h1 : (∏ r : Fin t, ∑ z ∈ blkSph r, F r z) =
          ∏ r : Fin t, ∑ z : blkSph r, F r z.1 :=
        Finset.prod_congr rfl fun r _ => (Finset.sum_coe_sort (blkSph r) (fun z => F r z)).symm
      rw [h1, Fintype.prod_sum]
      symm
      refine Finset.sum_bij (fun (g : (r : Fin t) → blkSph r) _ => fun r => (g r).1) ?_ ?_ ?_
        (fun _ _ => rfl)
      · intro g _; exact Fintype.mem_piFinset.mpr fun r => (g r).2
      · intro g₁ _ g₂ _ heq; funext r; exact Subtype.ext (congrFun heq r)
      · intro zs hzs
        exact ⟨fun r => ⟨zs r, (Fintype.mem_piFinset.mp hzs) r⟩, Finset.mem_univ _, rfl⟩
    rw [hprod_sum (fun _ z => fBlkVecParam m τ z),
      hprod_sum (fun _ z => fBlk m τ (hammingWeight z))]
    refine Finset.prod_le_prod₀ (fun r _ => ?_) (fun r _ => ?_)
    · refine Finset.sum_nonneg fun z _ => ?_
      unfold fBlkVecParam
      refine le_min zero_le_one (Finset.sum_nonneg fun _ _ => ?_)
      split_ifs <;> linarith
    · have hrhs_eq : (∑ z ∈ blkSph r, fBlk m τ (hammingWeight z)) =
          (Nat.choose (128 * m) (b r) : ℝ) * fBlk m τ (b r) := by
        have hconst : ∀ z ∈ blkSph r, fBlk m τ (hammingWeight z) = fBlk m τ (b r) :=
          fun z hz => by rw [(Finset.mem_filter.mp hz).2]
        rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]
        congr 1
        have hcard : (blkSph r).card = Nat.choose (128 * m) (b r) := by
          let eB : RMBlockVec m ≃ Vec (128 * m) :=
            Equiv.arrowCongr (rmBlockEquiv m) (Equiv.refl (ZMod 2))
          have hwt_e : ∀ z : RMBlockVec m, hammingWeight (eB z) = hammingWeight z := by
            intro z; unfold hammingWeight
            refine Finset.card_bij (fun i _ => (rmBlockEquiv m).symm i) ?_ ?_ ?_
            · intro i hi; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢; exact hi
            · intro i₁ _ i₂ _ h; exact (rmBlockEquiv m).symm.injective h
            · intro p hp
              refine ⟨rmBlockEquiv m p, ?_, (rmBlockEquiv m).symm_apply_apply p⟩
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
              simpa [eB] using hp
          rw [← weightSphere_card (128 * m) (b r)]
          refine Finset.card_bij (fun z _ => eB z) ?_ ?_ ?_
          · intro z hz
            rw [weightSphere, Finset.mem_filter]
            exact ⟨Finset.mem_univ _, (hwt_e z).trans (Finset.mem_filter.mp hz).2⟩
          · intro z₁ _ z₂ _ h; exact eB.injective h
          · intro v hv
            refine ⟨eB.symm v, ?_, eB.apply_symm_apply v⟩
            rw [Finset.mem_filter]
            refine ⟨Finset.mem_univ _, ?_⟩
            have h1 := hwt_e (eB.symm v)
            rw [eB.apply_symm_apply] at h1
            exact h1.symm.trans (Finset.mem_filter.mp hv).2
        exact_mod_cast hcard
      rw [hrhs_eq]
      exact sum_rmBlock_fBlkVecParam_le (hb_le r)
  · -- Empty fiber
    have hempty : (weightSphere n T).filter (fun v => proj v = (b, vOut)) = ∅ := by
      ext v
      simp only [Finset.mem_filter, weightSphere, Finset.mem_univ, true_and, Finset.notMem_empty,
        iff_false]
      rintro ⟨hwt, hp⟩
      apply hvalid
      have hbr : (fun r => hammingWeight ((splitBlocksEquiv ht v).1 r)) = b := congrArg Prod.fst hp
      have hvo : (splitBlocksEquiv ht v).2 = vOut := congrArg Prod.snd hp
      refine ⟨fun r => ?_, ?_⟩
      · rw [← congrFun hbr r]
        have hle : hammingWeight ((splitBlocksEquiv ht v).1 r) ≤ Fintype.card (Fin m × RM7Domain) :=
          Finset.card_le_univ _
        simpa [Fintype.card_prod, card_rm7Domain, Nat.mul_comm] using hle
      · rw [← hwt, hammingWeight_splitBlocks ht, hvo]
        congr 1; refine Finset.sum_congr rfl fun r _ => (congrFun hbr r).symm
    rw [hempty, Finset.sum_empty, Finset.sum_empty]

/-- **Exact `S_n`-Model Worst-Case DFR Weight-Decomposition Bound:**
Connects `CodeGeometry.dfr_le_worst_case` directly to `∑ T, Pr[wt(Z) = T] * psiBound ... 1 T`! -/
theorem snWalk_dfr_worst_le_sum_psi {n n1 m delta w we s : ℕ} (hm : Odd m)
    (h : n1 * (128 * m) ≤ n) (ht : (delta + 1) * (128 * m) ≤ n)
    (tieRank : RMBlockMsg → ℕ) (cw : Fin n1 → RMBlockMsg) :
    snWalkExp n w we s
      (fun e => if outerDecodeFail (hqcBlkSlice h) delta tieRank cw e then 1 else 0) ≤
      ∑ T ∈ Finset.range (n + 1),
        snWalkWeightProb n w we s T * psiBound n n1 m (delta + 1) ht 1 T := by
  rw [snWalkExp_eq_weight_decomp]
  refine Finset.sum_le_sum fun T hT => ?_
  have hTle : T ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hT)
  have hwp_nn : 0 ≤ snWalkWeightProb n w we s T :=
    snWalkExp_nonneg s (fun _ => by split_ifs <;> norm_num)
  refine mul_le_mul_of_nonneg_left ?_ hwp_nn
  unfold psiBound
  refine le_min ?_ ?_
  · calc
      unifSphereExp n T
        (fun e => if outerDecodeFail (hqcBlkSlice h) delta tieRank cw e then 1 else 0)
          ≤ unifSphereExp n T (fun _ => 1) := unifSphereExp_mono fun _ => by split_ifs <;> norm_num
      _ = 1 := unifSphereExp_const hTle 1
  · let wT : Vec n → ℝ := fun e => if e ∈ weightSphere n T then (Nat.choose n T : ℝ)⁻¹ else 0
    have hwT : ∀ e, 0 ≤ wT e := fun e => by dsimp only [wT]; split_ifs <;> positivity
    have hsum_eq : ∀ f : Vec n → ℝ, unifSphereExp n T f = ∑ e : Vec n, wT e * f e := by
      intro f
      unfold unifSphereExp
      rw [div_eq_inv_mul, Finset.mul_sum]
      symm
      calc
        ∑ e : Vec n, wT e * f e
            = ∑ e ∈ weightSphere n T, wT e * f e :=
              (Finset.sum_subset (Finset.subset_univ _) fun e _ he => by simp [wT, he]).symm
        _ = ∑ e ∈ weightSphere n T, (Nat.choose n T : ℝ)⁻¹ * f e :=
              Finset.sum_congr rfl fun e he => by simp [wT, he]
    rw [hsum_eq]
    have hwc := dfr_le_worst_case hm (hqcBlkSlice h) delta tieRank cw wT hwT
    refine hwc.trans ?_
    calc
      ∑ J ∈ Finset.powersetCard (delta + 1) (Finset.univ : Finset (Fin n1)),
          ∑ e : Vec n, wT e * ∏ j ∈ J, fBlkVecWorst m (hqcBlkSlice h j e)
          = ∑ J ∈ Finset.powersetCard (delta + 1) (Finset.univ : Finset (Fin n1)),
              unifSphereExp n T (fun e => ∏ j ∈ J, fBlkVecParam m 1 (hqcBlkSlice h j e)) := by
            refine Finset.sum_congr rfl fun J _ => ?_
            rw [← hsum_eq]
            congr 1; funext e; refine Finset.prod_congr rfl fun j _ => fBlkVecWorst_eq_param1 m _
      _ ≤ ∑ _J ∈ Finset.powersetCard (delta + 1) (Finset.univ : Finset (Fin n1)),
            psiBlockExp n m (delta + 1) ht 1 T :=
            Finset.sum_le_sum fun J hJ =>
              unifSphereExp_prod_fBlkVecParam_le h ht zero_le_one T
                (Finset.mem_powersetCard.mp hJ).2
      _ = (Nat.choose n1 (delta + 1) : ℝ) * psiBlockExp n m (delta + 1) ht 1 T := by
            rw [Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin,
              nsmul_eq_mul]

/-- **Exact `S_n`-Model MDS Uniform-Message DFR Weight-Decomposition Bound:**
Connects `dfr_le_mds_unif_tie` directly to `∑ T, Pr[wt(Z) = T] * psiBound ... (1/2) T`. -/
theorem snWalk_dfr_mds_le_sum_psi {n n1 k m delta w we s : ℕ} (hm : Odd m)
    (h : n1 * (128 * m) ≤ n) (hdk : delta + 1 ≤ k)
    (ht : (delta + 1) * (128 * m) ≤ n)
    {tieRank : RMBlockMsg → ℕ} (hinj : Function.Injective tieRank)
    {enc : (Fin k → RMBlockMsg) → (Fin n1 → RMBlockMsg)} (hmds : IsMDSProjection enc) :
    (∑ msg : Fin k → RMBlockMsg,
      snWalkExp n w we s
        (fun e => if outerDecodeFail (hqcBlkSlice h) delta tieRank (enc msg) e then 1 else 0)) /
        (256 : ℝ) ^ k ≤
      ∑ T ∈ Finset.range (n + 1),
        snWalkWeightProb n w we s T * psiBound n n1 m (delta + 1) ht (1 / 2) T := by
  have hdecomp :
      (∑ msg : Fin k → RMBlockMsg,
        snWalkExp n w we s
          (fun e =>
            if outerDecodeFail (hqcBlkSlice h) delta tieRank (enc msg) e then 1 else 0)) /
          (256 : ℝ) ^ k =
      ∑ T ∈ Finset.range (n + 1),
        snWalkWeightProb n w we s T *
          ((∑ msg : Fin k → RMBlockMsg,
            unifSphereExp n T
              (fun e =>
                if outerDecodeFail (hqcBlkSlice h) delta tieRank (enc msg) e then 1 else 0)) /
            (256 : ℝ) ^ k) := by
    simp_rw [snWalkExp_eq_weight_decomp]
    rw [Finset.sum_comm, Finset.sum_div]
    refine Finset.sum_congr rfl fun T _ => ?_
    rw [← Finset.mul_sum, mul_div_assoc]
  rw [hdecomp]
  refine Finset.sum_le_sum fun T hT => ?_
  have hTle : T ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hT)
  have hwp_nn : 0 ≤ snWalkWeightProb n w we s T :=
    snWalkExp_nonneg s (fun _ => by split_ifs <;> norm_num)
  refine mul_le_mul_of_nonneg_left ?_ hwp_nn
  unfold psiBound
  refine le_min ?_ ?_
  · rw [div_le_one (by positivity)]
    calc
      (∑ msg : Fin k → RMBlockMsg,
          unifSphereExp n T
            (fun e =>
              if outerDecodeFail (hqcBlkSlice h) delta tieRank (enc msg) e then 1 else 0))
          ≤ ∑ _msg : Fin k → RMBlockMsg, (1 : ℝ) := by
            refine Finset.sum_le_sum fun msg _ => ?_
            exact (unifSphereExp_mono fun _ => by split_ifs <;> norm_num).trans
              (le_of_eq (unifSphereExp_const hTle 1))
      _ = (256 : ℝ) ^ k := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
              card_rmBlockMsg, nsmul_eq_mul, mul_one]; norm_cast
  · let wT : Vec n → ℝ := fun e => if e ∈ weightSphere n T then (Nat.choose n T : ℝ)⁻¹ else 0
    have hwT : ∀ e, 0 ≤ wT e := fun e => by dsimp only [wT]; split_ifs <;> positivity
    have hsum_eq : ∀ f : Vec n → ℝ, unifSphereExp n T f = ∑ e : Vec n, wT e * f e := by
      intro f
      unfold unifSphereExp
      rw [div_eq_inv_mul, Finset.mul_sum]
      symm
      calc
        ∑ e : Vec n, wT e * f e
            = ∑ e ∈ weightSphere n T, wT e * f e :=
              (Finset.sum_subset (Finset.subset_univ _) fun e _ he => by simp [wT, he]).symm
        _ = ∑ e ∈ weightSphere n T, (Nat.choose n T : ℝ)⁻¹ * f e :=
              Finset.sum_congr rfl fun e he => by simp [wT, he]
    simp_rw [hsum_eq]
    have hmds_bd := dfr_le_mds_unif_tie hm hdk (hqcBlkSlice h) hinj hmds wT hwT
    refine hmds_bd.trans ?_
    calc
      ∑ J ∈ Finset.powersetCard (delta + 1) (Finset.univ : Finset (Fin n1)),
          ∑ e : Vec n, wT e * ∏ j ∈ J, fBlkVecHalf m (hqcBlkSlice h j e)
          = ∑ J ∈ Finset.powersetCard (delta + 1) (Finset.univ : Finset (Fin n1)),
              unifSphereExp n T (fun e => ∏ j ∈ J, fBlkVecParam m (1 / 2) (hqcBlkSlice h j e)) := by
            refine Finset.sum_congr rfl fun J _ => ?_
            rw [← hsum_eq]; rfl
      _ ≤ ∑ _J ∈ Finset.powersetCard (delta + 1) (Finset.univ : Finset (Fin n1)),
            psiBlockExp n m (delta + 1) ht (1 / 2) T :=
            Finset.sum_le_sum fun J hJ =>
              unifSphereExp_prod_fBlkVecParam_le h ht (by norm_num) T
                (Finset.mem_powersetCard.mp hJ).2
      _ = (Nat.choose n1 (delta + 1) : ℝ) * psiBlockExp n m (delta + 1) ht (1 / 2) T := by
            rw [Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin,
              nsmul_eq_mul]


end Papers.hqc_dfr_lean
