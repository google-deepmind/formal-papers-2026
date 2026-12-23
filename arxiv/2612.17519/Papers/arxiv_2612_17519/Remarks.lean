/-
Copyright (c) 2026 WEIWENLAN. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: WEIWENLAN
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ryan McCulloch, "An answer regarding the
   sum of inverses of subgroup orders in finite groups", arXiv:2612.17519 (v1),
   https://arxiv.org/abs/2612.17519.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/


public import Papers.arxiv_2612_17519.Corollaries

/-!
# The remarks of the introduction

* `remark_r_eq_one`: `r = 1` forces `m = 1`, and then `ZM(m, n, r) = ZM(1, n, 1)` is cyclic of
  order `n`;
* `remark_mod`: `ZM(m, n, r) ≅ ZM(m, n, r mod m)`;
* `remark_nonCyclic`: for a non-cyclic `ZM(m, n, r)`, `2 ≤ r mod m ≤ m - 1`, hence `m > 2`;
* `invOrderSum_zm_3_2_2`, `exists_zmGroup_two_lt`: some ZM-groups have `f(G) > 2`
  (`f(ZM(3, 2, 2)) = f(S₃) = 3`). This also shows that the hypotheses of Theorem 1 (ii) and of
  Corollary 1 can be met.
-/

public section

namespace Papers.arxiv_2612_17519

open Multiplicative SemidirectProduct

/-- For `m = 1` the model `ℤ/1 ⋊ ℤ/n` is cyclic, since `inr` is surjective. -/
theorem isCyclic_model_one {n : ℕ} [NeZero n] {u : ZMod 1} (hu : u ^ n = 1) :
    IsCyclic (Model 1 n u hu) := by
  refine isCyclic_of_surjective (inr : Multiplicative (ZMod n) →* Model 1 n u hu)
    fun x ↦ ⟨x.right, ?_⟩
  have : Subsingleton (ZMod 1) := ZMod.subsingleton_iff.mpr rfl
  exact SemidirectProduct.ext (toAdd.injective (Subsingleton.elim _ _)) (right_inr x.right)

theorem isCyclic_of_m_eq_one {m n r : ℕ} (hT : IsZMTriple m n r) (hm : m = 1) :
    IsCyclic (ZM m n r) := by
  subst hm
  have : NeZero n := ⟨hT.n_pos.ne'⟩
  have hr := natCast_pow_eq_one hT.pow_modEq_one
  have := isCyclic_model_one hr
  exact (MulEquiv.isCyclic (zmMulEquiv hr rfl)).mpr this

/-- Remark (introduction): `r = 1` implies `m = 1`, and in that case `ZM(m, n, r) = ZM(1, n, 1)` is
cyclic of order `n`. -/
theorem remark_r_eq_one {m n : ℕ} (hT : IsZMTriple m n 1) :
    m = 1 ∧ IsCyclic (ZM m n 1) ∧ Nat.card (ZM m n 1) = n := by
  have hm := m_eq_one_of_le_one hT le_rfl
  refine ⟨hm, isCyclic_of_m_eq_one hT hm, ?_⟩
  have : NeZero m := ⟨hT.m_pos.ne'⟩
  have : NeZero n := ⟨hT.n_pos.ne'⟩
  have hr := natCast_pow_eq_one hT.pow_modEq_one
  rw [Nat.card_congr (zmMulEquiv hr rfl).toEquiv, card_model, hm, one_mul]

/-- Remark (introduction): since `a^r = a^{r mod m}`, `ZM(m, n, r) ≅ ZM(m, n, r mod m)`. -/
theorem remark_mod {m n r : ℕ} (hT : IsZMTriple m n r) :
    Nonempty (ZM m n r ≃* ZM m n (r % m)) := by
  have : NeZero m := ⟨hT.m_pos.ne'⟩
  have : NeZero n := ⟨hT.n_pos.ne'⟩
  have hr := natCast_pow_eq_one hT.pow_modEq_one
  exact ⟨(zmMulEquiv hr rfl).trans (zmMulEquiv hr (ZMod.natCast_mod r m)).symm⟩

theorem mod_ne_zero_of_ne_one {m n r : ℕ} (hT : IsZMTriple m n r) (hm1 : m ≠ 1) : r % m ≠ 0 :=
  fun h ↦ hm1 (Nat.dvd_one.mp (Nat.modEq_zero_iff_dvd.mp (hT.pow_modEq_one.symm.trans
    (Nat.modEq_zero_iff_dvd.mpr (dvd_pow (Nat.dvd_of_mod_eq_zero h) hT.n_pos.ne')))))

theorem mod_ne_one_of_ne_one {m n r : ℕ} (hT : IsZMTriple m n r) (hm1 : m ≠ 1) : r % m ≠ 1 := by
  intro h
  have hm : 1 < m := by
    have := hT.m_pos
    omega
  have hr1 : 1 ≤ r := Nat.pos_of_ne_zero fun h0 ↦ by
    rw [h0, Nat.zero_mod] at h
    exact zero_ne_one h
  have hmod : r ≡ 1 [MOD m] := by rw [Nat.ModEq, h, Nat.mod_eq_of_lt hm]
  have hdvd := (Nat.modEq_iff_dvd' hr1).mp hmod.symm
  have hg := hT.coprime_m_r_sub_one
  rw [show (r : ℤ) - 1 = ((r - 1 : ℕ) : ℤ) by omega, Int.gcd_natCast_natCast,
    Nat.gcd_eq_left hdvd] at hg
  exact hm1 hg

/-- Remark (introduction): for a non-cyclic `ZM(m, n, r)` we may take `2 ≤ r ≤ m - 1` (replacing
`r` by `r mod m`, see `remark_mod`), and then `m > 2`. -/
theorem remark_nonCyclic {m n r : ℕ} (hT : IsZMTriple m n r) (hnc : ¬IsCyclic (ZM m n r)) :
    2 ≤ r % m ∧ r % m ≤ m - 1 ∧ 2 < m := by
  have hm1 : m ≠ 1 := fun h ↦ hnc (isCyclic_of_m_eq_one hT h)
  have hlt : r % m < m := Nat.mod_lt r hT.m_pos
  have h0 := mod_ne_zero_of_ne_one hT hm1
  have h1 := mod_ne_one_of_ne_one hT hm1
  generalize r % m = k at *
  omega

/-- `(3, 2, 2)` satisfies the paper's conditions (`ZM(3, 2, 2) ≅ S₃`). -/
theorem isZMTriple_3_2_2 : IsZMTriple 3 2 2 :=
  ⟨by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩

/-- `f(ZM(3, 2, 2)) = 3`, computed with Theorem 1 (ii). -/
theorem invOrderSum_zm_3_2_2 : invOrderSum (ZM 3 2 2) = 3 := by
  rw [theorem1_ii isZMTriple_3_2_2 (MulEquiv.refl _), Nat.Prime.divisors Nat.prime_three,
    Nat.Prime.divisors Nat.prime_two]
  norm_num [Finset.sum_pair]

/-- Remark (introduction): some ZM-groups `G` have `f(G) > 2`. -/
theorem exists_zmGroup_two_lt :
    ∃ m n r : ℕ, IsZMTriple m n r ∧ IsZMGroup (ZM m n r) ∧ 2 < invOrderSum (ZM m n r) := by
  refine ⟨3, 2, 2, isZMTriple_3_2_2, isZMGroup_zm isZMTriple_3_2_2, ?_⟩
  rw [invOrderSum_zm_3_2_2]
  norm_num

end Papers.arxiv_2612_17519
