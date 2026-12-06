/-
Copyright (c) 2026 Haris Mekic. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Haris Mekic
-/
module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Data.ZMod.Basic
public import Papers.real_clifford_fierz_crossing.CliffordClockShift
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.GroupTheory.Index
import Mathlib.Tactic.Ring

/-!
# Counting noncommuting pairs of row-cut Weyl matrices

For positive `q`, `zqNoncommPairs q` counts ordered pairs of labels in `(ZMod q)²`
whose row-cut matrices from `CliffordClockShift` fail to commute. The test on natural
representatives uses the integer residue of `2 * (a' * b - a * b')` modulo `q`.

Among `q ≥ 2` the count vanishes exactly at `q = 2`. For `q = 2 * m` it is sixteen
times the nonzero determinant count modulo `m`. For odd primes `p` it equals
`p * (p - 1) * (p * p - 1)`. Substituting `p²` into this formula strictly overcounts
the noncommuting pairs for every odd prime `p`.
-/

@[expose] public section

namespace Papers.real_clifford_fierz_crossing.CliffordZqWeylHeisenberg

open Papers.real_clifford_fierz_crossing.CliffordClockShift

/-! ### Counting by the alternating pairing -/

/-- Indicator that `a' * b - a * b'` is nonzero modulo `m`. -/
def zmNonzeroDetInd (m a b ap bp : Nat) : Nat :=
  if (((ap : Int) * (b : Int) - (a : Int) * (bp : Int)) % (m : Int)) == 0 then 0 else 1

/-- Indicator that `2 * (a' * b - a * b')` is nonzero modulo `q`. -/
def zqNoncommInd (q a b ap bp : Nat) : Nat :=
  if ((2 * ((ap : Int) * (b : Int) - (a : Int) * (bp : Int))) % (q : Int)) == 0 then 0 else 1

/-- Number of ordered label pairs with nonzero determinant modulo `m`. -/
def zmNonzeroDetPairs (m : Nat) : Nat :=
  ∑ a ∈ Finset.range m, ∑ b ∈ Finset.range m, ∑ ap ∈ Finset.range m, ∑ bp ∈ Finset.range m,
    zmNonzeroDetInd m a b ap bp

/-- Number of ordered label pairs with nonzero doubled determinant modulo `q`. -/
def zqNoncommPairs (q : Nat) : Nat :=
  ∑ a ∈ Finset.range q, ∑ b ∈ Finset.range q, ∑ ap ∈ Finset.range q, ∑ bp ∈ Finset.range q,
    zqNoncommInd q a b ap bp

private theorem int_emod_zero_iff_zmod_zero (q : Nat) (x : Int) :
    x % (q : Int) = 0 ↔ (x : ZMod q) = 0 := by
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd, Int.dvd_iff_emod_eq_zero]

private theorem zqNoncommInd_eq_ite (q a b ap bp : Nat) :
    zqNoncommInd q a b ap bp =
      if 2 * ((ap : ZMod q) * b - (a : ZMod q) * bp) = 0 then 0 else 1 := by
  unfold zqNoncommInd
  apply ite_cond_congr
  rw [beq_iff_eq, int_emod_zero_iff_zmod_zero]
  push_cast
  rfl

/-- The pair `((0, 1), (1, 0))` detects every modulus greater than two. -/
theorem zqNoncommPairs_eq_zero_iff (q : Nat) (hq : 2 ≤ q) :
    zqNoncommPairs q = 0 ↔ q = 2 := by
  constructor
  · intro h
    simp only [zqNoncommPairs, Finset.sum_eq_zero_iff, Finset.mem_range] at h
    have hd : q ∣ 2 := by
      rw [← ZMod.natCast_eq_zero_iff, Nat.cast_two]
      simpa [zqNoncommInd_eq_ite] using h 0 (by omega) 1 (by omega) 1 (by omega) 0 (by omega)
    exact le_antisymm (Nat.le_of_dvd (by decide) hd) hq
  · rintro rfl
    decide

/-- Each coordinate modulo `m` has two lifts modulo `2 * m` for `m > 0`.
At `m = 0` both sums are empty. -/
theorem zqNoncommPairs_even_lift (m : Nat) :
    zqNoncommPairs (2 * m) = 16 * zmNonzeroDetPairs m := by
  have cancel (d : Int) : 2 * d % (↑(2 * m : Nat) : Int) = 0 ↔ d % (m : Int) = 0 := by
    rw [Int.natCast_mul, Nat.cast_two, Int.mul_emod_mul_of_pos _ _ (by decide),
      mul_eq_zero, or_iff_right two_ne_zero]
  simp only [zqNoncommPairs, zmNonzeroDetPairs, zqNoncommInd, zmNonzeroDetInd,
    beq_iff_eq, cancel, int_emod_zero_iff_zmod_zero, Int.cast_sub, Int.cast_mul, Int.cast_natCast]
  simp only [two_mul m, Finset.sum_range_add, Nat.cast_add, ZMod.natCast_self, zero_add]
  simp only [← two_mul, ← Finset.mul_sum]
  ring

/-- With the first label fixed, the commutator exponent is additive in the second. -/
private def phase {q : Nat} (v : ZMod q × ZMod q) : ZMod q × ZMod q →+ ZMod q where
  toFun w := 2 * (w.1 * v.2 - v.1 * w.2)
  map_zero' := by simp
  map_add' x y := by
    simp only [Prod.fst_add, Prod.snd_add]
    ring

/-- Count the second labels outside each kernel. The zero first label contributes zero. -/
private theorem zqNoncommPairs_eq_kernel_sum (q : Nat) [NeZero q] :
    zqNoncommPairs q =
      ∑ v ∈ Finset.univ.erase (0 : ZMod q × ZMod q), (q * q - Nat.card (phase v).ker) := by
  have hrep (f : ZMod q → Nat) : (∑ a ∈ Finset.range q, f a) = ∑ a, f a :=
    Finset.sum_nbij' Nat.cast ZMod.val (fun _ _ => Finset.mem_univ _)
      (fun a _ => Finset.mem_range.mpr a.val_lt)
      (fun _ ha => ZMod.val_natCast_of_lt (Finset.mem_range.mp ha))
      (fun a _ => ZMod.natCast_zmod_val a) (fun _ _ => rfl)
  have hker (v : ZMod q × ZMod q) :
      q * q - Nat.card (phase v).ker = ∑ w, if phase v w = 0 then 0 else 1 := by
    simp_rw [← ite_not (_ = (0 : ZMod q)) (1 : Nat) 0]
    rw [Finset.sum_boole, Nat.cast_id, ← Fintype.card_subtype]
    change _ = Fintype.card { w // ¬ phase v w = 0 }
    rw [Fintype.card_subtype_compl, Fintype.card_prod, ZMod.card, ← Nat.card_eq_fintype_card]
    rfl
  simp_rw [hker]
  rw [Finset.sum_erase _ (by simp [phase])]
  simp only [Fintype.sum_prod_type, ← hrep, zqNoncommPairs, zqNoncommInd_eq_ite]
  rfl

/-- The prime formula assigns `q² - q` second labels to each nonzero first label. -/
private theorem naivePairs_eq_sum (q : Nat) [NeZero q] :
    q * (q - 1) * (q * q - 1) =
      ∑ _v ∈ Finset.univ.erase (0 : ZMod q × ZMod q), (q * q - q) := by
  rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
    Fintype.card_prod, ZMod.card, Nat.nsmul_eq_mul, Nat.mul_sub q q 1, Nat.mul_one, Nat.mul_comm]

/-- For an odd prime, each nonzero first label gives a surjective phase map
with kernel of size `p`. The resulting count is the order of `GL₂(𝔽_p)`. -/
theorem zqNoncommPairs_odd_prime_eq (p : Nat) (hp : Nat.Prime p) (hodd : p % 2 = 1) :
    zqNoncommPairs p = p * (p - 1) * (p * p - 1) := by
  have : Fact p.Prime := ⟨hp⟩
  have h2 : (2 : ZMod p) ≠ 0 := by
    rw [← Nat.cast_two, Ne, ZMod.natCast_eq_zero_iff]
    exact Nat.not_dvd_of_pos_of_lt (by decide) (by have := hp.two_le; omega)
  rw [zqNoncommPairs_eq_kernel_sum, naivePairs_eq_sum]
  refine Finset.sum_congr rfl fun v hv => ?_
  have hsurj : Function.Surjective (phase v) := by
    intro x
    by_cases ha : v.1 = 0
    · have hb : v.2 ≠ 0 := fun hb => (Finset.mem_erase.mp hv).1 (Prod.ext ha hb)
      refine ⟨(x / 2 / v.2, 0), ?_⟩
      simp [phase, div_mul_cancel₀ _ hb, mul_div_cancel₀ _ h2]
    · refine ⟨(0, -(x / 2 / v.1)), ?_⟩
      simp [phase, mul_div_cancel₀ _ ha, mul_div_cancel₀ _ h2]
  have hk := AddSubgroup.card_ker_mul_card_of_surjective hsurj
  rw [Nat.card_prod, Nat.card_zmod] at hk
  rw [Nat.eq_of_mul_eq_mul_right hp.pos hk]

/-- Counts for the first four moduli `q ≥ 2`. -/
theorem zqNoncommPairs_small_exact :
    zqNoncommPairs 2 = 0 ∧
    zqNoncommPairs 3 = 48 ∧
    zqNoncommPairs 4 = 96 ∧
    zqNoncommPairs 5 = 480 := by
  refine ⟨(zqNoncommPairs_eq_zero_iff 2 le_rfl).mpr rfl,
    zqNoncommPairs_odd_prime_eq 3 Nat.prime_three rfl, ?_,
    zqNoncommPairs_odd_prime_eq 5 Nat.prime_five rfl⟩
  rw [show (4 : Nat) = 2 * 2 by rfl, zqNoncommPairs_even_lift]
  decide

/-- At `q = p²` every phase map has at least `q` elements in its kernel.
For the nonzero first label `(p, 0)` the image misses `1`, so the kernel is larger. -/
theorem zqNoncommPairs_prime_sq_lt_naive (p : Nat) (hp : Nat.Prime p) (hodd : p % 2 = 1) :
    zqNoncommPairs (p * p) < (p * p) * (p * p - 1) * (p * p * (p * p) - 1) := by
  let q := p * p
  have hp3 : 3 ≤ p := by have := hp.two_le; omega
  have hq : 9 ≤ q := Nat.mul_le_mul hp3 hp3
  have : NeZero q := ⟨by omega⟩
  have hk (v : ZMod q × ZMod q) :
      Nat.card (phase v).ker * Nat.card (phase v).range = q * q := by
    rw [AddSubgroup.card_ker_mul_card_range, Nat.card_prod, Nat.card_zmod]
  rw [zqNoncommPairs_eq_kernel_sum q, naivePairs_eq_sum q]
  apply Finset.sum_lt_sum
  · intro v _
    have hle : Nat.card (phase v).range ≤ q :=
      (Nat.card_le_card_of_injective _ (phase v).range.subtype_injective).trans_eq
        (Nat.card_zmod q)
    apply Nat.sub_le_sub_left
    apply Nat.le_of_mul_le_mul_right _ (NeZero.pos q)
    rw [← hk v]
    exact Nat.mul_le_mul_left _ hle
  · let v : ZMod q × ZMod q := (p, 0)
    have hpq : p < q := lt_mul_of_one_lt_right hp.pos hp.one_lt
    have hv : v ≠ 0 := fun h =>
      Nat.not_dvd_of_pos_of_lt hp.pos hpq ((ZMod.natCast_eq_zero_iff p q).mp (congrArg Prod.fst h))
    have hlt : Nat.card (phase v).range < q := by
      refine Nat.lt_of_not_ge fun hr => ?_
      have htop := (phase v).range.eq_top_of_le_card ((Nat.card_zmod q).trans_le hr)
      obtain ⟨w, hw⟩ := AddMonoidHom.range_eq_top.mp htop 1
      -- Reduction modulo `p` sends every value of this phase map to zero.
      have h := congrArg (ZMod.castHom (dvd_mul_right p p) (ZMod p)) hw
      have : Fact p.Prime := ⟨hp⟩
      simp [phase, v, q] at h
    refine ⟨v, Finset.mem_erase.mpr ⟨hv, Finset.mem_univ _⟩, ?_⟩
    apply Nat.sub_lt_sub_left (lt_mul_of_one_lt_right (NeZero.pos q) (by omega))
    apply Nat.lt_of_mul_lt_mul_right (a := q)
    rw [← hk v]
    exact Nat.mul_lt_mul_of_pos_left hlt Nat.card_pos

/-! ### Commutation of the clock–shift row-cut matrices -/

/-- The indicator vanishes exactly when the two row-cut matrices commute. -/
theorem zqNoncommInd_eq_zero_iff_commute (q : Nat) [NeZero q] (a b ap bp : Nat) :
    zqNoncommInd q a b ap bp = 0 ↔ Commute (rowCutW (a : ZMod q) b) (rowCutW ap bp) := by
  rw [zqNoncommInd_eq_ite, rowCutW_commute_iff]
  simp

/-- The indicator is one exactly when the two row-cut matrices fail to commute. -/
theorem zqNoncommInd_eq_one_iff_not_commute (q : Nat) [NeZero q] (a b ap bp : Nat) :
    zqNoncommInd q a b ap bp = 1 ↔ ¬ Commute (rowCutW (a : ZMod q) b) (rowCutW ap bp) := by
  rw [rowCutW_not_commute_iff]
  simp [zqNoncommInd]

open scoped Classical in
/-- The residue count equals the sum of the matrix noncommutation indicators. -/
theorem zqNoncommPairs_eq_matrix_count (q : Nat) [NeZero q] :
    zqNoncommPairs q =
      ∑ a ∈ Finset.range q, ∑ b ∈ Finset.range q, ∑ ap ∈ Finset.range q, ∑ bp ∈ Finset.range q,
        if Commute (rowCutW (a : ZMod q) b) (rowCutW ap bp) then 0 else 1 := by
  simp only [zqNoncommPairs, zqNoncommInd_eq_ite, rowCutW_commute_iff]

/-- For `q ≥ 2` the count vanishes exactly when all row-cut matrices commute. -/
theorem zqNoncommPairs_eq_zero_iff_rowCutAbelian (q : Nat) [NeZero q] (hq : 2 ≤ q) :
    zqNoncommPairs q = 0 ↔ RowCutAbelian q := by
  rw [zqNoncommPairs_eq_zero_iff q hq, row_cut_commutator_abelian_iff_q_eq_2 q hq]

end Papers.real_clifford_fierz_crossing.CliffordZqWeylHeisenberg
