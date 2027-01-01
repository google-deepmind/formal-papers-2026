/-
Copyright (c) 2026 Chunyang Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution:
   Formalization of: Hongyang Liu, Chunyang Wang, Yitong Yin, Yiyao Zhang, and Can Zhou,
   "A Counting and Sampling Lovász Local Lemma", arXiv:2608.08616v3,
   https://arxiv.org/abs/2608.08616 (author-contributed under the Google CLA and Apache-2.0).
-/

public import Papers.arxiv_2608_08616.IntegerReciprocal

import Mathlib.Data.Nat.Size
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section 5.3: batch sums and unreduced numerators

A batch of size L contributes the integer L minus its sum, with the common denominator
L retained until the end. Addition and subtraction each scan the two input words.
The bound on a partial sum's length follows by dividing its absolute value into blocks
of size L. The expected number of such blocks is bounded for every prefix.
-/

public section

open scoped ENNReal

namespace Papers.arxiv_2608_08616

private lemma width_block {L : ℕ} (hL : 0 < L) (x : ℤ) :
    L * intWidth x ≤ L * (L.size + 1) + x.natAbs := by
  have h : x.natAbs.size ≤ L.size + x.natAbs / L := by
    rw [Nat.size_le, pow_add]
    refine (Nat.lt_mul_div_succ x.natAbs hL).trans_le ?_
    exact Nat.mul_le_mul (Nat.lt_size_self _).le Nat.lt_two_pow_self
  have h' : intWidth x ≤ (L.size + 1) + x.natAbs / L := by unfold intWidth; omega
  refine (Nat.mul_le_mul_left L h').trans ?_
  rw [mul_add]
  exact Nat.add_le_add_left (Nat.mul_div_le _ _) _

/-- Expected magnitude in the signed integer representation. -/
@[expose] noncomputable def meanMagnitude (ν : CostedPMF ℤ) : ℝ≥0∞ :=
  costExp 0 0 ν (fun x => x.natAbs)

lemma meanWidth_bound {ν : CostedPMF ℤ} {L k : ℕ} (hL : 0 < L)
    (h : meanMagnitude ν ≤ ↑(L * k : ℕ)) : meanWidth ν ≤ ↑(L.size + 1 + k : ℕ) := by
  rw [← ENNReal.mul_le_mul_iff_right (Nat.cast_ne_zero.mpr hL.ne') (ENNReal.natCast_ne_top L),
    meanWidth, ← costExp_zero_mul_left]
  calc
    _ ≤ costExp 0 0 ν (fun x => (↑(L * (L.size + 1) : ℕ) : ℝ≥0∞) + x.natAbs) := by
      refine costExp_mono _ _ _ fun x => ?_
      exact_mod_cast width_block hL x
    _ = ↑(L * (L.size + 1) : ℕ) + meanMagnitude ν := by
      rw [costExp_add, costExp_zero_const, meanMagnitude]
    _ ≤ _ := by
      refine (add_le_add le_rfl h).trans ?_
      push_cast
      rw [mul_add (L : ℝ≥0∞) _ (k : ℝ≥0∞)]

lemma meanMagnitude_le_one {ν : CostedPMF ℤ} {μ : CostedPMF ℝ}
    (h : QuerySimulation Int.cast ν μ) (hf : HasFiniteMoments μ)
    (h₂ : pmfSecondMoment μ ≤ 1) : meanMagnitude ν ≤ 1 := by
  refine (costExp_mono 0 0 ν (fun x => ?_)).trans
    ((h.square hf).le.trans (ENNReal.ofReal_le_one.mpr h₂))
  exact_mod_cast (Nat.le_self_pow (by decide : (2 : ℕ) ≠ 0) x.natAbs)

namespace IntegerBatch

/-- Unrestricted sequence of independent draws and additions. -/
@[expose] noncomputable def partialSum (ν : CostedPMF ℤ) : ℕ → CostedPMF ℤ
  | 0 => costPure 0
  | j + 1 => digitOp (fun x y => intWidth x + intWidth y) (· + ·) (partialSum ν j) ν

lemma partialSum_sim {ν : CostedPMF ℤ} {μ : CostedPMF ℝ}
    (h : QuerySimulation Int.cast ν μ) (j : ℕ) :
    QuerySimulation Int.cast (partialSum ν j) (costIidSum μ j) := by
  induction j with
  | zero =>
    simpa only [partialSum, costIidSum, Int.cast_zero] using
      QuerySimulation.pure (fun z : ℤ => (z : ℝ)) 0
  | succ j ih =>
    rw [partialSum, costIidSum]
    exact ih.bind fun x => h.transform _ _ _ _ (Int.cast_add x)

lemma partialSum_abs {ν : CostedPMF ℤ} (h : meanMagnitude ν ≤ 1) (j : ℕ) :
    meanMagnitude (partialSum ν j) ≤ j := by
  induction j with
  | zero => simp [partialSum, meanMagnitude, costExp_costPure]
  | succ j ih =>
    rw [partialSum, meanMagnitude, law_digitOp]
    calc
      _ ≤ costExp 0 0 (partialSum ν j) fun x =>
          costExp 0 0 ν fun y => (x.natAbs : ℝ≥0∞) + y.natAbs :=
        costExp_mono _ _ _ fun x => costExp_mono _ _ _ fun y => by
          exact_mod_cast Int.natAbs_add_le x y
      _ ≤ _ := by
        simp only [costExp_add, costExp_zero_const, Nat.cast_succ]
        exact add_le_add ih h

lemma partialSum_width {ν : CostedPMF ℤ} (h : meanMagnitude ν ≤ 1) {L j : ℕ}
    (hL : 0 < L) (hj : j ≤ L) : meanWidth (partialSum ν j) ≤ ↑(L.size + 2 : ℕ) := by
  refine meanWidth_bound (k := 1) hL ?_
  rw [mul_one]
  exact (partialSum_abs h j).trans (Nat.cast_le.mpr hj)

lemma partialSum_work {ν : CostedPMF ℤ} {T : ℕ} (h : meanMagnitude ν ≤ 1)
    (ht : work ν ≤ T) {L j : ℕ} (hL : 0 < L) (hj : j ≤ L) :
    work (partialSum ν j) ≤ ↑(j * (T + L.size + 4) : ℕ) := by
  have hw : meanWidth ν ≤ 2 := by
    refine (costExp_mono 0 0 ν (g := fun x => (intWidth x : ℝ≥0∞))
      (h := fun x => (x.natAbs : ℝ≥0∞) + 1)
      (fun x => by exact_mod_cast intWidth_le x)).trans ?_
    rw [costExp_add, costExp_zero_const, ← one_add_one_eq_two]
    exact add_le_add h le_rfl
  induction j with
  | zero => simp [partialSum, work_pure]
  | succ j ih =>
    have hj' := Nat.le_of_succ_le hj
    rw [partialSum, work_digitOp]
    simp only [Nat.cast_add, costExp_add, costExp_zero_const]
    refine (add_le_add (add_le_add (ih hj') ht)
      (add_le_add (partialSum_width h hL hj') hw)).trans ?_
    push_cast
    exact le_of_eq (by ring)

/-- Compute the numerator of one factor using its realized partial sum. -/
@[expose] noncomputable def numerator (ν : CostedPMF ℤ) (L : ℕ) : CostedPMF ℤ :=
  costBind (partialSum ν L) fun s =>
    addCost 0 (intWidth L + intWidth s) (costPure ((L : ℤ) - s))

lemma numerator_width {ν : CostedPMF ℤ} (h : meanMagnitude ν ≤ 1) {L : ℕ}
    (hL : 0 < L) : meanWidth (numerator ν L) ≤ ↑(L.size + 3 : ℕ) := by
  refine meanWidth_bound (k := 2) hL ?_
  simp only [meanMagnitude, numerator, costExp_costBind, costExp_addCost, costExp_costPure,
    zero_mul, zero_add]
  refine (costExp_mono 0 0 (partialSum ν L)
    (h := fun x => (L : ℝ≥0∞) + x.natAbs) (fun x => ?_)).trans ?_
  · exact_mod_cast Int.natAbs_sub_le (L : ℤ) x
  · rw [costExp_add, costExp_zero_const, Nat.cast_mul, Nat.cast_ofNat, mul_two]
    exact add_le_add le_rfl (partialSum_abs h L)

lemma numerator_work {ν : CostedPMF ℤ} {T : ℕ} (h : meanMagnitude ν ≤ 1)
    (ht : work ν ≤ T) {L : ℕ} (hL : 0 < L) :
    work (numerator ν L) ≤ ↑(L * (T + L.size + 4) + 2 * L.size + 3 : ℕ) := by
  simp only [numerator, work_bind, work_addCost, work_pure, add_zero, Nat.cast_add,
    costExp_add, costExp_zero_const]
  refine (add_le_add (partialSum_work h ht hL le_rfl)
    (add_le_add le_rfl (partialSum_width h hL le_rfl))).trans ?_
  simp only [intWidth, Int.natAbs_natCast]
  push_cast
  exact le_of_eq (by ring)

lemma numerator_sim {ν : CostedPMF ℤ} {μ : CostedPMF ℝ}
    (h : QuerySimulation Int.cast ν μ) {L : ℕ} (hL : 0 < L) :
    QuerySimulation (fun x : ℤ => (x : ℝ) / L) (numerator ν L)
      (costMap 1 (fun r : ℝ => 1 - r) (costIidAvg μ L)) := by
  have he : costMap 1 (fun r : ℝ => 1 - r) (costIidAvg μ L) =
      costMap 2 (fun r : ℝ => 1 - r / L) (costIidSum μ L) := by
    simp only [costIidAvg, costMap, PMF.map_comp, Function.comp_def]
  rw [he, numerator]
  refine (partialSum_sim h L).transform _ _ _ _ fun x => ?_
  have hp : 0 < (L : ℝ) := by exact_mod_cast hL
  push_cast
  field_simp

end IntegerBatch

namespace Budgeted

/-- Add independent results, charging both widths before updating the sum. -/
@[expose] noncomputable def intIidSum (M : Budgeted ℤ) : ℕ → Budgeted ℤ
  | 0 => ret 0
  | j + 1 => binary (fun x y => intWidth x + intWidth y) (· + ·) (intIidSum M j) M

lemma Implements.intIidSum {M : Budgeted ℤ} {ν : CostedPMF ℤ} (h : M.Implements ν)
    (j : ℕ) : (M.intIidSum j).Implements (IntegerBatch.partialSum ν j) := by
  induction j with
  | zero => exact ret_implements _
  | succ j ih =>
    rw [Budgeted.intIidSum, IntegerBatch.partialSum]
    exact ih.binary h _ _

/-- Signed numerator of the factor `1 - (sum / L)`, with denominator L left implicit. -/
@[expose] noncomputable def intFactor (M : Budgeted ℤ) (L : ℕ) : Budgeted ℤ :=
  (M.intIidSum L).bind fun s =>
    compute 0 (intWidth L + intWidth s) (fun _ => (L : ℤ) - s)

lemma Implements.intFactor {M : Budgeted ℤ} {ν : CostedPMF ℤ}
    (h : M.Implements ν) (L : ℕ) :
    (M.intFactor L).Implements (IntegerBatch.numerator ν L) :=
  (h.intIidSum L).bind fun _ => compute_implements _ _ _

/-- A batch costs linear work in its size times a logarithmic factor. Its contribution
to the expected bit length of the product is logarithmic. -/
theorem Priced.intFactor {M : Budgeted ℤ} {μ : CostedPMF ℝ} {T L : ℕ}
    (h : M.Priced Int.cast μ T) (hf : HasFiniteMoments μ)
    (h₂ : pmfSecondMoment μ ≤ 1) (hL : 0 < L) :
    (M.intFactor L).IntProfile (fun x : ℤ => (x : ℝ) / L)
      (costMap 1 (fun r : ℝ => 1 - r) (costIidAvg μ L))
      (L * (T + L.size + 4) + 2 * L.size + 3) (L.size + 3) := by
  obtain ⟨ν, hv, hs, ht⟩ := h
  have he := meanMagnitude_le_one hs hf h₂
  exact ⟨_, hv.intFactor L, IntegerBatch.numerator_sim hs hL,
    IntegerBatch.numerator_work he ht hL, IntegerBatch.numerator_width he hL⟩

/-- Interpret a product of n numerator contributions with their common denominator. -/
@[expose] noncomputable def batchDecode (L n : ℕ) (z : ℤ) : ℝ := (z : ℝ) / (L : ℝ) ^ n

theorem intProduct_batch {ι : Type*} (xs : List ι) {L T : ℕ}
    {A : ι → Budgeted ℤ} {B : ι → CostedPMF ℝ}
    (h : ∀ a ∈ xs, (A a).IntProfile (fun x : ℤ => (x : ℝ) / L) (B a)
      (L * (T + L.size + 4) + 2 * L.size + 3) (L.size + 3)) :
    (intProduct (xs.map A)).IntProfile (batchDecode L xs.length)
      (costProdList 1 (xs.map B))
      (xs.length * (L * (T + L.size + 4) + 2 * L.size + 3) +
        (xs.length * (L.size + 3) + 2) ^ 2) (xs.length * (L.size + 3) + 2) := by
  refine intProduct_profile xs (batchDecode L) (by simp [batchDecode]) ?_ h
  intro n x y
  rw [batchDecode, batchDecode, Int.cast_mul, pow_succ', div_mul_div_comm]

end Budgeted

end Papers.arxiv_2608_08616
