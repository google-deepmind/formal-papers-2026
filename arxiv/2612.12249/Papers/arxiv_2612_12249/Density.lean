/-
Copyright (c) 2026 WEIWENLAN. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: WEIWENLAN
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dawid Tarłowski, "Cusick's Sum-of-Digits
   Inequality Characterizes Base Two", arXiv:2612.12249 (v1), https://arxiv.org/abs/2612.12249.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/
public import Papers.arxiv_2612_12249.Defs
import Papers.arxiv_2612_12249.Digits
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Order.Filter.AtTopBot.Basic

/-!
# Asymptotic densities

Elementary facts about the counting function `countBelow` and the asymptotic density
`HasDensity`/`dens` of Section 1 of arXiv:2612.12249v1. The main point is the residue-class
lemma `hasDensity_resSet`: if a set of values of `u` has density `α`, then the corresponding
values of `n = b u + i` have density `α / b`. This is the counting step behind Eq. (2.2).
-/

public section

namespace Papers.arxiv_2612_12249

open Filter Topology Finset

open Classical in
/-- `countBelow A N` as a sum of indicator values. -/
theorem countBelow_eq_sum (A : Set ℕ) (N : ℕ) :
    countBelow A N = ∑ n ∈ range N, if n ∈ A then 1 else 0 := by
  rw [countBelow, Finset.card_filter]

/-- Nothing lies below `0`. -/
@[simp] theorem countBelow_zero (A : Set ℕ) : countBelow A 0 = 0 := by
  simp [countBelow]

/-- The empty set has no elements below `N`. -/
@[simp] theorem countBelow_empty (N : ℕ) : countBelow ∅ N = 0 := by
  simp [countBelow]

/-- Splitting `{0, …, N + k - 1}` into `{0, …, N - 1}` and `N + {0, …, k - 1}`. -/
theorem countBelow_add (A : Set ℕ) (N k : ℕ) :
    countBelow A (N + k) = countBelow A N + countBelow {i | N + i ∈ A} k := by
  rw [countBelow_eq_sum, countBelow_eq_sum, countBelow_eq_sum, Finset.sum_range_add]
  simp only [Set.mem_ofPred_eq]

open Classical in
/-- One more step of the counting function. -/
theorem countBelow_succ (A : Set ℕ) (N : ℕ) :
    countBelow A (N + 1) = countBelow A N + if N ∈ A then 1 else 0 := by
  rw [countBelow_eq_sum, countBelow_eq_sum, Finset.sum_range_succ]

/-- `|A ∩ {0, …, N - 1}| ≤ N`. -/
theorem countBelow_le (A : Set ℕ) (N : ℕ) : countBelow A N ≤ N := by
  classical
  rw [countBelow]
  exact (Finset.card_filter_le _ _).trans (Finset.card_range N).le

/-- The counting function grows by at most one per step. -/
theorem countBelow_add_le (A : Set ℕ) (N k : ℕ) : countBelow A (N + k) ≤ countBelow A N + k := by
  rw [countBelow_add]
  exact Nat.add_le_add_left (countBelow_le _ _) _

/-- The counting function is monotone in `N`. -/
theorem countBelow_mono_right (A : Set ℕ) {M N : ℕ} (h : M ≤ N) :
    countBelow A M ≤ countBelow A N := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [countBelow_add]
  exact Nat.le_add_right _ _

/-- The counting function only depends on `A ∩ {0, …, N - 1}`. -/
theorem countBelow_congr {A B : Set ℕ} {N : ℕ} (h : ∀ n < N, (n ∈ A ↔ n ∈ B)) :
    countBelow A N = countBelow B N := by
  classical
  rw [countBelow, countBelow, Finset.filter_congr fun n hn => h n (Finset.mem_range.mp hn)]

/-- A finite set inside `{0, …, N - 1}` is counted completely. -/
theorem countBelow_coe_finset {I : Finset ℕ} {N : ℕ} (hI : I ⊆ range N) :
    countBelow (I : Set ℕ) N = I.card := by
  rw [countBelow]
  congr 1
  ext n
  simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_coe]
  exact ⟨fun ⟨_, h⟩ => h, fun h => ⟨Finset.mem_range.mp (hI h), h⟩⟩

/-- Counting a disjoint union. -/
theorem countBelow_union {A B : Set ℕ} (h : Disjoint A B) (N : ℕ) :
    countBelow (A ∪ B) N = countBelow A N + countBelow B N := by
  rw [countBelow_eq_sum, countBelow_eq_sum, countBelow_eq_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun n _ => ?_
  by_cases hA : n ∈ A
  · have hB : n ∉ B := Set.disjoint_left.mp h hA
    simp [hA, hB]
  · by_cases hB : n ∈ B <;> simp [hA, hB]

/-- The counting function is monotone in the set. -/
theorem countBelow_mono_left {A B : Set ℕ} (hAB : A ⊆ B) (N : ℕ) :
    countBelow A N ≤ countBelow B N := by
  have h := countBelow_union (Set.disjoint_sdiff_right (s := A) (t := B)) N
  rw [Set.union_sdiff_cancel hAB] at h
  rw [h]
  exact Nat.le_add_right _ _

/-- `|ℕ ∩ {0, …, N - 1}| = N`. -/
theorem countBelow_univ (N : ℕ) : countBelow Set.univ N = N := by
  simp [countBelow]

/-- A density, when it exists, is the value of `dens`. -/
theorem HasDensity.dens_eq {A : Set ℕ} {α : ℝ} (h : HasDensity A α) : dens A = α :=
  h.limUnder_eq

/-- Densities are unique. -/
theorem HasDensity.unique {A : Set ℕ} {α β : ℝ} (h₁ : HasDensity A α) (h₂ : HasDensity A β) :
    α = β :=
  h₁.dens_eq.symm.trans h₂.dens_eq

/-- If some density exists, then `dens A` is a density of `A`. -/
theorem HasDensity.hasDensity_dens {A : Set ℕ} {α : ℝ} (h : HasDensity A α) :
    HasDensity A (dens A) := by
  rw [h.dens_eq]
  exact h

/-- The empty set has density `0`. -/
theorem hasDensity_empty : HasDensity ∅ 0 := by
  simp only [HasDensity, countBelow_empty, Nat.cast_zero, zero_div]
  exact tendsto_const_nhds

/-- `|{0, …, N - 1}| / N → 1`. -/
theorem tendsto_natCast_div_self :
    Tendsto (fun N : ℕ => (N : ℝ) / N) atTop (𝓝 1) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with N hN
  rw [div_self (by positivity)]

/-- The set `ℕ` has density `1`. -/
theorem hasDensity_univ : HasDensity Set.univ 1 := by
  simp only [HasDensity, countBelow_univ]
  exact tendsto_natCast_div_self

/-- Densities of disjoint sets add up. -/
theorem HasDensity.union {A B : Set ℕ} {α β : ℝ} (hd : Disjoint A B) (hA : HasDensity A α)
    (hB : HasDensity B β) : HasDensity (A ∪ B) (α + β) := by
  refine (Tendsto.add hA hB).congr fun N => ?_
  rw [countBelow_union hd, Nat.cast_add, add_div]

/-- The complement of a set of density `α` has density `1 - α`. -/
theorem HasDensity.compl {A : Set ℕ} {α : ℝ} (hA : HasDensity A α) :
    HasDensity Aᶜ (1 - α) := by
  refine (Tendsto.sub tendsto_natCast_div_self hA).congr fun N => ?_
  have h := countBelow_union (disjoint_compl_right (a := A)) N
  rw [Set.union_compl_self, countBelow_univ] at h
  have h' : (N : ℝ) = countBelow A N + countBelow Aᶜ N := by exact_mod_cast h
  rw [← sub_div]
  congr 1
  linarith

/-- Densities are nonnegative. -/
theorem HasDensity.nonneg {A : Set ℕ} {α : ℝ} (h : HasDensity A α) : 0 ≤ α :=
  ge_of_tendsto' h fun _ => by positivity

/-- Densities are monotone. -/
theorem HasDensity.mono {A B : Set ℕ} {α β : ℝ} (hAB : A ⊆ B) (hA : HasDensity A α)
    (hB : HasDensity B β) : α ≤ β :=
  le_of_tendsto_of_tendsto' hA hB fun N => by
    gcongr
    exact countBelow_mono_left hAB N

/-- Densities are at most `1`. -/
theorem HasDensity.le_one {A : Set ℕ} {α : ℝ} (h : HasDensity A α) : α ≤ 1 :=
  h.mono (Set.subset_univ A) hasDensity_univ

/-- Densities of finitely many pairwise disjoint sets add up. -/
theorem hasDensity_biUnion {ι : Type*} (s : Finset ι) (A : ι → Set ℕ) (α : ι → ℝ)
    (hd : (s : Set ι).PairwiseDisjoint A) (h : ∀ i ∈ s, HasDensity (A i) (α i)) :
    HasDensity (⋃ i ∈ s, A i) (∑ i ∈ s, α i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hasDensity_empty
  | @insert a s ha ih =>
    rw [Finset.set_biUnion_insert, Finset.sum_insert ha]
    refine (h a (mem_insert_self a s)).union ?_
      (ih (hd.subset (by simp)) fun i hi => h i (mem_insert_of_mem hi))
    refine Set.disjoint_iUnion₂_right.mpr fun i hi => ?_
    exact hd (by simp) (by simp [hi]) (by rintro rfl; exact ha hi)

/-- If `|u N - v N| ≤ C` and `v N / N → L`, then `u N / N → L`. -/
theorem tendsto_div_of_abs_sub_le {u v : ℕ → ℝ} {L C : ℝ}
    (hv : Tendsto (fun N : ℕ => v N / N) atTop (𝓝 L)) (h : ∀ N, |u N - v N| ≤ C) :
    Tendsto (fun N : ℕ => u N / N) atTop (𝓝 L) := by
  have h0 : Tendsto (fun N : ℕ => (u N - v N) / N) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le
      (tendsto_const_div_atTop_nhds_zero_nat (-C)) (tendsto_const_div_atTop_nhds_zero_nat C)
      (fun N => ?_) (fun N => ?_)
    · obtain ⟨h1, _⟩ := abs_le.mp (h N)
      exact div_le_div_of_nonneg_right h1 (Nat.cast_nonneg N)
    · obtain ⟨_, h2⟩ := abs_le.mp (h N)
      exact div_le_div_of_nonneg_right h2 (Nat.cast_nonneg N)
  have h1 := hv.add h0
  rw [add_zero] at h1
  refine h1.congr fun N => ?_
  ring

/-- Lower bound used in `tendsto_natCast_div_div`. -/
theorem one_div_sub_le_natCast_div_div {b N : ℕ} (hb : 0 < b) (hN : 0 < N) :
    1 / (b : ℝ) - 1 / N ≤ ((N / b : ℕ) : ℝ) / N := by
  have key : (N : ℝ) ≤ b * ((N / b : ℕ) : ℝ) + b := by
    have h1 := Nat.div_add_mod N b
    have h2 := Nat.mod_lt N hb
    exact_mod_cast (by omega : N ≤ b * (N / b) + b)
  have hb' : (0 : ℝ) < b := by exact_mod_cast hb
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  rw [div_sub_div _ _ hb'.ne' hN'.ne', div_le_div_iff₀ (by positivity) hN']
  nlinarith

/-- Upper bound used in `tendsto_natCast_div_div`. -/
theorem natCast_div_div_le {b N : ℕ} (hN : 0 < N) :
    ((N / b : ℕ) : ℝ) / N ≤ 1 / (b : ℝ) := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  rw [div_le_iff₀ hN', one_div_mul_eq_div]
  exact Nat.cast_div_le

/-- `⌊N / b⌋ / N → 1 / b`. -/
theorem tendsto_natCast_div_div {b : ℕ} (hb : 0 < b) :
    Tendsto (fun N : ℕ => ((N / b : ℕ) : ℝ) / N) atTop (𝓝 (1 / (b : ℝ))) := by
  have hlow : Tendsto (fun N : ℕ => 1 / (b : ℝ) - 1 / N) atTop (𝓝 (1 / (b : ℝ))) := by
    simpa using tendsto_const_nhds.sub (tendsto_const_div_atTop_nhds_zero_nat (1 : ℝ))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_gt_atTop 0] with N hN
    exact one_div_sub_le_natCast_div_div hb hN
  · filter_upwards [eventually_gt_atTop 0] with N hN
    exact natCast_div_div_le hN

/-- If `A` has density `α`, then `|A ∩ {0, …, ⌊N / b⌋ - 1}| / N → α / b`. -/
theorem HasDensity.comp_div {A : Set ℕ} {α : ℝ} {b : ℕ} (hb : 0 < b) (hA : HasDensity A α) :
    Tendsto (fun N : ℕ => (countBelow A (N / b) : ℝ) / N) atTop (𝓝 (α / b)) := by
  have h1 : Tendsto (fun N : ℕ => (countBelow A (N / b) : ℝ) / (N / b : ℕ)) atTop (𝓝 α) :=
    hA.comp (Nat.tendsto_div_const_atTop hb.ne')
  have h2 := h1.mul (tendsto_natCast_div_div hb)
  rw [mul_one_div] at h2
  refine h2.congr fun N => ?_
  rcases Nat.eq_zero_or_pos (N / b) with h | h
  · simp [h]
  · have hq : ((N / b : ℕ) : ℝ) ≠ 0 := by positivity
    rw [div_mul_div_comm, mul_comm (countBelow A (N / b) : ℝ), mul_div_mul_left _ _ hq]

/-- The set `{n : (n mod b) ∈ I and ⌊n / b⌋ ∈ A}` of numbers `n = b u + i` with `i ∈ I`
and `u ∈ A`. -/
def resSet (b : ℕ) (I : Finset ℕ) (A : Set ℕ) : Set ℕ := {n | n % b ∈ I ∧ n / b ∈ A}

/-- Membership in `resSet`. -/
@[simp] theorem mem_resSet {b n : ℕ} {I : Finset ℕ} {A : Set ℕ} :
    n ∈ resSet b I A ↔ n % b ∈ I ∧ n / b ∈ A :=
  Iff.rfl

/-- `resSet` with disjoint residue sets are disjoint. -/
theorem disjoint_resSet {b : ℕ} {I J : Finset ℕ} (A B : Set ℕ) (h : Disjoint I J) :
    Disjoint (resSet b I A) (resSet b J B) :=
  Set.disjoint_left.mpr fun _ ⟨hI, _⟩ ⟨hJ, _⟩ => Finset.disjoint_left.mp h hI hJ

/-- `resSet` with no residues is empty. -/
@[simp] theorem resSet_empty (b : ℕ) (A : Set ℕ) : resSet b ∅ A = ∅ := by
  ext n
  simp

variable {b : ℕ} {I : Finset ℕ} {A : Set ℕ}

open Classical in
/-- The block `{b M, …, b M + b - 1}` contributes `|I|` or `0` elements to `resSet b I A`. -/
theorem countBelow_resSet_block (hI : I ⊆ range b) (M : ℕ) :
    countBelow (resSet b I A) (b * M + b) =
      countBelow (resSet b I A) (b * M) + if M ∈ A then I.card else 0 := by
  rw [countBelow_add]
  congr 1
  have hcongr : countBelow {i | b * M + i ∈ resSet b I A} b =
      countBelow {i | i ∈ (I : Set ℕ) ∧ M ∈ A} b := by
    refine countBelow_congr fun i hi => ?_
    obtain ⟨h1, h2⟩ := div_mod_of_eq (b := b) (n := b * M + i) hi rfl
    simp only [Set.mem_ofPred_eq, mem_resSet, h1, h2, Finset.mem_coe]
  rw [hcongr]
  split_ifs with hM
  · have hset : {i | i ∈ (I : Set ℕ) ∧ M ∈ A} = (I : Set ℕ) := by
      ext i
      simp [hM]
    rw [hset]
    exact countBelow_coe_finset hI
  · have hset : {i | i ∈ (I : Set ℕ) ∧ M ∈ A} = ∅ := by
      ext i
      simp [hM]
    rw [hset, countBelow_empty]

/-- Exact count on multiples of `b`: `|resSet b I A ∩ [0, b M)| = |I| · |A ∩ [0, M)|`. -/
theorem countBelow_resSet_mul (hI : I ⊆ range b) (M : ℕ) :
    countBelow (resSet b I A) (b * M) = I.card * countBelow A M := by
  induction M with
  | zero => simp
  | succ M ih =>
    rw [mul_add_one, countBelow_resSet_block hI, ih, countBelow_succ]
    split_ifs <;> ring

/-- The count of `resSet b I A` differs from `|I| · |A ∩ [0, ⌊N / b⌋)|` by at most `b`. -/
theorem abs_countBelow_resSet_sub_le (hb : 0 < b) (hI : I ⊆ range b) (N : ℕ) :
    |(countBelow (resSet b I A) N : ℝ) - I.card * countBelow A (N / b)| ≤ b := by
  have hN := Nat.div_add_mod N b
  have hlt := Nat.mod_lt N hb
  have h1 := countBelow_resSet_mul (A := A) hI (N / b)
  have h2 : countBelow (resSet b I A) (b * (N / b)) ≤ countBelow (resSet b I A) N :=
    countBelow_mono_right _ (by omega)
  have h3 : countBelow (resSet b I A) N ≤ countBelow (resSet b I A) (b * (N / b)) + b := by
    calc countBelow (resSet b I A) N
        = countBelow (resSet b I A) (b * (N / b) + N % b) := by rw [hN]
      _ ≤ countBelow (resSet b I A) (b * (N / b)) + N % b := countBelow_add_le _ _ _
      _ ≤ countBelow (resSet b I A) (b * (N / b)) + b := by omega
  rw [h1] at h2 h3
  have h2' : ((I.card * countBelow A (N / b) : ℕ) : ℝ) ≤ countBelow (resSet b I A) N := by
    exact_mod_cast h2
  have h3' :
      (countBelow (resSet b I A) N : ℝ) ≤ ((I.card * countBelow A (N / b) : ℕ) : ℝ) + b := by
    exact_mod_cast h3
  push_cast at h2' h3'
  rw [abs_le]
  constructor <;> linarith [(Nat.cast_nonneg b : (0 : ℝ) ≤ b)]

/-- Proof of Eq. (2.2): if `A` has density `α` and `I ⊆ {0, …, b - 1}`, then the set of
`n = b u + i` with `u ∈ A`, `i ∈ I` has density `|I| α / b`. -/
theorem hasDensity_resSet {α : ℝ} (hb : 0 < b) (hI : I ⊆ range b) (hA : HasDensity A α) :
    HasDensity (resSet b I A) (I.card * α / b) := by
  have hv : Tendsto (fun N : ℕ => ((I.card : ℝ) * countBelow A (N / b)) / N) atTop
      (𝓝 (I.card * α / b)) := by
    have h := (hA.comp_div hb).const_mul (I.card : ℝ)
    rw [← mul_div_assoc] at h
    refine h.congr fun N => ?_
    rw [mul_div_assoc]
  exact tendsto_div_of_abs_sub_le (u := fun N => (countBelow (resSet b I A) N : ℝ)) hv
    (abs_countBelow_resSet_sub_le hb hI)

end Papers.arxiv_2612_12249
