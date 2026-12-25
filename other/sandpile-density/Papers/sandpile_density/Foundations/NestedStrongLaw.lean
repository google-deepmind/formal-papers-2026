module

/-
Copyright (c) 2026 Ahmed Bou-Rabee, Samuil Petkov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ahmed Bou-Rabee, Samuil Petkov
-/

/- Source paper attribution (adapted work):
Foundational lattice, bond percolation, ergodicity, and Abelian sandpile definitions
and lemmas adapted from Ahmed Bou-Rabee, "The sandpile on the supercritical percolation
cluster" (Apache-2.0),
https://github.com/nitromannitol/Sandpile-Percolation-Ball/tree/bdd562e88db5bf18f57a774aa02834962936cec7,
for the standalone formalization of Samuil Petkov, "Explicit Density Bounds for a
Single-Source Sandpile on the Infinite Percolation Cluster",
Hexagon 2612.02621v1 (2026), https://hexagonmath.org/2612.02621v1, CC BY 4.0.
-/

public import Mathlib.Data.List.GetD
public import Mathlib.Probability.StrongLaw

/-!
# The strong law of large numbers along an increasing family of finite sets

Let `S 0 ⊆ S 1 ⊆ ⋯` be finite sets whose cardinalities tend to infinity, and let `X x`, for `x`
in their union, be pairwise independent real random variables with a common integrable law.
Then almost surely the averages `|S n|⁻¹ ∑_{x ∈ S n} X x` converge to the common mean.

This follows from the strong law of large numbers for sequences. The union is enumerated by
listing first the elements of `S 0`, then those of `S 1 \ S 0`, and so on (`shellList`). Each sum
over `S n` is then a partial sum of the enumerated sequence, of length `|S n|`.
-/

namespace Papers.sandpile_density

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology Finset

open scoped Function

namespace SandpileBall

variable {α : Type*} [DecidableEq α]

/-- The enumeration of an increasing sequence of finite sets: the list for `n + 1` extends the
list for `n` by the elements of `S (n + 1) \ S n`. -/
noncomputable def shellList (S : ℕ → Finset α) : ℕ → List α
  | 0 => (S 0).toList
  | n + 1 => shellList S n ++ (S (n + 1) \ S n).toList

variable {S : ℕ → Finset α}

lemma mem_shellList (hS : Monotone S) (n : ℕ) {x : α} : x ∈ shellList S n ↔ x ∈ S n := by
  induction n with
  | zero => simp [shellList]
  | succ n ih =>
    simp only [shellList, List.mem_append, ih, Finset.mem_toList, Finset.mem_sdiff]
    have hsub := hS (Nat.le_succ n)
    constructor
    · rintro (h | ⟨h, -⟩)
      exacts [hsub h, h]
    · intro h
      by_cases h' : x ∈ S n
      exacts [Or.inl h', Or.inr ⟨h, h'⟩]

lemma nodup_shellList (hS : Monotone S) (n : ℕ) : (shellList S n).Nodup := by
  induction n with
  | zero => exact Finset.nodup_toList _
  | succ n ih =>
    refine ih.append (Finset.nodup_toList _) fun x hx hx' => ?_
    rw [Finset.mem_toList, Finset.mem_sdiff] at hx'
    exact hx'.2 ((mem_shellList hS n).1 hx)

lemma shellList_prefix {m n : ℕ} (hmn : m ≤ n) : shellList S m <+: shellList S n := by
  induction n, hmn using Nat.le_induction with
  | base => exact List.prefix_refl _
  | succ n _ ih => exact ih.trans (List.prefix_append _ _)

lemma toFinset_shellList (hS : Monotone S) (n : ℕ) : (shellList S n).toFinset = S n := by
  ext x
  rw [List.mem_toFinset, mem_shellList hS]

lemma length_shellList (hS : Monotone S) (n : ℕ) : (shellList S n).length = (S n).card := by
  rw [← List.toFinset_card_of_nodup (nodup_shellList hS n), toFinset_shellList hS]

/-- Two lists of the enumeration agree at every index where both are defined. -/
lemma getD_shellList_eq (hS : Monotone S) (a : α) {m n i : ℕ} (him : i < (S m).card)
    (hin : i < (S n).card) : (shellList S m).getD i a = (shellList S n).getD i a := by
  rw [← length_shellList hS] at him hin
  rw [List.getD_eq_getElem _ _ him, List.getD_eq_getElem _ _ hin]
  rcases le_total m n with h | h
  · exact (shellList_prefix h).getElem him
  · exact ((shellList_prefix h).getElem hin).symm

omit [DecidableEq α] in
lemma sum_range_getD {M : Type*} [AddCommMonoid M] (f : α → M) (a : α) :
    ∀ l : List α, ∑ i ∈ range l.length, f (l.getD i a) = (l.map f).sum
  | [] => by simp
  | b :: l => by
    rw [List.length_cons, sum_range_succ', List.map_cons, List.sum_cons, add_comm]
    simp only [List.getD_cons_succ, List.getD_cons_zero, sum_range_getD f a l]

/-- The sum over `S n` is the sum over the first `|S n|` terms of the enumeration. -/
lemma sum_eq_sum_range_shellList {M : Type*} [AddCommMonoid M] (hS : Monotone S) (f : α → M)
    (a : α) (n : ℕ) : ∑ x ∈ S n, f x = ∑ i ∈ range (S n).card, f ((shellList S n).getD i a) := by
  rw [← length_shellList hS, sum_range_getD, ← List.sum_toFinset _ (nodup_shellList hS n),
    toFinset_shellList hS]

omit [DecidableEq α] in
/-- Strong law of large numbers along an increasing family of finite sets. If the finite
sets `S n` increase, `|S n| → ∞`, and the random variables `X x`, `x ∈ ⋃ S n`, are pairwise
independent with the law of an integrable `Y`, then almost surely the averages of `X x` over
`S n` converge to `𝔼[Y]`. -/
theorem ae_tendsto_average_of_monotone {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    (hS : Monotone S) (hcard : Tendsto (fun n => (S n).card) atTop atTop) {X : α → Ω → ℝ}
    {Y : Ω → ℝ} (hY : Integrable Y μ)
    (hindep : ∀ n, ∀ x ∈ S n, ∀ y ∈ S n, x ≠ y → IndepFun (X x) (X y) μ)
    (hident : ∀ n, ∀ x ∈ S n, IdentDistrib (X x) Y μ μ) :
    ∀ᵐ ω ∂μ, Tendsto (fun n => ((S n).card : ℝ)⁻¹ * ∑ x ∈ S n, X x ω) atTop
      (𝓝 (∫ ω, Y ω ∂μ)) := by
  classical
  have hex : ∀ i, ∃ n, i < (S n).card := fun i => (hcard.eventually_gt_atTop i).exists
  obtain ⟨n₀, hn₀⟩ := hex 0
  obtain ⟨a, -⟩ := Finset.card_pos.1 hn₀
  choose N hN using hex
  -- the enumeration of `⋃ S n`
  set e : ℕ → α := fun i => (shellList S (N i)).getD i a with he
  have he_eq : ∀ {n i}, i < (S n).card → e i = (shellList S n).getD i a :=
    fun hi => getD_shellList_eq hS a (hN _) hi
  have he_mem : ∀ {n i}, i < (S n).card → e i ∈ S n := by
    intro n i hi
    rw [he_eq hi, List.getD_eq_getElem _ _ (by rwa [length_shellList hS]), ← mem_shellList hS]
    exact List.getElem_mem _
  have he_inj : ∀ {n i j}, i < (S n).card → j < (S n).card → e i = e j → i = j := by
    intro n i j hi hj hij
    rw [he_eq hi, he_eq hj, List.getD_eq_getElem _ _ (by rwa [length_shellList hS]),
      List.getD_eq_getElem _ _ (by rwa [length_shellList hS])] at hij
    exact (nodup_shellList hS n).getElem_inj_iff.1 hij
  have hident' : ∀ i, IdentDistrib (X (e i)) (X (e 0)) μ μ := fun i =>
    (hident _ _ (he_mem (hN i))).trans (hident _ _ (he_mem (hN 0))).symm
  have hint : Integrable (X (e 0)) μ := (hident _ _ (he_mem (hN 0))).integrable_iff.2 hY
  have hindep' : Pairwise ((· ⟂ᵢ[μ] ·) on fun i => X (e i)) := by
    intro i j hij
    have hi : i < (S (max (N i) (N j))).card :=
      (hN i).trans_le (card_le_card (hS (le_max_left _ _)))
    have hj : j < (S (max (N i) (N j))).card :=
      (hN j).trans_le (card_le_card (hS (le_max_right _ _)))
    exact hindep _ _ (he_mem hi) _ (he_mem hj) fun h => hij (he_inj hi hj h)
  have hlim := strong_law_ae (fun i => X (e i)) hint hindep' hident'
  rw [(hident _ _ (he_mem (hN 0))).integral_eq] at hlim
  filter_upwards [hlim] with ω hω
  refine (hω.comp hcard).congr fun n => ?_
  simp only [Function.comp_apply, smul_eq_mul]
  rw [sum_eq_sum_range_shellList hS (fun x => X x ω) a n]
  congr 1
  exact sum_congr rfl fun i hi => by rw [he_eq (mem_range.1 hi)]

end SandpileBall

end

end Papers.sandpile_density
