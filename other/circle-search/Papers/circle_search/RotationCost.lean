module

/-
Copyright (c) 2026 Samuil Petkov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuil Petkov
-/

/- Source paper attribution (adapted work):
Samuil Petkov, "Why Thirds Cost More Than Quarters in Search on a Circle",
Hexagon 2612.05288v1 (2026), https://hexagonmath.org/2612.05288v1, CC BY 4.0.
Adapted from https://github.com/SamPetkov/circle-search/tree/c328901d24a212e05a3e06dbf5cebd93ecfb167e
-/

public import Mathlib
public import Papers.circle_search.RotationRanks
public import Papers.circle_search.BatchCapacity

/-!
# RotationCost

Part of the Lean 4 formalization of `other/circle-search` (Hexagon `2612.05288v1`).
-/

namespace Papers.circle_search

@[expose] public section

/-!
# Rotation-Word Search Cost `D_r(N, α)` and Exact Rank-Search Reduction

Formalizes the deterministic multi-round search cost `D_r(N, α)` from
Samuil Petkov, *Why Thirds Cost More Than Quarters in Search on a Circle*,
and establishes its exact link to finite cyclic rank-arc search and ordered-search
capacity (`BatchCapacity.capacity`):

1. Exact deterministic rotation-word search trees (`WordSearchTree`) and least cost
   `rotationCost r N α` (`D_r(N, α)`), with existence of an optimal strategy for `r ≥ 1`.
2. Finite cyclic rank-arc search trees (`RankSearchTree`) and exact equivalence with
   `WordSearchTree` via `RotationRanks`.
3. Single-run capacity lower and upper bounds on any cyclic run of length `L ≤ ⌊Nα⌋₊ + 1`
   via `BatchCapacity.lower_bound_ordered_search` and `BatchCapacity.upper_bound_ordered_search`.
4. Empty-round elimination (`exists_nonempty_first_batch`), the first-round gap-covering
   lower bound (`first_batch_endpoints_cover`), and the covering-batch upper bound
   (`rotationCost_le_of_covering_batch`).
-/

namespace RotationCost

open RotationRanks BatchCapacity

/-! ## Section 1: Elementary Helpers -/

private lemma decide_eq_of_iff {P Q : Prop} [Decidable P] [Decidable Q] (h : P ↔ Q) :
    decide P = decide Q := by
  by_cases hp : P
  · rw [decide_eq_true_iff.mpr hp, decide_eq_true_iff.mpr (h.mp hp)]
  · rw [decide_eq_false_iff_not.mpr hp, decide_eq_false_iff_not.mpr (fun hq => hp (h.mpr hq))]

private lemma bool_const_of_no_change {f : ℕ → Bool} {a b : ℕ} (hab : a ≤ b)
    (hno : ∀ t : ℕ, a ≤ t → t < b → f t = f (t + 1)) : f a = f b := by
  induction b with
  | zero =>
    have ha : a = 0 := by omega
    rw [ha]
  | succ k ih =>
    by_cases h : a ≤ k
    · rw [ih h (fun t ht1 ht2 => hno t ht1 (by omega)), hno k h (by omega)]
    · have ha : a = k + 1 := by omega
      rw [ha]

private lemma bool_cut_of_at_most_one_change (f : ℕ → Bool) (L : ℕ)
    (h1 : ∀ m₁ m₂ : ℕ, m₁ + 1 < L → m₂ + 1 < L →
      f m₁ ≠ f (m₁ + 1) → f m₂ ≠ f (m₂ + 1) → m₁ = m₂) :
    ∃ (c : ℕ) (flip : Bool), ∀ m < L, f m = xor flip (decide (m < c)) := by
  by_cases hchg : ∃ m₀ : ℕ, m₀ + 1 < L ∧ f m₀ ≠ f (m₀ + 1)
  · rcases hchg with ⟨m₀, hm₀, hne⟩
    refine ⟨m₀ + 1, !(f 0), ?_⟩
    have hleft : ∀ m ≤ m₀, f m = f 0 := by
      intro m hm
      symm
      apply bool_const_of_no_change (Nat.zero_le m)
      intro t _ htm
      by_contra hdiff
      have := h1 t m₀ (by omega) hm₀ hdiff hne
      omega
    have hm₀_eq : f m₀ = f 0 := hleft m₀ le_rfl
    have hsucc_eq : f (m₀ + 1) = !(f 0) := by
      rw [hm₀_eq] at hne
      cases hf0 : f 0 <;> cases hf1 : f (m₀ + 1) <;> simp_all
    intro m hmL
    by_cases hlt : m < m₀ + 1
    · rw [decide_eq_true_iff.mpr hlt, hleft m (by omega)]
      cases f 0 <;> rfl
    · rw [decide_eq_false_iff_not.mpr hlt]
      have hright : f (m₀ + 1) = f m := by
        apply bool_const_of_no_change (by omega)
        intro t ht1 ht2
        by_contra hdiff
        have := h1 m₀ t hm₀ (by omega) hne hdiff
        omega
      rw [← hright, hsucc_eq]
      cases f 0 <;> rfl
  · refine ⟨0, f 0, ?_⟩
    intro m hmL
    have hconst : f 0 = f m := by
      apply bool_const_of_no_change (Nat.zero_le m)
      intro t _ htm
      by_contra hdiff
      exact hchg ⟨t, by omega, hdiff⟩
    rw [← hconst, decide_eq_false_iff_not.mpr (Nat.not_lt_zero m)]
    cases f 0 <;> rfl

/-! ## Section 2: Rotation-Word Search Model and `D_r(N, α)` -/

/-- Deterministic multi-round search tree querying height-change bits `w_i(x)` of a
length-`(N - 1)` rotation word. -/
inductive WordSearchTree (N : ℕ) : Type
  | leaf (guess : Fin (N - 1) → ℤ) : WordSearchTree N
  | batch (k : ℕ) (queries : Fin k → Fin (N - 1))
      (next : (Fin k → ℤ) → WordSearchTree N) : WordSearchTree N

/-- Output word produced by `t` for slope `α` and intercept `x`. -/
noncomputable def evalWord {N : ℕ} : WordSearchTree N → ℝ → ℝ → (Fin (N - 1) → ℤ)
  | .leaf g, _, _ => g
  | .batch _ qs next, α, x => evalWord (next (fun j => wordBit α (qs j).val x)) α x

/-- Number of rounds used by `t` on `(α, x)`. -/
noncomputable def roundsOnWord {N : ℕ} : WordSearchTree N → ℝ → ℝ → ℕ
  | .leaf _, _, _ => 0
  | .batch _ qs next, α, x => 1 + roundsOnWord (next (fun j => wordBit α (qs j).val x)) α x

/-- Total number of questions asked by `t` along the branch of `(α, x)`. -/
noncomputable def costOnWord {N : ℕ} : WordSearchTree N → ℝ → ℝ → ℕ
  | .leaf _, _, _ => 0
  | .batch k qs next, α, x => k + costOnWord (next (fun j => wordBit α (qs j).val x)) α x

/-- `t` recovers the full rotation word for every intercept `x ∈ [0, 1)` in at most `r` rounds
and worst-case query cost at most `d`. -/
def SolvesRotationWord (N : ℕ) (α : ℝ) (r d : ℕ) (t : WordSearchTree N) : Prop :=
  ∀ x ∈ Set.Ico (0 : ℝ) 1,
    evalWord t α x = rotationWord N α x ∧
    roundsOnWord t α x ≤ r ∧
    costOnWord t α x ≤ d

/-- The manuscript's deterministic multi-round search cost `D_r(N, α)`. -/
noncomputable def rotationCost (r N : ℕ) (α : ℝ) : ℕ :=
  sInf { d : ℕ | ∃ t : WordSearchTree N, SolvesRotationWord N α r d t }

/-- Trivial one-round strategy querying all `N - 1` bits in parallel. -/
def allBitsTree (N : ℕ) : WordSearchTree N :=
  .batch (N - 1) id (fun v => .leaf v)

theorem allBitsTree_solves (N : ℕ) (α : ℝ) {r : ℕ} (hr : 1 ≤ r) :
    SolvesRotationWord N α r (N - 1) (allBitsTree N) := by
  intro x _
  refine ⟨?_, ?_, ?_⟩
  · funext i
    rfl
  · simp [allBitsTree, roundsOnWord, hr]
  · simp [allBitsTree, costOnWord]

theorem rotationCost_le_of_solves {N r d : ℕ} {α : ℝ} {t : WordSearchTree N}
    (ht : SolvesRotationWord N α r d t) : rotationCost r N α ≤ d :=
  Nat.sInf_le ⟨t, ht⟩

theorem exists_optimal_word_strategy (N : ℕ) (α : ℝ) {r : ℕ} (hr : 1 ≤ r) :
    ∃ t : WordSearchTree N, SolvesRotationWord N α r (rotationCost r N α) t :=
  Nat.sInf_mem (show Set.Nonempty { d : ℕ | ∃ t : WordSearchTree N,
    SolvesRotationWord N α r d t } from ⟨N - 1, allBitsTree N, allBitsTree_solves N α hr⟩)

theorem rotationCost_le_iff (N : ℕ) (α : ℝ) {r : ℕ} (hr : 1 ≤ r) (d : ℕ) :
    rotationCost r N α ≤ d ↔ ∃ t : WordSearchTree N, SolvesRotationWord N α r d t := by
  constructor
  · intro hle
    rcases exists_optimal_word_strategy N α hr with ⟨t, ht⟩
    refine ⟨t, fun x hx => ?_⟩
    rcases ht x hx with ⟨he, hro, hco⟩
    exact ⟨he, hro, le_trans hco hle⟩
  · rintro ⟨t, ht⟩
    exact rotationCost_le_of_solves ht

theorem rotationCost_le_pred (N : ℕ) (α : ℝ) {r : ℕ} (hr : 1 ≤ r) :
    rotationCost r N α ≤ N - 1 :=
  rotationCost_le_of_solves (allBitsTree_solves N α hr)

/-! ## Section 3: Finite Cyclic Rank-Arc Search and Exact Reduction -/

/-- Deterministic multi-round search tree on cell ranks `Fin N` using rotation rank arcs. -/
inductive RankSearchTree (N : ℕ) : Type
  | leaf (guess : Fin N) : RankSearchTree N
  | batch (k : ℕ) (queries : Fin k → Fin (N - 1))
      (next : (Fin k → Bool) → RankSearchTree N) : RankSearchTree N

/-- Boolean answer vector of rank `r` to a batch of rotation tests `qs`. -/
noncomputable def rankAnswerBatch (N : ℕ) (α : ℝ) {k : ℕ}
    (qs : Fin k → Fin (N - 1)) (r : Fin N) : Fin k → Bool :=
  fun j => decide (inCyclicRankArc (testStartRank N α (qs j)) (testEndRank N α (qs j)) r)

/-- Auxiliary definition `evalRank` in `RotationCost`. -/
noncomputable def evalRank {N : ℕ} (α : ℝ) : RankSearchTree N → Fin N → Fin N
  | .leaf g, _ => g
  | .batch _ qs next, r => evalRank α (next (rankAnswerBatch N α qs r)) r

/-- Auxiliary definition `roundsOnRank` in `RotationCost`. -/
noncomputable def roundsOnRank {N : ℕ} (α : ℝ) : RankSearchTree N → Fin N → ℕ
  | .leaf _, _ => 0
  | .batch _ qs next, r => 1 + roundsOnRank α (next (rankAnswerBatch N α qs r)) r

/-- Auxiliary definition `costOnRank` in `RotationCost`. -/
noncomputable def costOnRank {N : ℕ} (α : ℝ) : RankSearchTree N → Fin N → ℕ
  | .leaf _, _ => 0
  | .batch k qs next, r => k + costOnRank α (next (rankAnswerBatch N α qs r)) r

/-- `t` identifies every rank in `S ⊆ Fin N` within `u` rounds and cost `d`. -/
def SolvesRankOn {N : ℕ} (α : ℝ) (S : Set (Fin N)) (u d : ℕ) (t : RankSearchTree N) : Prop :=
  ∀ r ∈ S, evalRank α t r = r ∧ roundsOnRank α t r ≤ u ∧ costOnRank α t r ≤ d

/-- `t` identifies all `N` cell ranks within `u` rounds and cost `d`. -/
def SolvesRank (N : ℕ) (α : ℝ) (u d : ℕ) (t : RankSearchTree N) : Prop :=
  ∀ r : Fin N, evalRank α t r = r ∧ roundsOnRank α t r ≤ u ∧ costOnRank α t r ≤ d

open Classical in
private noncomputable def wordToRankTree {N : ℕ} (hN : 0 < N) (α : ℝ) (hα : Irrational α) :
    WordSearchTree N → RankSearchTree N
  | .leaf g =>
      if h : ∃ r : Fin N, cellWord N α hα r = g then .leaf (Classical.choose h)
      else .leaf ⟨0, hN⟩
  | .batch k qs next =>
      .batch k qs (fun v =>
        wordToRankTree hN α hα (next (fun j => if v j then (1 : ℤ) else 0)))

private noncomputable def rankToWordTree {N : ℕ} (α : ℝ) (hα : Irrational α) :
    RankSearchTree N → WordSearchTree N
  | .leaf r => .leaf (cellWord N α hα r)
  | .batch k qs next =>
      .batch k qs (fun v =>
        rankToWordTree α hα (next (fun j => decide (v j = 1))))

private lemma cellWord_eq_bool_int {N : ℕ} {α : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hα : Irrational α) (i : Fin (N - 1)) (r : Fin N) :
    (if decide (inCyclicRankArc (testStartRank N α i) (testEndRank N α i) r)
      then (1 : ℤ) else 0) = wordBit α i.val (sortedCut N α hα r) := by
  have hiff := cellWord_eq_one_iff_inCyclicRankArc N hα0 hα1 hα i r
  change wordBit α i.val (sortedCut N α hα r) = 1 ↔ _ at hiff
  by_cases h : inCyclicRankArc (testStartRank N α i) (testEndRank N α i) r
  · rw [decide_eq_true_iff.mpr h, ite_eq_left rfl]
    exact (hiff.mpr h).symm
  · rw [decide_eq_false_iff_not.mpr h, ite_eq_right (by decide)]
    rcases wordBit_eq_zero_or_one hα0 hα1 i.val (sortedCut N α hα r) with h0 | h1
    · exact h0.symm
    · exact False.elim (h (hiff.mp h1))

private lemma wordToRankTree_sim {N : ℕ} (hN : 0 < N) {α : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hα : Irrational α)
    (t : WordSearchTree N) (r : Fin N) :
    (evalWord t α (sortedCut N α hα r) = cellWord N α hα r →
      evalRank α (wordToRankTree hN α hα t) r = r) ∧
    roundsOnRank α (wordToRankTree hN α hα t) r = roundsOnWord t α (sortedCut N α hα r) ∧
    costOnRank α (wordToRankTree hN α hα t) r = costOnWord t α (sortedCut N α hα r) := by
  induction t with
  | leaf g =>
    refine ⟨?_, ?_, ?_⟩
    · intro hEq
      have hex : ∃ r' : Fin N, cellWord N α hα r' = g := ⟨r, hEq.symm⟩
      simp only [wordToRankTree, dite_eq_left hex, evalRank]
      exact cellWord_injective N hα ((Classical.choose_spec hex).trans hEq)
    · simp only [wordToRankTree]
      split_ifs <;> rfl
    · simp only [wordToRankTree]
      split_ifs <;> rfl
  | batch k qs next ih =>
    have hvec : (fun j : Fin k => if rankAnswerBatch N α qs r j then (1 : ℤ) else 0) =
        (fun j : Fin k => wordBit α (qs j).val (sortedCut N α hα r)) := by
      funext j
      exact cellWord_eq_bool_int hα0 hα1 hα (qs j) r
    have hrec := ih (fun j => wordBit α (qs j).val (sortedCut N α hα r))
    refine ⟨?_, ?_, ?_⟩
    · intro hEq
      simp only [wordToRankTree, evalRank]
      rw [hvec]
      exact hrec.1 hEq
    · simp only [wordToRankTree, roundsOnRank, roundsOnWord]
      rw [hvec]
      exact congrArg (1 + ·) hrec.2.1
    · simp only [wordToRankTree, costOnRank, costOnWord]
      rw [hvec]
      exact congrArg (k + ·) hrec.2.2

private lemma rankToWordTree_sim {N : ℕ} {α : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hα : Irrational α)
    (t : RankSearchTree N) (r : Fin N) {x : ℝ} (hx : x ∈ cell N α hα r) :
    evalWord (rankToWordTree α hα t) α x = cellWord N α hα (evalRank α t r) ∧
    roundsOnWord (rankToWordTree α hα t) α x = roundsOnRank α t r ∧
    costOnWord (rankToWordTree α hα t) α x = costOnRank α t r := by
  induction t with
  | leaf g =>
    simp [rankToWordTree, evalWord, evalRank, roundsOnWord, roundsOnRank, costOnWord, costOnRank]
  | batch k qs next ih =>
    have hvec : (fun j : Fin k => decide (wordBit α (qs j).val x = 1)) =
        rankAnswerBatch N α qs r := by
      funext j
      exact decide_eq_of_iff (wordBit_eq_one_iff_inCyclicRankArc N hα0 hα1 hα (qs j) r hx)
    have hrec := ih (rankAnswerBatch N α qs r)
    refine ⟨?_, ?_, ?_⟩
    · simp only [rankToWordTree, evalWord, evalRank]
      rw [hvec]
      exact hrec.1
    · simp only [rankToWordTree, roundsOnWord, roundsOnRank]
      rw [hvec]
      exact congrArg (1 + ·) hrec.2.1
    · simp only [rankToWordTree, costOnWord, costOnRank]
      rw [hvec]
      exact congrArg (k + ·) hrec.2.2

/-- Exact equivalence between deterministic rotation-word search on `[0, 1)` and
finite cyclic rank-arc search on `Fin N`. -/
theorem exists_word_strategy_iff_rank {N : ℕ} (hN : 0 < N) {α : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hα : Irrational α) (u d : ℕ) :
    (∃ t : WordSearchTree N, SolvesRotationWord N α u d t) ↔
      (∃ t : RankSearchTree N, SolvesRank N α u d t) := by
  constructor
  · rintro ⟨t, ht⟩
    refine ⟨wordToRankTree hN α hα t, fun r => ?_⟩
    have hx := cell_subset_Ico N hα r (sortedCut_mem_cell N hα r)
    rcases ht (sortedCut N α hα r) hx with ⟨he, hro, hco⟩
    have hsim := wordToRankTree_sim hN hα0 hα1 hα t r
    exact ⟨hsim.1 he, hsim.2.1 ▸ hro, hsim.2.2 ▸ hco⟩
  · rintro ⟨t, ht⟩
    refine ⟨rankToWordTree α hα t, fun x hx => ?_⟩
    let r := cellOf hN hα x hx
    have hcell : x ∈ cell N α hα r := mem_cellOf hN hα hx
    rcases ht r with ⟨he, hro, hco⟩
    have hsim := rankToWordTree_sim hα0 hα1 hα t r hcell
    refine ⟨?_, hsim.2.1 ▸ hro, hsim.2.2 ▸ hco⟩
    rw [hsim.1, he]
    exact (rotationWord_eq_cellWord_of_mem_cell N hα r hcell).symm

theorem rotationCost_le_iff_rank {N : ℕ} (hN : 0 < N) {α : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hα : Irrational α) {r : ℕ} (hr : 1 ≤ r) (d : ℕ) :
    rotationCost r N α ≤ d ↔ ∃ t : RankSearchTree N, SolvesRank N α r d t := by
  rw [rotationCost_le_iff N α hr d, exists_word_strategy_iff_rank hN hα0 hα1 hα r d]

theorem exists_optimal_rank_strategy {N : ℕ} (hN : 0 < N) {α : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hα : Irrational α) {r : ℕ} (hr : 1 ≤ r) :
    ∃ t : RankSearchTree N, SolvesRank N α r (rotationCost r N α) t :=
  (rotationCost_le_iff_rank hN hα0 hα1 hα hr (rotationCost r N α)).mp le_rfl

/-! ## Section 4: Single-Run Capacity Lower and Upper Bounds -/

/-- The `m`-th rank along the cyclic run starting at `r₀`. -/
def runPoint {N : ℕ} (hN : 0 < N) (r₀ : Fin N) (m : ℕ) : Fin N :=
  ⟨(r₀.val + m) % N, Nat.mod_lt _ hN⟩

/-- The cyclic run of `L` consecutive ranks starting at `r₀`. -/
def cyclicRun {N : ℕ} (hN : 0 < N) (r₀ : Fin N) (L : ℕ) : Set (Fin N) :=
  { r : Fin N | ∃ m < L, r = runPoint hN r₀ m }

private lemma runPoint_zero {N : ℕ} (hN : 0 < N) (r₀ : Fin N) :
    runPoint hN r₀ 0 = r₀ := by
  apply Fin.ext
  change (r₀.val + 0) % N = r₀.val
  rw [Nat.add_zero, Nat.mod_eq_of_lt r₀.isLt]

private lemma runPoint_add {N : ℕ} (hN : 0 < N) (r₀ : Fin N) (a b : ℕ) :
    runPoint hN (runPoint hN r₀ a) b = runPoint hN r₀ (a + b) := by
  apply Fin.ext
  change ((r₀.val + a) % N + b) % N = (r₀.val + (a + b)) % N
  rw [Nat.mod_add_mod, add_assoc]

private lemma runPoint_inj {N : ℕ} (hN : 0 < N) (r₀ : Fin N) {m₁ m₂ : ℕ}
    (hm₁ : m₁ < N) (hm₂ : m₂ < N) (h : runPoint hN r₀ m₁ = runPoint hN r₀ m₂) :
    m₁ = m₂ :=
  mod_offset_inj r₀ hm₁ hm₂ (congrArg Fin.val h)

private lemma lt_N_of_le_natFloor_succ {N L : ℕ} (hN : 2 ≤ N) {α : ℝ}
    (hα0 : 0 < α) (hαhalf : α < 1 / 2) (hL : L ≤ ⌊(N : ℝ) * α⌋₊ + 1) : L < N := by
  have h2a := two_mul_natFloor_lt (by omega : 0 < N) hα0 hαhalf
  omega

private noncomputable def testOnRun {N : ℕ} (hN : 0 < N) (α : ℝ)
    (r₀ : Fin N) (i : Fin (N - 1)) (m : ℕ) : Bool :=
  decide (inCyclicRankArc (testStartRank N α i) (testEndRank N α i) (runPoint hN r₀ m))

private lemma testOnRun_at_most_one_change {N : ℕ} (hN : 0 < N) {α : ℝ}
    (hα0 : 0 < α) (hαhalf : α < 1 / 2) (hα : Irrational α)
    (r₀ : Fin N) (L : ℕ) (hL : L ≤ ⌊(N : ℝ) * α⌋₊ + 1) (i : Fin (N - 1))
    {m₁ m₂ : ℕ} (hm₁ : m₁ + 1 < L) (hm₂ : m₂ + 1 < L)
    (hc₁ : testOnRun hN α r₀ i m₁ ≠ testOnRun hN α r₀ i (m₁ + 1))
    (hc₂ : testOnRun hN α r₀ i m₂ ≠ testOnRun hN α r₀ i (m₂ + 1)) :
    m₁ = m₂ := by
  have hα1 : α < 1 := by linarith
  have hconv : ∀ m : ℕ, testOnRun hN α r₀ i m ≠ testOnRun hN α r₀ i (m + 1) →
      cellWord N α hα (runPoint hN r₀ m) i ≠ cellWord N α hα (runPoint hN r₀ (m + 1)) i := by
    intro m hdiff hEq
    apply hdiff
    unfold testOnRun
    apply decide_eq_of_iff
    rw [← cellWord_eq_one_iff_inCyclicRankArc N hα0 hα1 hα i (runPoint hN r₀ m),
        ← cellWord_eq_one_iff_inCyclicRankArc N hα0 hα1 hα i (runPoint hN r₀ (m + 1)), hEq]
  exact test_at_most_one_change_on_run hN hα0 hαhalf hα i r₀ L hL hm₁ hm₂
    (hconv m₁ hc₁) (hconv m₂ hc₂)

private lemma testOnRun_step_ne_iff {N : ℕ} (hN : 0 < N) {α : ℝ} (hα : Irrational α)
    (r₀ : Fin N) (i : Fin (N - 1)) (m : ℕ) :
    testOnRun hN α r₀ i m ≠ testOnRun hN α r₀ i (m + 1) ↔
      runPoint hN r₀ (m + 1) = testStartRank N α i ∨
      runPoint hN r₀ (m + 1) = testEndRank N α i := by
  have hstep : (⟨((runPoint hN r₀ m).val + 1) % N, Nat.mod_lt _ hN⟩ : Fin N) =
      runPoint hN r₀ (m + 1) := runPoint_add hN r₀ m 1
  rw [← hstep, ← inCyclicRankArc_change_iff_endpoint hN (testStartRank_ne_testEndRank N hα i)
    (runPoint hN r₀ m), hstep]
  unfold testOnRun
  by_cases h1 : inCyclicRankArc (testStartRank N α i) (testEndRank N α i) (runPoint hN r₀ m) <;>
  by_cases h2 : inCyclicRankArc (testStartRank N α i) (testEndRank N α i) (runPoint hN r₀ (m + 1))
  · simp [h1, h2]
  · simp [h1, h2]
  · simp [h1, h2]
  · simp [h1, h2]

private def rankToOrderedTree {N : ℕ} (offsetOf : Fin N → ℕ)
    (cutOf : Fin (N - 1) → ℕ) (flipOf : Fin (N - 1) → Bool) :
    RankSearchTree N → BatchCapacity.SearchTree
  | .leaf g => .leaf (offsetOf g)
  | .batch k qs next =>
      .batch k (fun j => cutOf (qs j)) (fun v =>
        rankToOrderedTree offsetOf cutOf flipOf
          (next (fun j => xor (flipOf (qs j)) (v j))))

private def orderedToRankTree {N : ℕ} (pointOf : ℕ → Fin N)
    (testOf : ℕ → Fin (N - 1)) (flipOf : ℕ → Bool) :
    BatchCapacity.SearchTree → RankSearchTree N
  | .leaf g => .leaf (pointOf g)
  | .batch k cuts next =>
      .batch k (fun j => testOf (cuts j)) (fun v =>
        orderedToRankTree pointOf testOf flipOf
          (next (fun j => xor (flipOf (cuts j)) (v j))))

/-- Single-run lower bound: any rank-search tree identifying a cyclic run of length
`L ≤ ⌊Nα⌋₊ + 1` in `u` rounds and budget `d` satisfies `L ≤ F_u(d)`. -/
theorem run_lower_bound {N : ℕ} (hN : 2 ≤ N) {α : ℝ}
    (hα0 : 0 < α) (hαhalf : α < 1 / 2) (hα : Irrational α)
    (r₀ : Fin N) (L u d : ℕ) (hL : L ≤ ⌊(N : ℝ) * α⌋₊ + 1)
    (t : RankSearchTree N)
    (ht : SolvesRankOn α (cyclicRun (by omega) r₀ L) u d t) :
    L ≤ BatchCapacity.capacity u d := by
  classical
  have hNpos : 0 < N := by omega
  have hLN : L < N := lt_N_of_le_natFloor_succ hN hα0 hαhalf hL
  have hcut : ∀ i : Fin (N - 1), ∃ (c : ℕ) (flip : Bool),
      ∀ m < L, testOnRun hNpos α r₀ i m = xor flip (decide (m < c)) :=
    fun i => bool_cut_of_at_most_one_change (testOnRun hNpos α r₀ i) L
      (fun m₁ m₂ hm₁ hm₂ hc₁ hc₂ =>
        testOnRun_at_most_one_change hNpos hα0 hαhalf hα r₀ L hL i hm₁ hm₂ hc₁ hc₂)
  let cutOf : Fin (N - 1) → ℕ := fun i => Classical.choose (hcut i)
  let flipOf : Fin (N - 1) → Bool := fun i => Classical.choose (Classical.choose_spec (hcut i))
  have hcut_spec : ∀ i m, m < L →
      testOnRun hNpos α r₀ i m = xor (flipOf i) (decide (m < cutOf i)) :=
    fun i => Classical.choose_spec (Classical.choose_spec (hcut i))
  let offsetOf : Fin N → ℕ := fun g =>
    if h : ∃ m < L, runPoint hNpos r₀ m = g then Classical.choose h else 0
  have hsim : ∀ (s : RankSearchTree N) (m : Fin L),
      (evalRank α s (runPoint hNpos r₀ m.val) = runPoint hNpos r₀ m.val →
        BatchCapacity.eval (rankToOrderedTree offsetOf cutOf flipOf s) m.val = m.val) ∧
      BatchCapacity.roundsOn (rankToOrderedTree offsetOf cutOf flipOf s) m.val =
        roundsOnRank α s (runPoint hNpos r₀ m.val) ∧
      BatchCapacity.costOn (rankToOrderedTree offsetOf cutOf flipOf s) m.val =
        costOnRank α s (runPoint hNpos r₀ m.val) := by
    intro s
    induction s with
    | leaf g =>
      intro m
      refine ⟨?_, rfl, rfl⟩
      intro hg
      have hex : ∃ m' < L, runPoint hNpos r₀ m' = g := ⟨m.val, m.isLt, hg.symm⟩
      simp only [rankToOrderedTree, BatchCapacity.eval, offsetOf, dite_eq_left hex]
      rcases Classical.choose_spec hex with ⟨hm'L, hm'eq⟩
      exact runPoint_inj hNpos r₀ (lt_trans hm'L hLN) (lt_trans m.isLt hLN) (hm'eq.trans hg)
    | batch k qs next ih =>
      intro m
      have hvec : (fun j : Fin k => xor (flipOf (qs j))
          (BatchCapacity.answerBatch (fun j => cutOf (qs j)) m.val j)) =
          rankAnswerBatch N α qs (runPoint hNpos r₀ m.val) := by
        funext j
        exact (hcut_spec (qs j) m.val m.isLt).symm
      have hrec := ih (rankAnswerBatch N α qs (runPoint hNpos r₀ m.val)) m
      refine ⟨?_, ?_, ?_⟩
      · intro he
        simp only [rankToOrderedTree, BatchCapacity.eval]
        rw [hvec]
        exact hrec.1 he
      · simp only [rankToOrderedTree, BatchCapacity.roundsOn, roundsOnRank]
        rw [hvec]
        exact congrArg (1 + ·) hrec.2.1
      · simp only [rankToOrderedTree, BatchCapacity.costOn, costOnRank]
        rw [hvec]
        exact congrArg (k + ·) hrec.2.2
  apply BatchCapacity.lower_bound_ordered_search (rankToOrderedTree offsetOf cutOf flipOf t)
  · intro m
    exact (hsim t m).1 (ht _ ⟨m.val, m.isLt, rfl⟩).1
  · intro m
    rw [(hsim t m).2.1]
    exact (ht _ ⟨m.val, m.isLt, rfl⟩).2.1
  · intro m
    rw [(hsim t m).2.2]
    exact (ht _ ⟨m.val, m.isLt, rfl⟩).2.2

/-- Single-run upper bound: whenever `L ≤ ⌊Nα⌋₊ + 1` and `L ≤ F_u(d)`, there is a
rank-search tree solving the cyclic run of length `L` starting at `r₀` in `u` rounds and
cost `d`. -/
theorem run_upper_bound {N : ℕ} (hN : 2 ≤ N) {α : ℝ}
    (hα0 : 0 < α) (hαhalf : α < 1 / 2) (hα : Irrational α)
    (r₀ : Fin N) (L u d : ℕ) (hL : L ≤ ⌊(N : ℝ) * α⌋₊ + 1)
    (hcap : L ≤ BatchCapacity.capacity u d) :
    ∃ t : RankSearchTree N, SolvesRankOn α (cyclicRun (by omega) r₀ L) u d t := by
  classical
  have hNpos : 0 < N := by omega
  rcases BatchCapacity.upper_bound_ordered_search hcap with ⟨st, hcorr, hrounds, hcost, hcuts⟩
  have hexCut : ∀ c : ℕ, 0 < c ∧ c < L → ∃ (i : Fin (N - 1)) (flip : Bool),
      ∀ m < L, xor flip (testOnRun hNpos α r₀ i m) = decide (m < c) := by
    intro c ⟨hc0, hcL⟩
    rcases exists_test_endpoint hN hα (runPoint hNpos r₀ c) with ⟨i, hi⟩
    have hc_eq : (c - 1) + 1 = c := by omega
    have hchg : testOnRun hNpos α r₀ i (c - 1) ≠ testOnRun hNpos α r₀ i ((c - 1) + 1) := by
      rw [testOnRun_step_ne_iff hNpos hα r₀ i (c - 1), hc_eq]
      rcases hi with h | h
      · exact Or.inl h.symm
      · exact Or.inr h.symm
    refine ⟨i, !(testOnRun hNpos α r₀ i 0), ?_⟩
    have hleft : ∀ m ≤ c - 1, testOnRun hNpos α r₀ i m = testOnRun hNpos α r₀ i 0 := by
      intro m hm
      symm
      apply bool_const_of_no_change (Nat.zero_le m)
      intro t _ htm
      by_contra hdiff
      have := testOnRun_at_most_one_change hNpos hα0 hαhalf hα r₀ L hL i
        (by omega) (by omega) hdiff hchg
      omega
    have hc1_eq : testOnRun hNpos α r₀ i (c - 1) = testOnRun hNpos α r₀ i 0 := hleft (c - 1) le_rfl
    have hc_val : testOnRun hNpos α r₀ i c = !(testOnRun hNpos α r₀ i 0) := by
      rw [hc_eq, hc1_eq] at hchg
      cases h0 : testOnRun hNpos α r₀ i 0 <;> cases hc : testOnRun hNpos α r₀ i c <;> simp_all
    intro m hmL
    by_cases hmc : m < c
    · rw [decide_eq_true_iff.mpr hmc, hleft m (by omega)]
      cases testOnRun hNpos α r₀ i 0 <;> rfl
    · rw [decide_eq_false_iff_not.mpr hmc]
      have hright : testOnRun hNpos α r₀ i c = testOnRun hNpos α r₀ i m := by
        apply bool_const_of_no_change (by omega)
        intro t ht1 ht2
        by_contra hdiff
        have := testOnRun_at_most_one_change hNpos hα0 hαhalf hα r₀ L hL i
          (by omega) (by omega) hchg hdiff
        omega
      rw [← hright, hc_val]
      cases testOnRun hNpos α r₀ i 0 <;> rfl
  let testOf : ℕ → Fin (N - 1) := fun c =>
    if h : 0 < c ∧ c < L then Classical.choose (hexCut c h) else ⟨0, by omega⟩
  let flipOf : ℕ → Bool := fun c =>
    if h : 0 < c ∧ c < L then Classical.choose (Classical.choose_spec (hexCut c h)) else false
  let pointOf : ℕ → Fin N := fun m => runPoint hNpos r₀ m
  have hsim : ∀ (s : BatchCapacity.SearchTree), BatchCapacity.AllCutsIn 0 L s →
      ∀ m : Fin L,
        evalRank α (orderedToRankTree pointOf testOf flipOf s) (runPoint hNpos r₀ m.val) =
          runPoint hNpos r₀ (BatchCapacity.eval s m.val) ∧
        roundsOnRank α (orderedToRankTree pointOf testOf flipOf s) (runPoint hNpos r₀ m.val) =
          BatchCapacity.roundsOn s m.val ∧
        costOnRank α (orderedToRankTree pointOf testOf flipOf s) (runPoint hNpos r₀ m.val) =
          BatchCapacity.costOn s m.val := by
    intro s
    induction s with
    | leaf g =>
      intro _ m
      simp [orderedToRankTree, pointOf, evalRank, roundsOnRank, costOnRank,
        BatchCapacity.eval, BatchCapacity.roundsOn, BatchCapacity.costOn]
    | batch k cuts next ih =>
      intro hs m
      rcases hs with ⟨hcin, hnext⟩
      have hvec : (fun j : Fin k => xor (flipOf (cuts j))
          (rankAnswerBatch N α (fun j => testOf (cuts j)) (runPoint hNpos r₀ m.val) j)) =
          BatchCapacity.answerBatch cuts m.val := by
        funext j
        have hj := hcin j
        simp only [rankAnswerBatch, BatchCapacity.answerBatch, flipOf, testOf, dite_eq_left hj]
        exact Classical.choose_spec (Classical.choose_spec (hexCut (cuts j) hj)) m.val m.isLt
      have hrec := ih (BatchCapacity.answerBatch cuts m.val) (hnext _) m
      refine ⟨?_, ?_, ?_⟩
      · simp only [orderedToRankTree, evalRank, BatchCapacity.eval]
        rw [hvec]
        exact hrec.1
      · simp only [orderedToRankTree, roundsOnRank, BatchCapacity.roundsOn]
        rw [hvec]
        exact congrArg (1 + ·) hrec.2.1
      · simp only [orderedToRankTree, costOnRank, BatchCapacity.costOn]
        rw [hvec]
        exact congrArg (k + ·) hrec.2.2
  refine ⟨orderedToRankTree pointOf testOf flipOf st, ?_⟩
  rintro r ⟨m, hmL, rfl⟩
  have hsm := hsim st hcuts ⟨m, hmL⟩
  refine ⟨?_, ?_, ?_⟩
  · rw [hsm.1, hcorr ⟨m, hmL⟩]
  · rw [hsm.2.1]
    exact le_trans (BatchCapacity.roundsOn_le_treeRounds st m) hrounds
  · rw [hsm.2.2]
    exact le_trans (BatchCapacity.costOn_le_treeCost st m) hcost

/-! ## Section 5: Empty-Round Elimination and First-Round Gap Covering -/

/-- Set of all start and end ranks of a batch `qs` of rotation tests. -/
noncomputable def batchEndpoints (N : ℕ) (α : ℝ) {b : ℕ}
    (qs : Fin b → Fin (N - 1)) : Finset (Fin N) :=
  (Finset.univ.image (fun j : Fin b => testStartRank N α (qs j))) ∪
  (Finset.univ.image (fun j : Fin b => testEndRank N α (qs j)))

/-- Every rank `x` lies within forward cyclic distance `< h` from some endpoint in `E`. -/
def EndpointsCoverWithin {N : ℕ} (E : Finset (Fin N)) (h : ℕ) : Prop :=
  ∀ x : Fin N, ∃ ep ∈ E, ∃ u : ℕ, u < h ∧ x.val = (ep.val + u) % N

/-- Dropping empty initial rounds: for `N ≥ 2`, any solving rank-search tree can be
replaced by one with a nonempty first batch (`1 ≤ b ≤ d`) within the same round and cost bounds. -/
theorem exists_nonempty_first_batch {N : ℕ} (hN : 2 ≤ N) {α : ℝ} {r d : ℕ}
    (t : RankSearchTree N) (ht : SolvesRank N α r d t) :
    ∃ (b : ℕ) (qs : Fin b → Fin (N - 1)) (next : (Fin b → Bool) → RankSearchTree N),
      1 ≤ b ∧ b ≤ d ∧ SolvesRank N α r d (.batch b qs next) := by
  induction t with
  | leaf g =>
    have h0 := (ht ⟨0, by omega⟩).1
    have h1 := (ht ⟨1, by omega⟩).1
    simp only [evalRank] at h0 h1
    have hval := congrArg Fin.val (h0.symm.trans h1)
    simp at hval
  | batch k qs next ih =>
    cases k with
    | zero =>
      apply ih Fin.elim0
      intro r₀
      have hvec : rankAnswerBatch N α qs r₀ = Fin.elim0 := by
        funext j
        exact j.elim0
      rcases ht r₀ with ⟨he, hro, hco⟩
      simp only [evalRank, roundsOnRank, costOnRank, hvec, Nat.zero_add] at he hro hco
      exact ⟨he, by omega, hco⟩
    | succ b =>
      refine ⟨b + 1, qs, next, Nat.succ_pos b, ?_, ht⟩
      have hco := (ht ⟨0, by omega⟩).2.2
      simp only [costOnRank] at hco
      omega

/-- First-round gap-covering lower bound: if a strategy in `u + 1` rounds and budget `d`
starts with batch `qs` of size `b ≤ d`, and `h = F_u(d - b) ≤ ⌊Nα⌋₊`, then the endpoints
of `qs` cover every rank within forward cyclic distance `< h`. -/
theorem first_batch_endpoints_cover {N : ℕ} (hN : 2 ≤ N) {α : ℝ}
    (hα0 : 0 < α) (hαhalf : α < 1 / 2) (hα : Irrational α)
    {u d b : ℕ} {qs : Fin b → Fin (N - 1)}
    {next : (Fin b → Bool) → RankSearchTree N}
    (ht : SolvesRank N α (u + 1) d (.batch b qs next))
    (hb : b ≤ d)
    (hh : BatchCapacity.capacity u (d - b) ≤ ⌊(N : ℝ) * α⌋₊) :
    EndpointsCoverWithin (batchEndpoints N α qs) (BatchCapacity.capacity u (d - b)) := by
  have hNpos : 0 < N := by omega
  set h := BatchCapacity.capacity u (d - b)
  have hhN : h < N := lt_of_le_of_lt hh (by
    have := two_mul_natFloor_lt hNpos hα0 hαhalf
    omega)
  intro x
  by_contra hnot
  let r₀ : Fin N := ⟨(x.val + N - h) % N, Nat.mod_lt _ hNpos⟩
  have hr₀h : (r₀.val + h) % N = x.val := by
    change ((x.val + N - h) % N + h) % N = x.val
    rw [Nat.mod_add_mod]
    have hsum : x.val + N - h + h = x.val + N := by omega
    rw [hsum, Nat.add_mod_right, Nat.mod_eq_of_lt x.isLt]
  have hnoep : ∀ t : ℕ, 1 ≤ t → t ≤ h → runPoint hNpos r₀ t ∉ batchEndpoints N α qs := by
    intro t ht1 hth hmem
    apply hnot
    refine ⟨runPoint hNpos r₀ t, hmem, h - t, by omega, ?_⟩
    change x.val = ((r₀.val + t) % N + (h - t)) % N
    rw [Nat.mod_add_mod, add_assoc]
    have htu : t + (h - t) = h := by omega
    rw [htu, hr₀h]
  have hconst : ∀ m < h + 1,
      rankAnswerBatch N α qs (runPoint hNpos r₀ m) = rankAnswerBatch N α qs r₀ := by
    intro m hm
    funext j
    conv => rhs; rw [← runPoint_zero hNpos r₀]
    change testOnRun hNpos α r₀ (qs j) m = testOnRun hNpos α r₀ (qs j) 0
    symm
    apply bool_const_of_no_change (Nat.zero_le m)
    intro t _ htm
    by_contra hdiff
    have hep := (testOnRun_step_ne_iff hNpos hα r₀ (qs j) t).mp hdiff
    apply hnoep (t + 1) (by omega) (by omega)
    unfold batchEndpoints
    rcases hep with hs | he
    · exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨j, Finset.mem_univ j, hs.symm⟩)
    · exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨j, Finset.mem_univ j, he.symm⟩)
  let v := rankAnswerBatch N α qs r₀
  have hsolve : SolvesRankOn α (cyclicRun hNpos r₀ (h + 1)) u (d - b) (next v) := by
    rintro r ⟨m, hm, rfl⟩
    have hv : rankAnswerBatch N α qs (runPoint hNpos r₀ m) = v := hconst m hm
    rcases ht (runPoint hNpos r₀ m) with ⟨he, hro, hco⟩
    simp only [evalRank, roundsOnRank, costOnRank, hv] at he hro hco
    exact ⟨he, by omega, by omega⟩
  have hcap := run_lower_bound hN hα0 hαhalf hα r₀ (h + 1) u (d - b) (by omega) (next v) hsolve
  omega

/-- Covering-batch upper bound: if a first batch `qs` of size `b` covers every cell,
its endpoints cover every rank within `< L`, `L ≤ ⌊Nα⌋₊ + 1`, and `L ≤ F_u(s)`,
then `D_{u+1}(N, α) ≤ b + s`. -/
theorem rotationCost_le_of_covering_batch {N : ℕ} (hN : 2 ≤ N) {α : ℝ}
    (hα0 : 0 < α) (hαhalf : α < 1 / 2) (hα : Irrational α)
    {u b s L : ℕ} (qs : Fin b → Fin (N - 1))
    (hcov : ∀ r : Fin N, ∃ j : Fin b,
      inCyclicRankArc (testStartRank N α (qs j)) (testEndRank N α (qs j)) r)
    (hgap : EndpointsCoverWithin (batchEndpoints N α qs) L)
    (hLa : L ≤ ⌊(N : ℝ) * α⌋₊ + 1)
    (hLcap : L ≤ BatchCapacity.capacity u s) :
    rotationCost (u + 1) N α ≤ b + s := by
  classical
  have hNpos : 0 < N := by omega
  have hα1 : α < 1 := by linarith
  have hLN : L < N := lt_N_of_le_natFloor_succ hN hα0 hαhalf hLa
  have hfiber : ∀ v : Fin b → Bool,
      (Finset.univ.filter (fun r : Fin N => rankAnswerBatch N α qs r = v)).Nonempty →
      ∃ r_start : Fin N, ∀ r : Fin N, rankAnswerBatch N α qs r = v →
        r ∈ cyclicRun hNpos r_start L := by
    intro v hne
    set G := Finset.univ.filter (fun r : Fin N => rankAnswerBatch N α qs r = v)
    rcases hne with ⟨r₁, hr₁G⟩
    have hr₁v : rankAnswerBatch N α qs r₁ = v := (Finset.mem_filter.mp hr₁G).2
    rcases hcov r₁ with ⟨j₀, hj₀⟩
    set i₀ := qs j₀
    set s₀ := testStartRank N α i₀
    set d₀ := testCellCount N α hα i₀
    have hd₀_eq : d₀ = cyclicRankDist s₀ (testEndRank N α i₀) :=
      testCellCount_eq_cyclicRankDist N hα0 hα1 hα i₀
    have hd₀_le : d₀ ≤ ⌊(N : ℝ) * α⌋₊ + 1 := by
      rcases testCellCount_mem_natFloor_pair N hα0 hα1 hα i₀ with h | h <;> omega
    have hdist_lt : ∀ r ∈ G, cyclicRankDist s₀ r < d₀ := by
      intro r hrG
      have hrv : rankAnswerBatch N α qs r = v := (Finset.mem_filter.mp hrG).2
      have hsame : rankAnswerBatch N α qs r j₀ = rankAnswerBatch N α qs r₁ j₀ := by
        rw [hrv, hr₁v]
      have hin : inCyclicRankArc s₀ (testEndRank N α i₀) r := by
        have h1 : rankAnswerBatch N α qs r₁ j₀ = true := decide_eq_true_iff.mpr hj₀
        rw [h1] at hsame
        exact decide_eq_true_iff.mp hsame
      rcases (inCyclicRankArc_iff_exists_offset s₀ (testEndRank N α i₀) r).mp hin with ⟨k, hk, hrk⟩
      have hkeq : cyclicRankDist s₀ r = k := by
        apply mod_offset_inj s₀ (cyclicRankDist_lt s₀ r) (lt_trans hk (cyclicRankDist_lt _ _))
        rw [add_cyclicRankDist_mod, hrk]
      rw [hkeq, hd₀_eq]
      exact hk
    let K : Finset ℕ := G.image (cyclicRankDist s₀)
    have hKne : K.Nonempty := ⟨cyclicRankDist s₀ r₁, Finset.mem_image.mpr ⟨r₁, hr₁G, rfl⟩⟩
    let k_min := K.min' hKne
    let k_max := K.max' hKne
    rcases Finset.mem_image.mp (Finset.min'_mem K hKne) with ⟨r_min, hrminG, hrmin_k⟩
    rcases Finset.mem_image.mp (Finset.max'_mem K hKne) with ⟨r_max, hrmaxG, hrmax_k⟩
    have hkmax_lt : k_max < d₀ := by
      rw [show k_max = _ from hrmax_k.symm]
      exact hdist_lt r_max hrmaxG
    have hrmin_pt : runPoint hNpos s₀ k_min = r_min := by
      apply Fin.ext
      change (s₀.val + k_min) % N = r_min.val
      rw [show k_min = _ from hrmin_k.symm, add_cyclicRankDist_mod]
    have hrmax_pt : runPoint hNpos s₀ k_max = r_max := by
      apply Fin.ext
      change (s₀.val + k_max) % N = r_max.val
      rw [show k_max = _ from hrmax_k.symm, add_cyclicRankDist_mod]
    have hnoep : ∀ t : ℕ, k_min < t → t ≤ k_max →
        runPoint hNpos s₀ t ∉ batchEndpoints N α qs := by
      intro t ht1 ht2 hmem
      have hexj : ∃ j : Fin b,
          runPoint hNpos s₀ t = testStartRank N α (qs j) ∨
          runPoint hNpos s₀ t = testEndRank N α (qs j) := by
        unfold batchEndpoints at hmem
        rcases Finset.mem_union.mp hmem with hs | he
        · rcases Finset.mem_image.mp hs with ⟨j, _, hj⟩
          exact ⟨j, Or.inl hj.symm⟩
        · rcases Finset.mem_image.mp he with ⟨j, _, hj⟩
          exact ⟨j, Or.inr hj.symm⟩
      rcases hexj with ⟨j, hj⟩
      have ht_eq : (t - 1) + 1 = t := by omega
      have hchg : testOnRun hNpos α s₀ (qs j) (t - 1) ≠
          testOnRun hNpos α s₀ (qs j) ((t - 1) + 1) := by
        rw [testOnRun_step_ne_iff hNpos hα s₀ (qs j) (t - 1), ht_eq]
        exact hj
      have hleft : testOnRun hNpos α s₀ (qs j) k_min =
          testOnRun hNpos α s₀ (qs j) (t - 1) := by
        apply bool_const_of_no_change (by omega)
        intro m hm1 hm2
        by_contra hdiff
        have := testOnRun_at_most_one_change hNpos hα0 hαhalf hα s₀ d₀ hd₀_le (qs j)
          (by omega) (by omega) hdiff hchg
        omega
      have hright : testOnRun hNpos α s₀ (qs j) ((t - 1) + 1) =
          testOnRun hNpos α s₀ (qs j) k_max := by
        apply bool_const_of_no_change (by omega)
        intro m hm1 hm2
        by_contra hdiff
        have := testOnRun_at_most_one_change hNpos hα0 hαhalf hα s₀ d₀ hd₀_le (qs j)
          (by omega) (by omega) hchg hdiff
        omega
      have hsame : testOnRun hNpos α s₀ (qs j) k_min = testOnRun hNpos α s₀ (qs j) k_max := by
        change rankAnswerBatch N α qs (runPoint hNpos s₀ k_min) j =
          rankAnswerBatch N α qs (runPoint hNpos s₀ k_max) j
        rw [hrmin_pt, hrmax_pt, (Finset.mem_filter.mp hrminG).2, (Finset.mem_filter.mp hrmaxG).2]
      exact hchg (hleft.symm.trans (hsame.trans hright.symm))
    have hspan : k_max - k_min < L := by
      by_contra hge
      rcases hgap r_max with ⟨ep, hep, u, huL, hrmax_ep⟩
      let t := k_max - u
      have ht1 : k_min < t := by omega
      have ht2 : t ≤ k_max := by omega
      have htu : t + u = k_max := by omega
      have hstep : ((s₀.val + t) % N + u) % N = (s₀.val + k_max) % N := by
        rw [Nat.mod_add_mod, add_assoc, htu]
      have hrmax_val : (s₀.val + k_max) % N = r_max.val := congrArg Fin.val hrmax_pt
      have heq : (u + ep.val) % N = (u + (s₀.val + t) % N) % N := by
        calc (u + ep.val) % N
            = (ep.val + u) % N := by rw [add_comm]
          _ = r_max.val := hrmax_ep.symm
          _ = (s₀.val + k_max) % N := hrmax_val.symm
          _ = ((s₀.val + t) % N + u) % N := hstep.symm
          _ = (u + (s₀.val + t) % N) % N := by rw [add_comm]
      have hep_eq : ep = runPoint hNpos s₀ t :=
        Fin.ext (mod_offset_inj ⟨u, lt_trans huL hLN⟩ ep.isLt (Nat.mod_lt _ hNpos) heq)
      exact hnoep t ht1 ht2 (hep_eq ▸ hep)
    refine ⟨runPoint hNpos s₀ k_min, ?_⟩
    intro r hrv
    have hrG : r ∈ G := Finset.mem_filter.mpr ⟨Finset.mem_univ r, hrv⟩
    have hrK : cyclicRankDist s₀ r ∈ K := Finset.mem_image.mpr ⟨r, hrG, rfl⟩
    have hlo : k_min ≤ cyclicRankDist s₀ r := Finset.min'_le K _ hrK
    have hhi : cyclicRankDist s₀ r ≤ k_max := Finset.le_max' K _ hrK
    refine ⟨cyclicRankDist s₀ r - k_min, by omega, ?_⟩
    rw [runPoint_add]
    apply Fin.ext
    change r.val = (s₀.val + (k_min + (cyclicRankDist s₀ r - k_min))) % N
    have hsum : k_min + (cyclicRankDist s₀ r - k_min) = cyclicRankDist s₀ r := by omega
    rw [hsum, add_cyclicRankDist_mod]
  have hbranch : ∀ v : Fin b → Bool, ∃ t : RankSearchTree N,
      ∀ r : Fin N, rankAnswerBatch N α qs r = v →
        evalRank α t r = r ∧ roundsOnRank α t r ≤ u ∧ costOnRank α t r ≤ s := by
    intro v
    by_cases hne : (Finset.univ.filter (fun r : Fin N => rankAnswerBatch N α qs r = v)).Nonempty
    · rcases hfiber v hne with ⟨r_start, hr_sub⟩
      rcases run_upper_bound hN hα0 hαhalf hα r_start L u s hLa hLcap with ⟨tv, htv⟩
      exact ⟨tv, fun r hrv => htv r (hr_sub r hrv)⟩
    · refine ⟨.leaf ⟨0, hNpos⟩, fun r hrv => ?_⟩
      exact False.elim (hne ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_univ r, hrv⟩⟩)
  let next : (Fin b → Bool) → RankSearchTree N := fun v => Classical.choose (hbranch v)
  have hnext : ∀ v r, rankAnswerBatch N α qs r = v →
      evalRank α (next v) r = r ∧ roundsOnRank α (next v) r ≤ u ∧ costOnRank α (next v) r ≤ s :=
    fun v => Classical.choose_spec (hbranch v)
  rw [rotationCost_le_iff_rank hNpos hα0 hα1 hα (Nat.succ_pos u) (b + s)]
  refine ⟨.batch b qs next, fun r => ?_⟩
  rcases hnext (rankAnswerBatch N α qs r) r rfl with ⟨he, hro, hco⟩
  simp only [evalRank, roundsOnRank, costOnRank]
  exact ⟨he, by omega, by omega⟩

end RotationCost

end

end Papers.circle_search
