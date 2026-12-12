module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xinping Su, "Every finite p-group is a
   Cerny group", arXiv:2612.02492 (v1), https://arxiv.org/abs/2612.02492. Original paper
   copyright (c) 2026 Xinping Su, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2612_02492.Basic
public import Mathlib.GroupTheory.PGroup
import Papers.arxiv_2612_02492.Fast
import Papers.arxiv_2612_02492.Slow
import Papers.arxiv_2612_02492.Circular
import Papers.arxiv_2612_02492.Diameter
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Group.Subgroup.Pointwise
import Mathlib.Tactic.Linarith

/-!
# Theorem 1: every finite `p`-group is a Černý group

This module proves Theorem 1 of `arXiv:2612.02492v1`. Let `G` be a finite `p`-group of order
`n`, let `A` generate `G`, and let the alphabet of an automaton on the states `G` contain the
left translations `x ↦ a * x` for `a ∈ A`, together with arbitrary further letters. If the
automaton is synchronizing, it has a reset word of length at most `(n - 1)²`.

The proof follows the grouping argument of the paper (Section 3).

* `exists_pre_eq_univ`, `exists_reset_of_step`: if every nonempty proper set of states can be
  extended by a word that costs at most `N` per state gained, then, starting from the two-point
  inverse image of a singular letter, there is a reset word of length at most `N n - 2 N + 1`.
* `exists_step`: in the setting of Theorem 1, every extension can be grouped so that it costs
  at most `n` per state gained. If a generator has order `n`, the full-cycle estimate
  `exists_circular_extension` (the case of Dubuc's theorem) applies; otherwise `2 D ≤ n` by
  Lemma 5, and Lemmas 3 and 4 are combined as in the paper.
* `cerny_pGroup`: Theorem 1, for an arbitrary alphabet; `cerny_of_card_eq_pow` restates it with
  the hypothesis `|G| = p ^ e` of the paper; `cerny_pGroup_right` is the formulation
  with right translations mentioned after Theorem 1.
-/

public section

namespace Papers.arxiv_2612_02492

section Budget

variable {Q K : Type*} {δ : K → Q → Q}

/-- Reading a word through a relabelling `f` of the alphabet that preserves the actions. -/
theorem run_map {K' : Type*} {δ' : K' → Q → Q} (f : K → K') (hf : ∀ c, δ' (f c) = δ c)
    (w : List K) (x : Q) : run δ' (w.map f) x = run δ w x := by
  induction w generalizing x with
  | nil => rfl
  | cons c w ih => rw [List.map_cons, run_cons, run_cons, hf, ih]

variable [Fintype Q] [DecidableEq Q]

private theorem budget_aux (N : ℕ)
    (hstep : ∀ S : Finset Q, S.Nonempty → S.card < Fintype.card Q →
      ∃ u : List K, S.card < (pre δ u S).card ∧
        u.length + N * S.card ≤ N * (pre δ u S).card) (m : ℕ) :
    ∀ S : Finset Q, S.Nonempty → Fintype.card Q - S.card = m →
      ∃ w : List K, pre δ w S = Finset.univ ∧ w.length + N * S.card ≤ N * Fintype.card Q := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro S hS hm
    by_cases hlt : S.card < Fintype.card Q
    · obtain ⟨u, hgain, hcost⟩ := hstep S hS hlt
      have hT : (pre δ u S).Nonempty := Finset.card_pos.mp (by omega)
      have hle : (pre δ u S).card ≤ Fintype.card Q := Finset.card_le_univ _
      obtain ⟨w, hw, hwlen⟩ := ih _ (by omega) (pre δ u S) hT rfl
      refine ⟨w ++ u, by rw [pre_append, hw], ?_⟩
      rw [List.length_append]
      omega
    · have hS' : S = Finset.univ :=
        Finset.eq_univ_of_card S (le_antisymm (Finset.card_le_univ S) (not_lt.mp hlt))
      refine ⟨[], by rw [pre_nil, hS'], ?_⟩
      rw [List.length_nil, hS', Finset.card_univ]
      omega

/-- The grouping argument: if every nonempty proper set `S` of states has a word `u` with
`|u⁻¹(S)| > |S|` that costs at most `N` per state gained, `|u| ≤ N (|u⁻¹(S)| - |S|)`, then
every nonempty `S` is mapped onto all states by the inverse image of some word `w` with
`|w| ≤ N (n - |S|)`, stated as `|w| + N |S| ≤ N n`. -/
theorem exists_pre_eq_univ (N : ℕ)
    (hstep : ∀ S : Finset Q, S.Nonempty → S.card < Fintype.card Q →
      ∃ u : List K, S.card < (pre δ u S).card ∧
        u.length + N * S.card ≤ N * (pre δ u S).card)
    (S : Finset Q) (hS : S.Nonempty) :
    ∃ w : List K, pre δ w S = Finset.univ ∧ w.length + N * S.card ≤ N * Fintype.card Q :=
  budget_aux N hstep _ S hS rfl

/-- Starting from a singular letter and an output with two preimages, the grouping argument
gives a reset word of length at most `N n - 2 N + 1`, stated as `|w| + 2 N ≤ N n + 1`. -/
theorem exists_reset_of_step [Nontrivial Q] (hsync : IsSynchronizing δ) (N : ℕ)
    (hstep : ∀ S : Finset Q, S.Nonempty → S.card < Fintype.card Q →
      ∃ u : List K, S.card < (pre δ u S).card ∧
        u.length + N * S.card ≤ N * (pre δ u S).card) :
    ∃ w : List K, IsResetWord δ w ∧ w.length + 2 * N ≤ N * Fintype.card Q + 1 := by
  obtain ⟨b, hb⟩ := exists_not_injective hsync
  obtain ⟨x, y, hxy, hne⟩ : ∃ x y, δ b x = δ b y ∧ x ≠ y := by
    by_contra h
    exact hb fun x y hxy => by_contra fun hne => h ⟨x, y, hxy, hne⟩
  have hx : x ∈ pre δ [b] {δ b x} := by
    rw [mem_pre, run_cons, run_nil]
    exact Finset.mem_singleton_self _
  have hy : y ∈ pre δ [b] {δ b x} := by
    rw [mem_pre, run_cons, run_nil, ← hxy]
    exact Finset.mem_singleton_self _
  have h2 : 2 ≤ (pre δ [b] {δ b x}).card := Finset.one_lt_card.mpr ⟨x, hx, y, hy, hne⟩
  obtain ⟨w, hw, hlen⟩ := exists_pre_eq_univ N hstep _ ⟨x, hx⟩
  refine ⟨w ++ [b], ⟨δ b x, fun z => ?_⟩, ?_⟩
  · have hz : z ∈ pre δ (w ++ [b]) {δ b x} := by
      rw [pre_append, hw]
      exact Finset.mem_univ z
    exact Finset.mem_singleton.mp ((mem_pre _ _ _ _).mp hz)
  · have hmul := Nat.mul_le_mul (le_refl N) h2
    rw [List.length_append, List.length_singleton]
    omega

end Budget

section Range

variable {Q K : Type*} {δ : K → Q → Q}

/-- The automaton whose letters are the transformations `δ c` themselves. -/
theorem isSynchronizing_range (h : IsSynchronizing δ) :
    IsSynchronizing (fun c : Set.range δ => c.val) := by
  obtain ⟨w, y, hy⟩ := h
  refine ⟨w.map fun c => ⟨δ c, c, rfl⟩, y, fun x => ?_⟩
  rw [run_map _ (fun _ => rfl)]
  exact hy x

/-- A word over the transformations `δ c` is realized by a word of the same length over the
original alphabet. -/
theorem exists_word_of_range (w' : List (Set.range δ)) :
    ∃ w : List K, w.length = w'.length ∧
      ∀ x, run δ w x = run (fun c : Set.range δ => c.val) w' x := by
  refine ⟨w'.map fun c => Classical.choose (Set.mem_range.mp c.property), List.length_map _,
    fun x => ?_⟩
  exact run_map _ (fun c => Classical.choose_spec (Set.mem_range.mp c.property)) w' x

end Range

private theorem cost_le {l n k t : ℕ} (hl : l ≤ n) (hk : k < t) : l + n * k ≤ n * t := by
  have h := Nat.mul_le_mul (le_refl n) (by omega : k + 1 ≤ t)
  rw [Nat.mul_add, Nat.mul_one] at h
  omega

private theorem slow_cost {l n k t D : ℕ} (hD : 2 * D ≤ n) (hl : l + 1 ≤ D + n)
    (hk : k + 2 ≤ t) : l + n * k ≤ n * t := by
  have h := Nat.mul_le_mul (le_refl n) hk
  rw [Nat.mul_add] at h
  omega

private theorem pair_cost {l l' n k t t' D : ℕ} (hD : 2 * D ≤ n) (hl : l + 1 ≤ D + n)
    (hl' : l' ≤ D + 1) (ht : t = k + 1) (ht' : t < t') : l' + l + n * k ≤ n * t' := by
  have h := Nat.mul_le_mul (le_refl n) (by omega : k + 2 ≤ t')
  rw [Nat.mul_add] at h
  omega

private theorem len_le_sq {l n : ℕ} (hn : 1 ≤ n) (h : l + 2 * n ≤ n * n + 1) :
    l ≤ (n - 1) ^ 2 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [Nat.add_sub_cancel_left]
  nlinarith

section Group

variable {K G : Type*} [Group G] {δ : K → G → G} {A : Set G}

/-- A generating set of a nontrivial group contains a nontrivial element. -/
theorem exists_mem_ne_one [Nontrivial G] (hA : Subgroup.closure A = ⊤) : ∃ a ∈ A, a ≠ 1 := by
  by_contra h
  have hbot : Subgroup.closure A ≤ ⊥ := (Subgroup.closure_le _).mpr fun a ha =>
    Subgroup.mem_bot.mpr (by_contra fun hne => h ⟨a, ha, hne⟩)
  obtain ⟨g, hg⟩ := exists_ne (1 : G)
  have hmem : g ∈ Subgroup.closure A := by
    rw [hA]
    exact Subgroup.mem_top g
  exact hg (Subgroup.mem_bot.mp (hbot hmem))

variable [Fintype G]

/-- If no generator has order `n`, then `2 D ≤ n` (from Lemma 5). -/
theorem two_mul_transDiam_le [Nontrivial G] (hA : Subgroup.closure A = ⊤)
    (hletter : ∀ a ∈ A, ∃ c, ∀ x, δ c x = a * x)
    (hcyc : ∀ a ∈ A, orderOf a ≠ Fintype.card G) : 2 * transDiam δ A ≤ Fintype.card G := by
  obtain ⟨a, ha, ha1⟩ := exists_mem_ne_one hA
  have h1 : 1 < orderOf a := by
    have hpos : 0 < orderOf a := orderOf_pos a
    have hne : orderOf a ≠ 1 := fun h => ha1 (orderOf_eq_one_iff.mp h)
    omega
  have hn : orderOf a < Fintype.card G := lt_of_le_of_ne orderOf_le_card_univ (hcyc a ha)
  obtain ⟨-, h⟩ := transDiam_le_of_orderOf hA hletter ha h1 hn
  exact h

variable {p : ℕ} [Fact p.Prime] [DecidableEq G]

/-- The extension step when `2 D ≤ n`: Lemma 3 at sizes prime to `p`; Lemma 4 at sizes
divisible by `p`, followed at once by Lemma 3 when Lemma 4 gains exactly one state. Each step
costs at most `n` per state gained. -/
theorem exists_step_of_transDiam (hG : IsPGroup p G) [Nontrivial G]
    (hA : Subgroup.closure A = ⊤) (hletter : ∀ a ∈ A, ∃ c, ∀ x, δ c x = a * x)
    (hsync : IsSynchronizing δ) (hD : 2 * transDiam δ A ≤ Fintype.card G) (S : Finset G)
    (hS0 : S.Nonempty) (hS1 : S.card < Fintype.card G) :
    ∃ u : List K, S.card < (pre δ u S).card ∧
      u.length + Fintype.card G * S.card ≤ Fintype.card G * (pre δ u S).card := by
  have hn : 1 < Fintype.card G := Fintype.one_lt_card
  by_cases hp : p ∣ S.card
  · obtain ⟨w, hgain, hlen⟩ := exists_slow_extension hA hletter hsync S hS0 hS1
    by_cases h2 : S.card + 2 ≤ (pre δ w S).card
    · exact ⟨w, hgain, slow_cost hD hlen h2⟩
    · have heq : (pre δ w S).card = S.card + 1 := by omega
      have hp' : ¬ p ∣ (pre δ w S).card := by
        rw [heq]
        exact fun h => (Fact.out : p.Prime).not_dvd_one ((Nat.dvd_add_right hp).mp h)
      obtain ⟨w', hgain', hlen'⟩ := exists_fast_extension hG hA hletter hsync _ hp'
      refine ⟨w' ++ w, by rw [pre_append]; omega, ?_⟩
      rw [pre_append, List.length_append]
      exact pair_cost hD hlen hlen' heq hgain'
  · obtain ⟨w, hgain, hlen⟩ := exists_fast_extension hG hA hletter hsync S hp
    exact ⟨w, hgain, cost_le (by omega) hgain⟩

/-- In the setting of Theorem 1 with a finite alphabet, every nonempty proper `S ⊆ G` has an
extension costing at most `n` per state gained. -/
theorem exists_step [Finite K] (hG : IsPGroup p G) [Nontrivial G]
    (hA : Subgroup.closure A = ⊤) (hletter : ∀ a ∈ A, ∃ c, ∀ x, δ c x = a * x)
    (hsync : IsSynchronizing δ) (S : Finset G) (hS0 : S.Nonempty)
    (hS1 : S.card < Fintype.card G) :
    ∃ u : List K, S.card < (pre δ u S).card ∧
      u.length + Fintype.card G * S.card ≤ Fintype.card G * (pre δ u S).card := by
  by_cases hcyc : ∃ a ∈ A, orderOf a = Fintype.card G
  · obtain ⟨a, ha, hord⟩ := hcyc
    obtain ⟨c, hc⟩ := hletter a ha
    obtain ⟨u, hlen, hgain⟩ := exists_circular_extension hsync hc hord S hS0 hS1
    exact ⟨u, hgain, cost_le hlen hgain⟩
  · exact exists_step_of_transDiam hG hA hletter hsync
      (two_mul_transDiam_le hA hletter fun a ha h => hcyc ⟨a, ha, h⟩) S hS0 hS1

omit [DecidableEq G] in
/-- Theorem 1 for a finite alphabet. -/
theorem cerny_pGroup_of_finite [Finite K] (hG : IsPGroup p G) (hA : Subgroup.closure A = ⊤)
    (hletter : ∀ a ∈ A, ∃ c, ∀ x, δ c x = a * x) (hsync : IsSynchronizing δ) :
    ∃ w : List K, IsResetWord δ w ∧ w.length ≤ (Fintype.card G - 1) ^ 2 := by
  classical
  rcases subsingleton_or_nontrivial G with hG1 | hG1
  · exact ⟨[], ⟨1, fun x => Subsingleton.elim _ _⟩, Nat.zero_le _⟩
  · obtain ⟨w, hw, hlen⟩ := exists_reset_of_step hsync (Fintype.card G)
      fun S hS0 hS1 => exists_step hG hA hletter hsync S hS0 hS1
    exact ⟨w, hw, len_le_sq Fintype.card_pos hlen⟩

omit [DecidableEq G] in
/-- **Theorem 1.** Let `G` be a finite `p`-group of order `n` and let `A` generate `G`. Suppose
the alphabet of an automaton on `G` contains, for each `a ∈ A`, a letter acting as
`x ↦ a * x`; the alphabet is arbitrary otherwise. If the automaton is synchronizing, it has a
reset word of length at most `(n - 1)²`. (The trivial group is included: the empty word works.)
-/
theorem cerny_pGroup (hG : IsPGroup p G) (hA : Subgroup.closure A = ⊤)
    (hletter : ∀ a ∈ A, ∃ c, ∀ x, δ c x = a * x) (hsync : IsSynchronizing δ) :
    ∃ w : List K, IsResetWord δ w ∧ w.length ≤ (Fintype.card G - 1) ^ 2 := by
  have hfin : Finite (Set.range δ) := Subtype.finite
  have hletter' : ∀ a ∈ A, ∃ c : Set.range δ, ∀ x, c.val x = a * x := fun a ha => by
    obtain ⟨c, hc⟩ := hletter a ha
    exact ⟨⟨δ c, c, rfl⟩, hc⟩
  obtain ⟨w', ⟨y, hy⟩, hlen⟩ :=
    cerny_pGroup_of_finite hG hA hletter' (isSynchronizing_range hsync)
  obtain ⟨w, hwl, hw⟩ := exists_word_of_range (δ := δ) w'
  refine ⟨w, ⟨y, fun x => ?_⟩, ?_⟩
  · rw [hw x]
    exact hy x
  · rw [hwl]
    exact hlen

omit [DecidableEq G] in
/-- **Theorem 1**, with the hypothesis `|G| = p ^ e` of the paper. The paper also assumes
`e ≥ 1`; this is not needed, since for `e = 0` the empty word is a reset word. -/
theorem cerny_of_card_eq_pow {e : ℕ} (hcard : Fintype.card G = p ^ e)
    (hA : Subgroup.closure A = ⊤) (hletter : ∀ a ∈ A, ∃ c, ∀ x, δ c x = a * x)
    (hsync : IsSynchronizing δ) :
    ∃ w : List K, IsResetWord δ w ∧ w.length ≤ (Fintype.card G - 1) ^ 2 := by
  have hG : IsPGroup p G := IsPGroup.of_card (n := e) (by rw [Nat.card_eq_fintype_card, hcard])
  exact cerny_pGroup hG hA hletter hsync

end Group

section Right

variable {K G : Type*} [Group G]

/-- Relabelling the states by inversion. -/
theorem run_inv (δ : K → G → G) (w : List K) (x : G) :
    run (fun c x => (δ c x⁻¹)⁻¹) w x = (run δ w x⁻¹)⁻¹ := by
  induction w generalizing x with
  | nil => rw [run_nil, run_nil, inv_inv]
  | cons c w ih => rw [run_cons, run_cons, ih, inv_inv]

variable [Fintype G] {δ : K → G → G} {A : Set G}

open scoped Pointwise in
/-- **Theorem 1**, right-translation form (the remark after Theorem 1): if the alphabet
contains the right translations `x ↦ x * a` for `a` in a generating set `A`, a synchronizing
automaton has a reset word of length at most `(n - 1)²`. -/
theorem cerny_pGroup_right {p : ℕ} [Fact p.Prime] (hG : IsPGroup p G)
    (hA : Subgroup.closure A = ⊤) (hletter : ∀ a ∈ A, ∃ c, ∀ x, δ c x = x * a)
    (hsync : IsSynchronizing δ) :
    ∃ w : List K, IsResetWord δ w ∧ w.length ≤ (Fintype.card G - 1) ^ 2 := by
  have hA' : Subgroup.closure A⁻¹ = ⊤ := by rw [Subgroup.closure_inv, hA]
  have hletter' : ∀ a ∈ A⁻¹, ∃ c, ∀ x, (δ c x⁻¹)⁻¹ = a * x := fun a ha => by
    obtain ⟨c, hc⟩ := hletter a⁻¹ (Set.mem_inv.mp ha)
    exact ⟨c, fun x => by rw [hc, mul_inv_rev, inv_inv, inv_inv]⟩
  have hsync' : IsSynchronizing fun c x => (δ c x⁻¹)⁻¹ := by
    obtain ⟨w, y, hy⟩ := hsync
    exact ⟨w, y⁻¹, fun x => by rw [run_inv, hy]⟩
  obtain ⟨w, ⟨y, hy⟩, hlen⟩ := cerny_pGroup hG hA' hletter' hsync'
  refine ⟨w, ⟨y⁻¹, fun x => ?_⟩, hlen⟩
  have hx := hy x⁻¹
  rw [run_inv, inv_inv] at hx
  rw [← hx, inv_inv]

end Right

/-- Non-vacuity of Theorem 1: the group of order `2`, with letters for all translations and a
constant letter, satisfies all hypotheses jointly. -/
example :
    IsPGroup 2 (Multiplicative (ZMod 2)) ∧
      Subgroup.closure (Set.univ : Set (Multiplicative (ZMod 2))) = ⊤ ∧
      (∀ a ∈ (Set.univ : Set (Multiplicative (ZMod 2))), ∃ c : Option (Multiplicative (ZMod 2)),
        ∀ x, (fun c x => c.elim 1 (· * x)) c x = a * x) ∧
      IsSynchronizing (fun (c : Option (Multiplicative (ZMod 2))) x => c.elim 1 (· * x)) := by
  refine ⟨IsPGroup.of_card (n := 1) ?_, Subgroup.closure_univ, fun a _ => ⟨some a, fun x => rfl⟩,
    [none], 1, fun x => rfl⟩
  rw [Nat.card_eq_fintype_card, Fintype.card_multiplicative, ZMod.card, pow_one]

end Papers.arxiv_2612_02492
