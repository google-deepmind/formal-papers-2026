/-
Copyright 2026 Duo-Lei Wang
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
Duo-Lei Wang, Anti-Ramsey Numbers of Linear Forests with Even-Order Paths,
arXiv:2612.35802v1, https://arxiv.org/abs/2612.35802v1
CC BY 4.0, https://creativecommons.org/licenses/by/4.0/.
Graph-level interface to the author's companion Lean formalization in the Formal Papers package.
https://github.com/linmuidanya/even-forest-lean/tree/9a969f527ebd725c7401e3369b31a91b4520e416
-/

public import Papers.arxiv_2612_35802.Components
public import Papers.arxiv_2612_35802.Theorem
public import Papers.arxiv_2612_35802.Inputs

/-!
# Anti-Ramsey numbers of even linear forests

`theorem_1_1` gives the paper's symbolic equality for a simple graph. The matching
evaluation is a separate result. The last part checks attainability, the host
size condition and examples from both branches.
-/

@[expose] public section

namespace Papers.arxiv_2612_35802

open scoped SimpleGraph

variable {V : Type*} {H : SimpleGraph V} {F : List ℕ} {n m : ℕ}

theorem orders_iff : IsEvenLinearForest F ↔
    2 ≤ F.length ∧ ∀ k ∈ F, 0 < k ∧ Even k := by
  simp only [IsEvenLinearForest, Nat.even_iff]
  constructor
  · rintro ⟨h, g⟩
    exact ⟨h, fun k hk => ⟨by have := (g k hk).1; omega, (g k hk).2⟩⟩
  · rintro ⟨h, g⟩
    refine ⟨h, fun k hk => ?_⟩
    obtain ⟨ha, hb⟩ := g k hk
    exact ⟨by omega, hb⟩

theorem orders_lower (hf : IsEvenLinearForest F) (hs : F.sum = 2 * m) : 2 ≤ m := by
  have hb := sumLower (F := F) (k := 2) fun k hk => (hf.2 k hk).1
  have := hf.1
  omega

/-- The subtraction in the printed linear bound never truncates on the stated domain. -/
theorem linear_guard (hm : 2 ≤ m) (hn : 2 * m ≤ n) :
    (m - 1).choose 2 ≤ (m - 2) * n := by
  rw [Nat.choose_two_right, Nat.mul_comm, Nat.sub_sub, show 1 + 1 = 2 by rfl]
  have := Nat.mul_le_mul_left (m - 2) (show m - 1 ≤ n by omega)
  omega

theorem linear_eq (hm : 2 ≤ m) (hn : 2 * m ≤ n) :
    L m n = (m - 2) * n - (m - 1).choose 2 + 1 := by
  have h := linear_guard hm hn
  have he := linearIdentity hm hn
  rw [Nat.choose_two_right] at h ⊢
  unfold chooseTwo at he
  omega

/-- Theorem 1.1 on the explicit disjoint sum of path graphs. -/
theorem theorem_1_1_orders (n m : ℕ) (F : List ℕ) (hk : 2 ≤ F.length)
    (he : ∀ k ∈ F, 0 < k ∧ Even k) (hs : F.sum = 2 * m) (hn : 2 * m ≤ n) :
    AR n (pathUnion F) =
      if 2 ∈ F then AR n (pathUnion (List.replicate m 2))
      else max ((2 * m - 2).choose 2 + 1) ((m - 2) * n - (m - 1).choose 2 + 1) := by
  have hf := orders_iff.mpr ⟨hk, he⟩
  rw [ar_eq, ar_eq, classification n m F hf hs hn,
    linear_eq (orders_lower hf hs) hn, Nat.choose_two_right (2 * m - 2)]
  rfl

open Classical in
/-- Theorem 1.1. The isolated-edge branch compares with the matching itself. -/
theorem theorem_1_1 (n m : ℕ) (H : SimpleGraph V) (hf : EvenPathForest H)
    (hs : Nat.card V = 2 * m) (hn : 2 * m ≤ n) :
    AR n H =
      if HasIsolatedEdge H then AR n (pathUnion (List.replicate m 2))
      else max ((2 * m - 2).choose 2 + 1) ((m - 2) * n - (m - 1).choose 2 + 1) := by
  obtain ⟨F, hk, he, ⟨e⟩⟩ := hf
  rw [ar_congr n e, theorem_1_1_orders n m F hk he ((pattern_order e).symm.trans hs) hn]
  simp only [isolated_congr e, isolated_iff]

/-- Matching evaluation from Section 1, including the two-edge exceptions and (1.1). -/
theorem matching_formula (n m : ℕ) (hm : 2 ≤ m) (hn : 2 * m ≤ n) :
    AR n (pathUnion (List.replicate m 2)) =
      if m = 2 then (if n = 4 then 3 else 1)
      else max ((2 * m - 3).choose 2 + (if n = 2 * m then 2 else 1))
        ((m - 2) * n - (m - 1).choose 2 + 1) := by
  rw [ar_eq, ← linear_eq hm hn, Nat.choose_two_right]
  change antiRamsey n (matching m) = _
  by_cases h : m = 2
  · rw [matching, antiRamsey_matching n m hm hn, matchingValue, ite_eq_left h,
      ite_eq_left h]
  rw [ite_eq_right h]
  have hm' : 3 ≤ m := by omega
  by_cases hs : n = 2 * m
  · subst n
    rw [matchingSpanning hm', ite_eq_left rfl]
    rfl
  rw [matchingNonspanning hm' (by omega), ite_eq_right hs]
  rfl

/-- The value is attained, so it is an actual maximum even when the forest spans the host. -/
theorem maximum_avoiding (n m : ℕ) (H : SimpleGraph V) (hf : EvenPathForest H)
    (hs : Nat.card V = 2 * m) (hn : 2 * m ≤ n) :
    IsGreatest (avoidingCounts n H) (AR n H) := by
  obtain ⟨F, hk, he, ⟨e⟩⟩ := hf
  have ht := orders_iff.mpr ⟨hk, he⟩
  have hsum := (pattern_order e).symm.trans hs
  obtain ⟨⟨c, hc, ha⟩, _⟩ := classification_maximum n m F ht hsum hn
  have hv := antiRamsey_even_linear_forest n m F ht hsum hn
  rw [counts_congr n e, ar_congr n e, ar_eq]
  refine ⟨count_iff.mpr ⟨c, ha, hc.trans hv.symm⟩, ?_⟩
  intro q hq
  obtain ⟨d, hd, rfl⟩ := count_iff.mp hq
  exact arWitness hd

/-- The upper bound holds for labels from any type with decidable equality. -/
theorem arbitrary_palette_bound {K : Type*} [DecidableEq K] (c : (host n).EdgeLabeling K)
    (h : ¬c.HasRainbowSubgraph H) : c.colorFinset.card ≤ AR n H :=
  le_csSup (counts_bounded _ _) (count_mem c h)

/-- An explicit copy exists for every admissible host order, including equality. -/
theorem copy_exists (n : ℕ) (F : List ℕ) (h : F.sum ≤ n) :
    Nonempty ((pathUnion F).Copy (host n)) :=
  ⟨toHost (Fin.castLE h ∘ pathVertexEquiv F)
    ((Fin.castLE_injective h).comp (pathVertexEquiv F).injective)⟩

/-- There are both an extremal avoiding labeling and a labeling containing a rainbow copy. -/
theorem nonvacuity (n m : ℕ) (H : SimpleGraph V) (hf : EvenPathForest H)
    (hs : Nat.card V = 2 * m) (hn : 2 * m ≤ n) :
    (∃ c : (host n).EdgeLabeling ℕ, ¬c.HasRainbowSubgraph H ∧ c.colorFinset.card = AR n H) ∧
    (∃ c : (host n).EdgeLabeling ℕ, c.HasRainbowSubgraph H) := by
  refine ⟨(maximum_avoiding n m H hf hs hn).1, ?_⟩
  obtain ⟨F, _, _, ⟨e⟩⟩ := hf
  obtain ⟨d⟩ := copy_exists n F (((pattern_order e).symm.trans hs).le.trans hn)
  let a := d.comp e.toCopy
  let g := Fintype.equivFin (host n).edgeSet
  exact ⟨fun x => (g x).val, a, (Fin.val_injective.comp g.injective).comp a.mapEdgeSet.injective⟩

/-- Two forests on eight vertices realize different answers solely through the component split. -/
theorem branch_examples :
    EvenPathForest (pathUnion [2, 6]) ∧ HasIsolatedEdge (pathUnion [2, 6]) ∧
    EvenPathForest (pathUnion [4, 4]) ∧ ¬HasIsolatedEdge (pathUnion [4, 4]) ∧
    AR 8 (pathUnion [2, 6]) = 14 ∧ AR 8 (pathUnion [4, 4]) = 16 := by
  have a : IsEvenLinearForest [2, 6] := by simp [IsEvenLinearForest]
  have b : IsEvenLinearForest [4, 4] := by simp [IsEvenLinearForest]
  refine ⟨⟨_, a.1, (orders_iff.mp a).2, ⟨SimpleGraph.Iso.refl⟩⟩,
    (isolated_iff _).mpr (by decide),
    ⟨_, b.1, (orders_iff.mp b).2, ⟨SimpleGraph.Iso.refl⟩⟩, mt (isolated_iff _).mp (by decide),
    ?_, ?_⟩
  · rw [ar_eq, antiRamsey_even_linear_forest 8 4 _ a rfl (by decide)]
    decide
  · rw [ar_eq, antiRamsey_even_linear_forest 8 4 _ b rfl (by decide)]
    decide

/-- The exceptional small hosts, the spanning crossover and a strictly larger host. -/
theorem matching_examples :
    AR 4 (pathUnion (List.replicate 2 2)) = 3 ∧
    AR 5 (pathUnion (List.replicate 2 2)) = 1 ∧
    AR 6 (pathUnion (List.replicate 3 2)) = 6 ∧
    AR 12 (pathUnion (List.replicate 6 2)) = 39 ∧
    AR 14 (pathUnion (List.replicate 7 2)) = 57 ∧
    AR 15 (pathUnion (List.replicate 7 2)) = 61 := by
  repeat' apply And.intro
  all_goals
    rw [matching_formula _ _ (by decide) (by decide)]
    decide

end Papers.arxiv_2612_35802
