/-
Copyright 2026 Duo-Lei Wang
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
Duo-Lei Wang, Anti-Ramsey Numbers of Linear Forests with Even-Order Paths,
arXiv:2612.35802v1, https://arxiv.org/abs/2612.35802v1
CC BY 4.0, https://creativecommons.org/licenses/by/4.0/.
Lean adaptation of the author's companion formalization for the Formal Papers module system.
https://github.com/linmuidanya/even-forest-lean/tree/9a969f527ebd725c7401e3369b31a91b4520e416
-/

public import Papers.arxiv_2612_35802.Pairs
public import Papers.arxiv_2612_35802.Blocks

@[expose] public section

/-! Theorem 1.1 and the numerical and maximum formulations. See README.md. -/
namespace Papers.arxiv_2612_35802

theorem isolatedLower (n m : Nat) (F : List Nat) (hf : IsEvenLinearForest F)
    (hs : F.sum = 2*m) (hn : 2*m ≤ n) :
    antiRamsey n (matching m) ≤ antiRamsey n F :=
  monotoneAR (sandwich hf.2 hs).1 (by omega)

/-- The matching comparison for two components of order two, including the exceptional host. -/
theorem twoEdgeClassification (n : Nat) (F : List Nat) (hf : IsEvenLinearForest F)
    (hs : F.sum = 4) (hn : 4 ≤ n) :
    antiRamsey n F = if n = 4 then 3 else 1 := by
  rw [onlyTwoEdges hf hs]
  split
  · subst n; exact twoEdgesFour
  exact twoEdgesLarger (by omega)

/-- Main result, when no component is a single edge. -/
theorem antiRamsey_no_isolated_edge
    (n m : Nat) (orders : List Nat)
    (hF : IsEvenLinearForest orders) (hOrder : orders.sum = 2 * m)
    (hn : 2 * m ≤ n) (hNoEdge : 2 ∉ orders) :
    antiRamsey n orders = max (C m) (L m n) := by
  obtain ⟨a,b,ha,hb,hs,ht⟩ := splitExists hF hOrder hNoEdge
  apply Nat.le_antisymm _ (noEdgeLower hF hOrder hn hNoEdge)
  rw [← twoPaths ha (by omega) hs hn]
  exact monotoneAR (concatenate ht) (by simp [pair];omega)

/-- Main result, when a single edge occurs as a component. -/
theorem antiRamsey_has_isolated_edge
    (n m : Nat) (orders : List Nat)
    (hF : IsEvenLinearForest orders) (hOrder : orders.sum = 2 * m)
    (hn : 2 * m ≤ n) (hEdge : 2 ∈ orders) :
    antiRamsey n orders = antiRamsey n (List.replicate m 2) := by
  exact isolatedForest hF.2 hOrder hEdge hn

/-- The two cases in a single statement. -/
theorem antiRamsey_even_linear_forest
    (n m : Nat) (orders : List Nat)
    (hF : IsEvenLinearForest orders) (hOrder : orders.sum = 2 * m)
    (hn : 2 * m ≤ n) :
    antiRamsey n orders =
      if 2 ∈ orders then matchingValue n m else max (C m) (L m n) := by
  split
  · rename_i h
    have := sumLower (F := orders) (k := 2) fun i hi => (hF.2 i hi).1
    have := hF.1
    rw [antiRamsey_has_isolated_edge n m orders hF hOrder hn h]
    exact antiRamsey_matching n m (by omega) hn
  exact antiRamsey_no_isolated_edge n m orders hF hOrder hn (by assumption)

-- The printed version compares to the matching number itself.
theorem classification (n m : Nat) (F : List Nat)
    (hF : IsEvenLinearForest F) (hOrder : F.sum = 2*m) (hn : 2*m ≤ n) :
    antiRamsey n F =
      if 2 ∈ F then antiRamsey n (matching m) else max (C m) (L m n) := by
  split
  · exact antiRamsey_has_isolated_edge n m F hF hOrder hn (by assumption)
  exact antiRamsey_no_isolated_edge n m F hF hOrder hn (by assumption)

/-- Read Theorem 1.1 with the component constraints and both branches expanded.
    In particular the subtraction in the printed formula comes before the +1. -/
theorem classification_expanded (n m : Nat) (F : List Nat)
    (hk : 2 ≤ F.length) (he : ∀ k ∈ F, 2 ≤ k ∧ k % 2 = 0)
    (hs : F.sum = 2*m) (hn : 2*m ≤ n) :
    antiRamsey n F =
      if 2 ∈ F then antiRamsey n (List.replicate m 2)
      else max ((2*m-2)*(2*m-3)/2 + 1) ((m-2)*n - (m-1)*(m-2)/2 + 1) := by
  rw [classification n m F ⟨hk,he⟩ hs hn]
  have hb : chooseTwo (m-1) ≤ (m-2)*n := by
    have := Nat.mul_le_mul_left (m-2) (show m-1 ≤ n by omega)
    unfold chooseTwo
    rw [Nat.mul_comm,Nat.sub_sub,show 1+1=2 by rfl]
    omega
  have hL : L m n = (m-2)*n - chooseTwo (m-1) + 1 := by unfold L; omega
  rw [hL]
  simp only [matching,C,chooseTwo,Nat.sub_sub]

/-- The numerical answer is attained by an avoiding coloring and bounds
    every such coloring. This form does not use the maximum scan in its type. -/
theorem classification_maximum (n m : Nat) (F : List Nat)
    (hf : IsEvenLinearForest F) (hs : F.sum = 2*m) (hn : 2*m ≤ n) :
    let q := if 2 ∈ F then matchingValue n m else max (C m) (L m n)
    (∃ c : Coloring n, UsesColors c = q ∧ ¬ HasRainbowCopy c F) ∧
    (∀ c : Coloring n, ¬ HasRainbowCopy c F → UsesColors c ≤ q) := by
  intro q
  have he : antiRamsey n F = q := antiRamsey_even_linear_forest n m F hf hs hn
  have hu : ∀ c : Coloring n, avoids c F → UsesColors c ≤ q := arBound.mp (Nat.le_of_eq he)
  refine ⟨?_,hu⟩
  have hm : 2 ≤ m := by
    have := sumLower (F := F) (k := 2) fun i hi => (hf.2 i hi).1
    have := hf.1
    omega
  have hq : 0 < q := by
    have hk := cliqueKLower hm hn hs fun k hk => (hf.2 k hk).1
    unfold K at hk
    omega
  apply Classical.byContradiction
  intro h
  have hlt : antiRamsey n F ≤ q-1 := by
    apply arBound.mpr
    intro c hc
    have hne : UsesColors c ≠ q := fun hq => h ⟨c,hq,hc⟩
    have := hu c hc
    omega
  omega

end Papers.arxiv_2612_35802
