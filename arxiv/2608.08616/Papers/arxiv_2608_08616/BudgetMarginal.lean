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

public import Papers.arxiv_2608_08616.BudgetTree
public import Papers.arxiv_2608_08616.RandMargEst

import Mathlib.Tactic.Linarith

/-!
# Recursive randomized estimation under two budgets

The recursion is on the number of active constraints. A selected tree determines the
rejection list and the smaller instances. Only then are the reciprocal estimates started.
All random choices, recursive calls and products use what remains of the original budgets.
-/

public section

namespace Papers.arxiv_2608_08616.Budgeted

variable {V : Type*} {Q : V → Type*} {C : Type*} [DecidableEq V]
  [∀ v, Fintype (Q v)] [∀ v, Nonempty (Q v)]

variable {m : DrawMode}

/-- Use Algorithm 3 with a single constraint test as its update oracle. -/
@[expose] noncomputable def singleton (m : DrawMode) (Φ : CSPFormula V Q C) (c : C) : Budgeted ℝ :=
  ((testScope m Φ c).map 0 (fun z => if z.1 then (1 : ℝ) else 0)).reciprocal

lemma singleton_realizes [Fintype V] (hq : ∀ v, m.fits (Q v))
    (Φ : CSPFormula V Q C) {c : C} (hc : Φ.violProb c < 1) :
    (singleton m Φ c).Realizes m (singletonRecipPMF Φ c) := by
  rw [singleton, singletonRecipPMF]
  refine Realizes.reciprocal ((testScope_realizes hq Φ c).map _ _) ?_
  rwa [singletonViolPMF_nonzeroProb]

/-- The two implementations of the arithmetic in Algorithm 2 share the search and
recursion. Only the numeric representation and its operations vary. -/
structure MarginalOps (α : Type) where
  /-- Value of a violation flag. -/
  indicator : Bool → α
  /-- Algorithm 3 for the given representation. -/
  recip : Budgeted α → Budgeted α
  /-- Independent product. -/
  prod : List (Budgeted α) → Budgeted α
  /-- Product of the two groups. -/
  multiply : Budgeted α → Budgeted α → Budgeted α
  /-- Multiply by the sign corresponding to the given exponent. -/
  sign : ℕ → α → α

/-- Arithmetic with one step per operation. -/
@[expose] noncomputable def realOps : MarginalOps ℝ where
  indicator b := if b then 1 else 0
  recip := reciprocal
  prod := product 1
  multiply := mul 1
  sign n x := (-1 : ℝ) ^ n * x

variable [DecidableEq C] [LinearOrder C]

/-- Interruptible Algorithm 2. A failed tree test returns zero normally. Interruption in
any subcomputation propagates all the way out of the current product. -/
@[expose] noncomputable def marginalWith {α : Type} (o : MarginalOps α) (m : DrawMode)
    (Φ : CSPFormula V Q C) (𝒞 : Finset C) (c₀ : C) : Budgeted α :=
  if c₀ ∈ 𝒞 then
    (select m Φ 𝒞 c₀).bind fun opt =>
      match opt with
      | none => ret (o.indicator false)
      | some T =>
        (rejected Φ 𝒞 c₀ T).bind fun R =>
          (subproblems Φ 𝒞 c₀ T).bind fun A =>
            let recR := o.prod ((R.sort (· ≤ ·)).map fun c =>
              o.recip ((testScope m Φ c).map 0 fun z => o.indicator z.1))
            let recD := o.prod (A.map fun e =>
              if _hlt : e.1.card < 𝒞.card then o.recip (marginalWith o m Φ e.1 e.2)
              else ret (o.indicator true))
            (o.multiply recR recD).map 1 (o.sign (T.card - 1))
  else ret (o.indicator false)
termination_by 𝒞.card
decreasing_by exact _hlt

/-- Algorithm 2 with the arithmetic step counts of the moment model. -/
@[expose] noncomputable def marginal (m : DrawMode) (Φ : CSPFormula V Q C) (𝒞 : Finset C)
    (c₀ : C) : Budgeted ℝ :=
  marginalWith realOps m Φ 𝒞 c₀

lemma prep_cost {α β : Type*} (m n : ℕ) (f : α → β) (μ : CostedPMF α) :
    costMap (1 + m + n) f μ = addCost 0 m (addCost 0 n (costMap 1 f μ)) := by
  rw [addCost, addCost, costMap, costMap, PMF.map_comp, PMF.map_comp]
  refine congrArg (fun g => μ.map g) (funext fun x => ?_)
  simp only [Function.comp_apply, Nat.add_zero, Nat.add_assoc, Nat.add_comm m n]

variable [Fintype V] [Finite C]

/-- Exact comparison for every active subfamily. The LLL hypothesis supplies the termination
of the reciprocal loops, including those using a recursively constructed oracle. -/
theorem marginal_realizes (hq : ∀ v, m.fits (Q v))
    (Φ : CSPFormula V Q C) {𝒞 : Finset C} {p : ℝ} {D : ℕ}
    (hLLL : Φ.SatisfiesCountingLLL 𝒞 p D) (hD : 1 ≤ D) :
    ∀ 𝒟 ⊆ 𝒞, ∀ c₀ ∈ 𝒟, (marginal m Φ 𝒟 c₀).Realizes m (randMargEstPMF Φ 𝒟 c₀) := by
  have hp : p < 1 := by linarith [countingLLL_p_lt_inv_40 hD hLLL.lll]
  have hcorr := randMargEstPMF_correctness Φ hLLL hD
  suffices h : ∀ n : ℕ, ∀ 𝒟 ⊆ 𝒞, 𝒟.card = n → ∀ c₀ ∈ 𝒟,
      (marginal m Φ 𝒟 c₀).Realizes m (randMargEstPMF Φ 𝒟 c₀) by
    exact fun 𝒟 hsub => h 𝒟.card 𝒟 hsub rfl
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro 𝒟 h𝒟 hcard c₀ hc₀
    rw [marginal, marginalWith, randMargEstPMF, ite_eq_left hc₀, dite_eq_left hc₀]
    refine (select_realizes hq Φ 𝒟 c₀).bind_support fun z hz => ?_
    cases ht : z.val with
    | none => exact (ret_implements 0).realizes _
    | some T =>
      have hT := selectTreePMF_support_some_mem Φ hc₀ hz ht
      obtain ⟨hs, hr, _⟩ := (Φ.mem_twoTrees_iff _ _ _).mp hT
      dsimp only [realOps]
      rw [prep_cost]
      refine (rejected_computes _ _ _ _).then_realizes ?_
      refine (subproblems_computes _ _ _ _).then_realizes ?_
      refine Realizes.map (Realizes.mul ?_ ?_ _) _ _
      · refine product_realizes _ _ fun c hc => singleton_realizes hq _ ?_
        rw [rejectedScan_val Φ hT, Finset.mem_sort] at hc
        have hm := (canonicalTreeState_spec Φ hc₀ hr).rejected_sub hc
        exact (hLLL.violProb_le c (h𝒟 hm)).trans_lt hp
      · refine product_realizes _ _ fun e he => ?_
        rw [buildChildren_val] at he
        obtain ⟨i, _, rfl⟩ := List.mem_map.mp he
        have hlt := nbrTwoPrefix_card_lt Φ hr hs (i.1 + 1)
        have hsub := ((nbrTwoPrefix_subset Φ hr hs (i.1 + 1)).trans
          (Finset.erase_subset _ _)).trans h𝒟
        have hd := nbrTwoList_getElem_mem_prefix Φ 𝒟 c₀ T i
        simp only [hlt, ↓reduceDIte]
        refine (ih _ (hcard ▸ hlt) _ hsub rfl _ hd).reciprocal ?_
        exact ((hcorr _ hsub _ hd).nonzeroProb_le.trans
          (hLLL.violProb_le _ (hsub hd))).trans_lt hp

end Papers.arxiv_2608_08616.Budgeted
