module

/-
Copyright 2026 Chunyang Wang
Released under Apache 2.0 license as described in the file LICENSE.

Source: Chunyang Wang, Yuichi Yoshida, and Zihan Zhang, arXiv:2607.10119v1.
-/

public import Papers.arxiv_2607_10119.CycleComparisonPinned
public import Papers.arxiv_2607_10119.CycleComparisonMeasure
public import Cslib.Probability.PMF
import CslibFrontier.Probability.PMF.Map
import Mathlib.Tactic

/-!
# The comparison weights for deleted-edge paths

Claim 4.10 combines a fiber count with the number of unpinned edges incident
to the revealed class.
-/

namespace Papers.arxiv_2607_10119

public section

open SimpleGraph
open scoped BigOperators ENNReal
open Cslib.Probability.PMF (uniformOfFintype uniformOfFintype_map_apply)

variable {n : ℕ} {C : Type*} [Fintype C] [DecidableEq C] {ξ ζ : C}
variable [Nonempty (PinnedCycleColoring n ξ ζ)]

/-- The uniform law on pinned colorings of the path obtained by deleting an edge. -/
@[expose] noncomputable def cycleComparisonPathLaw (e : Fin (n + 2)) :
    PMF (CyclePathColoring e ξ ζ) := by
  let _ : Nonempty (CyclePathColoring e ξ ζ) := Nonempty.map (pinnedCycleToPath e) inferInstance
  exact uniformOfFintype _

/-- The probability of closing the path to a cycle, given the revealed class. -/
@[expose] noncomputable def cyclePinnedEdgeWeight (e : Fin (n + 2)) (c : C)
    (I : Set (Fin (n + 3))) : ℝ :=
  cycleComparisonEventProbability (cycleComparisonPathLaw (ξ := ξ) (ζ := ζ) e)
    closesCycle (fun τ ↦ τ.val.colorClass c) I

variable {Ω A : Type*} [Fintype Ω]

private theorem fiberMass_uniform_eq_card [Nonempty Ω] (obs : Ω → A) (a : A) :
    fiberMass (uniformOfFintype Ω) obs a =
      (Nat.card {x // obs x = a} : ℝ) / (Fintype.card Ω : ℝ) := by
  rw [← pmf_map_toReal_eq_fiberMass, uniformOfFintype_map_apply, ENNReal.toReal_div,
    ENNReal.toReal_natCast, ENNReal.toReal_natCast]

omit [Fintype C] [Nonempty (PinnedCycleColoring n ξ ζ)] in
private def comparisonJointFiber (e : Fin (n + 2)) (c : C) (I : Set (Fin (n + 3))) :
    {τ : CyclePathColoring e ξ ζ // (closesCycle τ, τ.val.colorClass c) = (true, I)} ≃
      {τ : ComparisonPathFiber e ξ ζ c I // τ.val.val e.castSucc ≠ τ.val.val e.succ} where
  toFun τ := ⟨⟨τ.val, congrArg Prod.snd τ.property⟩,
    of_decide_eq_true (congrArg Prod.fst τ.property)⟩
  invFun τ := ⟨τ.val.val, Prod.ext (decide_eq_true τ.property) τ.val.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

private theorem cyclePinnedEdgeWeight_eq_ratio (e : Fin (n + 2)) (c : C)
    (σ : PinnedCycleColoring n ξ ζ) :
    let I := σ.val.colorClass c
    cyclePinnedEdgeWeight (ξ := ξ) (ζ := ζ) e c I =
      (Nat.card {τ : ComparisonPathFiber e ξ ζ c I //
          τ.val.val e.castSucc ≠ τ.val.val e.succ} : ℝ) /
        (Nat.card (ComparisonPathFiber e ξ ζ c I) : ℝ) := by
  let I := σ.val.colorClass c
  let _ : Nonempty (CyclePathColoring e ξ ζ) := ⟨pinnedCycleToPath e σ⟩
  let _ : Nonempty (ComparisonPathFiber e ξ ζ c I) := ⟨⟨pinnedCycleToPath e σ, rfl⟩⟩
  have hcard : (Fintype.card (CyclePathColoring e ξ ζ) : ℝ) ≠ 0 := by
    exact_mod_cast Fintype.card_ne_zero
  have hfiber : (Nat.card (ComparisonPathFiber e ξ ζ c I) : ℝ) ≠ 0 := by
    exact_mod_cast Nat.card_pos.ne'
  change cycleComparisonEventProbability (uniformOfFintype (CyclePathColoring e ξ ζ))
    closesCycle (fun τ ↦ τ.val.colorClass c) I = _
  rw [cycleComparisonEventProbability_eq_div, fiberMass_uniform_eq_card, fiberMass_uniform_eq_card,
    Nat.card_congr (comparisonJointFiber e c I)]
  field_simp
  ring

/-- At least half of the deleted-path colorings close to a cycle for a revealed
class that actually occurs on the pinned cycle. -/
theorem one_half_le_cyclePinnedEdgeWeight (e : Fin (n + 2)) (c : C)
    (hq : 3 ≤ Fintype.card C) (σ : PinnedCycleColoring n ξ ζ) :
    1 / 2 ≤ cyclePinnedEdgeWeight (ξ := ξ) (ζ := ζ) e c (σ.val.colorClass c) := by
  classical
  let I := σ.val.colorClass c
  let F := ComparisonPathFiber e ξ ζ c I
  let _ : Nonempty F := ⟨⟨pinnedCycleToPath e σ, rfl⟩⟩
  let P : F → Prop := fun τ ↦ τ.val.val e.castSucc = τ.val.val e.succ
  have hd : (0 : ℝ) < Nat.card F := by exact_mod_cast Nat.card_pos
  have hcards : Nat.card {x : F // P x} + Nat.card {x : F // ¬ P x} = Nat.card F := by
    simp only [Nat.card_eq_fintype_card, Fintype.card_subtype_compl]
    exact Nat.add_sub_of_le (Fintype.card_subtype_le _)
  have hc := cyclePathFiber_bad_count_le_good e (c := c) hq σ
  change Nat.card {x : F // P x} ≤ Nat.card {x : F // ¬ P x} at hc
  have hn : Nat.card F ≤ 2 * Nat.card {x : F // ¬ P x} := by omega
  rw [cyclePinnedEdgeWeight_eq_ratio e c σ, le_div_iff₀ hd, div_mul_eq_mul_div, one_mul,
    div_le_iff₀ (by norm_num : (0 : ℝ) < 2), mul_comm]
  exact_mod_cast hn

/-- The closure event is certain when an endpoint of the deleted edge is revealed. -/
theorem cyclePinnedEdgeWeight_eq_one_of_incident (e : Fin (n + 2)) (c : C)
    (σ : PinnedCycleColoring n ξ ζ) (hi : σ.val e.castSucc = c ∨ σ.val e.succ = c) :
    cyclePinnedEdgeWeight (ξ := ξ) (ζ := ζ) e c (σ.val.colorClass c) = 1 := by
  let I := σ.val.colorClass c
  let F := ComparisonPathFiber e ξ ζ c I
  let _ : Nonempty F := ⟨⟨pinnedCycleToPath e σ, rfl⟩⟩
  have hs := σ.val.valid (cycle_unpinned_edge_adj e)
  have hg (τ : F) : τ.val.val e.castSucc ≠ τ.val.val e.succ := by
    have hl := Set.ext_iff.mp τ.property e.castSucc
    have hr := Set.ext_iff.mp τ.property e.succ
    change τ.val.val e.castSucc = c ↔ σ.val e.castSucc = c at hl
    change τ.val.val e.succ = c ↔ σ.val e.succ = c at hr
    intro he
    rcases hi with h | h
    · exact hs (h.trans (hr.mp (he.symm.trans (hl.mpr h))).symm)
    · exact hs ((hl.mp (he.trans (hr.mpr h))).trans h.symm)
  let d := Equiv.subtypeUnivEquiv hg
  have hcard : (Nat.card F : ℝ) ≠ 0 := by exact_mod_cast Nat.card_pos.ne'
  rw [cyclePinnedEdgeWeight_eq_ratio e c σ, Nat.card_congr d, div_self hcard]

/-- The unpinned edges incident to a given set of revealed vertices. -/
noncomputable def cycleIncidentEdges (I : Set (Fin (n + 3))) : Finset (Fin (n + 2)) := by
  classical
  exact Finset.univ.filter (fun e ↦ e.castSucc ∈ I ∨ e.succ ∈ I)

/-- The fraction of unpinned edges without a revealed endpoint. -/
noncomputable def cycleResidualFraction (I : Set (Fin (n + 3))) : ℝ :=
  1 - (cycleIncidentEdges I).card / (n + 2 : ℕ)

omit [Fintype C] [DecidableEq C] [Nonempty (PinnedCycleColoring n ξ ζ)] in
theorem cycleResidualFraction_nonneg (I : Set (Fin (n + 3))) :
    0 ≤ cycleResidualFraction I := by
  have hn : 0 < ((n + 2 : ℕ) : ℝ) := by positivity
  have hc : (cycleIncidentEdges I).card ≤ n + 2 := by
    simpa only [Fintype.card_fin] using (Finset.card_le_univ (cycleIncidentEdges I))
  unfold cycleResidualFraction
  apply sub_nonneg.mpr
  rw [div_le_iff₀ hn, one_mul]
  exact_mod_cast hc

omit [Fintype C] [DecidableEq C] [Nonempty (PinnedCycleColoring n ξ ζ)] in
theorem cycleResidualFraction_empty : cycleResidualFraction (∅ : Set (Fin (n + 3))) = 1 := by
  simp [cycleResidualFraction, cycleIncidentEdges]

omit [DecidableEq C] [Nonempty (PinnedCycleColoring n ξ ζ)] in
theorem sum_cycleResidualFraction (σ : (cycleGraph (n + 3)).Coloring C) :
    (∑ c, cycleResidualFraction (σ.colorClass c)) = (Fintype.card C : ℝ) - 2 := by
  classical
  have hc (e : Fin (n + 2)) : σ e.castSucc ≠ σ e.succ := σ.valid (cycle_unpinned_edge_adj e)
  have hd : (∑ c : C, (cycleIncidentEdges (σ.colorClass c)).card) = 2 * (n + 2) := by
    calc
      _ = ∑ c : C, ∑ e : Fin (n + 2),
          ((if σ e.castSucc = c then 1 else 0) + (if σ e.succ = c then 1 else 0)) := by
        apply Finset.sum_congr rfl
        intro c _
        simp only [cycleIncidentEdges, Finset.card_eq_sum_ones, Finset.sum_filter]
        apply Finset.sum_congr rfl
        intro e _
        have hLeft : e.castSucc ∈ σ.colorClass c ↔ σ e.castSucc = c := Iff.rfl
        have hRight : e.succ ∈ σ.colorClass c ↔ σ e.succ = c := Iff.rfl
        by_cases h₁ : σ e.castSucc = c
        · have h₂ : σ e.succ ≠ c := fun h ↦ hc e (h₁.trans h.symm)
          simp [hLeft, hRight, h₁, h₂]
        · by_cases h₂ : σ e.succ = c <;> simp [hLeft, hRight, h₁, h₂]
      _ = _ := by
        rw [Finset.sum_comm]
        simp [Finset.sum_add_distrib, mul_comm]
  have hn : ((n + 2 : ℕ) : ℝ) ≠ 0 := by positivity
  simp only [cycleResidualFraction, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, mul_one, ← Finset.sum_div, ← Nat.cast_sum, hd, Nat.cast_mul, Nat.cast_ofNat]
  rw [mul_div_cancel_right₀ _ hn]

/-- The average comparison weight over unpinned edges. -/
@[expose] noncomputable def cycleMeanComparisonWeight (c : C) (I : Set (Fin (n + 3))) : ℝ :=
  (∑ e : Fin (n + 2), cycleComparisonWeight (cyclePinnedEdgeWeight (ξ := ξ) (ζ := ζ) e c I)) /
    (n + 2 : ℕ)

/-- Claim 4.10 for the observation of one color class of a pinned cycle coloring. -/
theorem cycleMeanComparisonWeight_bound (c : C) (hq : 3 ≤ Fintype.card C)
    (σ : PinnedCycleColoring n ξ ζ) :
    1 - cycleMeanComparisonWeight (ξ := ξ) (ζ := ζ) c (σ.val.colorClass c) ≤
      cycleResidualFraction (σ.val.colorClass c) * Real.log 2 := by
  have h_incident (e : Fin (n + 2)) (he : e ∈ cycleIncidentEdges (σ.val.colorClass c)) :
      σ.val e.castSucc = c ∨ σ.val e.succ = c := by
    simp only [cycleIncidentEdges, Finset.mem_filter] at he
    exact he.2
  have h := cycleComparisonWeight_average_bound _
    (fun e ↦ cyclePinnedEdgeWeight (ξ := ξ) (ζ := ζ) e c (σ.val.colorClass c))
    (fun e he ↦ cyclePinnedEdgeWeight_eq_one_of_incident e c σ (h_incident e he))
    (fun e ↦ one_half_le_cyclePinnedEdgeWeight e c hq σ)
    (fun e ↦ cycleComparisonEventProbability_le_one _ _ _ _)
  simpa only [cycleMeanComparisonWeight, cycleResidualFraction, Fintype.card_fin] using h

end

end Papers.arxiv_2607_10119
