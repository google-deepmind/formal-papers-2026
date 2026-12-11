module

/-
Copyright 2026 Chunyang Wang
Released under Apache 2.0 license as described in the file LICENSE.

Source: Chunyang Wang, Yuichi Yoshida, and Zihan Zhang, arXiv:2607.10119v1.
-/

public import Papers.arxiv_2607_10119.CycleComparisonWeights
public import Papers.arxiv_2607_10119.CycleComparisonResidual
public import Papers.arxiv_2607_10119.Tensorization
import Papers.arxiv_2607_10119.ChordalACSE
import Papers.arxiv_2607_10119.EntropyExtension
import Mathlib.Tactic

/-!
# Approximate colorwise subadditivity on pinned cycles

Lemmas 4.6 and 4.7 combine the pinned-path inequality with the comparison
over unpinned cycle edges.
-/

namespace Papers.arxiv_2607_10119

public section

open InformationTheory SimpleGraph
open scoped BigOperators ENNReal
open Cslib.Probability.PMF (uniformOfFintype uniformOfFintype_apply uniformOfFintype_map_equiv)

private theorem uniform_mass_pos {X : Type*} [Fintype X] [Nonempty X] (x : X) :
    0 < (uniformOfFintype X x).toReal := by
  rw [uniformOfFintype_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast]
  exact inv_pos.mpr (by exact_mod_cast Fintype.card_pos)

private theorem uniform_conditioning {X A : Type*} [Fintype X] [Nonempty X]
    [DecidableEq A] (obs : X → A) (a : A)
    (ha : 0 < fiberMass (uniformOfFintype X) obs a) [Nonempty {x // obs x = a}] :
    conditionalPMF (uniformOfFintype X) obs a ha = uniformOfFintype {x // obs x = a} := by
  obtain ⟨⟨x, hx⟩⟩ := (inferInstance : Nonempty {x // obs x = a})
  subst a
  exact conditional_uniform obs x ha

variable {n : ℕ} {C : Type*} [Fintype C] {ξ ζ : C}
variable [Nonempty (PinnedCycleColoring n ξ ζ)]
variable [DecidableEq C]

private theorem acse_cycleComparisonPath (e : Fin (n + 2)) (hq : 3 ≤ Fintype.card C)
    (hne : ξ ≠ ζ) :
    ACSE (cycleComparisonPathLaw (ξ := ξ) (ζ := ζ) e) (fun τ v ↦ τ.val v)
      (1 / ((Fintype.card C : ℝ) - 2)) := by
  classical
  let X := CyclePathColoring e ξ ζ
  let _ : Nonempty X := Nonempty.map (pinnedCycleToPath e) inferInstance
  let G := cycleDeletedPath e
  have ha : G.Adj 0 (Fin.last (n + 2)) := cycleDeletedPath_pinned_edge_adj e
  let κ := edgePinColoring (G := G) 0 (Fin.last (n + 2)) ξ ζ hne
  let eqv : X ≃ PinnedColoring {0, Fin.last (n + 2)} κ :=
    edgePinnedColoringEquiv 0 (Fin.last (n + 2)) ha.ne ξ ζ hne
  let _ : Nonempty (PinnedColoring {0, Fin.last (n + 2)} κ) := Nonempty.map eqv inferInstance
  let _ : DecidablePred (fun σ : G.Coloring C ↦
      ∀ u : ({0, Fin.last (n + 2)} : Set (Fin (n + 3))), σ u.val = κ u) :=
    fun _ ↦ Classical.propDecidable _
  have h := acse_pinned_chordal (cycleDeletedPath_isAcyclic e).isChordal
    (isClique_pair.mpr (fun _ ↦ ha)) κ hq
  refine ⟨h.1, fun f hf ↦ ?_⟩
  have hmap : ACSE ((uniformOfFintype X).map eqv) (fun x v ↦ x.val v)
      (1 / ((Fintype.card C : ℝ) - 2)) := by
    rw [uniformOfFintype_map_equiv]
    convert h
  have h' := hmap.2 (fun y ↦ f (eqv.symm y)) (fun y ↦ hf (eqv.symm y))
  rw [entropy_map_equiv] at h'
  have hval (x : X) : (eqv x).val = x.val :=
    edgePinnedColoringEquiv_val 0 (Fin.last (n + 2)) ha.ne ξ ζ hne x
  simp only [expectedConditionalEntropy_map_equiv, Equiv.symm_apply_apply, hval] at h'
  unfold cycleComparisonPathLaw
  dsimp only
  convert h'

omit [DecidableEq C] in
private theorem color_entropy_loss_bound {X V : Type*} [Fintype X] (μ : PMF X)
    (config : X → V → C) (hq : 3 ≤ Fintype.card C)
    (h : ACSE μ config (1 / ((Fintype.card C : ℝ) - 2)))
    (f : X → ℝ) (hf : ∀ x, 0 ≤ f x) :
    (∑ c, entropy μ
      (conditionalExpectation μ (fun x ↦ {v : V | config x v = c}) f)) ≤ 2 * entropy μ f := by
  let stat := fun c (x : X) ↦ {v : V | config x v = c}
  have hs (c : C) := (law_total_entropy μ (stat c) f).symm
  have hs' : (∑ c, entropy μ (conditionalExpectation μ (stat c) f)) +
      (∑ c, expectedConditionalEntropy μ (stat c) f) = (Fintype.card C : ℝ) * entropy μ f := by
    simp only [← Finset.sum_add_distrib, hs, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hq' : (3 : ℝ) ≤ Fintype.card C := by exact_mod_cast hq
  have hn : (2 : ℝ) < Fintype.card C := by linarith
  have h' := mul_le_mul_of_nonneg_left (h.2 f hf) (sub_nonneg.mpr hn.le)
  change ((Fintype.card C : ℝ) - 2) * entropy μ f ≤
    ((Fintype.card C : ℝ) - 2) * ((1 / ((Fintype.card C : ℝ) - 2)) *
      ∑ c, expectedConditionalEntropy μ (stat c) f) at h'
  rw [← mul_assoc, mul_one_div_cancel (sub_pos.mpr hn).ne', one_mul] at h'
  change (∑ c, entropy μ (conditionalExpectation μ (stat c) f)) ≤ _
  linarith

private theorem cycleWeightedEntropy_single_edge
    (e : Fin (n + 2)) (hq : 3 ≤ Fintype.card C) (hne : ξ ≠ ζ)
    (f : PinnedCycleColoring n ξ ζ → ℝ) (hf : ∀ x, 0 ≤ f x)
    (hmean : expectation (uniformOfFintype (PinnedCycleColoring n ξ ζ)) f = 1) :
    let μ := uniformOfFintype (PinnedCycleColoring n ξ ζ)
    (∑ c, expectation μ (fun σ ↦
      cycleComparisonWeight (cyclePinnedEdgeWeight (ξ := ξ) (ζ := ζ) e c (σ.val.colorClass c)) *
        klFun (conditionalExpectation μ (fun τ ↦ τ.val.colorClass c) f σ))) ≤ 2 * entropy μ f :=
  by
    classical
    let X := PinnedCycleColoring n ξ ζ
    let Y := CyclePathColoring e ξ ζ
    let d := pinnedCycleCompletionEquiv e ξ ζ
    let _ : Nonempty Y := Nonempty.map (pinnedCycleToPath e) inferInstance
    let _ : Nonempty {τ : Y // closesCycle τ = true} := Nonempty.map d inferInstance
    let μ := uniformOfFintype X
    let ν : PMF Y := cycleComparisonPathLaw e
    let F (τ : Y) := if he : closesCycle τ = true then f (d.symm ⟨τ, he⟩) else 0
    let F₁ (τ : Y) := if closesCycle τ = true then F τ else 1
    let obs (c : C) (τ : Y) := τ.val.colorClass c
    have he : 0 < fiberMass ν closesCycle true := by
      obtain ⟨σ⟩ := (inferInstance : Nonempty X)
      have hp : 0 < (ν (d σ).val).toReal := uniform_mass_pos (d σ).val
      simpa only [(d σ).property] using fiberMass_pos ν closesCycle hp
    have hF (σ : X) : F (d σ).val = f σ := by
      have hx : (⟨(d σ).val, (d σ).property⟩ : {τ : Y // closesCycle τ = true}) = d σ :=
        Subtype.ext rfl
      simp only [F, dite_eq_left (d σ).property, hx, Equiv.symm_apply_apply]
    have hF' : ∀ τ : Y, 0 ≤ F τ := by
      intro τ
      by_cases ha : closesCycle τ = true <;> simp [F, ha, hf]
    have hν_cond : conditionalPMF ν closesCycle true he = μ.map d := by
      have h := uniformOfFintype_map_equiv d
      exact (uniform_conditioning closesCycle true he).trans h.symm
    have hmean_cond : expectation (conditionalPMF ν closesCycle true he)
        (fun τ ↦ F τ.val) = 1 := by
      rw [hν_cond, expectation_map_equiv]
      simpa only [hF] using hmean
    have hEnt : entropy ν F₁ = fiberMass ν closesCycle true * entropy μ f := by
      have hext := entropy_extend_one ν closesCycle true he (fun τ ↦ F τ.val) hmean_cond
      rw [hν_cond, entropy_map_equiv] at hext
      have hF₁eq : (fun τ : Y ↦ if ht : closesCycle τ = true then
          F (⟨τ, ht⟩ : {x : Y // closesCycle x = true}).val else 1) = F₁ := by
        funext τ
        by_cases ht : closesCycle τ = true <;> simp [F₁, ht]
      simpa only [hF, hF₁eq] using hext
    have heach (c : C) :
        fiberMass ν closesCycle true * expectation μ (fun σ ↦
          cycleComparisonWeight (cyclePinnedEdgeWeight (ξ := ξ) (ζ := ζ) e c
            (σ.val.colorClass c)) *
            klFun (conditionalExpectation μ (fun τ ↦ τ.val.colorClass c) f σ)) ≤
          entropy ν (conditionalExpectation ν (obs c) F₁) := by
      have h := weighted_observation_entropy_le_reference ν closesCycle he (obs c) F hF' hmean_cond
      dsimp only at h
      rw [hν_cond, expectation_map_equiv] at h
      have hObs (σ : X) : obs c (d σ).val = σ.val.colorClass c := by
        have hd : (d σ).val = pinnedCycleToPath e σ :=
          pinnedCycleCompletionEquiv_apply_val e ξ ζ σ
        rw [hd]
        rfl
      simpa only [conditionalExpectation_map_equiv, hF, hObs, cyclePinnedEdgeWeight] using h
    have hs := Finset.sum_le_sum (s := (Finset.univ : Finset C)) fun c _ ↦ heach c
    rw [← Finset.mul_sum] at hs
    have ha := acse_cycleComparisonPath e hq hne
    have hF₁ (τ : Y) : 0 ≤ F₁ τ := by
      by_cases ht : closesCycle τ = true <;> simp [F₁, ht, hF']
    have hL := color_entropy_loss_bound ν (fun τ v ↦ τ.val v) hq ha F₁ hF₁
    change (∑ c, entropy ν (conditionalExpectation ν (obs c) F₁)) ≤ _ at hL
    rw [hEnt, mul_left_comm] at hL
    exact (mul_le_mul_iff_of_pos_left he).mp (hs.trans hL)

private theorem cycleWeightedEntropy
    (hq : 3 ≤ Fintype.card C) (hne : ξ ≠ ζ)
    (f : PinnedCycleColoring n ξ ζ → ℝ) (hf : ∀ x, 0 ≤ f x)
    (hmean : expectation (uniformOfFintype (PinnedCycleColoring n ξ ζ)) f = 1) :
    let μ := uniformOfFintype (PinnedCycleColoring n ξ ζ)
    (∑ c, expectation μ (fun σ ↦
      cycleMeanComparisonWeight (ξ := ξ) (ζ := ζ) c (σ.val.colorClass c) *
        klFun (conditionalExpectation μ (fun τ ↦ τ.val.colorClass c) f σ))) ≤ 2 * entropy μ f :=
  by
    let X := PinnedCycleColoring n ξ ζ
    let μ := uniformOfFintype X
    let g (c : C) (e : Fin (n + 2)) (σ : X) :=
      cycleComparisonWeight (cyclePinnedEdgeWeight (ξ := ξ) (ζ := ζ) e c (σ.val.colorClass c)) *
        klFun (conditionalExpectation μ (fun τ ↦ τ.val.colorClass c) f σ)
    have havg (c : C) :
        expectation μ (fun σ ↦
          cycleMeanComparisonWeight (ξ := ξ) (ζ := ζ) c (σ.val.colorClass c) *
            klFun (conditionalExpectation μ (fun τ ↦ τ.val.colorClass c) f σ)) =
          (∑ e : Fin (n + 2), expectation μ (g c e)) / (n + 2 : ℕ) := by
      simp only [cycleMeanComparisonWeight, div_mul_eq_mul_div, Finset.sum_mul]
      change expectation μ (fun x ↦ (∑ e, g c e x) / (n + 2 : ℕ)) = _
      simp only [expectation, ← mul_div_assoc, ← Finset.sum_div, Finset.mul_sum]
      rw [Finset.sum_comm]
    change (∑ c, expectation μ (fun σ ↦
      cycleMeanComparisonWeight (ξ := ξ) (ζ := ζ) c (σ.val.colorClass c) *
        klFun (conditionalExpectation μ (fun τ ↦ τ.val.colorClass c) f σ))) ≤ 2 * entropy μ f
    rw [show (∑ c, expectation μ (fun σ ↦
      cycleMeanComparisonWeight (ξ := ξ) (ζ := ζ) c (σ.val.colorClass c) *
        klFun (conditionalExpectation μ (fun τ ↦ τ.val.colorClass c) f σ))) =
      (∑ e, ∑ c, expectation μ (g c e)) / (n + 2 : ℕ) by
        simp only [havg, ← Finset.sum_div]
        rw [Finset.sum_comm]]
    have hn : 0 < ((n + 2 : ℕ) : ℝ) := by positivity
    apply (div_le_iff₀ hn).mpr
    calc
      _ ≤ ∑ _ : Fin (n + 2), 2 * entropy μ f := by
        exact Finset.sum_le_sum fun e _ ↦ cycleWeightedEntropy_single_edge e hq hne f hf hmean
      _ = _ := by simp [nsmul_eq_mul, mul_comm]

/-- Lemma 4.7. The refined one-color entropy reveal bound for a pinned cycle. -/
theorem refined_entropy_pinnedCycle (hq : 3 ≤ Fintype.card C) (hne : ξ ≠ ζ)
    (f : PinnedCycleColoring n ξ ζ → ℝ) (hf : ∀ x, 0 ≤ f x) :
    let μ := uniformOfFintype (PinnedCycleColoring n ξ ζ)
    ((Fintype.card C : ℝ) - 2) * (1 - Real.log 2) * entropy μ f ≤
      (∑ c, expectedConditionalEntropyWhen μ (fun σ ↦ σ.val.colorClass c) (· ≠ ∅) f) +
      (1 - Real.log 2) * (∑ c, expectedConditionalEntropyWhen μ
        (fun σ ↦ σ.val.colorClass c) (· = ∅) f) := by
  classical
  let μ := uniformOfFintype (PinnedCycleColoring n ξ ζ)
  let obs (c : C) (σ : PinnedCycleColoring n ξ ζ) := σ.val.colorClass c
  apply refined_cycle_entropy_of_mean_one μ uniform_mass_pos obs ∅ _ f hf
  intro g hg hmean
  exact refined_cycle_entropy_of_weighted_comparison μ uniform_mass_pos obs ∅
    (fun _ ↦ cycleResidualFraction) (cycleMeanComparisonWeight (ξ := ξ) (ζ := ζ))
    (fun _ σ ↦ cycleResidualFraction_nonneg _) (fun _ ↦ cycleResidualFraction_empty)
    (fun σ ↦ sum_cycleResidualFraction σ.val)
    (fun c σ ↦ by simpa only [mul_comm (Real.log 2)] using cycleMeanComparisonWeight_bound c hq σ)
    g hg hmean
    (cycleWeightedEntropy hq hne g hg hmean)

omit [DecidableEq C] [Nonempty (PinnedCycleColoring n ξ ζ)] in
/-- Discarding the empty-class discount in the refined estimate gives ACSE. -/
theorem acse_of_refined_cycle_entropy {X V : Type*} [Fintype X]
    (μ : PMF X) (hμ : ∀ x, 0 < (μ x).toReal) (config : X → V → C)
    (hq : 3 ≤ Fintype.card C)
    (hRefined : ∀ f : X → ℝ, (∀ x, 0 ≤ f x) →
      ((Fintype.card C : ℝ) - 2) * (1 - Real.log 2) * entropy μ f ≤
        (∑ c, expectedConditionalEntropyWhen μ (fun x ↦ {v | config x v = c}) (· ≠ ∅) f) +
        (1 - Real.log 2) * (∑ c, expectedConditionalEntropyWhen μ
          (fun x ↦ {v | config x v = c}) (· = ∅) f)) :
    ACSE μ config (1 / (((Fintype.card C : ℝ) - 2) * (1 - Real.log 2))) := by
  have hq' : (3 : ℝ) ≤ Fintype.card C := by exact_mod_cast hq
  have hlog₀ : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hlog₁ : Real.log 2 < 1 := by
    have := Real.log_lt_sub_one_of_pos (by norm_num : (0 : ℝ) < 2) (by norm_num)
    linarith
  have hpos : 0 < ((Fintype.card C : ℝ) - 2) * (1 - Real.log 2) :=
    mul_pos (by linarith) (by linarith)
  refine ⟨one_div_pos.mpr hpos, fun f hf ↦ ?_⟩
  let obs (c : C) (x : X) : Set V := {v | config x v = c}
  have h := hRefined f hf
  have hpart (c : C) :
      expectedConditionalEntropyWhen μ (obs c) (· = ∅) f +
      expectedConditionalEntropyWhen μ (obs c) (· ≠ ∅) f = expectedConditionalEntropy μ (obs c) f :=
    expectedConditionalEntropyWhen_partition μ (obs c) (· = ∅) f
  have hsum : (∑ c, expectedConditionalEntropyWhen μ (obs c) (· = ∅) f) +
      (∑ c, expectedConditionalEntropyWhen μ (obs c) (· ≠ ∅) f) =
        ∑ c, expectedConditionalEntropy μ (obs c) f := by
    simp only [← Finset.sum_add_distrib, hpart]
  have hnonneg : 0 ≤ ∑ c, expectedConditionalEntropyWhen μ (obs c) (· = ∅) f := by
    exact Finset.sum_nonneg fun c _ ↦
      expectedConditionalEntropyWhen_nonneg μ hμ (obs c) (· = ∅) f hf
  change entropy μ f ≤ (1 / _) * ∑ c, expectedConditionalEntropy μ (obs c) f
  rw [one_div, ← div_eq_inv_mul, le_div_iff₀ hpos]
  nlinarith only [h, hsum, mul_nonneg hlog₀ hnonneg]

/-- Lemma 4.6. Pinned cycle colorings satisfy approximate colorwise
subadditivity with the stated constant. -/
theorem acse_pinnedCycle (hq : 3 ≤ Fintype.card C) (hne : ξ ≠ ζ) :
    ACSE (uniformOfFintype (PinnedCycleColoring n ξ ζ)) (fun σ v ↦ σ.val v)
      (1 / (((Fintype.card C : ℝ) - 2) * (1 - Real.log 2))) :=
  acse_of_refined_cycle_entropy _ uniform_mass_pos _ hq (refined_entropy_pinnedCycle hq hne)

omit [Nonempty (PinnedCycleColoring n ξ ζ)] in
/-- Lemma 4.6, with existence of a pinned coloring obtained from the palette size. -/
theorem acse_pinnedCycle_of_three_colors (hq : 3 ≤ Fintype.card C) (hne : ξ ≠ ζ) :
    let _ : Nonempty (PinnedCycleColoring n ξ ζ) := nonempty_pinnedCycleColoring hq ξ ζ hne
    ACSE (uniformOfFintype (PinnedCycleColoring n ξ ζ)) (fun σ v ↦ σ.val v)
      (1 / (((Fintype.card C : ℝ) - 2) * (1 - Real.log 2))) := by
  let _ : Nonempty (PinnedCycleColoring n ξ ζ) := nonempty_pinnedCycleColoring hq ξ ζ hne
  exact acse_pinnedCycle hq hne

end

end Papers.arxiv_2607_10119
