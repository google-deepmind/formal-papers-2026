module

/-
Copyright 2026 Chunyang Wang
Released under Apache 2.0 license as described in the file LICENSE.

Source: Chunyang Wang, Yuichi Yoshida, and Zihan Zhang, arXiv:2607.10119v1.
-/

public import Papers.arxiv_2607_10119.ChordalFiber
import Papers.arxiv_2607_10119.EntropyAttachment
import Papers.arxiv_2607_10119.EntropyPushforward
import Papers.arxiv_2607_10119.EntropyRefinement
import Mathlib.Tactic

/-!
# Colorwise subadditivity for chordal colorings

Deletion of an unpinned simplicial vertex preserves the uniform marginal and the
colorwise subadditivity constant.
-/

namespace Papers.arxiv_2607_10119

public section

open scoped BigOperators ENNReal
open Cslib.Probability.PMF
open SimpleGraph

variable {V C : Type*} [Fintype V] [Fintype C] {G : SimpleGraph V}

open Classical in
private theorem pinnedDeletion_fiberMass_ratio_eq [DecidableEq C] {v : V}
    (hvs : G.IsSimplicial v) {K : Set V} {κ : (G.induce K).Coloring C}
    [Nonempty (PinnedColoring K κ)] (hv : v ∉ K) (c : C) (d : Bool)
    (x y : PinnedColoring K κ) (h : (deletePinnedColoring v x).val.colorClass c =
      (deletePinnedColoring v y).val.colorClass c) :
    let μ := uniformOfFintype (PinnedColoring K κ)
    let r := deletePinnedColoring (κ := κ) v
    let joint (σ : PinnedColoring K κ) := (r σ, decide (σ.val v = c))
    fiberMass μ joint (r x, d) / fiberMass μ r (r x) =
      fiberMass μ joint (r y, d) / fiberMass μ r (r y) := by
  classical
  let μ := uniformOfFintype (PinnedColoring K κ)
  let r := deletePinnedColoring (κ := κ) v
  have hpos (z : PinnedColoring K κ) : 0 < (μ z).toReal := by
    simp only [μ, uniformOfFintype_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast]
    exact inv_pos.mpr (by exact_mod_cast Fintype.card_pos)
  have hx := fiberMass_pos μ r (hpos x)
  have hy := fiberMass_pos μ r (hpos y)
  have heq := pinnedDeletion_indicator_fiberMass_eq (G := G) (κ := κ) hvs hv c d x y h hx hy
  let obs (z : PinnedColoring K κ) := decide (z.val v = c)
  change fiberMass (conditionalPMF μ r (r x) hx) (fun z ↦ obs z.val) d =
    fiberMass (conditionalPMF μ r (r y) hy) (fun z ↦ obs z.val) d at heq
  rw [fiberMass_conditionalPMF_eq μ r (r x) hx obs d,
    fiberMass_conditionalPMF_eq μ r (r y) hy obs d] at heq
  exact heq

open Classical in
private theorem acse_pinned_delete_step {v : V} (hvs : G.IsSimplicial v) {K : Set V}
    {κ : (G.induce K).Coloring C} [Nonempty (PinnedColoring K κ)] (hv : v ∉ K)
    (hq : 3 ≤ Fintype.card C)
    (hsmall :
      let r := deletePinnedColoring (κ := κ) v
      let _ : Nonempty (PinnedColoring (retainedPinSet v K) (retainedPinColoring v κ)) :=
        Nonempty.map r inferInstance
      ACSE (uniformOfFintype (PinnedColoring (retainedPinSet v K) (retainedPinColoring v κ)))
        (fun x u ↦ x.val u) (1 / ((Fintype.card C : ℝ) - 2))) :
    ACSE (uniformOfFintype (PinnedColoring K κ)) (fun x u ↦ x.val u)
      (1 / ((Fintype.card C : ℝ) - 2)) := by
  classical
  let Ω := PinnedColoring K κ
  let Y := PinnedColoring (retainedPinSet v K) (retainedPinColoring v κ)
  let μ := uniformOfFintype Ω
  let r := deletePinnedColoring (κ := κ) v
  let : Nonempty Y := Nonempty.map r inferInstance
  let ν := uniformOfFintype Y
  let k := (Fintype.card C : ℝ) - 2
  have hq' : (3 : ℝ) ≤ Fintype.card C := by exact_mod_cast hq
  have hk : 0 < k := by dsimp [k]; linarith
  refine ⟨one_div_pos.mpr hk, fun f hf ↦ ?_⟩
  let avg (y : Y) := fiberSum μ r y f / fiberMass μ r y
  let coarse (c : C) (y : Y) := y.val.colorClass c
  let obs (c : C) (x : Ω) := decide (x.val v = c)
  let full (c : C) (x : Ω) := x.val.colorClass c
  let fine (c : C) (x : Ω) := (r x, obs c x)
  have hpos (x : Ω) : 0 < (μ x).toReal := by
    simp only [μ, uniformOfFintype_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast]
    exact inv_pos.mpr (by exact_mod_cast Fintype.card_pos)
  have havg (y : Y) : 0 ≤ avg y := by
    apply div_nonneg _ (fiberMass_nonneg μ r y)
    exact Finset.sum_nonneg (fun x _ ↦ mul_nonneg ENNReal.toReal_nonneg (hf x))
  have hCE : (fun x ↦ avg (r x)) = conditionalExpectation μ r f :=
    funext (fun x ↦ (conditionalExpectation_eq_div μ r f x).symm)
  have hmap : μ.map r = ν := uniformOfFintype_map_deletePinnedColoring hvs hv
  have hEnt : entropy ν avg = entropy μ (conditionalExpectation μ r f) := by
    rw [← hmap, entropy_pmf_map, hCE]
  have hcoarse (c : C) :
      expectedConditionalEntropy ν (coarse c) avg =
        expectedConditionalEntropy μ (coarse c ∘ r) (conditionalExpectation μ r f) := by
    rw [← hmap, expectedConditionalEntropy_pmf_map, hCE]
    rfl
  have hCommon (c : C) (g : Ω → ℝ) :
      expectedConditionalEntropy μ (full c) g =
        expectedConditionalEntropy μ (fun x ↦ (coarse c (r x), obs c x)) g :=
    expectedConditionalEntropy_congr_observe μ (full c) _
      (fun x y ↦ pinnedColorClass_eq_iff v c x y) g
  have hIndep (c : C) (x y : Ω) (d : Bool) (hxy : coarse c (r x) = coarse c (r y)) :
      fiberMass μ (fine c) (r x, d) / fiberMass μ r (r x) =
        fiberMass μ (fine c) (r y, d) / fiberMass μ r (r y) :=
    pinnedDeletion_fiberMass_ratio_eq hvs hv c d x y hxy
  have hpoint (c : C) :
      expectedConditionalEntropy μ (coarse c ∘ r) (conditionalExpectation μ r f) +
          expectedConditionalEntropy μ (fine c) f ≤ expectedConditionalEntropy μ (full c) f := by
    have hglue := expectedConditionalEntropy_gluing_le μ hpos r (coarse c) (obs c)
      (fun x y d h ↦ hIndep c x y d h) f hf
    have hdecomp := expectedConditionalEntropy_refinement_add μ
      (fun x ↦ (coarse c (r x), obs c x)) (fine c)
      (fun {_ _} heq ↦ congrArg (fun z : Y × Bool ↦ (coarse c z.1, z.2)) heq) f
    rw [hCommon c f, hdecomp]
    exact add_le_add hglue le_rfl
  have hsmall' : ACSE ν (fun x u ↦ x.val u) (1 / k) := hsmall
  have hfirst := hsmall'.2 avg havg
  rw [one_div, inv_mul_eq_div, le_div_iff₀ hk] at hfirst
  change entropy ν avg * k ≤ ∑ c, expectedConditionalEntropy ν (coarse c) avg at hfirst
  simp only [hEnt, hcoarse] at hfirst
  have hsecond := pinnedDeletion_entropy_sum_bound (κ := κ) hv f hf
  change k * expectedConditionalEntropy μ r f ≤ ∑ c, expectedConditionalEntropy μ (fine c) f
    at hsecond
  have hsum := Finset.sum_le_sum (fun c (_ : c ∈ Finset.univ) ↦ hpoint c)
  rw [Finset.sum_add_distrib] at hsum
  change entropy μ f ≤ (1 / k) * ∑ c, expectedConditionalEntropy μ (full c) f
  rw [one_div, inv_mul_eq_div, le_div_iff₀ hk]
  calc
    _ = entropy μ (conditionalExpectation μ r f) * k + k * expectedConditionalEntropy μ r f :=
      by rw [law_total_entropy μ r f, add_mul, mul_comm (expectedConditionalEntropy μ r f)]
    _ ≤ _ := (add_le_add hfirst hsecond).trans hsum

universe u

open Classical in
private theorem acse_pinned_chordal_aux (n : ℕ) (hq : 3 ≤ Fintype.card C) :
    ∀ {W : Type u} [Fintype W] (H : SimpleGraph W) (K : Set W) (κ : (H.induce K).Coloring C)
      [Nonempty (PinnedColoring K κ)], Fintype.card W = n → H.IsChordal → H.IsClique K →
      ACSE (uniformOfFintype (PinnedColoring K κ)) (fun x u ↦ x.val u)
        (1 / ((Fintype.card C : ℝ) - 2)) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro W _ H K κ _ hn hH hK
    classical
    by_cases hfull : K = Set.univ
    · have := pinnedColoring_subsingleton_of_univ (κ := κ) hfull
      have hq' : (3 : ℝ) ≤ Fintype.card C := by exact_mod_cast hq
      exact acse_of_subsingleton _ _ (one_div_pos.mpr (by linarith))
    · obtain ⟨v, hv, hvs⟩ := exists_simplicial_outside_clique hH hK hfull
      apply acse_pinned_delete_step hvs hv hq
      let U := retainedVertices v
      let : Fintype U := Subtype.fintype _
      have hlt : Fintype.card U < n := (card_retainedVertices_lt v).trans_le hn.le
      let : Nonempty (PinnedColoring (retainedPinSet v K) (retainedPinColoring v κ)) :=
        Nonempty.map (deletePinnedColoring v) inferInstance
      exact ih _ hlt (H.induce U) (retainedPinSet v K) (retainedPinColoring v κ) rfl
        (hH.induce U) (IsClique.retainedPinSet hK v)

open Classical in
/-- Lemma 4.8. The uniform extension of a fixed proper clique coloring
satisfies the same colorwise subadditivity bound as an unpinned chordal coloring. -/
theorem acse_pinned_chordal (hG : G.IsChordal) {K : Set V} (hK : G.IsClique K)
    (κ : (G.induce K).Coloring C) [Nonempty (PinnedColoring K κ)] (hq : 3 ≤ Fintype.card C) :
    ACSE (uniformOfFintype (PinnedColoring K κ)) (fun x v ↦ x.val v)
      (1 / ((Fintype.card C : ℝ) - 2)) :=
  acse_pinned_chordal_aux (Fintype.card V) hq G K κ rfl hG hK

omit [Fintype V] in
open Classical in
/-- The finite equality has the same content with any enumeration of the pinned state space. -/
theorem acse_pinned_chordal_with_fintype [Finite V] (hG : G.IsChordal) {K : Set V}
    (hK : G.IsClique K)
    (κ : (G.induce K).Coloring C) [Nonempty (PinnedColoring K κ)] (hq : 3 ≤ Fintype.card C)
    (i : Fintype (PinnedColoring K κ)) :
    @ACSE (PinnedColoring K κ) V C i _ (@uniformOfFintype (PinnedColoring K κ) i _)
      (fun x v ↦ x.val v) (1 / ((Fintype.card C : ℝ) - 2)) := by
  let : Fintype V := Fintype.ofFinite _
  suffices ∃ j : Fintype (PinnedColoring K κ),
      @ACSE (PinnedColoring K κ) V C j _ (@uniformOfFintype (PinnedColoring K κ) j _)
        (fun x v ↦ x.val v) (1 / ((Fintype.card C : ℝ) - 2)) by
    obtain ⟨j, hj⟩ := this
    rwa [show i = j from Subsingleton.elim i j]
  exact ⟨_, acse_pinned_chordal hG hK κ hq⟩

open Classical in
/-- The pinned lemma with a palette of at least the clique number, so that the
uniform extension measure exists. -/
theorem acse_pinned_chordal_of_cliqueNum_le (hG : G.IsChordal) {K : Set V}
    (hK : G.IsClique K) (κ : (G.induce K).Coloring C) (hq : 3 ≤ Fintype.card C)
    (hclique : G.cliqueNum ≤ Fintype.card C) :
    let _ : Nonempty (PinnedColoring K κ) := nonempty_pinnedColoring hG hK κ hclique
    ACSE (uniformOfFintype (PinnedColoring K κ)) (fun x v ↦ x.val v)
      (1 / ((Fintype.card C : ℝ) - 2)) := by
  let : Nonempty (PinnedColoring K κ) := nonempty_pinnedColoring hG hK κ hclique
  exact acse_pinned_chordal hG hK κ hq

end

end Papers.arxiv_2607_10119
