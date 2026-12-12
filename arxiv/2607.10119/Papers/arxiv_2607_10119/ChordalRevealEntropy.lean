module

/-
Copyright 2026 Chunyang Wang
Released under Apache 2.0 license as described in the file LICENSE.

Source: Chunyang Wang, Yuichi Yoshida, and Zihan Zhang, arXiv:2607.10119v1.
-/

public import Papers.arxiv_2607_10119.ChordalReveal
public import Papers.arxiv_2607_10119.Tensorization
import Papers.arxiv_2607_10119.ChordalACSE
import Mathlib.Tactic

/-!
# Entropy iteration within pinned palettes

Colorwise entropy comparisons transport through the equivalence between a
reveal fiber and its surviving graph and palette.
-/

namespace Papers.arxiv_2607_10119

public section

open scoped BigOperators ENNReal
open Cslib.Probability.PMF
open SimpleGraph

variable {Ω A C : Type*} [Fintype Ω] [Nonempty Ω] [DecidableEq C]

theorem uniformPMF_toReal_pos (x : Ω) : 0 < (uniformOfFintype Ω x).toReal := by
  simp only [uniformOfFintype_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast]
  exact inv_pos.mpr (by exact_mod_cast Fintype.card_pos)

open Classical in
/-- An ACTE inequality on a relabeled uniform fiber can be expressed by
conditional expectations of the corresponding original reveals. -/
theorem uniformFiber_revealPairs_le_of_acte {Y W : Type*} [Fintype Y] [Nonempty Y]
    (reveal : Finset C → Ω → A)
    (hrefine : ∀ {S T : Finset C}, T ⊆ S → ∀ {x y : Ω}, reveal T x = reveal T y →
      reveal S x = reveal S y)
    (S : Finset C) (σ : Ω) (f : Ω → ℝ) (hf : ∀ x, 0 ≤ f x)
    (e : {τ // reveal S τ = reveal S σ} ≃ Y) (cfg : Y → W → S) {k : ℝ}
    (hobs : ∀ (T : Finset S) (x y : {τ // reveal S τ = reveal S σ}),
      reveal (liftedPalette T) x.val = reveal (liftedPalette T) y.val ↔
        (fun w ↦ if cfg (e x) w ∈ T then none else some (cfg (e x) w)) =
          (fun w ↦ if cfg (e y) w ∈ T then none else some (cfg (e y) w)))
    (hACTE : ACTE (uniformOfFintype Y) cfg k) :
    let μ := uniformOfFintype Ω
    conditionalEntropy μ (reveal S) f σ ≤
      k * ∑ T ∈ S.powersetCard 2, conditionalExpectation μ (reveal S)
        (conditionalEntropy μ (reveal T) f) σ := by
  classical
  let μ := uniformOfFintype Ω
  have ha := fiberMass_pos μ (reveal S) (uniformPMF_toReal_pos σ)
  let : Nonempty {τ // reveal S τ = reveal S σ} := ⟨⟨σ, rfl⟩⟩
  let p := conditionalPMF μ (reveal S) (reveal S σ) ha
  let g (x : Y) := f (e.symm x).val
  have hmap : p.map e = uniformOfFintype Y := by
    change (conditionalPMF μ (reveal S) (reveal S σ) ha).map e = _
    rw [conditional_uniform, uniformOfFintype_map_equiv]
  have hEntropy : conditionalEntropy μ (reveal S) f σ = entropy (uniformOfFintype Y) g := by
    rw [← hmap, entropy_map_equiv, conditionalEntropy_eq_entropy μ (reveal S) ha]
    simp only [g, Equiv.symm_apply_apply, p]
  have hTerm (T : Finset S) :
      expectedConditionalEntropy (uniformOfFintype Y)
        (fun x w ↦ if cfg x w ∈ T then none else some (cfg x w)) g =
        conditionalExpectation μ (reveal S)
          (conditionalEntropy μ (reveal (liftedPalette T)) f) σ := by
    rw [← hmap, expectedConditionalEntropy_map_equiv]
    simp only [g, Equiv.symm_apply_apply]
    rw [expectedConditionalEntropy_congr_observe _ _ _
      (fun x y ↦ (hobs T x y).symm)]
    exact expectedConditionalEntropy_refinement μ (reveal S) ha (reveal (liftedPalette T))
      (fun {_ _} h ↦ hrefine (liftedPalette_subset T) h) f
  have h := hACTE.2 g (fun x ↦ hf (e.symm x).val)
  change conditionalEntropy μ (reveal S) f σ ≤ _
  rw [hEntropy, ← liftedPalette_powersetCard S 2, Finset.sum_map]
  change entropy (uniformOfFintype Y) g ≤
    k * ∑ T ∈ Finset.univ.powersetCard 2, conditionalExpectation μ (reveal S)
      (conditionalEntropy μ (reveal (liftedPalette T)) f) σ
  simpa only [hTerm] using h

variable {V : Type*} [Fintype V] {G : SimpleGraph V}

open Classical in
private theorem pinnedReveal_acse_step [Fintype C] {K : Set V} {κ : (G.induce K).Coloring C}
    [Nonempty (PinnedColoring K κ)] (hG : G.IsChordal) (hK : G.IsClique K)
    (S : Finset C) (hs : 3 ≤ S.card) (f : PinnedColoring K κ → ℝ) (hf : ∀ x, 0 ≤ f x) :
    let μ := uniformOfFintype (PinnedColoring K κ)
    expectedConditionalEntropy μ (revealPinnedOutside S) f ≤
      (1 / ((S.card : ℝ) - 2)) * ∑ c ∈ S,
        expectedConditionalEntropy μ (revealPinnedOutside (S.erase c)) f := by
  classical
  let Ω := PinnedColoring K κ
  let μ := uniformOfFintype Ω
  let k := 1 / ((S.card : ℝ) - 2)
  have hstep (σ : Ω) : conditionalEntropy μ (revealPinnedOutside S) f σ ≤
      k * ∑ c ∈ S, conditionalExpectation μ (revealPinnedOutside S)
        (conditionalEntropy μ (revealPinnedOutside (S.erase c)) f) σ := by
    have ha := fiberMass_pos μ (revealPinnedOutside S) (uniformPMF_toReal_pos σ)
    let : Nonempty {τ : Ω // revealPinnedOutside S τ = revealPinnedOutside S σ} :=
      ⟨⟨σ, rfl⟩⟩
    let U := unpinnedVertices S σ.val
    let J := revealPinSet K S σ.val
    let γ := revealPinColoring K S σ.val
    let e := pinnedRevealEquiv S σ
    let Y := PinnedColoring J γ
    let : Nonempty Y := ⟨e ⟨σ, rfl⟩⟩
    let g (y : Y) := f (e.symm y).val
    let ν := uniformOfFintype Y
    let p := conditionalPMF μ (revealPinnedOutside S) (revealPinnedOutside S σ) ha
    have hLocal : ACSE ν (fun (x : Y) (w : U) ↦ x.val w) k := by
      have hs' : 3 ≤ Fintype.card S := by simpa only [Fintype.card_coe] using hs
      change ACSE ν (fun (x : Y) (w : U) ↦ x.val w) (1 / ((S.card : ℝ) - 2))
      rw [← Fintype.card_coe]
      exact acse_pinned_chordal_with_fintype (hG.induce U) (isClique_revealPinSet hK S σ.val)
        γ hs' inferInstance
    have hlocal := hLocal.2 g (fun y ↦ hf (e.symm y).val)
    have hmap : p.map e = ν := by
      change (conditionalPMF μ (revealPinnedOutside S) (revealPinnedOutside S σ) ha).map e = _
      rw [conditional_uniform (revealPinnedOutside S) σ ha, uniformOfFintype_map_equiv]
    have hEntropy : conditionalEntropy μ (revealPinnedOutside S) f σ = entropy ν g := by
      rw [← hmap, entropy_map_equiv]
      simpa only [g, Equiv.symm_apply_apply] using
        (conditionalEntropy_eq_entropy μ (revealPinnedOutside S) ha f)
    have hSubadd (c : S) :
        expectedConditionalEntropy ν (fun y : Y ↦ {w | y.val w = c}) g =
          conditionalExpectation μ (revealPinnedOutside S)
            (conditionalEntropy μ (revealPinnedOutside (S.erase c.val)) f) σ := by
      rw [← hmap, expectedConditionalEntropy_map_equiv]
      simp only [g, Equiv.symm_apply_apply]
      calc
        _ = expectedConditionalEntropy p (fun y ↦ revealPinnedOutside (S.erase c.val) y.val)
            (fun y ↦ f y.val) := by
          apply expectedConditionalEntropy_congr_observe
          intro x y
          change (e x).val.colorClass c = (e y).val.colorClass c ↔ _
          exact (pinnedReveal_erase_eq_iff S σ c x y).symm
        _ = _ := expectedConditionalEntropy_refinement μ (revealPinnedOutside S) ha
          (revealPinnedOutside (S.erase c.val))
          (fun {_ _} h ↦ revealOutside_refines (Finset.erase_subset _ _) h) f
    have hsum : ∑ c : S, expectedConditionalEntropy ν (fun y : Y ↦ {w | y.val w = c}) g =
        ∑ c ∈ S, conditionalExpectation μ (revealPinnedOutside S)
          (conditionalEntropy μ (revealPinnedOutside (S.erase c)) f) σ := by
      rw [← Finset.sum_attach S (fun c ↦ conditionalExpectation μ (revealPinnedOutside S)
        (conditionalEntropy μ (revealPinnedOutside (S.erase c)) f) σ), Finset.univ_eq_attach]
      exact Finset.sum_congr rfl (fun c _ ↦ hSubadd c)
    rw [hEntropy, ← hsum]
    exact hlocal
  change expectedConditionalEntropy μ (revealPinnedOutside S) f ≤ _
  unfold expectedConditionalEntropy expectation
  calc
    _ ≤ ∑ σ, (μ σ).toReal * (k * ∑ c ∈ S, conditionalExpectation μ (revealPinnedOutside S)
        (conditionalEntropy μ (revealPinnedOutside (S.erase c)) f) σ) :=
      Finset.sum_le_sum fun σ _ ↦ mul_le_mul_of_nonneg_left (hstep σ) ENNReal.toReal_nonneg
    _ = ∑ σ, ∑ c ∈ S, k * ((μ σ).toReal * conditionalExpectation μ
        (revealPinnedOutside S) (conditionalEntropy μ (revealPinnedOutside (S.erase c)) f) σ) := by
      apply Finset.sum_congr rfl
      intro σ _
      rw [Finset.mul_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl (fun _ _ ↦ by ring)
    _ = _ := by
      rw [Finset.sum_comm, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro c _
      rw [← Finset.mul_sum]
      congr 1
      exact expectation_conditionalExpectation μ (revealPinnedOutside S)
        (conditionalEntropy μ (revealPinnedOutside (S.erase c)) f)

open Classical in
/-- The pinned chordal colorings have ACTE constant one, by iterating their
ACSE inequalities on all surviving induced graphs. -/
theorem acte_pinned_chordal [Fintype C] {K : Set V} {κ : (G.induce K).Coloring C}
    [Nonempty (PinnedColoring K κ)] (hG : G.IsChordal) (hK : G.IsClique K)
    (hq : 2 ≤ Fintype.card C) :
    ACTE (uniformOfFintype (PinnedColoring K κ)) (fun x v ↦ x.val v) 1 := by
  classical
  let μ := uniformOfFintype (PinnedColoring K κ)
  refine ⟨by norm_num, fun f hf ↦ ?_⟩
  let H (S : Finset C) := expectedConditionalEntropy μ (revealPinnedOutside S) f
  have hstep (S : Finset C) (hs : 3 ≤ S.card) :
      H S ≤ (1 / ((S.card : ℝ) - 2)) * ∑ c ∈ S, H (S.erase c) :=
    pinnedReveal_acse_step hG hK S hs f hf
  have hpos (i : ℕ) (hi : 3 ≤ i) : 0 ≤ (1 / ((i : ℝ) - 2)) := by
    have hii : (3 : ℝ) ≤ i := by exact_mod_cast hi
    exact one_div_nonneg.mpr (by linarith)
  have hcard : 2 ≤ (Finset.univ : Finset C).card := by simpa only [Finset.card_univ] using hq
  have hBound := remaining_pair_bound H (fun i ↦ 1 / ((i : ℝ) - 2))
    hpos hstep Finset.univ hcard
  have hconst : H Finset.univ = entropy μ f :=
    expectedConditionalEntropy_of_constant μ _ (fun x y ↦ by
      funext w
      simp [revealPinnedOutside, revealOutside]) f
  change entropy μ f ≤ 1 * ∑ T ∈ Finset.univ.powersetCard 2, H T
  simpa only [hconst, chordal_localizationConstant _ hcard] using hBound

omit [Fintype V] in
open Classical in
/-- The pinned tensorization bound is independent of the enumeration of the state space. -/
theorem acte_pinned_chordal_with_fintype [Finite V] [Fintype C]
    {K : Set V} {κ : (G.induce K).Coloring C}
    [Nonempty (PinnedColoring K κ)] (hG : G.IsChordal) (hK : G.IsClique K)
    (hq : 2 ≤ Fintype.card C) (i : Fintype (PinnedColoring K κ)) :
    @ACTE (PinnedColoring K κ) V C i _ _ (@uniformOfFintype (PinnedColoring K κ) i _)
      (fun x v ↦ x.val v) 1 := by
  let : Fintype V := Fintype.ofFinite _
  suffices ∃ j : Fintype (PinnedColoring K κ),
      @ACTE (PinnedColoring K κ) V C j _ _ (@uniformOfFintype (PinnedColoring K κ) j _)
        (fun x v ↦ x.val v) 1 by
    obtain ⟨j, hj⟩ := this
    rwa [show i = j from Subsingleton.elim i j]
  exact ⟨_, acte_pinned_chordal hG hK hq⟩

end

end Papers.arxiv_2607_10119
