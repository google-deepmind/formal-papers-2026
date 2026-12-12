module

/-
Copyright 2026 Chunyang Wang
Released under Apache 2.0 license as described in the file LICENSE.

Source: Chunyang Wang, Yuichi Yoshida, and Zihan Zhang, arXiv:2607.10119v1.
-/

public import Cslib.Probability.PMF
public import Papers.arxiv_2607_10119.Entropy
public import Papers.arxiv_2607_10119.Localization
public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
import Papers.arxiv_2607_10119.Pinning

import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Colorwise entropy inequalities

Definitions 1.2 and 1.4, and the local-to-global argument of Theorem 1.5.
-/

namespace Papers.arxiv_2607_10119

public section

open scoped BigOperators ENNReal
open Cslib.Probability.PMF (uniformOfFintype uniformOfFintype_apply uniformOfFintype_map_equiv)

variable {Ω V C : Type*} [Fintype Ω] [Fintype C]

/-- Approximate colorwise subadditivity of entropy (Definition 1.4). -/
@[expose] def ACSE (μ : PMF Ω) (configuration : Ω → V → C) (K : ℝ) : Prop :=
  0 < K ∧ ∀ f : Ω → ℝ, (∀ x, 0 ≤ f x) →
    entropy μ f ≤ K * ∑ c, expectedConditionalEntropy μ
      (fun x ↦ {v : V | configuration x v = c}) f

/-- Approximate colorwise tensorization of entropy (Definition 1.2). -/
@[expose] def ACTE [DecidableEq C] (μ : PMF Ω) (configuration : Ω → V → C) (K : ℝ) : Prop :=
  0 < K ∧ ∀ f : Ω → ℝ, (∀ x, 0 ≤ f x) →
    entropy μ f ≤ K * ∑ p ∈ (Finset.univ : Finset C).powersetCard 2,
      expectedConditionalEntropy μ (fun x v ↦
        if configuration x v ∈ p then none else some (configuration x v)) f

/-- Each state has positive mass under the finite uniform distribution. -/
theorem uniform_toReal_pos [Nonempty Ω] (x : Ω) :
    0 < (uniformOfFintype Ω x).toReal := by
  rw [uniformOfFintype_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast]
  exact inv_pos.mpr (by exact_mod_cast Fintype.card_pos)

/-- Conditioning a uniform law on a nonempty observation fiber gives its uniform law. -/
theorem conditional_uniform {A : Type*} [DecidableEq A] [Nonempty Ω]
    (obs : Ω → A) (x : Ω) (h : 0 < fiberMass (uniformOfFintype Ω) obs (obs x))
    [Nonempty {y // obs y = obs x}] :
    conditionalPMF (uniformOfFintype Ω) obs (obs x) h = uniformOfFintype {y // obs y = obs x} := by
  classical
  let ρ := conditionalPMF (uniformOfFintype Ω) obs (obs x) h
  let μ := uniformOfFintype {y // obs y = obs x}
  apply PMF.ext
  intro y
  have hρ (z : {y // obs y = obs x}) : (ρ z).toReal = (ρ y).toReal := by
    simp only [ρ, conditionalPMF_toReal, uniformOfFintype_apply]
  have hμ (z : {y // obs y = obs x}) : (μ z).toReal = (μ y).toReal := by
    simp only [μ, uniformOfFintype_apply]
  have heq : (∑ z, (ρ z).toReal) = ∑ z, (μ z).toReal := by
    rw [sum_pmf_toReal, sum_pmf_toReal]
  simp_rw [hρ, hμ, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at heq
  have hcard : (Fintype.card {y // obs y = obs x} : ℝ) ≠ 0 := by
    exact_mod_cast (Fintype.card_pos (α := {y // obs y = obs x})).ne'
  have heq' := congrArg ENNReal.ofReal (mul_left_cancel₀ hcard heq)
  simpa only [ENNReal.ofReal_toReal (ρ.apply_ne_top y),
    ENNReal.ofReal_toReal (μ.apply_ne_top y)] using heq'

variable [Fintype V] {G : SimpleGraph V}

private theorem acse_of_color_equiv {C' : Type*} [Fintype C']
    [Nonempty (G.Coloring C)] [Nonempty (G.Coloring C')] (e : C ≃ C') {K : ℝ}
    (h : ACSE (uniformOfFintype (G.Coloring C')) (fun x v ↦ x v) K) :
    ACSE (uniformOfFintype (G.Coloring C)) (fun x v ↦ x v) K := by
  classical
  refine ⟨h.1, fun f hf ↦ ?_⟩
  let e' := SimpleGraph.coloringCongr (SimpleGraph.Iso.refl (G := G)) e
  let f' := fun y ↦ f (e'.symm y)
  have h' := h.2 f' (fun y ↦ hf (e'.symm y))
  rw [← uniformOfFintype_map_equiv e', entropy_map_equiv, ← e.sum_comp] at h'
  simp only [expectedConditionalEntropy_map_equiv, f', Equiv.symm_apply_apply] at h'
  have hcolor (x : G.Coloring C) (c : C) :
      {v : V | e' x v = e c} = {v : V | x v = c} := by
    ext v
    exact e.injective.eq_iff
  simpa only [hcolor] using h'

variable [DecidableEq C]

private theorem uniform_pinned_step [Nonempty (G.Coloring C)] (K : ℕ → ℝ)
    (S : Finset C) (f : G.Coloring C → ℝ) (hf : ∀ x, 0 ≤ f x)
    (hLocal : ∀ σ : G.Coloring C,
      let : Fintype (unpinnedVertices S σ) := Fintype.ofFinite _
      let : Nonempty ((G.induce (unpinnedVertices S σ)).Coloring S) :=
        ⟨pinnedColoringEquiv S σ ⟨σ, rfl⟩⟩
      ACSE (uniformOfFintype ((G.induce (unpinnedVertices S σ)).Coloring S))
        (fun x v ↦ x v) (K S.card)) :
    expectedConditionalEntropy (uniformOfFintype (G.Coloring C))
        (revealOutside S) f ≤
      K S.card * ∑ c ∈ S, expectedConditionalEntropy (uniformOfFintype (G.Coloring C))
        (revealOutside (S.erase c)) f := by
  classical
  let μ := uniformOfFintype (G.Coloring C)
  have hstep (σ : G.Coloring C) :
      conditionalEntropy μ (revealOutside S) f σ ≤
        K S.card * ∑ c ∈ S, conditionalExpectation μ (revealOutside S)
          (conditionalEntropy μ (revealOutside (S.erase c)) f) σ := by
    have ha := fiberMass_pos μ (revealOutside S) (uniform_toReal_pos σ)
    let : Nonempty {τ : G.Coloring C // revealOutside S τ = revealOutside S σ} :=
      ⟨⟨σ, rfl⟩⟩
    let : Fintype (unpinnedVertices S σ) := Fintype.ofFinite _
    let e := pinnedColoringEquiv S σ
    let : Nonempty ((G.induce (unpinnedVertices S σ)).Coloring S) := ⟨e ⟨σ, rfl⟩⟩
    let g := fun y ↦ f (e.symm y).val
    have hlocal := (hLocal σ).2 g (fun y ↦ hf (e.symm y).val)
    have hmap :
        (conditionalPMF μ (revealOutside S) (revealOutside S σ) ha).map e =
          uniformOfFintype ((G.induce (unpinnedVertices S σ)).Coloring S) := by
      rw [conditional_uniform, uniformOfFintype_map_equiv]
    have hEntropy : conditionalEntropy μ (revealOutside S) f σ =
        entropy (uniformOfFintype ((G.induce (unpinnedVertices S σ)).Coloring S)) g := by
      rw [← hmap, entropy_map_equiv, conditionalEntropy_eq_entropy μ (revealOutside S) ha]
      simp only [g, Equiv.symm_apply_apply]
    have hSubadd (c : S) :
        expectedConditionalEntropy
          (uniformOfFintype ((G.induce (unpinnedVertices S σ)).Coloring S))
          (fun y ↦ {v | y v = c}) g =
          conditionalExpectation μ (revealOutside S)
            (conditionalEntropy μ (revealOutside (S.erase c.val)) f) σ := by
      rw [← hmap, expectedConditionalEntropy_map_equiv]
      simp only [g, Equiv.symm_apply_apply]
      change expectedConditionalEntropy (conditionalPMF μ (revealOutside S)
          (revealOutside S σ) ha) (fun y ↦ (pinnedColoringEquiv S σ y).colorClass c)
          (fun y ↦ f y.val) = _
      rw [expectedConditionalEntropy_congr_observe _ _
          (fun y ↦ revealOutside (S.erase c.val) y.val)
          (fun x y ↦ (revealOutside_erase_eq_iff S σ c x y).symm)]
      exact expectedConditionalEntropy_refinement μ (revealOutside S) ha
        (revealOutside (S.erase c.val))
        (fun {_ _} h ↦ revealOutside_refines (Finset.erase_subset _ _) h) f
    rw [hEntropy, ← Finset.sum_attach]
    simpa only [Finset.univ_eq_attach, hSubadd] using hlocal
  unfold expectedConditionalEntropy expectation
  calc
    _ ≤ ∑ σ, (μ σ).toReal * (K S.card * ∑ c ∈ S, conditionalExpectation μ
        (revealOutside S) (conditionalEntropy μ (revealOutside (S.erase c)) f) σ) :=
      Finset.sum_le_sum fun σ _ ↦ mul_le_mul_of_nonneg_left (hstep σ) ENNReal.toReal_nonneg
    _ = ∑ σ, ∑ c ∈ S, K S.card * ((μ σ).toReal * conditionalExpectation μ
        (revealOutside S) (conditionalEntropy μ (revealOutside (S.erase c)) f) σ) := by
      apply Finset.sum_congr rfl
      intro σ _
      rw [Finset.mul_sum, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro c _
      ring
    _ = _ := by
      rw [Finset.sum_comm, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro c _
      rw [← Finset.mul_sum]
      congr 1
      exact expectation_conditionalExpectation μ (revealOutside S)
        (conditionalEntropy μ (revealOutside (S.erase c)) f)

/-- Theorem 1.5. Uniform colorings of a colorable graph satisfy ACTE when the
uniform coloring laws of all colorable induced subgraphs satisfy ACSE. -/
theorem acse_induced_implies_acte {q : ℕ} (hq : 3 ≤ q) [Nonempty (G.Coloring (Fin q))]
    (K : ℕ → ℝ)
    (h : ∀ (i : ℕ), 3 ≤ i → i ≤ q → ∀ (U : Set V)
      [Fintype U] [Nonempty ((G.induce U).Coloring (Fin i))],
      ACSE (uniformOfFintype ((G.induce U).Coloring (Fin i)))
        (fun x v ↦ x v) (K i)) :
    ACTE (uniformOfFintype (G.Coloring (Fin q))) (fun x v ↦ x v)
      (localizationConstant K q) := by
  classical
  have hK (i : ℕ) (hi : 3 ≤ i) (hiq : i ≤ q) : 0 < K i := by
    let U : Set V := ∅
    let : Nonempty ((G.induce U).Coloring (Fin i)) :=
      ⟨SimpleGraph.Coloring.mk (fun v ↦ False.elim v.property)
        (fun {v} _ ↦ False.elim v.property)⟩
    exact (h i hi hiq U).1
  refine ⟨?_, fun f hf ↦ ?_⟩
  · rw [localizationConstant, ite_eq_left (by omega : 2 ≤ q)]
    apply div_pos
    · apply Finset.prod_pos
      intro i hi
      obtain ⟨hi₁, hi₂⟩ := Finset.mem_Icc.mp hi
      exact mul_pos (by positivity) (hK i hi₁ hi₂)
    · exact_mod_cast Nat.choose_pos (by omega : 2 ≤ q)
  · let μ := uniformOfFintype (G.Coloring (Fin q))
    let H (S : Finset (Fin q)) := expectedConditionalEntropy μ (revealOutside S) f
    have hstep (S : Finset (Fin q)) (hS : 3 ≤ S.card) :
        H S ≤ K S.card * ∑ c ∈ S, H (S.erase c) := by
      apply uniform_pinned_step K S f hf
      intro σ
      let U := unpinnedVertices S σ
      let : Fintype U := Fintype.ofFinite _
      let : Nonempty ((G.induce U).Coloring S) :=
        ⟨pinnedColoringEquiv S σ ⟨σ, rfl⟩⟩
      let e : S ≃ Fin S.card := (Fintype.equivFin S).trans (finCongr (Fintype.card_coe S))
      let : Nonempty ((G.induce U).Coloring (Fin S.card)) := Nonempty.map
        (SimpleGraph.coloringCongr (SimpleGraph.Iso.refl (G := G.induce U)) e) inferInstance
      apply acse_of_color_equiv e
      exact h _ hS (by simpa using S.card_le_univ) U
    have hconst : H Finset.univ = entropy μ f := by
      have heq := expectedConditionalEntropy_congr_observe μ (revealOutside Finset.univ)
        (fun _ ↦ ()) (by simp [revealOutside, funext_iff]) f
      change expectedConditionalEntropy μ (revealOutside Finset.univ) f = entropy μ f
      rw [heq]
      unfold expectedConditionalEntropy
      have hc (g : G.Coloring (Fin q) → ℝ) (x : G.Coloring (Fin q)) :
          conditionalExpectation μ (fun _ ↦ ()) g x = expectation μ g := by
        simp [conditionalExpectation_eq_div, fiberMass, fiberSum, expectation, sum_pmf_toReal]
      simp [conditionalEntropy, hc, expectation, entropy, ← Finset.sum_mul, sum_pmf_toReal]
    have hball (i : ℕ) (hi : 3 ≤ i) : 0 ≤ (if i ≤ q then K i else 0) := by
      split_ifs with hiq
      · exact (hK i hi hiq).le
      · exact le_rfl
    have hs : ∀ S : Finset (Fin q), 3 ≤ S.card →
        H S ≤ (if S.card ≤ q then K S.card else 0) * ∑ c ∈ S, H (S.erase c) := by
      intro S hS
      simpa only [ite_eq_left (show S.card ≤ q by simpa using S.card_le_univ)] using hstep S hS
    have hineq := remaining_pair_bound H _ hball hs (Finset.univ : Finset (Fin q))
      (by simpa using (show 2 ≤ q by omega))
    have hKq : localizationConstant (fun i ↦ if i ≤ q then K i else 0) q =
        localizationConstant K q := by
      simp only [localizationConstant, ite_eq_left (by omega : 2 ≤ q)]
      congr 1
      apply Finset.prod_congr rfl
      intro i hi
      simp only [ite_eq_left (Finset.mem_Icc.mp hi).2]
    rw [hconst, Finset.card_univ, Fintype.card_fin, hKq] at hineq
    change entropy μ f ≤ localizationConstant K q *
      ∑ p ∈ (Finset.univ : Finset (Fin q)).powersetCard 2, H p
    exact hineq

end

end Papers.arxiv_2607_10119
