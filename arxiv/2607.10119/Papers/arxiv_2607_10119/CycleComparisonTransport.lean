module

/-
Copyright 2026 Chunyang Wang
Released under Apache 2.0 license as described in the file LICENSE.

Source: Chunyang Wang, Yuichi Yoshida, and Zihan Zhang, arXiv:2607.10119v1.
-/

public import Papers.arxiv_2607_10119.CycleComparison
import Mathlib.Tactic

/-!
# Relabeling the pinned edge of a cycle
-/

namespace Papers.arxiv_2607_10119

public section

open SimpleGraph
open scoped BigOperators
open Cslib.Probability.PMF (uniformOfFintype uniformOfFintype_map_equiv)

variable {X Y A B : Type*}

private theorem entropyWhen_map [Fintype X] [Fintype Y] (μ : PMF X) (e : X ≃ Y)
    (obs : Y → A) (event : A → Prop) (f : Y → ℝ) :
    expectedConditionalEntropyWhen (μ.map e) obs event f =
      expectedConditionalEntropyWhen μ (fun x ↦ obs (e x)) event (fun x ↦ f (e x)) := by
  unfold expectedConditionalEntropyWhen
  rw [expectation_map_equiv]
  congr 1
  funext x
  simp only [conditionalEntropy, conditionalExpectation_map_equiv]

private theorem entropyWhen_congr [Fintype X] (μ : PMF X) (p : X → A) (q : X → B)
    (event : A → Prop) (event' : B → Prop)
    (hfiber : ∀ x y, p x = p y ↔ q x = q y)
    (hevent : ∀ x, event (p x) ↔ event' (q x)) (f : X → ℝ) :
    expectedConditionalEntropyWhen μ p event f = expectedConditionalEntropyWhen μ q event' f := by
  classical
  have hce (x : X) (g : X → ℝ) :
      conditionalExpectation μ p g x = conditionalExpectation μ q g x := by
    have hfilter : Finset.univ.filter (fun y ↦ p y = p x) =
        Finset.univ.filter (fun y ↦ q y = q x) :=
      Finset.filter_congr fun y _ ↦ hfiber y x
    simp only [conditionalExpectation_eq_div, fiberMass, fiberSum, hfilter]
  unfold expectedConditionalEntropyWhen
  congr 1
  funext x
  by_cases hx : event (p x)
  · simp only [ite_eq_left hx, ite_eq_left ((hevent x).mp hx), conditionalEntropy, hce]
  · simp only [ite_eq_right hx, ite_eq_right (fun h ↦ hx ((hevent x).mpr h))]

variable {n : ℕ} {V C : Type*} {G : SimpleGraph V} {u v : V} {ξ ζ : C}

/-- An isomorphism from the canonical cycle can place its pinned edge
at any prescribed ordered edge of the target cycle. -/
theorem cycleGraph_exists_iso_pins (e : cycleGraph (n + 3) ≃g G) (huv : G.Adj u v) :
    ∃ d : cycleGraph (n + 3) ≃g G, d 0 = u ∧ d (Fin.last (n + 2)) = v := by
  have hpre : (cycleGraph (n + 3)).Adj (e.symm u) (e.symm v) := e.symm.map_rel_iff.mpr huv
  obtain ⟨a, ha, hb⟩ := cycleGraph_exists_automorphism_pins hpre
  exact ⟨a.trans e, (congrArg e ha).trans (e.apply_symm_apply u),
    (congrArg e hb).trans (e.apply_symm_apply v)⟩

/-- Move a pinned cycle coloring through a graph isomorphism preserving its pins. -/
def pinnedCycleColoringAlongIso (e : cycleGraph (n + 3) ≃g G)
    (hu : e 0 = u) (hv : e (Fin.last (n + 2)) = v) :
    PinnedCycleColoring n ξ ζ ≃ EdgePinnedColoring G u v ξ ζ where
  toFun σ := ⟨σ.val.comp e.symm.toHom, by
    constructor
    · change σ.val (e.symm u) = ξ
      rw [← hu, RelIso.symm_apply_apply]
      exact σ.property.1
    · change σ.val (e.symm v) = ζ
      rw [← hv, RelIso.symm_apply_apply]
      exact σ.property.2⟩
  invFun σ := ⟨σ.val.comp e.toHom, by
    constructor
    · change σ.val (e 0) = ξ
      rw [hu]
      exact σ.property.1
    · change σ.val (e (Fin.last (n + 2))) = ζ
      rw [hv]
      exact σ.property.2⟩
  left_inv σ := by
    apply Subtype.ext
    apply RelHom.ext
    intro i
    change σ.val (e.symm (e i)) = σ.val i
    rw [RelIso.symm_apply_apply]
  right_inv σ := by
    apply Subtype.ext
    apply RelHom.ext
    intro i
    change σ.val (e (e.symm i)) = σ.val i
    rw [RelIso.apply_symm_apply]

theorem pinnedCycleColoringAlongIso_apply (e : cycleGraph (n + 3) ≃g G)
    (hu : e 0 = u) (hv : e (Fin.last (n + 2)) = v)
    (σ : PinnedCycleColoring n ξ ζ) (i : Fin (n + 3)) :
    (pinnedCycleColoringAlongIso e hu hv σ).val (e i) = σ.val i := by
  unfold pinnedCycleColoringAlongIso
  change σ.val (e.symm (e i)) = σ.val i
  rw [RelIso.symm_apply_apply]

private theorem pinnedCycleColoringAlongIso_colorClass (e : cycleGraph (n + 3) ≃g G)
    (hu : e 0 = u) (hv : e (Fin.last (n + 2)) = v) (σ : PinnedCycleColoring n ξ ζ) (c : C) :
    (pinnedCycleColoringAlongIso e hu hv σ).val.colorClass c = e '' σ.val.colorClass c := by
  ext y
  obtain ⟨i, rfl⟩ := e.surjective y
  change (pinnedCycleColoringAlongIso e hu hv σ).val (e i) = c ↔
    ∃ j, σ.val j = c ∧ e j = e i
  rw [pinnedCycleColoringAlongIso_apply]
  simp only [RelIso.apply_eq_iff_eq, exists_eq_right]

variable [Fintype V] [Fintype C] [DecidableEq C]

/-- Lemma 4.7 for any ordered pinned edge of a cycle, independent of vertex labels. -/
theorem refined_entropy_pinnedCycle_of_iso (e : cycleGraph (n + 3) ≃g G) (huv : G.Adj u v)
    (hq : 3 ≤ Fintype.card C) (hne : ξ ≠ ζ)
    [Nonempty (EdgePinnedColoring G u v ξ ζ)]
    (f : EdgePinnedColoring G u v ξ ζ → ℝ) (hf : ∀ x, 0 ≤ f x) :
    let μ := uniformOfFintype (EdgePinnedColoring G u v ξ ζ)
    ((Fintype.card C : ℝ) - 2) * (1 - Real.log 2) * entropy μ f ≤
      (∑ c, expectedConditionalEntropyWhen μ (fun σ ↦ σ.val.colorClass c) (· ≠ ∅) f) +
      (1 - Real.log 2) * (∑ c, expectedConditionalEntropyWhen μ
        (fun σ ↦ σ.val.colorClass c) (· = ∅) f) := by
  obtain ⟨e', hu, hv⟩ := cycleGraph_exists_iso_pins e huv
  let d : PinnedCycleColoring n ξ ζ ≃ EdgePinnedColoring G u v ξ ζ :=
    pinnedCycleColoringAlongIso e' hu hv
  let _ : Nonempty (PinnedCycleColoring n ξ ζ) := nonempty_pinnedCycleColoring hq ξ ζ hne
  let ν := uniformOfFintype (PinnedCycleColoring n ξ ζ)
  let μ := uniformOfFintype (EdgePinnedColoring G u v ξ ζ)
  let obs (c : C) (σ : PinnedCycleColoring n ξ ζ) := σ.val.colorClass c
  let obs' (c : C) (σ : EdgePinnedColoring G u v ξ ζ) := σ.val.colorClass c
  have hobs (c : C) (x : PinnedCycleColoring n ξ ζ) : obs' c (d x) = e' '' obs c x :=
    pinnedCycleColoringAlongIso_colorClass e' hu hv x c
  have hfiber (c : C) (x y : PinnedCycleColoring n ξ ζ) :
      obs' c (d x) = obs' c (d y) ↔ obs c x = obs c y := by
    rw [hobs, hobs]
    exact Set.image_eq_image e'.injective
  have hevent (c : C) (x : PinnedCycleColoring n ξ ζ) :
      obs' c (d x) = ∅ ↔ obs c x = ∅ := by rw [hobs, Set.image_eq_empty]
  have hpush : μ = ν.map d := (uniformOfFintype_map_equiv d).symm
  have h₀ (c : C) : expectedConditionalEntropyWhen μ (obs' c) (· = ∅) f =
      expectedConditionalEntropyWhen ν (obs c) (· = ∅) (fun x ↦ f (d x)) := by
    rw [hpush, entropyWhen_map]
    exact entropyWhen_congr ν _ _ _ _ (hfiber c) (hevent c) _
  have h₁ (c : C) : expectedConditionalEntropyWhen μ (obs' c) (· ≠ ∅) f =
      expectedConditionalEntropyWhen ν (obs c) (· ≠ ∅) (fun x ↦ f (d x)) := by
    rw [hpush, entropyWhen_map]
    exact entropyWhen_congr ν _ _ _ _ (hfiber c) (fun x ↦ not_congr (hevent c x)) _
  change ((Fintype.card C : ℝ) - 2) * (1 - Real.log 2) * entropy μ f ≤
    (∑ c, expectedConditionalEntropyWhen μ (obs' c) (· ≠ ∅) f) +
    (1 - Real.log 2) * (∑ c, expectedConditionalEntropyWhen μ (obs' c) (· = ∅) f)
  simp only [h₀, h₁]
  rw [hpush, entropy_map_equiv]
  exact refined_entropy_pinnedCycle hq hne _ (fun x ↦ hf (d x))

omit [Fintype V] [DecidableEq C] in
/-- Distinct colors on any edge extend to a proper coloring of the cycle. -/
theorem nonempty_edgePinnedCycle_of_iso (e : cycleGraph (n + 3) ≃g G) (huv : G.Adj u v)
    (hq : 3 ≤ Fintype.card C) (hne : ξ ≠ ζ) : Nonempty (EdgePinnedColoring G u v ξ ζ) := by
  obtain ⟨e', hu, hv⟩ := cycleGraph_exists_iso_pins e huv
  exact (nonempty_pinnedCycleColoring hq ξ ζ hne).map (pinnedCycleColoringAlongIso e' hu hv)

/-- Lemma 4.7 in its reciprocal form, with the pinned coloring law constructed from the
cycle and pin hypotheses. -/
theorem entropy_le_refined_pinnedCycle_of_iso (e : cycleGraph (n + 3) ≃g G) (huv : G.Adj u v)
    (hq : 3 ≤ Fintype.card C) (hne : ξ ≠ ζ)
    (f : EdgePinnedColoring G u v ξ ζ → ℝ) (hf : ∀ x, 0 ≤ f x) :
    let _ : Nonempty (EdgePinnedColoring G u v ξ ζ) :=
      nonempty_edgePinnedCycle_of_iso e huv hq hne
    let μ := uniformOfFintype (EdgePinnedColoring G u v ξ ζ)
    entropy μ f ≤ 1 / (((Fintype.card C : ℝ) - 2) * (1 - Real.log 2)) *
      ((∑ c, expectedConditionalEntropyWhen μ (fun σ ↦ σ.val.colorClass c) (· ≠ ∅) f) +
      (1 - Real.log 2) * (∑ c, expectedConditionalEntropyWhen μ
        (fun σ ↦ σ.val.colorClass c) (· = ∅) f)) := by
  let : Nonempty (EdgePinnedColoring G u v ξ ζ) := nonempty_edgePinnedCycle_of_iso e huv hq hne
  have hcard : (3 : ℝ) ≤ Fintype.card C := by exact_mod_cast hq
  have hlog := Real.log_lt_sub_one_of_pos (x := 2) (by norm_num) (by norm_num)
  have hpos : 0 < ((Fintype.card C : ℝ) - 2) * (1 - Real.log 2) :=
    mul_pos (by linarith) (by linarith)
  dsimp only
  rw [one_div_mul_eq_div, le_div_iff₀ hpos, mul_comm (entropy _ f)]
  exact refined_entropy_pinnedCycle_of_iso e huv hq hne f hf

/-- Lemma 4.6 for an arbitrary ordered pinned edge of a cycle. -/
theorem acse_pinnedCycle_of_iso (e : cycleGraph (n + 3) ≃g G) (huv : G.Adj u v)
    (hq : 3 ≤ Fintype.card C) (hne : ξ ≠ ζ) :
    let _ : Nonempty (EdgePinnedColoring G u v ξ ζ) := nonempty_edgePinnedCycle_of_iso e huv hq hne
    ACSE (uniformOfFintype (EdgePinnedColoring G u v ξ ζ)) (fun σ v ↦ σ.val v)
      (1 / (((Fintype.card C : ℝ) - 2) * (1 - Real.log 2))) := by
  let _ : Nonempty (EdgePinnedColoring G u v ξ ζ) := nonempty_edgePinnedCycle_of_iso e huv hq hne
  apply acse_of_refined_cycle_entropy _ _ _ hq (refined_entropy_pinnedCycle_of_iso e huv hq hne)
  intro x
  rw [Cslib.Probability.PMF.uniformOfFintype_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast]
  exact inv_pos.mpr (by exact_mod_cast Fintype.card_pos)

end

end Papers.arxiv_2607_10119
