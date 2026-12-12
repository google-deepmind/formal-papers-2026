module

/-
Copyright 2026 Chunyang Wang
Released under Apache 2.0 license as described in the file LICENSE.
-/

public import Papers.arxiv_2607_10119.OuterplanarEarReveal
public import Papers.arxiv_2607_10119.Tensorization
import Papers.arxiv_2607_10119.ColoringAttachment
import Papers.arxiv_2607_10119.EntropyPushforward

/-!
# Attaching a pinned cycle

A bound for the retained graph and bounds for two-endpoint-pinned cycles
imply the same colorwise tensorization bound after attaching an ear.
-/

namespace Papers.arxiv_2607_10119

public section

open scoped BigOperators
open SimpleGraph
open Cslib.Probability.PMF (uniformOfFintype uniformOfFintype_map_equiv)

variable {V C : Type*} {G : SimpleGraph V}

namespace OuterplanarCycleEar

variable (e : OuterplanarCycleEar G)

/-- Proper colorings of an ear with the attachment edge pinned by a retained coloring. -/
abbrev FiberCycle (τ : (G.induce e.retained).Coloring C) :=
  EdgePinnedColoring (cycleGraph (e.lengthOffset + 3))
    0 (Fin.last (e.lengthOffset + 2)) (τ e.retainedLeft) (τ e.retainedRight)

variable [DecidableEq C]

private theorem fiber_reveal_eq_iff (S : Finset C) (τ : (G.induce e.retained).Coloring C)
    (σ υ : {σ : G.Coloring C // e.restrictColoring σ = τ}) :
    revealOutside S (e.coloringFiberEquiv τ σ).val =
      revealOutside S (e.coloringFiberEquiv τ υ).val ↔
      e.revealInterior S σ.val = e.revealInterior S υ.val := by
  constructor
  · intro h
    funext v
    obtain ⟨v, ⟨i, -, -, rfl⟩⟩ := v
    simpa only [revealOutside, revealInterior, paletteView, e.coloringFiberEquiv_apply]
      using congrFun h i
  · intro h
    funext i
    by_cases hi : i = 0
    · subst i
      simp only [revealOutside,
        (e.coloringFiberEquiv τ σ).property.1, (e.coloringFiberEquiv τ υ).property.1]
    by_cases hl : i = Fin.last (e.lengthOffset + 2)
    · subst i
      simp only [revealOutside,
        (e.coloringFiberEquiv τ σ).property.2, (e.coloringFiberEquiv τ υ).property.2]
    simpa only [revealOutside, revealInterior, paletteView, e.coloringFiberEquiv_apply]
      using congrFun h (⟨e.embed i, i, hi, hl, rfl⟩ : e.interior)

variable [Fintype V] [Fintype C] [Nonempty (G.Coloring C)]

open Classical in
private theorem local_acte {K : ℝ}
    (hCycle : ∀ τ : (G.induce e.retained).Coloring C,
      ∀ [Nonempty (e.FiberCycle τ)],
        ACTE (uniformOfFintype (e.FiberCycle τ)) (fun x v ↦ x.val v) K)
    (f : G.Coloring C → ℝ) (hf : ∀ y, 0 ≤ f y) (x : G.Coloring C)
    (h : 0 < fiberMass (uniformOfFintype (G.Coloring C)) e.restrictColoring
      (e.restrictColoring x)) :
    let ν := conditionalPMF (uniformOfFintype (G.Coloring C)) e.restrictColoring
      (e.restrictColoring x) h
    entropy ν (fun y ↦ f y.val) ≤ K * ∑ i : WSKColorPair C,
      expectedConditionalEntropy ν (fun y ↦ e.revealInterior i.val y.val) (fun y ↦ f y.val) := by
  classical
  let τ := e.restrictColoring x
  let t := e.coloringFiberEquiv τ
  let : Nonempty {y // e.restrictColoring y = τ} := ⟨⟨x, rfl⟩⟩
  let : Nonempty (e.FiberCycle τ) := Nonempty.map t inferInstance
  let g (y : e.FiberCycle τ) := f (t.symm y).val
  let μ := uniformOfFintype {y // e.restrictColoring y = τ}
  have hpull : (fun y ↦ g (t y)) = fun y ↦ f y.val := by
    funext y
    simp only [g, Equiv.symm_apply_apply]
  have hb := (hCycle τ).2 g (fun y ↦ hf (t.symm y).val)
  change entropy (uniformOfFintype (e.FiberCycle τ)) g ≤ K * ∑ i ∈ _,
    expectedConditionalEntropy (uniformOfFintype (e.FiberCycle τ))
      (fun y ↦ revealOutside i y.val) g at hb
  rw [← sum_wskColorPair, ← uniformOfFintype_map_equiv t, entropy_pmf_map, hpull] at hb
  dsimp only
  rw [conditional_uniform e.restrictColoring x h]
  refine hb.trans_eq (congrArg (K * ·) ?_)
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [expectedConditionalEntropy_pmf_map, hpull]
  exact expectedConditionalEntropy_congr_observe μ _ _ (e.fiber_reveal_eq_iff i.val τ) _

open Classical in
/-- Colorwise tensorization is preserved upon gluing an ear with the same bound. -/
theorem acte_attach {K : ℝ}
    (hBase : letI := Nonempty.map (e.restrictColoring (C := C)) inferInstance
      ACTE (uniformOfFintype ((G.induce e.retained).Coloring C)) (fun x v ↦ x v) K)
    (hCycle : ∀ τ : (G.induce e.retained).Coloring C,
      ∀ [Nonempty (e.FiberCycle τ)],
        ACTE (uniformOfFintype (e.FiberCycle τ)) (fun x v ↦ x.val v) K) :
    ACTE (uniformOfFintype (G.Coloring C)) (fun x v ↦ x v) K := by
  classical
  let := Nonempty.map (e.restrictColoring (C := C)) inferInstance
  refine acte_of_uniform_coloring_attachment (H := G.induce e.retained)
    (D := e.interior → Option C) (K := K) e.restrictColoring e.uniform_map_restrict
    (fun i ↦ e.revealInterior i.val) hBase ?_ ?_ ?_
  · exact fun i ↦ e.reveal_partition i.val
  · exact fun i ↦ e.conditional_revealInterior_mass_eq i.val
  · dsimp only
    intro f hf x h
    let r := e.restrictColoring (C := C)
    let ν := conditionalPMF (uniformOfFintype (G.Coloring C)) r (r x) h
    let fiberFintype : Fintype {y // r y = r x} := inferInstance
    have hl (inst : Fintype {y // r y = r x}) :
        letI := inst
        entropy ν (fun y ↦ f y.val) ≤ K * ∑ i : WSKColorPair C,
          expectedConditionalEntropy ν (fun y ↦ e.revealInterior i.val y.val)
            (fun y ↦ f y.val) := by
      have hi : inst = fiberFintype := Subsingleton.elim _ _
      rw [hi]
      exact e.local_acte hCycle f hf x h
    exact hl _

end OuterplanarCycleEar

end

end Papers.arxiv_2607_10119
