module

/-
Copyright 2026 Chunyang Wang
Released under Apache 2.0 license as described in the file LICENSE.

Source: Chunyang Wang, Yuichi Yoshida, and Zihan Zhang, arXiv:2607.10119v1.
-/

public import Papers.arxiv_2607_10119.CycleComparisonTransport
import Papers.arxiv_2607_10119.CycleACTEFinal
import Papers.arxiv_2607_10119.CycleReveal

/-!
# Transport of pinned-cycle tensorization

Relabeling both the configurations and the color reveals gives the ACTE bound at any pinned edge.
-/

namespace Papers.arxiv_2607_10119

public section

open SimpleGraph
open scoped BigOperators
open Cslib.Probability.PMF (uniformOfFintype uniformOfFintype_map_equiv)

variable {n : ℕ} {V C : Type*} [Fintype V] [Fintype C] [DecidableEq C]
  {G : SimpleGraph V} {u v : V} {ξ ζ : C}

/-- Lemma 4.11 for any ordered edge of a graph isomorphic to a cycle. -/
theorem acte_pinned_cycle_of_iso (e : cycleGraph (n + 3) ≃g G) (huv : G.Adj u v)
    (hq : 3 ≤ Fintype.card C) (hne : ξ ≠ ζ) :
    let _ : Nonempty (EdgePinnedColoring G u v ξ ζ) := nonempty_edgePinnedCycle_of_iso e huv hq hne
    ACTE (uniformOfFintype (EdgePinnedColoring G u v ξ ζ)) (fun σ i ↦ σ.val i)
      (1 / (1 - Real.log 2)) := by
  let _ : Nonempty (EdgePinnedColoring G u v ξ ζ) := nonempty_edgePinnedCycle_of_iso e huv hq hne
  let _ : Nonempty (PinnedCycleColoring n ξ ζ) := nonempty_pinnedCycleColoring hq ξ ζ hne
  obtain ⟨e', hu, hv⟩ := cycleGraph_exists_iso_pins e huv
  let X := PinnedCycleColoring n ξ ζ
  let Y := EdgePinnedColoring G u v ξ ζ
  let ν := uniformOfFintype X
  let μ := uniformOfFintype Y
  let d : X ≃ Y := pinnedCycleColoringAlongIso e' hu hv
  let K := 1 / (1 - Real.log 2)
  have hA : ACTE ν (fun σ i ↦ σ.val i) K := acte_pinned_cycle hq hne
  have hpush : μ = ν.map d := (uniformOfFintype_map_equiv d).symm
  refine ⟨hA.1, fun f hf ↦ ?_⟩
  let g : X → ℝ := f ∘ d
  have hpull (P : Finset C) : expectedConditionalEntropy μ (revealEdgeOutside P) f =
      expectedConditionalEntropy ν (revealEdgeOutside P) g := by
    rw [hpush, expectedConditionalEntropy_map_equiv]
    apply expectedConditionalEntropy_congr_observe
    intro x y
    have hpoint (s : X) (i : Fin (n + 3)) :
        revealEdgeOutside P (d s) (e' i) = revealEdgeOutside P s i := by
      unfold revealEdgeOutside revealOutside
      rw [pinnedCycleColoringAlongIso_apply e' hu hv]
    constructor
    · intro h
      funext i
      rw [← hpoint x i, ← hpoint y i]
      exact congrFun h (e' i)
    · intro h
      funext i
      obtain ⟨j, rfl⟩ := e'.surjective i
      rw [hpoint x j, hpoint y j]
      exact congrFun h j
  change entropy μ f ≤ K * ∑ P ∈ (Finset.univ : Finset C).powersetCard 2,
    expectedConditionalEntropy μ (revealEdgeOutside P) f
  simp only [hpull]
  rw [hpush, entropy_map_equiv]
  exact hA.2 g (fun x ↦ hf (d x))

end

end Papers.arxiv_2607_10119
