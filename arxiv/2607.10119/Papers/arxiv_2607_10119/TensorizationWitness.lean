module

/-
Copyright 2026 Chunyang Wang
Released under Apache 2.0 license as described in the file LICENSE.

Source: Chunyang Wang, Yuichi Yoshida, and Zihan Zhang, arXiv:2607.10119v1.
-/

public import Papers.arxiv_2607_10119.Tensorization
import Papers.arxiv_2607_10119.Singleton
import Mathlib.Tactic

/-!
# A singleton witness for Theorem 1.5
-/

namespace Papers.arxiv_2607_10119

public section

open scoped BigOperators ENNReal
open Cslib.Probability.PMF (uniformOfFintype)

variable {V : Type*} {G : SimpleGraph V}

private theorem acse_three_subsingleton [Fintype V] [Subsingleton V]
    [Nonempty (G.Coloring (Fin 3))] :
    ACSE (uniformOfFintype (G.Coloring (Fin 3))) (fun x v => x v) 1 := by
  classical
  rcases isEmpty_or_nonempty V with hV | hV
  · let μ := uniformOfFintype (G.Coloring (Fin 3))
    refine ⟨by norm_num, ?_⟩
    intro f _
    change entropy μ f ≤ 1 * ∑ c, expectedConditionalEntropy μ (fun x => {v : V | x v = c}) f
    obtain ⟨σ⟩ := ‹Nonempty (G.Coloring (Fin 3))›
    have hcolor (τ : G.Coloring (Fin 3)) : τ = σ :=
      RelHom.ext fun w => isEmptyElim w
    have he (g : G.Coloring (Fin 3) → ℝ) : expectation μ g = g σ := by
      unfold expectation
      have heq (τ : G.Coloring (Fin 3)) : g τ = g σ := congrArg g (hcolor τ)
      simp only [heq, ← Finset.sum_mul, sum_pmf_toReal, one_mul]
    have hent (g : G.Coloring (Fin 3) → ℝ) : entropy μ g = 0 := by
      rw [entropy, he, he, sub_self]
    have hcond (j : Fin 3) :
        expectedConditionalEntropy μ (fun x => {v : V | x v = j}) f = 0 := by
      simpa only [hent, zero_add] using
        (law_total_entropy μ (fun x => {v : V | x v = j}) f).symm
    simp only [hent, hcond, Finset.sum_const_zero, mul_zero, le_refl]
  · have h := acse_singleton_coloring (G := G) (C := Fin 3) (by decide)
    convert h using 1
    norm_num

/-- The hypotheses of Theorem 1.5 hold for a one-vertex graph with three distinct colors. -/
theorem singletonThreeColorWitness :
    ∃ σ τ : (⊥ : SimpleGraph (Fin 1)).Coloring (Fin 3), σ ≠ τ ∧
      ∀ (U : Set (Fin 1)) [Fintype U]
        [Nonempty (((⊥ : SimpleGraph (Fin 1)).induce U).Coloring (Fin 3))],
        ACSE (uniformOfFintype (((⊥ : SimpleGraph (Fin 1)).induce U).Coloring (Fin 3)))
          (fun x v => x v) 1 := by
  let color (c : Fin 3) : (⊥ : SimpleGraph (Fin 1)).Coloring (Fin 3) :=
    SimpleGraph.Coloring.mk (fun _ => c) (fun h => False.elim h)
  refine ⟨color 0, color 1, ?_, fun _ => acse_three_subsingleton⟩
  intro he
  exact (by decide : (0 : Fin 3) ≠ 1) (congrArg (fun η => η 0) he)

/-- Theorem 1.5 applied to a concrete graph whose coloring space is nontrivial. -/
theorem singletonThreeColorACTE :
    ∃ σ τ : (⊥ : SimpleGraph (Fin 1)).Coloring (Fin 3), σ ≠ τ ∧
      let _ : Nonempty ((⊥ : SimpleGraph (Fin 1)).Coloring (Fin 3)) := ⟨σ⟩
      ACTE (uniformOfFintype ((⊥ : SimpleGraph (Fin 1)).Coloring (Fin 3)))
        (fun x v => x v) (localizationConstant (fun _ => 1) 3) := by
  obtain ⟨σ, τ, hne, hACSE⟩ := singletonThreeColorWitness
  refine ⟨σ, τ, hne, ?_⟩
  let : Nonempty ((⊥ : SimpleGraph (Fin 1)).Coloring (Fin 3)) := ⟨σ⟩
  apply acse_induced_implies_acte (by decide : 3 ≤ 3) (fun _ => 1)
  intro i hi hi' U _ _
  obtain rfl : i = 3 := by omega
  exact hACSE U

end

end Papers.arxiv_2607_10119
