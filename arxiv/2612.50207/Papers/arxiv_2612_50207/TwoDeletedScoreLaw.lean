/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2612_50207.RetainedScoreDirections
public import Mathlib.Probability.HasLaw
import Mathlib.Tactic

/-! # The retained direction and the two omitted observations -/

@[expose] public section
namespace Papers.arxiv_2612_50207
open WithLp MeasureTheory ProbabilityTheory

variable {n p q : ℕ}
local notation "I" => Fin p ⊕ Fin q
local notation "X" => EuclideanSpace ℝ (Fin p)
local notation "Y" => EuclideanSpace ℝ (Fin q)
local notation "E" => EuclideanSpace ℝ I

/-- Reversing the order of the omitted indices gives the same selected direction. -/
theorem twoDeletedScoreDirection_comm (dim : 2 ≤ Fintype.card I) (x y : ℝ)
    (fallback : X × Y) (r : Fin n → E) (i j : Fin n) :
    twoDeletedScoreDirection dim x y fallback r i j = twoDeletedScoreDirection dim x y fallback r j i := by
  unfold twoDeletedScoreDirection
  rw [leaveTwoOutGram_comm _ i j]

/-- The direction fitted after both deletions and the two omitted observations have
product law. The common row distribution can be arbitrary. -/
theorem twoDeletedScoreDirection_hasLaw_pair {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (R : Fin n → Ω → E) (hi : iIndepFun R P)
    {γ : Measure E} (hlaw : ∀ l, HasLaw (R l) γ P) (dim : 2 ≤ Fintype.card I)
    (x y : ℝ) (fallback : X × Y) (i j : Fin n) (hij : i ≠ j) :
    let d := fun ω ↦ twoDeletedScoreDirection dim x y fallback (fun k ↦ R k ω) i j
    HasLaw (fun ω ↦ (d ω, (R i ω, R j ω))) ((P.map d).prod (γ.prod γ)) P := by
  intro d
  let s := (Finset.univ.erase i).erase j
  let t : Finset (Fin n) := {i,j}
  let g (z : s → E) := retainedGram s (fun l ↦ ofLp (z l)) id
  let f := fun G ↦ blockScoreDirection fallback (selectedRidgeDirection x y ((0 : Fin 2).castLE dim) G)
  have hg : Measurable g := by
    apply Measurable.of_eval
    intro a
    apply Measurable.of_eval
    intro b
    change Measurable (fun z : s → E ↦ (n:ℝ)⁻¹ * ∑ l : s, z l a * z l b)
    fun_prop
  have hf : Measurable f := (measurable_blockScoreDirection fallback).comp
    (measurable_selectedRidgeDirection x y _)
  have hm : AEMeasurable (retainedRows R s) P := .of_eval fun l ↦ (hlaw l).aemeasurable
  have hd : HasLaw d (P.map d) P := ⟨(hf.comp hg).comp_aemeasurable hm, rfl⟩
  have hdisj : Disjoint s t := by
    refine Finset.disjoint_left.mpr ?_
    intro k hk hkt
    rcases Finset.mem_insert.mp hkt with h | h
    · subst k
      simp [s] at hk
    · have h' := Finset.mem_singleton.mp h
      subst k
      simp [s] at hk
  let a : t := ⟨i, by simp [t]⟩
  let b : t := ⟨j, by simp [t]⟩
  have hind : IndepFun d (fun ω ↦ (R i ω, R j ω)) P :=
    (hi.indepFun_finset₀ s t hdisj (fun k ↦ (hlaw k).aemeasurable)).comp (hf.comp hg)
      ((measurable_pi_apply a).prodMk (measurable_pi_apply b))
  have hpair : HasLaw (fun ω ↦ (R i ω, R j ω)) (γ.prod γ) P :=
    (indepFun_iff_hasLaw_prodMk_prod (hlaw i) (hlaw j)).mp (hi.indepFun hij)
  exact (indepFun_iff_hasLaw_prodMk_prod hd hpair).mp hind

end Papers.arxiv_2612_50207
