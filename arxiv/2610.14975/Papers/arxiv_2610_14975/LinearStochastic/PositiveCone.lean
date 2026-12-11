module

/- Source paper attribution (adapted work):
   Adapted from Qi Lü and Yu Wang, "A Unified Kalman-Type Classification of
   Controllability for Linear Stochastic Systems", arXiv:2610.14975v2,
   https://arxiv.org/abs/2610.14975v2. Copyright (c) 2026 Qi Lü and Yu Wang.
   The paper is licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/)
   and is provided without warranties (https://creativecommons.org/licenses/by/4.0/legalcode).
   Adaptation: mathematical statements and proofs expressed in Lean 4 with AI assistance.
   See README.md for software provenance and scope.
-/

/-
Copyright 2026 Yu Wang and contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/


public import Papers.arxiv_2610_14975.LinearStochastic.OpenConeAlternative
public import Mathlib.Analysis.InnerProductSpace.Adjoint

namespace Papers.arxiv_2610_14975

public section


/-!
# The open cone of uniformly positive symmetric operators

The positivity margin is an explicit quadratic-form bound. It implies the
strict positive definiteness required by the LMI. This cone is open and convex
and contains the identity, so it can be used in the proved separation theorem.
-/
noncomputable section
namespace LinearStochastic.PositiveCone

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [instCompleteSpaceE : CompleteSpace E]

/-- Positive definiteness with a uniform quadratic-form margin. -/
@[expose]
def UniformPositive (T : E →L[ℝ] E) : Prop :=
  ∃ ε : ℝ, 0 < ε ∧ ∀ x, ε * ‖x‖ ^ 2 ≤ inner ℝ (T x) x

omit instCompleteSpaceE in
theorem uniformPositive_strict
    (T : E →L[ℝ] E) (h : UniformPositive T)
    (x : E) (hx : x ≠ 0) : 0 < inner ℝ (T x) x := by
  obtain ⟨ε, hε, hbound⟩ := h
  exact lt_of_lt_of_le (mul_pos hε (sq_pos_of_pos (norm_pos_iff.mpr hx))) (hbound x)

omit instCompleteSpaceE in
theorem uniformPositive_id : UniformPositive (ContinuousLinearMap.id ℝ E) := by
  refine ⟨1, zero_lt_one, ?_⟩
  intro x
  simp

omit instCompleteSpaceE in
/-- Positivity persists inside a norm ball of radius equal to its margin. -/
theorem uniformPositive_of_norm_sub_lt
    [CompleteSpace E] (T S : E →L[ℝ] E) (ε : ℝ)
    (_hε : 0 < ε) (hT : ∀ x, ε * ‖x‖ ^ 2 ≤ inner ℝ (T x) x)
    (hclose : ‖S - T‖ < ε) : UniformPositive S := by
  let D := S - T
  let δ := ‖D‖ / ε
  have hδ : δ < 1 := (div_lt_one _hε).mpr hclose
  refine ⟨ε * (1 - δ), mul_pos _hε (sub_pos.mpr hδ), ?_⟩
  intro x
  have he : ε * (1 - δ) = ε - ‖D‖ := by
    dsimp only [δ]
    field_simp
  rw [he]
  have hdual := abs_real_inner_le_norm x (D.adjoint x)
  rw [ContinuousLinearMap.adjoint_inner_right] at hdual
  have hop := mul_le_mul_of_nonneg_left (D.adjoint.le_opNorm x) (norm_nonneg x)
  rw [ContinuousLinearMap.adjoint.norm_map] at hop
  have hind := neg_le_of_abs_le (hdual.trans hop)
  change -(‖x‖ * (‖D‖ * ‖x‖)) ≤ inner ℝ ((S - T) x) x at hind
  rw [sub_apply, inner_sub_left] at hind
  nlinarith [hT x]

/-- The actual cone lives in the real vector space of symmetric operators. -/
@[expose]
def cone : Set (selfAdjoint (E →L[ℝ] E)) := {T | UniformPositive T.val}

theorem cone_nonempty : (cone (E := E)).Nonempty :=
  ⟨⟨ContinuousLinearMap.id ℝ E, by
      change IsSelfAdjoint (1 : E →L[ℝ] E)
      exact IsSelfAdjoint.one (E →L[ℝ] E)⟩, uniformPositive_id⟩

theorem cone_isOpen : IsOpen (cone (E := E)) := by
  rw [Metric.isOpen_iff]
  intro T hT
  obtain ⟨ε, hε, hbound⟩ := hT
  refine ⟨ε, hε, ?_⟩
  intro S hS
  apply uniformPositive_of_norm_sub_lt T.val S.val ε hε hbound
  simpa [Metric.mem_ball, dist_eq_norm] using hS

theorem cone_convex : Convex ℝ (cone (E := E)) := by
  intro T hT S hS a b ha hb hab
  obtain ⟨ε, hε, hT⟩ := hT
  obtain ⟨δ, hδ, hS⟩ := hS
  have hpos : 0 < a * ε + b * δ := by
    by_cases ha0 : a = 0
    · subst a
      simp only [zero_add] at hab
      simp [hab, hδ]
    · have hprod := mul_pos (lt_of_le_of_ne ha (Ne.symm ha0)) hε
      have hprod' := mul_nonneg hb hδ.le
      linarith
  refine ⟨a * ε + b * δ, hpos, ?_⟩
  intro x
  change (a * ε + b * δ) * ‖x‖ ^ 2 ≤ inner ℝ ((a • T.val + b • S.val) x) x
  simp only [add_apply, smul_apply,
    inner_add_left, real_inner_smul_left]
  have ht := mul_le_mul_of_nonneg_left (hT x) ha
  have hs := mul_le_mul_of_nonneg_left (hS x) hb
  nlinarith

/-- Applying separation to this concrete positivity cone requires no
unproved semidefinite duality or closed-image assumption. -/
theorem strict_positive_or_certificate (L : Submodule ℝ (selfAdjoint (E →L[ℝ] E))) :
    (∃ T, T ∈ L ∧ UniformPositive T.val) ∨
    (∃ f : selfAdjoint (E →L[ℝ] E) →L[ℝ] ℝ,
      f ≠ 0 ∧ (∀ T ∈ L, f T = 0) ∧ ∀ T, UniformPositive T.val → 0 < f T) := by
  exact OpenConeAlternative.strict_feasibility_or_certificate
    (E := selfAdjoint (E →L[ℝ] E)) L (cone (E := E))
    (cone_convex (E := E)) (cone_isOpen (E := E)) (cone_nonempty (E := E))

end LinearStochastic.PositiveCone

end
end
end Papers.arxiv_2610_14975
