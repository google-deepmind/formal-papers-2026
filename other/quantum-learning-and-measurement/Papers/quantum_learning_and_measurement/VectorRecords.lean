/-
Copyright (c) 2026 Brian Mingus. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brian Mingus
-/

module
/- Source paper attribution (adapted work):
Brian Mingus, "Universal resource laws for quantum learning and measurement".
Copyright (c) 2026 Brian Mingus. https://doi.org/10.83249/73jk-ax37
Version 1, https://hexagonmath.org/2612.12543v1
Licensed under CC BY 4.0, https://creativecommons.org/licenses/by/4.0/
The paper is provided as is, without warranties, to the extent permitted by law.
See CC BY 4.0 Section 5, https://creativecommons.org/licenses/by/4.0/legalcode.en#s5
Modifications: I adapted the companion proofs to the Lean module system and the
Papers.quantum_learning_and_measurement namespace. See README.md for details.
Companion code (Apache 2.0): https://github.com/mingusb/quantum-learning-and-measurement
-/

public import Mathlib.Analysis.Calculus.LocalExtr.Basic
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Papers.quantum_learning_and_measurement.VectorTrace

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Arbitrary finite readout and partial observation of classical histories

A stochastic map can forget the Kraus labels of a refined instrument,
merge terminal records or implement randomized postprocessing. Its trace
inequality uses only the probability functions and their actual derivatives.
-/

noncomputable section
namespace Phase.VectorMemory
open Module

/-- Fields of `Reporting` for arbitrary finite readout and partial observation of classical
histories: `weight`, `nonneg`, `normalized`. -/
structure Reporting (H Ω : Type*) [Fintype Ω] where
  /-- `Reporting.weight` has type `H → Ω → ℝ`. -/
  weight : H → Ω → ℝ
  /-- `Reporting.nonneg` has type `∀ h ω, 0 ≤ weight h ω`. -/
  nonneg : ∀ h ω, 0 ≤ weight h ω
  /-- `Reporting.normalized` has type `∀ h, ∑ ω, weight h ω = 1`. -/
  normalized : ∀ h, ∑ ω, weight h ω = 1

variable {H Ω : Type*} [Fintype H] [Fintype Ω] {p k m d : ℕ}

/-- `Reporting.forget` in arbitrary finite readout and partial observation of classical histories.
-/
def Reporting.forget [DecidableEq Ω] (g : H → Ω) : Reporting H Ω where
  weight h ω := if g h = ω then 1 else 0
  nonneg _ _ := by split <;> norm_num
  normalized _ := by simp

/-- `recordLaw` is given by `∑ h, R.weight h ω * P h θ`. -/
def recordLaw (P : H → Params p → ℝ) (R : Reporting H Ω) (ω : Ω) (θ : Params p) : ℝ :=
  ∑ h, R.weight h ω * P h θ

/-- `HasPartials` is given by `∀ h i, HasDerivAt (fun t : ℝ => P h (Pi.single i t)) (partialAtZero
(P h) i) 0`. -/
def HasPartials (P : H → Params p → ℝ) : Prop :=
  ∀ h i, HasDerivAt (fun t : ℝ => P h (Pi.single i t)) (partialAtZero (P h) i) 0

omit [Fintype H] in
lemma null_partial {P : H → Params p → ℝ} (hp : ∀ h θ, 0 ≤ P h θ) (hp' : HasPartials P)
    (h : H) (i : Fin p) (hz : P h 0 = 0) : partialAtZero (P h) i = 0 := by
  have hm : IsLocalMin (fun t : ℝ => P h (Pi.single i t)) 0 := by
    exact Filter.Eventually.of_forall fun t => by
      change P h (Pi.single i (0 : ℝ)) ≤ P h (Pi.single i t)
      rw [Pi.single_zero, hz]
      exact hp h _
  exact hm.hasDerivAt_eq_zero (hp' h i)

theorem record_probabilities {P : H → Params p → ℝ} (hp : ∀ h θ, 0 ≤ P h θ)
    (hn : ∀ θ, ∑ h, P h θ = 1) (R : Reporting H Ω) :
    (∀ ω θ, 0 ≤ recordLaw P R ω θ) ∧ (∀ θ, ∑ ω, recordLaw P R ω θ = 1) := by
  refine ⟨fun ω θ => Finset.sum_nonneg (fun h _ => mul_nonneg (R.nonneg h ω) (hp h θ)), ?_⟩
  intro θ
  unfold recordLaw
  rw [Finset.sum_comm]
  simp_rw [← Finset.sum_mul, R.normalized, one_mul]
  exact hn θ

theorem record_derivative {P : H → Params p → ℝ} (hp' : HasPartials P)
    (R : Reporting H Ω) (ω : Ω) (i : Fin p) :
    HasDerivAt (fun t : ℝ => recordLaw P R ω (Pi.single i t))
      (∑ h, R.weight h ω * partialAtZero (P h) i) 0 :=
  HasDerivAt.fun_sum fun h _ => (hp' h i).const_mul _

theorem record_partials {P : H → Params p → ℝ} (hp' : HasPartials P)
    (R : Reporting H Ω) : HasPartials (recordLaw P R) := by
  intro ω i
  rw [partialAtZero, (record_derivative hp' R ω i).deriv]
  exact record_derivative hp' R ω i

lemma merge_coordinate (r s w : H → ℝ) (hr : ∀ h, 0 ≤ r h)
    (hw : ∀ h, 0 ≤ w h) (hz : ∀ h, r h = 0 → s h = 0) :
    (∑ h, w h * s h) ^ 2 / (∑ h, w h * r h) ≤ ∑ h, w h * (s h ^ 2 / r h) := by
  have hwr (h : H) := mul_nonneg (hw h) (hr h)
  have hws (h : H) := mul_nonneg (hw h) (div_nonneg (sq_nonneg (s h)) (hr h))
  rcases (Finset.sum_nonneg (s := Finset.univ) (fun h _ => hwr h)).eq_or_lt with he | hl
  · rw [← he, div_zero]
    exact Finset.sum_nonneg fun h _ => hws h
  rw [div_le_iff₀' hl]
  refine Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul _ (fun h _ => hwr h)
    (fun h _ => hws h) (fun h _ => ?_)
  by_cases he : r h = 0
  · simp [he, hz h he]
  exact le_of_eq (by field_simp)

/-- Ordinary Fisher trace is monotone under a finite stochastic channel. -/
theorem record_trace_le {P : H → Params p → ℝ} (hp : ∀ h θ, 0 ≤ P h θ)
    (hp' : HasPartials P) (R : Reporting H Ω) :
    traceFI (recordLaw P R) ≤ traceFI P := by
  rw [traceFI_eq, traceFI_eq, Finset.sum_comm, Finset.sum_comm (f := fun h i =>
    partialAtZero (P h) i ^ 2 / P h 0)]
  refine Finset.sum_le_sum fun i _ => ?_
  calc
    _ ≤ ∑ ω, ∑ h, R.weight h ω * (partialAtZero (P h) i ^ 2 / P h 0) := by
      refine Finset.sum_le_sum fun ω _ => ?_
      rw [partialAtZero, (record_derivative hp' R ω i).deriv]
      exact merge_coordinate (fun h => P h 0) (fun h => partialAtZero (P h) i)
        (fun h => R.weight h ω) (fun h => hp h 0) (fun h => R.nonneg h ω)
        (fun h => null_partial hp hp' h i)
    _ = _ := by
      rw [Finset.sum_comm]
      simp_rw [← Finset.sum_mul, R.normalized, one_mul]

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F]

lemma budget_partials {X : H → Params p → E} (hX : WithBudget k m X) :
    HasPartials (fun h θ => ‖X h θ‖ ^ 2) := by
  obtain ⟨y, hy, _⟩ := hX.derivatives
  intro h i
  rw [partialAtZero_norm (X := X h) (hy h i)]
  simpa only [Pi.single_zero] using norm_sq_derivative (hy h i)

theorem observed_trace {X : H → Params p → E} (hX : WithBudget k m X)
    (R : Reporting H Ω) :
    traceFI (recordLaw (fun h θ => ‖X h θ‖ ^ 2) R) ≤ 4 * f p k m :=
  (record_trace_le (fun _ _ => sq_nonneg _) (budget_partials hX) R).trans (budget_trace hX)

/-- Adaptive upper bound after a free measurement into any output space and
arbitrary finite processing of initial, intermediate and terminal labels. -/
theorem measured_trace {H E : Type} [Fintype H] [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [FiniteDimensional ℂ E] (hd : finrank ℂ E ≤ d)
    {X : H → Params p → E} (hc : Adaptive p E m X)
    {B : H → Type*} [∀ h, Fintype (B h)] (A : ∀ h, Instrument E F (B h))
    (R : Reporting (Σ h, B h) Ω) :
    traceFI (recordLaw (fun a θ => ‖process X A a θ‖ ^ 2) R) ≤ 4 * f p (min p (d-1)) m :=
  observed_trace (process_budget (adaptive_budget hd hc) A) R

end Phase.VectorMemory
end

end Papers.quantum_learning_and_measurement
