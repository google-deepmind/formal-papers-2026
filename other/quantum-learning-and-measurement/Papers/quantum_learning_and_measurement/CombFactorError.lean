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

public import Papers.quantum_learning_and_measurement.CombFactorTraceTester

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Equivalent operational error criteria for fixed ports

Convergence includes every finite frequency uniformly and also the
reference point. The tester quantifier is inside the eventual bound.
-/

noncomputable section
namespace QuantumLearning.CombFactor
open Matrix Filter Finset Band
open scoped Matrix Topology ComplexConjugate InnerProductSpace ComplexOrder
variable {P : List Port} {G R : Register} {κ : ℝ}

open scoped Matrix.Norms.Elementwise

/-- `AllFrequencies` is given by `(∀ x, f (cayley κ x)) ∧ f 1`. -/
def AllFrequencies (κ : ℝ) (f : ℂ → Prop) : Prop := (∀ x, f (cayley κ x)) ∧ f 1

theorem allFrequencies_iff (hk : 0 < κ) {f : ℂ → Prop} :
    AllFrequencies κ f ↔ ∀ z ∈ boundary, f z := by
  constructor
  · rintro ⟨h,hr⟩ z hz
    by_cases h1 : z = 1
    · exact h1.symm ▸ hr
    · rw [← cayley_frequency hk (mem_boundary.mp hz) h1]
      exact h _
  · intro h
    exact ⟨fun x => h _ (mem_boundary.mpr (cayley_norm hk x)), h 1 (mem_boundary.mpr (by simp))⟩

/-- `ChoiConvergence` is given by `∀ ε > (0 : ℝ), ∀ᶠ n in atTop, AllFrequencies κ fun z =>
traceNorm (D n z - J z) < ε`. -/
def ChoiConvergence (κ : ℝ) (D : ℕ → ℂ → Sq P ℂ) (J : ℂ → Sq P ℂ) : Prop :=
  ∀ ε > (0 : ℝ), ∀ᶠ n in atTop, AllFrequencies κ fun z =>
    traceNorm (D n z - J z) < ε

/-- `TesterConvergence` is given by `∀ ε > (0 : ℝ), ∀ᶠ n in atTop, AllFrequencies κ fun z => ∀ {G}
(t : Tester P G), traceNorm (t.output (D n z) - t.output (J z)) < ε`. -/
def TesterConvergence (κ : ℝ) (D : ℕ → ℂ → Sq P ℂ) (J : ℂ → Sq P ℂ) : Prop :=
  ∀ ε > (0 : ℝ), ∀ᶠ n in atTop, AllFrequencies κ fun z =>
    ∀ {G} (t : Tester P G), traceNorm (t.output (D n z) - t.output (J z)) < ε

theorem scale_tolerance {C ε : ℝ} (hc : 0 ≤ C) (he : 0 < ε) :
    ∃ δ > 0, ∀ a : ℝ, a < δ → C * a < ε := by
  have hp : 0 < C + 1 := by positivity
  let δ := ε / (C+1)
  have hd : 0 < δ := div_pos he hp
  refine ⟨δ,hd,fun a ha => ?_⟩
  calc
    C * a ≤ C * δ := mul_le_mul_of_nonneg_left ha.le hc
    _ < (C+1) * δ := mul_lt_mul_of_pos_right (by linarith) hd
    _ = ε := mul_div_cancel₀ ε hp.ne'

variable {D : ℕ → ℂ → Sq P ℂ} {J : ℂ → Sq P ℂ}

theorem choiConvergence_iff (hk : 0 < κ) :
    ChoiConvergence κ D J ↔ TendstoUniformlyOn D J atTop boundary := by
  rw [Metric.tendstoUniformlyOn_iff]
  constructor
  · intro h ε he
    filter_upwards [h ε he] with n hn
    intro z hz
    rw [dist_eq_norm']
    exact (traceNorm_lower _).trans_lt ((allFrequencies_iff hk).mp hn z hz)
  · intro h ε he
    obtain ⟨δ,hd,hδ⟩ := scale_tolerance (sq_nonneg (Fintype.card (history P) : ℝ)) he
    filter_upwards [h _ hd] with n hn
    rw [allFrequencies_iff hk]
    intro z hz
    apply (traceNorm_upper _).trans_lt
    exact hδ _ (by simpa only [dist_eq_norm'] using hn z hz)

theorem testerConvergence_iff (hk : 0 < κ) (ha : inputDim P ≠ 0) :
    TesterConvergence κ D J ↔ ChoiConvergence κ D J := by
  constructor
  · intro h ε he
    obtain ⟨t,ht⟩ := bell_trace_bound ha
    obtain ⟨δ,hd,hδ⟩ := scale_tolerance (Nat.cast_nonneg (inputDim P)) he
    filter_upwards [h _ hd] with n hn
    rw [allFrequencies_iff hk] at hn ⊢
    intro z hz
    apply (ht _).trans_lt
    rw [Tester.output_sub]
    exact hδ _ (hn z hz t)
  · intro h ε he
    obtain ⟨δ,hd,hδ⟩ := scale_tolerance (testerFactor_nonneg P) he
    filter_upwards [h _ hd] with n hn
    rw [allFrequencies_iff hk] at hn ⊢
    intro z hz G t
    rw [← Tester.output_sub]
    exact (t.trace_bound _).trans_lt (hδ _ ((traceNorm_lower _).trans_lt (hn z hz)))

end QuantumLearning.CombFactor

end

end Papers.quantum_learning_and_measurement
