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

public import Papers.quantum_learning_and_measurement.LearnBridgeResonantProbe

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Pairwise event-distance separation at and away from resonance
-/

open MeasureTheory Filter Finset
open scoped ENNReal Topology ComplexConjugate Real
noncomputable section
namespace QuantumLearning.Stationary

variable {x y t s w v : ℝ} {m n : ℤ}
variable {ι : Type} [Fintype ι] {M : ℝ}

namespace Lines
open QuantumLearning.Control.Probe (Op)
open QuantumLearning.Control.Volterra
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {G r a b : ℝ} {I : Type} [Fintype I] {u : I → ℤ}

open Info ProductTest
variable {N k batches : ℕ} {p q δ ε : ℝ} {O : Type}

variable {d : Option BinaryDevice} {B : BinaryDevice}
  {f : I → O → ℝ} {K : Line → I → ℝ}

open Bands Spectrum Wick



open Wick.Readout
variable (T : Tuning M G) (i : ι) {z z' : Line}

open scoped Classical in
/-- `multiplier` is given by `32/T.amp^2`. -/
def multiplier := 32/T.amp^2

open scoped Classical in
theorem multiplier_pos : 0 < multiplier T :=
  div_pos (by norm_num) (pow_pos T.positive _)

open scoped Classical in
theorem scale_gap (he : 0 < ε) (h : multiplier T * ε ≤ a) : 2*ε < T.amp^2*a/8 := by
  have h₁ := mul_le_mul_of_nonneg_left h (sq_nonneg T.amp)
  rw [← mul_assoc,multiplier,mul_div_cancel₀ _ (pow_ne_zero _ T.positive.ne')] at h₁
  linarith

open scoped Classical in
theorem separation (h : admissible M s z) (h' : admissible M s z')
    (hn : 0 < z'.1) (hn' : 0 ≤ z.1)
    (he : 0 < ε) (hp : multiplier T * ε ≤ z'.2 - if z.1 = z'.1 then z.2 else 0) :
    2*ε < eventDistance G (spike i h) (spike i h') := by
  have hh := (resonance T i z'.1).event_le (spike i h) (spike i h')
  rw [resonant_law T i h hn hn',resonant_law T i h' hn hn.le,ite_eq_left rfl,
    abs_sub_comm] at hh
  refine lt_of_lt_of_le ?_ ((le_abs_self _).trans hh)
  split_ifs at hp ⊢
  · have hq : z.2 ≤ z'.2 := sub_nonneg.mp
      ((mul_pos (multiplier_pos T) he).le.trans hp)
    exact (scale_gap T he hp).trans_le (responsive T h.1 hq h'.mass)
  have hv := responsive T le_rfl h'.1 h'.mass
  rw [response_zero] at hv
  exact (scale_gap T he hp).trans_le hv

open scoped Classical in
theorem separation_same (h : admissible M s (n, a)) (h' : admissible M s (n, b))
    (hn : 0 < n) (he : 0 < ε) (hp : multiplier T * ε ≤ b - a) :
    2*ε < eventDistance G (spike i h) (spike i h') :=
  separation T i h h' hn hn.le he (by simpa using hp)

open scoped Classical in
theorem separation_distinct (h : admissible M s z) (h' : admissible M s z')
    (hn : 0 < z'.1) (hn' : 0 ≤ z.1) (hne : z.1 ≠ z'.1)
    (he : 0 < ε) (hp : multiplier T * ε ≤ z'.2) :
    2*ε < eventDistance G (spike i h) (spike i h') :=
  separation T i h h' hn hn' he (by simpa [hne] using hp)


end Lines
end QuantumLearning.Stationary
end

end Papers.quantum_learning_and_measurement
