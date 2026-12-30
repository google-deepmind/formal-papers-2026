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

public import Papers.quantum_learning_and_measurement.LearnBridgeOperationalLower

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# The two Gaussian lower rates and the extra harmonic cost with one batch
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
variable {i : ι} {z z' : Line}
variable {J : ℕ} {T : Tuning M G} {c : ℝ}

namespace Visible
open Packing

variable (h : Packing T s ε J) (hf : Restricted i M s G d ε p batches N) (hp : 1 / 2 < p)
include h hf hp

open scoped Classical in
theorem known : low M s ≤ shiftFactor T p * (N * access d) * ε^2 := by
  have h₁ := low_pos h.mass s
  have h₂ := mul_pos (multiplier_pos T) h.accuracy
  refine hf.known T hp zero_lt_one h₁ ⟨h₁.le,?_⟩ ⟨(add_pos h₁ h₂).le,?_⟩ h.accuracy
  · exact (low_exact M s).trans_le (half_le_self h.mass.le)
  change (low M s + multiplier T * ε) * profile s (freq 1) ≤ M
  rw [add_mul,low_exact]
  linarith [h.first]

open scoped Classical in
theorem estimation : 1/ε^2 ≤ knownCost T s p * (N * access d) := by
  have h₁ := h.accuracy
  have h₂ := low_pos h.mass s
  have hh := known h hf hp
  unfold knownCost
  field_simp
  linarith

open scoped Classical in
theorem scan : extent s ε / ε ≤ searchCost T s p * (N * access d) := by
  have hh := hf.weak T hp.le h.mass.le (grid_located J) h.lines h.accuracy le_rfl h.unit
  rw [Fintype.card_fin] at hh
  have hδ : 0 < 2*p-1 := by linarith
  have h₁ := h.accuracy
  have h₂ := spacing_pos T s
  unfold searchCost
  field_simp
  linarith only [mul_le_mul_of_nonneg_right h.size (sq_nonneg (2*p-1)),
    mul_le_mul_of_nonneg_left hh h₂.le]

open scoped Classical in
theorem price_le : Bands.price s ε ≤ basic T s p * (N * access d) := by
  have hn := mul_nonneg (Nat.cast_nonneg N) (access_pos d).le
  rw [Bands.price,show ε^(-(1+1/s)) = extent s ε / ε by
    rw [extent,← Real.rpow_sub_one h.accuracy.ne']; ring_nf]
  unfold basic
  rw [add_mul]
  exact max_le ((estimation h hf hp).trans (le_add_of_nonneg_right
    (mul_nonneg (searchCost_nonneg _ _ _) hn)))
    ((scan h hf hp).trans (le_add_of_nonneg_left
      (mul_nonneg (knownCost_nonneg T h.mass _ _) hn)))

open scoped Classical in
theorem many (hs : s = 1) (hr : batches ≤ 1) :
    low M 1 * Real.log ((J:ℝ)+1) ≤ shiftFactor T p * (N * access d) * ε^2 := by
  subst s
  refine (baseline_sum h.mass J).trans (hf.many T hp hr (grid_located J)
    (baseline M) (fun j => ?_) (fun j => ?_) h.accuracy)
  · exact ⟨(baseline_pos h.mass j).le,(baseline_budget h.mass j).trans (half_le_self h.mass.le)⟩
  refine ⟨(add_pos (baseline_pos h.mass j) (mul_pos (multiplier_pos T) h.accuracy)).le,?_⟩
  change (baseline M j + multiplier T * ε) * profile 1 (freq (grid j)) ≤ M
  rw [add_mul]
  linarith [baseline_budget h.mass j,h.budget j]

open scoped Classical in
theorem harmonic_cost (hs : s = 1) (hr : batches ≤ 1) :
    Real.log (extent s ε) / ε^2 ≤
      (1 + Real.log (2*spacing T s)) * knownCost T s p * (N * access d) := by
  have he := h.accuracy
  have hl := low_pos h.mass s
  have hh := many h hf hp hs hr
  rw [← show low M s = low M 1 from congrArg (low M) hs] at hh
  have hc : Real.log ((J:ℝ)+1) / ε^2 ≤ knownCost T s p * (N * access d) := by
    unfold knownCost
    field_simp
    linarith
  have hlog := Real.log_nonneg (show 1 ≤ 2*spacing T s by linarith [spacing_one T s])
  have ht := h.log_width.trans (add_le_add (Real.log_le_log (zero_lt_one.trans_le h.card)
    (le_add_of_nonneg_right zero_le_one)) le_rfl)
  refine (div_le_div_of_nonneg_right ht (sq_nonneg _)).trans ?_
  rw [add_div]
  have hw := mul_le_mul_of_nonneg_left (estimation h hf hp) hlog
  rw [← mul_div_assoc,mul_one] at hw
  linarith


end Visible
end Lines
end QuantumLearning.Stationary
end

end Papers.quantum_learning_and_measurement
