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

public import Papers.quantum_learning_and_measurement.LearnBridgeLineVariance

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Consecutive positive tones and the spectral width available at power proportional to ε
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

open scoped Classical in
/-- `grid` is given by `j.val + 1`. -/
def grid (j : Fin J) : ℤ := j.val + 1

open scoped Classical in
theorem grid_positive (j : Fin J) : 0 < grid j := by unfold grid; omega

open scoped Classical in
theorem grid_le (j : Fin J) : grid j ≤ J := by unfold grid; omega

open scoped Classical in
theorem grid_located (J : ℕ) : Located (grid (J := J)) := by
  refine ⟨fun j l h => Fin.ext ?_,grid_positive⟩
  unfold grid at h
  omega

open scoped Classical in
theorem freq_nonneg (hn : 0 ≤ n) : 0 ≤ freq n := by unfold freq; positivity

open scoped Classical in
theorem extent_one (hs : 0 < s) (he : 0 < ε) (he' : ε ≤ 1) : 1 ≤ extent s ε := by
  rw [extent,Real.rpow_neg he.le,← Real.inv_rpow he.le]
  exact Real.one_le_rpow ((one_le_inv₀ he).mpr he') (by positivity)

open scoped Classical in
theorem extent_power (hs : 0 < s) (he : 0 < ε) : extent s ε ^ s = ε⁻¹ := by
  rw [extent,Real.rpow_neg he.le,← Real.inv_rpow he.le,
    Real.rpow_inv_rpow (by positivity) hs.ne']

open scoped Classical in
theorem extent_large (hs : 0 < s) (hc : 0 < c) :
    ∀ᶠ ε in 𝓝[>] (0:ℝ), c ≤ extent s ε := by
  filter_upwards [self_mem_nhdsWithin,eventually_nhdsWithin_of_eventually_nhds
    (eventually_le_nhds (by positivity : 0 < (c^s)⁻¹))] with ε he h
  have he' : 0 < ε := he
  have hp : 0 < extent s ε := by unfold extent; positivity
  rw [← Real.rpow_le_rpow_iff hc.le hp.le hs,extent_power hs he']
  exact (le_inv_comm₀ (by positivity) he').mpr h

open scoped Classical in
/-- `spacing` is given by `max 1 (2*Real.pi * (4*multiplier T/M)^(s⁻¹))`. -/
def spacing (T : Tuning M G) (s : ℝ) :=
  max 1 (2*Real.pi * (4*multiplier T/M)^(s⁻¹))

open scoped Classical in
theorem spacing_one (T : Tuning M G) (s : ℝ) : 1 ≤ spacing T s := le_max_left _ _

open scoped Classical in
theorem spacing_pos (T : Tuning M G) (s : ℝ) : 0 < spacing T s :=
  zero_lt_one.trans_le (spacing_one _ _)

open scoped Classical in
theorem grid_budget (hm : 0 < M) (hs : 0 < s) (he : 0 < ε)
    (hj : (J : ℝ) * spacing T s ≤ extent s ε) (j : Fin J) :
    multiplier T * ε * |freq (grid j)|^s ≤ M/4 := by
  have hp := multiplier_pos T
  have hn := freq_nonneg (grid_positive j).le
  rw [abs_of_nonneg hn]
  have h₁ : freq (grid j) * (4*multiplier T/M)^(s⁻¹) ≤ extent s ε := by
    unfold freq
    rw [mul_comm (2*Real.pi),mul_assoc]
    exact (mul_le_mul (by exact_mod_cast grid_le j) (le_max_right _ _)
      (by positivity) (by positivity)).trans hj
  have h₂ := Real.rpow_le_rpow (by positivity) h₁ hs.le
  rw [Real.mul_rpow hn (by positivity),Real.rpow_inv_rpow (by positivity) hs.ne',
    extent_power hs he] at h₂
  field_simp at h₂
  linarith


end Lines
end QuantumLearning.Stationary
end

end Papers.quantum_learning_and_measurement
