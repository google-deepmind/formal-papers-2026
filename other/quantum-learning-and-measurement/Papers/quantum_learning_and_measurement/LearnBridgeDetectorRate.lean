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

public import Papers.quantum_learning_and_measurement.LearnBridgeNoisySearch

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Uniform necessary price for any positive finite number of batches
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

open scoped Classical in
/-- `fixedBonus` is given by `if s = 1 ∧ j = 1 then Real.log L else 0`. -/
def fixedBonus (s L : ℝ) (j : ℕ) := if s = 1 ∧ j = 1 then Real.log L else 0

open scoped Classical in
/-- `darkPrice` is given by `(1 + fixedBonus s (extent s ε) j) / ε^2 + extent s ε / ε * (1 +
overhead ρ ε (extent s ε) j)`. -/
def darkPrice (s ε ρ : ℝ) (j : ℕ) :=
  (1 + fixedBonus s (extent s ε) j) / ε^2 +
    extent s ε / ε * (1 + overhead ρ ε (extent s ε) j)

open scoped Classical in
theorem darkPrice_zero (s ε : ℝ) (j : ℕ) :
    darkPrice s ε 0 j =
      (1+fixedBonus s (extent s ε) j) / ε^2 + extent s ε / ε := by
  simp [darkPrice,overhead_zero]

open scoped Classical in
/-- `fixedCost` is given by `(1 + Real.log (ratio T s)) * knownCost T s p`. -/
def fixedCost (T : Tuning M G) (s p : ℝ) :=
  (1 + Real.log (ratio T s)) * knownCost T s p

open scoped Classical in
theorem fixedCost_nonneg (T : Tuning M G) (hm : 0 < M) (s p : ℝ) :
    0 ≤ fixedCost T s p :=
  mul_nonneg (add_nonneg zero_le_one (Real.log_nonneg (ratio_one _ _)))
    (knownCost_nonneg T hm _ _)

open scoped Classical in
/-- `overall` is given by `basic T s p + fixedCost T s p + extraCost T s p`. -/
def overall (T : Tuning M G) (s p : ℝ) :=
  basic T s p + fixedCost T s p + extraCost T s p

open scoped Classical in
theorem overall_nonneg (T : Tuning M G) (hm : 0 < M) (s p : ℝ) :
    0 ≤ overall T s p :=
  add_nonneg (add_nonneg (basic_nonneg T hm _ _) (fixedCost_nonneg T hm _ _))
    (extraCost_nonneg _ _ _)

open scoped Classical in
theorem fixed (h : Packing T s ε J)
    (hf : Restricted i M s G d ε p batches N) (hp : 1 / 2 < p) :
    fixedBonus s (extent s ε) batches / ε^2 ≤ fixedCost T s p * (N * access d) := by
  unfold fixedBonus
  split
  · rename_i ht
    exact harmonic_cost h hf hp ht.1 ht.2.le
  rw [zero_div]
  exact mul_nonneg (fixedCost_nonneg T h.mass _ _)
    (mul_nonneg (Nat.cast_nonneg _) (access_pos _).le)

open scoped Classical in
theorem detector_budget (h : Packing T s ε J)
    (hf : Restricted i M s G (some B) ε p (batches + 1) N) (hp : 1 / 2 < p) :
    darkPrice s ε B.ρ (batches+1) ≤ overall T s p * (B.κ * N) := by
  have h₁ := estimation h hf hp
  have h₂ := fixed h hf hp
  have h₃ := scan h hf hp
  have h₄ := extra h hf hp
  rw [access] at h₁ h₂ h₃
  rw [darkPrice,add_div,mul_add,mul_one]
  unfold overall basic
  linarith only [h₁,h₂,h₃,h₄]

open scoped Classical in
theorem dark_lower (hm : 0 < M) (hg : 0 < G) (hs : 0 < s) (hp : 1 / 2 < p) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ ε in 𝓝[>] (0:ℝ),
      ∀ (B : BinaryDevice) (j N : ℕ) (ι : Type) [Fintype ι] (i : ι),
        Restricted i M s G (some B) ε p (j+1) N →
          darkPrice s ε B.ρ (j+1) ≤ C * (B.κ * N) := by
  let T := Tuning.fixed M hg
  refine ⟨overall T s p + 1,add_pos_of_nonneg_of_pos
    (overall_nonneg T hm _ _) zero_lt_one,?_⟩
  filter_upwards [packing_exists T hm hs] with ε h
  obtain ⟨J,hJ⟩ := h
  intro B j N ι _ i hf
  exact (detector_budget hJ hf hp).trans (mul_le_mul_of_nonneg_right
    (le_add_of_nonneg_right zero_le_one) (mul_nonneg B.contrast.le (Nat.cast_nonneg _)))


end Visible
end Lines
end QuantumLearning.Stationary
end

end Papers.quantum_learning_and_measurement
