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

public import Papers.quantum_learning_and_measurement.LearnBridgeLineGrid

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# A finite packing of moment-bounded lines with half the budget free on every site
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
/-- Fields of `Packing` for A finite packing of moment-bounded lines with half the budget free on
every site: `mass`, `exponent`, `accuracy`, `small`, `unit`, `positive`, `size`, `budget`. -/
structure Packing (T : Tuning M G) (s ε : ℝ) (J : ℕ) : Prop where
  /-- `Packing.mass` has type `0 < M`. -/
  mass : 0 < M
  /-- `Packing.exponent` has type `0 < s`. -/
  exponent : 0 < s
  /-- `Packing.accuracy` has type `0 < ε`. -/
  accuracy : 0 < ε
  /-- `Packing.small` has type `ε ≤ 1`. -/
  small : ε ≤ 1
  /-- `Packing.unit` has type `multiplier T * ε ≤ 1`. -/
  unit : multiplier T * ε ≤ 1
  /-- `Packing.positive` has type `0 < J`. -/
  positive : 0 < J
  /-- `Packing.size` has type `extent s ε ≤ 2 * spacing T s * J`. -/
  size : extent s ε ≤ 2 * spacing T s * J
  /-- `Packing.budget` has type `∀ j : Fin J, multiplier T * ε * profile s (freq (grid j)) ≤
  M/2`. -/
  budget : ∀ j : Fin J, multiplier T * ε * profile s (freq (grid j)) ≤ M/2

open scoped Classical in
theorem packing_exists (T : Tuning M G) (hm : 0 < M) (hs : 0 < s) :
    ∀ᶠ ε in 𝓝[>] (0:ℝ), ∃ J, Packing T s ε J := by
  have hp := multiplier_pos T
  have hq := spacing_pos T s
  filter_upwards [self_mem_nhdsWithin,extent_large hs hq,
    eventually_nhdsWithin_of_eventually_nhds (eventually_le_nhds zero_lt_one),
    eventually_nhdsWithin_of_eventually_nhds
      (eventually_le_nhds (by positivity : 0 < 1/multiplier T)),
    eventually_nhdsWithin_of_eventually_nhds
      (eventually_le_nhds (by positivity : 0 < M/4/multiplier T))] with ε he hx he' hu ha
  have he₀ : 0 < ε := he
  let y := extent s ε / spacing T s
  let J := ⌊y⌋₊
  have hy : 1 ≤ y := (one_le_div hq).mpr hx
  have hj : 0 < J := Nat.floor_pos.mpr hy
  have hj₁ : (1:ℝ) ≤ J := by exact_mod_cast hj
  have hj₂ : (J:ℝ)*spacing T s ≤ extent s ε :=
    (le_div_iff₀ hq).mp (Nat.floor_le (zero_le_one.trans hy))
  refine ⟨J,hm,hs,he₀,he',by simpa [mul_comm] using (le_div_iff₀ hp).mp hu,hj,?_,?_⟩
  · have hy₂ : y ≤ 2*J := by
      have hi : y < J+1 := Nat.lt_floor_add_one y
      linarith
    exact ((div_le_iff₀ hq).mp hy₂).trans_eq (by ring)
  intro j
  unfold profile
  linarith [grid_budget hm hs he₀ hj₂ j,(le_div_iff₀ hp).mp ha]

namespace Packing

variable (h : Packing T s ε J)
include h

open scoped Classical in
theorem nonempty : Nonempty (Fin J) := ⟨⟨0,h.positive⟩⟩

open scoped Classical in
theorem width : 1 ≤ extent s ε := extent_one h.exponent h.accuracy h.small

open scoped Classical in
theorem card : (1:ℝ) ≤ J := by exact_mod_cast h.positive

open scoped Classical in
theorem lines (j : Fin J) : admissible M s (grid j,multiplier T * ε) :=
  ⟨(mul_pos (multiplier_pos T) h.accuracy).le,
    (h.budget j).trans (half_le_self h.mass.le)⟩

open scoped Classical in
theorem first : multiplier T * ε * profile s (freq 1) ≤ M/2 := by
  simpa [grid] using h.budget ⟨0,h.positive⟩

open scoped Classical in
theorem log_width : Real.log (extent s ε) ≤ Real.log (J:ℝ) + Real.log (2*spacing T s) := by
  have h₁ := spacing_pos T s
  have h₂ := h.positive
  refine (Real.log_le_log (zero_lt_one.trans_le h.width) h.size).trans_eq ?_
  rw [Real.log_mul (by positivity) (by positivity),add_comm]


end Packing
end Lines
end QuantumLearning.Stationary
end

end Papers.quantum_learning_and_measurement
