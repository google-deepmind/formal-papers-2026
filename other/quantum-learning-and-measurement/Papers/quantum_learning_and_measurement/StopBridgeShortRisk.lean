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

public import Papers.quantum_learning_and_measurement.StopBridgeShortPrice

@[expose] public section

namespace Papers.quantum_learning_and_measurement
open Filter Metric MeasureTheory Real
open scoped Topology ComplexConjugate ENNReal
noncomputable section
namespace Phase.Certification.Integrated

variable {f g : ℂ → ℂ} {w z : ℂ} {r t a b : ℝ} {m n : ℕ}

open Finset
variable {X Y I D : Type} [Fintype X] [Fintype Y] [Fintype I] [Fintype D]
  {h : ℕ} {a₀ : Y → ℂ} {b₀ : X → Y → ℂ → ℂ} {N : Y → ℕ}

open Matrix UnitaryMemory QuantumLearning.CombFactor
open scoped Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator Kronecker InnerProductSpace
variable [DecidableEq D] {H : Y → Mat (Slots n D)} {A : X → D → ℕ}

variable {L : Mat D → ℝ≥0∞} {k c ε η ρ : ℝ}

variable {B : Bool → Mat (Slots n D)} {P Q : Bool → ℝ}

namespace Short
variable {K : Bool → Matrix I (Slots n D) ℂ}

theorem scale_nonneg (d n : ℕ) (he : 0 < ε) : 0 ≤ scale d n ε := by
  unfold scale linear quadratic
  positivity

theorem risk_lower (hc : confidence B ε η) (ht : JointTester B)
    (hn : law B 1 true = 1) (ho : ordinary D ε) :
    exp (-(24 * π * scale (Fintype.card D) n ε)) ≤ η := by
  by_contra! h
  have he := scale_nonneg (Fintype.card D) n ho.2.1
  have hp : 0 ≤ 24 * π * scale (Fintype.card D) n ε := by positivity
  obtain ⟨x,hx,hx'⟩ := exists_between (max_lt h (exp_pos _))
  have hx0 : 0 < x := (le_max_right η 0).trans_lt hx
  have hx1 := hx'.le.trans (exp_le_one_iff.mpr (neg_nonpos.mpr hp))
  have hc' : confidence B ε x := fun V hv => (hc V hv).trans
    ((le_max_left η 0).trans hx.le)
  have hh := joint_exponent hc' ht hn ho hx0 hx1
  have he' := log_lt_log hx0 hx'
  rw [log_exp] at he'
  rw [one_div,log_inv] at hh
  linarith

/-- `misses` is given by `{η : ℝ | ∃ B : Bool → Mat (Slots n D), JointTester B ∧ law B 1 true = 1
∧ confidence B ε η}`. -/
def misses (D : Type) [Fintype D] [DecidableEq D] (n : ℕ) (ε : ℝ) :=
  {η : ℝ | ∃ B : Bool → Mat (Slots n D), JointTester B ∧ law B 1 true = 1 ∧ confidence B ε η}

/-- `risk` is given by `sInf (misses D n ε)`. -/
def risk (D : Type) [Fintype D] [DecidableEq D] (n : ℕ) (ε : ℝ) :=
  sInf (misses D n ε)

theorem one_possible [Nonempty D] (n : ℕ) (ε : ℝ) : 1 ∈ misses D n ε := by
  have ht := Uniform.joint D n
  refine ⟨_,ht,(Uniform.perfect D n).1,fun V hv => ?_⟩
  have hh := normalized ht V hv.1
  rw [Fintype.sum_bool] at hh
  linarith only [hh,law_nonneg ht V false]

theorem risk_sandwich (ho : ordinary D ε) (n : ℕ) :
    exp (-(24 * π * scale (Fintype.card D) n ε)) ≤ risk D n ε ∧ risk D n ε ≤ 1 := by
  have hd : 0 < Fintype.card D := by have := ho.1;omega
  let _ : Nonempty D := Fintype.card_pos_iff.mp hd
  have hl : ∀ η ∈ misses D n ε, exp (-(24 * π * scale (Fintype.card D) n ε)) ≤ η := by
    rintro η ⟨B,ht,hn,hc⟩
    exact risk_lower hc ht hn ho
  exact ⟨le_csInf ⟨_,one_possible n ε⟩ hl,
    csInf_le ⟨_,fun _ h => hl _ h⟩ (one_possible n ε)⟩

theorem each_budget (ho : ordinary D ε) (n : ℕ) :
    -log (risk D n ε) ≤ 24 * π * scale (Fintype.card D) n ε := by
  have hh := log_le_log (exp_pos _) (risk_sandwich ho n).1
  rw [log_exp] at hh
  linarith

end Short
end Phase.Certification.Integrated
end

end Papers.quantum_learning_and_measurement
