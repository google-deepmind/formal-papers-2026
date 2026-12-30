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

public import Papers.quantum_learning_and_measurement.StopBridgeNoisePrice

@[expose] public section

namespace Papers.quantum_learning_and_measurement
open Filter Metric MeasureTheory Real
open scoped Topology ComplexConjugate ENNReal
noncomputable section
namespace Phase.Certification.Integrated

variable {f g : ℂ → ℂ} {w z : ℂ} {r t a b : ℝ} {m n : ℕ}

open Finset
variable {X Y I D : Type} [Fintype X] [Fintype Y] [Fintype I] [Fintype D]
  {a₀ : Y → ℂ} {b₀ : X → Y → ℂ → ℂ} {N : Y → ℕ}

open Matrix UnitaryMemory QuantumLearning.CombFactor
open scoped Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator Kronecker InnerProductSpace
variable [DecidableEq D] {H : Y → Mat (Slots n D)} {A : X → D → ℕ}

open Transcript
variable {F : Mat D → Y → ℂ} {T : Y → ℝ} {ε η p q : ℝ}

namespace Noise
variable {B : Bool → Mat (Slots n D)} {C : Mat (D × D)} {E : Mat D}

/-- `misses` is given by `{η : ℝ | ∃ B : Bool → Mat (Slots n D), JointTester B ∧ law B 1 true = 1
∧ ChannelConfidence B ε η}`. -/
def misses (D : Type) [Fintype D] [DecidableEq D] (n : ℕ) (ε : ℝ) :=
  {η : ℝ | ∃ B : Bool → Mat (Slots n D), JointTester B ∧ law B 1 true = 1 ∧
    ChannelConfidence B ε η}

/-- `risk` is given by `sInf (misses D n ε)`. -/
def risk (D : Type) [Fintype D] [DecidableEq D] (n : ℕ) (ε : ℝ) :=
  sInf (misses D n ε)

theorem normalized_channel (ht : JointTester B) (hC : Channel C) :
    rp (B true) (copies n C) + rp (B false) (copies n C) = 1 := by
  have he : ((∑ i, B i) * copies n C).trace = 1 := ht.normalized _ fun _ => hC
  rw [Fintype.sum_bool,Matrix.add_mul,trace_add] at he
  simpa only [rp,Complex.add_re,Complex.one_re] using congrArg Complex.re he

theorem one_possible [Nonempty D] (n : ℕ) (ε : ℝ) : 1 ∈ misses D n ε := by
  have ht := Uniform.joint D n
  refine ⟨_,ht,(Uniform.perfect D n).1,fun C hC _ => ?_⟩
  have h := rp_nonneg (ht.positive false) (copies_psd n hC.1)
  linarith only [h,normalized_channel ht hC]

theorem risk_sandwich (n : ℕ) (hw : Available D)
    (hd : 2 ≤ Fintype.card D) (he : 0 < ε) (he' : ε ≤ 1) :
    exp (-(24 * π * Short.scale (Fintype.card D) n ε)) ≤ risk D n ε ∧ risk D n ε ≤ 1 := by
  let _ : Nonempty D := Fintype.card_pos_iff.mp (by omega)
  have hl : ∀ η ∈ misses D n ε, exp (-(24 * π * Short.scale (Fintype.card D) n ε)) ≤ η := by
    rintro η ⟨B,ht,hn,hc⟩
    exact hc.miss ht hw hd he he' hn
  exact ⟨le_csInf ⟨_,one_possible n ε⟩ hl,
    csInf_le ⟨_,fun _ h => hl _ h⟩ (one_possible n ε)⟩

theorem each_budget (n : ℕ) (hw : Available D)
    (hd : 2 ≤ Fintype.card D) (he : 0 < ε) (he' : ε ≤ 1) :
    -log (risk D n ε) ≤ 24 * π * Short.scale (Fintype.card D) n ε := by
  have hh := log_le_log (exp_pos _) (risk_sandwich n hw hd he he').1
  rw [log_exp] at hh
  linarith

end Noise
end Phase.Certification.Integrated
end

end Papers.quantum_learning_and_measurement
