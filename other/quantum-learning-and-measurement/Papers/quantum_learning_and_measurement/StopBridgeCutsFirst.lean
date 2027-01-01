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

public import Papers.quantum_learning_and_measurement.StopBridgeCutsColumns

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


namespace Cuts

variable {B C E : Type} [Fintype B] [Fintype C] [Fintype E]
  [DecidableEq B] [DecidableEq C] [DecidableEq E]
  {q : X → ℝ} {v : X → Col D} {u : Col D} {W : Matrix (D × E) B ℂ}
  {c S R k ε η : ℝ}

omit [Fintype B] in
theorem compression_mean [Nonempty D] (h : TwoDesign q v) (hw : Wᴴ * W = 1) :
    ∑ x, (q x:ℂ) • compression W (v x) = (dim D:ℂ)⁻¹ • (1:Mat B) := by
  have he := congrArg (fun A => Wᴴ * A * W) (projection_mean (E:=E) h)
  simpa only [Matrix.mul_sum,Matrix.sum_mul,Matrix.mul_smul,Matrix.smul_mul,
    Matrix.mul_one,hw,compression] using he

theorem compression_twirl (h : TwoDesign q v) (hw : Wᴴ * W = 1) :
    ∑ x, (q x:ℂ) • (compression W (v x) * compression W (v x)) =
      (den D:ℂ)⁻¹ • ((1:Mat B) + Wᴴ * ((1:Mat D) ⊗ₖ traceOut (W * Wᴴ)) * W) := by
  have hp (x : X) : compression W (v x) * compression W (v x) =
      Wᴴ * (projection E (v x) * (W*Wᴴ) * projection E (v x)) * W := by
    simp only [compression,Matrix.mul_assoc]
  have he := congrArg (fun A => Wᴴ * A * W) (projection_twirl h (W*Wᴴ))
  simp only [Matrix.mul_sum,Matrix.sum_mul,Matrix.mul_smul,Matrix.smul_mul,
    Matrix.mul_add,Matrix.add_mul] at he
  rw [← Matrix.mul_assoc Wᴴ W,hw,Matrix.one_mul,hw] at he
  simp only [hp]
  exact he

omit [DecidableEq D] [DecidableEq B] [DecidableEq E] [Fintype B] in
theorem sandwich_mono {A H : Mat (D × E)} (h : A ≤ H) (W : Matrix (D × E) B ℂ) :
    Wᴴ * A * W ≤ Wᴴ * H * W := by
  rw [Matrix.le_iff,← Matrix.sub_mul,← Matrix.mul_sub]
  exact (Matrix.le_iff.mp h).conjTranspose_mul_mul_same W

theorem compression_dim (h : TwoDesign q v) (hw : Wᴴ * W = 1) :
    ∑ x, (q x:ℂ) • (compression W (v x) * compression W (v x)) ≤
      (((dim B + 1)/den D:ℝ):ℂ) • (1:Mat B) := by
  have hh := sandwich_mono (partial_extended hw) W
  rw [Matrix.mul_smul,Matrix.mul_one,Matrix.smul_mul,hw] at hh
  have hn : 0 ≤ (den D:ℂ)⁻¹ := by unfold den dim; positivity
  rw [compression_twirl h hw,Complex.ofReal_div,div_eq_inv_mul,← smul_smul,
    Complex.ofReal_add,Complex.ofReal_one,add_comm (dim B:ℂ),add_smul,one_smul,Matrix.le_iff,
    ← smul_sub,add_sub_add_left_eq_sub]
  exact (Matrix.le_iff.mp hh).smul hn

end Cuts
end Phase.Certification.Integrated
end

end Papers.quantum_learning_and_measurement
