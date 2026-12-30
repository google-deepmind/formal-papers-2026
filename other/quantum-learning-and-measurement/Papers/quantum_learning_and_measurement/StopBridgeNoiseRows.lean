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

public import Papers.quantum_learning_and_measurement.StopBridgeWordForm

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

omit [Fintype D] in
theorem reversed_entries (E : Mat D) (i j : D) :
    Differentiable ℂ (fun z => reversed E z i j) := by
  simp only [reversed,Matrix.smul_apply,Matrix.add_apply,smul_eq_mul]
  fun_prop

theorem leading {G : Mat D → ℂ} (hg : WordForm G n) (E : Mat D) :
    G (reversed E 0) = (3:ℂ)⁻¹ ^ n * G 1 := by
  rw [reversed_zero,hg.scale]

theorem leading_norm {G : Mat D → ℂ} (hg : WordForm G n) (E : Mat D) :
    ‖G (reversed E 0)‖^2 = (9:ℝ)⁻¹ ^ n * ‖G 1‖^2 := by
  rw [leading hg,norm_mul,norm_pow,norm_inv,Complex.norm_ofNat,mul_pow,
    pow_right_comm ((3:ℝ)⁻¹),inv_pow,show (3:ℝ)^2=9 by norm_num]

open Average

theorem vector_mean (g : I → ℂ → ℂ) (hg : ∀ i, Differentiable ℂ (g i)) :
    ENNReal.ofReal (∑ i, ‖g i 0‖^2) ≤ mean 0 (fun z => ENNReal.ofReal (∑ i, ‖g i z‖^2)) := by
  have hs (i : I) : inside (g i) := fun z _ => (hg i).analyticAt z
  have hw : (0:ℂ) ∈ ball 0 1 := by simp
  have hm (i : I) : Measurable fun t => ENNReal.ofReal (kernel 0 t) *
      ENNReal.ofReal (‖g i (circle t)‖^2) :=
    (kernel_continuous hw).measurable.ennreal_ofReal.mul
      ((((hg i).continuous.comp circle_continuous).norm.pow 2).measurable.ennreal_ofReal)
  simp only [ENNReal.ofReal_sum_of_nonneg (fun _ _ => sq_nonneg _),mean,Finset.mul_sum]
  rw [lintegral_finsetSum _ (fun i _ => hm i)]
  exact sum_le_sum fun i _ => circle_majorant (hs i) hw

theorem vector_bound (g : I → ℂ → ℂ) (hg : ∀ i, Differentiable ℂ (g i)) (hp : 0 ≤ η)
    (hb : ∀ z, ‖z‖ = 1 → ∑ i, ‖g i z‖ ^ 2 ≤ η) :
    ∑ i, ‖g i 0‖^2 ≤ η := by
  apply (ENNReal.ofReal_le_ofReal_iff hp).mp
  refine (vector_mean g hg).trans ?_
  refine le_trans (lintegral_mono fun t => mul_le_mul' le_rfl
    (ENNReal.ofReal_le_ofReal (hb _ (circle_norm t)))) ?_
  rw [lintegral_mul_const' _ _ ENNReal.ofReal_ne_top,kernel_mass (by simp),one_mul]

end Noise
end Phase.Certification.Integrated
end

end Papers.quantum_learning_and_measurement
