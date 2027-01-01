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

public import Papers.quantum_learning_and_measurement.StopBridgeEnvelopeMean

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


theorem centered (f : ℂ → ℂ) :
    logMean f 0 = (2*π)⁻¹ * ∫ t, log ‖f (circle t)‖ ∂angles := by
  rw [← circle_average (fun z => log ‖f z‖)]
  apply circleAverage_congr_sphere
  intro z hz
  simp only [mem_sphere,dist_zero_right,abs_one] at hz
  simp [poissonKernel_def,hz]

theorem row_nonzero {G : Mat D → ℂ} (hg : WordForm G n) (E : Mat D) (hn : G 1 ≠ 0) :
    G (reversed E 0) ≠ 0 := by
  rw [leading hg]
  exact mul_ne_zero (by norm_num) hn

theorem row_bound {G : Mat D → ℂ} (hg : WordForm G n) (E : Mat D) (hn : G 1 ≠ 0) :
    (2*π)*log ‖G 1‖ - (∫ t, log ‖G (reversed E (circle t))‖ ∂angles) ≤
      (2*π)*log 3*n := by
  have hs : inside (fun z => G (reversed E z)) :=
    fun z _ => (hg.analytic _ (reversed_entries E)).analyticAt z
  have h := jensen hs (show (0:ℂ) ∈ ball 0 1 by simp) (row_nonzero hg E hn)
  rw [centered,leading hg,norm_mul,norm_pow,norm_inv,Complex.norm_ofNat,
    log_mul (by positivity) (norm_ne_zero_iff.mpr hn),log_pow,log_inv,
    ← div_eq_inv_mul,le_div_iff₀ (by positivity)] at h
  linarith only [h]

theorem mean {k : ℝ} (hf : Expansion F N) (ha : Law (squareLaw (F 1)))
    (hl : ∀ z, ‖z‖ = 1 → Envelope.Lower (F 1) (fun y z => F (reversed E z) y) k z) :
    k ≤ log 9 * calls (F 1) N := by
  rw [show (9:ℝ)=3^2 by norm_num,log_pow,Nat.cast_ofNat]
  refine Envelope.mean (G:=fun y z => F (reversed E z) y) ha
    (fun y z _ => ((hf y).analytic _ (reversed_entries E)).analyticAt z)
    (show (0:ℂ) ∈ closedBall 0 1 by simp) (fun y => row_nonzero (hf y) E)
    (le_refl 0) (le_refl (2*π)) (by positivity) (fun t _ => hl _ (circle_norm t)) ?_
  intro y hy
  rw [sub_zero]
  exact row_bound (hf y) E hy

end Noise
end Phase.Certification.Integrated
end

end Papers.quantum_learning_and_measurement
