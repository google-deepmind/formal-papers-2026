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

public import Papers.quantum_learning_and_measurement.StopBridgeCyclicBasis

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

open Matrix UnitaryMemory
open scoped Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator Kronecker InnerProductSpace
variable [DecidableEq D] {H : Y → Mat (Slots n D)} {A : X → D → ℕ}

open QuantumLearning.Block.Lower (traceNorm)
open QuantumLearning.Reset.Testing (Diamond.pure_norm)
namespace Probe
variable {x y : D → ℂ} {δ : ℝ}

/-- `corner` is given by `(2*(1-c))⁻¹`. -/
def corner (c : ℝ) := (2*(1-c))⁻¹
/-- `middle` is given by `-2*c*corner c`. -/
def middle (c : ℝ) := -2*c*corner c

theorem corners (h : a ≤ 0) :
    0 ≤ corner a ∧ 0 ≤ middle a ∧ middle a + corner a + corner a = 1 := by
  have hh : 0 < 1-a := by linarith
  have hc : 0 ≤ corner a := by unfold corner;positivity
  refine ⟨hc,mul_nonneg (by nlinarith) hc,?_⟩
  rw [middle,show -2*a*corner a + corner a + corner a = 2*(1-a)*corner a by ring,
    corner,mul_inv_cancel₀ (by positivity)]

theorem triangle (hz : ‖z‖ = 1) :
    (middle z.re : ℂ) * z + (corner z.re : ℂ) * z^2 + (corner z.re : ℂ) * 1 = 0 := by
  have h := Complex.mul_conj' z
  rw [hz,Complex.ofReal_one,one_pow] at h
  have hu := Complex.add_conj z
  push_cast at hu
  rw [middle]
  push_cast
  linear_combination (corner z.re : ℂ) * z * hu - (corner z.re : ℂ) * h

/-- `triangleLaw` is given by `mass (middle a) i u + mass (corner a) j u + mass (corner a) k u`.
-/
def triangleLaw (a : ℝ) (i j k u : D) :=
  mass (middle a) i u + mass (corner a) j u + mass (corner a) k u

theorem triangle_distribution (h : a ≤ 0) (i j k : D) :
    Distribution (triangleLaw a i j k) := by
  obtain ⟨hc,hm,he⟩ := corners h
  refine ⟨fun _ => add_nonneg (add_nonneg (mass_nonneg hm _ _) (mass_nonneg hc _ _))
    (mass_nonneg hc _ _),?_⟩
  simp only [triangleLaw,sum_add_distrib,mass_sum,he]

theorem cyclic_diamond (hd : 3 ≤ Fintype.card D) {σ : Equiv.Perm D}
    (hσ : ∀ i, σ i ≠ i) (i : D) (hz : ‖z‖ = 1) (hs : z.re ≤ 0) :
    1 ≤ echoHalfDiamond (choiOp (gate (cycle σ i) z)) (choiOp 1) := by
  obtain ⟨k,hi,hj⟩ := outside_pair hd i (σ i)
  apply bound (triangle_distribution hs i (σ i) k) (fun u => z ^ cycle σ i u)
    (fun _ => by simp [norm_pow,hz])
  simp only [triangleLaw,Complex.ofReal_add,add_mul,sum_add_distrib,mass_integral]
  simp only [cycle,shift,ite_true,ite_eq_right (hσ i),ite_eq_right (Ne.symm (hσ i)),
    ite_eq_right hi,ite_eq_right hj,mul_zero,zero_add,add_zero,mul_one,pow_one,pow_zero,
    show (middle z.re : ℂ) * z + (corner z.re : ℂ) * z^2 + (corner z.re : ℂ) = 0 by
      simpa only [mul_one] using triangle hz,norm_zero,zero_pow (by norm_num : 2 ≠ 0),
    sub_zero,one_pow]

end Probe
end Phase.Certification.Integrated
end

end Papers.quantum_learning_and_measurement
