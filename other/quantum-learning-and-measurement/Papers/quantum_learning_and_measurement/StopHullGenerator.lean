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

public import Papers.quantum_learning_and_measurement.StopHullChoi
public import Mathlib.Tactic.Module

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Centering the Hermitian generator

Subtracting a scalar from a generator adds only the derivative of a
global phase. Its Choi tangent is unchanged. The product of the two
commuting spectral slacks bounds the centered velocity by half the
spectral width, squared.
-/

open Matrix Phase Phase.UnitaryMemory
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate

noncomputable section
namespace QuantumLearning.StopHull.Unitary

variable {d : Type} [Fintype d] [DecidableEq d] {V W G : Mat d} {a b : ℝ}

/-- `generator` is given by `Complex.I • (Vᴴ * W)`. -/
def generator (V W : Mat d) := Complex.I • (Vᴴ * W)

/-- `velocity` is given by `(-Complex.I) • (V * G)`. -/
def velocity (V G : Mat d) := (-Complex.I) • (V * G)

/-- `centered` is given by `G - ((a + b)/2) • (1 : Mat d)`. -/
def centered (G : Mat d) (a b : ℝ) := G - ((a + b)/2) • (1 : Mat d)

theorem recover (hu : Vᴴ * V = 1) (W : Mat d) : velocity V (generator V W) = W := by
  have hh : V * Vᴴ = 1 := mul_eq_one_comm.mp hu
  rw [velocity,generator,Matrix.mul_smul,← Matrix.mul_assoc,hh,Matrix.one_mul,smul_smul,
    neg_mul,Complex.I_mul_I,neg_neg,one_smul]

theorem phase_invariant (V W : Mat d) (r : ℝ) :
    tangent V (W + ((r : ℂ) * Complex.I) • V) = tangent V W := by
  simp only [tangent,columns_mul]
  ext i j
  simp [Matrix.smul_apply,choiKet,vecMulVec]
  ring

theorem centered_tangent (hu : Vᴴ * V = 1) (W : Mat d) (a b : ℝ) :
    tangent V (velocity V (centered (generator V W) a b)) = tangent V W := by
  let r := (a + b)/2
  have he : velocity V (centered (generator V W) a b) =
      W + ((r : ℂ) * Complex.I) • V := by
    rw [velocity,centered,Matrix.mul_sub,Matrix.mul_smul,Matrix.mul_one,smul_sub,
      ← velocity, recover hu W,← Complex.coe_smul,smul_smul]
    dsimp [r]
    rw [neg_mul,neg_smul,sub_neg_eq_add,mul_comm]
  rw [he,phase_invariant]

theorem centered_square (hg : G.IsHermitian) (ha : a • (1 : Mat d) ≤ G)
    (hb : G ≤ b • (1 : Mat d)) :
    (((b-a)^2/4) • (1 : Mat d) -
      (centered G a b)ᴴ * centered G a b).PosSemidef := by
  let R := ((b-a)/2) • (1 : Mat d)
  let C := centered G a b
  have hc : C.IsHermitian := hg.sub (isHermitian_one.smul (star_trivial _))
  have hl : 0 ≤ R + C := by
    rw [show R + C = G - a • (1 : Mat d) by dsimp [R,C,centered]; module]
    exact sub_nonneg.mpr ha
  have hr : 0 ≤ R - C := by
    rw [show R - C = b • (1 : Mat d) - G by dsimp [R,C,centered]; module]
    exact sub_nonneg.mpr hb
  have hrc : Commute R C := (Commute.one_left C).smul_left _
  have hcomm : Commute (R+C) (R-C) :=
    ((Commute.refl R).sub_right hrc).add_left (hrc.symm.sub_right (Commute.refl C))
  have hs : R * R = ((b-a)^2/4) • (1 : Mat d) := by
    dsimp [R]
    rw [Matrix.smul_mul, Matrix.one_mul, smul_smul]
    congr 1
    ring
  change (_ - Cᴴ * C).PosSemidef
  rw [hc.eq,← hs,hrc.mul_self_sub_mul_self_eq]
  exact Matrix.nonneg_iff_posSemidef.mp (hcomm.mul_nonneg hl hr)

theorem velocity_square (hu : Vᴴ * V = 1) (G : Mat d) :
    (velocity V G)ᴴ * velocity V G = Gᴴ * G := by
  rw [velocity,conjTranspose_smul,conjTranspose_mul,Matrix.smul_mul,Matrix.mul_smul,
    smul_smul,Complex.star_def,map_neg,Complex.conj_I,neg_neg,mul_neg,Complex.I_mul_I,
    neg_neg,one_smul,Matrix.mul_assoc,← Matrix.mul_assoc Vᴴ,hu,Matrix.one_mul]

theorem generator_lift (hu : Vᴴ * V = 1) (hg : (generator V W).IsHermitian) (hab : a ≤ b)
    (ha : a • (1 : Mat d) ≤ generator V W) (hb : generator V W ≤ b • (1 : Mat d)) :
    Nonempty (Tester.Lift (outputKernel d) (matrix V) (tangent V W) (b-a)) := by
  rw [← centered_tangent hu W a b]
  apply lift_exists hu (sub_nonneg.mpr hab)
  rw [velocity_square hu]
  exact centered_square hg ha hb


end QuantumLearning.StopHull.Unitary
end

end Papers.quantum_learning_and_measurement
