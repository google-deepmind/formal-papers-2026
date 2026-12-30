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

public import Papers.quantum_learning_and_measurement.StopBridgeWire

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Continuation filter in the physical control basis

The balanced state is the first axis of the filter. The phase tangent
is off diagonal in its eigenbasis. Both the early end and the final
quadrature measurement are trace preserving when their outcomes are
kept together.
-/

open Matrix Phase Phase.Metrology Finset
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate Kronecker

noncomputable section
namespace QuantumLearning.StopBridge

namespace Qubit

/-- `start` is given by `Matrix.of fun _ _ => 2⁻¹`. -/
def start : Mat Bool := Matrix.of fun _ _ => 2⁻¹

/-- `tangent` is given by `Matrix.of fun i j => if i = j then 0 else if i then Complex.I / 2 else
-Complex.I / 2`. -/
def tangent : Mat Bool :=
  Matrix.of fun i j => if i = j then 0 else if i then Complex.I / 2 else -Complex.I / 2

theorem start_herm : startᴴ = start := by
  ext i j
  simp [start]

theorem start_sq : start * start = start := by
  ext i j
  norm_num [start,Matrix.mul_apply,Fintype.sum_bool]

theorem start_pos : start.PosSemidef := by
  simpa only [start_herm,start_sq] using posSemidef_self_mul_conjTranspose start

theorem start_trace : start.trace = 1 := by
  norm_num [start,trace,Fintype.sum_bool]

theorem tangent_herm : tangentᴴ = tangent := by
  ext i j
  cases i <;> cases j <;> simp [tangent]

theorem tangent_trace : tangent.trace = 0 := by simp [tangent,trace]

theorem tangent_sq : tangent * tangent = (4⁻¹ : ℝ) • (1 : Mat Bool) := by
  ext i j
  cases i <;> cases j <;>
    norm_num [tangent,Matrix.mul_apply,Fintype.sum_bool,Complex.real_smul,div_mul_div_comm,
      Complex.I_mul_I,Matrix.one_apply]

theorem coupled : start * tangent + tangent * start = tangent := by
  ext i j
  cases i <;> cases j <;> simp [start,tangent,Matrix.mul_apply] <;> ring

theorem killed : start * tangent * start = 0 := by
  have h := congrArg (· * start) coupled
  rw [Matrix.add_mul,Matrix.mul_assoc tangent,start_sq] at h
  exact add_eq_right.mp h

theorem trace_slope : (tangent * start).trace = 0 := by
  have h := congrArg Matrix.trace coupled
  rw [trace_add,trace_mul_comm start tangent,tangent_trace] at h
  exact (add_self_eq_zero.mp h)

/-- `keep` is given by `1 + (r-1) • start`. -/
def keep (r : ℝ) : Mat Bool := 1 + (r-1) • start

/-- `stop` is given by `s • start`. -/
def stop (s : ℝ) : Mat Bool := s • start

/-- `filter` is given by `K * X * Kᴴ`. -/
def filter (K X : Mat Bool) := K * X * Kᴴ

theorem keep_herm (r : ℝ) : (keep r)ᴴ = keep r := by
  simp only [keep,conjTranspose_add,conjTranspose_one,conjTranspose_smul,
    star_trivial,start_herm]

theorem keep_start (r : ℝ) : filter (keep r) start = (r^2) • start := by
  rw [filter,keep_herm,keep]
  simp only [Matrix.add_mul,Matrix.mul_add,Matrix.smul_mul,Matrix.mul_smul,
    Matrix.one_mul,Matrix.mul_one,start_sq]
  module

theorem keep_tangent (r : ℝ) : filter (keep r) tangent = r • tangent := by
  rw [filter,keep_herm,keep]
  simp only [Matrix.add_mul,Matrix.mul_add,Matrix.smul_mul,Matrix.mul_smul,
    Matrix.one_mul,Matrix.mul_one,killed,smul_zero,add_zero]
  have h := congrArg ((r - 1) • ·) coupled
  rw [smul_add] at h
  calc
    _ = tangent + ((r-1) • (start * tangent) + (r-1) • (tangent * start)) := by module
    _ = _ := by rw [h]; module

theorem stop_start (s : ℝ) : filter (stop s) start = (s^2) • start := by
  rw [filter,stop,conjTranspose_smul,start_herm,star_trivial,Matrix.smul_mul,
    start_sq,Matrix.mul_smul,Matrix.smul_mul,start_sq,smul_smul,pow_two]

theorem stop_tangent (s : ℝ) : filter (stop s) tangent = 0 := by
  rw [filter,stop,conjTranspose_smul,start_herm,star_trivial,Matrix.smul_mul,
    Matrix.mul_smul,Matrix.smul_mul,killed,smul_zero,smul_zero]

theorem filter_complete {r s : ℝ} (h : r ^ 2 + s ^ 2 = 1) :
    (keep r)ᴴ * keep r + (stop s)ᴴ * stop s = 1 := by
  rw [keep_herm,keep,stop,conjTranspose_smul,start_herm,star_trivial]
  simp only [Matrix.add_mul,Matrix.mul_add,Matrix.smul_mul,Matrix.mul_smul,
    Matrix.one_mul,Matrix.mul_one,start_sq,smul_smul]
  calc
    _ = (1 : Mat Bool) + (r ^ 2 + s ^ 2 - 1) • start := by module
    _ = _ := by rw [h,sub_self,zero_smul,add_zero]

theorem filter_balance {r s : ℝ} (h : r ^ 2 + s ^ 2 = 1) (X : Mat Bool) :
    (filter (stop s) X).trace + (filter (keep r) X).trace = X.trace := by
  rw [filter,filter,trace_mul_cycle,trace_mul_cycle (keep r),add_comm,← trace_add,
    ← Matrix.add_mul,filter_complete h,one_mul]

/-- `sign` is given by `(2⁻¹ : ℝ) • (1 : Mat Bool) + StopFilter.sign b • tangent`. -/
def sign (b : Bool) := (2⁻¹ : ℝ) • (1 : Mat Bool) + StopFilter.sign b • tangent

theorem sign_herm (b : Bool) : (sign b)ᴴ = sign b := by
  simp only [sign,conjTranspose_add,conjTranspose_one,conjTranspose_smul,
    star_trivial,tangent_herm]

theorem sign_sq (b : Bool) : sign b * sign b = sign b := by
  simp only [sign,Matrix.add_mul,Matrix.mul_add,Matrix.smul_mul,Matrix.mul_smul,
    Matrix.mul_one,tangent_sq,smul_smul,one_mul]
  cases b <;> simp only [StopFilter.sign,Bool.false_eq_true,ite_true,ite_false] <;> module

theorem sign_povm : POVM sign := by
  refine ⟨fun b => ?_,?_⟩
  · simpa only [sign_herm,sign_sq] using posSemidef_self_mul_conjTranspose (sign b)
  rw [Fintype.sum_bool]
  simp only [sign,StopFilter.sign,Bool.false_eq_true,ite_true,ite_false]
  module

theorem sign_start (b : Bool) : rp (sign b) start = 1/2 := by
  rw [rp,sign,Matrix.add_mul,Matrix.smul_mul,Matrix.smul_mul,one_mul,trace_add,
    trace_smul,trace_smul,start_trace,trace_slope]
  norm_num [Complex.real_smul]

theorem sign_tangent (b : Bool) : rp (sign b) tangent = StopFilter.sign b / 2 := by
  rw [rp,sign,Matrix.add_mul,Matrix.smul_mul,Matrix.smul_mul,one_mul,trace_add,
    trace_smul,trace_smul,tangent_trace,tangent_sq,trace_smul,trace_one]
  norm_num [Complex.real_smul]
  ring


end Qubit
end QuantumLearning.StopBridge
end

end Papers.quantum_learning_and_measurement
