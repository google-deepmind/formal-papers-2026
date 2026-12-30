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

public import Papers.quantum_learning_and_measurement.StopBridgeQubit

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Propagation of the unnormalized qubit derivative

A state with nominal trace p and tangent coefficient d receives the
increment p times the gate response. The continuation filter multiplies
p by the squared transmission and d by the transmission.
-/

open Matrix Phase Phase.Metrology Finset
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate Kronecker

noncomputable section
namespace QuantumLearning.StopBridge

namespace Qubit

/-- Fields of `Jet` for propagation of the unnormalized qubit derivative: `origin`, `deriv`. -/
structure Jet (X : ℝ → Mat Bool) (p d : ℝ) : Prop where
  /-- `Jet.origin` has type `X 0 = p • start`. -/
  origin : X 0 = p • start
  /-- `Jet.deriv` has type `HasDerivAt X (d • tangent) 0`. -/
  deriv : HasDerivAt X (d • tangent) 0

variable {X : ℝ → Mat Bool} {p d : ℝ}

theorem first : Jet (fun _ => start) 1 0 :=
  ⟨(one_smul ℝ start).symm,by rw [zero_smul]; exact hasDerivAt_const _ _⟩

theorem Jet.through {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (h : Jet X p d) (a : Gate E) (u : a.Pair) (v : E) :
    Jet (fun t => a.step u (X t) (a.choi v t)) p (d + p * a.gain u v) := by
  constructor
  · rw [Gate.choi,a.path_origin,a.step_zero,h.origin]
  have hd (i j : Bool) : HasDerivAt (fun t => a.step u (X t) (a.choi v t) i j)
      (((d + p * a.gain u v) • tangent) i j) 0 := by
    have he : (fun t => a.step u (X t) (a.choi v t) i j) =
        fun t : ℝ => X t i j * a.coefficient (u i) (u j) (t • v) :=
      funext fun t => a.step_unitary u _ _ i j
    rw [he]
    refine ((derivative_entry h.deriv i j).fun_mul
      (a.coefficient_deriv (u i) (u j) v)).congr_deriv ?_
    rw [zero_smul,a.coefficient_zero,h.origin]
    cases i <;> cases j <;> simp [Gate.gain,tangent,start,Complex.real_smul] <;> ring
  have hh := hasDerivAt_pi.mpr fun i => hasDerivAt_pi.mpr (hd i)
  exact hh

theorem Jet.filter_deriv (h : Jet X p d) (K : Mat Bool) :
    HasDerivAt (fun t => filter K (X t)) (d • filter K tangent) 0 := by
  simpa only [filter,Matrix.mul_smul,Matrix.smul_mul] using
    (h.deriv.const_mul K).mul_const Kᴴ

theorem Jet.keep (h : Jet X p d) (r : ℝ) :
    Jet (fun t => filter (keep r) (X t)) (p * r ^ 2) (d * r) := by
  constructor
  · rw [h.origin,filter,Matrix.mul_smul,Matrix.smul_mul,← filter,keep_start,smul_smul]
  simpa only [keep_tangent,smul_smul] using h.filter_deriv (Qubit.keep r)

theorem Jet.stop (h : Jet X p d) (s : ℝ) :
    Jet (fun t => filter (stop s) (X t)) (p * s ^ 2) 0 := by
  constructor
  · rw [h.origin,filter,Matrix.mul_smul,Matrix.smul_mul,← filter,stop_start,smul_smul]
  simpa only [stop_tangent,smul_zero,zero_smul] using h.filter_deriv (Qubit.stop s)

theorem Jet.mass_zero (h : Jet X p d) : mass X 0 = p := by
  rw [mass,h.origin,trace_smul,start_trace,Complex.real_smul,mul_one,Complex.ofReal_re]

theorem Jet.mass_deriv (h : Jet X p d) : HasDerivAt (mass X) 0 0 := by
  rw [show mass X = fun t => rp 1 (X t) from funext (mass_rp X)]
  refine (hasDerivAt_rp h.deriv 1).congr_deriv ?_
  simp [rp,trace_smul,tangent_trace]

theorem Jet.sign_zero (h : Jet X p d) (b : Bool) : read sign X b 0 = p / 2 := by
  rw [read,h.origin,rp,Matrix.mul_smul,trace_smul,Complex.smul_re]
  have he := sign_start b
  rw [rp] at he
  rw [he,smul_eq_mul]
  ring

theorem Jet.sign_deriv (h : Jet X p d) (b : Bool) :
    HasDerivAt (read sign X b) (d * StopFilter.sign b / 2) 0 := by
  refine (hasDerivAt_rp h.deriv (sign b)).congr_deriv ?_
  rw [rp,Matrix.mul_smul,trace_smul,Complex.smul_re]
  have he := sign_tangent b
  rw [rp] at he
  rw [he,smul_eq_mul]
  ring


end Qubit
end QuantumLearning.StopBridge
end

end Papers.quantum_learning_and_measurement
