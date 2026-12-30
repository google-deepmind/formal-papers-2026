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

public import Papers.quantum_learning_and_measurement.EchoMemoryTarget
public import Mathlib.Analysis.SpecialFunctions.Exponential

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# The exponential sensor and its powered output target
-/

open Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate Kronecker

noncomputable section
namespace Phase.EchoMemory

open NormedSpace

variable {n ι p a r : Type} [Fintype n] [DecidableEq n] [Fintype ι]

/-- The embedding selects the active parameters. Remaining coordinates do not affect the query. -/
def sensor (e : ι ↪ p) (H : ι → Mat n) (θ : p → ℝ) : Mat n :=
  exp (∑ i, θ (e i) • kick (H i))

lemma sensor_zero (e : ι ↪ p) (H : ι → Mat n) : sensor e H 0 = 1 := by
  simp [sensor,exp_zero]

theorem sensor_unitary (e : ι ↪ p) {H : ι → Mat n} (hh : ∀ i, (H i).IsHermitian)
    (θ : p → ℝ) : (sensor e H θ)ᴴ * sensor e H θ = 1 := by
  have hs : (∑ i, θ (e i) • kick (H i)) ∈ skewAdjoint (Mat n) := by
    rw [skewAdjoint.mem_iff,Matrix.star_eq_conjTranspose,conjTranspose_sum,← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [kick,conjTranspose_smul,star_trivial,conjTranspose_smul,Complex.star_def,
      Complex.conj_I,(hh i).eq,neg_smul,smul_neg]
  let +nondep : NormedAlgebra ℚ (Mat n) := .restrictScalars ℚ ℂ (Mat n)
  exact (exp_mem_unitary_of_mem_skewAdjoint hs).1

variable [DecidableEq p]

theorem sensor_derivative (e : ι ↪ p) (H : ι → Mat n) (i : ι) :
    HasDerivAt (fun t : ℝ => sensor e H (Pi.single (e i) t)) (kick (H i)) 0 := by
  classical
  have he (t : ℝ) : sensor e H (Pi.single (e i) t) = exp (t • kick (H i)) := by
    simp [sensor,Pi.single_apply,e.injective.eq_iff,ite_smul]
  simp_rw [he]
  simpa only [zero_smul,exp_zero,Matrix.one_mul] using hasDerivAt_exp_smul_const (kick (H i)) (0:ℝ)

lemma power_derivative {V : ℝ → Mat n} {Z : Mat n} (hv : V 0 = 1)
    (hd : HasDerivAt V Z 0) (m : ℕ) :
    HasDerivAt (fun t => V t ^ m) ((m:ℂ) • Z) 0 := by
  induction m with
  | zero =>
    simp only [pow_zero,Nat.cast_zero,zero_smul]
    exact hasDerivAt_const _ _
  | succ m ih =>
    have h := matrix_product ih hd
    rw [hv,one_pow,Matrix.mul_one,Matrix.one_mul] at h
    simp only [pow_succ,Nat.cast_succ,add_smul,one_smul]
    exact h

variable [DecidableEq a] [Fintype a] [Fintype r]

/-- `attachAfter` in the exponential sensor and its powered output target. -/
def attachAfter (a : Type) [DecidableEq a] (C : Matrix n r ℂ) :
    Mat n →ₗ[ℂ] Matrix (a × n × r) a ℂ where
  toFun Q := attach a (Q * C)
  map_add' X Y := by
    ext i j
    simp only [Matrix.add_mul,attach,of_apply,Matrix.add_apply,mul_add]
  map_smul' c X := by
    ext i j
    simp only [Matrix.smul_mul,attach,of_apply,Matrix.smul_apply,smul_eq_mul,
      RingHom.id_apply,mul_left_comm]

/-- The input is carried unchanged beside a purification of the powered probe. -/
def target (a : Type) [DecidableEq a] (m : ℕ) (C : Matrix n r ℂ) (V : Mat n) :=
  attach a (V ^ m * C)

omit [Fintype a] [Fintype r] in
lemma target_one (m : ℕ) (C : Matrix n r ℂ) : target a m C 1 = attach a C := by
  rw [target,one_pow,Matrix.one_mul]

theorem target_isometry {C : Matrix n r ℂ} {V : Mat n} (hc : (C * Cᴴ).trace = 1)
    (hv : Vᴴ * V = 1) (m : ℕ) : (target a m C V)ᴴ * target a m C V = 1 := by
  have hp : (V ^ m)ᴴ * V ^ m = 1 := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [pow_succ,conjTranspose_mul,Matrix.mul_assoc,← Matrix.mul_assoc (V ^ m)ᴴ,
        ih,Matrix.one_mul,hv]
  rw [target,attach_gram,hs_act,hp,Matrix.mul_one,hc,one_smul]

omit [Fintype a] [Fintype r] in
theorem target_derivative [Finite a] [Finite r] {V : ℝ → Mat n} {Z : Mat n} (hv : V 0 = 1)
    (hd : HasDerivAt V Z 0) (m : ℕ) (C : Matrix n r ℂ) :
    HasDerivAt (fun t => target a m C (V t)) ((m:ℂ) • attach a (Z*C)) 0 := by
  let _ := Fintype.ofFinite a
  let _ := Fintype.ofFinite r
  have h := matrix_action (attachAfter a C) (power_derivative hv hd m)
  rw [map_smul] at h
  exact h


end Phase.EchoMemory
end

end Papers.quantum_learning_and_measurement
