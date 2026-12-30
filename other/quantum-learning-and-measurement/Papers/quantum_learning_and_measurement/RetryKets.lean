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

public import Papers.quantum_learning_and_measurement.RetryAsymptotic
public import Papers.quantum_learning_and_measurement.PaperAuditPooledRun

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-! # Two-qutrit amplitudes, instruments and noisy calls

Represent a vector by a single column, so the same matrix product applies
to the four-column calculation and to a single row of a complete experiment.
-/

noncomputable section
namespace QuantumLearning.GateTetra.Retry
open Matrix
open scoped ComplexConjugate

open scoped Kronecker

/-- Abbreviation for `Matrix Port Unit ℂ`. -/
abbrev Ket := Matrix Port Unit ℂ
/-- Abbreviation for `Matrix Port Port ℂ`. -/
abbrev Op := Matrix Port Port ℂ

/-- `weight` is given by `((vᴴ * v) () ()).re`. -/
def weight (v : Ket) : ℝ := ((vᴴ * v) () ()).re

/-- `valid` is given by `∑ j, (K j)ᴴ * K j = 1`. -/
def valid {J : Type} [Fintype J] (K : J → Op) : Prop := ∑ j, (K j)ᴴ * K j = 1

lemma weight_sum (v : Ket) : weight v = ∑ i, Complex.normSq (v i ()) := by
  simp only [weight,Matrix.mul_apply,conjTranspose_apply,Complex.star_def,
    ← Complex.normSq_eq_conj_mul_self,Complex.re_sum,Complex.ofReal_re]

lemma weight_nonneg (v : Ket) : 0 ≤ weight v := by
  rw [weight_sum]
  exact Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _

lemma weight_zero : weight 0 = 0 := by simp [weight]

lemma weight_scale (v : Ket) (c : ℂ) :
    weight (c • v) = Complex.normSq c * weight v := by
  simp only [weight_sum,Matrix.smul_apply,smul_eq_mul,Complex.normSq_mul,Finset.mul_sum]

lemma weight_op {A : Op} (h : Aᴴ * A = 1) (v : Ket) : weight (A*v) = weight v := by
  rw [weight,weight,conjTranspose_mul,← Matrix.mul_assoc,Matrix.mul_assoc vᴴ,h,Matrix.mul_one]

lemma weight_inst {J : Type} [Fintype J] {K : J → Op} (h : valid K) (v : Ket) :
    ∑ j, weight (K j * v) = weight v := by
  have hh : ∑ j, (K j * v)ᴴ * (K j * v) = vᴴ * v := by
    calc
      _ = ∑ j, vᴴ * ((K j)ᴴ * K j) * v := by simp only [conjTranspose_mul,Matrix.mul_assoc]
      _ = _ := by rw [← Matrix.sum_mul,← Matrix.mul_sum,h,Matrix.mul_one]
  rw [weight,← hh,Matrix.sum_apply,Complex.re_sum]
  rfl

/-- `tick` is given by `gate g ⊗ₖ (1 : Matrix D D ℂ)`. -/
def tick (g : Label) : Op := gate g ⊗ₖ (1 : Matrix D D ℂ)

lemma tick_valid (g : Label) : (tick g)ᴴ * tick g = 1 := by
  rw [tick,conjTranspose_kronecker,← mul_kronecker_mul,gate_valid,
    conjTranspose_one,Matrix.mul_one,one_kronecker_one]

lemma step_valid : stepᴴ * step = 1 := step_unitary

/-- `seed` is given by `Matrix.of fun i _ => bell i.1 i.2`. -/
def seed : Ket := Matrix.of fun i _ => bell i.1 i.2

theorem seed_pure : seedᴴ * seed = 1 := by
  ext i j
  have h := bell_norm
  rw [Matrix.trace] at h
  simp only [diag_apply,Matrix.mul_apply,conjTranspose_apply] at h
  simp only [Matrix.mul_apply,conjTranspose_apply,seed,of_apply,Fintype.sum_prod_type]
  rw [Finset.sum_comm]
  exact h

lemma seed_one : weight seed = 1 := by simp [weight,seed_pure]

/-- `slot` is given by `Matrix.single j () 1`. -/
def slot {J : Type} [DecidableEq J] (j : J) : Matrix J Unit ℂ :=
  Matrix.single j () 1

lemma sum_slot {J : Type} [Fintype J] [DecidableEq J] :
    (∑ j : J, slot j * (slot j)ᴴ) = 1 := by
  ext i k
  rw [Matrix.sum_apply,Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
  · simp [slot,Matrix.single_apply,Matrix.one_apply]
  intro j _ h
  simp [slot,h]

/-- `reset` is given by `seed * (slot i)ᴴ`. -/
def reset (i : Port) : Op := seed * (slot i)ᴴ

lemma reset_valid : valid reset := by
  have hh (i : Port) : (reset i)ᴴ * reset i = slot i * (slot i)ᴴ := by
    rw [reset,conjTranspose_mul,conjTranspose_conjTranspose,← Matrix.mul_assoc,
      Matrix.mul_assoc (slot i),seed_pure,Matrix.mul_one]
  unfold valid
  simp_rw [hh]
  exact sum_slot

lemma reset_acts (i : Port) (v : Ket) : reset i * v = v i () • seed := by
  ext k j
  rw [reset,Matrix.mul_assoc]
  simp [slot,Matrix.mul_apply,Matrix.single_apply,mul_comm]

/-- A fault can substitute any finite family of Kraus operators on the
two-qutrit system. The operation can depend on the address, the call number
and the device's rotation. The circuit receives no record of the Kraus index. -/
structure Substitution (n : ℕ) (J : Type) [Fintype J] where
  /-- `Substitution.op` has type `Fin n → Fin 3 → Label → J → Op`. -/
  op : Fin n → Fin 3 → Label → J → Op
  /-- `Substitution.ok` has type `∀ i t g, valid (op i t g)`. -/
  ok : ∀ i t g, valid (op i t g)

end QuantumLearning.GateTetra.Retry

end

end Papers.quantum_learning_and_measurement
