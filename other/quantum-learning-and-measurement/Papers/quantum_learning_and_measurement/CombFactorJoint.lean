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

public import Papers.quantum_learning_and_measurement.CombFactorLegal

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Interleaved controls with restricted reference data

Normalization and the energy estimate for arbitrary purified testers.
-/

noncomputable section
namespace QuantumLearning.CombFactor
open Matrix Filter Finset Band
open scoped Matrix Topology ComplexConjugate InnerProductSpace ComplexOrder
variable {P : List Port} {G R : Register} {κ : ℝ}

variable {d : Process P R}

theorem Process.Legal.joint (h : d.Legal) (t : Tester P G) :
    (∀ x : ℝ, overlap (t.signal d (edge x)) (t.signal d (edge x)) = 1) ∧
    overlap (t.standby d) (t.standby d) = 1 ∧
    ∀ y : ℝ, 0 < y → arrayPotential y (t.signal d y) (t.standby d) ≤ -(y/2) + t.spend d := by
  induction t generalizing R with
  | start =>
    cases d
    simp [Tester.signal, Tester.standby, Tester.spend, Process.active, Process.rest,
      Tester.wires, arrayPotential, overlap, trace_one, trivialReg]
  | add p E old T ht ih =>
    cases d with
    | add _ D pre u =>
      rw [Process.Legal] at h
      obtain ⟨hh,_,hu,hr⟩ := h
      obtain ⟨hx,he,hb⟩ := ih hh
      simp only [Tester.signal, Tester.standby, Tester.spend, Process.active, Process.rest,
        Tester.wires, ← interact_eq]
      refine ⟨?_, (interact_reference hu.valid T ht _ (hr old T ht)).trans he, ?_⟩
      · intro x
        exact (interact_active hu.valid T ht (old.signal pre (edge x)) x).trans (hx x)
      · intro y hy
        rw [← add_assoc]
        exact (interact_bound hu.valid T ht (old.signal pre y) _ (hr old T ht) hy).trans
          (add_le_add_left (hb y hy) _)

theorem Process.Legal.observation (h : d.Legal) (t : Tester P G) :
    Regular (t.observation d) := by
  unfold Tester.observation
  simp only [trace, diag_apply, Matrix.mul_apply]
  refine Regular.sum univ (fun i z => ∑ r, (∑ j, t.F i j * d.active z j r) * d.restᴴ r i) ?_
  intro i
  refine Regular.sum univ (fun r z => (∑ j, t.F i j * d.active z j r) * d.restᴴ r i) ?_
  intro r
  exact (Regular.sum univ (fun j z => t.F i j * d.active z j r)
    (fun j => (Regular.const _).mul (h.regular j r))).mul (Regular.const _)

theorem Process.Legal.norms (h : d.Legal) (t : Tester P G) :
    (∀ x, weight t.F (d.active (edge x)) = 1) ∧ weight t.F d.rest = 1 := by
  obtain ⟨hx,hr,_⟩ := h.joint t
  constructor
  · intro x
    rw [weight, Tester.F, ← overlap_test, ← Tester.signal, hx, Complex.one_re]
  · rw [weight, Tester.F, ← overlap_test, ← Tester.standby, hr, Complex.one_re]

theorem Process.Legal.observation_le (h : d.Legal) (t : Tester P G) (x : ℝ) :
    ‖t.observation d (edge x)‖ ≤ 1 := by
  let a := t.observation d (edge x)
  have hp := weight_nonneg t.positive (d.active (edge x) - a • d.rest)
  obtain ⟨hx,hr⟩ := h.norms t
  rw [weight_sub t.positive, weight_smul, hx, hr, conjTranspose_smul,
    Matrix.mul_smul, trace_smul, smul_eq_mul, Complex.star_def,
    show trace (t.F * d.active (edge x) * d.restᴴ) = a from rfl,
    Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re] at hp
  change ‖a‖ ≤ 1
  nlinarith only [hp]

theorem Process.Legal.budget (h : d.Legal) (t : Tester P G) (y : ℝ) (hy : 0 < y) :
    y * (1 - (t.observation d y).re) ≤ t.spend d := by
  have ht := (h.joint t).2.2 y hy
  have hz := mul_nonneg hy.le (weight_nonneg t.positive (d.active y - d.rest))
  rw [arrayPotential, Tester.signal, Tester.standby, ← Matrix.mul_sub, overlap_test,
    overlap_test] at ht
  change y * weight t.F (d.active y - d.rest) - (y/2) * weight t.F (d.active y) ≤ _ at ht
  rw [weight_sub t.positive, (h.norms t).2] at ht hz
  unfold Tester.observation
  linarith only [ht, hz]

end QuantumLearning.CombFactor

end

end Papers.quantum_learning_and_measurement
