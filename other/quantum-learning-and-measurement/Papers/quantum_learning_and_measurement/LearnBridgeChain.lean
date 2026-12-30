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

public import Papers.quantum_learning_and_measurement.LearnBridgeCube
public import Mathlib.Analysis.InnerProductSpace.Adjoint

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Ordered products with varying alphabets and varying real Hilbert spaces
-/

open Finset
open scoped RealInnerProductSpace
noncomputable section
namespace QuantumLearning.ProductTest

variable {n : ℕ} {X : Fin n → Type*}
  {E : ℕ → Type*} [∀ i, NormedAddCommGroup (E i)] [∀ i, InnerProductSpace ℝ (E i)]

/-- Abbreviation for `∀ i : Fin n, X i → E (i.val + 1) →L[ℝ] E i.val`. -/
abbrev Chain (X : Fin n → Type*) (E : ℕ → Type*)
    [∀ i, NormedAddCommGroup (E i)] [∀ i, InnerProductSpace ℝ (E i)] :=
  ∀ i : Fin n, X i → E (i.val + 1) →L[ℝ] E i.val

/-- `run` in ordered products with varying alphabets and varying real Hilbert spaces. -/
def run : ∀ {n : ℕ} {X : Fin n → Type*} {E : ℕ → Type*}
    [∀ i, NormedAddCommGroup (E i)] [∀ i, InnerProductSpace ℝ (E i)],
    Chain X E → E n → ((i : Fin n) → X i) → E 0
  | 0, _, _, _, _, _, w, _ => w
  | n+1, _, E, _, _, A, w, x =>
    A 0 (x 0) (run (n := n) (E := fun i => E (i+1)) (fun i => A i.succ) w (Fin.tail x))

/-- `coefficient` is given by `⟪v,run A w x⟫`. -/
def coefficient (A : Chain X E) (v : E 0) (w : E n) (x : ∀ i, X i) :=
  ⟪v,run A w x⟫

/-- `Contracts` is given by `∀ i x, ‖A i x‖ ≤ 1`. -/
def Contracts (A : Chain X E) := ∀ i x, ‖A i x‖ ≤ 1

theorem run_bound {A : Chain X E} (ha : Contracts A) {w : E n} (hw : ‖w‖ ≤ 1)
    (x : ∀ i, X i) : ‖run A w x‖ ≤ 1 := by
  induction n generalizing E with
  | zero => exact hw
  | succ n ih =>
    rw [run]
    refine ((A 0 (x 0)).le_of_opNorm_le (ha 0 _) _).trans ?_
    rw [one_mul]
    exact ih (E := fun i => E (i+1)) (A := fun i => A i.succ)
      (fun i => ha i.succ) hw (Fin.tail x)

variable {Y : Fin (n + 1) → Type*}

/-- Abbreviation for `fun i => A i.succ`. -/
abbrev rest (A : Chain Y E) :
    Chain (fun i : Fin n => Y i.succ) (fun i => E (i+1)) :=
  fun i => A i.succ

theorem run_cons (A : Chain Y E) (w : E (n + 1)) (x : Y 0) (y : ∀ i : Fin n, Y i.succ) :
    run A w (Fin.cons x y) = A 0 x (run (rest A) w y) := by
  rw [run, Fin.cons_zero, Fin.tail_cons]

variable [∀ i, CompleteSpace (E i)]

/-- `first` is given by `(ContinuousLinearMap.adjoint (A 0 x)) v`. -/
def first (A : Chain Y E) (v : E 0) (x : Y 0) :=
  (ContinuousLinearMap.adjoint (A 0 x)) v

theorem first_small {A : Chain Y E} (ha : Contracts A) {v : E 0} (hv : ‖v‖ ≤ 1)
    (x : Y 0) : ‖first A v x‖ ≤ 1 := by
  unfold first
  refine ((ContinuousLinearMap.adjoint (A 0 x)).le_of_opNorm_le (c := 1) ?_ _).trans ?_
  · rw [ContinuousLinearMap.adjoint.norm_map]
    exact ha 0 x
  · rw [one_mul]
    exact hv

theorem coefficient_cons (A : Chain Y E) (v : E 0) (w : E (n + 1)) (x : Y 0)
    (y : ∀ i : Fin n, Y i.succ) :
    coefficient A v w (Fin.cons x y) = ⟪first A v x,run (rest A) w y⟫ := by
  rw [coefficient, run_cons]
  exact (ContinuousLinearMap.adjoint_inner_left (A 0 x) (run (rest A) w y) v).symm


end QuantumLearning.ProductTest
end

end Papers.quantum_learning_and_measurement
