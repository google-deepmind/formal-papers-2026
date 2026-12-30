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

public import Papers.quantum_learning_and_measurement.CombFactorCost
public import Mathlib.Algebra.Polynomial.Degree.Lemmas

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Uniform polynomial data for each rectangular rational gate
-/

noncomputable section
namespace QuantumLearning.CombFactor
open Matrix Filter Finset
open scoped Matrix Topology ComplexConjugate

open Polynomial
variable {A B : Type} [Fintype A] [Fintype B]

private theorem cancel_denominator {x y w : ℂ} (h : y * w ≠ 0) :
    x / y = (y * w)⁻¹ * (x * w) := by
  obtain ⟨hy, hw⟩ := mul_ne_zero_iff.mp h
  field_simp

theorem common_scalar {I : Type} [Finite I] {f : I → ℂ → ℂ}
    (h : ∀ i, DiskRational (f i)) :
    ∃ (Q : ℂ[X]) (P : I → ℂ[X]), (∀ z : ℂ, ‖z‖ ≤ 1 → Q.eval z ≠ 0) ∧
      ∀ z : ℂ, Q.eval z ≠ 0 → ∀ i, f i z = (Q.eval z)⁻¹ * (P i).eval z := by
  let _ := Fintype.ofFinite I
  classical
  choose p q hq he using h
  let Q := ∏ i, q i
  let r := fun i : I => ∏ k ∈ univ.erase i, q k
  have hQr (i : I) : Q = q i * r i := (mul_prod_erase _ q (mem_univ _)).symm
  refine ⟨Q, fun i => p i * r i, ?_, ?_⟩
  · intro z hz
    unfold Q
    rw [eval_prod]
    exact prod_ne_zero_iff.mpr fun i _ => hq i z hz
  · intro z hz i
    rw [hQr i, eval_mul] at hz
    rw [he i z, hQr i, eval_mul, eval_mul]
    exact cancel_denominator hz

omit [Fintype A] [Fintype B] in
theorem common_denominator [Finite A] [Finite B] {U : ℂ → Matrix B A ℂ}
    (h : ∀ i j, DiskRational (fun z => U z i j)) :
    ∃ (n : ℕ) (Q : ℂ[X]) (P : Matrix B A ℂ[X]),
      Q.natDegree ≤ n ∧ (∀ i j, (P i j).natDegree ≤ n) ∧
      (∀ z : ℂ, ‖z‖ ≤ 1 → Q.eval z ≠ 0) ∧
      ∀ z : ℂ, Q.eval z ≠ 0 → U z = (Q.eval z)⁻¹ • value P z := by
  let _ := Fintype.ofFinite A
  let _ := Fintype.ofFinite B
  obtain ⟨Q, p, hq, he⟩ := common_scalar (f := fun ij : B × A => fun z => U z ij.1 ij.2)
    (fun ij => h ij.1 ij.2)
  let M := univ.sup (fun k : B × A => (p k).natDegree)
  have hM (k : B × A) : (p k).natDegree ≤ M := le_sup (f := fun i => (p i).natDegree) (mem_univ k)
  refine ⟨max Q.natDegree M, Q, Matrix.of (fun i j => p (i,j)), le_max_left _ _,
    fun i j => (hM (i,j)).trans (le_max_right _ _), hq, ?_⟩
  intro z hz
  ext i j
  exact he z hz (i,j)

end QuantumLearning.CombFactor


end

end Papers.quantum_learning_and_measurement
