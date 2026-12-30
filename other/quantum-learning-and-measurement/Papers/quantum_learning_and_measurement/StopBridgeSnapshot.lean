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

public import Papers.quantum_learning_and_measurement.StopBridgeWave

@[expose] public section

namespace Papers.quantum_learning_and_measurement
open Matrix Finset Module
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate
  InnerProductSpace Kronecker
noncomputable section
namespace Phase.MemorySchedule
open Phase.VectorMemory

variable {p : ℕ}
open Phase.UnitaryMemory

namespace Snapshot

/-- `read` is given by `readBasis (Fin p)`. -/
def read (p : ℕ) := readBasis (Fin p)
/-- `entry` is given by `read p b none`. -/
def entry (b : Direction p) := read p b none
/-- `shot` is given by `root x i * read p b (some i) / entry b`. -/
def shot (x : Profile p) (b : Direction p) (i : Fin p) :=
  root x i * read p b (some i) / entry b

/-- `op` is given by `Matrix.of fun _ j => read p b (Option.map σ j)`. -/
def op (σ : Label p) (b : Direction p) : Matrix (Direction 0) (Direction p) ℝ :=
  Matrix.of fun _ j => read p b (Option.map σ j)

theorem nz (hp : 0 < p) (b : Direction p) : entry b ≠ 0 := by
  have h := read_nonzero (α:=Fin p) (by simpa using hp) b
  rw [at_basis] at h
  exact h

theorem columns (i j : Direction p) :
    ∑ b, read p b i * read p b j = if i = j then 1 else 0 := by
  have h := Matrix.ext_iff.mpr (read_orthogonal (Fin p)) i j
  rw [Matrix.one_apply] at h
  exact h

theorem unit (p : ℕ) : ∑ b : Direction p, entry b ^ 2 = 1 := by
  simpa only [entry,sq,ite_true] using columns (none:Direction p) none

theorem complete (σ : Label p) : ∑ b, (op σ b)ᵀ * op σ b = 1 := by
  ext i j
  have he : Function.Injective (Option.map σ) := by
    rintro (_|x) (_|y) <;> simp
  simpa only [Matrix.sum_apply,Matrix.mul_apply,Fintype.sum_option,Fintype.sum_empty,
    add_zero,Matrix.transpose_apply,op,Matrix.of_apply,he.eq_iff,Matrix.one_apply] using
    columns (Option.map σ i) (Option.map σ j)

theorem center (hp : 0 < p) (x : Profile p) (i : Fin p) :
    ∑ b, entry b ^ 2 * shot x b i = 0 := by
  have hh := columns none (some i)
  rw [ite_eq_right (show none ≠ some i by simp)] at hh
  calc
    _ = root x i * ∑ b, read p b none * read p b (some i) := by
      rw [Finset.mul_sum]
      refine sum_congr rfl fun b _ => ?_
      have hn := nz hp b
      unfold shot
      change _ = root x i * (entry b * _)
      field_simp
    _ = 0 := by rw [hh,mul_zero]

theorem second (hp : 0 < p) (x : Profile p) (hx : ∀ i, 0 ≤ x i) (i j : Fin p) :
    ∑ b, entry b ^ 2 * shot x b i * shot x b j = if i = j then x i else 0 := by
  calc
    _ = (root x i * root x j) * ∑ b, read p b (some i) * read p b (some j) := by
      rw [Finset.mul_sum]
      refine sum_congr rfl fun b _ => ?_
      have hn := nz hp b
      unfold shot
      field_simp
    _ = _ := by
      rw [columns]
      by_cases h : i = j
      · subst j
        simp only [ite_true,mul_one,← sq,root_sq hx]
      · simp [h]

theorem action (σ : Label p) (b : Direction p) (j : Direction p) :
    op σ b *ᵥ basis j = read p b (Option.map σ j) • basis none := by
  funext i
  rw [at_basis]
  cases i with
  | none => simp [op,basis]
  | some i => exact Fin.elim0 i

end Snapshot
end Phase.MemorySchedule
end

end Papers.quantum_learning_and_measurement
