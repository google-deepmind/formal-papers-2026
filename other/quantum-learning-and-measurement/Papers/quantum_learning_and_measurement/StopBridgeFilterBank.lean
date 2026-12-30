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

public import Papers.quantum_learning_and_measurement.StopBridgeEmbed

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

namespace Lottery
variable {x y : Profile p} {B : Type} [Fintype B] {t : ℕ}
  (L : Lottery x y B) (ht : t ≤ p) (σ : Label p)

/-- `after` is given by `σ.trans (L.label b)`. -/
def after (b : B) : Label p := σ.trans (L.label b)

/-- `scale` in the companion construction. -/
def scale (b : B) : Direction p → ℝ
  | none => L.weight b
  | some i => L.weight b * root x (L.after σ b i) / root y (σ i)

/-- `kraus` is given by `(Wire.embed ht (L.after σ b))ᵀ * Matrix.diagonal (L.scale σ b)`. -/
def kraus (b : B) : Matrix (Direction t) (Direction p) ℝ :=
  (Wire.embed ht (L.after σ b))ᵀ * Matrix.diagonal (L.scale σ b)

theorem support (hs : Supported x t) (b : B) (i : Fin p)
    (hi : t ≤ (L.after σ b i).val) : L.scale σ b (some i) = 0 := by
  simp [scale,root,hs _ hi]

theorem gram (hs : Supported x t) (b : B) :
    (L.kraus ht σ b)ᵀ * L.kraus ht σ b =
      Matrix.diagonal (fun i => L.scale σ b i ^ 2) := by
  rw [kraus,Matrix.transpose_mul,Matrix.diagonal_transpose,Matrix.transpose_transpose,
    Matrix.mul_assoc,← Matrix.mul_assoc (Wire.embed ht _),Wire.passes ht _ (L.support σ hs b),
    Matrix.diagonal_mul_diagonal]
  simp only [sq]

theorem mass (hx : Sorted x) (hy : ∀ i, 0 < y i) (i : Direction p) :
    ∑ b, L.scale σ b i ^ 2 = 1 := by
  cases i with
  | none => exact L.unit
  | some i =>
    simp only [scale,div_pow,mul_pow,root_sq hx.nonneg,root_sq (fun j => (hy j).le),
      after,Equiv.trans_apply,← Finset.sum_div,L.balance,div_self (hy (σ i)).ne']

theorem complete (hx : Sorted x) (hy : ∀ i, 0 < y i) (hs : Supported x t) :
    ∑ b, (L.kraus ht σ b)ᵀ * L.kraus ht σ b = 1 := by
  ext i j
  rw [Matrix.sum_apply,Matrix.one_apply]
  simp only [L.gram ht σ hs,Matrix.diagonal_apply]
  split
  · exact L.mass σ hx hy i
  · exact sum_const_zero

theorem vacuum (b : B) : L.kraus ht σ b *ᵥ basis none = L.weight b • basis none := by
  rw [kraus,← Matrix.mulVec_mulVec,Wire.diagonal_on_basis,Matrix.mulVec_smul,
    Wire.empty_down,scale]

theorem active (hy : ∀ i, 0 < y i) (b : B) (i : Fin p) :
    L.kraus ht σ b *ᵥ (root y (σ i) • basis (some i)) =
      L.weight b • (root x (L.after σ b i) •
        ((Wire.embed ht (L.after σ b))ᵀ *ᵥ basis (some i))) := by
  have hn : root y (σ i) ≠ 0 := (Real.sqrt_pos.mpr (hy _)).ne'
  rw [kraus,← Matrix.mulVec_mulVec,Matrix.mulVec_smul,Wire.diagonal_on_basis,
    scale,smul_smul,mul_div_cancel₀ _ hn,Matrix.mulVec_smul,smul_smul]

end Lottery
end Phase.MemorySchedule
end

end Papers.quantum_learning_and_measurement
