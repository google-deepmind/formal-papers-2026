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

public import Papers.quantum_learning_and_measurement.StopBridgeShuffle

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

namespace Wire
variable {t : ℕ} (ht : t ≤ p) (σ : Label p)

/-- `address` is given by `Option.map (fun j => σ.symm (Fin.castLE ht j))`. -/
def address : Direction t → Direction p :=
  Option.map (fun j => σ.symm (Fin.castLE ht j))

theorem address_injective : Function.Injective (address ht σ) := by
  rintro (_|a) (_|b) <;> simp [address,(Fin.castLE_injective ht).eq_iff]

/-- `embed` is given by `Matrix.of fun i j => basis (address ht σ j) i`. -/
def embed : Matrix (Direction p) (Direction t) ℝ :=
  Matrix.of fun i j => basis (address ht σ j) i

theorem isometry : (embed ht σ)ᵀ * embed ht σ = 1 := by
  ext i j
  simp only [Matrix.mul_apply,Matrix.transpose_apply,embed,Matrix.of_apply,basis,
    Matrix.one_apply]
  simp [(address_injective ht σ).eq_iff,eq_comm (a:=j) (b:=i)]

theorem up (j : Direction t) :
    embed ht σ *ᵥ basis j = basis (address ht σ j) := by
  funext i
  rw [at_basis]
  rfl

theorem down (j : Direction t) :
    (embed ht σ)ᵀ *ᵥ basis (address ht σ j) = basis j := by
  rw [← up,Matrix.mulVec_mulVec,isometry,Matrix.one_mulVec]

@[simp] theorem empty_up :
    embed ht σ *ᵥ basis none = basis none := up _ _ _

@[simp] theorem empty_down :
    (embed ht σ)ᵀ *ᵥ basis none = basis none := down _ _ none

theorem through {i : Fin p} (hi : (σ i).val < t) :
    embed ht σ *ᵥ (embed ht σ)ᵀ *ᵥ basis (some i) = basis (some i) := by
  let j : Fin t := ⟨(σ i).val,hi⟩
  have he : address ht σ (some j) = some i := by
    change some (σ.symm (σ i)) = some i
    rw [Equiv.symm_apply_apply]
  rw [← he,down,up]

theorem scale_through {x : Profile p} (hs : Supported x t) (i : Fin p) :
    embed ht σ *ᵥ (root x (σ i) • ((embed ht σ)ᵀ *ᵥ basis (some i))) =
      root x (σ i) • basis (some i) := by
  rw [Matrix.mulVec_smul]
  by_cases hi : (σ i).val < t
  · rw [through ht σ hi]
  simp [root,hs _ (le_of_not_gt hi)]

theorem diagonal_on_basis {E : Type} [Fintype E] [DecidableEq E] (f : E → ℝ) (i : E) :
    Matrix.diagonal f *ᵥ basis i = f i • basis i := by
  funext j
  rw [at_basis,Matrix.diagonal_apply]
  by_cases h : j = i <;> simp [basis,h]

theorem passes {f : Direction p → ℝ} (hz : ∀ i, t ≤ (σ i).val → f (some i) = 0) :
    embed ht σ * (embed ht σ)ᵀ * Matrix.diagonal f = Matrix.diagonal f := by
  apply Matrix.ext_col_iff.mpr
  intro j
  have he (M : Matrix (Direction p) (Direction p) ℝ) :
      M.col j = M *ᵥ basis j := by funext i; rw [at_basis,Matrix.col_apply]
  rw [he,he (Matrix.diagonal f),← Matrix.mulVec_mulVec,diagonal_on_basis,
    Matrix.mulVec_smul,← Matrix.mulVec_mulVec]
  cases j with
  | none => rw [empty_down,empty_up]
  | some i =>
    by_cases hi : (σ i).val < t
    · rw [through ht σ hi]
    rw [hz i (le_of_not_gt hi),zero_smul,zero_smul]

end Wire
end Phase.MemorySchedule
end

end Papers.quantum_learning_and_measurement
