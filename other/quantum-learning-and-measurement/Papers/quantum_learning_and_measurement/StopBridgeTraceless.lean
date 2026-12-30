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

public import Papers.quantum_learning_and_measurement.StopBridgeTransformation

@[expose] public section

namespace Papers.quantum_learning_and_measurement

open Matrix QuantumLearning.CombFactor Finset Module
open scoped Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate
  InnerProductSpace Kronecker
noncomputable section
namespace Phase.Operations
open Phase.UnitaryMemory

variable {n a b e h k s d r : Type} [Fintype n] [DecidableEq n]
  [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b] [Fintype e] [DecidableEq e]
  [Fintype h] [DecidableEq h] [Fintype k] [DecidableEq k] [Fintype s] [DecidableEq s]
  [Fintype d] [DecidableEq d] [Fintype r] [DecidableEq r]
  {m p : ℕ} {f : (Fin p → ℝ) → Mat n} {A : Option (Fin p) → Mat n}
namespace Queries

variable {H : Fin p → Mat n} {Θ Ψ : Operation n n} {X R : Mat n}

/-- A possibly redundant finite parametrization of the traceless Hermitian space. -/
structure Full (H : Fin p → Mat n) : Prop where
  /-- `Full.hermitian` has type `∀ i, (H i).IsHermitian`. -/
  hermitian : ∀ i, (H i).IsHermitian
  /-- `Full.traceless` has type `∀ i, (H i).trace = 0`. -/
  traceless : ∀ i, (H i).trace = 0
  /-- `Full.spans` in the companion construction. -/
  spans : ∀ X : Mat n, X.IsHermitian → X.trace = 0 →
    ∃ t : Fin p → ℝ, X = ∑ i, (t i : ℂ) • H i

/-- `Preserves` is given by `∀ X : Mat n, X.IsHermitian → (Θ X).IsHermitian`. -/
def Preserves (Θ : Operation n n) := ∀ X : Mat n, X.IsHermitian → (Θ X).IsHermitian

/-- `Scalar` is given by `∃ z : ℂ, X = z • (1 : Mat n)`. -/
def Scalar (X : Mat n) := ∃ z : ℂ, X = z • (1 : Mat n)

omit [DecidableEq n] [Fintype n] in
theorem Preserves.star [Finite n] (ht : Preserves Θ) (X : Mat n) :
    Θ (Xᴴ) = (Θ X)ᴴ := by
  classical
  let _ := Fintype.ofFinite n
  have hr := (Matrix.isHermitian_iff_isSelfAdjoint.mpr (realPart X).property)
  have hi := (Matrix.isHermitian_iff_isSelfAdjoint.mpr (imaginaryPart X).property)
  rw [← realPart_add_I_smul_imaginaryPart X,conjTranspose_add,conjTranspose_smul,hr.eq,hi.eq,
    map_add,map_smul,map_add,map_smul,conjTranspose_add,conjTranspose_smul,
    (ht _ hr).eq,(ht _ hi).eq]

omit [Fintype n] in
theorem Scalar.add {Y : Mat n} (hx : Scalar X) (hy : Scalar Y) : Scalar (X + Y) := by
  obtain ⟨x,rfl⟩ := hx
  obtain ⟨y,rfl⟩ := hy
  exact ⟨x+y,(add_smul x y _).symm⟩

omit [Fintype n] in
theorem Scalar.smul (c : ℂ) (hx : Scalar X) : Scalar (c • X) := by
  obtain ⟨x,rfl⟩ := hx
  exact ⟨c*x,smul_smul _ _ _⟩

theorem Full.scalar_traceless (hf : Full H) (hc : ∀ i, Scalar (Ψ (H i)))
    (hh : X.IsHermitian) (hz : X.trace = 0) : Scalar (Ψ X) := by
  obtain ⟨t,rfl⟩ := hf.spans _ hh hz
  choose z he using hc
  refine ⟨∑ i, (t i : ℂ) * z i,?_⟩
  simp only [map_sum,map_smul,he,smul_smul,sum_smul]

theorem Full.scalar_hermitian [Nonempty n] (hf : Full H) (hc : ∀ i, Scalar (Ψ (H i)))
    (hu : Scalar (Ψ 1)) (hh : X.IsHermitian) : Scalar (Ψ X) := by
  let r := X.trace / (Fintype.card n : ℂ)
  have hn : (Fintype.card n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hs : IsSelfAdjoint X.trace := by
    rw [IsSelfAdjoint,← Matrix.trace_conjTranspose,hh.eq]
  have hd := hh.sub (Matrix.isHermitian_one.smul
    (hs.div (show IsSelfAdjoint (Fintype.card n : ℂ) from star_natCast _)))
  have hz : (X - r • (1 : Mat n)).trace = 0 := by
    rw [trace_sub,trace_smul,trace_one,smul_eq_mul,div_mul_cancel₀ _ hn,sub_self]
  have h := (hf.scalar_traceless hc hd hz).add (hu.smul r)
  rwa [map_sub,map_smul,sub_add_cancel] at h

theorem Full.scalar [Nonempty n] (hf : Full H) (hc : ∀ i, Scalar (Ψ (H i)))
    (hu : Scalar (Ψ 1)) (X : Mat n) : Scalar (Ψ X) := by
  rw [← realPart_add_I_smul_imaginaryPart X,map_add,map_smul]
  exact (hf.scalar_hermitian hc hu
    (Matrix.isHermitian_iff_isSelfAdjoint.mpr (realPart X).property)).add
      ((hf.scalar_hermitian hc hu
        (Matrix.isHermitian_iff_isSelfAdjoint.mpr (imaginaryPart X).property)).smul _)

end Queries
end Phase.Operations
end

end Papers.quantum_learning_and_measurement
