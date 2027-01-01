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

public import Papers.quantum_learning_and_measurement.StopBridgeTransformGates
public import Papers.quantum_learning_and_measurement.StopBridgeQuadratures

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

/-- `tracelessSpace` in the companion construction. -/
def tracelessSpace (n : Type) [Fintype n] : Submodule ℝ (Mat n) where
  carrier := {X | X.IsHermitian ∧ X.trace = 0}
  zero_mem' := ⟨Matrix.isHermitian_zero,Matrix.trace_zero _ _⟩
  add_mem' := fun {X Y} hx hy => ⟨hx.1.add hy.1,by rw [Matrix.trace_add,hx.2,hy.2,zero_add]⟩
  smul_mem' := fun c X hx => ⟨hx.1.smul (IsSelfAdjoint.all c),
    by rw [Matrix.trace_smul,hx.2,smul_zero]⟩

theorem full_exists (n : Type) [Fintype n] [DecidableEq n] :
    ∃ (p : ℕ) (H : Fin p → Mat n) (f : (Fin p → ℝ) → Mat n),
      Full H ∧ Sensor f (tangent H) := by
  let V := tracelessSpace n
  let p := finrank ℝ V
  let B := Module.finBasis ℝ V
  let H : Fin p → Mat n := fun i => (B i).val
  let Z : Fin p → Mat n := fun i => Complex.I • H i
  have hh : ∀ i, (H i).IsHermitian := fun i => (B i).property.1
  have hz : ∀ i, (Z i)ᴴ = -Z i := by
    intro i
    simp [Z,conjTranspose_smul,(hh i).eq]
  refine ⟨p,H,exponential Z,⟨hh,fun i => (B i).property.2,?_⟩,exponential_sensor Z hz⟩
  intro X hx ht
  let x : V := ⟨X,hx,ht⟩
  refine ⟨fun i => B.repr x i,?_⟩
  have he := congrArg V.subtype (B.sum_repr x)
  simp only [map_sum,map_smul] at he
  rw [← show V.subtype x = X from rfl,← he]
  exact Finset.sum_congr rfl fun i _ => (Complex.coe_smul _ (H i)).symm

/-- Exact query counts including the exclusion of zero-use procedures.
Each target is specified by its actual action on the external input. -/
theorem Full.least [Nonempty n] (hf : Full H) (hs : Sensor f (tangent H))
    (hn : 2 ≤ Fintype.card n) :
    IsLeast (gateCounts f (fun θ => (f θ)ᴴ)) (Fintype.card n ^ 2 - 1) ∧
    IsLeast (gateCounts f (fun θ => (f θ)ᵀ)) (Fintype.card n + 1) ∧
    IsLeast (gateCounts f (fun θ => (f θ).map star)) (Fintype.card n - 1) := by
  rw [hf.adjoint_count hs,hf.transpose_count hs,hf.conjugate_count hs]
  exact ⟨hf.inversion hs hn,hf.transposition hs hn,hf.conjugation hs hn⟩

end Queries
end Phase.Operations
end

end Papers.quantum_learning_and_measurement
