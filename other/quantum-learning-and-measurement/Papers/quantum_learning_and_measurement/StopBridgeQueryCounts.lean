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

public import Papers.quantum_learning_and_measurement.StopBridgeAnyCount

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

/-- `counts` is given by `{m | Requests m f LinearMap.id (shifts G)}`. -/
def counts (f : (Fin p → ℝ) → Mat n) (G : Fin p → Mat n) : Set ℕ :=
  {m | Requests m f LinearMap.id (shifts G)}

variable [Nonempty n]

theorem Full.inversion (hf : Full H) (hs : Sensor f (tangent H))
    (hn : 2 ≤ Fintype.card n) :
    IsLeast (counts f (inverseTask n ∘ H)) (Fintype.card n ^ 2 - 1) := by
  have h : 4 ≤ Fintype.card n ^ 2 := by nlinarith
  exact ⟨hf.sufficient hs inverse_preserves (by omega) (inverse_design hn),
    fun _ ht => hf.inverse_lower (hf.required hs inverse_preserves ht)⟩

theorem Full.transposition (hf : Full H) (hs : Sensor f (tangent H))
    (hn : 2 ≤ Fintype.card n) :
    IsLeast (counts f (transposeMap n ∘ H)) (Fintype.card n + 1) :=
  ⟨hf.sufficient hs transpose_preserves (by omega) transpose_design,
    fun _ ht => hf.transpose_lower hn (hf.required hs transpose_preserves ht)⟩

theorem Full.conjugation (hf : Full H) (hs : Sensor f (tangent H))
    (hn : 2 ≤ Fintype.card n) :
    IsLeast (counts f (conjugateTask n ∘ H)) (Fintype.card n - 1) :=
  ⟨hf.sufficient hs conjugate_preserves (by omega) (conjugate_design hn),
    fun _ ht => hf.conjugate_lower (hf.required hs conjugate_preserves ht)⟩

end Queries
end Phase.Operations
end

end Papers.quantum_learning_and_measurement
