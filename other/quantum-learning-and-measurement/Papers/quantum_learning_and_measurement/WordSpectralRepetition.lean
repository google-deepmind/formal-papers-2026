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

public import Papers.quantum_learning_and_measurement.WordSpectralIdentical

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# A parallel experiment simulates every homogeneous normalized output
-/

noncomputable section
namespace QuantumLearning.WordSpectral

open Set Filter Topology Matrix
open scoped ComplexOrder MatrixOrder ComplexConjugate InnerProductSpace

open _root_.Papers.quantum_learning_and_measurement.Phase
    _root_.Papers.quantum_learning_and_measurement.Phase.UnitaryMemory QuantumLearning.CombFactor
    QuantumLearning.GatePair Real

variable {m : ℕ} {n q d : Type} [Fintype n] [DecidableEq n] [Fintype q] [Fintype d]
  {U V : Mat n} {A : Matrix q (Slots m n) ℂ}

/-- `Universal` is given by `∀ {q : Type} [Fintype q] (A : Matrix q (Slots m n) ℂ), OnUnits A →
Transforms (emitted B U) (emitted B V) (homogeneous A U) (homogeneous A V)`. -/
def Universal (U V : Mat n) (B : Strategy m n) :=
  ∀ {q : Type} [Fintype q] (A : Matrix q (Slots m n) ℂ), OnUnits A →
    Transforms (emitted B U) (emitted B V) (homogeneous A U) (homogeneous A V)

theorem universal_repeated [Nonempty n] (m : ℕ) (hu : Uᴴ * U = 1) (hv : Vᴴ * V = 1) :
    ∃ B : Strategy m n, Universal U V B := by
  obtain ⟨P⟩ := choosePair hu hv
  obtain ⟨B,hB⟩ := parallel_overlap m P
  refine ⟨B,?_⟩
  intro q hq A h
  exact simulate (emitted_unit B hu) (emitted_unit B hv) (h _ hu) (h _ hv)
    (hB.trans_le (h.compare hu P))

/-- `total` is given by `A*C*Aᴴ`. -/
def total (A : Matrix q (Slots m n) ℂ) (C : Mat (Slots m n)) : Mat q := A*C*Aᴴ

omit [DecidableEq n] [Fintype q] in
lemma total_pure (A : Matrix q (Slots m n) ℂ) (U : Mat n) :
    total A (copies m (choiOp U)) =
      vecMulVec (homogeneous A U).ofLp (star (homogeneous A U).ofLp) := by
  rw [total,product_outer,mul_vecMulVec,vecMulVec_mul]
  simp only [homogeneous,WithLp.ofLp_toLp,star_mulVec]

omit [DecidableEq n] in
lemma total_norm (A : Matrix q (Slots m n) ℂ) (U : Mat n) :
    (total A (copies m (choiOp U))).trace = (↑(‖homogeneous A U‖^2) : ℂ) := by
  rw [total_pure,trace_vecMulVec,← GatePair.self,EuclideanSpace.inner_eq_star_dotProduct]

theorem on_units (h : ∀ X, Xᴴ * X = 1 → (total A (copies m (choiOp X))).trace = 1) :
    OnUnits A := by
  intro X hx
  apply to_norm
  rw [GatePair.self,← total_norm,h X hx]

end QuantumLearning.WordSpectral


end

end Papers.quantum_learning_and_measurement
