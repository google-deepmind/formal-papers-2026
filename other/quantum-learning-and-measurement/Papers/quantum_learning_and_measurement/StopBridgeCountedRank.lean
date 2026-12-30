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

public import Papers.quantum_learning_and_measurement.StopBridgeCountedReduction

@[expose] public section

namespace Papers.quantum_learning_and_measurement
open Filter Metric MeasureTheory Real
open scoped Topology ComplexConjugate ENNReal
noncomputable section
namespace Phase.Certification.Integrated

variable {f g : ℂ → ℂ} {w z : ℂ} {r t a b : ℝ} {m n : ℕ}

open Finset
variable {X Y I D : Type} [Fintype X] [Fintype Y] [Fintype I] [Fintype D]
  {a₀ : Y → ℂ} {b₀ : X → Y → ℂ → ℂ} {N : Y → ℕ}

open Matrix UnitaryMemory
open QuantumLearning.CombFactor hiding Register
open scoped Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator Kronecker InnerProductSpace
variable [DecidableEq D] {H : Y → Mat (Slots n D)} {A : X → D → ℕ}


namespace Cuts

variable {B C E : Type} [Fintype B] [Fintype C] [Fintype E]
  [DecidableEq B] [DecidableEq C] [DecidableEq E]
  {q : X → ℝ} {v : X → Col D} {u : Col D} {W : Matrix (D × E) B ℂ}
  {c S R k ε η : ℝ}
open Transcript
variable {Z : Y → Type} [∀ y, Fintype (Z y)]
  {cap : ℕ} {F : Flow D B Y} {α : ℝ} {T : Y → ℝ}
variable {L : Run D Y} {G : ∀ y, Run D (Z y)}
open Sampling
variable {fresh : Bool} {s : ℝ} {J : Mat (D × D)} {P : Mat B}
  {A : Matrix C B ℂ} {M : I → Matrix C B ℂ} {L' : I → Type}
  [∀ i, Fintype (L' i)] [∀ i, DecidableEq (L' i)]

variable {R₁ R₂ : Reply D B n} {p : ℝ} {a : Col C}
  {K : Fin n → Mat (D × D)}
  {V : ∀ i, Matrix (L' i) B ℂ} {G' : ∀ i, Reply D (L' i) n}

open Operation

open QuantumLearning.Reset.Reuse

namespace Sequential
namespace Instruments

variable {I : Type} {B : Register} {C : I → Register}

namespace Atomic
variable {Y Z : Type} [Fintype Y] [Fintype Z]
  [DecidableEq Y] [DecidableEq Z]


/-- `matrix` is given by `project (Matrix.of fun a : Z × Y => fun _ : Unit => star (V a.1 a.2))`.
-/
def matrix (V : Matrix Z Y ℂ) :=
  project (Matrix.of fun a : Z × Y => fun _ : Unit => star (V a.1 a.2))

omit [Fintype Y] [Fintype Z] [DecidableEq Y] [DecidableEq Z] in
theorem entry (V : Matrix Z Y ℂ) (i j : Z × Y) :
    matrix V i j = star (V i.1 i.2) * V j.1 j.2 := by
  simp [matrix,project,Matrix.mul_apply]

omit [Fintype Y] [Fintype Z] [DecidableEq Y] [DecidableEq Z] in
theorem positive (V : Matrix Z Y ℂ) : (matrix V).PosSemidef :=
  posSemidef_self_mul_conjTranspose _

omit [Fintype Y] [DecidableEq Y] [DecidableEq Z] in
theorem effect (V : Matrix Z Y ℂ) :
    traceOut (matrix V) = Vᴴ * V := by
  ext i j
  simp only [traceOut,of_apply,entry,Matrix.mul_apply,conjTranspose_apply]

omit [Fintype Z] [DecidableEq Y] [DecidableEq Z] in
theorem forward (V : Matrix Z Y ℂ) (P : Mat Y) :
    Records.forward P (matrix V) = push V P := by
  ext i j
  simp only [Records.forward,LinearMap.coe_mk,AddHom.coe_mk,of_apply,entry,
    push,Matrix.mul_apply,conjTranspose_apply,Finset.sum_mul]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

/-- `sector` in the companion construction. -/
def sector (V : Matrix Z Y ℂ) : Sector Unit Y Z where
  op := VectorMeasure.dirac () (matrix V)
  positive s hs := by
    by_cases hx : () ∈ s
    · rw [VectorMeasure.dirac_apply_of_mem hs hx]
      exact positive V
    rw [VectorMeasure.dirac_apply_of_notMem hx]
    exact PosSemidef.zero

omit [Fintype Y] [Fintype Z] [DecidableEq Y] [DecidableEq Z] in
theorem univ (V : Matrix Z Y ℂ) :
    (sector V).op Set.univ = matrix V :=
  VectorMeasure.dirac_apply_of_mem MeasurableSet.univ (Set.mem_univ _)

end Atomic
end Instruments
end Sequential
end Cuts
end Phase.Certification.Integrated
end

end Papers.quantum_learning_and_measurement
