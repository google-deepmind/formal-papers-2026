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

public import Papers.quantum_learning_and_measurement.StopBridgeExpectedLimit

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

open Matrix UnitaryMemory QuantumLearning.CombFactor
open scoped Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator Kronecker InnerProductSpace
variable [DecidableEq D] {H : Y → Mat (Slots n D)} {A : X → D → ℕ}

open Transcript
variable {F : Mat D → Y → ℂ} {T : Y → ℝ} {ε η p q : ℝ}

/-- `pathAcceptance` is given by `accept (squareLaw (F V)) T`. -/
def pathAcceptance (F : Mat D → Y → ℂ) (T : Y → ℝ) (V : Mat D) := accept (squareLaw (F V)) T

/-- Fields of `PathTest` for the companion construction: `paths`, `read`. -/
structure PathTest (F : Mat D → Y → ℂ) (N : Y → ℕ) (T : Y → ℝ) : Prop where
  /-- `PathTest.paths` has type `pathModel F N`. -/
  paths : pathModel F N
  /-- `PathTest.read` has type `∀ y, T y ∈ Set.Icc (0:ℝ) 1`. -/
  read : ∀ y, T y ∈ Set.Icc (0:ℝ) 1

namespace PathTest
variable (h : PathTest F N T)
include h

theorem law (V : Mat D) (hv : Vᴴ * V = 1) : Law (squareLaw (F V)) :=
  ⟨fun _ => sq_nonneg _,h.paths.1 V hv⟩

theorem target : Law (squareLaw (F 1)) := h.law 1 (by simp)

theorem accepted : pathAcceptance F T 1 ∈ Set.Icc (0:ℝ) 1 :=
  h.target.accept_mem h.read

theorem decision (he : η ∈ Set.Ioo (0 : ℝ) 1) (ha : η ≤ pathAcceptance F T 1)
    (hq : ∀ V, qualifies ε V → pathAcceptance F T V ≤ η)
    (V : Mat D) (hv : qualifies ε V) :
    ENNReal.ofReal (binary (pathAcceptance F T 1) η) ≤ actualCost F V :=
  decision_lower h.target (h.law V hv.1) h.read he (hq V hv) ha

theorem arc (hd : 2 ≤ Fintype.card D) (he : 0 < ε) (he' : ε ≤ 1)
    (hr : η ∈ Set.Ioo (0 : ℝ) 1) (ha : η ≤ pathAcceptance F T 1)
    (hq : ∀ V, qualifies ε V → pathAcceptance F T V ≤ η) :
    (Fintype.card D:ℝ) * √(1-ε^2) / (π*ε) * binary (pathAcceptance F T 1) η ≤
      2 * calls (F 1) N :=
  h.paths.arc hd he he' (h.decision hr ha hq)

theorem price (ho : ordinary D ε) (hr : η ∈ Set.Ioo (0 : ℝ) 1)
    (ha : η ≤ pathAcceptance F T 1) (hq : ∀ V, qualifies ε V → pathAcceptance F T V ≤ η) :
    (Fintype.card D:ℝ) / (6*π*ε) * binary (pathAcceptance F T 1) η ≤ 2 * calls (F 1) N :=
  h.paths.budget.price (mul_nonneg (by norm_num) (calls_nonneg _ _)) ho
    (binary_nonneg h.accepted hr) (h.decision hr ha hq)

theorem perfect (ho : ordinary D ε) (hr : η ∈ Set.Ioo (0 : ℝ) 1)
    (ha : pathAcceptance F T 1 = 1) (hq : ∀ V, qualifies ε V → pathAcceptance F T V ≤ η) :
    (Fintype.card D:ℝ) / ε * log (1/η) ≤ 12*π * calls (F 1) N := by
  have hh := h.price ho hr (by rw [ha];exact hr.2.le) hq
  rw [ha,binary_perfect] at hh
  have he := ho.2.1
  field_simp at hh ⊢
  linarith

end PathTest
end Phase.Certification.Integrated
end

end Papers.quantum_learning_and_measurement
