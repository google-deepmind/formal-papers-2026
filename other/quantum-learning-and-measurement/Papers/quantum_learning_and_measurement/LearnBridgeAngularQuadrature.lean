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

public import Papers.quantum_learning_and_measurement.LearnBridgeExpectation

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Finite quadrature of the directional measurement

Arbitrary prescribed continuous scalar functions of the report are
preserved on every state by a fixed finite POVM. In particular the
laboratory can require exact means along a net and the test moments.
-/

open scoped ComplexOrder Matrix.Norms.L2Operator MatrixOrder
open Matrix Finset
noncomputable section
namespace QuantumLearning.Block.Learn

open MeasureTheory

variable {D : Type*} [Fintype D] [DecidableEq D] [Nonempty D]
  {t i : ℕ} {ι : Type*} [Fintype ι]

/-- Fields of `DirectionPiece` for finite quadrature of the directional measurement: `n`, `U`,
`E`, `pos`, `total`. -/
structure DirectionPiece (D : Type*) [Fintype D] [DecidableEq D] (t i : ℕ) where
  /-- `DirectionPiece.n` has type `ℕ`. -/
  n : ℕ
  /-- `DirectionPiece.U` has type `Fin n → CircleGrid D i`. -/
  U : Fin n → CircleGrid D i
  /-- `DirectionPiece.E` has type `Fin n → Mat (Fin t → D)`. -/
  E : Fin n → Mat (Fin t → D)
  /-- `DirectionPiece.pos` has type `∀ y, 0 ≤ E y`. -/
  pos : ∀ y, 0 ≤ E y
  /-- `DirectionPiece.total` has type `∑ y, E y = shell D t i`. -/
  total : ∑ y, E y = shell D t i

/-- `DirectionPiece.keeps` is given by `∑ y, f (angularReport t i (P.U y)) • P.E y = ∫ u, f
(angularReport t i u) • directionDensity t i u ∂surface D i`. -/
def DirectionPiece.keeps (P : DirectionPiece D t i) (f : Mat D → ℝ) :=
  ∑ y, f (angularReport t i (P.U y)) • P.E y =
    ∫ u, f (angularReport t i u) • directionDensity t i u ∂surface D i

omit [Fintype ι] in
theorem finite_piece [Finite ι] (t i : ℕ) (f : ι → Mat D → ℝ) (hf : ∀ j, Continuous (f j)) :
    ∃ P : DirectionPiece D t i, ∀ j, P.keeps (f j) := by
  let _ := Fintype.ofFinite ι
  let F : Option ι → CircleGrid D i → Mat (Fin t → D)
    | none => directionDensity t i
    | some j => fun u => f j (angularReport t i u) • directionDensity t i u
  have h : ∀ j, Integrable (F j) (surface D i) := by
    rintro (_ | j)
    · exact compact_int (directionDensity_continuous D t i)
    · exact compact_int (((hf j).comp (angularReport_continuous D t i)).smul
        (directionDensity_continuous D t i))
  obtain ⟨n, U, w, hw, he⟩ := joint_quadrature F h
  let P : DirectionPiece D t i :=
    { n := n, U := U, E := fun y => w y • directionDensity t i (U y)
      pos := fun y => smul_nonneg (hw y) (directionDensity_nonneg _ _ _)
      total := (he none).trans (directions_total D t i) }
  refine ⟨P, ?_⟩
  intro j
  exact Eq.trans (sum_congr rfl fun y _ => smul_comm _ _ _) (he (some j))

theorem DirectionPiece.eval (P : DirectionPiece D t i) {f : Mat D → ℝ}
    (hp : P.keeps f) (hf : Continuous f) (ρ : Mat D) :
    ∑ y, f (angularReport t i (P.U y)) * mass (P.E y) (copies t ρ) =
      ∫ u, angularWeight t i ρ u • f (angularReport t i u) ∂surface D i := by
  have h : Continuous (fun u => f (angularReport t i u) • directionDensity t i u) :=
    (hf.comp (angularReport_continuous D t i)).smul (directionDensity_continuous D t i)
  simp_rw [← mass_smul]
  rw [← mass_sum, hp, ← mass_integral (compact_int h)]
  exact integral_congr_ae (ae_of_all _ fun u => by
    dsimp only
    rw [mass_smul, smul_eq_mul, mul_comm]
    rfl)

variable {Ω : Type} [Fintype Ω]

/-- `Readout.Directional` is given by `∀ y, ∃ (i : Fin t) (u : CircleGrid D i), R.report y =
angularReport t i u`. -/
def Readout.Directional (R : Readout D t Ω) :=
  ∀ y, ∃ (i : Fin t) (u : CircleGrid D i), R.report y = angularReport t i u

/-- `Readout.matches` is given by `∀ ρ, Mixed ρ → ∑ y, f (R.report y) * R.prob ρ y = ∫ H, f H
∂reportLaw t ρ`. -/
def Readout.matches (R : Readout D t Ω) (f : Mat D → ℝ) :=
  ∀ ρ, Mixed ρ → ∑ y, f (R.report y) * R.prob ρ y = ∫ H, f H ∂reportLaw t ρ

omit [Fintype ι] in
theorem exact_readout [Finite ι] (ht : 0 < t) (f : ι → Mat D → ℝ) (hf : ∀ j, Continuous (f j)) :
    ∃ (Ω : Type) (_ : Fintype Ω) (R : Readout D t Ω),
      R.Directional ∧ ∀ j, R.matches (f j) := by
  let _ := Fintype.ofFinite ι
  choose A hA using fun i => finite_piece t i f hf
  let Y := Σ i : Fin t, Fin (A i.val).n
  let R : Readout D t Y :=
    { effect := fun y => (A y.1.val).E y.2
      report := fun y => angularReport t y.1.val ((A y.1.val).U y.2)
      positive := fun y => (A y.1.val).pos y.2
      total := by
        rw [Fintype.sum_sigma]
        simp_rw [DirectionPiece.total]
        rw [Fin.sum_univ_eq_sum_range (shell D t), shell_sum D ht]
      hermitian := fun y => angularReport_self _ _ _ }
  refine ⟨Y, inferInstance, R, fun y => ⟨y.1, (A y.1.val).U y.2, rfl⟩, ?_⟩
  intro j ρ hρ
  rw [reportLaw_integral t hρ (hf j), Fintype.sum_sigma,
    ← Fin.sum_univ_eq_sum_range (fun i => ∫ u, angularWeight t i ρ u •
      f j (angularReport t i u) ∂surface D i)]
  exact sum_congr rfl fun i _ => (A i.val).eval (hA i.val j) (hf j) ρ


end QuantumLearning.Block.Learn
end

end Papers.quantum_learning_and_measurement
