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

public import Papers.quantum_learning_and_measurement.StopBridgeControllerPrice
public import Papers.quantum_learning_and_measurement.ResetBridgeRecordRecovery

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
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} {good : Ω → Prop}
  {C₀ I₀ : Ω → Type} [∀ x, Fintype (C₀ x)] [∀ x, DecidableEq (C₀ x)] [∀ x, Fintype (I₀ x)]
  {N₀ : ∀ x, I₀ x → Matrix (C₀ x) B ℂ} {G₀ : ∀ x, Reply D (C₀ x) n}

open QuantumLearning.Reset.Reuse
variable {t₀ : Set Ω}


/-- Fields of `Sector` for the companion construction: `op`, `positive`. -/
structure Sector (Ω B C : Type) [MeasurableSpace Ω] where
  /-- `Sector.op` has type `VectorMeasure Ω (Mat (C × B))`. -/
  op : VectorMeasure Ω (Mat (C × B))
  /-- `Sector.positive` has type `∀ t, MeasurableSet t → (op t).PosSemidef`. -/
  positive : ∀ t, MeasurableSet t → (op t).PosSemidef

namespace Sector

variable (M : Sector Ω B C)

/-- `size` is given by `Complex.reCLM.comp (Matrix.traceLinearMap (C × B) ℝ
ℂ).toContinuousLinearMap`. -/
def size : Mat (C × B) →L[ℝ] ℝ :=
  Complex.reCLM.comp (Matrix.traceLinearMap (C × B) ℝ ℂ).toContinuousLinearMap

omit [DecidableEq B] [DecidableEq C] in
theorem size_pos (ht : MeasurableSet t₀) : 0 ≤ size (M.op t₀) :=
  (Complex.nonneg_iff.mp (M.positive _ ht).trace_nonneg).1

/-- `mass` in the companion construction. -/
def mass : Measure Ω := Measure.ofMeasurable
  (fun t _ => ENNReal.ofReal (size (M.op t)))
  (by rw [M.op.empty,map_zero,ENNReal.ofReal_zero])
  (by
    intro f hm hd
    have h := (M.op.m_iUnion hm hd).mapL size
    rw [← h.tsum_eq,ENNReal.ofReal_tsum_of_nonneg (fun i => M.size_pos (hm i)) h.summable])

omit [DecidableEq B] [DecidableEq C] in
theorem mass_apply (ht : MeasurableSet t₀) :
    M.mass t₀ = ENNReal.ofReal (size (M.op t₀)) := Measure.ofMeasurable_apply _ ht

instance : IsFiniteMeasure M.mass :=
  ⟨by rw [M.mass_apply MeasurableSet.univ];exact ENNReal.ofReal_lt_top⟩

omit [DecidableEq B] [DecidableEq C] in
theorem effect_mass (ht : MeasurableSet t₀) :
    M.mass.real t₀ = (traceOut (M.op t₀)).trace.re := by
  classical
  rw [measureReal_def,M.mass_apply ht,ENNReal.toReal_ofReal (M.size_pos ht),foldTrace]
  rfl

omit [DecidableEq B] [DecidableEq C] in
theorem absolute (t : Set Ω) (ht : MeasurableSet t) (hz : M.mass t = 0) : M.op t = 0 := by
  classical
  have h := M.effect_mass ht
  rw [measureReal_def,hz,ENNReal.toReal_zero,foldTrace] at h
  exact (M.positive t ht).trace_eq_zero_iff.mp
    (Complex.ext h.symm (Complex.nonneg_iff.mp (M.positive t ht).trace_nonneg).2.symm)

theorem exists_density :
    ∃ F : Ω → Mat (C × B), Integrable F M.mass ∧ StronglyMeasurable F ∧
      (∀ x, (F x).PosSemidef) ∧
      ∀ t, MeasurableSet t → (∫ x in t, F x ∂M.mass) = M.op t :=
  Records.positive_matrix_density M.op M.absolute M.positive

end Sector
end Cuts
end Phase.Certification.Integrated
end

end Papers.quantum_learning_and_measurement
