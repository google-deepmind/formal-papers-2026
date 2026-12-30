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

public import Papers.quantum_learning_and_measurement.ResetBridgeOutputCutOpen

@[expose] public section

namespace Papers.quantum_learning_and_measurement
open Matrix Finset Module MeasureTheory Filter
open QuantumLearning.CombFactor hiding traceNorm
open scoped Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate
  InnerProductSpace Kronecker Topology
noncomputable section
namespace QuantumLearning.Reset.Output
open _root_.Papers.quantum_learning_and_measurement.Phase
    _root_.Papers.quantum_learning_and_measurement.Phase.UnitaryMemory
    _root_.Papers.quantum_learning_and_measurement.Phase.Operations
  _root_.Papers.quantum_learning_and_measurement.Phase.EchoMemory

variable {n a b d h e r ω ι κ : Type} [Fintype n] [DecidableEq n]
  [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
  [Fintype d] [DecidableEq d] [Fintype h] [DecidableEq h] [Fintype e] [DecidableEq e]
  [Fintype r] [DecidableEq r] [Fintype ω] [Fintype ι] [Fintype κ]
  {m p budget : ℕ} {f : (Fin p → ℝ) → Mat n} {A : Axis p → Mat n}
  {N : Matrix (b × e) a ℂ} {D : Fin p → Operation a b} {Φ : Operation n a}
  {Y : Images p a (b × e)} {K : Matrix (b × h) (Slots m n × a) ℂ}
variable {R : Paths n a b ω m} {Q : Fin m → Mat n}
variable {cap : ℕ → ℕ}
open EchoMemory.Probes
variable {C : Mat n} {H : ι → Mat n} {u : ι ↪ Fin p}
variable {S : Schedule n a (a × n × n) m}

/-- `Internal` is given by `∀ j, j+1 < m → cap j ≤ budget`. -/
def Internal (budget m : ℕ) (cap : ℕ → ℕ) := ∀ j, j+1 < m → cap j ≤ budget

omit [DecidableEq b] in
theorem Layout.internal_runs [ha : Nonempty a] (hr : Layout n b cap R)
    (hb : Internal budget m cap) : Runs n b budget R := by
  revert ha
  induction hr with
  | finish hL => intro; exact .finish hL
  | @step cap a d ω _ _ _ _ _ η _ m L F hd hL hF ih =>
    intro
    obtain ⟨⟨x⟩,hd'⟩ := stage_live hL
    have hm := (hF x).positive
    exact .step (hd.trans (hb 0 (by omega))) hL fun x =>
      ih x fun j hj => hb (j+1) (by omega)

variable [Nonempty a] [DecidableEq ι]

theorem internal_robust [Nonempty ι] (hs : Suitable C H) (u : ι ↪ Fin p)
    (hr : Broad n (a × n × n) cap S) (hb : Internal budget m cap) :
    let P := attach a C
    let W := Probes.directions a C H
    let F := responseAt S (sensor u H)
    let r := evaluation P P (F 0)
    let τ := deficit P W budget
    r ∈ Set.Icc (0 : ℝ) 1 ∧
    ((Fintype.card a * (Fintype.card ι + 1) - budget : ℕ) : ℝ) /
      (2 * Fintype.card a) ≤ τ ∧
    localScore P W u F ≤ (m : ℝ) * Fintype.card ι - 1/2 * ((m : ℝ)-1) * r * τ +
      m * Real.sqrt (2 * (1-r) * Fintype.card ι) := by
  obtain ⟨ω,_,R,hR,rfl⟩ := hr.finite
  exact hs.robust u (hR.internal_runs hb)

end QuantumLearning.Reset.Output

end

end Papers.quantum_learning_and_measurement
