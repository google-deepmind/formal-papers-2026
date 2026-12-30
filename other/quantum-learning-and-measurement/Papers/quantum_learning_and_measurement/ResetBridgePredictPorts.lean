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

public import Papers.quantum_learning_and_measurement.ResetBridgePredictSingle

@[expose] public section

namespace Papers.quantum_learning_and_measurement
open Matrix _root_.Papers.quantum_learning_and_measurement.Phase
    _root_.Papers.quantum_learning_and_measurement.Phase.Metrology
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate Kronecker Topology
noncomputable section
namespace QuantumLearning.Reset.CalibrationDecisions
open QuantumLearning.StopBridge Precision Reuse

variable {A Ω α : Type} [Fintype A] [DecidableEq A] [Nonempty A] [Fintype Ω]
  [Fintype α] [DecidableEq α]
  {V : Submodule ℝ (Mat A)} {k n b m : ℕ}
  {P : Ω → Mat A → ℝ} {L : Set (List ℕ)} {X Y Z D : Mat A}
  {t w : ℝ} {d : Ω → ℝ}
open Reuse.Fit
variable {N R : ℕ} {ξ ε : ℝ}
open QuantumLearning.Block.Lower
variable {G : Type} [Fintype G] [DecidableEq G]
  {r : Mat A → ℝ} {δ η : ℝ}
  {B : Procedures (Mat A)} {Y' : Mat A → Mat G} {H : Ω → Mat A}
open QuantumLearning.CombFactor
variable {p : List Port} {g : Register} {x y : Sq p ℂ} {c c' : Circuit p} {z z' : ℂ}

/-- `terminal` is given by `Ports.normalizedWires T * x * (Ports.normalizedWires T)ᴴ`. -/
def terminal (T : Tester p g) (x : Sq p ℂ) :=
  Ports.normalizedWires T * x * (Ports.normalizedWires T)ᴴ

theorem terminal_eq (ho : outputDim p ≠ 0) (T : Tester p g) (c : Circuit p) (z : ℂ) :
    terminal T (c.scaled z) = T.run c z * (T.run c z)ᴴ :=
  Ports.output_eq T ho c z

theorem terminal_readable (ha : inputDim p ≠ 0) (ho : outputDim p ≠ 0) (T : Tester p g) :
    Readable (single (portSpace p)) (terminal T) := by
  intro Ω _ H hh
  obtain ⟨hp,ht⟩ := Ports.tester_output T ha ho hh.positive hh.total
  refine ⟨_,hp,ht,?_⟩
  funext y x
  rw [terminal,Ports.readout,rp,rp,← Matrix.mul_assoc (H y),trace_mul_cycle (H y)]
  simp only [Matrix.mul_assoc]

theorem realizable (ha : inputDim p ≠ 0) (ho : outputDim p ≠ 0)
    {Q : Ω → Sq p ℂ → ℝ} :
    single (portSpace p) Ω Q ↔
      ∃ (T : Tester p (history p)) (E : Ω → Sq p ℂ), POVM E ∧
        Q = fun y x => rp (E y) (terminal T x) := by
  constructor
  · rintro ⟨H,hp,ht,rfl⟩
    obtain ⟨T,E,hf,he,rfl⟩ := (Ports.tester_iff ha ho).mp ⟨hp,ht⟩
    refine ⟨T,E,⟨hf,he⟩,?_⟩
    funext y x
    change rp (Ports.readout T (E y)) x = _
    rw [terminal,Ports.readout,rp,rp,← Matrix.mul_assoc (E y),trace_mul_cycle (E y)]
    simp only [Matrix.mul_assoc]
  rintro ⟨T,E,hp,rfl⟩
  exact terminal_readable ha ho T Ω E hp

theorem physical_contrast (ha : inputDim p ≠ 0) (ho : outputDim p ≠ 0)
    (hx : proc (portSpace p) x) (hy : proc (portSpace p) y) :
    IsGreatest {d : ℝ | ∃ T : Tester p (history p),
      Block.Lower.traceNorm (terminal T y - terminal T x)/2 = d} (tAll (portSpace p) 1 x y) := by
  let _ := history_nonempty p ha ho
  have hv := portSpace_traceless p
  have hh := hy.1.isHermitian.sub hx.1.isHermitian
  constructor
  · obtain ⟨F,hf,he⟩ := (Testing.contrast_maximum hv hx hy).1
    obtain ⟨T,hT⟩ := Ports.filters ha ho hf
    exact ⟨T,by rw [terminal,terminal,← Matrix.sub_mul,← Matrix.mul_sub,
      Testing.output_invariant _ hh,hT]; exact he⟩
  rintro _ ⟨T,rfl⟩
  have hl : Accuracy (single (portSpace p)) x y (tAll (portSpace p) 1 x y) :=
    (single_iff hv hx hy).mpr le_rfl
  exact hl.quantum (terminal_readable ha ho T) ((hy.1.mul_mul_conjTranspose_same _).isHermitian.sub
    (hx.1.mul_mul_conjTranspose_same _).isHermitian)

end QuantumLearning.Reset.CalibrationDecisions

end

end Papers.quantum_learning_and_measurement
