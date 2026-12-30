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

public import Papers.quantum_learning_and_measurement.ResetBridgePredictInstrument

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
variable {ι : Type} [Fintype ι] {K : ι → Type} [∀ i, Fintype (K i)] [∀ i, DecidableEq (K i)]
  {C : ∀ i, Operation A (K i)} {φ : ι → Mat A →ₗ[ℂ] Mat G}

omit [Nonempty A] [Fintype ι] in
omit [DecidableEq A] [DecidableEq G] [Fintype G] in
theorem represent_cp [Finite G] (hp : ∀ i, Block.Last.CP (φ i)) :
    ∃ C : ι → Operation A G, ∀ i X, (C i).push X = φ i X := by
  classical
  let _ := Fintype.ofFinite G
  choose D hd using fun i => (hp i).kraus
  exact ⟨fun i => ⟨_,inferInstance,D i⟩,fun i X => (hd i X).symm⟩

omit [Nonempty A] in
theorem completely_positive (hp : ∀ i, Block.Last.CP (φ i))
    (ht : ∀ X, proc V X → ∑ i, (φ i X).trace = 1)
    (hx : proc V X) (hy : proc V Y) (h : Accuracy (single V) X Y ε) :
    (∑ i, traceNorm (φ i (Y-X)))/2 ≤ ε := by
  obtain ⟨C,he⟩ := represent_cp hp
  have hc : Instrument V C := fun X hx => by simp only [he,ht X hx]
  simpa only [map_sub,he] using hc.trace_bound hx hy h

open QuantumLearning.CombFactor

theorem port_instrument {p : List Port} (hi : inputDim p ≠ 0) (ho : outputDim p ≠ 0)
    {φ : ι → Sq p ℂ →ₗ[ℂ] Mat G} (hφ : Ports.Instrument (Ports.Causal p) φ)
    {x y : Sq p ℂ} (hx : proc (portSpace p) x) (hy : proc (portSpace p) y)
    (ht : tAll (portSpace p) 1 x y ≤ ε) :
    (∑ i, Block.Lower.traceNorm (φ i (y-x)))/2 ≤ ε := by
  let _ := history_nonempty p hi ho
  exact completely_positive hφ.1
    (fun x he => hφ.2 x ((Ports.Causal.iff_affine hi ho).mpr he))
    hx hy ((single_iff (portSpace_traceless p) hx hy).mpr ht)

theorem port_output {p : List Port} (hi : inputDim p ≠ 0) (ho : outputDim p ≠ 0)
    {g : Register} (T : Tester p g) {x y : Sq p ℂ}
    (hx : proc (portSpace p) x) (hy : proc (portSpace p) y)
    (ht : tAll (portSpace p) 1 x y ≤ ε) :
    Block.Lower.traceNorm (terminal T y - terminal T x)/2 ≤ ε := by
  let _ := history_nonempty p hi ho
  have h := (single_iff (portSpace_traceless p) hx hy).mpr ht
  exact h.quantum (terminal_readable hi ho T) ((hy.1.mul_mul_conjTranspose_same _).isHermitian.sub
    (hx.1.mul_mul_conjTranspose_same _).isHermitian)

end QuantumLearning.Reset.CalibrationDecisions

end

end Papers.quantum_learning_and_measurement
