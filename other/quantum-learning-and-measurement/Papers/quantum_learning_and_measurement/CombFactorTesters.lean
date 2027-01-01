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

public import Papers.quantum_learning_and_measurement.CombFactorSynthesis
public import Papers.quantum_learning_and_measurement.CombFactorWires
public import Mathlib.LinearAlgebra.Matrix.PosDef

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Adaptive testers

A purified tester starts with the trivial register. At each turn it uses
an arbitrary isometry to supply the next input and retain a private register.
All preceding outputs are available to it. We compute its normalization
matrix, its trace and its action on an arbitrary deterministic response.
-/

noncomputable section
namespace QuantumLearning.CombFactor
open Matrix
open scoped Matrix ComplexOrder

/-- The final tester register is an index. Memory dimensions may vary
between turns, independently of those used by the device. -/
inductive Tester : List Port → Register → Type 1 where
  | start : Tester [] trivialReg
  | add {P : List Port} {G : Register} (p : Port) (E : Register) (old : Tester P G)
      (T : Matrix (p.input × E) G ℂ) (iso : Isometric T) :
      Tester (p :: P) (pairReg p.output E)

variable {P : List Port} {G : Register}

/-- Contract all tester wires, retaining the output and private memory. -/
def Tester.wires : {P : List Port} → {G : Register} →
    Tester P G → Matrix G (history P) ℂ
  | _, _, .start => 1
  | _, _, .add p _ old T _ => carry p.output (regroup (T * old.wires))

/-- `Tester.F` is given by `t.wiresᴴ * t.wires`. -/
def Tester.F (t : Tester P G) : Sq P ℂ := t.wiresᴴ * t.wires

theorem Tester.positive (t : Tester P G) : t.F.PosSemidef :=
  posSemidef_conjTranspose_mul_self t.wires

/-- Simulate the actual interleaved sequence of tester and device gates. -/
def Tester.run : {P : List Port} → {G : Register} →
    Tester P G → Circuit P → ℂ → Matrix G (history P) ℂ
  | _, _, .start, .start => fun _ => 1
  | _, _, .add _ _ old T _, .add _ pre U => fun z => interact (U z) T (old.run pre z)

/-- The state depends linearly on the device's purified amplitude. -/
theorem Tester.run_eq (t : Tester P G) (c : Circuit P) (z : ℂ) :
    t.run c z = t.wires * c.amplitude z := by
  induction t with
  | start =>
    cases c
    simp [run, wires, Circuit.amplitude]
  | add p E old T ht ih =>
    cases c with
    | add _ pre U =>
      simp only [run, ih, interact_eq, wires, Circuit.amplitude]

/-- The tester sees the same normalization matrix for two different
frequencies, including the off-diagonal overlap with the reference. -/
theorem Tester.pairing (t : Tester P G) (c : Circuit P) (z w : ℂ) :
    overlap (t.run c z) (t.run c w) =
      trace (t.F * c.amplitude w * (c.amplitude z)ᴴ) := by
  rw [run_eq, run_eq, overlap_test, F]

/-- Normalization uses only the trace constraints. It therefore holds
also for singular responses lacking invertible spectral factors. -/
theorem Tester.normalized (t : Tester P G) (J : Response P) (h : J.Causal)
    {z : ℂ} (hz : ‖z‖ = 1) : trace (t.F * J.top z) = 1 := by
  induction t with
  | start =>
    cases J
    simp [F, wires, Response.top, trace_one, trivialReg]
  | add p E old T ht ih =>
    cases J with
    | add _ pre M =>
      rw [Response.Causal] at h
      rw [F, wires, Response.top, normalization_step old.wires T ht _ _ (h.2 z hz)]
      exact ih pre h.1

/-- The common trace of tester normalizations is the product of output
dimensions. No assumption on the size of the retained register is needed. -/
theorem Tester.trace_F (t : Tester P G) :
    trace t.F = ↑(P.map (fun p => Fintype.card p.output)).prod := by
  induction t with
  | start => simp [F, wires, trace_one, trivialReg]
  | add p E old T ht ih =>
    rw [F, wires, carry_adjoint, carry_mul, carry, trace_kronecker, trace_one,
      ← overlap, overlap_regroup, overlap_iso T ht, overlap, ← F, ih]
    simp

/-- The constructed circuit produces a unit joint vector on every tester. -/
theorem Factors.unit_run {J : Response P} (f : Factors J) (h : J.Causal)
    (t : Tester P G) {z : ℂ} (hz : ‖z‖ = 1) :
    overlap (t.run f.synthesize z) (t.run f.synthesize z) = 1 := by
  rw [t.pairing, Matrix.mul_assoc, (f.realize h).2 z hz, t.normalized J h hz]

end QuantumLearning.CombFactor


end

end Papers.quantum_learning_and_measurement
