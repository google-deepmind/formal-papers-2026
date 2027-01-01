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

public import Papers.quantum_learning_and_measurement.ResetBridgePredictPorts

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

/-- `Instrument` is given by `∀ X, proc V X → ∑ i, ((C i).push X).trace = 1`. -/
def Instrument (V : Submodule ℝ (Mat A)) (C : ∀ i, Operation A (K i)) :=
  ∀ X, proc V X → ∑ i, ((C i).push X).trace = 1

omit [Nonempty A] in
theorem Instrument.total (hc : Instrument V C) :
    tester V (∑ i, (C i).pull 1) := by
  refine ⟨Matrix.posSemidef_sum _ (fun i _ => (C i).pull_psd Matrix.PosSemidef.one),
    fun X hx => ?_⟩
  rw [trace_mul_comm,Matrix.sum_mul,trace_sum]
  simp only [← Operation.trace_push,hc X hx]

omit [Nonempty A] in
theorem Instrument.read (hc : Instrument V C)
    {J : ι → Type} [∀ i, Fintype (J i)] {E : ∀ i, J i → Mat (K i)}
    (hp : ∀ i, POVM (E i)) :
    single V (Σ i, J i) (fun z X => rp (E z.1 z.2) ((C z.1).push X)) := by
  refine ⟨fun z => (C z.1).pull (E z.1 z.2),
    fun z => (C z.1).pull_psd ((hp z.1).positive z.2),?_,?_⟩
  · simp only [Fintype.sum_sigma]
    have hs (i) : ∑ j, (C i).pull (E i j) = (C i).pull 1 := by
      rw [Operation.pull_sum,(hp i).total]
    exact (Finset.sum_congr rfl fun i _ => hs i).symm ▸ hc.total
  funext z X
  rw [rp,rp,Operation.pairing]

omit [Nonempty A] in
theorem Instrument.trace_bound (hc : Instrument V C) (hx : proc V X) (hy : proc V Y)
    (h : Accuracy (single V) X Y ε) :
    (∑ i, traceNorm ((C i).push Y - (C i).push X))/2 ≤ ε := by
  have hj (i) := ((C i).push_psd hy.1).isHermitian.sub ((C i).push_psd hx.1).isHermitian
  choose F T hf ht he ha using fun i => Testing.compressed_attained Matrix.PosSemidef.one (hj i)
  simp only [Testing.compressedNorm,CFC.sqrt_one,Matrix.one_mul,Matrix.mul_one,rp_sub] at ha
  let E (i) (j : Bool) := if j then F i else T i
  have hp (i) : POVM (E i) := by
    refine ⟨?_,by simpa [E] using he i⟩
    rintro (_|_)
    · exact ht i
    exact hf i
  have hb := h.total_variation (hc.read hp)
  simpa only [variation,Fintype.sum_sigma,Fintype.sum_bool,E,↓reduceIte,Bool.false_eq_true,ha]
    using hb

omit [Nonempty A] in
theorem channel_readable (C : Operation A G)
    (hc : ∀ X, proc V X → (C.push X).trace = 1) : Readable (single V) C.push := by
  intro Ω _ E hh
  refine ⟨fun y => C.pull (E y),fun y => C.pull_psd (hh.positive y),?_,?_⟩
  · rw [Operation.pull_sum,hh.total]
    exact ⟨C.pull_psd Matrix.PosSemidef.one,fun X hx => by
      rw [trace_mul_comm,← Operation.trace_push,hc _ hx]⟩
  funext y X
  rw [rp,rp,Operation.pairing]

end QuantumLearning.Reset.CalibrationDecisions

end

end Papers.quantum_learning_and_measurement
