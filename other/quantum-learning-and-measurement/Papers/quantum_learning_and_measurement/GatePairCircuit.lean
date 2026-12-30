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

public import Papers.quantum_learning_and_measurement.GatePairComparison
public import Papers.quantum_learning_and_measurement.GatePairLower
public import Papers.quantum_learning_and_measurement.GatePairSplit

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Exact causal realization and simulation of positive block tests

At a call the encoder and decoder are fixed isometries. The decoder
returns one qubit and a disposable environment. A binary isometry on
that qubit produces the stopping and continuing components. Its output
on continuation is precisely the input specified for the next call.
-/

open Matrix Phase Phase.UnitaryMemory QuantumLearning.CombFactor
open scoped Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate
  InnerProductSpace Kronecker

noncomputable section
namespace QuantumLearning.GatePair

/-- Abbreviation for `Work n ⊕ Bool`. -/
abbrev Waste (n : Type) := Work n ⊕ Bool

/-- Fields of `Stage` for exact causal realization and simulation of positive block tests:
`encode`, `decode`, `split`, `input_iso`, `output_iso`, `label_iso`. -/
structure Stage (n : Type) [Fintype n] [DecidableEq n] where
  /-- `Stage.encode` has type `Matrix (Work n) Bool ℂ`. -/
  encode : Matrix (Work n) Bool ℂ
  /-- `Stage.decode` has type `Matrix (Bool × Waste n) (Work n) ℂ`. -/
  decode : Matrix (Bool × Waste n) (Work n) ℂ
  /-- `Stage.split` has type `Read`. -/
  split : Read
  /-- `Stage.input_iso` has type `encodeᴴ * encode = 1`. -/
  input_iso : encodeᴴ * encode = 1
  /-- `Stage.output_iso` has type `decodeᴴ * decode = 1`. -/
  output_iso : decodeᴴ * decode = 1
  /-- `Stage.label_iso` has type `splitᴴ * split = 1`. -/
  label_iso : splitᴴ * split = 1

section Local

variable {n : Type} [Fintype n] [DecidableEq n]

/-- Gate application and decoding before the classical duration readout. -/
def Stage.run (M : Stage n) (A : Mat n) (x : Ket Bool) :=
  act M.decode (act (extended A) (act M.encode x))

/-- `Stage.Realizes` is given by `∀ s, ∃ (z : Ket Bool) (e : Ket (Waste n)), ‖e‖ = 1 ∧ M.run
(U.select s) (G.state s) = tensorKet z e ∧ act M.split z = join (P.state s) (Q.state s)`. -/
def Stage.Realizes (M : Stage n) (U : Gate n) (G P Q : Gram) : Prop :=
  ∀ s, ∃ (z : Ket Bool) (e : Ket (Waste n)), ‖e‖ = 1 ∧
    M.run (U.select s) (G.state s) = tensorKet z e ∧
    act M.split z = join (P.state s) (Q.state s)

theorem assemble [Nonempty n] (U : Gate n) (G P Q : Gram) {R : Read}
    (hR : Rᴴ * R = 1)
    (hr : ∀ s, act R ((G.step U.angle).state s) = join (P.state s) (Q.state s)) :
    ∃ M : Stage n, M.split = R ∧ M.Realizes U G P Q := by
  obtain ⟨A,hA,he⟩ := U.attain G
  have h : Simulates (U.call A G) (G.step U.angle).state := by
    apply simulate
    rw [he,record,(G.step U.angle).code.pair_eq]
    exact Gram.Covers.refl _
  obtain ⟨D,e,hd,hen,he'⟩ := h
  exact ⟨⟨A,D,R,hA,hd,hR⟩,rfl,fun s => ⟨_,e s,hen s,he' s,hr s⟩⟩

end Local

variable {L : ℕ} {n m : Fin L → Type}
    [∀ i, Fintype (n i)] [∀ i, DecidableEq (n i)] [∀ i, Fintype (m i)]
    {U : ∀ i, Gate (n i)} {T : ∀ t, Mat (Prefix n t)}
    {B : ∀ t, Matrix (m t) (Prefix n t) ℂ} {allowed : Fin L → Prop}
variable [∀ i, Nonempty (n i)]

/-- All stages can be fixed before the first call. -/
structure Circuit (U : ∀ i, Gate (n i)) (p : Plan (angles U) allowed) where
  /-- `Circuit.stage` has type `∀ j, Stage (n j)`. -/
  stage : ∀ j, Stage (n j)
  /-- `Circuit.realizes` has type `∀ j, (stage j).Realizes (U j) (p.live j.castSucc) (p.stop j)
  (p.live j.succ)`. -/
  realizes : ∀ j, (stage j).Realizes (U j) (p.live j.castSucc) (p.stop j) (p.live j.succ)
  /-- `Circuit.forbidden` has type `∀ j, ¬ allowed j → (stage j).split = goOn`. -/
  forbidden : ∀ j, ¬ allowed j → (stage j).split = goOn
  /-- `Circuit.force` has type `∀ j, Final allowed j → (stage j).split = endNow`. -/
  force : ∀ j, Final allowed j → (stage j).split = endNow

theorem Plan.realizable (p : Plan (angles U) allowed) : Nonempty (Circuit U p) := by
  choose R hR hr hf hh using p.splitter
  choose M hM hm using fun j => assemble (U j) (p.live j.castSucc)
    (p.stop j) (p.live j.succ) (hR j) (hr j)
  exact ⟨⟨M,hm,fun j hj => (hM j).trans (hf j hj),fun j hj => (hM j).trans (hh j hj)⟩⟩

/-- Every duration output of the original test is recovered by a
fixed final isometry and a partial trace, for both assignments. -/
theorem Test.factor_simulation [∀ i, Nonempty (m i)]
    (h : Test allowed T) (hb : ∀ t, (B t)ᴴ * B t = T t) (U : ∀ i, Gate (n i)) :
    ∃ p : Plan (angles U) allowed, Nonempty (Circuit U p) ∧
      ∀ j, Simulates (p.stop j).state (fun s => output B (fun i => (U i).select s) j) := by
  classical
  obtain ⟨p,hp⟩ := h.simulated hb U
  refine ⟨p,p.realizable,fun j => simulate ?_⟩
  rw [record,(p.stop j).code.pair_eq]
  exact hp j

theorem Test.canonical (h : Test allowed T) (U : ∀ i, Gate (n i)) :
    ∃ p : Plan (angles U) allowed, Nonempty (Circuit U p) ∧
      ∀ j, Simulates (p.stop j).state (fun s =>
        output (fun t => CFC.sqrt (T t)) (fun i => (U i).select s) j) := by
  apply h.factor_simulation _ U
  intro t
  rw [(Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg (T t))).isHermitian.eq]
  exact CFC.sqrt_mul_sqrt_self _ (h.positive t).nonneg

end QuantumLearning.GatePair

end

end Papers.quantum_learning_and_measurement
