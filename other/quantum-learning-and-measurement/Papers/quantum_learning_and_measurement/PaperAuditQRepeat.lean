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

public import Papers.quantum_learning_and_measurement.WordDistanceExample
public import Papers.quantum_learning_and_measurement.WordBinaryNetwork
public import Papers.quantum_learning_and_measurement.ResetBridgeCombPOVM
public import Papers.quantum_learning_and_measurement.StreamProduct

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# The experiment to repeat in Theorem S9

A bound on the signed contrast alone does not identify either of the two laws.
Here the same laboratory testers, or the same two arms and phase, realize
both complete laws used in the Hellinger and decision bounds.
-/

noncomputable section
open Matrix Phase
open scoped Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate

namespace QuantumLearning.RepeatedReadout
open CombFactor WordBinary WordDistance WordFamily Reset.Ports

variable {ι : Type} {P : ι → List Port}
  {X Y : ∀ i, Sq (P i) ℂ}

section Fixed
variable [Fintype ι] [DecidableEq ι]

/-- `localLaw` is given by `∏ i, rp (E i (y i)) ((T i).run (c i) (z i) * ((T i).run (c i) (z
i))ᴴ)`. -/
def localLaw (T : ∀ i, Tester (P i) (history (P i)))
    (E : ∀ i, history (P i) → Sq (P i) ℂ)
    (c : ∀ i, Circuit (P i)) (z : ι → ℂ) (y : ∀ i, history (P i)) :=
  ∏ i, rp (E i (y i)) ((T i).run (c i) (z i) * ((T i).run (c i) (z i))ᴴ)

/-- `Implements` has type `Prop` in the experiment to repeat in Theorem S9. -/
def Implements (P : ι → List Port) (X Y : ∀ i, Sq (P i) ℂ) (d : Record) : Prop :=
  (∃ (T : ∀ i, Tester (P i) (history (P i))) (E : ∀ i, history (P i) → Sq (P i) ℂ),
    (∀ i y, (E i y).PosSemidef) ∧ (∀ i, ∑ y, E i y = 1) ∧
    ∀ (c c' : ∀ i, Circuit (P i)) (z z' : ι → ℂ),
      realizes P X c z → realizes P Y c' z' →
      d = ⟨∀ i, history (P i), inferInstance, localLaw T E c z, localLaw T E c' z'⟩) ∨
  (∃ (a b : ∀ i, Arm (P i)) (u : ℂ), u * conj u = 1 ∧
    ∀ (m : ℕ) (e : Fin m ≃ ι) (c c' : ∀ i, Circuit (P i)) (z z' : ι → ℂ),
      realizes P X c z → realizes P Y c' z' →
      d = ⟨Bool, inferInstance, toss (sequential e a b c z u),
        toss (sequential e a b c' z' u)⟩ ∧
      d = ⟨Bool, inferInstance, toss (parallel e a b c z u),
        toss (parallel e a b c' z' u)⟩)

theorem local_law (ho : ∀ i, outputDim (P i) ≠ 0)
    (hx : ∀ i, proc (portSpace (P i)) (X i))
    {G : ∀ i, history (P i) → Sq (P i) ℂ}
    (hg : ∀ i y, (G i y).PosSemidef)
    {T : ∀ i, Tester (P i) (history (P i))}
    {E : ∀ i, history (P i) → Sq (P i) ℂ}
    (he : ∀ i, G i = fun y => readout (T i) (E i y))
    {c : ∀ i, Circuit (P i)} {z : ι → ℂ} (hc : realizes P X c z) :
    sample X (Stream.independent G) = localLaw T E c z := by
  funext y
  unfold sample localLaw
  rw [Stream.independent_weight (fun i => (hx i).1) hg]
  exact Finset.prod_congr rfl fun i _ => by
    change rp (G i (y i)) (X i) = _
    rw [he i, ← hc.2 i]
    exact distribution _ _ (ho i) _ _

theorem bit_law {H K : Mat (∀ i, wiresOf P i)}
    (hx : ∀ i, proc (portSpace (P i)) (X i))
    (h : Stream.joint (spaces P) H K) :
    sample X (Stream.bitEffects H K) = toss (rp H (Stream.tensor X)) := by
  have hs := (sample_law (V := spaces P) hx h.bit_test.1 h.bit_test.2).2
  simp only [Fintype.sum_bool, sample, Stream.bitEffects, ↓reduceIte,
    Bool.false_eq_true] at hs
  funext y
  cases y
  · change rp K (Stream.tensor X) = 1 - rp H (Stream.tensor X)
    linarith only [hs]
  · rfl

theorem implement (ha : ∀ i, inputDim (P i) ≠ 0) (ho : ∀ i, outputDim (P i) ≠ 0)
    (hx : ∀ i, proc (portSpace (P i)) (X i)) (hy : ∀ i, proc (portSpace (P i)) (Y i))
    {d : Record} (h : Fixed (spaces P) X Y d) :
    Implements P X Y d := by
  rcases h with ⟨G,hg,ht,rfl⟩ | ⟨_,_,u,H,K,hb,rfl⟩
  · choose T E hE using fun i =>
      (tester_iff (F := G i) (ha i) (ho i)).mp ⟨hg i,ht i⟩
    refine Or.inl ⟨T,E,fun i => (hE i).1,fun i => (hE i).2.1,?_⟩
    intro c c' z z' hc hc'
    unfold pair
    rw [local_law ho hx hg (fun i => (hE i).2.2) hc,
      local_law ho hy hg (fun i => (hE i).2.2) hc']
  · obtain ⟨a,b,_,he⟩ := hb.realize ha ho
    refine Or.inr ⟨a,b,u,hb.unit,?_⟩
    intro m e c c' z z' hc hc'
    obtain ⟨hs,hp⟩ := he m e c z hc.1
    obtain ⟨hs',hp'⟩ := he m e c' z' hc'.1
    rw [funext hc.2] at hs
    rw [funext hc'.2] at hs'
    unfold pair
    rw [hp,hp',hs,hs',bit_law hx hb.valid,bit_law hy hb.valid]
    exact ⟨rfl,rfl⟩

end Fixed

variable [DecidableEq ι] {Ω : Type} [Fintype Ω] [Nonempty Ω]

/-- Fix the word, apparatus and two complete laws before the length,
the feedback competitor and the target error. -/
theorem fixed_confidence (slots : Ω → Finset ι)
    (ha : ∀ i, inputDim (P i) ≠ 0) (ho : ∀ i, outputDim (P i) ≠ 0)
    (hx : ∀ i, proc (portSpace (P i)) (X i)) (hy : ∀ i, proc (portSpace (P i)) (Y i)) :
    ∃ (w : Ω) (d : Record), d.valid ∧
      Implements (fun i : slots w => P i) (onWord (slots w) X) (onWord (slots w) Y) d ∧
      (∃ c, ∀ z, realizes (fun i : slots w => P i) (onWord (slots w) X) c z) ∧
      (∃ c, ∀ z, realizes (fun i : slots w => P i) (onWord (slots w) Y) c z) ∧
      ∀ (m : ℕ) (e : Record), Run (Wide slots (spaces P) X Y) m e →
        e.h ≤ 100*(d.copies m).h ∧
        ∀ ε ≤ (1/3:ℝ), e.err ≤ ε →
          (∀ k : ℕ, 7*m ≤ k → (1/2:ℝ)^k ≤ 2*ε → (d.copies (139*k)).err ≤ ε) ∧
          ((∀ b, Wide slots (spaces P) X Y b → 1/4 ≤ b.err) → (d.copies (973*m)).err ≤ ε) := by
  let _ : ∀ i, Nonempty (wiresOf P i) := fun i => history_nonempty _ (ha i) (ho i)
  obtain ⟨d,⟨w,hw⟩,hv,hr⟩ := every_confidence (V := spaces P) (X := X) (Y := Y)
    slots (fun i => portSpace_traceless _) hx hy
  exact ⟨w,d,hv,implement (P := fun i : slots w => P i)
    (X := onWord (slots w) X) (Y := onWord (slots w) Y)
      (fun i => ha i) (fun i => ho i) (fun i => hx i) (fun i => hy i) hw,
    realizes_exists (fun i => ha i) (fun i => ho i) (fun i => hx i),
    realizes_exists (fun i => ha i) (fun i => ho i) (fun i => hy i),hr⟩

end QuantumLearning.RepeatedReadout
end

end Papers.quantum_learning_and_measurement
