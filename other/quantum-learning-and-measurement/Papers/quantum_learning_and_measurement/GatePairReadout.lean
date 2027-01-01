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

public import Papers.quantum_learning_and_measurement.GatePairCircuit
public import Papers.quantum_learning_and_measurement.GatePairStack

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Complete simulation of duration-tagged output maps

The final register at a stopping time is processed by a fixed isometry
that works for both hypotheses and all subsequent effects. For classical
records a projection reads the original outcome label. A dummy zero
operator permits empty or entirely forbidden outcome lists.
-/

open Matrix Phase Phase.UnitaryMemory QuantumLearning.CombFactor
open scoped Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate
  InnerProductSpace Kronecker

noncomputable section
namespace QuantumLearning.GatePair

/-- `pad` in complete simulation of duration-tagged output maps. -/
def pad {q r a : Type} (A : a → Matrix q r ℂ) : Option a → Matrix q r ℂ
  | none => 0
  | some j => A j

theorem pad_gram {q r a : Type} [Fintype q] [Fintype a] (A : a → Matrix q r ℂ) :
    (stack (pad A))ᴴ * stack (pad A) = ∑ k, (A k)ᴴ * A k := by
  simp [stack_gram,Fintype.sum_option,pad]

/-- Abbreviation for `Matrix (q × (Bool ⊕ Bool)) Bool ℂ`. -/
abbrev Recovery (q : Type) := Matrix (q × (Bool ⊕ Bool)) Bool ℂ

/-- `observed` is given by `⟪act R (G.state s),act (F ⊗ₖ (1 : Mat (Bool ⊕ Bool))) (act R (G.state
s))⟫_ℂ`. -/
def observed {q : Type} [Fintype q] (R : Recovery q) (G : Gram) (s : Bool) (F : Mat q) :=
  ⟪act R (G.state s),act (F ⊗ₖ (1 : Mat (Bool ⊕ Bool))) (act R (G.state s))⟫_ℂ

variable {L : ℕ} {n m : Fin L → Type}
    [∀ i, Fintype (n i)] [∀ i, DecidableEq (n i)] [∀ i, Fintype (m i)]
    {U : ∀ i, Gate (n i)} {T : ∀ t, Mat (Prefix n t)}
    {B : ∀ t, Matrix (m t) (Prefix n t) ℂ} {allowed : Fin L → Prop}
variable [∀ i, Nonempty (n i)] {a : Fin L → Type}
    [∀ t, Fintype (a t)] [∀ t, DecidableEq (a t)]

/-- `inputs` is given by `fun i => choiOp ((U i).select s)`. -/
def inputs (U : ∀ i, Gate (n i)) (s : Bool) := fun i => choiOp ((U i).select s)

/-- The adjoint applied to the identity is the only restriction on
the individual sets of Kraus operators. Every output observable is
reproduced without dividing by the probability of its duration. -/
theorem Test.kraus [∀ i, Nonempty (m i)]
    (h : Test allowed T) (A : ∀ t, a t → Matrix (m t) (Prefix n t) ℂ)
    (ha : ∀ t, ∑ k, (A t k)ᴴ * A t k = T t) (U : ∀ i, Gate (n i)) :
    ∃ p : Plan (angles U) allowed, Nonempty (Circuit U p) ∧
      ∀ t, ∃ R : Recovery (Option (a t) × m t), Rᴴ * R = 1 ∧
        ∀ (F : Mat (m t)) (s : Bool),
          observed R (p.stop t) s ((1 : Mat (Option (a t))) ⊗ₖ F) =
            ∑ k, (F * (A t k * product (inputs U s) t * (A t k)ᴴ)).trace := by
  classical
  let B := fun t => stack (pad (A t))
  have hb (t) : (B t)ᴴ * B t = T t := (pad_gram _).trans (ha t)
  obtain ⟨p,hp,hs⟩ := h.factor_simulation hb U
  refine ⟨p,hp,fun t => ?_⟩
  obtain ⟨R,hR,he⟩ := (hs t).readout
  refine ⟨R,hR,fun F s => ?_⟩
  rw [observed,he,output]
  unfold B
  rw [stack_response,← seed_outer,Fintype.sum_option]
  simp only [pad,Matrix.zero_mul,Matrix.mul_zero,trace_zero,zero_add]
  rfl

/-- A positive family of classical effects, normalized only on the full
sum over durations and records. -/
theorem classical (U : ∀ i, Gate (n i)) (H : ∀ t, a t → Mat (Prefix n t))
    (hh : ∀ t y, (H t y).PosSemidef)
    (hn : ∀ X : ∀ i, Mat (Site n i), (∀ i, Channel (X i)) →
      ∑ t, ∑ y, (H t y * product X t).trace = 1)
    (hz : ∀ t, ¬ allowed t → ∀ y, H t y = 0) :
    ∃ p : Plan (angles U) allowed, Nonempty (Circuit U p) ∧
      ∀ t, ∃ R : Recovery (Option (a t) × Prefix n t), Rᴴ * R = 1 ∧
        ∀ (y : a t) (s : Bool),
          observed R (p.stop t) s
            (diagonal (fun j => if j = some y then (1 : ℂ) else 0) ⊗ₖ (1 : Mat (Prefix n t))) =
          (H t y * product (inputs U s) t).trace := by
  let T := fun t => ∑ y, H t y
  have h : Test allowed T := by
    refine ⟨fun t => posSemidef_sum _ (fun y _ => hh t y),?_,?_⟩
    · intro X hx
      simpa only [T,Matrix.sum_mul,trace_sum] using hn X hx
    · exact fun t ht => Finset.sum_eq_zero fun y _ => hz t ht y
  let A := fun t y => CFC.sqrt (H t y)
  have ha (t) (y) : (A t y)ᴴ * A t y = H t y := by
    unfold A
    rw [(Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg (H t y))).isHermitian.eq]
    exact CFC.sqrt_mul_sqrt_self _ (hh t y).nonneg
  let B := fun t => stack (pad (A t))
  have hb (t) : (B t)ᴴ * B t = T t :=
    (pad_gram _).trans (Finset.sum_congr rfl (fun y _ => ha t y))
  obtain ⟨p,hp,hs⟩ := h.factor_simulation hb U
  refine ⟨p,hp,fun t => ?_⟩
  obtain ⟨R,hR,he⟩ := (hs t).readout
  refine ⟨R,hR,fun y s => ?_⟩
  rw [observed,he,output]
  unfold B
  rw [stack_label,← seed_outer,pad,ha]
  rfl

end QuantumLearning.GatePair

end

end Papers.quantum_learning_and_measurement
