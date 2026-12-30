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

public import Papers.quantum_learning_and_measurement.ResetBridgeFitFailure

@[expose] public section

namespace Papers.quantum_learning_and_measurement
open Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate
open _root_.Papers.quantum_learning_and_measurement.Phase
    _root_.Papers.quantum_learning_and_measurement.Phase.Metrology

noncomputable section
namespace QuantumLearning.Reset


namespace Reuse
open QuantumLearning.StopBridge

variable {n : Type} [Fintype n] [DecidableEq n] [Nonempty n]
variable {V : Submodule ℝ (Mat n)} {X Y D C Z : Mat n}
variable {t w : ℝ} {m k b : ℕ}

namespace Fit

variable {Ω : Type} [Fintype Ω] {H : Ω → Mat n} {f : Ω → ℝ}
variable {h η ξ : ℝ}

variable {α β γ ι : Type} {R N M : ℕ}


open QuantumLearning.CombFactor

/-- Abbreviation for `Circuit P → ℂ → (α → ℝ) → ℝ`. -/
abbrev Instrument (P : List Port) (α : Type) :=
  Circuit P → ℂ → (α → ℝ) → ℝ

/-- Procedure in the companion construction. -/
inductive Procedure (P : List Port) (R : ℕ) :
    {α : Type} → ℕ → Instrument P α → Prop
  | pure {α : Type} (a : α) : Procedure P R 0 (fun _ _ g => g a)
  | single {Ω : Type} [Fintype Ω] (T : Tester P (history P)) (E : Ω → Sq P ℂ)
      (hr : 0 < R) (hp : ∀ i, (E i).PosSemidef) (ht : (∑ i, E i) = 1) :
      Procedure P R 1 (fun c s g => ∑ i, observed T (E i) c s * g i)
  | coherent {m : ℕ} (a b : Arm P) (E : Bit → Qub)
      (hm : 0 < m) (hr : m ≤ R) (hp : ∀ i, (E i).PosSemidef) (ht : (∑ i, E i) = 1) :
      Procedure P R m (fun c s g =>
        ∑ i, (trace (E i * repeatControl (branchPair a b c s) m)).re * g i)
  | chain {α β : Type} {N M : ℕ} {p : Instrument P α} {q : α → Instrument P β}
      (hp : Procedure P R N p) (hq : ∀ a, Procedure P R M (q a)) :
      Procedure P R (N + M) (fun c s g => p c s (fun a => q a c s g))
  | cap {α : Type} {N M : ℕ} {p : Instrument P α}
      (hp : Procedure P R N p) (h : N ≤ M) : Procedure P R M p

theorem Lab.implement {P : List Port} {p : Eval (history P) α}
    (ha : inputDim P ≠ 0) (ho : outputDim P ≠ 0)
    (hp : Lab (portSpace P) R N p) :
    ∃ q, Procedure P R N q ∧
      ∀ (c : Circuit P) (s : ℂ), c.ValidAt s → q c s = p (c.scaled s) := by
  induction hp with
  | pure a => exact ⟨_,.pure a,fun _ _ _ => rfl⟩
  | @single Ω _ H hr hh ht =>
    have : Nonempty Ω := by
      by_contra! he
      have h := ht.trace
      simp at h
    obtain ⟨T,E,hE,hs,he⟩ := causal_receiver ha ho hh ht
    refine ⟨_,.single T E hr hE hs,fun c s _ => ?_⟩
    simp only [he]
    rfl
  | @coherent m Z hm hr hz =>
    obtain ⟨a,b,he⟩ := read_physical ha ho hz
    refine ⟨_,.coherent a b quadrant hm hr quadrant_povm.1 quadrant_povm.2,
      fun c s hc => ?_⟩
    simp only [he c s hc]
    rfl
  | chain _ _ ih ih' =>
    obtain ⟨u,hu,he⟩ := ih
    choose v hv hv' using ih'
    refine ⟨_,.chain hu hv,fun c s hc => ?_⟩
    simp only [he c s hc,fun a => hv' a c s hc]
    rfl
  | cap _ h ih =>
    obtain ⟨u,hu,he⟩ := ih
    exact ⟨u,hu.cap h,he⟩

end Fit
end Reuse
end QuantumLearning.Reset

end

end Papers.quantum_learning_and_measurement
