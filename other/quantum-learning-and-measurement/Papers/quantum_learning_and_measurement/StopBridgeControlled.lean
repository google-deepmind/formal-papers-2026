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

public import Papers.quantum_learning_and_measurement.StopBridgeArrangement
public import Papers.quantum_learning_and_measurement.StopBridgeReplica
public import Papers.quantum_learning_and_measurement.UnitaryScore

@[expose] public section

namespace Papers.quantum_learning_and_measurement
open Matrix Finset Module
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate
  InnerProductSpace Kronecker
noncomputable section
namespace Phase.MemorySchedule
open Phase.VectorMemory

variable {p : ℕ}
open Phase.UnitaryMemory

open QuantumLearning.CombFactor

variable {r t s m : ℕ} {H B R : Type} [Fintype H] [Fintype B] [Fintype R]
  {ks : List ℕ} {K : MatrixPath p r} {D : Matrix (Fin p) (Fin r) ℝ}
  {X : H → Params r → Direction t → ℂ}

/-- `advance` is given by `realAction (P w.1 w.2) (fun θ => K θ *ᵥ realAction (Q w.1) (X w.1) θ)`.
-/
def advance (K : MatrixPath p r)
    (Q : H → Matrix (Direction p) (Direction t) ℝ)
    (P : H → B → Matrix (Direction s) (Direction p) ℝ)
    (X : H → Params r → Direction t → ℂ) (w : Branch H B) :=
  realAction (P w.1 w.2) (fun θ => K θ *ᵥ realAction (Q w.1) (X w.1) θ)

/-- Successful transfers of a filtered circuit. A cut of capacity k
carries at most k+1 levels. Histories and failure flags are classical. -/
inductive Controlled (K : MatrixPath p r) :
    List ℕ → {t : ℕ} → {H : Type} → [Fintype H] →
      (H → Params r → Direction t → ℂ) → Prop
  | start {H : Type} [Fintype H] (u : H → ℝ) (hn : ∑ a, u a^2 = 1) :
      Controlled K [] (t:=0) (fun a _ i => ((u a • basis none) i : ℝ))
  | add {ks : List ℕ} {k t s : ℕ} {H B : Type} [Fintype H] [Fintype B]
      {X : H → Params r → Direction t → ℂ}
      (old : Controlled K ks X)
      (Q : H → Matrix (Direction p) (Direction t) ℝ)
      (P : H → B → Matrix (Direction s) (Direction p) ℝ)
      (hs : s ≤ k)
      (hq : ∀ a, (Q a)ᵀ * Q a = 1)
      (hc : ∀ a, ∑ j, (P a j)ᵀ * P a j = 1) :
      Controlled K (ks ++ [k]) (advance K Q P X)

theorem Script.realize {u : H → ℝ} {b : H → Fin p → Direction t → ℝ}
    (h : Script p ks u b) (hk : Adapted K D) :
    ∃ X : H → Params r → Direction t → ℂ, Controlled K ks X ∧
      ∀ a, RealResponse D (X a) (u a • basis none) (b a) := by
  induction h with
  | start u hn =>
    refine ⟨_,Controlled.start u hn,fun a => ⟨fun _ => rfl,?_⟩⟩
    intro i j
    refine ⟨0,hasDerivAt_const _ _,?_⟩
    simp
  | @add ks k t s H B _ _ u b u' b' _ Q P hs hq hc he hv hd ih =>
    obtain ⟨X,hX,hx⟩ := ih
    refine ⟨_,hX.add Q P hs hq hc,?_⟩
    rintro ⟨a,j⟩
    have hq' := (hx a).fixed (Q a)
    rw [Matrix.mulVec_smul,he] at hq'
    have hp := (hq'.signal hk).fixed (P a j)
    simp only [hv,hd] at hp
    exact hp

end Phase.MemorySchedule
end

end Papers.quantum_learning_and_measurement
