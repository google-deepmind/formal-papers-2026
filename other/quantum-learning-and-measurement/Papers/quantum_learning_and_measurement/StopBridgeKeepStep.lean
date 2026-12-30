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

public import Papers.quantum_learning_and_measurement.StopBridgeKeep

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
variable {n q : Type} [Fintype n] [DecidableEq n] [Fintype q] [DecidableEq q]
  {W : Matrix (n × q) (Direction p) ℂ}
  {f : Params r → Mat n} {A : Option (Fin r) → Mat n}

theorem Keeps.next (hx : Keeps f m X) (hu : Sensor f A) (hw : Wᴴ * W = 1)
    (Q : H → Matrix (Direction p) (Direction t) ℝ)
    (P : H → B → Matrix (Direction s) (Direction p) ℝ)
    (hq : ∀ a, (Q a)ᵀ * Q a = 1) (hc : ∀ a, ∑ j, (P a j)ᵀ * P a j = 1) :
    Keeps f (m+1) (advance (controlledGate W f) Q P X) := by
  obtain ⟨R,hR,idle,M,hn,hm⟩ := hx
  have he : (encode (f 0) W)ᴴ * encode (f 0) W = 1 :=
    column_iso (inverse_tensor_isometry (hu.unitary 0)) hw
  have h1 := hn.through _ (fun w => real_isometry (hq w.1))
  have h2 := (h1.through _ (fun _ => he)).query
  have h3 := h2.split _ (fun _ => rebound_complete none hw)
  have h4 := h3.split _ (fun w => real_complete (hc w.1.1))
  have h5 := normal_reindex h4 (mergeHistory H R (Option (n × q)) B)
  refine ⟨_,_,(idle,none),_,h5,?_⟩
  rintro θ ⟨a,j⟩
  simp only [mergeHistory,Equiv.coe_fn_mk,rebound,← Matrix.mulVec_mulVec,pureWire_product,
    hm,advance,realAction,controlledGate]
  rw [← inside,outgoing,← Matrix.mulVec_mulVec,← Matrix.mulVec_mulVec]

theorem Controlled.keep (hx : Controlled (controlledGate W f) ks X)
    (hu : Sensor f A) (hw : Wᴴ * W = 1) :
    Keeps f ks.length X := by
  induction hx with
  | start _ hn => exact .start f hn
  | add _ Q P _ hq hc ih =>
    rw [List.length_append,List.length_singleton]
    exact ih.next hu hw Q P hq hc

end Phase.MemorySchedule
end

end Papers.quantum_learning_and_measurement
