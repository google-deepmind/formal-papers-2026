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

public import Papers.quantum_learning_and_measurement.ResetBridgeGram

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Compactness of the feasible stopping paths and declared subfamily
-/

open Matrix Phase Phase.UnitaryMemory QuantumLearning.CombFactor
open scoped Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate
  InnerProductSpace Kronecker

noncomputable section
namespace QuantumLearning.GatePair


variable {L : ℕ} {γ : Fin L → Angle} {allowed : Fin L → Prop}

lemma closed_all {X I : Type} [TopologicalSpace X] {p : I → X → Prop}
    (h : ∀ i, IsClosed {x | p i x}) : IsClosed {x | ∀ i, p i x} := by
  rw [Set.ofPred_forall]
  exact isClosed_iInter h

lemma closed_imp {X : Type} [TopologicalSpace X] {p : X → Prop} {P : Prop}
    (h : IsClosed {x | p x}) : IsClosed {x | P → p x} := by
  by_cases he : P
  · simpa [he] using h
  simp [he]

namespace Plan

/-- `data` is given by `(p.live,p.stop)`. -/
def data (p : Plan γ allowed) := (p.live,p.stop)

instance : TopologicalSpace (Plan γ allowed) :=
  TopologicalSpace.induced (data (γ := γ) (allowed := allowed)) inferInstance

theorem inducing : Topology.IsInducing (data (γ := γ) (allowed := allowed)) := ⟨rfl⟩

theorem continuous_stop (j : Fin L) : Continuous (fun p : Plan γ allowed => p.stop j) :=
  (continuous_apply j).comp inducing.continuous.snd

theorem compact (γ : Fin L → Angle) (allowed : Fin L → Prop) :
    IsCompact (Set.univ : Set (Plan γ allowed)) := by
  rw [inducing.isCompact_iff]
  let K := {g : Gram | g.mass ≤ 2}
  have hk : IsCompact K := Gram.compact_mass 2
  let B := {v : Fin (L+1) → Gram | ∀ i, v i ∈ K} ×ˢ
    {f : Fin L → Gram | ∀ i, f i ∈ K}
  have hb : IsCompact B :=
    (isCompact_pi_infinite (fun _ => hk)).prod (isCompact_pi_infinite fun _ => hk)
  apply hb.of_isClosed_subset
  · let S := {p : (Fin (L+1) → Gram) × (Fin L → Gram) | p.1 0 = Gram.fresh} ∩
      {p | p.1 (Fin.last L) = 0} ∩
      {p | ∀ i : Fin L, ((p.1 i.castSucc).step (γ i)).Split (p.2 i) (p.1 i.succ)} ∩
      {p | ∀ i, ¬ allowed i → p.2 i = 0}
    have he : data '' (Set.univ : Set (Plan γ allowed)) = S := by
      ext p
      constructor
      · rintro ⟨p,_,rfl⟩
        exact ⟨⟨⟨p.first,p.last⟩,p.split⟩,p.forbidden⟩
      · intro h
        exact ⟨⟨p.1,p.2,h.1.1.1,h.1.1.2,h.1.2,h.2⟩,Set.mem_univ _,rfl⟩
    rw [he]
    refine IsClosed.inter (IsClosed.inter (IsClosed.inter ?_ ?_) ?_) ?_
    · exact isClosed_eq ((continuous_apply _).comp continuous_fst) continuous_const
    · exact isClosed_eq ((continuous_apply _).comp continuous_fst) continuous_const
    · exact closed_all fun i => Gram.split_closed
        ((Gram.continuous_step (γ i)).comp ((continuous_apply i.castSucc).comp continuous_fst))
        ((continuous_apply i).comp continuous_snd) ((continuous_apply i.succ).comp continuous_fst)
    · exact closed_all fun i => closed_imp
        (isClosed_eq ((continuous_apply i).comp continuous_snd) continuous_const)
  · rintro _ ⟨p,_,rfl⟩
    have h {G : Gram} (h : G.a ≤ 1 ∧ G.b ≤ 1) : G ∈ K := by
      change G.a + G.b ≤ 2
      linarith [h.1,h.2]
    exact ⟨fun i => h (p.live_bound i),fun i => h (p.stop_bound i)⟩

instance : CompactSpace (Plan γ allowed) := ⟨compact γ allowed⟩

lemma restriction_closed (γ : Fin L → Angle) (allowed : Fin L → Prop) (d : Bool) :
    IsClosed {p : Plan γ allowed | Restrict d allowed p.stop} := by
  by_cases hd : d = true
  · let S := fun t : {i // allowed i} => {p : Plan γ allowed | Only p.stop t.val}
    have he : {p : Plan γ allowed | Restrict d allowed p.stop} = ⋃ t, S t := by
      ext p
      rw [Set.mem_iUnion]
      exact ⟨fun h => let ⟨t,ht,h'⟩ := h hd; ⟨⟨t,ht⟩,h'⟩,
        fun ⟨t,h⟩ _ => ⟨_,t.property,h⟩⟩
    rw [he]
    exact isClosed_iUnion_of_finite fun _ => closed_all fun i =>
      closed_imp (isClosed_eq (continuous_stop i) continuous_const)
  simp [Restrict,hd]

lemma branch_mass (p : Plan γ allowed) (G : Gram) (i : Fin L) :
    (G.schur (p.stop i)).mass ≤ G.mass :=
  (Finset.single_le_sum (f := fun j => (G.schur (p.stop j)).mass)
    (fun _ _ => Gram.mass_nonneg _) (Finset.mem_univ i)).trans_eq (p.mass_sum G)

end Plan
end QuantumLearning.GatePair

end

end Papers.quantum_learning_and_measurement
