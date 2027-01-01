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

public import Papers.quantum_learning_and_measurement.ResetBridgeRenewFlattened

@[expose] public section

namespace Papers.quantum_learning_and_measurement
open Matrix _root_.Papers.quantum_learning_and_measurement.Phase
    _root_.Papers.quantum_learning_and_measurement.Phase.Metrology
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate Kronecker Topology
noncomputable section
namespace QuantumLearning.Reset.Renewal
open QuantumLearning.StopBridge Precision Reuse

variable {A Ω α : Type} [Fintype A] [DecidableEq A] [Fintype Ω]
  [Fintype α] [DecidableEq α]
  {V : Submodule ℝ (Mat A)} {k n b m : ℕ}
  {P : Ω → Mat A → ℝ} {L : Set (List ℕ)} {X Y Z D : Mat A}
  {t w : ℝ} {d : Ω → ℝ}
open Dyadic
variable {β κ ι : Type} [Fintype β] [DecidableEq β] [Fintype κ] [DecidableEq κ] [Fintype ι]
  {U : Mat A → Mat α}

open Declared

theorem flatten (h : Stopped V id Ω L U P) (hs : Schedules m L) :
    Flattened V m U P := by
  induction h generalizing m with
  | measure X hl hh =>
    have hm : m = 0 := (hs.total [] hl).symm
    subst m
    exact Flattened.measure hh X
  | @process α ι _ _ _ β _ _ C L X P hc _ ih =>
    refine Flattened.stack (B := β) (k := fun _ => m)
      (W := fun i => (C i).push ∘ X) (fun i => alongside (C i) (Fin m → A))
      (fun i => ih i hs) (fun i x => alongside_push (C i) (X x) _) ?_
    intro Z S hS
    exact ⟨fun i => (C i).push Z,fun _ => S,fun _ => hS,preserve hc Z,
      fun i => alongside_push (C i) Z _⟩
  | @step α ι _ _ _ β _ _ depth C L X P hc hl _ ih =>
    have hpm := fun i => permitted hs (hl i)
    choose T he using fun i => extension α (C i) (hpm i).2.1
    refine Flattened.stack (B := fun i => α × β i) (k := fun i => m-depth i)
      (W := fun i x => X x ⊗ₖ output depth C id i x) T
      (fun i => ih i (hpm i).2.2) (fun i x => he i (X x) (fun _ => x)) ?_
    intro Z S hS
    refine ⟨fun i => Z ⊗ₖ (C i).push (tape (depth i) S),fun i j => S (depth i+j),
      fun i j => hS _,?_,fun i => he i Z S⟩
    simp only [trace_kronecker,← Finset.mul_sum,hc S hS,_root_.mul_one]

theorem Future.test (h : Future V L P) (hs : Schedules m L) : tests V id m Ω P := by
  obtain ⟨α,_,_,ρ,hρ,ht,h⟩ := h
  obtain ⟨H,hp,hn,he⟩ := flatten h hs
  refine ⟨fun y => removeLeft (H y) ρ,fun y => removeLeft_psd (hp y) hρ,?_,?_⟩
  · intro Y hY
    simp only [Matrix.sum_mul,trace_sum,removeLeft_pair]
    have hw : tape m (feed 1 0 Y) = Phase.tensor Y := by
      unfold tape
      congr 1
      funext i
      simpa only [zero_add] using feed_inside 1 0 Y i
    rw [← hw,hn ρ _ (feed_valid (proc_one V) 0 hY),ht]
  · funext y X
    rw [← he y X]
    simp only [outcomes,rp,removeLeft_pair,id_eq]

end QuantumLearning.Reset.Renewal

end

end Papers.quantum_learning_and_measurement
