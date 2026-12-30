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

public import Papers.quantum_learning_and_measurement.ResetBridgeRenewSingleTest

@[expose] public section

namespace Papers.quantum_learning_and_measurement
open Matrix _root_.Papers.quantum_learning_and_measurement.Phase
    _root_.Papers.quantum_learning_and_measurement.Phase.Metrology
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate Kronecker Topology
noncomputable section
namespace QuantumLearning.Reset.Renewal
open QuantumLearning.StopBridge Precision Reuse

variable {A Ω α : Type} [Fintype A] [DecidableEq A] [Nonempty A] [Fintype Ω]
  [Fintype α] [DecidableEq α]
  {V : Submodule ℝ (Mat A)} {k n b m : ℕ}
  {P : Ω → Mat A → ℝ} {L : Set (List ℕ)} {X Y Z D : Mat A}
  {t w : ℝ} {d : Ω → ℝ}
open Reuse.Fit
variable {N R : ℕ} {ξ ε : ℝ}
open Reuse.Compete MeasureTheory
variable {M : ℝ → Mat A} {l : List ℕ} {r : Mat A → ℝ}

open Reuse.Records

omit [Nonempty A] in
theorem detect (V : Submodule ℝ (Mat A)) (m : ℕ) :
    ∃ (ι : Type) (_ : Fintype ι) (f : ι → Mat A), (∀ i, proc V (f i)) ∧
      ∀ {Ω : Type} [Fintype Ω] {P Q : Ω → Mat A → ℝ}, tests V id m Ω P →
        tests V id m Ω Q → (∀ i y, P y (f i) = Q y (f i)) →
        ∀ y X, proc V X → P y X = Q y X := by
  classical
  let W : Set (Mat (Fin m → A)) := {T | ∃ X, proc V X ∧ T = copies m X}
  obtain ⟨B,hB,he,hl⟩ := exists_linearIndependent ℝ W
  let _ := hl.finite
  choose f hf hs using fun b : B =>
    (show ∃ X, proc V X ∧ b.val = copies m X from hB b.prop)
  refine ⟨B,Fintype.ofFinite _,f,hf,?_⟩
  rintro Ω _ _ _ ⟨H,_,_,rfl⟩ ⟨K,_,_,rfl⟩ ht y X hx
  have hn : Submodule.span ℝ W ≤ LinearMap.ker (pairMap (H y) - pairMap (K y)) := by
    rw [← he,Submodule.span_le]
    intro b hb
    rw [show b = _ from hs ⟨b,hb⟩]
    exact sub_eq_zero.mpr (ht ⟨b,hb⟩ y)
  have hw : copies m X ∈ W := ⟨X,hx,rfl⟩
  exact sub_eq_zero.mp (hn (Submodule.subset_span hw))

omit [Nonempty A] in
theorem Broad.finite (h : Broad V L P) (hs : Schedules m L) :
    ∃ Q, Future V L Q ∧ ∀ y X, proc V X → Q y X = P y X := by
  obtain ⟨ι,_,f,hf,hd⟩ := detect V m
  obtain ⟨Q,hq,he⟩ := h.reduce hs f hf
  refine ⟨_,hq,fun y X hx => ?_⟩
  let g : Option ι → Mat A := fun i => i.elim X f
  have hg : ∀ i, proc V (g i) := by
    rintro (_|i)
    · exact hx
    exact hf i
  obtain ⟨Q',hq',he'⟩ := h.reduce hs g hg
  have ht := hd (hq.test hs) (hq'.test hs)
    (fun i ω => (he i ω).trans (he' (some i) ω).symm)
  exact (ht y X hx).trans (he' none y)

omit [Nonempty A] in
theorem Broad.test (h : Broad V L P) (hs : Schedules m L) :
    ∃ Q, tests V id m Ω Q ∧ ∀ y X, proc V X → Q y X = P y X := by
  obtain ⟨Q,hq,he⟩ := h.finite hs
  exact ⟨_,hq.test hs,he⟩

end QuantumLearning.Reset.Renewal

end

end Papers.quantum_learning_and_measurement
