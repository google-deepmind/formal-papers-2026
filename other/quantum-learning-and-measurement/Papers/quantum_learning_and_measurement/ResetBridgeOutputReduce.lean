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

public import Papers.quantum_learning_and_measurement.ResetBridgeOutputBroad

@[expose] public section

namespace Papers.quantum_learning_and_measurement
open Matrix Finset Module MeasureTheory Filter
open QuantumLearning.CombFactor hiding traceNorm
open scoped Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate
  InnerProductSpace Kronecker Topology
noncomputable section
namespace QuantumLearning.Reset.Output
open _root_.Papers.quantum_learning_and_measurement.Phase
    _root_.Papers.quantum_learning_and_measurement.Phase.UnitaryMemory
    _root_.Papers.quantum_learning_and_measurement.Phase.Operations
  _root_.Papers.quantum_learning_and_measurement.Phase.EchoMemory

variable {n a b d h e r ω ι κ : Type} [Fintype n] [DecidableEq n]
  [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
  [Fintype d] [DecidableEq d] [Fintype h] [DecidableEq h] [Fintype e] [DecidableEq e]
  [Fintype r] [DecidableEq r] [Fintype ω] [Fintype ι] [Fintype κ]
  {m p budget : ℕ} {f : (Fin p → ℝ) → Mat n} {A : Axis p → Mat n}
  {N : Matrix (b × e) a ℂ} {D : Fin p → Operation a b} {Φ : Operation n a}
  {Y : Images p a (b × e)} {K : Matrix (b × h) (Slots m n × a) ℂ}
variable {R : Paths n a b ω m} {Q : Fin m → Mat n}
variable {cap : ℕ → ℕ}
variable {W : Type} [MeasurableSpace W] {μ : Measure W} [IsProbabilityMeasure μ]
  {L : Action n a b ι} {P : W → Action n a b ι}
variable {S : Schedule n a b m}

omit [Fintype κ] in
theorem Broad.reduce [Finite κ] (hs : Broad n b cap S) (z : κ → Fin m → Mat n) :
    ∃ (ω : Type) (_ : Fintype ω) (R : Paths n a b ω m), Layout n b cap R ∧
      ∀ i, result R (z i) = S (z i) := by
  let _ := Fintype.ofFinite κ
  classical
  induction hs with
  | finish hp hi he => exact one hp hi he z _
  | @step cap a d W ι _ _ _ _ _ _ μ _ m P F S hd hp hf hi he ih =>
    choose η hη R hr hl using fun y => ih y (fun i => Fin.tail (z i))
    let g := fun y i => follow P F (z i) y
    obtain ⟨k,x,w,hw,hx,hg⟩ := hp.cubature (g := g) fun i => hi _
    refine ⟨_,_,hang P R x w,.step hd hx (fun i => hr (x i.1)),fun i => ?_⟩
    rw [result_sample P R x hw,he,← hg i]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [follow,hl]
    rfl


theorem detecting (n : Type) [Fintype n] [DecidableEq n] (m : ℕ) :
    ∃ (κ : Type) (_ : Fintype κ) (z : κ → Fin m → Mat n),
    ∀ (a b : Type) [Fintype a] [DecidableEq a] [Fintype b] (cap : ℕ → ℕ)
      (ω η : Type) [Fintype ω] [Fintype η] (R : Paths n a b ω m) (L : Paths n a b η m),
      Layout n b cap R → Layout n b cap L →
      (∀ i, result R (z i) = result L (z i)) → result R = result L := by
  classical
  let T := fun Q : Fin m → Mat n => tensor (fun j => choiOp (Q j))
  obtain ⟨B,hB,he,hl⟩ := exists_linearIndependent ℂ (Set.range T)
  let _ := hl.finite
  choose z hz using fun i : B => (show ∃ u, T u = i.val from hB i.prop)
  refine ⟨B,Fintype.ofFinite _,z,?_⟩
  intro a b _ _ _ cap ω η _ _ R L hr hL ht
  have hu (Q) : transfer R (T Q) = result R Q :=
    (transfer_pure (hr.runs (bounded _ _)) Q).trans (picture_paths _)
  have hv (Q) : transfer L (T Q) = result L Q :=
    (transfer_pure (hL.runs (bounded _ _)) Q).trans (picture_paths _)
  have hn : Submodule.span ℂ (Set.range T) ≤ LinearMap.ker (transfer R - transfer L) := by
    rw [← he,Submodule.span_le]
    intro t h
    rw [← show T (z ⟨t,h⟩) = t from hz _]
    exact sub_eq_zero.mpr ((hu _).trans ((ht _).trans (hv _).symm))
  funext Q
  rw [← hu,← hv]
  exact sub_eq_zero.mp (hn (Submodule.subset_span (Set.mem_range_self Q)))

end QuantumLearning.Reset.Output

end

end Papers.quantum_learning_and_measurement
