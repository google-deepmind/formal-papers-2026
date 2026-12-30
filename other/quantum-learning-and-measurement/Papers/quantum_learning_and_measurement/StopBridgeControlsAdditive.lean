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

public import Papers.quantum_learning_and_measurement.StopBridgeControlsReadout

@[expose] public section

namespace Papers.quantum_learning_and_measurement
open Matrix Phase Phase.Metrology Finset MeasureTheory Filter
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate Kronecker Topology

noncomputable section
namespace QuantumLearning.StopBridge.Circle
namespace Controls
open WordFamily StopHull StopTail Prices MeasurablePolicy
open MeasurablePolicy.Schedules.Settings

variable {Ω α ι : Type} [Fintype Ω] [Fintype α] [DecidableEq α]
  {P : Ω → ℝ → ℝ} {W : Submodule ℝ (ℝ → ℝ)} {X : ℝ → Mat α}
  {n : ℕ} {G : Grid n} {B : Multiset ℕ} {flex : Bool}
  {β : Fin n → Type} [∀ i, Fintype (β i)] [∀ i, DecidableEq (β i)]
open Real
variable {d : ℝ → ℝ} {b ε : ℝ} {μ : ℝ → Measure ℝ}
variable {Q : Event → ℝ → ℝ}
/-- Fields of `Laws` for the companion construction: `positive`, `empty`, `sum`. -/
structure Laws (Q : Event → ℝ → ℝ) : Prop where
  /-- `Laws.positive` has type `∀ s x, 0 ≤ Q s x`. -/
  positive : ∀ s x, 0 ≤ Q s x
  /-- `Laws.empty` has type `∀ x, Q ⟨∅, MeasurableSet.empty⟩ x = 0`. -/
  empty : ∀ x, Q ⟨∅, MeasurableSet.empty⟩ x = 0
  /-- `Laws.sum` in the companion construction. -/
  sum : ∀ (s : ℕ → Set ℝ) (hm : ∀ n, MeasurableSet (s n)),
    Pairwise (Function.onFun Disjoint s) → ∀ x,
      HasSum (fun n => Q ⟨s n,hm n⟩ x) (Q ⟨⋃ n, s n,MeasurableSet.iUnion hm⟩ x)

theorem Meter.laws (H : Meter α) (hx : ∀ x, (X x).PosSemidef) : Laws (H.read X) := by
  refine ⟨fun s x => rp_nonneg (H.positive _ s.prop) (hx x),fun x => ?_,?_⟩
  · simp [Meter.read,rp]
  intro s hm hd x
  let L := (pairMap (X x)).toContinuousLinearMap
  have h := (H.outcome.m_iUnion hm hd).mapL L
  simp only [Meter.read,rp_comm _ (X x)]
  exact h

theorem Laws.join [Fintype ι] {R : ι → Event → ℝ → ℝ}
    (h : ∀ i, Laws (R i)) : Laws (marginal R) := by
  refine ⟨fun s x => sum_nonneg fun i _ => (h i).positive s x,fun x => ?_,?_⟩
  · simp only [marginal,(h _).empty,sum_const_zero]
  intro s hm hd x
  exact hasSum_sum (s:=univ) (f:=fun i n => R i ⟨s n,hm n⟩ x)
    (fun i _ => (h i).sum s hm hd x)

theorem Laws.mix [MeasurableSpace ι] {ν : Measure ι} {R : ι → Event → ℝ → ℝ}
    (h : ∀ᵐ i ∂ν, Laws (R i)) (hi : ∀ s x, Integrable (fun i => R i s x) ν) :
    Laws (Aggregate ν R) := by
  refine ⟨fun s x => integral_nonneg_of_ae (h.mono fun i hi => hi.positive s x),fun x => ?_,?_⟩
  · exact (integral_congr_ae (h.mono fun i hi => hi.empty x)).trans (integral_zero _ _)
  intro s hm hd x
  let U : Event := ⟨⋃ n, s n,MeasurableSet.iUnion hm⟩
  let F (n : ℕ) (i : ι) := R i ⟨s n,hm n⟩ x
  have ha : ∀ᵐ i ∂ν, HasSum (fun n => F n i) (R i U x) :=
    h.mono fun i hh => hh.sum s hm hd x
  refine hasSum_integral_of_dominated_convergence (F:=F) F
    (fun n => (hi _ _).aestronglyMeasurable) ?_ (ha.mono fun i hh => hh.summable)
    ((hi U x).congr (ha.mono (fun i hh => hh.tsum_eq.symm))) ha
  exact fun n => h.mono fun i hh => le_of_eq (Real.norm_of_nonneg (hh.positive _ _))

end Controls
end QuantumLearning.StopBridge.Circle
end

end Papers.quantum_learning_and_measurement
