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

public import Papers.quantum_learning_and_measurement.ResetBridgePriorApproximate

@[expose] public section

namespace Papers.quantum_learning_and_measurement
open Matrix MeasureTheory Filter Set
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate Kronecker Topology
    ENNReal
noncomputable section
namespace QuantumLearning.Reset.CosinePrior
variable {κ Ω d D : Type} [Fintype κ] [DecidableEq κ] [Fintype Ω]
  [Fintype d] [DecidableEq d] [Fintype D] [DecidableEq D]
  {h B ε δ : ℝ}
open QuantumLearning.Block QuantumLearning.Block.Lower
variable {s : Split D d} {q : Coordinates d κ}
variable {W I : Type} [MeasurableSpace W] [Fintype I]
  {p : Mat d → Measure W} {L M : ℝ} {t : W → κ → ℝ}

theorem density_cont (s : Split D d) (q : Coordinates d κ) (h : ℝ) :
    Continuous (density s q h) := ((amp_cont _ _ _).pow 2).div_const _

theorem weighted_on_box (s : Split D d) (q : Coordinates d κ) (h : ℝ)
    {f : (κ → ℝ) → ℝ} (hf : ContinuousOn f (region s q h)) :
    IntegrableOn (fun x => density s q h x * f x) (box κ h) := by
  have hc := region_compact s q h
  have hi : IntegrableOn (fun x => density s q h x * f x) (region s q h) :=
    ContinuousOn.integrableOn_compact hc ((density_cont s q h).continuousOn.mul hf)
  have he := (integrable_indicator_iff hc.measurableSet).mpr hi
  refine he.integrableOn.congr_fun ?_ measurableSet_Icc
  intro x hx
  by_cases hh : amp s q h x = 0
  · simp [Set.indicator,density,hh]
  exact indicator_of_mem (show x ∈ region s q h from subset_closure ⟨hx,hh⟩) _

variable [Nonempty D]

theorem Measured.continuous (hp : Measured q p L) (hs : s.DoublesTrace)
    (hh : 0 < h) (hr : 2 * radius (Fintype.card D) h ≤ 1 / 2)
    (ht : Measurable t) (hb : ∀ y, t y ∈ box κ M) :
    ContinuousOn (measuredRisk q p t) (region s q h) := by
  rw [Metric.continuousOn_iff]
  intro x hx ε he
  obtain ⟨Ω,_,a,v,ha,hv⟩ := hp.approx ht hb h (show 0 < ε/4 by positivity)
  have he' (z : κ → ℝ) (hz : z ∈ region s q h) :
      |measuredRisk q p t z - risk q a v z| ≤ ε / 4 :=
    (hv z (region_box _ _ _ hz) (region_physical hs hh hr hz)).2
  obtain ⟨δ,hδ,hd⟩ := Metric.continuousAt_iff.mp
    ((risk_cont ha v).continuousAt (x := x)) (ε/4) (by positivity)
  refine ⟨δ,hδ,fun z hz hzl => ?_⟩
  have hsmall := hd hzl
  rw [Real.dist_eq] at hsmall ⊢
  rw [abs_lt] at hsmall ⊢
  have hx' := abs_le.mp (he' x hx)
  have hz' := abs_le.mp (he' z hz)
  constructor <;> linarith only [hx',hz',hsmall,he]

end QuantumLearning.Reset.CosinePrior

end

end Papers.quantum_learning_and_measurement
