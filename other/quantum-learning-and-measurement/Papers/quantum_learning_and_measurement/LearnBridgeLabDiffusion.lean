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

public import Papers.quantum_learning_and_measurement.LearnBridgeLabSensitivity

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Operational convergence to vacuum and vanishing uniformly local mass
-/

open MeasureTheory Filter Finset ProbabilityTheory
open scoped ENNReal Topology ComplexConjugate
noncomputable section
namespace QuantumLearning.Stationary
namespace Lab
open Control (Joint)
open Control.Joint (atom atom_norm)
open Control.Readout (Detector)
open Control.Feedback (Instrument)
open Control.Setting (send)
open Control.Cq (State Test Post release)
open Wick (Receiver)
open Wick.Readout (Budget Tuning Setup Levels)
open Wick.During (Program Recorded)
open Boson (Space vacuum transit Exposure Collected prepared)
variable {Ω Y : Type} [MeasurableSpace Ω] [MeasurableSpace Y]
    {I J : Type} [Fintype I] [DecidableEq I] [Fintype J]
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] [FiniteDimensional ℂ H]
    {X : Type} {ι : Type} [Fintype ι] {M G l b r : ℝ}
    {A : Budget ι G} {D : X → Spectrum ι M}
    {v : ∀ x, Joint (Space (D x).Space) H} {Q : X → State Ω I}
    {μ : X → Measure Ω} {ν : Measure Y} {n d : ℕ}

open Wick.During (operational operational_nonneg)
open Wick.Receiver (scale scale_nonneg)
open Spectrum
variable {P R : Spectrum ι M} {n : ℤ} {ε : ℝ}

theorem uniform_modes (G M : ℝ) (he : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ P R : Spectrum ι M,
      (∀ i j n, ‖P.mode i j n - R.mode i j n‖ ≤ δ) → distance G id P R ≤ ε := by
  have hc := scale_nonneg M G (show 1 ≤ 4 by decide)
  let t := ε/(scale 4 M G+1)
  have ht : 0 < t := by unfold t; positivity
  obtain ⟨δ,hd,hb⟩ := uniform_tolerance M (p := 4) (by decide) ht
  refine ⟨δ,hd,fun P R h => ?_⟩
  rw [distance_law]
  have hh : P.Close R 4 t := Close.of_uniform (by decide) hd.le hb h
  exact (Wick.During.operational_four (D := id) (x := P) (y := R) G hh (by decide) ht.le).trans
    ((mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) ht.le).trans_eq
      (mul_div_cancel₀ _ (by positivity)))

theorem diffuse (ι : Type) [Fintype ι] (G : ℝ) (hm : 0 ≤ M) (he : 0 < ε) :
    ∃ r δ : ℝ, 0 < r ∧ 0 < δ ∧ ∀ P : Spectrum ι M,
      (∀ w, P.ν.real (Set.Icc (w-r) (w+r)) ≤ δ) →
        distance G id P (Bands.vacuum ι hm) ≤ ε := by
  obtain ⟨a,ha,h⟩ := uniform_modes (ι := ι) G M he
  obtain ⟨r,hr,hb⟩ := radius M ha
  refine ⟨r,a/2,hr,half_pos ha,fun P hp => h _ _ ?_⟩
  intro i j n
  rw [vacuum_mode,sub_zero]
  exact (P.mode_le i j n).trans ((P.power_local n hr).trans
    ((add_le_add (hp _) hb).trans_eq (add_halves a)))

variable {U : Type*} {f : Filter U} {W : U → Spectrum ι M}

/-- `Diffuses` is given by `∀ ε > 0, ∀ᶠ t in f, ∀ w, (W t).ν.real (Set.Icc (w-r) (w+r)) ≤ ε`. -/
def Diffuses (f : Filter U) (W : U → Spectrum ι M) (r : ℝ) :=
  ∀ ε > 0, ∀ᶠ t in f, ∀ w, (W t).ν.real (Set.Icc (w-r) (w+r)) ≤ ε

theorem Diffuses.change (h : Diffuses f W r) (hr : 0 < r) (_hb : 0 < b) :
    Diffuses f W b := by
  intro ε he
  obtain ⟨S,_,hs⟩ := shifts hr b
  have hd : 0 < ε/(S.card + 1 : ℝ) := by positivity
  filter_upwards [h _ hd] with t ht
  intro w
  refine (measureReal_mono (μ := (W t).ν) (hs w) (measure_ne_top _ _)).trans
    ((measureReal_biUnion_finset_le _ _).trans ?_)
  refine (sum_le_sum (fun v _ => ht (w+v))).trans ?_
  rw [sum_const,nsmul_eq_mul]
  exact (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hd.le).trans_eq
    (mul_div_cancel₀ _ (by positivity))

theorem vacuum_iff [Nonempty ι] (hg : 0 < G) (hm : 0 ≤ M) (hr : 0 < r) :
    Tendsto (fun t => distance G id (W t) (Bands.vacuum ι hm)) f (𝓝 0) ↔ Diffuses f W r := by
  constructor
  · intro h
    obtain ⟨C,hC,hp⟩ := local_vacuum ι hg hm
    suffices hd : Diffuses f W 1 from hd.change zero_lt_one hr
    intro ε he
    filter_upwards [h.eventually (gt_mem_nhds (div_pos he hC))] with t ht
    intro w
    exact (hp _ _).trans ((mul_le_mul_of_nonneg_left (le_of_lt ht) hC.le).trans_eq
      (mul_div_cancel₀ _ hC.ne'))
  intro h
  refine Metric.tendsto_nhds.mpr fun ε he => ?_
  obtain ⟨b,δ,hb,hd,hp⟩ := diffuse ι G hm (half_pos he)
  filter_upwards [h.change hr hb _ hd] with t ht
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (show 0 ≤ distance G id (W t) (Bands.vacuum ι hm) from
    (geometry G id).nonneg (W t) (Bands.vacuum ι hm))]
  exact (hp _ ht).trans_lt (half_lt_self he)


end Lab
end QuantumLearning.Stationary
end

end Papers.quantum_learning_and_measurement
