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

public import Papers.quantum_learning_and_measurement.LearnBridgeRecordReduction

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# A fixed feedback policy preserves uniform convergence of vanishing tests

No common upper bound on the dimensions of all the continuations is needed.
-/

open Finset MeasureTheory
open scoped ENNReal
noncomputable section
namespace QuantumLearning.Control

open Mesh

variable {p q n m : ℕ} {T a δ : ℝ}

open LastTime
open scoped ComplexConjugate
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {G : Type} [NormedAddCommGroup G] [InnerProductSpace ℂ G]

open UniformSpace
open scoped TensorProduct
variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F]

open Probe Setting Joint
open Readout Volterra
namespace Feedback

open Filter ProbabilityTheory Calibration
open scoped Topology
universe u
variable {X : Type*} {Ω Y : Type} [MeasurableSpace Ω] [MeasurableSpace Y]
  {M : X → Device.{u} a} {ν : Measure Y} {μ : X → Measure Ω}
  {l b r : ℝ}
  [CompleteSpace H] [FiniteDimensional ℂ H]
  [CompleteSpace G] [FiniteDimensional ℂ G]
  {v : ∀ x, Joint (M x).E H}

omit [FiniteDimensional ℂ G] in
theorem terminal_dominated (S : Bath H 1) (D : Detector Ω H G)
    (h : l ≤ r) {c : ℝ} (hv : ∀ x, ‖v x‖ ^ 2 ≤ c) :
    Calibration.Dominated (fun x => D.localLaw (outgoing (M x).bath S l r (v x))) := by
  refine ⟨ENNReal.ofReal c • D.traceMeasure,⟨?_⟩,fun x => Measure.le_iff.mpr fun s hs => ?_⟩
  · rw [smul_apply,smul_eq_mul]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)
  rw [smul_apply,smul_eq_mul,D.trace_apply hs,Detector.local_apply _ _ hs,
    ← ENNReal.ofReal_mul ((sq_nonneg _).trans (hv x))]
  refine ENNReal.ofReal_le_ofReal ?_
  refine (pow_le_pow_left₀ (norm_nonneg _) ((send (D.branch s)).le_of_opNorm_le
    (send_le _) _) 2).trans ?_
  rw [mul_pow,outgoing_norm _ _ h,mul_comm]
  exact mul_le_mul (hv x) (Detector.opNorm_trace _ _) (sq_nonneg _)
    ((sq_nonneg _).trans (hv x))

theorem mix_vanishing (K : X → Kernel Y Ω) (h : ∀ y, Vanishing (fun x => K x y))
    {w : Y → ℝ} (hw : Integrable w ν)
    (hb : ∀ x y, K x y Set.univ ≤ ENNReal.ofReal (w y)) :
    Vanishing (fun x => K x ∘ₘ ν) := by
  intro z f hf hc hl
  let g : ℕ → Y → ℝ≥0∞ := fun n y => ∫⁻ t, f n t ∂K (z n) y
  have hg (n) : Measurable (g n) := (hf n).lintegral_kernel
  have hg' (n y) : g n y ≤ ENNReal.ofReal (w y) := by
    refine (lintegral_mono (μ := K (z n) y) (f := f n) (g := fun _ => 1)
      (hc n)).trans ?_
    simpa only [lintegral_const,one_mul] using hb (z n) y
  have he (n) : (∫⁻ t, f n t ∂(K (z n) ∘ₘ ν)) = ∫⁻ y, g n y ∂ν := by
    rw [Measure.comp_eq_comp_const_apply,Kernel.lintegral_comp _ _ _ (hf n)]
    rfl
  have hh := tendsto_lintegral_of_dominated_convergence
    (f := fun _ => 0) (μ := ν) (fun y => ENNReal.ofReal (w y)) hg
    (fun n => Eventually.of_forall (hg' n)) hw.lintegral_lt_top.ne
    (Eventually.of_forall fun y => h y z f hf hc hl)
  rw [lintegral_zero] at hh
  simp_rw [he]
  exact hh

theorem Tree.vanishing (h : Tree M r l v μ) {c : ℝ} (hv : ∀ x, ‖v x‖ ^ 2 ≤ c) :
    Vanishing μ := by
  induction h generalizing c with
  | endAt h v S D => exact (terminal_dominated S D h hv).vanishing
  | @branch H G _ _ _ _ _ _ _ _ l b hl hr v S Y _ ν _ I K tail ih =>
    have hb (x y) :
        ‖send (I.stack y) (outgoing (M x).bath S l b (v x))‖^2 ≤ I.weight y * c := by
      refine (I.le_weight _ y).trans ?_
      rw [outgoing_norm _ _ hl]
      exact mul_le_mul_of_nonneg_left (hv x) (sum_nonneg fun _ _ => sq_nonneg _)
    refine mix_vanishing K (fun y => ih y (fun x => hb x y))
      (I.weight_integrable.mul_const c) fun x y => ?_
    rw [(tail y).mass]
    exact ENNReal.ofReal_le_ofReal (hb x y)


end Feedback
end QuantumLearning.Control
end

end Papers.quantum_learning_and_measurement
