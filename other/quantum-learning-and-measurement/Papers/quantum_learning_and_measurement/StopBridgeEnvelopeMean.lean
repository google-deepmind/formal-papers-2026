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

public import Papers.quantum_learning_and_measurement.StopBridgeEnvelope

@[expose] public section

namespace Papers.quantum_learning_and_measurement
open Filter Metric MeasureTheory Real
open scoped Topology ComplexConjugate ENNReal
noncomputable section
namespace Phase.Certification.Integrated

variable {f g : ℂ → ℂ} {w z : ℂ} {r t a b : ℝ} {m n : ℕ}

open Finset
variable {X Y I D : Type} [Fintype X] [Fintype Y] [Fintype I] [Fintype D]
  {a₀ : Y → ℂ} {b₀ : X → Y → ℂ → ℂ} {N : Y → ℕ}

open Matrix UnitaryMemory QuantumLearning.CombFactor
open scoped Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator Kronecker InnerProductSpace
variable [DecidableEq D] {H : Y → Mat (Slots n D)} {A : X → D → ℕ}

open Transcript
variable {F : Mat D → Y → ℂ} {T : Y → ℝ} {ε η p q : ℝ}

namespace Envelope
variable {a₁ b₁ : Y → ℂ} {Q : Y → ℝ} {k : ℝ} {G : Y → ℂ → ℂ}


/-- `Lower` is given by `∃ Q : Y → ℝ, Law Q ∧ (∀ y, ‖G y z‖^2 ≤ Q y) ∧ ENNReal.ofReal k ≤
divergence (squareLaw A) Q`. -/
def Lower (A : Y → ℂ) (G : Y → ℂ → ℂ) (k : ℝ) (z : ℂ) :=
  ∃ Q : Y → ℝ, Law Q ∧ (∀ y, ‖G y z‖^2 ≤ Q y) ∧
    ENNReal.ofReal k ≤ divergence (squareLaw A) Q

theorem Lower.restrict (ha : Law (squareLaw a₁)) (hl : Lower a₁ G k z)
    (hs : ∀ y, a₁ y ≠ 0 → G y z ≠ 0) :
    k ≤ majorant a₁ (fun y => G y z) := by
  obtain ⟨_,hq,hg,hk⟩ := hl
  exact lower ha hq hg hs hk

theorem mean {K : ℝ} (ha : Law (squareLaw a₁))
    (hg : ∀ y, inside (G y)) (hw : w ∈ closedBall (0 : ℂ) 1)
    (hn : ∀ y, a₁ y ≠ 0 → G y w ≠ 0)
    (ha₀ : 0 ≤ a) (hb : b ≤ 2 * π) (hab : a < b)
    (hl : ∀ t ∈ Set.Ioc a b, Lower a₁ G k (circle t))
    (hu : ∀ y, a₁ y ≠ 0 →
        (b - a) * log ‖a₁ y‖ - (∫ t in Set.Ioc a b, log ‖G y (circle t)‖) ≤
          (b - a) * K * N y) :
    k ≤ 2 * K * calls a₁ N := by
  let μ := volume.restrict (Set.Ioc a b)
  have hm : μ ≤ angles := Measure.restrict_mono (Set.Ioc_subset_Ioc ha₀ hb) le_rfl
  have hi (y : Y) : Integrable (fun t => log ‖G y (circle t)‖) μ := by
    have hi' : Integrable (fun t => log ‖G y (circle t)‖) angles :=
      (hg y).log_integrable.1
    exact hi'.mono_measure hm
  have hz : ∀ᵐ t ∂μ, ∀ y, a₁ y ≠ 0 → G y (circle t) ≠ 0 := by
    apply ae_all_iff.mpr
    intro y
    by_cases hy : a₁ y = 0
    · simp [hy]
    filter_upwards [ae_mono hm (Local.boundary_nonzero (hg y) hw (hn y hy))] with t ht
    exact fun _ => ht
  have hlow : ∀ᵐ t ∂μ, k ≤ majorant a₁ (fun y => G y (circle t)) := by
    filter_upwards [hz,ae_restrict_mem measurableSet_Ioc] with t ht hm'
    exact (hl t hm').restrict ha ht
  have hy (y : Y) (_ : y ∈ univ) :
      Integrable (fun t => ‖a₁ y‖^2 * (2 * (log ‖a₁ y‖ - log ‖G y (circle t)‖))) μ :=
    (((integrable_const _).sub (hi y)).const_mul _).const_mul _
  have hc (s : ℝ) : (∫ _t, s ∂μ) = (b-a)*s := by
    rw [show μ = volume.restrict (Set.Ioc a b) from rfl,setIntegral_const,
      volume_real_Ioc,max_eq_left (sub_nonneg.mpr hab.le),smul_eq_mul]
  apply le_of_mul_le_mul_left _ (sub_pos.mpr hab)
  rw [← hc k]
  refine (integral_mono_ae (integrable_const _) (integrable_finsetSum _ hy) hlow).trans ?_
  rw [integral_finsetSum _ hy,calls,Finset.mul_sum,Finset.mul_sum]
  refine sum_le_sum fun y _ => ?_
  rw [integral_const_mul,integral_const_mul,integral_sub (integrable_const _) (hi y),hc,
    squareLaw]
  by_cases he : a₁ y = 0
  · simp [he]
  exact le_of_eq_of_le (by ring : _ =
    (‖a₁ y‖^2 * 2) * ((b-a)*log ‖a₁ y‖ - (∫ t, log ‖G y (circle t)‖ ∂μ)))
    ((mul_le_mul_of_nonneg_left (hu y he) (by positivity)).trans_eq (by ring))

end Envelope
end Phase.Certification.Integrated
end

end Papers.quantum_learning_and_measurement
