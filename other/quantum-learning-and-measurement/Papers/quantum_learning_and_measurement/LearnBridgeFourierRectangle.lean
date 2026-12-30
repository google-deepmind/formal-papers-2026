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

public import Papers.quantum_learning_and_measurement.LearnBridgeLocalPair

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Local inequality for a covariance given by its absolutely convergent tapered series
-/

open MeasureTheory Filter Finset
open scoped ENNReal Topology ComplexConjugate Real
noncomputable section
namespace QuantumLearning.Stationary

variable {x y t s w v : ℝ} {m n : ℤ}
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  {a b c : ℝ} {I J : Set ℝ} {f g : ℝ → E}

open Bessel
namespace Dual

variable {p : ℕ} {d u r : ℝ} {q : ℤ → ℂ}
variable {F : ℝ → ℂ} {M : ℝ}

/-- Fields of `Expansion` for local inequality for a covariance given by its absolutely convergent
tapered series: `continuous`, `bounded`, `summable`, `series`. -/
structure Expansion (F : ℝ → ℂ) (q : ℤ → ℂ) (M : ℝ) : Prop where
  /-- `Expansion.continuous` has type `Continuous F`. -/
  continuous : Continuous F
  /-- `Expansion.bounded` has type `∀ t, ‖F t‖ ≤ M`. -/
  bounded : ∀ t, ‖F t‖ ≤ M
  /-- `Expansion.summable` has type `Summable q`. -/
  summable : Summable q
  /-- `Expansion.series` has type `∀ t ∈ lags, HasSum (fun n => q n * tone (-n) t) (damped F
  t)`. -/
  series : ∀ t ∈ lags, HasSum (fun n => q n * tone (-n) t) (damped F t)

theorem Expansion.nonneg (h : Expansion F q M) : 0 ≤ M :=
  (norm_nonneg _).trans (h.bounded 0)

theorem bounded_integral {α β : Type*} [Countable β] [MeasurableSpace α]
    {B : Set α} {μ : Measure α} {g : β → α → ℂ} {f : α → ℂ} {w : β → ℝ}
    (hb : MeasurableSet B) (hf : μ B ≠ ∞) (hw : Summable w)
    (hg : ∀ i, IntegrableOn (g i) B μ) (h : ∀ x ∈ B, ∀ i, ‖g i x‖ ≤ w i)
    (hs : ∀ x ∈ B, HasSum (fun i => g i x) (f x)) :
    HasSum (fun i => ∫ x in B, g i x ∂μ) (∫ x in B, f x ∂μ) :=
  hasSum_integral_of_dominated_convergence (fun i _ => w i)
    (fun i => (hg i).aestronglyMeasurable)
    (fun i => (ae_restrict_mem hb).mono fun x hx => h x hx i)
    (Eventually.of_forall fun _ => hw) (integrableOn_const hf)
    ((ae_restrict_mem hb).mono hs)

theorem lag_inside {t s : ℝ} (ht : t ∈ time) (hs : s ∈ time) : t-s ∈ lags := by
  obtain ⟨ht₀,ht₁⟩ := ht
  obtain ⟨hs₀,hs₁⟩ := hs
  constructor <;> linarith

theorem expansion_integral (hF : Expansion F q M) (h : Test I f a) (k : Test J g b) :
    HasSum (fun i : ℤ => q i * ∫ z in I ×ˢ J, pairing (tone (-i)) f g z)
      (∫ z in I ×ˢ J, pairing (damped F) f g z) := by
  simp_rw [← integral_const_mul]
  have hf : volume (I ×ˢ J) ≠ ∞ := by
    change (volume.prod volume) _ ≠ ∞
    rw [Measure.prod_prod]
    exact ENNReal.mul_ne_top h.finite k.finite
  refine bounded_integral (h.measurable.prod k.measurable) hf
    (hF.summable.norm.mul_right (a*b)) (fun i => ?_) (fun z hz i => ?_) (fun z hz => ?_)
  · simp_rw [entry]
    exact Integrable.const_mul (prod_int (coeff_int h i) (coeff_int k i)) _
  · rw [norm_mul,pairing,norm_mul,tone_norm,one_mul]
    exact mul_le_mul_of_nonneg_left ((norm_inner_le_norm _ _).trans
      (mul_le_mul (h.limited _ hz.1) (k.limited _ hz.2) (norm_nonneg _) h.nonneg))
      (norm_nonneg _)
  · simp only [pairing,← mul_assoc]
    exact (hF.series _ (lag_inside (h.subset hz.1) (k.subset hz.2))).mul_right _

theorem damped_bound [CompleteSpace E] (hF : Expansion F q M)
    (hp : 1 ≤ p) (hd : 0 < d) (hu : 0 < u) (hq : Price p d q)
    (h : Test I f a) (k : Test J g b) (hi : volume.real I ≤ u ^ p)
    (hj : volume.real J ≤ u ^ p) :
    ‖∫ z in I ×ˢ J, pairing (damped F) f g z‖ ≤ 3*d*u*u^p*(a*b) :=
  le_of_tendsto' (expansion_integral hF h k).norm (finite_bound hp hd hu hq h k hi hj)


end Dual
end QuantumLearning.Stationary
end

end Papers.quantum_learning_and_measurement
