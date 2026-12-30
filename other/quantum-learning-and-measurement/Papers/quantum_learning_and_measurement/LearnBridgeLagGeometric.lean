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

public import Papers.quantum_learning_and_measurement.LearnBridgeOrderedBoxes

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Geometric expansion removing the triangular taper on ordered rectangles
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
variable {l h r₁ r₂ : ℝ}

theorem pairing_int (hF : Expansion F q M) (h : Test I f a) (k : Test J g b) :
    IntegrableOn (pairing F f g) (I ×ˢ J) :=
  (prod_int h.integrable k.integrable).bdd_mul
    (hF.continuous.comp (continuous_fst.sub continuous_snd)).aestronglyMeasurable
    (Eventually.of_forall fun _ => hF.bounded _)

theorem pairing_bound (hF : Expansion F q M) (h : Test I f a) (k : Test J g b)
    {z : ℝ × ℝ} (hz : z ∈ I ×ˢ J) :
    ‖pairing F f g z‖ ≤ M * (a*b) := by
  rw [pairing,norm_mul]
  exact mul_le_mul (hF.bounded _) ((norm_inner_le_norm _ _).trans
    (mul_le_mul (h.limited _ hz.1) (k.limited _ hz.2) (norm_nonneg _) h.nonneg))
    (norm_nonneg _) hF.nonneg

theorem Ordered.power_bound (o : Ordered I J l r₁ r₂) (hF : Expansion F q M)
    (h : Test I f a) (k : Test J g b) {z : ℝ × ℝ} (hz : z ∈ I ×ˢ J) (n : ℕ) :
    ‖lagPower F n f g z‖ ≤ (r₁+r₂)^n * (M * (a*b)) := by
  obtain ⟨hn,hr⟩ := o.lag hz
  rw [lagPower,norm_mul,norm_pow,Complex.norm_real,Real.norm_of_nonneg hn]
  refine mul_le_mul (pow_le_pow_left₀ hn hr n) ?_ (norm_nonneg _)
    (pow_nonneg (add_nonneg o.positive o.positive') _)
  rw [pairing,damped,norm_mul,norm_smul,triangular,abs_of_nonneg hn,
    Real.norm_of_nonneg (sub_nonneg.mpr (hr.trans o.short.le)),mul_assoc]
  exact (mul_le_of_le_one_left (by positivity) (sub_le_self _ hn)).trans
    (by simpa only [pairing,norm_mul] using pairing_bound hF h k hz)

theorem Ordered.power_int (o : Ordered I J l r₁ r₂) (hF : Expansion F q M)
    (h : Test I f a) (k : Test J g b) (n : ℕ) :
    IntegrableOn (lagPower F n f g) (I ×ˢ J) := by
  have hf : volume (I ×ˢ J) ≠ ∞ := by
    change (volume.prod volume) _ ≠ ∞
    rw [Measure.prod_prod]
    exact ENNReal.mul_ne_top h.finite k.finite
  exact (integrableOn_const hf).mono'
    ((show Continuous (fun z : ℝ × ℝ => ((z.1-z.2 : ℝ):ℂ)^n) by fun_prop).aestronglyMeasurable.mul
      (((show Continuous (fun z : ℝ × ℝ => damped F (z.1-z.2)) by
        have hc := hF.continuous
        unfold damped triangular
        fun_prop).aestronglyMeasurable).mul
        (prod_int h.integrable k.integrable).aestronglyMeasurable))
    ((ae_restrict_mem (h.measurable.prod k.measurable)).mono fun _ hz =>
      o.power_bound hF h k hz n)

theorem Ordered.geometric (o : Ordered I J l r₁ r₂) {z : ℝ × ℝ} (hz : z ∈ I ×ˢ J) :
    HasSum (fun n => lagPower F n f g z) (pairing F f g z) := by
  obtain ⟨hn,hr⟩ := o.lag hz
  have hl : ‖((z.1-z.2 : ℝ):ℂ)‖ < 1 := by
    rw [Complex.norm_real,Real.norm_of_nonneg hn]
    exact hr.trans_lt o.short
  convert (hasSum_geometric_of_norm_lt_one hl).mul_right (pairing (damped F) f g z) using 1 <;> try
      rfl
  have hd : 1-((z.1-z.2 : ℝ):ℂ) ≠ 0 := sub_ne_zero.mpr fun h => by
    rw [←h,norm_one] at hl
    exact (lt_irrefl _ hl)
  unfold pairing
  rw [damped,triangular,abs_of_nonneg hn,Complex.real_smul,
    Complex.ofReal_sub (1:ℝ),Complex.ofReal_one,mul_assoc,inv_mul_cancel_left₀ hd]

theorem Ordered.series (o : Ordered I J l r₁ r₂) (hF : Expansion F q M)
    (h : Test I f a) (k : Test J g b) :
    HasSum (fun n => ∫ z in I ×ˢ J, lagPower F n f g z)
      (∫ z in I ×ˢ J, pairing F f g z) := by
  have hf : volume (I ×ˢ J) ≠ ∞ := by
    change (volume.prod volume) _ ≠ ∞
    rw [Measure.prod_prod]
    exact ENNReal.mul_ne_top h.finite k.finite
  exact bounded_integral (h.measurable.prod k.measurable) hf
    ((hasSum_geometric_of_lt_one (add_nonneg o.positive o.positive') o.short).summable.mul_right
      (M * (a*b))) (o.power_int hF h k) (fun _ hz => o.power_bound hF h k hz)
    (fun _ hz => o.geometric hz)


end Dual
end QuantumLearning.Stationary
end

end Papers.quantum_learning_and_measurement
