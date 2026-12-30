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

public import Papers.quantum_learning_and_measurement.LearnBridgeEscapeWindow
public import Mathlib.Algebra.Order.Round

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Direct control of spectral modes by local mass and a remote remainder
-/

open MeasureTheory Filter Finset
open scoped ENNReal Topology ComplexConjugate Real
noncomputable section
namespace QuantumLearning.Stationary

variable {x y t s w v : ℝ} {m n : ℤ}
variable {ι : Type} [Fintype ι] {M : ℝ}
variable {X : Type*} {P : X → Spectrum ι M} {a b d ε : ℝ}

open Spectrum

theorem Spectrum.power_local (P : Spectrum ι M) (n : ℤ) (hb : 0 < b) :
    P.power n ≤ P.ν.real (Set.Icc (Real.pi*n-b) (Real.pi*n+b)) + M * (4/b^2) := by
  let S := Set.Icc (Real.pi*n-b) (Real.pi*n+b)
  have hs : MeasurableSet S := measurableSet_Icc
  have hi : Integrable (S.indicator (fun _ => (1:ℝ))) P.ν :=
    (integrable_const _).indicator hs
  have he (w : ℝ) : weight n w ≤ S.indicator (fun _ => (1:ℝ)) w + 4/b^2 := by
    by_cases hw : w ∈ S
    · rw [Set.indicator_of_mem hw]
      exact (weight_le _ _).trans (le_add_of_nonneg_right (by positivity))
    rw [Set.indicator_of_notMem hw,zero_add]
    have hh : b < |w-Real.pi*n| := by
      by_contra! hr
      obtain ⟨h₁,h₂⟩ := abs_le.mp hr
      exact hw ⟨by linarith,by linarith⟩
    refine (taper_tail (abs_pos.mp (hb.trans hh))).trans ?_
    exact div_le_div_of_nonneg_left (by norm_num) (by positivity)
      ((pow_le_pow_left₀ hb.le hh.le 2).trans_eq (sq_abs _))
  refine (integral_mono (P.weight_int n) (hi.add (integrable_const (4/b^2))) he).trans ?_
  simp only [Pi.add_apply]
  rw [integral_add hi (integrable_const _),integral_indicator hs,setIntegral_const,smul_eq_mul,
    mul_one,integral_const,smul_eq_mul]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_right P.mass (by positivity))

theorem radius (M : ℝ) (he : 0 < ε) : ∃ b : ℝ, 0 < b ∧ M * (4/b^2) ≤ ε/2 := by
  let u := Real.sqrt (8*|M|/ε)
  have hu : 0 ≤ u := Real.sqrt_nonneg _
  have hu' : u^2 = 8*|M|/ε := Real.sq_sqrt (by positivity)
  refine ⟨u+1,by positivity,?_⟩
  have hh : 8*|M|/ε ≤ (u+1)^2 := by rw [← hu']; nlinarith
  rw [div_le_iff₀ he] at hh
  rw [← mul_div_assoc,div_le_div_iff₀ (by positivity) (by norm_num)]
  linarith [le_abs_self M]

theorem high_set (K : ℝ) : ∃ S : Finset ℤ, ∀ n ∉ S, K ≤ |Real.pi*n| := by
  obtain ⟨N,hN⟩ := exists_int_gt K
  refine ⟨Finset.Icc (-N) N,fun n hn => ?_⟩
  have hh : N ≤ |n| := by
    by_contra! hl
    exact hn (Finset.mem_Icc.mpr ⟨(abs_lt.mp hl).1.le,(abs_lt.mp hl).2.le⟩)
  rw [abs_mul,abs_of_pos Real.pi_pos]
  exact (hN.le.trans (by exact_mod_cast hh : (N:ℝ) ≤ |(n:ℝ)|)).trans
    (le_mul_of_one_le_left (abs_nonneg _) (by linarith [Real.pi_gt_three]))

theorem Escape.power (h : Escape P a) (ha : 0 < a) : PowerTail P := by
  intro ε he
  obtain ⟨b,hb,he'⟩ := radius M he
  obtain ⟨K,-,hk⟩ := h.change ha hb _ (half_pos he)
  obtain ⟨S,hs⟩ := high_set K
  exact ⟨S,fun n hn x => ((P x).power_local n hb).trans
    ((add_le_add (hk x _ (hs n hn)) he').trans_eq (add_halves _))⟩


end QuantumLearning.Stationary
end

end Papers.quantum_learning_and_measurement
