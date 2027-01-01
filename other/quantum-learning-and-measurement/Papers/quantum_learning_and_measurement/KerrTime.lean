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

public import Papers.quantum_learning_and_measurement.KerrFate
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.SpecialFunctions.Sqrt

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Integrating the no-turn bound in proper time
-/

noncomputable section
namespace QuantumLearning.Tidal

open Set

/-- Differentiating the radial primitive on the exterior. -/
lemma radius_primitive {r : ℝ → ℝ} {v t : ℝ} (ht : 0 < r t)
    (hd : HasDerivAt r v t) :
    HasDerivAt (fun z => r z * Real.sqrt (r z))
      ((3/2)*Real.sqrt (r t)*v) t := by
  have hx := hd.mul (hd.sqrt ht.ne')
  have hq : 0 < Real.sqrt (r t) := Real.sqrt_pos.mpr ht
  convert hx using 1
  field_simp
  nlinarith [congrArg (fun x => x*v) (Real.sq_sqrt ht.le)]

lemma inward_speed {x v : ℝ} (h : 1 ≤ x) (hv : v < 0)
    (h₂ : 1 ≤ 16 * x * v ^ 2) :
    4 * Real.sqrt x * v ≤ -1 := by
  have hx : 0 < x := by linarith
  have hs : (4 * Real.sqrt x * v)^2 = 16*x*v^2 := by
    rw [mul_pow, mul_pow, Real.sq_sqrt hx.le]
    ring
  have hz : 4 * Real.sqrt x * v ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (by positivity) hv.le
  nlinarith

/-- Every interval spent outside the horizon under the stated energy
and angular momentum constraints has bounded proper length. -/
theorem elapsed_bound {a e l q R t : ℝ} {r v s : ℝ → ℝ}
    (ha : a ^ 2 ≤ 1) (hR : 2 ≤ R) (ht : 0 < t)
    (he : 1 - 1 / (2 * R) ≤ e ^ 2) (hq : 0 ≤ q) (hl : l ^ 2 + q ≤ 1)
    (rng : ∀ z ∈ Icc 0 t, r z ∈ Icc 1 R)
    (hs : ∀ z ∈ Icc 0 t, s z ∈ Icc 0 (2 * (r z) ^ 2))
    (hvc : ContinuousOn v (Icc 0 t)) (hvin : v 0 < 0)
    (hd : ∀ z ∈ Icc 0 t, HasDerivAt r (v z) z)
    (hsep : ∀ z ∈ Icc 0 t, s z ^ 2 * v z ^ 2 = radial a e l q (r z)) :
    t ≤ (8/3)*(r 0 * Real.sqrt (r 0) - r t * Real.sqrt (r t)) := by
  have hb : ∀ z ∈ Icc 0 t, 1 ≤ 16*r z*v z^2 := by
    intro z hz
    apply speed_square (rng z hz).1 (hs z hz).1 (hs z hz).2
    rw [hsep z hz]
    exact capture_margin ha hR (rng z hz).1 (rng z hz).2 he hq hl
  have hn : ∀ z ∈ Icc 0 t, v z < 0 := by
    intro z hz
    by_contra! hzv
    have ss : Icc 0 z ⊆ Icc 0 t := Icc_subset_Icc_right hz.2
    obtain ⟨y,hy,hvy⟩ := intermediate_value_Icc hz.1 (hvc.mono ss)
      (show (0:ℝ) ∈ Icc (v 0) (v z) from ⟨hvin.le,hzv⟩)
    have hu := hb y (ss hy)
    rw [hvy] at hu
    norm_num at hu
  let F := fun z => r z * Real.sqrt (r z)
  let F' := fun z => (3/2)*Real.sqrt (r z)*v z
  have hf : ∀ z ∈ Icc 0 t, HasDerivAt F (F' z) z := by
    intro z hz
    exact radius_primitive (lt_of_lt_of_le zero_lt_one (rng z hz).1) (hd z hz)
  obtain ⟨c,hc,heq⟩ := exists_hasDerivAt_eq_slope F F' ht
    (continuousOn_of_forall_continuousAt fun z hz => (hf z hz).continuousAt)
    (fun z hz => hf z (Ioo_subset_Icc_self hz))
  have hcc : c ∈ Icc 0 t := Ioo_subset_Icc_self hc
  have hc' := inward_speed (rng c hcc).1 (hn c hcc) (hb c hcc)
  rw [sub_zero] at heq
  have hfinal : F' c ≤ -3/8 := by dsimp [F']; linarith only [hc']
  rw [heq] at hfinal
  have hlast := (div_le_iff₀ ht).mp hfinal
  dsimp [F] at hlast
  linarith only [hlast]

end QuantumLearning.Tidal


end

end Papers.quantum_learning_and_measurement
