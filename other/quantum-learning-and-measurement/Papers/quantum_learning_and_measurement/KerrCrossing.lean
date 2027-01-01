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

public import Papers.quantum_learning_and_measurement.KerrTime
public import Mathlib.Analysis.Calculus.LocalExtr.Basic
public import Mathlib.Analysis.Calculus.Deriv.Slope

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# An initially inward trajectory reaches the horizon by the claimed time
-/

noncomputable section
namespace QuantumLearning.Tidal

open Set Filter Topology

lemma decreases_right {r : ℝ → ℝ} {u t : ℝ}
    (ht : 0 < t) (hd : HasDerivAt r u 0) (hu : u < 0) :
    ∃ x ∈ Ioo 0 t, r x < r 0 := by
  have h := hd.tendsto_slope_zero_right.eventually (gt_mem_nhds hu)
  obtain ⟨x,hx,hx'⟩ := (h.and (eventually_mem_set.mpr (Ioo_mem_nhdsGT ht))).exists
  refine ⟨x,hx',?_⟩
  change x⁻¹ • (r (0+x) - r 0) < (0:ℝ) at hx
  rw [zero_add,smul_eq_mul,← div_eq_inv_mul] at hx
  have hn := (div_lt_iff₀ hx'.1).mp hx
  linarith

/-- A radius cannot leave through its initial value while it has
negative initial velocity and a radial barrier to all turning points. -/
lemma upper_bound {r v : ℝ → ℝ} {t : ℝ} (ht : 0 < t)
    (hd : ∀ z ∈ Icc 0 t, HasDerivAt r (v z) z) (hi : v 0 < 0)
    (nz : ∀ z ∈ Icc 0 t, r z ≤ r 0 → v z ≠ 0) :
    ∀ z ∈ Icc 0 t, r z ≤ r 0 := by
  intro z hz
  by_contra! hv
  have hz₀ : 0 < z := lt_of_le_of_ne hz.1 (by rintro rfl; exact (lt_irrefl _ hv))
  have sub : Icc 0 z ⊆ Icc 0 t := Icc_subset_Icc_right hz.2
  obtain ⟨x,hx,hx'⟩ := decreases_right hz₀ (hd 0 (left_mem_Icc.mpr ht.le)) hi
  have hc : ContinuousOn r (Icc 0 z) :=
    continuousOn_of_forall_continuousAt fun y hy => (hd y (sub hy)).continuousAt
  obtain ⟨y,hy,hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr hz₀.le) hc
  have hxy : r y < r 0 := lt_of_le_of_lt (hmin (Ioo_subset_Icc_self hx)) hx'
  have hyz : y < z := lt_of_le_of_ne hy.2 (by rintro rfl; exact (not_lt.mpr hv.le hxy))
  have hy₀ : 0 < y := lt_of_le_of_ne hy.1 (by rintro rfl; exact (lt_irrefl _ hxy))
  exact nz y (sub hy) hxy.le
    ((hmin.isLocalMin (Icc_mem_nhds hy₀ hyz)).hasDerivAt_eq_zero (hd y (sub hy)))

/-- The radial model is needed only while exterior. The conclusion is an
actual hitting event, assuming the trajectory is continued for the interval. -/
theorem reaches_by {a e l q t H : ℝ} {r v s : ℝ → ℝ}
    (ha : a ^ 2 ≤ 1) (hR : 2 ≤ r 0) (ht : 0 < t)
    (hh : 1 ≤ H) (hext : H < r 0)
    (he : 1 - 1 / (2 * r 0) ≤ e ^ 2) (hq : 0 ≤ q) (hl : l ^ 2 + q ≤ 1)
    (hs : ∀ z ∈ Icc 0 t, H ≤ r z → s z ∈ Icc 0 (2 * (r z) ^ 2))
    (hvc : ContinuousOn v (Icc 0 t)) (hvin : v 0 < 0)
    (hd : ∀ z ∈ Icc 0 t, HasDerivAt r (v z) z)
    (hsep : ∀ z ∈ Icc 0 t, H ≤ r z → s z ^ 2 * v z ^ 2 = radial a e l q (r z))
    (duration : (8 / 3) * (r 0 * Real.sqrt (r 0) - H * Real.sqrt H) ≤ t) :
    ∃ z ∈ Icc 0 t, r z = H := by
  by_contra hn
  have exterior : ∀ z ∈ Icc 0 t, H < r z := by
    intro z hz
    by_contra! hz'
    have sub : Icc 0 z ⊆ Icc 0 t := Icc_subset_Icc_right hz.2
    have hc : ContinuousOn r (Icc 0 z) :=
      continuousOn_of_forall_continuousAt fun y hy => (hd y (sub hy)).continuousAt
    obtain ⟨y,hy,hy'⟩ := intermediate_value_Icc' hz.1 hc
      (show H ∈ Icc (r z) (r 0) from ⟨hz',hext.le⟩)
    exact hn ⟨y,sub hy,hy'⟩
  have up := upper_bound ht hd hvin (by
    intro z hz hz' hv
    have hε := exterior z hz
    have hb := capture_margin ha hR (hh.trans hε.le) hz' he hq hl
    rw [← hsep z hz hε.le, hv] at hb
    have hpos : 0 < r z := by linarith
    have hpow : 0 < (r z)^3 := by positivity
    norm_num at hb
    linarith)
  have h := elapsed_bound ha hR ht he hq hl
    (fun z hz => ⟨hh.trans (exterior z hz).le,up z hz⟩)
    (fun z hz => hs z hz (exterior z hz).le) hvc hvin hd
    (fun z hz => hsep z hz (exterior z hz).le)
  have hf := exterior t (right_mem_Icc.mpr ht.le)
  have hh₀ : 0 < H := by linarith
  have hprod := lt_of_lt_of_le (mul_lt_mul_of_pos_right hf (Real.sqrt_pos.mpr hh₀))
    (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hf.le) (hh₀.trans hf).le)
  linarith only [hprod,duration,h]

end QuantumLearning.Tidal


end

end Papers.quantum_learning_and_measurement
