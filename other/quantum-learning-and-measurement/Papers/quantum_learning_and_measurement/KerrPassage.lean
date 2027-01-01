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

public import Papers.quantum_learning_and_measurement.KerrEntry

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Strictly inward motion throughout the approach and just inside the horizon
-/

noncomputable section
namespace QuantumLearning.Tidal.Flow

open Set Filter Topology

/-- The event, approach from above and entry below. -/
def Passes (a R : ℝ) (r v : ℝ → ℝ) : Prop :=
  ∃ u ∈ Ioc 0 (limitTime a R), r u = horizon a ∧
    (∀ t ∈ Ico 0 u, horizon a < r t) ∧
    (∀ t ∈ Icc 0 u, v t < 0) ∧
    (∀ᶠ d in 𝓝[>] (0 : ℝ), r (u+d) < horizon a)

theorem transverse {u H w : ℝ} {r : ℝ → ℝ} (h : r u = H)
    (hd : HasDerivAt r w u) (hw : w < 0) :
    ∀ᶠ d in 𝓝[>] (0 : ℝ), r (u+d) < H := by
  filter_upwards [hd.tendsto_slope_zero_right.eventually (gt_mem_nhds hw),
    self_mem_nhdsWithin] with d hd' hd₀
  change 0 < d at hd₀
  change d⁻¹ • (r (u+d)-r u) < (0:ℝ) at hd'
  rw [smul_eq_mul,← div_eq_inv_mul,h,div_lt_iff₀ hd₀] at hd'
  linarith

theorem enters {a R e l q : ℝ} {r v s : ℝ → ℝ} (h : Permit a R e l q)
    (f : Flight a R e l q r v s) : Passes a R r v := by
  obtain ⟨u,hu,he,hext⟩ := first_visit h f
  have sub : Icc 0 u ⊆ Icc 0 (limitTime a R) := Icc_subset_Icc_right hu.2
  have hnz : ∀ y ∈ Icc 0 u, r y ≤ r 0 → v y ≠ 0 := by
    intro y hy hy' hv
    have hy₁ : horizon a ≤ r y := by
      rcases hy.2.eq_or_lt with rfl|h'
      · exact he.ge
      · exact (hext y ⟨hy.1,h'⟩).le
    rw [f.start] at hy'
    have p := no_zero h ⟨hy₁,hy'⟩
    rw [← f.separated y (sub hy) hy₁,hv] at p
    norm_num at p
  have b := upper_bound hu.1 (fun z hz => f.velocity z (sub hz)) f.inward hnz
  have neg : ∀ y ∈ Icc 0 u, v y < 0 := by
    intro y hy
    by_contra! h'
    have sub' : Icc 0 y ⊆ Icc 0 u := Icc_subset_Icc_right hy.2
    obtain ⟨z,hz,hv⟩ := intermediate_value_Icc hy.1
      (f.regular.mono (sub'.trans sub)) (show (0:ℝ) ∈ Icc (v 0) (v y) from ⟨f.inward.le,h'⟩)
    exact hnz z (sub' hz) (b z (sub' hz)) hv
  have hu' := right_mem_Icc.mpr hu.1.le
  exact ⟨u,hu,he,hext,neg,transverse he (f.velocity u (sub hu')) (neg u hu')⟩

end QuantumLearning.Tidal.Flow


end

end Papers.quantum_learning_and_measurement
