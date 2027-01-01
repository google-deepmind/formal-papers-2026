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

public import Papers.quantum_learning_and_measurement.CombFactorReadout

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# From the half-plane evolution to the disk trial bound

The point at infinity is handled separately. In particular, the transfer
used in the contour integral need not be continuous at the reference.
-/

noncomputable section
namespace QuantumLearning.CombFactor
open Matrix Filter Finset Band
open scoped Matrix Topology ComplexConjugate InnerProductSpace ComplexOrder
variable {P : List Port} {G R : Register} {κ : ℝ}

open MeasureTheory Metric Real

/-- `halfplane` is given by `(κ : ℂ) * (1 + z) / (1 - z)`. -/
def halfplane (κ : ℝ) (z : ℂ) : ℂ := (κ : ℂ) * (1 + z) / (1 - z)

theorem halfplane_edge (hk : 0 < κ) (x : ℝ) : halfplane κ (cayley κ x) = edge x := by
  have hn := cayley_denom hk x
  have h1 := sub_ne_zero.mpr (cayley_ne_one hk x).symm
  rw [halfplane, div_eq_iff h1, cayley,
    one_add_div hn, one_sub_div hn, ← mul_div_assoc, ← mul_div_assoc, div_left_inj₀ hn, edge]
  ring_nf
  simp [Complex.I_sq]

theorem halfplane_re (κ : ℝ) (z : ℂ) :
    (halfplane κ z).re = κ * (1 - ‖z‖^2) / ‖1-z‖^2 := by
  rw [halfplane, Complex.div_re, ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq]
  simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.add_re,
    Complex.add_im, Complex.one_re, Complex.one_im, Complex.sub_re, Complex.sub_im]
  rw [Complex.normSq_apply z]
  ring

theorem halfplane_closed (hk : 0 < κ) {z : ℂ} (hz : z ∈ disk) :
    0 ≤ (halfplane κ z).re := by
  rw [halfplane_re]
  exact div_nonneg (mul_nonneg hk.le (by nlinarith [mem_disk.mp hz, norm_nonneg z])) (sq_nonneg _)

theorem halfplane_open (hk : 0 < κ) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    0 < (halfplane κ z).re ∧ z ≠ 1 := by
  have h : ‖z‖ < 1 := by simpa using hz
  have h1 : z ≠ 1 := by rintro rfl; simp at h
  rw [halfplane_re]
  exact ⟨div_pos (mul_pos hk (by nlinarith [norm_nonneg z]))
    (sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr h1.symm))), h1⟩

theorem halfplane_diff (κ : ℝ) {z : ℂ} (hz : z ≠ 1) :
    DifferentiableAt ℂ (halfplane κ) z := by
  unfold halfplane
  have h := sub_ne_zero.mpr hz.symm
  fun_prop

theorem regular_transfer (hk : 0 < κ) {f : ℂ → ℂ} (h : Regular f) :
    TransferEntry (fun z => f (halfplane κ z)) := by
  obtain ⟨B, hb⟩ := h.bound
  refine ⟨⟨?_, B, fun z hz => hb _ (halfplane_closed hk hz)⟩, ?_⟩
  · intro z hz
    exact ((h.cont _ (halfplane_closed hk hz.1)).comp
      (halfplane_diff κ (show z ≠ 1 from hz.2)).continuousAt).continuousWithinAt
  · apply DifferentiableOn.analyticOnNhd _ isOpen_ball
    intro z hz
    obtain ⟨he, h1⟩ := halfplane_open hk hz
    exact ((h.diff _ he).comp z (halfplane_diff κ h1)).differentiableWithinAt

variable {d : Process P R}

theorem Process.Valid.transfer (h : d.Valid) (hk : 0 < κ) :
    Transfer (fun z => d.active (halfplane κ z)) :=
  fun i j => regular_transfer hk (h.radial i j).regular

theorem Process.Valid.lower (h : d.Valid) (hk : 0 < κ) (t : Tester P G) :
    t.spend d ∈ upperBounds (dualValues κ t.F (d.response κ).top) := by
  let V := fun z => d.active (halfplane κ z)
  have he (x : ℝ) : V (cayley κ x) = d.active (edge x) := by unfold V; rw [halfplane_edge hk]
  have hj (x : ℝ) : V (cayley κ x) * (V (cayley κ x))ᴴ = (d.response κ).top (cayley κ x) := by
    rw [Process.response_top, d.at_edge hk, he]
  obtain ⟨hi,hc⟩ := t.displacement h
  simp_rw [← he] at hi hc
  have hb := converse hk t.positive (h.transfer hk) d.rest hi hj
  intro a ha
  apply (hb ha).trans
  change (∫ x, weight t.F (V (cayley κ x) - d.rest)) / (2 * π) ≤ t.spend d
  rw [div_le_iff₀ (by positivity : 0 < 2 * π), mul_comm (t.spend d)]
  exact hc

end QuantumLearning.CombFactor


end

end Papers.quantum_learning_and_measurement
