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

public import Papers.quantum_learning_and_measurement.LearnBridgeCoherenceCubic

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# A nonzero imaginary-quadrature contrast for every sufficiently short exposure
-/

open Finset Filter MeasureTheory
open scoped ENNReal Topology
noncomputable section
namespace QuantumLearning.Control.Counterexample

open Spin Mesh Probe
variable {T t : ℝ} {q p n : ℕ}

theorem imaginary_strict :
    ∀ᶠ x in 𝓝[>] (0:ℝ), (response (merged false) x).im < (response (merged true) x).im := by
  obtain ⟨c,hc,h⟩ := short_exposure.exists_pos
  have he : ∀ᶠ x in 𝓝 (0:ℝ), c*x < 1/6 :=
    (show Tendsto (fun x : ℝ => c*x) (𝓝 0) (𝓝 0) by
      have hz := (show Continuous (fun x : ℝ => c*x) by fun_prop).tendsto 0
      rwa [mul_zero] at hz)
      |>.eventually (gt_mem_nhds (by norm_num))
  filter_upwards [h.bound.filter_mono nhdsWithin_le_nhds,he.filter_mono nhdsWithin_le_nhds,
    self_mem_nhdsWithin] with x hx hy hx'
  have hp : 0 < x := hx'
  have hb : c * ‖x^4‖ < x^3/6 := by
    rw [Real.norm_of_nonneg (by positivity)]
    convert mul_lt_mul_of_pos_right hy (by positivity : 0 < x^3) using 1 <;> ring
  have hh := (Complex.abs_im_le_norm _).trans_lt (hx.trans_lt hb)
  simp only [Complex.sub_im,Complex.div_ofNat_im,Complex.mul_im,Complex.I_re,Complex.I_im,
    zero_mul,zero_add,one_mul,← Complex.ofReal_pow,Complex.ofReal_re] at hh
  have h₀ := (abs_lt.mp hh).1
  linarith


end QuantumLearning.Control.Counterexample
end

end Papers.quantum_learning_and_measurement
