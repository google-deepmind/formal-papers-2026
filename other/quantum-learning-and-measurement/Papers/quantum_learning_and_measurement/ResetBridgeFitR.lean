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

public import Papers.quantum_learning_and_measurement.ResetBridgeFitUnwrap

@[expose] public section

namespace Papers.quantum_learning_and_measurement
open Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate
open _root_.Papers.quantum_learning_and_measurement.Phase
    _root_.Papers.quantum_learning_and_measurement.Phase.Metrology

noncomputable section
namespace QuantumLearning.Reset


namespace Reuse
open QuantumLearning.StopBridge

variable {n : Type} [Fintype n] [DecidableEq n] [Nonempty n]
variable {V : Submodule ℝ (Mat n)} {X Y D C Z : Mat n}
variable {t w : ℝ} {m k b : ℕ}

namespace Fit

variable {Ω : Type} [Fintype Ω] {H : Ω → Mat n} {f : Ω → ℝ}
variable {h η ξ : ℝ}
variable {A B W : Mat n} {u v : ℂ}

omit [Nonempty n] [DecidableEq n] in
lemma loss_mid (Z X W : Mat n) : loss Z (mid X W) = (loss Z X + loss Z W)/2 := by
  unfold loss mid
  rw [rp_comm _ Z, rp_smul,rp_add,rp_comm Z X,rp_comm Z W]
  ring

omit [Nonempty n] in
lemma coherent_pair (hx : Coherent V b η X Y) (hw : Coherent V b η W Y)
    (hz : cross V Z) :
    (1-η)*(1/(b:ℝ) + loss Z Y) ≤ 1/(b:ℝ) + loss Z (mid X W) ∧
    ‖z Z (W-X)‖ ≤ 2*η*(1/(b:ℝ) + loss Z Y) := by
  constructor
  · rw [loss_mid]
    linarith only [(loss_bound Z X Y).trans (hx Z hz),(loss_bound Z W Y).trans (hw Z hz)]
  rw [z_sub]
  refine (norm_sub_le_norm_sub_add_norm_sub _ (z Z Y) _).trans ?_
  rw [norm_sub_rev (z Z Y)]
  linarith only [hw Z hz,hx Z hz]

omit [Nonempty n] in
theorem coherent_signal (hb : 0 < b) (he : 0 ≤ η) (he' : η ≤ 1 / 8)
    (hx : Coherent V b η X Y) (hw : Coherent V b η W Y)
    (hz : cross V Z) (hl : scaledLoss b (mid X W) Z ≤ 1 / 2) :
    (b:ℝ) * ‖z Z (W-X)‖ ≤ 4*η := by
  obtain ⟨h₁,h₂⟩ := coherent_pair hx hw hz
  have hb' : 0 < (b:ℝ) := by positivity
  have h₃ : (1-η) * ((b:ℝ)*(1/(b:ℝ)+loss Z Y)) ≤ 1 + 1/2 := by
    rw [mul_left_comm]
    exact (mul_le_mul_of_nonneg_left h₁ hb'.le).trans (by
      rw [mul_add,mul_one_div,div_self hb'.ne']
      exact add_le_add le_rfl hl)
  have h₄ : (b:ℝ) * (1/(b:ℝ)+loss Z Y) ≤ 2 := by
    apply (mul_le_mul_iff_right₀ (show 0 < 1-η by linarith)).mp
    linarith
  refine (mul_le_mul_of_nonneg_left h₂ hb'.le).trans ?_
  rw [mul_left_comm]
  nlinarith only [mul_le_mul_of_nonneg_left h₄ he]

theorem R_small (hv : traceless V) (hb : 0 < b) (he : 0 ≤ η) (he' : η ≤ 1 / 8)
    (hx : proc V X) (hw : proc V W)
    (h₁ : Coherent V b η X Y) (h₂ : Coherent V b η W Y) :
    R V b (mid X W) (W-X) ≤ 4*η := by
  obtain ⟨Z,hz,hl,hR⟩ := R_attained b hv (hx.mid hw) (W-X)
  have hu := hz.scaledLoss_nonneg b (hx.mid hw)
  have hpos : 0 ≤ 1 - scaledLoss b (mid X W) Z / 3 := by linarith
  have hmax : (1 - scaledLoss b (mid X W) Z / 3)^3 ≤ 1 := pow_le_one₀ hpos (by linarith)
  rw [← hR,rScore]
  exact (mul_le_mul_of_nonneg_left (Complex.im_le_norm _) (by positivity)).trans
    ((mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (Nat.cast_nonneg _) hmax)
        (norm_nonneg _)).trans (coherent_signal hb he he' h₁ h₂ hz hl))

end Fit
end Reuse
end QuantumLearning.Reset

end

end Papers.quantum_learning_and_measurement
