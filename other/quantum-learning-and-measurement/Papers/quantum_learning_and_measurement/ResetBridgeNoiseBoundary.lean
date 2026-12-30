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

public import Papers.quantum_learning_and_measurement.ResetBridgeNoiseFactor

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# A uniform protected bound up to and including perfect visibility
-/

open Matrix Phase Phase.Metrology
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate

noncomputable section
namespace QuantumLearning.GuardedPhase.Visibility

variable {v t : ℝ} {m : ℕ}

variable {Z : Mat Wire} {c d : ℝ}


theorem affine (v : ℝ) (Z : Mat Wire) :
    multiplier v Z = ((1-v : ℝ) : ℂ) * multiplier 0 Z + (v:ℂ)*multiplier 1 Z := by
  have h := disk_affine 1 v 0
  simp only [mul_one,Complex.ofReal_zero,mul_zero,add_zero,zero_smul] at h
  unfold multiplier
  change channel v = _ at h
  rw [h,Matrix.add_mul,Matrix.smul_mul,Matrix.smul_mul,trace_add,trace_smul,
    trace_smul,Complex.real_smul,Complex.real_smul]

theorem Visible.circle (hv : Visible v) (hZ : cross channelSpace Z)
    {w : ℂ} (hw : ‖w‖ = 1) :
    (w*multiplier v Z).re^2 + (w*unitSlope Z).re^2 ≤ 1 := by
  let f := fun a : ℝ => (w*multiplier a Z).re^2 + (w*unitSlope Z).re^2
  have hc : Continuous f := by
    unfold f
    have he : (fun a : ℝ => multiplier a Z) = fun a =>
        ((1-a : ℝ) : ℂ)*multiplier 0 Z + (a:ℂ)*multiplier 1 Z := funext fun a => affine a Z
    have hm : Continuous (fun a : ℝ => multiplier a Z) := by
      rw [he]
      exact ((Complex.continuous_ofReal.comp (continuous_const.sub continuous_id)).mul
        continuous_const).add (Complex.continuous_ofReal.mul continuous_const)
    exact ((Complex.continuous_re.comp (continuous_const.mul hm)).pow 2).add continuous_const
  have h : Set.Ioo (0:ℝ) 1 ⊆ {a | f a ≤ 1} := fun _ ha =>
    local_circle ha hZ hw
  have hm : v ∈ closure (Set.Ioo (0:ℝ) 1) := by
    rw [closure_Ioo (by norm_num : (0:ℝ) ≠ 1)]
    exact hv
  exact (closure_minimal h (isClosed_le hc continuous_const)) hm

theorem Visible.control (hv : Visible v) (hZ : cross channelSpace Z) :
    Controls (multiplier v Z) (Fringe.velocity v Z) v := by
  have h₁ (w : ℂ) (hw : ‖w‖ = 1) : v^2*(w*unitSlope Z).re^2 ≤
      v^2 * (1-(w*multiplier v Z).re^2) := by
    exact mul_le_mul_of_nonneg_left (by linarith only [hv.circle hZ hw]) (sq_nonneg v)
  intro w
  rw [Fringe.velocity_eq,mul_left_comm w,Complex.re_ofReal_mul,mul_pow]
  exact arbitrary_quadrature h₁ w

theorem Visible.protected_crude (hv : Visible v) {Z : Fin m → Mat Wire}
    {Ω : Type} [Fintype Ω] {E : Ω → Mat Q}
    (hZ : ∀ i, cross channelSpace (Z i)) (he : ∀ i, (E i).PosSemidef)
    (ht : ∑ i, E i = 1) :
    protectedInfo (uniform m v) (uniform m 1) Z E ≤ (m:ℝ)^2*v^2 := by
  have hn (i : Fin m) : ‖multiplier v (Z i)‖ ≤ 1 := (hZ i).disk hv.nominal
  have h := product_controls (r:=fun _ => 1) (a:=fun _ => v)
    (fun _ => hv.1) hn (fun _ => le_rfl) (u:=fun i => Fringe.velocity v (Z i))
    (fun i => by rw [mul_one]; exact hv.control (hZ i))
  have hb := povm_bound (Fringe.prod_norm_le hn _) h he ht
  simpa only [protectedInfo,slope,coherence,uniform_velocity,uniform,Fringe.velocity,
    Finset.sum_const,Finset.prod_const_one,Finset.card_univ,Fintype.card_fin,
    nsmul_eq_mul,mul_one,mul_pow] using hb

end QuantumLearning.GuardedPhase.Visibility

end

end Papers.quantum_learning_and_measurement
