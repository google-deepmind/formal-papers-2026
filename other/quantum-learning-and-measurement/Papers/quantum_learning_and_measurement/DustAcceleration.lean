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

public import Papers.quantum_learning_and_measurement.ReceiverData
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Complex.RealDeriv

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Different accelerations give different positions from identical initial data
-/

noncomputable section
namespace QuantumLearning.Receiver.Grain

open Set Filter Topology
open scoped ComplexConjugate

/-- The two transverse coordinates occupy the real and imaginary parts.
Multiplication after conjugation implements the trace-free tidal matrix. -/
def pull (E x : ℂ) : ℂ := E * conj x

theorem components (E x : ℂ) :
    (pull E x).re = E.re*x.re + E.im*x.im ∧
    (pull E x).im = E.im*x.re - E.re*x.im := by
  simp only [pull,Complex.mul_re,Complex.mul_im,Complex.conj_re,Complex.conj_im]
  constructor <;> ring

theorem pull_norm (E x : ℂ) : ‖pull E x‖ = ‖E‖*‖x‖ := by simp [pull]

theorem pull_ne {E x : ℂ} (hE : E ≠ 0) (hx : x ≠ 0) : pull E x ≠ 0 := by
  rw [← norm_ne_zero_iff,pull_norm]
  exact mul_ne_zero (norm_ne_zero_iff.mpr hE) (norm_ne_zero_iff.mpr hx)

theorem right_gain {f : ℝ → ℝ} {a : ℝ} (h : HasDerivAt f a 0) (ha : 0 < a) :
    ∃ d : ℝ, 0 < d ∧ ∀ t ∈ Ioc 0 d, f 0 < f t := by
  have hl := h.tendsto_slope_zero.mono_left (nhdsGT_le_nhdsNE _)
  have hp : ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < t⁻¹ * (f t - f 0) := by
    simpa only [zero_add,smul_eq_mul] using hl.eventually (lt_mem_nhds ha)
  obtain ⟨d,hd,hg⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp hp
  refine ⟨d,hd,fun t ht => ?_⟩
  have hh : 0 < t⁻¹ * (f t - f 0) := hg ht
  exact sub_pos.mp (pos_of_mul_pos_right hh (inv_nonneg.mpr ht.1.le))

theorem separate_scalar {f v : ℝ → ℝ} {a T : ℝ} (hT : 0 < T)
    (hf : ∀ t ∈ Icc 0 T, HasDerivAt f (v t) t) (hv : v 0 = 0)
    (hd : HasDerivAt v a 0) (ha : 0 < a) :
    ∃ d ∈ Ioc 0 T, ∀ t ∈ Ioc 0 d, f 0 < f t := by
  obtain ⟨d,h0,hg⟩ := right_gain hd ha
  have ht : Icc 0 (min T d) ⊆ Icc 0 T := Icc_subset_Icc_right (min_le_left _ _)
  have hm : StrictMonoOn f (Icc 0 (min T d)) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc _ _)
    · exact fun x hx => (hf x (ht hx)).continuousAt.continuousWithinAt
    · rw [interior_Icc]
      intro x hx
      rw [(hf x (ht (Ioo_subset_Icc_self hx))).deriv,← hv]
      exact hg x ⟨hx.1,hx.2.le.trans (min_le_right _ _)⟩
  have hp := lt_min hT h0
  exact ⟨_,⟨hp,min_le_left _ _⟩,fun t ht' =>
    hm (left_mem_Icc.mpr hp.le) (Ioc_subset_Icc_self ht') ht'.1⟩

/-- `projection` is given by `(z * conj a).re`. -/
def projection (a z : ℂ) := (z * conj a).re

theorem projected_derivative (a : ℂ) {x : ℝ → ℂ} {v : ℂ} {t : ℝ}
    (hx : HasDerivAt x v t) :
    HasDerivAt (fun s => projection a (x s)) (projection a v) t :=
  Complex.reCLM.hasFDerivAt.comp_hasDerivAt t (hx.mul_const (conj a))

theorem separate_vector {x v : ℝ → ℂ} {a : ℂ} {T : ℝ} (hT : 0 < T)
    (hx : ∀ t ∈ Icc 0 T, HasDerivAt x (v t) t) (hv : v 0 = 0)
    (hd : HasDerivAt v a 0) (ha : a ≠ 0) :
    ∃ d ∈ Ioc 0 T, ∀ t ∈ Ioc 0 d, x t ≠ x 0 := by
  have hp : 0 < projection a a := by
    rw [projection,Complex.mul_conj,Complex.ofReal_re,Complex.normSq_eq_norm_sq]
    exact pow_pos (norm_pos_iff.mpr ha) 2
  obtain ⟨d,hd',hg⟩ := separate_scalar (v := fun t => projection a (v t)) hT
    (fun t ht => projected_derivative a (hx t ht)) (by simp [hv,projection])
    (projected_derivative a hd) hp
  exact ⟨d,hd',fun t ht he => (hg t ht).ne' (congrArg (projection a) he)⟩

end QuantumLearning.Receiver.Grain


end

end Papers.quantum_learning_and_measurement
