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

public import Papers.quantum_learning_and_measurement.WordSpectralChord

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# A sharp endpoint overlap for an arbitrary normalized finite packet
-/

noncomputable section
namespace QuantumLearning.WordSpectral

open Set Filter Topology Matrix
open scoped ComplexOrder MatrixOrder ComplexConjugate InnerProductSpace

variable {ι : Type} {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

open Real
variable [Fintype ι] {x : ι → ℝ} {v : ι → E} {b : ℝ}

lemma symmetric_wave (x y : ℝ) :
    conj (wave x (-1/2)) * wave y (1/2) =
      Complex.exp (↑((x+y)/2) * Complex.I) := by
  rw [wave,wave,← Complex.exp_conj,← Complex.exp_add]
  push_cast
  simp only [map_mul,map_div₀,map_neg,map_one,map_ofNat,Complex.conj_I,Complex.conj_ofReal]
  congr 1
  ring

theorem real_overlap (x : ι → ℝ) (v : ι → E) :
    (⟪packet x v (-1/2), packet x v (1/2)⟫_ℂ).re =
      ∑ i, ∑ j, gram v i j * cos ((x i+x j)/2) := by
  rw [packet_inner]
  simp only [symmetric_wave,Complex.re_sum]
  let G (i j : ι) := (⟪v i,v j⟫_ℂ * Complex.exp (↑((x i+x j)/2)*Complex.I)).re
  change (∑ i, ∑ j, G i j) = _
  have hh i j : G i j + G j i = 2 * (gram v i j * cos ((x i+x j)/2)) := by
    unfold G gram
    rw [add_comm (x j), ← inner_conj_symm (𝕜:=ℂ) (v j) (v i)]
    simp only [Complex.mul_re,Complex.conj_re,Complex.conj_im]
    simp [Complex.exp_re, Complex.mul_re,Complex.exp_im,Complex.mul_im]
    ring
  have he : (∑ i, ∑ j, G i j) + (∑ j, ∑ i, G i j) =
      2 * ∑ i, ∑ j, gram v i j * cos ((x i+x j)/2) := by
    simp only [← Finset.sum_add_distrib,hh,Finset.mul_sum]
  rw [Finset.sum_comm (f:=G)] at he
  linarith only [he, Finset.sum_comm (s:=Finset.univ) (t:=Finset.univ) (f:=G)]

theorem endpoint (hn : ∀ t, ‖packet x v t‖ ^ 2 = 1)
    (hb : b ≤ π / 2) (hx : ∀ i, |x i| ≤ b) :
    cos b ≤ (⟪packet x v (-1/2), packet x v (1/2)⟫_ℂ).re := by
  have h := functional hn (fun d => cos (b-|d|/2))
  simp only [abs_zero,zero_div,sub_zero] at h
  have hp := ((gram_positive v).weight (fun i => left b (x i))
    (fun i => sin_left hb (hx i))).weight (fun i => right b (x i))
    (fun i => sin_right hb (hx i)) Finset.univ
  rw [real_overlap,← h,← sub_nonneg]
  refine le_trans (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) hp) (le_of_eq ?_)
  simp only [Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [← mul_sub,chord hb (hx i) (hx j)]
  ring

end QuantumLearning.WordSpectral


end

end Papers.quantum_learning_and_measurement
