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

public import Papers.quantum_learning_and_measurement.WordSpectralMinimum

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# A normalized finite sum of frequency components
-/

noncomputable section
namespace QuantumLearning.WordSpectral

open Set Filter Topology Matrix
open scoped ComplexOrder MatrixOrder ComplexConjugate InnerProductSpace

variable {ι : Type} {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

variable [Fintype ι] {x : ι → ℝ} {v : ι → E}

/-- `packet` is given by `∑ i, wave (x i) t • v i`. -/
def packet (x : ι → ℝ) (v : ι → E) (t : ℝ) := ∑ i, wave (x i) t • v i

/-- `gram` is given by `(⟪v i,v j⟫_ℂ).re`. -/
def gram (v : ι → E) (i j : ι) := (⟪v i,v j⟫_ℂ).re

omit [Fintype ι] in
lemma gram_positive (v : ι → E) : PositiveSums (gram v) := by
  intro s
  have h := inner_self_eq_norm_sq_to_K (𝕜:=ℂ) (∑ i ∈ s, v i)
  rw [sum_inner] at h
  simp only [inner_sum,RCLike.ofReal_eq_complex_ofReal,← Complex.ofReal_pow] at h
  have hh := congrArg Complex.re h
  simp only [Complex.re_sum,Complex.ofReal_re] at hh
  exact (sq_nonneg _).trans_eq hh.symm

lemma wave_diff (x y t : ℝ) :
    conj (wave x t) * wave y t = wave (y-x) t := by
  rw [wave,wave,wave,← Complex.exp_conj,← Complex.exp_add,Complex.ofReal_sub]
  simp only [map_mul, Complex.conj_I, Complex.conj_ofReal]
  congr 1
  ring

lemma packet_inner (x : ι → ℝ) (v : ι → E) (s t : ℝ) :
    ⟪packet x v s,packet x v t⟫_ℂ =
    ∑ i, ∑ j, ⟪v i,v j⟫_ℂ * (conj (wave (x i) s) * wave (x j) t) := by
  rw [packet,packet,sum_inner]
  simp only [inner_sum,inner_smul_left,inner_smul_right]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

theorem functional (hn : ∀ t, ‖packet x v t‖ ^ 2 = 1) (h : ℝ → ℝ) :
    ∑ i, ∑ j, gram v i j * h (x j - x i) = h 0 := by
  have hp (t : ℝ) : ∑ p : ι × ι, ⟪v p.1,v p.2⟫_ℂ * wave (x p.2-x p.1) t = 1 := by
    rw [Fintype.sum_prod_type]
    have ht := packet_inner x v t t
    simp only [wave_diff,inner_self_eq_norm_sq_to_K,RCLike.ofReal_eq_complex_ofReal,
      ← Complex.ofReal_pow,hn,Complex.ofReal_one] at ht
    exact ht.symm
  have he := constant_sum (ι:=ι × ι) (s:=Finset.univ) (c := fun p : ι × ι => ⟪v p.1,v p.2⟫_ℂ)
    (x := fun p : ι × ι => x p.2 - x p.1) hp (fun y => (h y : ℂ))
  simpa only [Fintype.sum_prod_type,Complex.re_sum,gram,Complex.mul_re,Complex.ofReal_im,
      Complex.ofReal_re,mul_zero,sub_zero] using congrArg Complex.re he

end QuantumLearning.WordSpectral


end

end Papers.quantum_learning_and_measurement
