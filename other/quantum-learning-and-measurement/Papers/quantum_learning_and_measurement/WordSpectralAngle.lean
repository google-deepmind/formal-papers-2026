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

public import Papers.quantum_learning_and_measurement.WordSpectralTwo

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# The centered arc recovers the distance to the convex hull
-/

noncomputable section
namespace QuantumLearning.WordSpectral

open Set Filter Topology Matrix
open scoped ComplexOrder MatrixOrder ComplexConjugate InnerProductSpace

open _root_.Papers.quantum_learning_and_measurement.Phase
open Real
variable {n : Type} [Fintype n] [DecidableEq n] {U V W Q A B : Mat n}


theorem Pair.nearest (P : Pair U V) :
    IsLeast (norm '' (convexHull ℝ (Set.range P.e))) (cos P.b) := by
  have hc := cosine_mem (convex_convexHull ℝ _) P.boundary
  rw [min_eq_right P.le] at hc
  have hn : 0 ≤ cos P.b := Real.cos_nonneg_of_mem_Icc
    ⟨(by linarith [pi_pos] : -(π/2) ≤ (0:ℝ)).trans P.pos,P.le⟩
  refine ⟨⟨_,hc,by rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hn]⟩,?_⟩
  rintro _ ⟨z,hz,rfl⟩
  rcases P.le.eq_or_lt with hh|hh
  · rw [hh,cos_pi_div_two]; exact norm_nonneg _
  obtain ⟨a,ha,he⟩ := P.line hh
  obtain ⟨d,fd,p,x,hp,ho,hx,hs⟩ := mem_convexHull_iff_exists_fintype.mp hz
  apply le_trans _ (Complex.re_le_norm _)
  rw [← hs,Complex.re_sum]
  calc
    _ = ∑ k, p k * cos P.b := by rw [← Finset.sum_mul,ho,one_mul]
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro k _
      obtain ⟨j,hj⟩ := hx k
      rw [Complex.smul_re,smul_eq_mul,← hj,he,phase_re,← Real.cos_abs (a j)]
      exact mul_le_mul_of_nonneg_left
        (Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith [pi_pos]) (ha j))
        (hp k)

end QuantumLearning.WordSpectral


end

end Papers.quantum_learning_and_measurement
