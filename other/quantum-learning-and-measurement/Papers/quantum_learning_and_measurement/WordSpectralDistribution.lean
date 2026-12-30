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

public import Papers.quantum_learning_and_measurement.WordSpectralHull

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# A finite random eigenbasis label attains the cosine
-/

noncomputable section
namespace QuantumLearning.WordSpectral

open Set Filter Topology Matrix
open scoped ComplexOrder MatrixOrder ComplexConjugate InnerProductSpace

open Real
variable {ι : Type} {n : ι → Type} {e : ∀ i, n i → ℂ} {I : Finset ι} {i : ι}

variable [DecidableEq ι] [∀ i, Nonempty (n i)]

lemma cosine_mem {S : Set ℂ} {x : ℝ} (hs : Convex ℝ S) (h : boundedPair S x) :
    ((cos (min (π/2) x) : ℝ) : ℂ) ∈ S := by
  unfold boundedPair at h
  split at h <;> rename_i hk
  · rw [min_eq_right hk.le]
    exact average hs h.1 h.2
  rw [min_eq_left (le_of_not_gt hk),Real.cos_pi_div_two,Complex.ofReal_zero]
  exact h

omit [DecidableEq ι] in
theorem distribution {b : ι → ℝ} (hb : ∀ i, 0 ≤ b i)
    (he : ∀ i, boundedPair (convexHull ℝ (Set.range (e i))) (b i)) :
    ∃ (D : Type) (_ : Fintype D) (p : D → ℝ) (x : D → ∀ i, n i),
      (∀ k, 0 ≤ p k) ∧ (∑ k, p k) = 1 ∧
      ∑ k, (p k : ℂ) * ∏ i ∈ I, e i (x k i) = (cos (min (π/2) (∑ i ∈ I, b i)) : ℂ) := by
  classical
  have hm := cosine_mem (convex_convexHull ℝ _) (hull_sum (I:=I) hb he)
  obtain ⟨D,d,p,z,hp,ho,hz,hv⟩ := mem_convexHull_iff_exists_fintype.mp hm
  choose x hx using hz
  refine ⟨D,d,p,x,hp,ho,?_⟩
  rw [← hv]
  exact Finset.sum_congr rfl fun k _ => by rw [← hx k,Complex.real_smul]

end QuantumLearning.WordSpectral


end

end Papers.quantum_learning_and_measurement
