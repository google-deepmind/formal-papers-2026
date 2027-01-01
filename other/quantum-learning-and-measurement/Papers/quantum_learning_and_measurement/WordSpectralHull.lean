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

public import Papers.quantum_learning_and_measurement.WordSpectralMix

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# The convex hull for a product of spectra
-/

noncomputable section
namespace QuantumLearning.WordSpectral

open Set Filter Topology Matrix
open scoped ComplexOrder MatrixOrder ComplexConjugate InnerProductSpace

open Real
variable {ι : Type} {n : ι → Type} {e : ∀ i, n i → ℂ} {I : Finset ι} {i : ι}

lemma hullProduct {S T R : Set ℂ} (hc : Convex ℝ R)
    (h : ∀ a ∈ S, ∀ b ∈ T, a * b ∈ R) :
    ∀ a ∈ convexHull ℝ S, ∀ b ∈ convexHull ℝ T, a*b ∈ R := by
  intro a ha b hb
  apply convexHull_min _ (hc.linear_preimage (LinearMap.mul ℝ ℂ a)) hb
  intro d hd
  change a*d ∈ R
  rw [mul_comm]
  apply convexHull_min _ (hc.linear_preimage (LinearMap.mul ℝ ℂ d)) ha
  intro c hh
  change d*c ∈ R
  rw [mul_comm]
  exact h c hh d hd

/-- `support` is given by `convexHull ℝ (Set.range fun x : ∀ i, n i => ∏ i ∈ I, e i (x i))`. -/
def support (e : ∀ i, n i → ℂ) (I : Finset ι) : Set ℂ :=
  convexHull ℝ (Set.range fun x : ∀ i, n i => ∏ i ∈ I, e i (x i))

variable [DecidableEq ι]

lemma insert_product (hi : i ∉ I) :
    ∀ a ∈ convexHull ℝ (Set.range (e i)), ∀ b ∈ support e I, a*b ∈ support e (insert i I) := by
  apply hullProduct (convex_convexHull ℝ _)
  rintro _ ⟨j,rfl⟩ _ ⟨x,rfl⟩
  apply subset_convexHull ℝ _
  refine ⟨Function.update x i j,?_⟩
  dsimp only
  rw [Finset.prod_insert hi,Function.update_self]
  congr 1
  apply Finset.prod_congr rfl
  intro k hk
  rw [Function.update_of_ne (show k ≠ i from fun h => hi (h ▸ hk))]

variable [∀ i, Nonempty (n i)]

omit [DecidableEq ι] in
lemma support_nonempty : (support e I).Nonempty :=
  (Set.range_nonempty _).mono (subset_convexHull ℝ _)

omit [DecidableEq ι] in
theorem hull_sum {b : ι → ℝ} (hb : ∀ i, 0 ≤ b i)
    (he : ∀ i, boundedPair (convexHull ℝ (Set.range (e i))) (b i)) :
    boundedPair (support e I) (∑ i ∈ I, b i) := by
  classical
  induction I using Finset.induction_on with
  | empty =>
    have hm : (1:ℂ) ∈ support e ∅ :=
      subset_convexHull ℝ _ ⟨Classical.arbitrary _,Finset.prod_empty⟩
    simpa only [Finset.sum_empty,boundedPair,ite_eq_left Real.pi_div_two_pos,neg_zero,phase_zero,
        and_self] using hm
  | @insert i I hi ih =>
    rw [Finset.sum_insert hi]
    exact combine (convex_convexHull ℝ _) ((range_nonempty _).mono (subset_convexHull ℝ _))
      support_nonempty (insert_product hi) (hb i) (Finset.sum_nonneg fun i _ => hb i) (he i) ih

end QuantumLearning.WordSpectral


end

end Papers.quantum_learning_and_measurement
