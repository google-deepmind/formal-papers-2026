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

public import Papers.quantum_learning_and_measurement.WordSpectralEliminate

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Two nested threshold decompositions
-/

noncomputable section
namespace QuantumLearning.WordSpectral

open Set Filter Topology Matrix
open scoped ComplexOrder MatrixOrder ComplexConjugate InnerProductSpace

variable {ι : Type} {G : ι → ι → ℝ}

/-- `PositiveSums` is given by `∀ s : Finset ι, 0 ≤ ∑ i ∈ s, ∑ j ∈ s, G i j`. -/
def PositiveSums (G : ι → ι → ℝ) : Prop :=
  ∀ s : Finset ι, 0 ≤ ∑ i ∈ s, ∑ j ∈ s, G i j

theorem PositiveSums.weight (hg : PositiveSums G) (a : ι → ℝ) (ha : ∀ i, 0 ≤ a i) :
    PositiveSums (fun i j => G i j * min (a i) (a j)) := by
  classical
  intro s
  induction s using Finset.strongInductionOn generalizing a with
  | _ s ih =>
    rcases s.eq_empty_or_nonempty with hs|hs
    · simp [hs]
    obtain ⟨k,hk,hmin⟩ := s.exists_min_image a hs
    let b i := max (a i - a k) 0
    have he (i : ι) (hi : i ∈ s) : a i = a k + b i := by
      rw [show b i = a i - a k from max_eq_left (sub_nonneg.mpr (hmin i hi))]
      ring
    have hb : b k = 0 := by simp [b]
    have hh (i : ι) : 0 ≤ b i := le_max_right _ _
    have hr : (∑ i ∈ s, ∑ j ∈ s, G i j * min (b i) (b j)) =
        ∑ i ∈ s.erase k, ∑ j ∈ s.erase k, G i j * min (b i) (b j) := by
      have cut (f : ι → ℝ) (hf : f k = 0) : ∑ i ∈ s, f i = ∑ i ∈ s.erase k, f i := by
        simpa only [hf,add_zero] using (Finset.sum_erase_add _ f hk).symm
      refine (cut (fun i => ∑ j ∈ s, G i j * min (b i) (b j)) ?_).trans ?_
      · exact Finset.sum_eq_zero fun j _ => by rw [hb, min_eq_left (hh j),mul_zero]
      refine Finset.sum_congr rfl fun i _ => cut _ ?_
      rw [hb, min_eq_right (hh i),mul_zero]
    have h₂ := ih _ (Finset.erase_ssubset hk) b hh
    calc
      _ = (∑ i ∈ s, ∑ j ∈ s, G i j) * a k +
          (∑ i ∈ s, ∑ j ∈ s, G i j * min (b i) (b j)) := by
        simp only [Finset.sum_mul, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun j hj => ?_
        rw [he i hi, he j hj, min_add_add_left, mul_add]
      _ ≥ 0 := by rw [hr]; exact add_nonneg (mul_nonneg (hg s) (ha k)) h₂

end QuantumLearning.WordSpectral


end

end Papers.quantum_learning_and_measurement
