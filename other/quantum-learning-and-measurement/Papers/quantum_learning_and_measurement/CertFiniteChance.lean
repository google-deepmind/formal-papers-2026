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

public import Papers.quantum_learning_and_measurement.CertFiniteProjection

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Uniform lower probabilities by testing against arbitrary nonnegative payoffs
-/

noncomputable section
namespace Phase.Certification.Finite

open Set Filter Topology Matrix
open scoped ComplexOrder MatrixOrder ComplexConjugate Matrix.Norms.L2Operator Kronecker

variable {ι κ μ : Type} [Fintype ι] [Fintype κ] [Fintype μ]
variable {p q : ℝ} {P : ι → Prop}

/-- `Often` is given by `∀ g : ι → ℝ, (∀ i, 0 ≤ g i) → (∀ i, P i → 1 ≤ g i) → p * Fintype.card ι ≤
∑ i, g i`. -/
def Often (p : ℝ) (P : ι → Prop) :=
  ∀ g : ι → ℝ, (∀ i, 0 ≤ g i) → (∀ i, P i → 1 ≤ g i) → p * Fintype.card ι ≤ ∑ i, g i

theorem Often.mono {Q : ι → Prop} (hp : Often p P) (hh : ∀ i, P i → Q i) : Often p Q :=
  fun g h hg => hp g h fun i hi => hg i (hh i hi)

theorem Often.lower (hp : Often p P) (hh : q ≤ p) : Often q P :=
  fun g h hg => (mul_le_mul_of_nonneg_right hh (by positivity)).trans (hp g h hg)

theorem Often.pay (hp : Often p P) (g : ι → ℝ) (hg : ∀ i, 0 ≤ g i)
    {a : ℝ} (ha : 0 ≤ a) (hr : ∀ i, P i → a ≤ g i) :
    p * Fintype.card ι * a ≤ ∑ i, g i := by
  rcases ha.eq_or_lt with e | e
  · rw [← e,mul_zero]
    exact Finset.sum_nonneg fun i _ => hg i
  · have h := hp (fun i => g i / a) (fun i => div_nonneg (hg i) ha)
      (fun i hi => (one_le_div e).mpr (hr i hi))
    rw [← Finset.sum_div] at h
    exact (le_div_iff₀ e).mp h

theorem Often.join {Q : ι × κ → Prop} (hp : Often p P) (hq : 0 ≤ q)
    (hh : ∀ i, P i → Often q (fun j => Q (i, j))) :
    Often (p*q) Q := by
  intro g h hg
  have he := hp.pay (fun i => ∑ j, g (i,j))
    (fun i => Finset.sum_nonneg fun j _ => h (i,j)) (mul_nonneg hq (Nat.cast_nonneg _))
    (fun i hi => hh i hi (fun j => g (i,j)) (fun j => h _) (fun j => hg _))
  rw [Fintype.sum_prod_type,Fintype.card_prod,Nat.cast_mul]
  exact (le_of_eq (by ring)).trans he

end Phase.Certification.Finite


end

end Papers.quantum_learning_and_measurement
