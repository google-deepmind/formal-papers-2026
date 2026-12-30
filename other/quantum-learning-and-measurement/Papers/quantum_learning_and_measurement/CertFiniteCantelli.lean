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

public import Papers.quantum_learning_and_measurement.CertFiniteChance

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# An explicit one-sided bound for the retained energy
-/

noncomputable section
namespace Phase.Certification.Finite

open Set Filter Topology Matrix
open scoped ComplexOrder MatrixOrder ComplexConjugate Matrix.Norms.L2Operator Kronecker

variable {ι κ μ : Type} [Fintype ι] [Fintype κ] [Fintype μ]
variable {p q : ℝ} {P : ι → Prop}

theorem certain {P : ι → Prop} (hh : ∀ i, P i) : Often 1 P := by
  intro g _ hg
  simpa using (Finset.sum_le_sum (s := Finset.univ) fun i _ => hg i (hh i))

theorem cantelli_step (x a g : ℝ) (ha : 0 ≤ a) (hg : 0 ≤ g)
    (h : a / 3 ≤ x → 1 ≤ g) :
    180*a*x - 56*a^2 - 36*x^2 ≤ 169*a^2*g := by
  rcases le_or_gt (a/3) x with he|he
  · nlinarith only [sq_nonneg (6*x-15*a),mul_nonneg (sq_nonneg a) (sub_nonneg.mpr (h he))]
  · have h₁ : 13*a ≤ 15*a-6*x := by linarith only [he]
    nlinarith only [pow_le_pow_left₀ (by positivity) h₁ 2,mul_nonneg (sq_nonneg a) hg]

theorem cantelli (f : ι → ℝ) {a : ℝ} (ha : 0 ≤ a)
    (hm : ∑ i, f i = (Fintype.card ι : ℝ) * a)
    (hs : ∑ i, (f i) ^ 2 ≤ Fintype.card ι * 2 * a ^ 2) :
    Often (4/13) (fun i => a/3 ≤ f i) := by
  rcases ha.eq_or_lt with e|e
  · intro g h hg
    rw [← e] at hs
    have hq (i : ι) : f i = 0 := by
      have ht := Finset.single_le_sum (f := fun k => (f k)^2)
        (fun k _ => sq_nonneg _) (Finset.mem_univ i)
      nlinarith only [ht,hs]
    exact ((certain (P := fun i => a/3 ≤ f i) (fun i => by rw [← e,hq]; norm_num)).lower
      (by norm_num : (4:ℝ)/13 ≤ 1)) g h hg
  · intro g h hg
    have hx := Finset.sum_le_sum (s := Finset.univ)
      fun i _ => cantelli_step (f i) a (g i) ha (h i) (hg i)
    simp only [Finset.sum_sub_distrib,← Finset.mul_sum,Finset.sum_const,Finset.card_univ,
      nsmul_eq_mul,hm] at hx
    apply le_of_mul_le_mul_left _ (show 0 < 169*a^2 by positivity)
    linarith only [hx,hs]

end Phase.Certification.Finite


end

end Papers.quantum_learning_and_measurement
