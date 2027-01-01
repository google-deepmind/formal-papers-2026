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

public import Papers.quantum_learning_and_measurement.ResetBridgeDecision

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Optimal equal-prior decisions for each fixed record
-/

open Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate
open Phase Phase.Metrology

noncomputable section
namespace QuantumLearning.Reset.Testing

universe u v
variable {n : Type u} [Fintype n] [DecidableEq n] [Nonempty n]
variable {V : Submodule ℝ (Mat n)} {X Y F G Z J S T : Mat n} {M : ℕ}
variable {Ω : Type v} [Fintype Ω]
namespace Decision
variable {H : Ω → Mat (Fin M → n)} {q : Ω → ℝ}


/-- `bayes` is given by `if law H X i ≤ law H Y i then 1 else 0`. -/
def bayes (H : Ω → Mat (Fin M → n)) (X Y : Mat n) (i : Ω) : ℝ :=
  if law H X i ≤ law H Y i then 1 else 0

omit [DecidableEq n] [Nonempty n] [Fintype Ω] in
theorem bayes_rule (H : Ω → Mat (Fin M → n)) (X Y : Mat n) :
    Rule (bayes H X Y) := by
  intro i
  unfold bayes
  split <;> norm_num

omit [DecidableEq n] [Nonempty n] in
theorem bayes_best (H : Ω → Mat (Fin M → n)) (X Y : Mat n) (hq : Rule q) :
    success H X Y q ≤ success H X Y (bayes H X Y) := by
  unfold success
  refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun i _ => ?_) (by norm_num)
  unfold bayes
  obtain ⟨h₁,h₂⟩ := hq i
  split
  · rename_i h
    linarith only [mul_nonneg (sub_nonneg.mpr h₂) (sub_nonneg.mpr h)]
  · rename_i h
    linarith only [mul_nonneg h₁ (sub_nonneg.mpr (not_le.mp h).le)]

omit [Nonempty n] in
theorem Valid.bayes_value (h : Valid V H) (hx : proc V X) (hy : proc V Y) :
    success H X Y (bayes H X Y) = (1+variation H X Y)/2 := by
  have he (i : Ω) :
      (1-bayes H X Y i) * law H X i + bayes H X Y i * law H Y i =
        (law H X i + law H Y i + |law H Y i - law H X i|) / 2 := by
    unfold bayes
    split
    · rename_i h
      rw [abs_of_nonneg (sub_nonneg.mpr h)]
      ring
    · rename_i h
      rw [abs_of_neg (sub_neg.mpr (not_le.mp h))]
      ring
  simp only [success,variation,he,← Finset.sum_div,Finset.sum_add_distrib,h.mass hx,h.mass hy]
  ring

omit [Nonempty n] in
theorem Valid.optimal (h : Valid V H) (hx : proc V X) (hy : proc V Y) :
    IsGreatest (success H X Y '' {q | Rule q}) ((1+variation H X Y)/2) := by
  refine ⟨⟨_,bayes_rule _ _ _,h.bayes_value hx hy⟩,?_⟩
  rintro _ ⟨q,hq,rfl⟩
  exact (bayes_best _ _ _ hq).trans_eq (h.bayes_value hx hy)

theorem Valid.variation_bound (h : Valid V H) (hv : traceless V)
    (hx : proc V X) (hy : proc V Y) :
    variation H X Y ≤ tAll V M X Y := by
  have he := h.upper hv hx Y (bayes_rule H X Y)
  rw [h.bayes_value hx hy] at he
  linarith only [he]

end Decision
end QuantumLearning.Reset.Testing

end

end Papers.quantum_learning_and_measurement
