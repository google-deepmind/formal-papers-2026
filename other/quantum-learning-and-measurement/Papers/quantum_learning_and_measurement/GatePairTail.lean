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

public import Papers.quantum_learning_and_measurement.GatePairHybrid
public import Papers.quantum_learning_and_measurement.GatePairTrace

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Comparing the surviving direct sums

The two sides of each comparison may have zero mass. The spaces of
the different duration records need not have equal dimensions.
-/

open Matrix Phase Phase.UnitaryMemory QuantumLearning.CombFactor
open scoped Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate
  InnerProductSpace Kronecker

noncomputable section
namespace QuantumLearning.GatePair

variable {L : ℕ} {m : Fin L → Type} [∀ i, Fintype (m i)]

/-- `tail` is given by `WithLp.toLp 2 (fun b => if k ≤ b.1.castSucc then x b.1 b.2 else 0)`. -/
def tail (k : Fin (L + 1)) (x : ∀ i, Ket (m i)) : Ket (Σ i, m i) :=
  WithLp.toLp 2 (fun b => if k ≤ b.1.castSucc then x b.1 b.2 else 0)

theorem tail_inner (k : Fin (L + 1)) (x y : ∀ i, Ket (m i)) :
    ⟪tail k x,tail k y⟫_ℂ =
      ∑ i, if k ≤ i.castSucc then ⟪x i,y i⟫_ℂ else 0 := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases h : k ≤ i.castSucc <;>
    simp [tail,h,EuclideanSpace.inner_eq_star_dotProduct,dotProduct]

theorem tail_sq (k : Fin (L + 1)) (x : ∀ i, Ket (m i)) :
    (↑(‖tail k x‖^2) : ℂ) =
      ∑ i, if k ≤ i.castSucc then (↑(‖x i‖^2) : ℂ) else 0 := by
  simp only [← self, tail_inner]

omit [∀ i, Fintype (m i)] in
theorem tail_last (x : ∀ i, Ket (m i)) : tail (Fin.last L) x = 0 := by
  ext ⟨i,j⟩
  simp [tail]

theorem tail_split (j : Fin L) (x y : ∀ i, Ket (m i)) :
    ⟪tail j.castSucc x,tail j.castSucc y⟫_ℂ =
      ⟪x j,y j⟫_ℂ + ⟪tail j.succ x,tail j.succ y⟫_ℂ := by
  have he : ⟪x j,y j⟫_ℂ = ∑ i, if j = i then ⟪x i,y i⟫_ℂ else 0 := by simp
  rw [tail_inner, tail_inner, he, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h₁ : j.castSucc ≤ i.castSucc ↔ j ≤ i := Iff.rfl
  have h₂ : j.succ ≤ i.castSucc ↔ j < i := Iff.rfl
  simp only [h₁,h₂]
  rcases lt_trichotomy j i with h|h|h
  · simp [h,h.ne,h.le]
  · simp [h]
  · simp [h.ne',h.not_ge,h.not_gt]

theorem tail_split_sq (j : Fin L) (x : ∀ i, Ket (m i)) :
    ‖tail j.castSucc x‖^2 = ‖x j‖^2 + ‖tail j.succ x‖^2 := by
  apply Complex.ofReal_injective
  rw [Complex.ofReal_add, ← self, ← self, ← self, tail_split]

/-- Recordwise comparisons built from a hybrid family with k initial
plus gates. The tail of the previous assignment is compared to the
tail after one more change. -/
theorem tail_bounds {γ : Fin L → Angle} {allowed : Fin L → Prop}
    (v : Fin (L + 1) → ∀ i, Ket (m i)) (hn : ‖tail 0 (v 0)‖ ^ 2 = 1)
    (hf : ∀ j : Fin L, v j.succ j = v (Fin.last L) j)
    (hs : ∀ j : Fin L, ‖tail j.castSucc (v j.succ)‖^2 =
      ‖tail j.castSucc (v j.castSucc)‖^2)
    (hc : ∀ j : Fin L, ‖tail j.castSucc (v j.castSucc)‖^2 * (γ j).k ≤
      ‖⟪tail j.castSucc (v j.castSucc),tail j.castSucc (v j.succ)⟫_ℂ‖)
    (hz : ∀ j, ¬ allowed j → v 0 j = 0 ∧ v (Fin.last L) j = 0) :
    Bounds γ allowed
      (fun k => Gram.pair (tail k (v 0)) (tail k (v k)))
      (fun j => Gram.pair (v 0 j) (v (Fin.last L) j)) := by
  constructor
  · refine Gram.ext hn hn ?_
    change ‖⟪tail 0 (v 0),tail 0 (v 0)⟫_ℂ‖ = 1
    rw [self, hn, Complex.ofReal_one, norm_one]
  · exact Gram.zero_of_diag (by simp [Gram.pair,tail_last]) (by simp [Gram.pair,tail_last])
  · intro j; exact tail_split_sq j (v 0)
  · intro j
    simp only [Gram.pair, ← hs j, tail_split_sq j (v j.succ), hf j]
  · intro j
    have h := hybrid (γ j) (tail j.castSucc (v 0)) _ _ (hs j) (hc j)
    rw [tail_split,hf j] at h
    exact h.trans (norm_add_le _ _)
  · intro j hj
    exact Gram.zero_of_diag (by simp [Gram.pair,(hz j hj).1]) (by simp [Gram.pair,(hz j hj).2])

end QuantumLearning.GatePair

end

end Papers.quantum_learning_and_measurement
