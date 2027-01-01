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

public import Papers.quantum_learning_and_measurement.OrderMinimum

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Diagonal Kraus realizations of the three physical channels
-/

open Matrix
open scoped ComplexOrder MatrixOrder ComplexConjugate

noncomputable section
namespace Phase.ThreeCalls



/-- Abbreviation for `Bit → ℂ`. -/
abbrev PathAmp := Bit → ℂ
/-- `Represents` is given by `∀ i j, (∑ a, A a i * conj (A a j)) = qubit x i j`. -/
def Represents {n : Type} [Fintype n] (A : n → PathAmp) (x : ℂ) : Prop :=
  ∀ i j, (∑ a, A a i * conj (A a j)) = qubit x i j

theorem phase_noise {x : ℂ} (h : ‖x‖ ≤ 1) :
    ∃ A : Bit → PathAmp, Represents A x := by
  let r : ℂ := ↑(Real.sqrt (1 - ‖x‖ ^ 2))
  have p : 0 ≤ 1 - ‖x‖ ^ 2 := sub_nonneg.mpr (by
    nlinarith only [norm_nonneg x,h])
  have e : x * conj x + r * conj r = 1 := by
    rw [Complex.mul_conj,← Complex.sq_norm]
    dsimp [r]
    rw [Complex.conj_ofReal, ← Complex.ofReal_mul, Real.mul_self_sqrt p, ← Complex.ofReal_add]
    simp
  refine ⟨![![1,x],![0,r]],?_⟩
  intro i j
  fin_cases i <;> fin_cases j <;> simp [Fin.sum_univ_two,qubit,e]

/-- `gates` is given by `x (high i) * y (mid i) * z (low i)`. -/
def gates (x y z : PathAmp) (i : Ix) : ℂ :=
  x (high i) * y (mid i) * z (low i)

/-- `channels` is given by `gates (A k.1) (B k.2.1) (C k.2.2)`. -/
def channels {l m n : Type} (A : l → PathAmp) (B : m → PathAmp) (C : n → PathAmp)
    (k : l × m × n) := gates (A k.1) (B k.2.1) (C k.2.2)

theorem gate_mixture {l m n : Type} [Fintype l] [Fintype m] [Fintype n]
    {A : l → PathAmp} {B : m → PathAmp} {C : n → PathAmp}
    {x y z : ℂ} (h : Represents A x) (p : Represents B y) (q : Represents C z)
    (i j : Ix) :
    ∑ k, channels A B C k i * conj (channels A B C k j) = state3 x y z i j := by
  unfold Represents at h p q
  rw [state3, Matrix.of_apply, mul_comm _ (qubit z _ _), mul_comm (qubit x _ _)]
  simp only [← h,← p,← q,Fintype.sum_prod_type,gates,
    channels,map_mul, Finset.mul_sum,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  apply Finset.sum_congr rfl
  intro c _
  ring

end Phase.ThreeCalls


end

end Papers.quantum_learning_and_measurement
