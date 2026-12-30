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

public import Papers.quantum_learning_and_measurement.UnitaryFresh
public import Papers.quantum_learning_and_measurement.UnitaryCyclic

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# The finite-memory multiplier and all memory sizes
-/

open Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate

noncomputable section
namespace Phase.UnitaryMemory


open Phase.VectorMemory

variable {r p m h : ℕ} {D : Matrix (Fin r) (Fin p) ℝ} {K : MatrixPath r p}
  {E F H J : Type} [Fintype E] [DecidableEq E] [Fintype H] [Fintype J]

variable {d : ℕ}

/-- Maximum scalar covariance factor over all unitary sensors with
the displayed query budget, target derivative rank and memory dimension. -/
def loss (m r d : ℕ) : ℝ := r * (m:ℝ)^2 / f r (min r (d-1)) m

theorem loss_pos (hr : 0 < r) (hm : 0 < m) (d : ℕ) : 0 < loss m r d := by
  exact div_pos (by positivity) (f_pos hr hm _)

theorem loss_full (hr : 0 < r) (hm : 0 < m) (hd : r < d) : loss m r d = 1 := by
  rw [loss,min_eq_left (by omega : r ≤ d-1),f_full,div_self (by positivity)]

theorem loss_minimal (hr : 0 < r) (hm : 0 < m) : loss m r 1 = m := by
  simp only [loss,Nat.sub_self,Nat.min_zero,f_classical]
  field_simp

theorem Adapted.design (hk : Adapted K D) (hr : 0 < r) (hd : 0 < d) (m : ℕ) :
    ∃ (E : Type) (_e : Fintype E) (_de : DecidableEq E), Fintype.card E ≤ d ∧
      Reads K D m E (f r (min r (d-1)) m / r) := by
  by_cases h : 1 < d
  · let _ : NeZero r := ⟨hr.ne'⟩
    let k := min r (d-1)
    have hk' : k ≤ r := min_le_left _ _
    let S := Finset.univ.map (Fin.castLEEmb hk')
    have hs : S.card = k := by simp [S]
    have hs' : 0 < S.card := by rw [hs]; exact lt_min hr (by omega)
    refine ⟨Option S,inferInstance,inferInstance,?_,?_⟩
    · simp [hs,k]
      omega
    simpa only [hs,k] using Reads.cyclic hk hs' m
  have he : d = 1 := by omega
  subst d
  exact ⟨Unit,inferInstance,inferInstance,by simp,by simpa using Reads.independent hk hr m⟩

end Phase.UnitaryMemory


end

end Papers.quantum_learning_and_measurement
