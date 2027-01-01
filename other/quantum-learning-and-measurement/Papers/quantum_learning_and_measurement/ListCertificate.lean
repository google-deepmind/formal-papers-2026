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

public import Papers.quantum_learning_and_measurement.ListMeasured

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-! # A certificate from the winning list
The chosen exposure uses the observed score, including at zero signal.
Neither the winning index nor the target requires optimizing over global testers.
-/

noncomputable section
namespace QuantumLearning.FifthSearch

open Set Matrix _root_.Papers.quantum_learning_and_measurement.Phase WordBinary WordFamily
    WordSelection Fifth
open scoped ComplexOrder MatrixOrder ComplexConjugate Matrix.Norms.L2Operator


variable {ι Ω : Type} {n : ι → Type} [∀ i, Fintype (n i)] [∀ i, DecidableEq (n i)]
    [∀ i, Nonempty (n i)] {slots : Ω → Finset ι} {S : Stream.Spaces n}
    {X Y : ∀ i, Mat (n i)} {α : ℝ} {k m l : ℕ}

variable (hv : ∀ i, traceless (S i)) (hx : ∀ i, proc (S i) (X i))
    (hy : ∀ i, proc (S i) (Y i))

variable (O : Scheduler slots α) (F : ∀ j, Local (menu hv hx hy j))

/-- `mark` is given by `target (achieved hv hx hy O F s j)`. -/
def mark (s : ℕ) (j : Fin 32) := target (achieved hv hx hy O F s j)

theorem nonnegative_score (hα : 0 < α) (hm : ∀ w, (slots w).card ≤ m)
    (h : (m : ℝ) ≤ α * l) (j : Fin 32) :
    0 ≤ achieved hv hx hy O F (depth l) j :=
  (returned_bound (F j) O hα hm h _ (controls (F j) O (depth l))
     (legal (F j) O (depth l))).1

variable [DecidableEq ι]
theorem implement_mark (hα : 0 < α) (hm : ∀ w, (slots w).card ≤ m)
    (h : (m : ℝ) ≤ α * l) (j : Fin 32) :
    let w := slots (word (F j) O (depth l))
    realizesGap (onWord w S) (onWord w X) (onWord w Y)
      (α * mark hv hx hy O F (depth l) j / 5) := by
  intro w
  let Z := controls (F j) O (depth l)
  let t := mark hv hx hy O F (depth l) j
  have hb := target_max (nonnegative_score hv hx hy O F hα hm h j)
  have hh : price t ≤ achieved hv hx hy O F (depth l) j := hb.1.2
  unfold achieved at hh
  rw [ratio_eq] at hh
  have hz (i : w) : cross (S i) (Z i) := legal (F j) O (depth l) i
  have h₀ (i : w) : proc (onWord w S i) (onWord w X i) := hx i
  have h₁ (i : w) : proc (onWord w S i) (onWord w Y i) := hy i
  by_cases ht : 0 < t
  · exact measured (fun i => hv i) h₀ h₁ hz ht hb.1.1.2 hα O.range.2 (norm_root32 j)
      ((le_div_iff₀ (fee_pos hα h₀ h₁ hz)).mp hh)
  · exact trivial_gap hv (mul_nonpos_of_nonneg_of_nonpos hα.le (le_of_not_gt ht))

variable [Fintype Ω] [Nonempty Ω]

theorem mark_bounds (hα : 0 < α) (hm : ∀ w, (slots w).card ≤ m)
    (h : (m : ℝ) ≤ α * l) {j : Fin 32} (hj : ∀ k, achieved hv hx hy O F (depth l) k ≤
      achieved hv hx hy O F (depth l) j) :
    familyT slots S X Y ≤ mark hv hx hy O F (depth l) j ∧
      mark hv hx hy O F (depth l) j ≤ 1 := by
  have hb := target_max (nonnegative_score hv hx hy O F hα hm h j)
  refine ⟨?_,hb.1.1.2⟩
  by_cases ht : 0 < familyT slots S X Y
  · exact (search_target hv hx hy O F hα hm h ht hj).1
  · exact (le_of_not_gt ht).trans hb.1.1.1

end QuantumLearning.FifthSearch

end

end Papers.quantum_learning_and_measurement
