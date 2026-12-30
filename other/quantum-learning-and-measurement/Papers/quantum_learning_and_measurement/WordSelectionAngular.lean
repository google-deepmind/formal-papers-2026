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

public import Papers.quantum_learning_and_measurement.WordSelectionDirected

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Retaining the full binary guarantee with an approximate scheduler
-/

noncomputable section
namespace QuantumLearning.WordSelection

open Set Filter Topology Matrix _root_.Papers.quantum_learning_and_measurement.Phase
    _root_.Papers.quantum_learning_and_measurement.Phase.Metrology
open scoped ComplexOrder MatrixOrder ComplexConjugate

open WordFamily WordBinary

variable {ι Ω : Type} {n : ι → Type} [∀ i, Fintype (n i)] [∀ i, DecidableEq (n i)]
    [∀ i, Nonempty (n i)] {slots : Ω → Finset ι} {S : Stream.Spaces n}
    {X Y D : ∀ i, Mat (n i)} {α : ℝ} {s m : ℕ}

variable (hv : ∀ i, traceless (S i)) (hx : ∀ i, proc (S i) (X i))
    (hy : ∀ i, proc (S i) (Y i))

variable (O : Scheduler slots α) (F : ∀ j, Local (binary hv hx hy j))
    [Fintype Ω] [Nonempty Ω]

theorem angular (hm : ∀ w, (slots w).card ≤ m) (hs : 1 + 6 * (m : ℝ) ≤ factor s)
    {j : Fin 32} (hb : ∀ k, contrast hv hx hy O F s k ≤ contrast hv hx hy O F s j) :
    63 / 64 * (α * maxK slots S X Y) ≤ contrast hv hx hy O F s j := by
  obtain ⟨w, hw⟩ := maxK_eq slots S X Y
  obtain ⟨Z, hz, he⟩ := Stream.kappa_attained (V := onWord (slots w) S)
    (X := onWord (slots w) X) (Y := onWord (slots w) Y)
    (fun i => hv i) (fun i => hx i) (fun i => hy i)
  have hg : Stream.binaryScore (onWord (slots w) X) (onWord (slots w) Y) Z =
      maxK slots S X Y := he.trans hw.symm
  obtain ⟨k, hk⟩ := Stream.binaryDirected_exists (V := onWord (slots w) S)
    (X := onWord (slots w) X) (Y := onWord (slots w) Y)
    (fun i => hx i) (fun i => hy i) hz
  rw [hg] at hk
  refine le_trans ?_ ((directed hv hx hy O F hm hs w Z hz k).trans (hb k))
  have hp := maxK_nonneg slots hv hx hy
  have ha := O.range.1
  have hl := (mul_le_mul_of_nonneg_right Stream.cos_grid_199.le hp).trans hk
  linarith only [mul_nonneg ha hp, mul_le_mul_of_nonneg_left hl ha]

variable [DecidableEq ι]

include hv hx hy O in
theorem limit : α * familyT slots S X Y ≤ min 1 (21/32 * (α * maxK slots S X Y)) := by
  have h := familyT_upper slots hv hx hy
  have hh := mul_le_mul_of_nonneg_left h O.range.1
  apply le_min
  · exact (hh.trans (mul_le_mul_of_nonneg_left (min_le_left _ _) O.range.1)).trans
      (by simpa only [mul_one] using O.range.2)
  · rw [mul_left_comm]
    exact hh.trans (mul_le_mul_of_nonneg_left (min_le_right _ _) O.range.1)

end QuantumLearning.WordSelection


end

end Papers.quantum_learning_and_measurement
