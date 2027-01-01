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

public import Papers.quantum_learning_and_measurement.VectorGrowth

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Cyclic labels for retaining k coordinates in k plus one levels
-/

open Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate

noncomputable section
namespace Phase.VectorMemory


variable {ι : Type} [Fintype ι] [DecidableEq ι] [AddGroup ι]
variable {S : Finset ι} {s r i : ι} {j : ℕ}

/-- A label s represents the translate S+s. -/
def mark (S : Finset ι) (s i : ι) : ℝ := if i-s ∈ S then 1 else 0

omit [Fintype ι] in
theorem mark_sq (S : Finset ι) (s i : ι) : mark S s i ^2 = mark S s i := by
  unfold mark
  split <;> norm_num

omit [Fintype ι] in
theorem mark_nonneg (S : Finset ι) (s i : ι) : 0 ≤ mark S s i := by
  unfold mark
  split <;> norm_num

theorem label_sum (S : Finset ι) (i : ι) : ∑ s, mark S s i = S.card := by
  rw [(show ∑ s, mark S s i = ∑ j : ι, if j ∈ S then (1:ℝ) else 0 from
    (Equiv.subLeft i).sum_comp (fun j => if j ∈ S then (1:ℝ) else 0))]
  simp [Finset.sum_ite_mem]

theorem coord_sum (S : Finset ι) (s : ι) : ∑ i, mark S s i = S.card := by
  rw [(show ∑ i, mark S s i = ∑ j : ι, if j ∈ S then (1:ℝ) else 0 from
    (Equiv.subRight s).sum_comp (fun j => if j ∈ S then (1:ℝ) else 0))]
  simp [Finset.sum_ite_mem]

/-- A transition acts on the stored classical label. Its distribution is
the probability of the corresponding Kraus outcome at the nominal point. -/
def draw (k j : ℕ) (s r : ι) : ℝ :=
  1/f (Fintype.card ι) k (j+1) +
    if s=r then 1-(Fintype.card ι : ℝ)/f (Fintype.card ι) k (j+1) else 0

omit [AddGroup ι] in
theorem draw_symm (k j : ℕ) (s r : ι) : draw k j s r = draw k j r s := by
  unfold draw
  simp only [eq_comm (a := s)]

omit [AddGroup ι] in
theorem draw_pos (k j : ℕ) (s r : ι) : 0 < draw k j s r := by
  have hp : 0 < Fintype.card ι := Fintype.card_pos_iff.mpr ⟨s⟩
  have hf := f_pos hp (Nat.succ_pos j) k
  refine add_pos_of_pos_of_nonneg (one_div_pos.mpr hf) ?_
  split
  · apply sub_nonneg.mpr
    rw [div_le_one hf]
    exact (f_one _ k).symm.le.trans (f_mono_time _ _ (Nat.succ_pos j))
  exact le_rfl

omit [AddGroup ι] in
theorem draw_sum (k j : ℕ) (s : ι) : ∑ r, draw k j s r = 1 := by
  simp only [draw,Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,
    nsmul_eq_mul,Fintype.sum_ite_eq]
  ring

omit [AddGroup ι] in
theorem draw_uniform (k j : ℕ) (r : ι) : ∑ s, draw k j s r = 1 := by
  simpa only [draw_symm k j r] using draw_sum k j r

/-- `selected` is given by `∑ r, draw S.card j s r * mark S r i`. -/
def selected (S : Finset ι) (j : ℕ) (s i : ι) :=
  ∑ r, draw S.card j s r * mark S r i

theorem selected_eq (S : Finset ι) (j : ℕ) (s i : ι) :
    selected S j s i = S.card / f (Fintype.card ι) S.card (j+1) +
      (1 - (Fintype.card ι : ℝ) / f (Fintype.card ι) S.card (j+1)) * mark S s i := by
  simp only [selected,draw,add_mul,Finset.sum_add_distrib,← Finset.mul_sum,label_sum,ite_mul,
    zero_mul,Fintype.sum_ite_eq]
  ring

end Phase.VectorMemory


end

end Papers.quantum_learning_and_measurement
