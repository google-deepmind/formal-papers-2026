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

public import Papers.quantum_learning_and_measurement.UnitaryBound

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Sharpness of the dimension threshold and loss at every query count
-/

open Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate

noncomputable section
namespace Phase.UnitaryMemory


open Phase.VectorMemory

variable {m r d : ℕ}

theorem loss_strict (hm : 1 < m) (hr : 0 < r) (hd : d ≤ r) :
    1 < loss m r d := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show m ≠ 0 by omega)
  let k := min r (d-1)
  have hk : k < r := by unfold k; omega
  have h0 : 0 < j := by omega
  have hf : 0 < f r k j := f_pos hr h0 _
  have hh : f r k j ≤ f r r j := f_mono le_rfl hk.le le_rfl
  have hs : Real.sqrt (↑k * f r k j) < Real.sqrt (↑r * f r r j) := by
    apply Real.sqrt_lt_sqrt (by positivity)
    exact lt_of_lt_of_le (mul_lt_mul_of_pos_right (by exact_mod_cast hk) hf)
      (mul_le_mul_of_nonneg_left hh (by positivity))
  rw [loss,one_lt_div (f_pos hr (by omega) _),← f_full,f_succ,f_succ]
  exact add_lt_add_of_le_of_lt (add_le_add_left hh _) (by gcongr)

theorem loss_eq_one_iff (hm : 1 < m) (hr : 0 < r) :
    loss m r d = 1 ↔ r < d := by
  constructor
  · intro he
    by_contra! h
    exact (loss_strict hm hr h).ne' he
  exact loss_full hr (by omega)

/-- On the unitary star, there is an explicit full-size comparator. Every
memory-d replacement has a direction whose variance ratio to this comparator
is at least the stated multiplier. Classical records are unrestricted. -/
theorem star_forces_loss (hm : 0 < m) (hr : 0 < r) (d : ℕ) :
    ∃ (Ω : Type) (_ω : Fintype Ω) (P : Ω → Params r → ℝ) (T : Ω → Params r),
      Achieved r (r+1) m P ∧ LocallyUnbiased P T ∧
      (∀ u : Params r, u ⬝ᵥ u = 1 → varianceAtZero P T u = 1/(4*(m:ℝ)^2)) ∧
      ∀ (H : Type) [Fintype H] (Q : H → Params r → ℝ) (R : H → Params r),
        Achieved r d m Q → LocallyUnbiased Q R →
        ∃ u, u ⬝ᵥ u = 1 ∧
        loss m r d * varianceAtZero P T u ≤ varianceAtZero Q R u := by
  obtain ⟨Ω,hΩ,P,T,hp,_,ht,_,_,hv⟩ := optimal_experiment hr (Nat.succ_pos r) hm
  have he : ∀ u : Params r, u ⬝ᵥ u = 1 → varianceAtZero P T u = 1/(4*(m:ℝ)^2) := by
    intro u hu
    rw [hv u hu,Nat.succ_sub_one,min_self,f_full]
    field_simp
  refine ⟨Ω,hΩ,P,T,hp,ht,he,?_⟩
  intro H _ Q R hq hR
  obtain ⟨u,hu,hl⟩ := hq.variance hr hm hR
  refine ⟨u,hu,le_trans (le_of_eq ?_) hl⟩
  rw [he u hu,loss]
  have hf := f_pos hr hm (min r (d-1))
  field_simp

end Phase.UnitaryMemory


end

end Papers.quantum_learning_and_measurement
