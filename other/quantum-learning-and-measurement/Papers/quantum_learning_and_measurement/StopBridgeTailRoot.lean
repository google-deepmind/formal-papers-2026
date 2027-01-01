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

public import Papers.quantum_learning_and_measurement.StopBridgeTail

@[expose] public section

namespace Papers.quantum_learning_and_measurement
open Matrix Finset Module
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate
  InnerProductSpace Kronecker
noncomputable section
namespace Phase.MemorySchedule
open Phase.VectorMemory

variable {p : ℕ}

/-- `root` is given by `fun i => Real.sqrt (x i)`. -/
def root (x : Profile p) : Profile p := fun i => Real.sqrt (x i)
/-- `boost` is given by `fun i => (1 + root x i)^2`. -/
def boost (x : Profile p) : Profile p := fun i => (1 + root x i)^2
/-- `gain` is given by `p + 2 * ∑ i, root x i`. -/
def gain (x : Profile p) : ℝ := p + 2 * ∑ i, root x i

variable {x y : Profile p} {j : ℕ}

theorem root_nonneg (x : Profile p) (i : Fin p) : 0 ≤ root x i := Real.sqrt_nonneg _

theorem boost_pos (x : Profile p) (i : Fin p) : 0 < boost x i := by
  unfold boost root
  positivity

theorem gain_nonneg (x : Profile p) : 0 ≤ gain x := by
  unfold gain root
  positivity

theorem Sorted.root_order (hx : Sorted x) : Antitone (root x) :=
  fun _ _ h => Real.sqrt_le_sqrt (hx.ordered h)

theorem Sorted.boost (hx : Sorted x) : Sorted (boost x) := by
  refine ⟨fun i => (boost_pos x i).le,?_⟩
  intro i l hi
  exact pow_le_pow_left₀ (add_nonneg zero_le_one (root_nonneg _ _))
    (add_le_add_right (hx.root_order hi) _) _

theorem root_sq (hx : ∀ i, 0 ≤ x i) (i : Fin p) : root x i ^ 2 = x i :=
  Real.sq_sqrt (hx i)

theorem root_boost (x : Profile p) (i : Fin p) :
    root (boost x) i = 1 + root x i :=
  Real.sqrt_sq (add_nonneg zero_le_one (root_nonneg x i))

theorem boost_split (hx : ∀ i, 0 ≤ x i) :
    boost x = fun i => x i + 1 + 2 * root x i := by
  funext i
  unfold boost
  linarith only [root_sq hx i]

theorem boost_total (hx : ∀ i, 0 ≤ x i) :
    ∑ i, boost x i = (∑ i, x i) + gain x := by
  rw [boost_split hx,gain]
  simp [sum_add_distrib,← Finset.mul_sum,add_assoc]

/-- The tangent inequality, propagated backwards in decreasing order.
A zero reference entry is handled by the vanishing of the remaining tail. -/
theorem TailLE.root_bound (h : TailLE x y) (hx : ∀ i, 0 ≤ x i) (hy : Sorted y)
    (j : ℕ) (d : ℝ) (hd : ∀ i : Fin p, i.val = j → root y i ≤ d) :
    tail (root x) j ≤ tail (root y) j ∧
      2*d*(tail (root x) j-tail (root y) j) ≤ tail x j-tail y j := by
  by_cases hj : p ≤ j
  · simp only [tail_out _ hj,sub_self,mul_zero,le_refl,and_self]
  have hj' : j ≤ p := by omega
  clear hj
  induction hj' using Nat.decreasingInduction generalizing d with
  | self => simp only [tail_out _ le_rfl,sub_self,mul_zero,le_refl,and_self]
  | of_succ j hj ih =>
    let i : Fin p := ⟨j,hj⟩
    obtain ⟨hl,hr⟩ := ih (root y i) (fun l he => hy.root_order (show i ≤ l by
      change j ≤ l.val
      omega))
    have he : 2 * root y i * (tail (root x) j - tail (root y) j) ≤ tail x j - tail y j := by
      rw [tail_cons _ hj,tail_cons (root y) hj,tail_cons x hj,tail_cons y hj]
      change 2 * root y i * (root x i + _ - (root y i + _)) ≤ x i + _ - (y i + _)
      nlinarith only [hr,root_sq hx i,root_sq hy.nonneg i,sq_nonneg (root x i-root y i)]
    have hh : tail (root x) j ≤ tail (root y) j := by
      rcases (hy.nonneg i).eq_or_lt with hz|hp
      · have hz' := h.drops hx (hy.zero_from hz.symm) i le_rfl
        rw [tail_cons _ hj,tail_cons (root y) hj]
        exact add_le_add (Real.sqrt_le_sqrt (hz'.trans hz).le) hl
      · have hi : 0 < 2 * root y i := mul_pos (by norm_num) (Real.sqrt_pos.mpr hp)
        exact sub_nonpos.mp (nonpos_of_mul_nonpos_right (he.trans (sub_nonpos.mpr (h j))) hi)
    exact ⟨hh,(mul_le_mul_of_nonpos_right (mul_le_mul_of_nonneg_left (hd i rfl)
      (by norm_num)) (sub_nonpos.mpr hh)).trans he⟩

theorem TailLE.roots (h : TailLE x y) (hx : ∀ i, 0 ≤ x i) (hy : Sorted y) :
    TailLE (root x) (root y) := by
  intro j
  by_cases hj : j < p
  · exact (h.root_bound hx hy j (root y ⟨j,hj⟩)
      (fun i hi => le_of_eq (congrArg _ (Fin.ext hi)))).1
  rw [tail_out _ (le_of_not_gt hj),tail_out _ (le_of_not_gt hj)]

theorem TailLE.increases (h : TailLE x y) (hx : ∀ i, 0 ≤ x i) (hy : Sorted y) :
    TailLE (boost x) (boost y) := by
  intro j
  rw [boost_split hx,boost_split hy.nonneg,tail_add,tail_add,tail_add,tail_add,
    tail_mul,tail_mul]
  exact add_le_add (add_le_add_left (h j) _)
    (mul_le_mul_of_nonneg_left (h.roots hx hy j) (by norm_num))

end Phase.MemorySchedule
end

end Papers.quantum_learning_and_measurement
