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

public import Papers.quantum_learning_and_measurement.UnitaryMeter

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Independent calls to an adapted sensor
-/

open Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate

noncomputable section
namespace Phase.UnitaryMemory


open Phase.VectorMemory

variable {r p m h : ℕ} {D : Matrix (Fin r) (Fin p) ℝ} {K : MatrixPath r p}
  {E F H J : Type} [Fintype E] [DecidableEq E] [Fintype H] [Fintype J]

variable {a : H → ℝ} {b : H → Fin r → ℝ}

theorem Columns.fresh (hc : Columns (m : ℝ) a b) (hr : 0 < r) :
    Columns ((m:ℝ)+1)
      (fun y : H × Direction r => a y.1 * col none y.2)
      (fun y i => b y.1 i * col none y.2 + a y.1 * col (some i) y.2) := by
  constructor
  · exact fun y => mul_ne_zero (hc.nz y.1)
      (read_nonzero (by simpa using hr : 0 < Fintype.card (Fin r)) y.2)
  · rw [Fintype.sum_prod_type]
    refine Eq.trans ?_ hc.mass
    refine Finset.sum_congr rfl fun w _ => ?_
    simp only [mul_pow,← Finset.mul_sum]
    have hh := col_dot (p:=r) none none
    simp only [← sq,ite_true] at hh
    rw [hh,mul_one]
  · intro i
    rw [Fintype.sum_prod_type]
    refine Eq.trans ?_ (hc.center i)
    refine Finset.sum_congr rfl fun w _ => ?_
    calc
      _ = ∑ y, (a w*b w i)*(col none y*col (p:=r) none y) +
               ∑ y, (a w)^2 * (col none y*col (some i) y) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun y _ => ?_
        ring
      _ = _ := by simp only [← Finset.mul_sum,col_dot]; simp
  intro i t
  rw [Fintype.sum_prod_type]
  simp only [snap_gram,Finset.sum_add_distrib,← Finset.sum_mul,hc.gram,hc.mass]
  split <;> simp

theorem ready_scalar (r : ℕ) (a : ℝ) :
    ready r *ᵥ (fun _ => a) = a • basis none := by
  ext j
  simp [ready,Matrix.mulVec,dotProduct,mul_comm]

theorem fresh_induction (hk : Adapted K D) (hr : 0 < r) (m : ℕ) :
    ∃ (H : Type) (_h : Fintype H) (a : H → ℝ) (b : H → Fin r → ℝ),
      Emits K D m (fun w (_ : Unit) => a w) (fun w i _ => b w i) ∧
      Columns (m:ℝ) a b := by
  induction m with
  | zero =>
    refine ⟨Unit,inferInstance,fun _ => 1,fun _ _ => 0,?_,?_⟩
    · exact Emits.start (by simp) (fun _ _ => rfl)
    constructor <;> simp
  | succ m ih =>
    obtain ⟨H,hH,a,b,hx,hc⟩ := ih
    have hn := hc.fresh hr
    rw [← Nat.cast_succ] at hn
    refine ⟨H × Direction r,inferInstance,_,_,?_,hn⟩
    refine hx.next hk (fun _ => ready r) (fun _ => readRow) (fun _ => ready_ok r)
      (fun _ => rows_complete (Fin r)) a (fun w => ready_scalar r (a w)) ?_ ?_
    · intro w j
      rw [mulVec_smul,row_action]
      rfl
    intro w j i
    rw [ready_scalar,add_comm,mulVec_add,mulVec_smul,mulVec_smul,row_action,row_action]
    rfl

theorem Reads.independent (hk : Adapted K D) (hr : 0 < r) (m : ℕ) :
    Reads K D m Unit (f r 0 m / r) := by
  obtain ⟨H,hH,a,b,hx,hc⟩ := fresh_induction hk hr m
  obtain ⟨Y,hm,hy⟩ := hx.read (1 : Matrix Unit Unit ℝ) (by simp)
  simp only [one_mulVec] at hy
  rw [f_classical,mul_div_cancel_right₀ _ (by positivity : (r:ℝ) ≠ 0)]
  refine ⟨H,Unit,hH,inferInstance,Y,fun w => a w.1,fun w i => b w.1 i,hm,?_,hy⟩
  constructor
  · exact fun w => hc.nz w.1
  · simpa [Fintype.sum_prod_type] using hc.mass
  · intro i
    simpa [Fintype.sum_prod_type] using hc.center i
  intro i t
  simpa [Fintype.sum_prod_type] using hc.gram i t

end Phase.UnitaryMemory


end

end Papers.quantum_learning_and_measurement
