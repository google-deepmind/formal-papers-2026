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
# Using a positive number of coherent memory modes
-/

open Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate

noncomputable section
namespace Phase.UnitaryMemory


open Phase.VectorMemory

variable {r p m h : ℕ} {D : Matrix (Fin r) (Fin p) ℝ} {K : MatrixPath r p}
  {E F H J : Type} [Fintype E] [DecidableEq E] [Fintype H] [Fintype J]

variable [NeZero r] {S : Finset (Fin r)} {l : H → Fin r} {u : H → ℝ}

omit [NeZero r] in
theorem balanced_prod (hu : Balanced l u) (k j : ℕ) :
    Balanced (fun w : H × Fin r => w.2)
     (fun w => u w.1 * Real.sqrt (draw k j (l w.1) w.2)) := by
  have he := hu.succ k j
  refine ⟨fun w => he.pos ⟨w.1,w.2⟩,fun g => ?_⟩
  have hm := he.mean g
  rw [Fintype.sum_prod_type]
  rw [Fintype.sum_sigma] at hm
  exact hm

theorem cyclic_induction (hk : Adapted K D) (hs : 0 < S.card) (m : ℕ) :
    ∃ (H : Type) (_h : Fintype H) (l : H → Fin r) (u : H → ℝ),
    Balanced l u ∧ Emits K D m
      (fun w => u w • (basis none : Option S → ℝ))
      (fun w i => u w • tangent S m (l w) i) := by
  induction m with
  | zero =>
    have hr : 0 < Fintype.card (Fin r) := Fintype.card_pos
    have hb := balanced_start hr
    refine ⟨Fin r,inferInstance,id,startWeight (Fin r),hb,Emits.start ?_ ?_⟩
    · simpa [basis,ite_pow] using hb.mass hr
    intro w i
    ext j
    simp [tangent,level]
  | succ m ih =>
    obtain ⟨H,hH,l,u,hu,hx⟩ := ih
    refine ⟨H × Fin r,inferInstance,_,_,balanced_prod hu S.card m,?_⟩
    refine hx.next hk (fun w => expand S (l w)) (fun w => compress S m (l w))
      (fun _ => expand_isometry _ _) (fun _ => kraus_complete hs _ _) u ?_ ?_ ?_
    · intro w
      rw [mulVec_smul,expand_zero]
    · intro w j
      rw [mulVec_smul,compress_zero,smul_smul]
    intro w j t
    have he := step_rule hs m (l w) j t
    rw [expand_zero,generator_vacuum] at he
    rw [mulVec_smul,← smul_add,mulVec_smul,he,smul_smul]

theorem weighted_read {α : Type} [Fintype α] [DecidableEq α] (s : ℝ)
    (x y : Option α → ℝ) :
    (∑ z, (readBasis α *ᵥ (s • x)) z * (readBasis α *ᵥ (s • y)) z) = s^2 * (x ⬝ᵥ y) := by
  rw [← dotProduct,read_inner,smul_dotProduct,dotProduct_smul]
  simp [sq,mul_assoc]

theorem cyclic_columns (hs : 0 < S.card) (hu : Balanced l u) (m : ℕ) :
    Columns (f r S.card m / r)
      (fun w : H × Option S => (readBasis S *ᵥ (u w.1 • basis none)) w.2)
      (fun w i => (readBasis S *ᵥ (u w.1 • tangent S m (l w.1) i)) w.2) := by
  constructor
  · intro w
    rw [mulVec_smul,Pi.smul_apply,smul_eq_mul]
    exact mul_ne_zero (hu.pos _).ne' (read_nonzero (by simpa using hs) w.2)
  · rw [Fintype.sum_prod_type]
    refine Eq.trans ?_ (hu.mass Fintype.card_pos)
    refine Finset.sum_congr rfl fun w _ => ?_
    simp only [sq,weighted_read]
    simp [dotProduct,basis]
  · intro i
    rw [Fintype.sum_prod_type]
    refine Finset.sum_eq_zero fun w _ => ?_
    simp only [weighted_read]
    simp [dotProduct,basis,tangent,addr]
  intro i t
  rw [Fintype.sum_prod_type]
  simp only [weighted_read]
  rw [hu.mean (fun s => tangent S m s i ⬝ᵥ tangent S m s t)]
  have hh := tangent_sum hs m i t
  simp_rw [read_inner] at hh
  rw [hh,Fintype.card_fin]
  split <;> simp

theorem Reads.cyclic (hk : Adapted K D) (hs : 0 < S.card) (m : ℕ) :
    Reads K D m (Option S) (f r S.card m / r) := by
  obtain ⟨H,hH,l,u,hu,hx⟩ := cyclic_induction hk hs m
  obtain ⟨Y,hm,hy⟩ := hx.read (readBasis S) (read_orthogonal S)
  exact ⟨H,Option S,hH,inferInstance,Y,_,_,hm,cyclic_columns hs hu m,hy⟩

end Phase.UnitaryMemory


end

end Papers.quantum_learning_and_measurement
