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

public import Papers.quantum_learning_and_measurement.StopBridgeOpRank

@[expose] public section

namespace Papers.quantum_learning_and_measurement
open Matrix QuantumLearning.CombFactor Finset Module
open scoped Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate
  InnerProductSpace Kronecker
noncomputable section
namespace Phase.Operations
open Phase.UnitaryMemory

variable {n a b e h k s d r : Type} [Fintype n] [DecidableEq n]
  [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b] [Fintype e] [DecidableEq e]
  [Fintype h] [DecidableEq h] [Fintype k] [DecidableEq k] [Fintype s] [DecidableEq s]
  [Fintype d] [DecidableEq d] [Fintype r] [DecidableEq r]
  {m p : ℕ} {f : (Fin p → ℝ) → Mat n} {A : Option (Fin p) → Mat n}
variable {N : Matrix (b × e) a ℂ} {D : Fin p → Operation a b} {Φ : Operation n a}
  {Y : Images p a (b × e)} {K : Matrix (b × h) (Slots m n × a) ℂ}

/-- `directions` is given by `Submodule.span ℂ (Set.range A)`. -/
def directions (A : Axis p → Mat n) := Submodule.span ℂ (Set.range A)

omit [DecidableEq n] in
theorem directions_bound (A : Axis p → Mat n) :
    finrank ℂ (directions A) ≤ min (p+1) (Fintype.card n ^ 2) := by
  classical
  apply le_min
  · have ht := finrank_span_le_card (R:=ℂ) (Set.range A)
    rw [Set.toFinset_card] at ht
    exact ht.trans ((Fintype.card_range_le A).trans_eq
      (by rw [Fintype.card_option,Fintype.card_fin]))
  refine (directions A).finrank_le.trans_eq ?_
  rw [Module.finrank_matrix,Module.finrank_self,mul_one,pow_two]

/-- `assemble` in the companion construction. -/
def assemble (A : Axis p → Mat n) (L : Matrix (n × n × a) a ℂ) :
    (a → directions A) →ₗ[ℂ] (n × n × a → ℂ) where
  toFun T := ∑ x, (channelProbe L (T x).val).col x
  map_add' T U := by
    simp only [Pi.add_apply,Submodule.coe_add,channelProbe,add_kronecker,Matrix.add_mul,
      Matrix.col_add,sum_add_distrib]
  map_smul' c T := by
    simp only [Pi.smul_apply,SetLike.val_smul,channelProbe,smul_kronecker,Matrix.smul_mul,
      Matrix.col_smul,Finset.smul_sum,RingHom.id_apply]

theorem sample_rank (A : Axis p → Mat n) (L : Matrix (n × n × a) a ℂ) :
    (bundle (samples L A)).rank ≤ Fintype.card a * finrank ℂ (directions A) := by
  have h : Submodule.span ℂ (Set.range (bundle (samples L A)).col) ≤
      LinearMap.range (assemble A L) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨⟨i,x⟩,rfl⟩
    let v : directions A := ⟨A i,Submodule.subset_span (Set.mem_range_self _)⟩
    refine ⟨Pi.single x v,?_⟩
    have he (y : a) : (channelProbe L ((Pi.single x v : a → directions A) y).val).col y =
        if y = x then (bundle (samples L A)).col (i,x) else 0 := by
      by_cases hy : y = x
      · subst y
        rw [Pi.single_eq_same,ite_eq_left rfl]
        rfl
      rw [Pi.single_eq_of_ne hy,ite_eq_right hy]
      simp [channelProbe]
    change (∑ y, (channelProbe L ((Pi.single x v : a → directions A) y).val).col y) = _
    simp only [he,Finset.sum_ite_eq',mem_univ,ite_true]
  rw [← Matrix.finrank_span_range_col]
  refine (Submodule.finrank_mono h).trans ((LinearMap.finrank_range_le _).trans_eq ?_)
  simp [Module.finrank_pi_fintype]

omit [Fintype h] [DecidableEq h] in
theorem bundle_rank_bound {L : Matrix (n × n × a) a ℂ}
    {C : Matrix h (n × n × a) ℂ} {Y : Images p a h}
    (he : ∀ i, C * samples L A i = Y i) :
    (bundle Y).rank ≤ Fintype.card a * finrank ℂ (directions A) ∧
    Fintype.card a * finrank ℂ (directions A) ≤
      Fintype.card a * min (p+1) (Fintype.card n ^ 2) := by
  have hp : C * bundle (samples L A) = bundle Y := by rw [bundle_mul,funext he]
  rw [← hp]
  exact ⟨(Matrix.rank_mul_le_right _ _).trans (sample_rank _ _),
    Nat.mul_le_mul_left _ (directions_bound _)⟩

end Phase.Operations
end

end Papers.quantum_learning_and_measurement
