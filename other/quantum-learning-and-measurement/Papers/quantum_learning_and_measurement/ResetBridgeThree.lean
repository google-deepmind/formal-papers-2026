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

public import Papers.quantum_learning_and_measurement.ResetBridgeBinaryMaximum

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# The exact feasible set and payoff with one single and one double call
-/

open Matrix Phase Phase.UnitaryMemory QuantumLearning.CombFactor
open scoped Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate
  InnerProductSpace Kronecker

noncomputable section
namespace QuantumLearning.GatePair


namespace Three

variable {γ : Angle} {p s t : ℝ} {S T : Gram}


/-- `window` has type `Window` in the exact feasible set and payoff with one single and one double
call. -/
def window (γ : Angle) : Window := ⟨γ,1,1,by decide,by decide⟩

/-- `tree` is given by `(window γ).suffixes [2] [1]`. -/
def tree (γ : Angle) := (window γ).suffixes [2] [1]

/-- Fields of `Legal` for the exact feasible set and payoff with one single and one double call:
`pos`, `le`, `stop`, `short`, `live`, `long`. -/
structure Legal (γ : Angle) (p s : ℝ) : Prop where
  /-- `Legal.pos` has type `0 ≤ p`. -/
  pos : 0 ≤ p
  /-- `Legal.le` has type `p ≤ 1`. -/
  le : p ≤ 1
  /-- `Legal.stop` has type `0 ≤ s`. -/
  stop : 0 ≤ s
  /-- `Legal.short` has type `s ≤ 1-p`. -/
  short : s ≤ 1-p
  /-- `Legal.live` has type `0 ≤ γ.k-s`. -/
  live : 0 ≤ γ.k-s
  /-- `Legal.long` has type `γ.k-s ≤ p`. -/
  long : γ.k-s ≤ p

lemma legal_iff : Legal γ p s ↔ p ∈ Set.Icc (0:ℝ) 1 ∧
    s ∈ Set.Icc (max 0 (γ.k-p)) (min γ.k (1-p)) := by
  simp only [Set.mem_Icc,max_le_iff,le_min_iff,sub_le_iff_le_add,le_sub_iff_add_le]
  constructor
  · rintro ⟨_,_,_,_,_,_⟩
    exact ⟨⟨by assumption,by assumption⟩,⟨by assumption,by linarith⟩,by linarith,by linarith⟩
  · rintro ⟨⟨_,_⟩,⟨_,_⟩,_,_⟩
    constructor <;> linarith

/-- `cut` is given by `max 0 (h*γ.k - Real.sqrt (p^2-h^2)*γ.s)`. -/
def cut (γ : Angle) (p h : ℝ) :=
  max 0 (h*γ.k - Real.sqrt (p^2-h^2)*γ.s)

/-- `result` is given by `Real.sqrt ((1-p)^2 - (γ.ks 2*s)^2) + Real.sqrt (p^2 - (γ.k*cut γ p
(γ.k-s))^2)`. -/
def result (γ : Angle) (p s : ℝ) :=
  Real.sqrt ((1-p)^2 - (γ.ks 2*s)^2) +
    Real.sqrt (p^2 - (γ.k*cut γ p (γ.k-s))^2)

lemma opening (γ : Angle) : (window γ).opening.c = γ.k :=
  (Gram.calls_fresh _ _).trans (γ.ks_one)

lemma split_equations (h : (window γ).opening.Split S T) :
    S.weight = 1 - T.weight ∧ T.c = γ.k - S.c := by
  have he := Gram.weight_split h
  have he' : (window γ).opening.weight = 1 := by
    change ((1:ℝ)+1)/2 = 1
    norm_num
  exact ⟨eq_sub_of_add_eq (he.symm.trans he'),
    eq_sub_of_add_eq ((add_comm _ _).trans (h.cross.symm.trans (opening _)))⟩

lemma legal_of_split (h : (window γ).opening.Split S T) : Legal γ T.weight S.c := by
  obtain ⟨hs,ht⟩ := split_equations h
  exact ⟨T.weight_nonneg,by linarith [S.weight_nonneg],S.hc,S.c_le.trans_eq hs,
    T.hc.trans_eq ht,ht.symm.trans_le T.c_le⟩

lemma objective (h : (window γ).opening.Split S T) :
    (window γ).objective [2] [1] S T =
      Real.sqrt ((1-T.weight)^2 - (γ.ks 2*S.c)^2) +
      Real.sqrt (T.weight^2 - (γ.k*T.cut γ)^2) := by
  have he : (T.calls γ 1).weight = T.weight := rfl
  have hc : (T.calls γ 1).c = T.cut γ := rfl
  rw [Window.objective,Gram.branchValue,Gram.branchValue]
  change Real.sqrt (S.weight^2 - (Tree.product γ [2]*S.c)^2) +
    Real.sqrt ((T.calls γ 1).weight^2 - (Tree.product γ [1]*(T.calls γ 1).c)^2) = _
  simp only [Tree.product,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,
    mul_one,(split_equations h).1,he,hc,γ.ks_one]

lemma mean_cut (h : (window γ).opening.Split S T) :
    cut γ T.weight (γ.k-S.c) ≤ T.cut γ := by
  rw [← (split_equations h).2]
  have he : T.a*T.b ≤ T.weight^2 := by
    unfold Gram.weight Gram.mass
    nlinarith [sq_nonneg (T.a-T.b)]
  exact max_le_max le_rfl (sub_le_sub_left (mul_le_mul_of_nonneg_right
    (Real.sqrt_le_sqrt (sub_le_sub he le_rfl)) γ.hs) _)

theorem mean_bound (h : (window γ).opening.Split S T) :
    (window γ).objective [2] [1] S T ≤ result γ T.weight S.c := by
  rw [objective h,result]
  exact add_le_add le_rfl (Real.sqrt_le_sqrt (sub_le_sub_left (pow_le_pow_left₀
    (mul_nonneg γ.hk (le_max_left _ _)) (mul_le_mul_of_nonneg_left (mean_cut h) γ.hk) 2) _))

end Three
end QuantumLearning.GatePair

end

end Papers.quantum_learning_and_measurement
