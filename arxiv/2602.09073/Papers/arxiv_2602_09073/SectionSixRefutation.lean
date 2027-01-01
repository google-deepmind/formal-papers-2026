module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sagar Mandal, Neetu, "Exact and Asymptotic
   Counts of MSTD, MDTS, and Balanced Sets in Dicyclic Groups", arXiv:2602.09073 (v1),
   https://arxiv.org/abs/2602.09073. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_09073.SizeThreeMain
public import Mathlib.Algebra.Group.Pointwise.Finset.Basic
public import Mathlib.GroupTheory.SpecificGroups.Quaternion
import Mathlib.Tactic.FinCases

/-!
# Refutation of the finite Section 6 questions

This module gives a transparent finite computation in the concrete dicyclic group
`Dic₁₂`, transports it to `QuaternionGroup 3`, and refutes Questions 6.1–6.3 of
Mandal and Neetu, arXiv:2602.09073 (v1).

The concrete model has carrier `Fin 6 × Bool`. Its multiplication and inversion laws are
transported to `QuaternionGroup 3` by an explicit equivalence. Kernel reduction then proves
that exactly `126` four-element subsets are product-dominant. This refutes the two
divisibility questions, while the odd total `Nat.choose 12 4 = 495` refutes the simultaneous
parity question.
-/

public section

namespace Papers.arxiv_2602_09073

open scoped Finset Pointwise

/-- The transparent normal form of `Dic₁₂`: `(i, false)` denotes `aⁱ`, while `(i, true)`
denotes `aⁱb`. -/
abbrev Dic3 : Type :=
  Fin 6 × Bool

/-- Multiplication in the concrete normal form of `Dic₁₂`. -/
def dic3Mul (x y : Dic3) : Dic3 :=
  match x.2, y.2 with
  | false, false => (x.1 + y.1, false)
  | false, true => (x.1 + y.1, true)
  | true, false => (x.1 - y.1, true)
  | true, true => (x.1 - y.1 + 3, false)

/-- Inversion in the concrete normal form of `Dic₁₂`. -/
def dic3Inv (x : Dic3) : Dic3 :=
  match x.2 with
  | false => (-x.1, false)
  | true => (x.1 + 3, true)

/-- The product set `A · A` in the concrete normal form. -/
def dic3Sumset (A : Finset Dic3) : Finset Dic3 :=
  A.biUnion fun x ↦ A.image fun y ↦ dic3Mul x y

/-- The quotient set `A · A⁻¹` in the concrete normal form. -/
def dic3Diffset (A : Finset Dic3) : Finset Dic3 :=
  A.biUnion fun x ↦ A.image fun y ↦ dic3Mul x (dic3Inv y)

/-- A concrete subset is MSTD when its product set is strictly larger than its quotient set. -/
def Dic3IsMSTD (A : Finset Dic3) : Prop :=
  (dic3Diffset A).card < (dic3Sumset A).card
private instance dic3IsMSTDDecidable (A : Finset Dic3) : Decidable (Dic3IsMSTD A) := by
  unfold Dic3IsMSTD
  infer_instance

/-- The number of MSTD four-element subsets in the concrete normal form of `Dic₁₂`. -/
def dic3MstdFourCount : ℕ :=
  (((Finset.univ : Finset Dic3).powersetCard 4).filter fun A ↦ Dic3IsMSTD A).card

/-- Exhaustive kernel reduction gives exactly `126` MSTD four-subsets of `Dic₁₂`. -/
theorem dic3_mstd_four_count : dic3MstdFourCount = 126 := by
  decide +kernel

/-- The explicit isomorphism from the concrete normal form to `QuaternionGroup 3`. The minus
sign in the `xa` branch reconciles the two reflection conventions. -/
def dicThreeEquiv : Dic3 ≃ QuaternionGroup 3 where
  toFun x :=
    match x.2 with
    | false => QuaternionGroup.a (x.1.val : ZMod (2 * 3))
    | true => QuaternionGroup.xa (-(x.1.val : ZMod (2 * 3)))
  invFun q :=
    match q with
    | QuaternionGroup.a z => (⟨z.val, z.val_lt⟩, false)
    | QuaternionGroup.xa z => (⟨(-z).val, (-z).val_lt⟩, true)
  left_inv := by decide
  right_inv := by decide

/-- The concrete isomorphism preserves multiplication. -/
theorem dicThreeEquiv_mul (x y : Dic3) :
    dicThreeEquiv (dic3Mul x y) = dicThreeEquiv x * dicThreeEquiv y := by
  rcases x with ⟨i, b⟩
  rcases y with ⟨j, c⟩
  cases b <;> cases c <;> fin_cases i <;> fin_cases j <;> decide

/-- The concrete isomorphism preserves inversion. -/
theorem dicThreeEquiv_inv (x : Dic3) :
    dicThreeEquiv (dic3Inv x) = (dicThreeEquiv x)⁻¹ := by
  rcases x with ⟨i, b⟩
  cases b <;> fin_cases i <;> decide
/-- The concrete product set transports to the pointwise product set. -/
theorem dicThreeEquiv_sumset (A : Finset Dic3) :
    (dic3Sumset A).map dicThreeEquiv.toEmbedding =
      A.map dicThreeEquiv.toEmbedding * A.map dicThreeEquiv.toEmbedding := by
  ext z
  constructor
  · intro hz
    rcases Finset.mem_map.mp hz with ⟨w, hw, hwz⟩
    rcases Finset.mem_biUnion.mp hw with ⟨x, hx, hw⟩
    rcases Finset.mem_image.mp hw with ⟨y, hy, rfl⟩
    refine Finset.mem_mul.mpr
      ⟨dicThreeEquiv x, Finset.mem_map.mpr ⟨x, hx, rfl⟩,
        dicThreeEquiv y, Finset.mem_map.mpr ⟨y, hy, rfl⟩, ?_⟩
    rw [← dicThreeEquiv_mul]
    exact hwz
  · intro hz
    rcases Finset.mem_mul.mp hz with ⟨u, hu, v, hv, huv⟩
    rcases Finset.mem_map.mp hu with ⟨x, hx, rfl⟩
    rcases Finset.mem_map.mp hv with ⟨y, hy, rfl⟩
    refine Finset.mem_map.mpr ⟨dic3Mul x y, ?_, ?_⟩
    · exact Finset.mem_biUnion.mpr
        ⟨x, hx, Finset.mem_image.mpr ⟨y, hy, rfl⟩⟩
    · change dicThreeEquiv (dic3Mul x y) = z
      rw [dicThreeEquiv_mul]
      exact huv
/-- The concrete quotient set transports to the pointwise quotient set. -/
theorem dicThreeEquiv_diffset (A : Finset Dic3) :
    (dic3Diffset A).map dicThreeEquiv.toEmbedding =
      A.map dicThreeEquiv.toEmbedding / A.map dicThreeEquiv.toEmbedding := by
  ext z
  constructor
  · intro hz
    rcases Finset.mem_map.mp hz with ⟨w, hw, hwz⟩
    rcases Finset.mem_biUnion.mp hw with ⟨x, hx, hw⟩
    rcases Finset.mem_image.mp hw with ⟨y, hy, rfl⟩
    refine Finset.mem_div.mpr
      ⟨dicThreeEquiv x, Finset.mem_map.mpr ⟨x, hx, rfl⟩,
        dicThreeEquiv y, Finset.mem_map.mpr ⟨y, hy, rfl⟩, ?_⟩
    rw [div_eq_mul_inv, ← dicThreeEquiv_inv, ← dicThreeEquiv_mul]
    exact hwz
  · intro hz
    rcases Finset.mem_div.mp hz with ⟨u, hu, v, hv, huv⟩
    rcases Finset.mem_map.mp hu with ⟨x, hx, rfl⟩
    rcases Finset.mem_map.mp hv with ⟨y, hy, rfl⟩
    refine Finset.mem_map.mpr ⟨dic3Mul x (dic3Inv y), ?_, ?_⟩
    · exact Finset.mem_biUnion.mpr
        ⟨x, hx, Finset.mem_image.mpr ⟨y, hy, rfl⟩⟩
    · change dicThreeEquiv (dic3Mul x (dic3Inv y)) = z
      rw [dicThreeEquiv_mul, dicThreeEquiv_inv, ← div_eq_mul_inv]
      exact huv
private theorem dic3IsMSTD_map_iff (A : Finset Dic3) :
    Dic3IsMSTD A ↔ (A.map dicThreeEquiv.toEmbedding).IsMulDominant := by
  rw [Finset.isMulDominant_iff]
  unfold Dic3IsMSTD
  constructor
  · intro h
    rw [← dicThreeEquiv_diffset, ← dicThreeEquiv_sumset]
    simpa only [Finset.card_map] using h
  · intro h
    rw [← dicThreeEquiv_diffset, ← dicThreeEquiv_sumset] at h
    simpa only [Finset.card_map] using h

/-- Transporting subsets through the explicit isomorphism identifies the concrete MSTD count
with the filtered product-dominant count on `QuaternionGroup 3`. -/
theorem dic3MstdFourCount_eq_filterCard :
    dic3MstdFourCount =
      (((Finset.univ : Finset (QuaternionGroup 3)).powersetCard 4).filter
        fun A ↦ Finset.IsMulDominant A).card := by
  refine Finset.card_bij (fun A _ ↦ A.map dicThreeEquiv.toEmbedding) ?_ ?_ ?_
  · intro A hA
    rcases Finset.mem_filter.mp hA with ⟨hA, hAstd⟩
    rcases Finset.mem_powersetCard.mp hA with ⟨_, hAcard⟩
    refine Finset.mem_filter.mpr
      ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, ?_⟩, ?_⟩
    · rw [Finset.card_map]
      exact hAcard
    · exact (dic3IsMSTD_map_iff A).mp hAstd
  · intro A₁ _ A₂ _ h
    exact Finset.map_injective dicThreeEquiv.toEmbedding h
  · intro B hB
    rcases Finset.mem_filter.mp hB with ⟨hB, hBdom⟩
    rcases Finset.mem_powersetCard.mp hB with ⟨_, hBcard⟩
    let A : Finset Dic3 := B.map dicThreeEquiv.symm.toEmbedding
    have hAB : A.map dicThreeEquiv.toEmbedding = B := by
      ext q
      constructor
      · intro hq
        rcases Finset.mem_map.mp hq with ⟨p, hp, hpq⟩
        rcases Finset.mem_map.mp hp with ⟨r, hr, rfl⟩
        change dicThreeEquiv (dicThreeEquiv.symm r) = q at hpq
        rw [dicThreeEquiv.apply_symm_apply] at hpq
        rw [← hpq]
        exact hr
      · intro hq
        refine Finset.mem_map.mpr
          ⟨dicThreeEquiv.symm q, Finset.mem_map.mpr ⟨q, hq, rfl⟩, ?_⟩
        exact dicThreeEquiv.apply_symm_apply q
    refine ⟨A, ?_, hAB⟩
    refine Finset.mem_filter.mpr
      ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, ?_⟩, ?_⟩
    · change #(B.map dicThreeEquiv.symm.toEmbedding) = 4
      rw [Finset.card_map]
      exact hBcard
    · have hAdom : (A.map dicThreeEquiv.toEmbedding).IsMulDominant := by
        rw [hAB]
        exact hBdom
      exact (dic3IsMSTD_map_iff A).mpr hAdom

/-- `QuaternionGroup 3` has exactly `126` product-dominant four-element subsets. -/
theorem mulDominantCardCount_quaternionGroup_three_four :
    Group.mulDominantCardCount (QuaternionGroup 3) 4 = 126 := by
  rw [Group.mulDominantCardCount_eq_card_filter]
  rw [← dic3MstdFourCount_eq_filterCard]
  exact dic3_mstd_four_count

/-- The parameters `n = 3` and `m = 4` satisfy all finite hypotheses in Questions 6.1–6.3. -/
theorem sectionSix_parameter_witness : 3 ≤ 3 ∧ 2 ≤ 4 ∧ 4 ≤ 2 * 3 := by
  decide

/-- Question 6.1 is false: `4` does not divide the count `126` at `m = 4`, `n = 3`. -/
theorem not_divisibilityByFourQuestion : ¬ DivisibilityByFourQuestion := by
  intro h
  have hfour := h 4 (by decide) 3 (by decide) (by decide)
  rw [mulDominantCardCount_quaternionGroup_three_four] at hfour
  exact (by decide : ¬ 4 ∣ 126) hfour

/-- Question 6.2 is false: `12` does not divide the count `126` at `n = 3`, `m = 4`. -/
theorem not_divisibilityByFourMulQuestion : ¬ DivisibilityByFourMulQuestion := by
  intro h
  have hfour := h 3 (by decide) 4 (by decide)
  rw [mulDominantCardCount_quaternionGroup_three_four] at hfour
  exact (by decide : ¬ 12 ∣ 126) hfour

/-- Question 6.3 is false: the three counts at `n = 3`, `m = 4` sum to the odd number
`Nat.choose 12 4 = 495`, so they cannot all be even. -/
theorem not_parityOfCountsQuestion : ¬ ParityOfCountsQuestion := by
  intro h
  rcases h 3 4 (by decide) (by decide) (by decide) with ⟨hS, hD, hB⟩
  have hsum := Group.mulDominantCardCount_add_divDominantCardCount_add_balanced
    (QuaternionGroup 3) 4
  have hcard : Fintype.card (QuaternionGroup 3) = 12 := by decide
  rw [hcard] at hsum
  have hEven : Even (Group.mulDominantCardCount (QuaternionGroup 3) 4 +
      Group.divDominantCardCount (QuaternionGroup 3) 4 +
      Group.mulDivBalancedCardCount (QuaternionGroup 3) 4) := by
    rcases hS with ⟨s, hs⟩
    rcases hD with ⟨d, hd⟩
    rcases hB with ⟨b, hb⟩
    refine ⟨s + d + b, ?_⟩
    omega
  rw [hsum] at hEven
  have hchoose : Nat.choose 12 4 = 495 := by decide
  rw [hchoose] at hEven
  rcases hEven with ⟨r, hr⟩
  omega

/-- All three finite questions in Section 6 are false. -/
theorem not_section6_finite_questions :
    ¬ DivisibilityByFourQuestion ∧
      ¬ DivisibilityByFourMulQuestion ∧
      ¬ ParityOfCountsQuestion :=
  ⟨not_divisibilityByFourQuestion,
    not_divisibilityByFourMulQuestion,
    not_parityOfCountsQuestion⟩

end Papers.arxiv_2602_09073
