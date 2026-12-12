/-
Copyright (c) 2026 Formal Papers Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Formal Papers Contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuwen Zhou, "A Little Advice Suffices:
   Diffie-Hellman Is as Hard as Discrete Logarithm", arXiv:2611.22290 (v1),
   https://arxiv.org/abs/2611.22290. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2611_22290.Consequences

import Mathlib.Tactic.FinCases

/-!
# Non-Vacuity Joint Witnesses

Concrete non-degenerate inhabitants demonstrating joint satisfiability of the
hypotheses of `lem_dh_bbf`, `lem_ph`, `thm_main`, `prop_goodcurve_of_smooth`,
`lem_density_of_smooth`, `cor_imperfect`, `thm_char_crt`, and `cor_bbf`:
- `witnessDH`: `DiffieHellmanOracle` on `Multiplicative (ZMod 5)` with `g = ofAdd 1`
  of exact prime order `5`.
- `witnessBasis`: `AbelianQGroupBasis` on `ZMod 4 × ZMod 2` for `q = 2`.
- `witnessCurve5`: `Genus2CurveData 5` with `f = X^5`, `orders = ![1, 1, 1, 5]`,
  `ξ = 2`, and `J = ZMod 1 × ZMod 1 × ZMod 1 × ZMod 5`.
-/

namespace Papers.arxiv_2611_22290

public section

/-- Concrete generator of `Multiplicative (ZMod 5)` of order `5`. -/
def witnessGen : Multiplicative (ZMod 5) := Multiplicative.ofAdd 1

lemma witnessGen_order : orderOf witnessGen = 5 := by
  rw [orderOf_eq_iff (by norm_num)]
  refine ⟨?_, fun m hm hpos ↦ ?_⟩
  · rw [witnessGen, ← ofAdd_nsmul, nsmul_one, show ((5 : ℕ) : ZMod 5) = 0 by decide]
    rfl
  · change Multiplicative.ofAdd (m • (1 : ZMod 5)) = 1 → False
    intro h
    have hz : (m : ZMod 5) = 0 := by simpa using h
    have hdvd : 5 ∣ m := (ZMod.natCast_eq_zero_iff m 5).mp hz
    exact absurd (Nat.le_of_dvd hpos hdvd) (not_le_of_gt hm)

/-- Concrete non-degenerate `DiffieHellmanOracle` on `Multiplicative (ZMod 5)`. -/
def witnessDH : DiffieHellmanOracle (Multiplicative (ZMod 5)) witnessGen 5 where
  dh h₁ h₂ := Multiplicative.ofAdd (Multiplicative.toAdd h₁ * Multiplicative.toAdd h₂)
  dh_pow a b := by
    rw [witnessGen, ← ofAdd_nsmul, ← ofAdd_nsmul, ← ofAdd_nsmul]
    simp only [toAdd_ofAdd, nsmul_eq_mul, mul_one, ← Nat.cast_mul]

/-- Concrete `AbelianQGroupBasis` on `ZMod 4 × ZMod 2` (`q = 2`, exponents `[2, 1]`). -/
def witnessBasis : AbelianQGroupBasis (ZMod 4 × ZMod 2) 2 2 ![2, 1] where
  q_prime := Nat.prime_two
  basis := ![(1, 0), (0, 1)]
  order_basis i := by
    match i with
    | 0 =>
      rw [addOrderOf_eq_iff (by norm_num)]
      refine ⟨by decide, fun m hm hpos hm0 ↦ ?_⟩
      change m < 2 ^ 2 at hm
      have hcases : m = 1 ∨ m = 2 ∨ m = 3 := by omega
      rcases hcases with rfl | rfl | rfl <;> revert hm0 <;> decide
    | 1 =>
      rw [addOrderOf_eq_iff (by norm_num)]
      refine ⟨by decide, fun m hm hpos hm0 ↦ ?_⟩
      change m < 2 ^ 1 at hm
      have hcases : m = 1 := by omega
      subst hcases
      revert hm0
      decide
  unique_repr x := by
    rcases x with ⟨x₀, x₁⟩
    refine ⟨![x₀.val, x₁.val],
      ⟨fun i ↦ by fin_cases i <;> [exact ZMod.val_lt x₀; exact ZMod.val_lt x₁], ?_⟩, ?_⟩
    · ext <;> simp [Fin.sum_univ_two]
    · intro k ⟨hk_lt, hk_eq⟩
      funext i
      match i with
      | 0 =>
        have h0 : x₀ = (k 0 : ZMod 4) := by
          have := congrArg Prod.fst hk_eq
          simpa [Fin.sum_univ_two] using this
        have hlt : k 0 < 4 := by simpa using hk_lt 0
        rw [← ZMod.val_natCast_of_lt hlt, ← h0]
        rfl
      | 1 =>
        have h1 : x₁ = (k 1 : ZMod 2) := by
          have := congrArg Prod.snd hk_eq
          simpa [Fin.sum_univ_two] using this
        have hlt : k 1 < 2 := by simpa using hk_lt 1
        rw [← ZMod.val_natCast_of_lt hlt, ← h1]
        rfl

private abbrev WitnessJ := ZMod 1 × ZMod 1 × ZMod 1 × ZMod 5

private lemma witness_nonsquare_two : ¬IsSquare (2 : ZMod 5) := by
  rintro ⟨x, hx⟩
  fin_cases x <;> contradiction

local instance : Fact (Nat.Prime 5) := ⟨by decide⟩

/-- Concrete `Genus2CurveData 5` over `𝔽_5` with `f = X^5` and `orders = ![1, 1, 1, 5]`. -/
noncomputable def witnessCurve5 : Genus2CurveData 5 :=
  { J := WitnessJ
    f := Polynomial.X ^ 5
    f_deg := Polynomial.natDegree_X_pow 5
    orders := ![1, 1, 1, 5]
    orders_pos := fun i ↦ by match i with | 0 | 1 | 2 | 3 => norm_num
    orders_dvd := ⟨by decide, by decide, by decide⟩
    basis := ![(1, 0, 0, 0), (0, 1, 0, 0), (0, 0, 1, 0), (0, 0, 0, 1)]
    order_basis := fun i ↦ by
      match i with
      | 0 | 1 | 2 =>
        rw [addOrderOf_eq_iff (by norm_num)]
        exact ⟨by decide, fun m hm hpos ↦ by change m < 1 at hm; omega⟩
      | 3 =>
        rw [addOrderOf_eq_iff (by norm_num)]
        refine ⟨by decide, fun m hm hpos hm0 ↦ ?_⟩
        change m < 5 at hm
        have hcases : m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 := by omega
        rcases hcases with rfl | rfl | rfl | rfl <;> revert hm0 <;> decide
    unique_repr := fun D ↦ by
      rcases D with ⟨d₀, d₁, d₂, d₃⟩
      refine ⟨![d₀.val, d₁.val, d₂.val, d₃.val],
        ⟨fun i ↦ by
          match i with
          | 0 => exact ZMod.val_lt d₀
          | 1 => exact ZMod.val_lt d₁
          | 2 => exact ZMod.val_lt d₂
          | 3 => exact ZMod.val_lt d₃, ?_⟩, ?_⟩
      · ext
        · exact Subsingleton.elim d₀ _
        · exact Subsingleton.elim d₁ _
        · exact Subsingleton.elim d₂ _
        · simp [Fin.sum_univ_four]
      · intro k ⟨hk_lt, hk_eq⟩
        funext i
        match i with
        | 0 =>
          have hlt : k 0 < 1 := by simpa using hk_lt 0
          have hz : k 0 = 0 := Nat.lt_one_iff.mp hlt
          simp [hz, Subsingleton.elim d₀ 0]
        | 1 =>
          have hlt : k 1 < 1 := by simpa using hk_lt 1
          have hz : k 1 = 0 := Nat.lt_one_iff.mp hlt
          simp [hz, Subsingleton.elim d₁ 0]
        | 2 =>
          have hlt : k 2 < 1 := by simpa using hk_lt 2
          have hz : k 2 = 0 := Nat.lt_one_iff.mp hlt
          simp [hz, Subsingleton.elim d₂ 0]
        | 3 =>
          have h3 : d₃ = (k 3 : ZMod 5) := by
            have := congrArg (fun x : WitnessJ ↦ x.snd.snd.snd) hk_eq
            simpa [Fin.sum_univ_four] using this
          have hlt : k 3 < 5 := by simpa using hk_lt 3
          rw [← ZMod.val_natCast_of_lt hlt, ← h3]
          rfl
    ξ := 2
    ξ_nonsquare := witness_nonsquare_two
    embed := fun a' _ _ ↦ (0, 0, 0, a')
    xCoord := fun x ↦ x.snd.snd.snd
    xCoord_embed := fun _ _ _ ↦ rfl
    weil_density := fun h ↦ absurd h (by norm_num) }

/-- Joint non-vacuity witness for `thm_main` at `p = 5`, `a = 2`, `r = 3`, `b = 0`. -/
example :
    letI : Fact (Nat.Prime 5) := ⟨by decide⟩
    let res := maurerExtract witnessCurve5
      (witnessCurve5.embed 0 0 (by simp [witnessCurve5])) 3
    adviceBitBudget (bitLen 5) = 30 * bitLen 5 + 12 ∧
    res.fst = (2 : ZMod 5) := by
  let _inst : Fact (Nat.Prime 5) := ⟨by decide⟩
  have hb : (0 : ZMod 5) ^ 2 = witnessCurve5.f.eval ((2 : ZMod 5) + 3) := by
    simp [witnessCurve5, show (2 : ZMod 5) + 3 = 0 by decide]
  have hmain := @thm_main _ _ witnessGen 5 ⟨by decide⟩ witnessGen_order
    witnessDH witnessCurve5 2 3 0 hb
  exact ⟨hmain.left, hmain.right.left⟩

end

end Papers.arxiv_2611_22290
