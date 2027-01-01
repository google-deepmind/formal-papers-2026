module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chunyang Wang, Yitong Yin, Yixiao Yu, Yiyao
   Zhang, "Single-Variable Connectivity in Random $k$-SAT", arXiv:2611.05981 (v1),
   https://arxiv.org/abs/2611.05981. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/
/- Released under Apache 2.0 license as described in the file LICENSE. -/

public import Papers.arxiv_2611_05981.BallLimitModels
public import Papers.arxiv_2611_05981.CorePlanted

/-!
# Truth marks, literal signs and conditioning on a plant
-/

namespace Papers.arxiv_2611_05981.BallLimit

public section

noncomputable section

open Finset Real Pinning TreeUpdate Ordinary GraphLaw Augmentation Filter
open scoped Topology

variable {n d m : ℕ}

/-- From marks to ordinary literal signs, and conversely. The true positions
under the assignment `x` are exactly those whose mark is one. -/
@[expose] def recode (x : Assignment n) (c : RandomClause n (d + 1)) :
    RandomClause n (d + 1) :=
  ⟨c.1, fun i ↦ if x i then !c.2 i else c.2 i⟩

theorem recode_twice (x : Assignment n) (c : RandomClause n (d + 1)) :
    recode x (recode x c) = c := by
  obtain ⟨s, a⟩ := c
  refine congrArg (Sigma.mk s) (funext fun i ↦ ?_)
  simp only [recode]
  cases x i <;> simp

/-- Change signs on coordinates where the assignment is true. -/
@[expose] def recoding (x : Assignment n) :
    RandomClause n (d + 1) ≃ RandomClause n (d + 1) :=
  ⟨recode x, recode x, recode_twice x, recode_twice x⟩

theorem recode_truth (x : Assignment n) (c : RandomClause n (d + 1)) (i : Fin n) :
    i ∈ sat (drawClause (recode x c)) x ↔ i ∈ c.1.val ∧ wrong c i = true := by
  rw [mem_sat]
  refine and_congr_right fun h ↦ ?_
  change i ∈ c.1.val at h
  rw [wrong_at _ _ h]
  have he := wrong_at (recode x c) i h
  unfold wrong at he
  have hb := congrArg Bool.not he
  rw [Bool.not_not, Bool.not_not] at hb
  rw [hb]
  change x i = (if x i then !c.2 ⟨i, h⟩ else c.2 ⟨i, h⟩) ↔ _
  cases x i <;> simp

theorem recode_count (x : Assignment n) (c : RandomClause n (d + 1)) :
    (sat (drawClause (recode x c)) x).card = count c := by
  have he : sat (drawClause (recode x c)) x = c.1.val.filter (fun i ↦ wrong c i) :=
    by ext i; rw [mem_filter, recode_truth]
  rw [he, count_set, sum_boole, Nat.cast_id]

theorem planted_weight (h : d + 1 ≤ n) (x : Assignment n) (c : RandomClause n (d + 1)) :
    (clause (planted d) h).wt c = CoreLaw.plantWeight h x (recode x c) := by
  simp only [clause, planted, clauseLaw, flat, CoreLaw.plantWeight,
    LocalRepair.Row.uniform_weight, ← card_pos, recode_count]
  split
  · have hp : 1 < (2 : ℝ) ^ (d + 1) := one_lt_pow₀ (by norm_num) (by omega)
    rw [Nat.cast_sub (show (1 : ℕ) ≤ 2 ^ (d + 1) from Nat.one_le_two_pow),
      Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one]
    have h₁ := sub_pos.mpr hp
    field_simp
  simp

/-- Realize a truth-marked formula as a signed formula for assignment `x`. -/
@[expose] def signedBag (x : Assignment n) (F : Instance n (d + 1)) :=
  F.map (recode x)

theorem ordinary_fixed (h : d + 1 ≤ n) (m : ℕ) (f : Instance n (d + 1) → ℝ) :
    formula (ordinary d) h m f =
      ∑ z : FormulaDraw n (d + 1) m, drawMass h z * f (bag z) := by
  rw [formula, ordinary_formula]
  exact sum_congr rfl fun z _ ↦ congrArg (· * f (bag z)) (formula_wt h z)

theorem planted_fixed (h : d + 1 ≤ n) (m : ℕ) (x : Assignment n)
    (f : Instance n (d + 1) → ℝ) :
    formula (planted d) h m (fun F ↦ f (signedBag x F)) =
      (∑ a : FormulaDraw n (d + 1) m with x ∈ drawSolutions a, drawMass h a * f (bag a)) /
        (∑ a : FormulaDraw n (d + 1) m with x ∈ drawSolutions a, drawMass h a) := by
  let p : CoreLaw.Dist (RandomClause n (d + 1)) := {
    wt := CoreLaw.plantWeight h x
    pos := CoreLaw.plantWeight_nonneg (Nat.succ_pos d) h x
    total := CoreLaw.sum_plantWeight (Nat.succ_pos d) h x }
  rw [← CoreLaw.plant_fixed]
  change _ = E (iid p m) (fun a ↦ f (bag a))
  rw [E_iid_equiv _ _ (recoding x) (fun c ↦ (planted_weight h x c).symm)]
  simp only [formula, signedBag, map_bag]
  rfl

theorem uniform_spins (f : Assignment n → ℝ) :
    E (iid fair n) f = (∑ x, f x) / 2 ^ n := by
  simp only [E, iid, CoreLaw.draw, fair_wt, prod_const, card_univ, Fintype.card_fin,
    ← mul_sum, inv_pow, div_eq_inv_mul]

theorem planted_joint (d : ℕ) (i : Index)
    (f : Graph d i → Assignment (size d i.1) → ℝ) :
    finite (planted d) i (fun F x ↦ f (signedBag x F) x) =
      (∑ x : Assignment (size d i.1),
        (∑ a : FormulaDraw (size d i.1) (d + 1) i.2 with x ∈ drawSolutions a,
          drawMass (fits d i.1) a * f (bag a) x) /
        (∑ a : FormulaDraw (size d i.1) (d + 1) i.2 with x ∈ drawSolutions a,
          drawMass (fits d i.1) a)) / 2 ^ size d i.1 := by
  rw [finite, formula, E_comm, uniform_spins]
  exact congrArg (· / 2 ^ size d i.1) (sum_congr rfl fun x _ ↦
    planted_fixed (fits d i.1) i.2 x (fun F ↦ f F x))

end

end

end Papers.arxiv_2611_05981.BallLimit
