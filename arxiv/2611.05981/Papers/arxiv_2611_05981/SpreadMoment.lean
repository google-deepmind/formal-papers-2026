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

public import Papers.arxiv_2611_05981.FreshScopes
public import Papers.arxiv_2611_05981.SpreadRates
import Papers.arxiv_2611_05981.Incidence
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# Exponential control of the explored neighbourhood

For Lemma 7.7(i) it suffices to track the size of the union of the explored set
and its neighbours. Inserting a neighbour enlarges this union only through
previously unseen clauses. Weighting by the event that a particular exploration
history ends at a specified set makes the conditional estimate a finite sum.
-/

namespace Papers.arxiv_2611_05981.Spread

public section

open Finset AuxiliaryCore

noncomputable section

variable {k n m : ℕ} {r : ℝ}

private theorem scope_size (d : FormulaDraw n k m) (j : Fin m) :
    (drawFormula d j).vars.card = k := (mem_powersetCard.mp (d j).1.property).2

private theorem near_le (d : FormulaDraw n k m) (I : Finset (Fin n)) :
    (near (drawFormula d) I).card ≤ I.card + (incident (drawFormula d) I).card * k :=
  (card_union_le _ _).trans (Nat.add_le_add_left
    (card_biUnion_le_card_mul _ _ k fun j _ ↦ (scope_size d j).le) _)

private theorem near_insert (d : FormulaDraw n k m) (I : Finset (Fin n))
    (v : Fin n) (hv : v ∈ near (drawFormula d) I) :
    (near (drawFormula d) (insert v I)).card ≤
      (near (drawFormula d) I).card + (newly d I v).card * k := by
  have hs : near (drawFormula d) (insert v I) ⊆ near (drawFormula d) I ∪
      (newly d I v).biUnion (fun j ↦ (drawFormula d j).vars) := by
    intro u hu
    rcases mem_union.mp hu with h | h
    · rcases mem_insert.mp h with rfl | h
      · exact mem_union_left _ hv
      · exact mem_union_left _ (mem_union_left _ h)
    obtain ⟨j, hj, huj⟩ := mem_biUnion.mp h
    by_cases hji : j ∈ incident (drawFormula d) I
    · exact mem_union_left _ (mem_union_right _ (mem_biUnion.mpr ⟨j, hji, huj⟩))
    have hd : Disjoint (drawClause (d j)).vars I :=
      disjoint_left.mpr fun w hw hw' ↦ hji (mem_filter.mpr ⟨mem_univ _, w, hw', hw⟩)
    obtain ⟨w, hw, hwj⟩ := (mem_filter.mp hj).2
    have he : w = v := (mem_insert.mp hw).resolve_right (disjoint_left.mp hd hwj)
    subst w
    exact mem_union_right _ (mem_biUnion.mpr ⟨j, mem_filter.mpr
      ⟨mem_univ _, hd, hwj⟩, huj⟩)
  refine (card_le_card hs).trans ((card_union_le _ _).trans (Nat.add_le_add_left ?_ _))
  exact card_biUnion_le_card_mul _ _ _ fun j _ ↦ (scope_size d j).le

/-- The explored set after a specified list of update coordinates. -/
@[expose] def explored (d : FormulaDraw n k m) (B : Finset (Fin n)) (r : ℝ)
    (us : List (Fin n)) := us.foldl (step (drawFormula d) r) B

/-- Exponential potential including the mass of this formula. -/
@[expose] def potential (hkn : k ≤ n) (a : ℝ) (d : FormulaDraw n k m)
    (I : Finset (Fin n)) : ℝ :=
  drawMass hkn d * Real.exp (a * (near (drawFormula d) I).card)

private theorem pot_pos (hkn : k ≤ n) (a : ℝ) (d : FormulaDraw n k m) (I : Finset (Fin n)) :
    0 < potential hkn a d I := mul_pos (drawMass_pos hkn d) (Real.exp_pos _)

private theorem pot_insert (hkn : k ≤ n) {a : ℝ} (ha : 0 ≤ a) (d : FormulaDraw n k m)
    (I : Finset (Fin n)) (v : Fin n) (hv : v ∈ near (drawFormula d) I) :
    potential hkn a d (insert v I) ≤
      potential hkn a d I * Real.exp (k * a) ^ (newly d I v).card := by
  unfold potential
  rw [mul_assoc, ← Real.exp_nat_mul, ← Real.exp_add]
  apply mul_le_mul_of_nonneg_left _ (drawMass_pos hkn d).le
  rw [Real.exp_le_exp]
  have hh := Nat.cast_le (α := ℝ) |>.mpr (near_insert d I v hv)
  push_cast at hh
  linarith only [mul_le_mul_of_nonneg_left hh ha]

private theorem site (hk : 1 ≤ k) (hkn : k ≤ n) (hm : m ≤ 2 ^ k * n) (hr : r ≤ n / 4)
    {a : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 1 / scale k) (B I : Finset (Fin n))
    (us : List (Fin n)) (v : Fin n) :
    (∑ d : FormulaDraw n k m, if explored d B r us = I then
      potential hkn a d (step (drawFormula d) r I v) else 0) ≤
    ∑ d : FormulaDraw n k m, if explored d B r us = I then
      potential hkn a d I +
        (if v ∈ near (drawFormula d) I then scale k * a * potential hkn a d I else 0)
      else 0 := by
  by_cases hi : (I.card : ℝ) < r
  case neg =>
    refine sum_le_sum fun d _ ↦ ?_
    have := scale_pos hk
    have := pot_pos hkn a d I
    simp only [step, hi, false_and, ↓reduceIte]
    split_ifs <;> first | exact le_rfl | exact le_add_of_nonneg_right (by positivity)
  let w (d : FormulaDraw n k m) :=
    if explored d B r us = I ∧ v ∈ near (drawFormula d) I then potential hkn a d I else 0
  have hw (d) : 0 ≤ w d := by
    unfold w
    split
    · exact (pot_pos _ _ _ _).le
    · exact le_rfl
  have he (d d' : FormulaDraw n k m) (h : reveals (drawFormula d) (drawFormula d') I) :
      w d = w d' := by
    have hi' : explored d B r us = I ↔ explored d' B r us = I :=
      ⟨fun he ↦ foldl_congr he h, fun he ↦ foldl_congr he h.symm⟩
    simp only [w, potential, drawMass, hi', near_congr h]
  have hnew := (newly_pgf hk hkn I (hi.le.trans hr) v w hw he
    (Real.one_le_exp (show 0 ≤ k * a by positivity))).trans
      (mul_le_mul_of_nonneg_right (update_rate hk (hk.trans hkn) hm ha ha')
        (sum_nonneg fun d _ ↦ hw d))
  rw [mul_sum] at hnew
  rw [← sub_nonpos, ← sum_sub_distrib]
  refine le_trans ?_ (sub_nonpos.mpr hnew)
  rw [← sum_sub_distrib]
  refine sum_le_sum fun d _ ↦ ?_
  unfold w step
  by_cases hd : explored d B r us = I
  · by_cases hv : v ∈ near (drawFormula d) I
    · simp only [hd, hi, hv, and_self, ↓reduceIte]
      linarith only [pot_insert hkn ha d I v hv]
    · simp [hv]
  · simp [hd]

private theorem one_step (hk : 1 ≤ k) (hkn : k ≤ n) (hm : m ≤ 2 ^ k * n)
    (hr : r ≤ n / 4) {a : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 1 / scale k)
    (B : Finset (Fin n)) (us : List (Fin n)) (v : Fin n) :
    ∑ d : FormulaDraw n k m, potential hkn a d (explored d B r (us ++ [v])) ≤
      ∑ d : FormulaDraw n k m, (potential hkn a d (explored d B r us) +
        (if v ∈ near (drawFormula d) (explored d B r us) then
          scale k * a * potential hkn a d (explored d B r us) else 0)) := by
  have h := sum_le_sum (s := univ) fun I _ ↦ site hk hkn hm hr ha ha' B I us v
  rw [sum_comm, sum_comm (s := (univ : Finset (Finset (Fin n))))] at h
  refine le_trans (le_of_eq ?_) (le_trans h (le_of_eq ?_))
  · refine sum_congr rfl fun d _ ↦ ?_
    rw [sum_eq_single (explored d B r us)]
    · simp [explored]
    · exact fun i _ hne ↦ ite_eq_right (Ne.symm hne)
    · simp
  · refine sum_congr rfl fun d _ ↦ ?_
    rw [sum_eq_single (explored d B r us)]
    · simp
    · exact fun i _ hne ↦ ite_eq_right (Ne.symm hne)
    · simp

private theorem decay (hk : 1 ≤ k) (hkn : k ≤ n) (t : ℕ)
    (d : FormulaDraw n k m) (I : Finset (Fin n)) :
    n * potential hkn (tilt k n (t + 1)) d I +
      (near (drawFormula d) I).card * (scale k * tilt k n (t + 1) *
        potential hkn (tilt k n (t + 1)) d I) ≤ n * potential hkn (tilt k n t) d I := by
  have hn := hk.trans hkn
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  let a := tilt k n (t + 1)
  let b := tilt k n t
  let D : ℝ := (near (drawFormula d) I).card
  have hd : 0 ≤ D := Nat.cast_nonneg _
  have he : a * D + scale k * a * D / n ≤ b * D := by
    have hh : a * (1 + scale k / n) ≤ b := tilt_decay hk hn t
    apply le_trans (b := a * (1 + scale k / n) * D) _ (mul_le_mul_of_nonneg_right hh hd)
    exact le_of_eq (by field_simp)
  calc
    _ = n * (drawMass hkn d * (Real.exp (a * D) * (scale k * a * D / n + 1))) := by
      change n * (drawMass hkn d * Real.exp (a * D)) +
        D * (scale k * a * (drawMass hkn d * Real.exp (a * D))) = _
      field_simp
      ring
    _ ≤ n * (drawMass hkn d * (Real.exp (a * D) * Real.exp (scale k * a * D / n))) := by
      have := drawMass_pos hkn d
      gcongr
      exact Real.add_one_le_exp _
    _ ≤ _ := by
      rw [← Real.exp_add]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr he)
        (drawMass_pos hkn d).le) hn'.le

/-- One uniformly chosen coordinate, after an arbitrary fixed update prefix. -/
theorem moment_step (hk : 1 ≤ k) (hkn : k ≤ n) (hm : m ≤ 2 ^ k * n)
    (hr : r ≤ n / 4) (B : Finset (Fin n)) (us : List (Fin n)) (t : ℕ) :
    ∑ v : Fin n, ∑ d : FormulaDraw n k m,
      potential hkn (tilt k n (t + 1)) d (explored d B r (us ++ [v])) ≤
    n * ∑ d : FormulaDraw n k m, potential hkn (tilt k n t) d (explored d B r us) := by
  have hn := hk.trans hkn
  refine le_trans (sum_le_sum fun v _ ↦ one_step hk hkn hm hr
    (tilt_pos hk hn (t + 1)).le (tilt_le hk hn (t + 1)) B us v) ?_
  rw [sum_comm, mul_sum]
  refine sum_le_sum fun d _ ↦ ?_
  rw [sum_add_distrib, sum_const, card_fin, nsmul_eq_mul, sum_ite_mem, univ_inter,
    sum_const, nsmul_eq_mul]
  exact decay hk hkn t d _

/-- Initial exponential bound, including the case of an empty starting set. -/
theorem moment_zero (hk : 1 ≤ k) (hkn : k ≤ n) (hm : m ≤ 2 ^ k * n) (B : Finset (Fin n)) :
    ∑ d : FormulaDraw n k m, potential hkn (tilt k n 0) d B ≤ Real.exp B.card := by
  rw [tilt_zero hk (hk.trans hkn)]
  let a := 1 / scale k
  let x := Real.exp (k * a) - 1
  have hn : (0 : ℝ) < n := Nat.cast_pos.mpr (hk.trans hkn)
  have ha : 0 < a := one_div_pos.mpr (scale_pos hk)
  have hx : 0 ≤ x := sub_nonneg.mpr (Real.one_le_exp (by positivity))
  have hp : 0 ≤ hitMass k B := by unfold hitMass; positivity
  have hm' : (m : ℝ) ≤ 2 ^ k * (n : ℝ) := by exact_mod_cast hm
  have h : a * B.card + m * (x * hitMass k B) ≤ B.card := by
    calc
      _ ≤ a * B.card + 2 ^ k * (n : ℝ) * (x * (k * (B.card : ℝ) / n)) := by
        have hh := hitMass_le hk hkn B
        gcongr
      _ = (a + 2 ^ k * (k : ℝ) * x) * B.card := by field_simp
      _ ≤ _ := mul_le_of_le_one_left (Nat.cast_nonneg _) (initial_rate hk)
  calc
    _ ≤ Real.exp (a * B.card) * ∑ d : FormulaDraw n k m,
        drawMass hkn d * Real.exp (k * a) ^ (incident (drawFormula d) B).card := by
      rw [mul_sum]
      refine sum_le_sum fun d _ ↦ ?_
      rw [mul_left_comm, ← Real.exp_nat_mul, ← Real.exp_add]
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (drawMass_pos hkn d).le
      have hb := Nat.cast_le (α := ℝ) |>.mpr (near_le d B)
      push_cast at hb
      change a * _ ≤ _
      linarith only [mul_le_mul_of_nonneg_left hb ha.le]
    _ ≤ Real.exp (a * B.card) * Real.exp (x * hitMass k B) ^ m := by
      rw [incident_pgf hkn]
      refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀
        (add_nonneg zero_le_one (mul_nonneg hx hp)) ?_ m) (Real.exp_pos _).le
      rw [add_comm]
      exact Real.add_one_le_exp _
    _ ≤ _ := by rw [← Real.exp_nat_mul, ← Real.exp_add]; exact Real.exp_le_exp.mpr h

end

end

end Papers.arxiv_2611_05981.Spread
