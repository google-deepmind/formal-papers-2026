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

public import Papers.arxiv_2611_05981.WitnessWeight

/-!
# The exact law of the unforced set
-/

namespace Papers.arxiv_2611_05981.Witness

public section

noncomputable section

open Finset Real SoftField

open AuxiliaryCore

variable {n k m j q r : ℕ} {U W S R V A L B : Finset (Fin n)} {v w : Fin n}
  {x y : Assignment n} {c : RandomClause n k} {d : FormulaDraw n k j}
  {ε κ N u ξ T ρ : ℝ}
  {τ : ℝ}

open PoissonSupport

/-- Kill any sample containing a clause forcing a variable of U. -/
@[expose] def accept (x : Assignment n) (U : Finset (Fin n)) (c : RandomClause n k) : ℝ :=
  if points x U c then 0 else 1

theorem accept_nonneg (x : Assignment n) (U : Finset (Fin n)) (c : RandomClause n k) :
    0 ≤ accept x U c := ite_nonneg le_rfl zero_le_one

/-- Number of hits outside U, by variable. -/
@[expose] def mark (x : Assignment n) (U : Finset (Fin n)) (c : RandomClause n k) :=
  (record x U ∅ ∅ c).1

theorem mark_pos (i : ↥(Uᶜ)) :
    0 < shift (mark x U) ⟨j, d⟩ i ↔ i.val ∉ unforced (drawFormula d) x := by
  rw [shift, Finset.sum_apply, sum_pos_iff_of_nonneg (fun _ _ ↦ Nat.zero_le _)]
  simp only [mark, record_outside, mem_univ, true_and, mem_unforced, not_forall,
    not_not, externally, drawFormula]

theorem accept_one (hu : U ⊆ unforced (drawFormula d) x) : ∏ a, accept x U (d a) = 1 := by
  refine prod_eq_one fun a _ ↦ ite_eq_right ?_
  rintro ⟨v, hv, hf⟩
  exact mem_unforced.mp (hu hv) a hf

theorem accept_zero (hu : ¬U ⊆ unforced (drawFormula d) x) : ∏ a, accept x U (d a) = 0 := by
  obtain ⟨v, hv, hn⟩ := not_subset.mp hu
  rw [mem_unforced, not_forall] at hn
  obtain ⟨a, ha⟩ := hn
  exact prod_eq_zero (mem_univ a) (ite_eq_left ⟨v, hv, not_not.mp ha⟩)

theorem hit_eq (x : Assignment n) (U : Finset (Fin n)) (d : Cloud (RandomClause n k)) :
    hit (fun e : Cloud (RandomClause n k) ↦ unforced (drawFormula e.2) x = U) d =
      1 * (∏ a, accept x U (d.2 a)) * penalty 0 (shift (mark x U) d) := by
  classical
  obtain ⟨j, d⟩ := d
  rw [hit, one_mul]
  by_cases hu : U ⊆ unforced (drawFormula d) x
  · rw [accept_one hu, one_mul]
    by_cases he : unforced (drawFormula d) x = U
    · rw [ite_eq_left he]
      exact (prod_eq_one fun i _ ↦ ite_eq_right ((mark_pos i).mpr (by
        rw [he]
        exact mem_compl.mp i.property)).ne').symm
    · rw [ite_eq_right he]
      obtain ⟨v, hv, hn⟩ := not_subset.mp (mt (Subset.antisymm · hu) he)
      let i : ↥(Uᶜ) := ⟨v, mem_compl.mpr hn⟩
      have hz : shift (mark x U) ⟨j, d⟩ i = 0 :=
        Nat.eq_zero_of_not_pos (fun hp ↦ (mark_pos i).mp hp hv)
      symm
      exact Finset.prod_eq_zero (mem_univ i) (ite_eq_left hz)
  · rw [accept_zero hu, zero_mul, ite_eq_right (fun h ↦ hu (subset_of_eq h.symm))]

theorem accept_test (x : Assignment n) (U : Finset (Fin n))
    (c : RandomClause n k) (g : (↥(Uᶜ) → ℕ) → ℝ) :
    accept x U c * g (mark x U c) = (if points x univ c then 0 else g 0) +
      ∑ i, if externally x U c i then g (tick i) else 0 := by
  by_cases he : ∃ i, externally x U c i
  · obtain ⟨i, hi⟩ := he
    have hn : ¬points x U c := by
      rintro ⟨v, hv, hf⟩
      exact mem_compl.mp i.property ((force_unique hf hi) ▸ hv)
    have hp : points x univ c := ⟨i.val, mem_univ _, hi⟩
    rw [accept, ite_eq_right hn, one_mul, mark, record_external (empty_subset _) hi,
      ite_eq_left hp, zero_add, sum_eq_single_of_mem i (mem_univ _), ite_eq_left hi]
    exact fun a _ h ↦ ite_eq_right fun ha ↦ h (Subtype.ext (force_unique ha hi))
  · have hm : mark x U c = 0 :=
      sum_eq_zero fun i _ ↦ ite_eq_right (not_exists.mp he i)
    rw [hm, sum_eq_zero (fun i _ ↦ ite_eq_right (not_exists.mp he i)), add_zero, accept]
    by_cases hp : points x univ c
    · obtain ⟨v, _, hf⟩ := hp
      have hv : v ∈ U := by
        by_contra hn
        exact he ⟨⟨v, mem_compl.mpr hn⟩, hf⟩
      rw [ite_eq_left (show points x U c from ⟨v, hv, hf⟩), zero_mul,
        ite_eq_left (show points x univ c from ⟨v, mem_univ _, hf⟩)]
    · have hn : ¬points x U c := by
        rintro ⟨v, _, hf⟩
        exact hp ⟨v, mem_univ _, hf⟩
      rw [ite_eq_right hn, one_mul, ite_eq_right hp]

theorem idle_others (hk : 0 < k) (hkn : k ≤ n) (m : ℕ) (x : Assignment n) :
    (∑ c : RandomClause n k with ¬points x univ c, intensity m x c) =
      m - n * rate n k m := by
  have hs := points_sum hk hkn m x univ
  rw [card_univ, Fintype.card_fin] at hs
  rw [eq_sub_iff_add_eq, add_comm, ← hs, sum_filter_add_sum_filter_not, total hk hkn]

theorem mark_split (hk : 0 < k) (hkn : k ≤ n) (m : ℕ) (x : Assignment n)
    (U : Finset (Fin n)) :
    Split (fun c : RandomClause n k ↦ intensity m x c * accept x U c) (mark x U)
      (fun _ : Unit ↦ m - n * rate n k m) (fun _ ↦ 0)
      (fun _ : ↥(Uᶜ) ↦ rate n k m) tick := by
  intro g _
  simp only [tsum_fintype, Fintype.sum_unique, mul_assoc, accept_test,
    mul_add, sum_add_distrib, mul_ite, mul_zero, mul_sum]
  congr 1
  · rw [← idle_others hk hkn m x, sum_mul, sum_filter]
    simp
  · rw [sum_comm]
    simp only [externally, ← sum_filter, ← sum_mul, forcing hk hkn]

/-- The probability of seeing precisely U as the unforced set when each
variable is unforced independently with probability p. -/
@[expose] def setMass (p : ℝ) (U : Finset (Fin n)) :=
  p ^ U.card * (1 - p) ^ (n - U.card)

theorem normalizer (t : ℝ) (U : Finset (Fin n)) :
    exp (-(n * t)) * (exp t - 1) ^ (n - U.card) = setMass (exp (-t)) U := by
  have hc : U.card ≤ n := (card_le_univ U).trans_eq (Fintype.card_fin _)
  have he : exp (-t) * (exp t - 1) = 1 - exp (-t) := by
    rw [mul_sub, ← exp_add, neg_add_cancel, exp_zero, mul_one]
  rw [← mul_neg, exp_nat_mul, setMass, ← he, mul_pow, ← mul_assoc, ← pow_add,
    Nat.add_sub_of_le hc]

theorem unforced_law (hk : 0 < k) (hkn : k ≤ n) (m : ℕ) (x : Assignment n)
    (U : Finset (Fin n)) :
    chance (intensity (k := k) m x) (fun e ↦ unforced (drawFormula e.2) x = U) =
      setMass (exp (-rate n k m)) U := by
  have hr := rate_nonneg hk hkn m
  have ho : 0 ≤ (m : ℝ) - n * rate n k m := by
    rw [← idle_others hk hkn m x]
    exact sum_nonneg fun _ _ ↦ intensity_nonneg ..
  have h0 : Probe (penalty (A := ↥(Uᶜ)) 0) := penalty_probe le_rfl zero_le_one
  have ht := tilt_sum (fun c : RandomClause n k ↦ intensity_nonneg m x c)
    (accept_nonneg x U) (mark x U) h0 1
  rw [total hk hkn, mul_one, series_split (mark_split hk hkn m x U)
    (fun _ ↦ mul_nonneg (intensity_nonneg ..) (accept_nonneg ..)) (fun _ ↦ ho)
    (fun _ ↦ hr) h0, series, Fintype.sum_unique, zero_shift_cloud _ ho, alphabet hr
      le_rfl zero_le_one, add_zero, Fintype.card_coe, card_compl, Fintype.card_fin,
    ← mul_assoc, ← exp_add,
    show -(m : ℝ) + (m - n * rate n k m) = -(n * rate n k m) by ring, normalizer] at ht
  exact (chance_sum (fun c ↦ intensity_nonneg m x c) _).unique
    (ht.congr_fun fun e ↦ by rw [hit_eq])

end

end

end Papers.arxiv_2611_05981.Witness
