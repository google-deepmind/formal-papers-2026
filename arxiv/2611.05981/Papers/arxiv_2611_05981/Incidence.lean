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

public import Papers.arxiv_2611_05981.RandomFormula
public import Papers.arxiv_2611_05981.Localization
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FieldSimp

/-!
# Clause incidence in Lemma 8.8

Count scopes meeting a fixed set of variables and factor the probability generating
function across independent draws. This gives a finite Chernoff bound.
-/

namespace Papers.arxiv_2611_05981

public section

namespace AuxiliaryCore

open Finset

variable {n k m : ℕ}

/-- Fraction of scopes intersecting a specified set. -/
@[expose] noncomputable def hitMass (k : ℕ) (Q : Finset (Fin n)) : ℝ :=
  (((powersetCard k (univ : Finset (Fin n))).filter
    fun s => ∃ u ∈ Q, u ∈ s).card : ℝ) / n.choose k

/-- The single-clause estimate from Lemma 8.8. -/
theorem hitMass_le (hk : 1 ≤ k) (hkn : k ≤ n) (Q : Finset (Fin n)) :
    hitMass k Q ≤ k * (Q.card : ℝ) / n := by
  let S := powersetCard k (univ : Finset (Fin n))
  let T (u : Fin n) := S.filter ({u} ⊆ ·)
  have hcard (u : Fin n) : (T u).card = (n - 1).choose (k - 1) := by
    unfold T S
    rw [card_filter_powersetCard_subset _ _ _ (subset_univ _) (by simpa using hk),
      card_fin, card_singleton]
  have hsub : (S.filter fun s => ∃ u ∈ Q, u ∈ s) ⊆ Q.biUnion T := by
    intro s hs
    obtain ⟨hs', u, hu, hsu⟩ := mem_filter.mp hs
    exact mem_biUnion.mpr ⟨u, hu, mem_filter.mpr ⟨hs', singleton_subset_iff.mpr hsu⟩⟩
  have hcount := (card_le_card hsub).trans card_biUnion_le
  simp only [hcard, sum_const, smul_eq_mul] at hcount
  have hcho : n.choose k * k = n * (n - 1).choose (k - 1) := by
    simpa using Nat.choose_mul (n := n) hk
  unfold hitMass
  rw [div_le_div_iff₀ (Nat.cast_pos.mpr (Nat.choose_pos hkn))
    (Nat.cast_pos.mpr (hk.trans hkn))]
  exact_mod_cast calc
    _ ≤ Q.card * (n - 1).choose (k - 1) * n := Nat.mul_le_mul_right _ hcount
    _ = k * Q.card * n.choose k := by
      rw [mul_assoc, mul_comm _ n, ← hcho]
      ac_rfl

private theorem clause_hit_pgf (hk : k ≤ n) (Q : Finset (Fin n)) (t : ℝ) :
    (∑ c : RandomClause n k, if ∃ u ∈ Q, u ∈ (drawClause c).vars then t else 1) /
      Fintype.card (RandomClause n k) = 1 + (t - 1) * hitMass k Q := by
  have hite (s : Finset (Fin n)) :
      (if ∃ u ∈ Q, u ∈ s then t else 1) =
        1 + (t - 1) * (if ∃ u ∈ Q, u ∈ s then 1 else 0) := by
    split <;> simp
  rw [Fintype.sum_sigma]
  simp only [drawClause, sum_const, card_univ, card_signs, nsmul_eq_mul,
    card_randomClause, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, ← mul_sum]
  rw [sum_coe_sort _ (fun s ↦ if ∃ u ∈ Q, u ∈ s then t else 1)]
  simp only [hite, sum_add_distrib, ← mul_sum, sum_boole, sum_const, nsmul_eq_mul,
    mul_one, card_powersetCard, card_fin, hitMass]
  have hpos : (n.choose k : ℝ) ≠ 0 := (Nat.cast_pos.mpr (Nat.choose_pos hk)).ne'
  field_simp

/-- Exact binomial probability generating function for incident clauses. -/
theorem incident_pgf (hk : k ≤ n) (Q : Finset (Fin n)) (t : ℝ) :
    ∑ d : FormulaDraw n k m, drawMass hk d * t ^ (incident (drawFormula d) Q).card =
      (1 + (t - 1) * hitMass k Q) ^ m := by
  let f (c : RandomClause n k) := if ∃ u ∈ Q, u ∈ (drawClause c).vars then t else 1
  have hprod (d : FormulaDraw n k m) :
      t ^ (incident (drawFormula d) Q).card = ∏ j, f (d j) := by
    rw [← prod_const, incident, prod_filter]
    rfl
  simp only [hprod, drawMass, ← mul_sum]
  rw [← Fintype.prod_sum (fun _ : Fin m ↦ f), prod_const, card_fin,
    Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, mul_comm, ← div_eq_mul_inv,
    ← div_pow, ← clause_hit_pgf hk Q t]

private theorem draw_coordinate_mean (hk : k ≤ n) (f : RandomClause n k → ℝ) (j : Fin m) :
    ∑ d : FormulaDraw n k m, drawMass hk d * f (d j) =
      (∑ c, f c) / Fintype.card (RandomClause n k) := by
  let a := (Fintype.card (RandomClause n k) : ℝ)
  let g (i : Fin m) (c : RandomClause n k) := (if i = j then f c else 1) / a
  have ha : a ≠ 0 := by
    unfold a
    rw [card_randomClause]
    exact (Nat.cast_pos.mpr (Nat.mul_pos (Nat.choose_pos hk) (by positivity))).ne'
  have heq (d : FormulaDraw n k m) :
      drawMass hk d * f (d j) = ∏ i, g i (d i) := by
    unfold g drawMass a
    rw [prod_div_distrib, Fintype.prod_ite_eq' j (fun i => f (d i)), prod_const, card_fin,
      Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, mul_comm, div_eq_mul_inv]
  simp only [heq]
  rw [← Fintype.prod_sum g, Fintype.prod_eq_single j]
  · simp only [g, ↓reduceIte, div_eq_mul_inv, ← sum_mul, a]
  · intro i hi
    simp only [g, hi, ↓reduceIte, one_div, sum_const, card_univ, nsmul_eq_mul]
    exact mul_inv_cancel₀ ha

/-- Mean number of clauses incident to a specified set. -/
theorem incident_mean (hk : k ≤ n) (Q : Finset (Fin n)) :
    ∑ d : FormulaDraw n k m, drawMass hk d * (incident (drawFormula d) Q).card =
      m * hitMass k Q := by
  let f (c : RandomClause n k) := if ∃ u ∈ Q, u ∈ (drawClause c).vars then (1 : ℝ) else 0
  have hcard (d : FormulaDraw n k m) :
      ((incident (drawFormula d) Q).card : ℝ) = ∑ j, f (d j) := by
    unfold f
    rw [sum_boole]
    rfl
  have hf : (∑ c, f c) / Fintype.card (RandomClause n k) = hitMass k Q := by
    rw [Fintype.sum_sigma]
    change (∑ s : Scope n k, ∑ _ : ↥s.val → Bool,
      if ∃ u ∈ Q, u ∈ s.val then (1 : ℝ) else 0) / _ = _
    simp only [sum_const, card_univ, card_signs, nsmul_eq_mul,
      card_randomClause, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, ← mul_sum]
    rw [sum_coe_sort _ (fun s ↦ if ∃ u ∈ Q, u ∈ s then (1 : ℝ) else 0), sum_boole]
    unfold hitMass
    have hpos : (n.choose k : ℝ) ≠ 0 := (Nat.cast_pos.mpr (Nat.choose_pos hk)).ne'
    field_simp
  simp only [hcard, mul_sum]
  rw [sum_comm]
  simp only [draw_coordinate_mean hk f, hf, sum_const, card_fin, nsmul_eq_mul]

/-- A finite Chernoff bound for any fixed set of at most `D` variables. -/
theorem incident_tail (hk : 1 ≤ k) (hkn : k ≤ n) {Q : Finset (Fin n)}
    {D : ℕ} (hQ : Q.card ≤ D) {t : ℝ} (ht : 1 ≤ t) (r : ℕ) :
    (∑ d : FormulaDraw n k m with r ≤ (incident (drawFormula d) Q).card, drawMass hkn d) ≤
      (1 + (t - 1) * (k * (D : ℝ) / n)) ^ m / t ^ r := by
  have ht' : 0 < t := zero_lt_one.trans_le ht
  rw [le_div_iff₀ (pow_pos ht' _), sum_mul, sum_filter]
  refine le_trans (b := ∑ d : FormulaDraw n k m, drawMass hkn d *
    t ^ (incident (drawFormula d) Q).card) ?_ ?_
  · refine sum_le_sum fun d _ => ?_
    split
    · next h => exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ ht h) (drawMass_pos hkn d).le
    · exact mul_nonneg (drawMass_pos hkn d).le (pow_nonneg ht'.le _)
  rw [incident_pgf]
  have hp : 0 ≤ hitMass k Q := by unfold hitMass; positivity
  have htm := sub_nonneg.mpr ht
  apply pow_le_pow_left₀ (by positivity)
  apply add_le_add_right
  apply mul_le_mul_of_nonneg_left _ htm
  exact (hitMass_le hk hkn Q).trans (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hQ) (Nat.cast_nonneg _)) (Nat.cast_nonneg _))

open scoped Classical in
/-- Finite form of the union bound in Lemma 8.8. It suffices to union over sets
with exactly `D` variables because incidence is monotone in the variable set. -/
theorem sparseIncidence_failure (hk : 1 ≤ k) (hkn : k ≤ n) {D : ℕ} (hD : D ≤ n)
    {t : ℝ} (ht : 1 ≤ t) {ε κ N : ℝ} {L : ℕ}
    (hL : (L : ℝ) * (k - 1 : ℕ) ≤ ε * κ * N / 4) :
    (∑ d : FormulaDraw n k m with ¬ SparseIncidence (drawFormula d) k D ε κ N,
      drawMass hkn d) ≤
      n.choose D * ((1 + (t - 1) * (k * (D : ℝ) / n)) ^ m / t ^ (L + 1)) := by
  let S := powersetCard D (univ : Finset (Fin n))
  let over (d : FormulaDraw n k m) (Q : Finset (Fin n)) :=
    L + 1 ≤ (incident (drawFormula d) Q).card
  have hpoint (d : FormulaDraw n k m) :
      (if ¬ SparseIncidence (drawFormula d) k D ε κ N then drawMass hkn d else 0) ≤
        ∑ Q ∈ S, if over d Q then drawMass hkn d else 0 := by
    have hnonneg (Q : Finset (Fin n)) (_ : Q ∈ S) :
        0 ≤ if over d Q then drawMass hkn d else 0 := by
      split
      · exact (drawMass_pos hkn d).le
      · exact le_rfl
    split
    · next h =>
      unfold SparseIncidence at h
      push Not at h
      obtain ⟨Q, hQ, hfail⟩ := h
      obtain ⟨U, hQU, hu, hsize⟩ :=
        exists_subsuperset_card_eq (subset_univ Q) hQ (by simpa using hD)
      have hsub : incident (drawFormula d) Q ⊆ incident (drawFormula d) U := by
        intro j hj
        obtain ⟨u, huq, hv⟩ := (mem_filter.mp hj).2
        exact mem_filter.mpr ⟨mem_univ _, u, hQU huq, hv⟩
      have hbad : over d U := by
        by_contra hh
        have hle : (incident (drawFormula d) U).card ≤ L := by
          unfold over at hh
          omega
        exact hfail.not_ge ((mul_le_mul_of_nonneg_right
          (Nat.cast_le.mpr ((card_le_card hsub).trans hle)) (Nat.cast_nonneg _)).trans hL)
      have huS : U ∈ S := mem_powersetCard.mpr ⟨hu, hsize⟩
      simpa only [hbad, ↓reduceIte] using single_le_sum hnonneg huS
    · exact sum_nonneg hnonneg
  rw [sum_filter]
  refine (sum_le_sum (fun d _ => hpoint d)).trans ?_
  rw [sum_comm]
  have hs : S.card = n.choose D := by simp [S, card_powersetCard]
  rw [← hs, ← nsmul_eq_mul, ← sum_const]
  refine sum_le_sum fun Q hQ => ?_
  unfold over
  rw [← sum_filter]
  exact incident_tail hk hkn (mem_powersetCard.mp hQ).2.le ht (L + 1)

open scoped Classical in
/-- Taking the tilt to be the threshold over the mean upper bound gives the
usual Chernoff power bound for the simultaneous incidence condition. -/
theorem sparseIncidence_chernoff (hk : 1 ≤ k) (hkn : k ≤ n) {D : ℕ} (hD : D ≤ n)
    {ε κ N : ℝ} {L : ℕ} (hL : (L : ℝ) * (k - 1 : ℕ) ≤ ε * κ * N / 4)
    {μ : ℝ} (hμ : μ = m * (k * (D : ℝ) / n)) (hpos : 0 < μ) (hsmall : μ ≤ L + 1) :
    (∑ d : FormulaDraw n k m with ¬ SparseIncidence (drawFormula d) k D ε κ N,
      drawMass hkn d) ≤
      n.choose D * (Real.exp 1 * μ / (L + 1)) ^ (L + 1) := by
  let t : ℝ := (L + 1) / μ
  let p := k * (D : ℝ) / n
  have ht : 1 ≤ t := (one_le_div hpos).mpr hsmall
  refine (sparseIncidence_failure hk hkn hD ht hL).trans ?_
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  have hbase : Real.exp 1 * μ / (L + 1) = Real.exp 1 / t := by
    unfold t
    rw [div_div_eq_mul_div]
  rw [hbase, div_pow (Real.exp 1) t]
  apply div_le_div_of_nonneg_right _ (by positivity)
  have htm : 0 ≤ t - 1 := sub_nonneg.mpr ht
  have hp : 0 ≤ p := by unfold p; positivity
  have hexp : 1 + (t - 1) * p ≤ Real.exp ((t - 1) * p) := by
    rw [add_comm]
    exact Real.add_one_le_exp _
  refine (pow_le_pow_left₀ (add_nonneg zero_le_one (mul_nonneg htm hp)) hexp m).trans ?_
  rw [← Real.exp_nat_mul, ← Real.exp_nat_mul, Real.exp_le_exp, mul_one, Nat.cast_add,
    Nat.cast_one]
  calc
    _ = (t - 1) * μ := by rw [hμ, mul_left_comm]
    _ ≤ t * μ := mul_le_mul_of_nonneg_right (sub_le_self _ zero_le_one) hpos.le
    _ = _ := div_mul_cancel₀ _ hpos.ne'

end AuxiliaryCore

end

end Papers.arxiv_2611_05981
