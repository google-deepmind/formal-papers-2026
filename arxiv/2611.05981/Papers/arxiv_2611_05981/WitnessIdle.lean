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

public import Papers.arxiv_2611_05981.WitnessMarks
public import Papers.arxiv_2611_05981.WitnessTail

/-!
# The unmarked part of the tilted intensity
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

/-- Occurrences forcing some variable in the specified set. -/
@[expose] def points (x : Assignment n) (S : Finset (Fin n)) (c : RandomClause n k) :=
  ∃ v ∈ S, Forces (drawClause c) x v

instance (x : Assignment n) (S : Finset (Fin n)) (c : RandomClause n k) :
    Decidable (points x S c) := by unfold points; infer_instance

theorem points_univ : points x univ c ↔ (sat (drawClause c) x).card = 1 := by
  simp only [points, mem_univ, true_and, Forces, card_eq_one]

theorem points_sum (hk : 0 < k) (h : k ≤ n) (m : ℕ) (x : Assignment n) (S : Finset (Fin n)) :
    ∑ c : RandomClause n k with points x S c, intensity m x c =
      S.card * rate n k m := by
  rw [sum_filter]
  have e (c : RandomClause n k) : (if points x S c then intensity m x c else 0) =
      ∑ v ∈ S, if Forces (drawClause c) x v then intensity m x c else 0 := by
    split
    · next hp =>
        obtain ⟨v, hv, hf⟩ := hp
        rw [sum_eq_single_of_mem v hv, ite_eq_left hf]
        exact fun w _ hn ↦ ite_eq_right fun hw ↦ hn (force_unique hw hf)
    · next hn =>
        exact (sum_eq_zero fun v hv ↦ ite_eq_right fun hf ↦ hn ⟨v, hv, hf⟩).symm
  simp_rw [e]
  rw [sum_comm]
  simp only [← sum_filter, forcing hk h, sum_const, nsmul_eq_mul]

/-- A scalar majorant for the weight of occurrences not contributing a mark.
The last summand pays for exceptional incidences. -/
@[expose] def idle (x : Assignment n) (W S L : Finset (Fin n)) (T τ : ℝ)
    (c : RandomClause n k) :=
  (if points x univ c then 0 else if Twin x W L c then τ else 1) +
    (if points x S c then τ else 0) + extra x W T c

theorem idle_nonneg (x : Assignment n) (W S L : Finset (Fin n)) (T : ℝ) (ht : 0 ≤ τ)
    (c : RandomClause n k) : 0 ≤ idle x W S L T τ c :=
  add_nonneg (add_nonneg (ite_nonneg le_rfl (ite_nonneg ht zero_le_one))
    (ite_nonneg ht le_rfl)) (extra_nonneg ..)

theorem idle_eq (x : Assignment n) (W S L : Finset (Fin n)) (T τ : ℝ) (c : RandomClause n k) :
    idle x W S L T τ c = 1 - (if points x univ c then 1 else 0) -
      (if Twin x W L c then 1 - τ else 0) + (if points x S c then τ else 0) +
        extra x W T c := by
  unfold idle
  by_cases ht : Twin x W L c
  · have hn : ¬points x univ c := fun hp ↦ by
      have e := points_univ.mp hp
      rw [ht.1] at e
      contradiction
    simp only [ite_eq_right hn, ite_eq_left ht]
    ring
  · simp only [ite_eq_right ht]
    by_cases hp : points x univ c <;> simp [hp]

/-- Total intensity of the unmarked majorant. -/
@[expose] def idleMass (k m : ℕ) (x : Assignment n) (W S L : Finset (Fin n)) (T τ : ℝ) :=
  ∑ c : RandomClause n k, intensity m x c * idle x W S L T τ c

theorem idleMass_nonneg (k m : ℕ) (x : Assignment n) (W S L : Finset (Fin n)) (T : ℝ)
    (ht : 0 ≤ τ) : 0 ≤ idleMass k m x W S L T τ :=
  sum_nonneg fun _ _ ↦ mul_nonneg (intensity_nonneg ..) (idle_nonneg _ _ _ _ _ ht _)

theorem idleMass_eq (hk : 2 ≤ k) (h : k ≤ n) (m : ℕ) (x : Assignment n) (hl : L ⊆ W)
    (S : Finset (Fin n)) (T τ : ℝ) :
    idleMass k m x W S L T τ =
      m - n * rate n k m - ((L.card.choose 2 : ℝ) * entryRate k m W) * (1 - τ) +
        S.card * rate n k m * τ + surcharge k m x W T := by
  have hk' : 0 < k := by omega
  simp only [idleMass, idle_eq, mul_add, mul_sub, mul_ite, mul_zero, mul_one,
    sum_add_distrib, sum_sub_distrib, ← sum_filter, ← sum_mul, total hk' h,
    points_sum hk' h, card_univ, Fintype.card_fin, twin_sum x m hk hl, surcharge]

end

end

end Papers.arxiv_2611_05981.Witness
