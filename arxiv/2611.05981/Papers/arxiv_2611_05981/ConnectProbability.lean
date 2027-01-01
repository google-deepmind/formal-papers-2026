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

public import Papers.arxiv_2611_05981.ConnectTransferWalks

/-!
# Success probability of Algorithm 2

Average the actual return value over the auxiliary formula and update schedule.
Good runs form a subset of the successful runs. The verifier ensures any other
successes are also short satisfying paths.
-/

namespace Papers.arxiv_2611_05981

public section

open Finset ConnectEvents Augmentation

noncomputable section

variable {n k m b t : ℕ} {ρ : ℝ}

/-- Conditional probability that Connect returns a path, given the original
formula and endpoints. The random inputs have independent uniform laws. -/
@[expose] def runProbability (hkn : k ≤ n) (R : RepairRule n k) (b t : ℕ)
    (d : FormulaDraw n k m) (σ τ : Assignment n) : ℝ :=
  ∑ a, drawMass hkn a * scheduleRate (fun us : Schedule n t ↦
    (connect R b d a σ τ us).isSome)

theorem runProbability_mem (hkn : k ≤ n) (R : RepairRule n k) (b t : ℕ)
    (d : FormulaDraw n k m) (σ τ : Assignment n) :
    runProbability hkn R b t d σ τ ∈ Set.Icc (0 : ℝ) 1 := by
  unfold runProbability
  constructor
  · exact sum_nonneg fun a _ ↦ mul_nonneg (drawMass_pos hkn a).le (scheduleRate_mem _).1
  · refine le_trans ?_ (sum_drawMass (m := m) hkn).le
    exact sum_le_sum fun a _ ↦ mul_le_of_le_one_right (drawMass_pos hkn a).le
      (scheduleRate_mem _).2

/-- On the empty formula the auxiliary draw and updates have no effect. -/
theorem runProbability_empty (hn : 0 < n) (hkn : k ≤ n) (R : RepairRule n k) (b t : ℕ)
    (d : FormulaDraw n k 0) (σ τ : Assignment n) :
    runProbability hkn R b t d σ τ = 1 := by
  let : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
  have hp : 0 < (Fintype.card (Schedule n t) : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have h (a : FormulaDraw n k 0) (us : Schedule n t) : (connect R b d a σ τ us).isSome := by
    obtain ⟨_, hw, _⟩ := connect_zero R b d a σ τ us
    rw [hw]
    rfl
  simp only [runProbability, scheduleRate, h, ↓reduceIte, sum_const, card_univ, nsmul_eq_mul,
    mul_one, div_self hp.ne', sum_drawMass]

/-- All successful outcomes on a nonempty formula pass the path and length checks. -/
theorem runProbability_sound (hm : 1 ≤ m) (hkn : k ≤ n) (R : RepairRule n k) (b t : ℕ)
    (d : FormulaDraw n k m) :
    SoundAt (drawFormula d) (runProbability hkn R b t d) (2 * t + 2 * b * n) := by
  intro σ _ τ _ hp
  by_contra hbad
  have hnone (a : FormulaDraw n k m) (us : Schedule n t) : connect R b d a σ τ us = none := by
    cases h : connect R b d a σ τ us with
    | none => rfl
    | some w =>
      obtain ⟨hw, hl⟩ := connect_correct h
      rw [ite_eq_right (Nat.ne_of_gt hm)] at hl
      exact (hbad ⟨w, hw, hl⟩).elim
  simp [runProbability, scheduleRate, hnone] at hp

/-- Success on all good runs gives the pointwise comparison of success probabilities. -/
theorem good_prob_le_run_prob (hm : 1 ≤ m) (hkn : k ≤ n)
    (hb : 0 < b) (hρ : 0 < ρ) (hρ' : ρ < 1)
    (reg : Set (Multiset (RandomClause n k))) (R : RepairRule n k)
    {d : FormulaDraw n k m} {σ τ : Assignment n} (hσ : σ ∈ drawSolutions d)
    (hτ : τ ∈ drawSolutions d) :
    (walkEvents b t ρ reg R).success hkn d σ τ ≤ runProbability hkn R b t d σ τ := by
  unfold success runProbability
  refine sum_le_sum fun a _ ↦ mul_le_mul_of_nonneg_left ?_ (drawMass_pos hkn a).le
  unfold scheduleRate
  refine div_le_div_of_nonneg_right (sum_le_sum fun us _ ↦ ?_) (Nat.cast_nonneg _)
  split
  · next hg =>
    obtain ⟨w, hw, _⟩ := connect_of_good hm hb hρ hρ' hσ hτ hg
    simp [hw]
  · split <;> simp

open scoped Classical in
/-- Any lower bound for the mass of formulas typical under the good-event rate
applies to the probability of actually returning a verified path. -/
theorem typical_good_le_run (hm : 1 ≤ m) (hkn : k ≤ n)
    (hb : 0 < b) (hρ : 0 < ρ) (hρ' : ρ < 1)
    (reg : Set (Multiset (RandomClause n k))) (R : RepairRule n k) (t : ℕ) :
    (∑ d : FormulaDraw n k m with
      Typical (drawFormula d) ((walkEvents b t ρ reg R).success hkn d) (2 * t + 2 * b * n),
      drawMass hkn d) ≤
      ∑ d : FormulaDraw n k m with
        Typical (drawFormula d) (runProbability hkn R b t d) (2 * t + 2 * b * n),
        drawMass hkn d := by
  refine sum_le_sum_of_subset_of_nonneg ?_ (fun d _ _ ↦ (drawMass_pos hkn d).le)
  intro d hd
  obtain ⟨hd, hg⟩ := mem_filter.mp hd
  exact mem_filter.mpr ⟨hd, hg.mono (fun _ hσ _ hτ ↦
    good_prob_le_run_prob hm hkn hb hρ hρ' reg R hσ hτ)⟩

open scoped Classical in
/-- Conditional transfer for Theorem 1.1 stated with the success rate of Algorithm 2. -/
theorem typical_run_of_walk_bounds (hk : 2 ≤ k) (hkn : k ≤ n) (hm : 1 ≤ m)
    (hα : (m : ℝ) / n ≤ 2 ^ k / 512) (hb : 0 < b) (hρ : 0 < ρ) (hρ' : ρ < 1)
    (reg : Set (Multiset (RandomClause n k))) (R : RepairRule n k)
    (h : (walkEvents b t ρ reg R).Bounds hkn m ρ)
    (hcount : ∑ d : FormulaDraw n k m with ¬ CountCut d, drawMass hkn d ≤ 1 / (2 * (n : ℝ)))
    (herror : connectBound n k m b ρ ≤ 1 / (4 * (n : ℝ) ^ 2)) :
    1 - 1 / (n : ℝ) ≤
      ∑ d : FormulaDraw n k m with
        Typical (drawFormula d) (runProbability hkn R b t d) (2 * t + 2 * b * n),
        drawMass hkn d :=
  (typical_of_walk_bounds hk hkn hm hα hb hρ hρ' reg R h hcount herror).trans
    (typical_good_le_run hm hkn hb hρ hρ' reg R t)

open scoped Classical in
theorem typical_run_empty (hn : 0 < n) (hkn : k ≤ n) (R : RepairRule n k) (b t : ℕ) :
    (∑ d : FormulaDraw n k 0 with Typical (drawFormula d) (runProbability hkn R b t d) n,
      drawMass hkn d) = 1 := by
  have heq (d : FormulaDraw n k 0) : runProbability hkn R b t d = fun _ _ ↦ 1 :=
    funext fun σ ↦ funext fun τ ↦ runProbability_empty hn hkn R b t d σ τ
  simp only [heq]
  exact typical_empty_probability hn hkn

end

end

end Papers.arxiv_2611_05981
