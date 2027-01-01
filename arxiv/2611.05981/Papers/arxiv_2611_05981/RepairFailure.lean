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

public import Papers.arxiv_2611_05981.RepairTransfer
public import Papers.arxiv_2611_05981.RepairViewStationary
public import Papers.arxiv_2611_05981.RepairBlocked
public import Papers.arxiv_2611_05981.RepairLinkMoment

/-!
# Repair probabilities from the distribution of marked clauses
-/

namespace Papers.arxiv_2611_05981.LocalRepair

public section

open Finset

noncomputable section

variable {n m k : ℕ} {F : Formula n m} {I : Finset (Fin m)} {x : Assignment n}
  {W : Finset (Fin n)}

open Filter Augmentation ConnectEvents Spread Escape Connectivity

variable {t D : ℕ} {ρ η : ℝ}

open scoped Classical in
/-- The Poisson probability of a set of draws. -/
@[expose] def risk (hkn : k ≤ n) (m : ℕ) (P : Multiset (RandomClause n k) → Prop) :=
  poissonMass (clauseWeight hkn) (fun S ↦ if P S then 1 else 0) m

theorem risk_eq (hkn : k ≤ n) (m : ℕ) (P : Multiset (RandomClause n k) → Prop)
    [DecidablePred P] :
    risk hkn m P = poissonMass (clauseWeight hkn) (fun S ↦ if P S then 1 else 0) m := by
  unfold risk
  congr 1
  funext S
  by_cases h : P S <;> simp [h]

theorem risk_union (hkn : k ≤ n) (m : ℕ) (E G : Multiset (RandomClause n k) → Prop) :
    risk hkn m (fun S ↦ E S ∨ G S) ≤ risk hkn m E + risk hkn m G := by
  classical
  rw [risk_eq hkn m (fun S ↦ E S ∨ G S), risk_eq hkn m E, risk_eq hkn m G]
  exact poisson_two_events hkn m (fun S ↦ E S ∨ G S) E G (fun _ h ↦ h)

/-- Bad event for the simultaneous estimate on forcing clauses. -/
@[expose] def excessForcing (ρ : ℝ) (z : Assignment n) (S : Multiset (RandomClause n k)) :=
  ∃ B : Finset (Fin n), ρ ^ 4 * n ≤ B.card ∧ B.card ≤ ⌈2 * ρ * n⌉₊ ∧
    Real.log k ^ 8 * B.card < ((forcedIn (drawFormula (indexed S)) (kept S z) z B).card : ℝ)

/-- Bad event for the weighted link estimate, including all possible omitted signs. -/
@[expose] def excessLinks (ρ : ℝ) (z : Assignment n) (S : Multiset (RandomClause n k)) :=
  ∃ B : Finset (Fin n), ρ ^ 4 * n ≤ B.card ∧ (B.card : ℝ) ≤ ρ * n ∧
    (1 + 1 / (4 * Real.log k ^ 6)) * B.card ≤ (S.map (linkScore z B)).sum

/-- The first event of Lemma 7.11 may be bounded with different families of trees. -/
@[expose] def CoversBlocked (ρ : ℝ) (z : Assignment n)
    (E : Multiset (RandomClause n k) → Prop) : Prop :=
  ∀ S y, ¬ E (view z z y S) → ∀ B : Finset (Fin n), (B.card : ℝ) ≤ ρ * n →
    ((noTree (drawFormula (indexed S)) (kept S z) y k B).card : ℝ) <
      max (ρ ^ 4 * n) (B.card / (1024 * Real.log k ^ 20))

theorem small_of_view {z y : Assignment n} {S : Multiset (RandomClause n k)}
    {E : Multiset (RandomClause n k) → Prop} (hc : CoversBlocked ρ z E)
    (h : ¬ (E (view z z y S) ∨ excessForcing ρ z (view z z y S) ∨
      excessLinks ρ z (view z z y S))) :
    SmallSets (drawFormula (indexed S)) (kept S z) y k ρ := by
  refine ⟨hc S y (fun h' ↦ h (.inl h')), ?_, ?_⟩
  · intro B hl hu
    rw [view_forced z z y S B]
    exact le_of_not_gt fun ht ↦ h (.inr (.inl ⟨B, hl, hu, ht⟩))
  · intro B hl hu
    exact lt_of_le_of_lt (view_links z z y S B)
      (lt_of_not_ge fun ht ↦ h (.inr (.inr ⟨B, hl, hu, ht⟩)))

private theorem poisson_mono (hkn : k ≤ n) (m : ℕ)
    {A C : Multiset (RandomClause n k) → ℝ}
    (ha : ∀ S, A S ∈ Set.Icc (0 : ℝ) 1) (hc : ∀ S, C S ∈ Set.Icc (0 : ℝ) 1)
    (h : ∀ S, A S ≤ C S) :
    poissonMass (clauseWeight hkn) A m ≤ poissonMass (clauseWeight hkn) C m := by
  simpa using poissonMass_union hkn m (G := fun _ : Unit ↦ C) ha
    (fun _ ↦ hc) (fun S ↦ by simpa using h S)

/-- A single change of signs suffices simultaneously for every allowed initial set. -/
theorem failure_le (hkn : k ≤ n) (m t D : ℕ) (η : ℝ) (hb : SizeBounds n k ρ)
    (z : Assignment n) {E : Multiset (RandomClause n k) → Prop} (hc : CoversBlocked ρ z E) :
    poissonMass (clauseWeight hkn)
      (repairFailureRate t ρ (regularSet n k D ρ η) (rule k) z) m ≤
        risk hkn m E + (risk hkn m (excessForcing ρ z) + risk hkn m (excessLinks ρ z)) := by
  classical
  let H := fun S ↦ E S ∨ excessForcing ρ z S ∨ excessLinks ρ z S
  refine le_trans (b := risk hkn m H) ?_ ((risk_union hkn m _ _).trans
    (add_le_add le_rfl (risk_union hkn m _ _)))
  rw [risk_eq hkn m H, ← poisson_view hb.hn hkn m t z H]
  apply poisson_mono hkn m (fun _ ↦ scheduleRate_mem _) (fun _ ↦ scheduleRate_mem _)
  intro S
  unfold scheduleRate
  refine div_le_div_of_nonneg_right (sum_le_sum fun us _ ↦ ?_) (by positivity)
  split
  · next h =>
    have ht : H (view z z (endpoint z us S) S) := by
      by_contra he
      exact h.2.2 (repairs_of_small hb (endpoint_satisfies S z us) h.1 h.2.1
        (small_of_view hc he))
    rw [ite_eq_left ht]
  · split <;> norm_num

private theorem exp_budget {r : ℝ} (hr : 1 ≤ r ^ 8 * n) :
    2 * Real.exp (-10 * r ^ 8 * n) +
      (Real.exp (-10 * r ^ 8 * n) + Real.exp (-10 * r ^ 8 * n)) ≤ Real.exp (-(r ^ 8) * n) := by
  have h : (4 : ℝ) ≤ Real.exp (9 * (r ^ 8 * n)) := by
    linarith only [hr, Real.add_one_le_exp (9 * (r ^ 8 * n))]
  have hs := mul_le_mul_of_nonneg_right h (Real.exp_pos (-10 * r ^ 8 * n)).le
  rw [← Real.exp_add, show 9 * (r ^ 8 * n) + -10 * r ^ 8 * n = -(r ^ 8) * n by ring] at hs
  linarith only [hs]

/-- Removing the forcing and link events leaves only the supply of small trees.
All estimates hold for every walk length, including zero. -/
theorem eventual_failure_of_blocked :
    ∀ᶠ k : ℕ in atTop, ∀ᶠ n : ℕ in atTop, ∀ (hkn : k ≤ n) (m : ℕ),
      (m : ℝ) / n ≤ repairDensity k → m ≤ 2 ^ k * n →
      ∀ (z : Assignment n) (E : Multiset (RandomClause n k) → Prop),
      CoversBlocked (repairScale k) z E →
      risk hkn m E ≤ 2 * Real.exp (-10 * repairScale k ^ 8 * n) →
      ∀ t D, ∀ η : ℝ, poissonMass (clauseWeight hkn)
        (repairFailureRate t (repairScale k) (regularSet n k D (repairScale k) η) (rule k) z) m ≤
          Real.exp (-(repairScale k ^ 8) * n) := by
  classical
  filter_upwards [eventual_sizeBounds, eventual_forcing, eventual_signed_links,
    eventually_ge_atTop 2] with k hs hf hl hk
  have hp := (repairScale_bounds hk).1
  filter_upwards [hs, hf, hl, tendsto_natCast_atTop_atTop.eventually_ge_atTop
    (1 / repairScale k ^ 8)] with n hb hf' hl' hn
  intro hkn m hm hm' z E hc he t D η
  refine (failure_le hkn m t D η hb z hc).trans ((add_le_add he (add_le_add ?_ ?_)).trans
    (exp_budget ((div_le_iff₀ (by positivity)).mp hn |>.trans_eq (mul_comm _ _))))
  · unfold excessForcing
    rw [risk_eq]
    exact hf' hkn m hm z
  · rw [risk_eq]
    apply hl' hkn m hm' z
    intro j d h
    obtain ⟨U, hu, hu', hv⟩ := h
    exact ⟨U, hu, hu', by rwa [link_sum_bag] at hv⟩

end

end

end Papers.arxiv_2611_05981.LocalRepair
