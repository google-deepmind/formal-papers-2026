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

public import Papers.arxiv_2611_05981.ConnectTransferMean

/-!
# The events in the proof of Theorem 1.1

The event predicates are parameters. The original experiment uses two independent
indexed formula draws. The Poisson experiment tests one multiset, keeping the
endpoints fixed. Both experiments use the same schedule across interpolation indices.
-/

namespace Papers.arxiv_2611_05981

public section

open Finset Augmentation

noncomputable section

/-- The coordinate and the proposed value at every step of a coupled walk. -/
abbrev Schedule (n t : ℕ) := Fin t → Fin n × Bool

/-- Predicates at the `b + 1` interpolation states and `b` transitions.
The repair predicate at a transition represents success for every permissible
initial repair set, including sets selected from earlier runs. -/
structure ConnectEvents (n k b t : ℕ) where
  /-- Regular augmented multisets. -/
  regular : Set (Multiset (RandomClause n k))
  /-- Schedules whose two terminal states across this block are close. -/
  close : Fin b → (Fin 2 → Assignment n) → Multiset (RandomClause n k) → Set (Schedule n t)
  /-- Schedules leaving few exceptional clauses at this state. -/
  few : Fin (b + 1) → (Fin 2 → Assignment n) → Multiset (RandomClause n k) → Set (Schedule n t)
  /-- Schedules admitting all required repairs for this block. -/
  repair : Fin b → (Fin 2 → Assignment n) → Multiset (RandomClause n k) → Set (Schedule n t)

namespace ConnectEvents

variable {n k m b t : ℕ} (E : ConnectEvents n k b t)

open scoped Classical in
/-- The probability of an event under independent uniform updates. -/
@[expose] def scheduleRate (P : Schedule n t → Prop) : ℝ :=
  (∑ us, if P us then (1 : ℝ) else 0) / Fintype.card (Schedule n t)

theorem scheduleRate_mem (P : Schedule n t → Prop) :
    scheduleRate P ∈ Set.Icc (0 : ℝ) 1 := by
  classical
  rw [scheduleRate, sum_boole]
  exact ⟨by positivity, div_le_one_of_le₀ (Nat.cast_le.mpr (card_filter_le _ _)) (by positivity)⟩

private theorem scheduleRate_compl (hn : 0 < n) (P : Schedule n t → Prop) :
    1 - scheduleRate P = scheduleRate (fun us ↦ ¬ P us) := by
  classical
  let : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
  have hpos : 0 < (Fintype.card (Schedule n t) : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  rw [sub_eq_iff_eq_add]
  unfold scheduleRate
  rw [← add_div, ← sum_add_distrib, eq_div_iff hpos.ne', one_mul]
  symm
  calc
    _ = ∑ _us : Schedule n t, (1 : ℝ) := by
      refine sum_congr rfl fun us _ ↦ ?_
      by_cases hp : P us <;> simp [hp]
    _ = _ := by rw [sum_const, card_univ, nsmul_eq_mul, mul_one]

private theorem scheduleRate_union {ι : Type*} [Fintype ι] {P : Schedule n t → Prop}
    (G : ι → Schedule n t → Prop) (h : ∀ us, P us → ∃ i, G i us) :
    scheduleRate P ≤ ∑ i, scheduleRate (G i) := by
  classical
  simp only [scheduleRate, div_eq_mul_inv, ← sum_mul]
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  rw [sum_comm (s := (univ : Finset ι))]
  refine sum_le_sum fun us _ ↦ ?_
  have hnn (i : ι) (_ : i ∈ univ) : 0 ≤ if G i us then (1 : ℝ) else 0 := by
    split <;> simp
  split
  · next hp =>
    obtain ⟨i, hi⟩ := h us hp
    simpa only [hi, ↓reduceIte] using single_le_sum hnn (mem_univ i)
  · exact sum_nonneg hnn

/-- All three success conditions of §7 for a single run. -/
@[expose] def Good (x : Fin 2 → Assignment n) (S : Multiset (RandomClause n k))
    (us : Schedule n t) : Prop :=
  S ∈ E.regular ∧ (∀ i, us ∈ E.close i x S) ∧ (∀ i, us ∈ E.few i x S) ∧ ∀ i, us ∈ E.repair i x S

/-- Failure of regularity (`none`) or proximity in a specified block (`some i`),
simultaneously testing all pairs on the same draws and update schedule. -/
@[expose] def originalBad (d a : FormulaDraw n k m) (i : Option (Fin b))
    (us : Schedule n t) : Prop :=
  match i with
  | none => ∃ σ τ, augmented σ τ d a ∉ E.regular
  | some j => ∃ x : Fin 2 → Assignment n, us ∉ E.close j x (augmented (x 0) (x 1) d a)

/-- Failure due to too many exceptional clauses at a state (`inl`), or failure
of repair despite few exceptional clauses at a transition (`inr`). -/
@[expose] def repairBad (x : Fin 2 → Assignment n) (S : Multiset (RandomClause n k))
    (i : Fin (b + 1) ⊕ Fin b) (us : Schedule n t) : Prop :=
  S ∈ E.regular ∧ match i with
    | .inl j => us ∉ E.few j x S
    | .inr j => us ∈ E.few j.castSucc x S ∧ us ∉ E.repair j x S

/-- Conditional failure probability at an original-model index. -/
@[expose] def originalRate (hkn : k ≤ n) (d : FormulaDraw n k m) (i : Option (Fin b)) : ℝ :=
  ∑ a, drawMass hkn a * scheduleRate (E.originalBad d a i)

/-- Probability of the repair union in the shared schedule, given a multiset. -/
@[expose] def repairRate (x : Fin 2 → Assignment n) (S : Multiset (RandomClause n k)) : ℝ :=
  scheduleRate (fun us ↦ ∃ i, E.repairBad x S i us)

/-- Probability of the three good conditions given the formula and endpoints. -/
@[expose] def success (hkn : k ≤ n) (d : FormulaDraw n k m) (σ τ : Assignment n) : ℝ :=
  ∑ a, drawMass hkn a * scheduleRate (E.Good ![σ, τ] (augmented σ τ d a))

theorem success_mem (hkn : k ≤ n) (d : FormulaDraw n k m) (σ τ : Assignment n) :
    E.success hkn d σ τ ∈ Set.Icc (0 : ℝ) 1 :=
  auxiliaryRate_mem hkn (fun S ↦ scheduleRate_mem (E.Good ![σ, τ] S)) d σ τ

theorem repairRate_mem (x : Fin 2 → Assignment n) (S : Multiset (RandomClause n k)) :
    E.repairRate x S ∈ Set.Icc (0 : ℝ) 1 := scheduleRate_mem _

theorem originalRate_nonneg (hkn : k ≤ n) (d : FormulaDraw n k m) (i : Option (Fin b)) :
    0 ≤ E.originalRate hkn d i :=
  sum_nonneg fun a _ ↦ mul_nonneg (drawMass_pos hkn a).le (scheduleRate_mem _).1

private theorem run_failure (hn : 0 < n) (d a : FormulaDraw n k m) (x : Fin 2 → Assignment n) :
    1 - scheduleRate (E.Good x (augmented (x 0) (x 1) d a)) ≤
      (∑ i, scheduleRate (E.originalBad d a i)) +
      E.repairRate x (augmented (x 0) (x 1) d a) := by
  let S := augmented (x 0) (x 1) d a
  let G : Option (Option (Fin b)) → Schedule n t → Prop :=
    fun i us ↦ match i with
    | none => ∃ j, E.repairBad x S j us
    | some j => E.originalBad d a j us
  rw [scheduleRate_compl hn, add_comm]
  suffices hh : ∀ us, ¬ E.Good x S us → ∃ i, G i us by
    have h := scheduleRate_union G hh
    rw [Fintype.sum_option] at h
    exact h
  intro us h
  by_cases hreg : S ∈ E.regular
  · by_cases hc : ∀ i, us ∈ E.close i x S
    · by_cases hf : ∀ i, us ∈ E.few i x S
      · obtain ⟨i, hi⟩ := not_forall.mp (fun hr ↦ h ⟨hreg, hc, hf, hr⟩)
        exact ⟨none, .inr i, hreg, hf i.castSucc, hi⟩
      · obtain ⟨i, hi⟩ := not_forall.mp hf
        exact ⟨none, .inl i, hreg, hi⟩
    · obtain ⟨i, hi⟩ := not_forall.mp hc
      exact ⟨some (some i), x, hi⟩
  · exact ⟨some none, x 0, x 1, hreg⟩

/-- Direct comparison before averaging over formulas or endpoints. -/
theorem failure_le (hn : 0 < n) (hkn : k ≤ n) (d : FormulaDraw n k m)
    (x : Fin 2 → Assignment n) :
    1 - E.success hkn d (x 0) (x 1) ≤ (∑ i, E.originalRate hkn d i) +
      auxiliaryRate hkn (E.repairRate x) d (x 0) (x 1) := by
  have hx : ![x 0, x 1] = x := (finTwoArrowEquiv _).injective rfl
  unfold success originalRate auxiliaryRate
  rw [hx, sum_comm (s := (univ : Finset (Option (Fin b)))), ← sum_add_distrib,
    ← sum_drawMass (m := m) hkn, ← sum_sub_distrib]
  refine sum_le_sum fun a _ ↦ ?_
  rw [← mul_sum, ← mul_add, ← mul_one (drawMass hkn a), mul_assoc, one_mul,
    ← mul_sub, mul_one]
  exact mul_le_mul_of_nonneg_left (E.run_failure hn d a x) (drawMass_pos hkn a).le

/-- The deterministic path construction is needed only on good runs with solution
endpoints. The path is for the original formula. -/
@[expose] def ShortPaths (m L : ℕ) : Prop :=
  ∀ d a : FormulaDraw n k m, ∀ σ ∈ drawSolutions d, ∀ τ ∈ drawSolutions d,
    ∀ us, E.Good ![σ, τ] (augmented σ τ d a) us →
      ∃ w, SatisfyingPath (drawFormula d) univ σ τ w ∧ w.length ≤ L

theorem success_sound (hkn : k ≤ n) {L : ℕ} (h : E.ShortPaths m L) (d : FormulaDraw n k m) :
    SoundAt (drawFormula d) (E.success hkn d) L := by
  classical
  intro σ hσ τ hτ hp
  by_contra he
  have hbad (a : FormulaDraw n k m) (us : Schedule n t) :
      ¬ E.Good ![σ, τ] (augmented σ τ d a) us := fun hg ↦ he (h d a σ hσ τ hτ us hg)
  simp [success, scheduleRate, hbad] at hp

/-- The four input estimates, before the unions over interpolation indices. The
first two average two indexed formula draws. The latter two fix the endpoints and
average over a Poisson multiset. All four average a common random schedule. -/
structure Bounds (hkn : k ≤ n) (m : ℕ) (ρ : ℝ) : Prop where
  regularity : (∑ d : FormulaDraw n k m, drawMass hkn d * E.originalRate hkn d none) ≤
    1 / (n : ℝ) ^ 4
  proximity : ∀ i, (∑ d : FormulaDraw n k m, drawMass hkn d * E.originalRate hkn d (some i)) ≤
    Real.exp (-4 * n / (b : ℝ))
  exceptions : ∀ (x : Fin 2 → Assignment n) i, poissonMass (clauseWeight hkn)
    (fun S ↦ scheduleRate (E.repairBad x S (.inl i))) m ≤ 2 * Real.exp (-4 * ρ ^ 10 * n)
  repairs : ∀ (x : Fin 2 → Assignment n) i, poissonMass (clauseWeight hkn)
    (fun S ↦ scheduleRate (E.repairBad x S (.inr i))) m ≤ Real.exp (-(ρ ^ 8) * n)

variable {E} {hkn : k ≤ n} {ρ : ℝ}

theorem Bounds.original (h : E.Bounds hkn m ρ) :
    (∑ d : FormulaDraw n k m, drawMass hkn d * ∑ i, E.originalRate hkn d i) ≤
      1 / (n : ℝ) ^ 4 + b * Real.exp (-4 * n / (b : ℝ)) := by
  simp only [mul_sum]
  rw [sum_comm, Fintype.sum_option]
  refine add_le_add h.regularity ?_
  simpa only [sum_const, card_fin, nsmul_eq_mul] using sum_le_sum
    (s := (univ : Finset (Fin b))) (fun i _ ↦ h.proximity i)

theorem Bounds.poisson (h : E.Bounds hkn m ρ) (x : Fin 2 → Assignment n) :
    poissonMass (clauseWeight hkn) (E.repairRate x) m ≤
      2 * (b + 1 : ℝ) * Real.exp (-4 * ρ ^ 10 * n) + b * Real.exp (-(ρ ^ 8) * n) := by
  let G (i : Fin (b + 1) ⊕ Fin b) (S : Multiset (RandomClause n k)) :=
    scheduleRate (E.repairBad x S i)
  refine (poissonMass_union hkn m (G := G) (E.repairRate_mem x)
    (fun i S ↦ scheduleRate_mem _) (fun S ↦ scheduleRate_union (E.repairBad x S)
      (fun _ hbad ↦ hbad))).trans ?_
  rw [Fintype.sum_sum_type]
  refine add_le_add ?_ ?_
  · have hsum := sum_le_sum (s := (univ : Finset (Fin (b + 1)))) (fun i _ ↦ h.exceptions x i)
    simpa only [sum_const, card_fin, nsmul_eq_mul, Nat.cast_add, Nat.cast_one,
      mul_left_comm (b + 1 : ℝ) 2, mul_assoc] using hsum
  · simpa only [sum_const, card_fin, nsmul_eq_mul] using sum_le_sum
      (s := (univ : Finset (Fin b))) (fun i _ ↦ h.repairs x i)

end ConnectEvents

end

end

end Papers.arxiv_2611_05981
