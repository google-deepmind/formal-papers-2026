/-
Copyright (c) 2026 Gefen Frosh. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gefen Frosh
-/
module

public import Papers.arxiv_2602_14668.Defs
public import Papers.arxiv_2602_14668.Realloc
public import Papers.arxiv_2602_14668.FPTAS
public import Papers.arxiv_2602_14668.ThreeAgentsCore

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Three-Agent BoBW Fairness: Existence, Oracle Algorithm, Verification, and FPTAS

Formalizes Section 3, Theorem 1.1, Lemma 3.1, Theorem 3.1, Theorem 3.2, Remark 3.1, and Lemma F.1
of arXiv:2602.14668v2 on top of `ThreeAgentsCore.lean`:
- `lemma_three_agent_main` (Lemma 3.2) and `theorem_three_agents_main` (Theorem 1.1 & Lemma F.1).
- `alg1FromOracles` / `alg1FromOraclesCerts` and `lemma_poly_time_3` (Lemma 3.1): explicit
  6-allocation lottery built solely from `(P3, ans2)` using at most 15 MMS oracle calls.
- `fptasApproxMMS` and `theorem_verification` (Theorem 3.1 / `lem:verification`): explicit
  polynomial-time verification with FPTAS MMS estimates, DP table size bounds, and explicit
  EEFX certificates.
- `alg1FPTASLottery` / `alg1FPTASCerts` and `theorem_three_agents_fptas_approx` (Theorem 3.2 &
  Remark 3.1): explicit FPTAS lottery with polynomial 2-way and 3-way DP table bounds.
-/

public section

open scoped BigOperators

namespace Papers.arxiv_2602_14668

variable {α : Type*}

/-! ### Explicit 6-Allocation Assembly and Theorem 1.1 -/

section AssemblyAndExistence

/-- Assemble the explicit 6-allocation uniform lottery from three per-divider `DividerResult`s. -/
noncomputable def assembleSixLottery {M : Set α} (res : Fin 3 → DividerResult α)
    (halloc : ∀ i, GameTheory.IsAllocationOn M (res i).X ∧ GameTheory.IsAllocationOn M (res i).Y) :
    RandomizedAllocation M 3 where
  supportSize := 6
  alloc := ![(res 0).X, (res 0).Y, (res 1).X, (res 1).Y, (res 2).X, (res 2).Y]
  prob := fun _ ↦ (1 : ℝ) / 6
  prob_nonneg := fun _ ↦ by norm_num
  prob_sum_one := by norm_num [Fin.sum_univ_six]
  isAlloc := fun t ↦ by
    fin_cases t; exacts [(halloc 0).1, (halloc 0).2, (halloc 1).1, (halloc 1).2,
      (halloc 2).1, (halloc 2).2]

lemma assembleSixLottery_supportSize {M : Set α} (res : Fin 3 → DividerResult α)
    (halloc : ∀ i, GameTheory.IsAllocationOn M (res i).X ∧ GameTheory.IsAllocationOn M (res i).Y) :
    (assembleSixLottery res halloc).supportSize = 6 := by
  rfl

/-- Assemble the matching 6 × 3 matrix of explicit EEFX certificates for `assembleSixLottery`. -/
noncomputable def assembleSixCerts {M : Set α} (res : Fin 3 → DividerResult α)
    (halloc : ∀ i, GameTheory.IsAllocationOn M (res i).X ∧ GameTheory.IsAllocationOn M (res i).Y) :
    Fin (assembleSixLottery res halloc).supportSize → Fin 3 → Fin 3 → Set α :=
  fun t ↦
    (![(res 0).certX, (res 0).certY, (res 1).certX, (res 1).certY, (res 2).certX, (res 2).certY] :
      Fin 6 → Fin 3 → Fin 3 → Set α) (t.cast (assembleSixLottery_supportSize res halloc))

/-- Unified specification of `assembleSixLottery` (Theorem 1.1 at `δ = 0`, Theorem 3.2 at `δ > 0`,
plus Lemma F.1 and explicit EEFX certificates). -/
theorem assembleSixLottery_spec {M : Set α} (hM : M.Finite)
    {v : Fin 3 → Set α → ℝ} (hv : ∀ i, GameTheory.IsAdditiveOn M (v i))
    (hnn : ∀ i, GameTheory.IsNonnegOn M (v i)) {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1)
    {res : Fin 3 → DividerResult α} (hspec : ∀ i, DividerRunSpec M v δ i (res i)) :
    let halloc := fun i ↦ ⟨(hspec i).allocX, (hspec i).allocY⟩
    let μ := assembleSixLottery res halloc
    let certs := assembleSixCerts res halloc
    μ.supportSize = 6 ∧
      IsExAnteAlphaProp μ v (1 - δ) ∧
      (∀ t, ThreeAgentExPostSpec M v δ (μ.alloc t)) ∧
      (∀ t, IsAlphaIMMX M 3 v (μ.alloc t) (1 - δ)) ∧
      (∀ t i, IsEEFXCertificate M (v i) (μ.alloc t i) (certs t i) i) ∧
      (∀ t i, IsEEFXSatisfied M (v i) (Fin 3) i (μ.alloc t i)) ∧
      (∀ t i, (1 - δ) * ((9 / 10 : ℝ) * mmsVal M 3 (v i)) ≤ v i (μ.alloc t i)) ∧
      (∀ t i, (1 - δ) * rmmsVal M 3 (v i) ≤ v i (μ.alloc t i)) := by
  intro halloc μ certs
  have hprop : IsExAnteAlphaProp μ v (1 - δ) := by
    rw [isExAnteAlphaProp_iff]; intro i
    rw [propShare_def, expectedVal_def]
    have hsum :
        (∑ t : Fin 6, (1 / 6 : ℝ) *
          v i (![(res 0).X, (res 0).Y, (res 1).X, (res 1).Y, (res 2).X, (res 2).Y] t i)) =
        (v i ((res 0).X i) + v i ((res 0).Y i) + v i ((res 1).X i) +
          v i ((res 1).Y i) + v i ((res 2).X i) + v i ((res 2).Y i)) / 6 := by
      rw [Fin.sum_univ_six]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      ring
    have hgoal : (1 - δ) * (v i M / ↑3) ≤
        ∑ t : Fin 6, (1 / 6 : ℝ) *
          v i (![(res 0).X, (res 0).Y, (res 1).X, (res 1).Y, (res 2).X, (res 2).Y] t i) := by
      rw [hsum]
      fin_cases i
      · simp only [Fin.zero_eta]
        linarith [(hspec 0).divX, (hspec 0).divY, (hspec 1).tot_other 0 (by decide),
          (hspec 2).tot_other 0 (by decide)]
      · simp only [Fin.mk_one]
        linarith [(hspec 1).divX, (hspec 1).divY, (hspec 0).tot_other 1 (by decide),
          (hspec 2).tot_other 1 (by decide)]
      · simp only [Fin.reduceFinMk]
        linarith [(hspec 2).divX, (hspec 2).divY, (hspec 0).tot_other 2 (by decide),
          (hspec 1).tot_other 2 (by decide)]
    exact hgoal
  have hexpost : ∀ t, ThreeAgentExPostSpec M v δ (μ.alloc t) := fun t ↦ by
    dsimp only [μ, assembleSixLottery] at t ⊢; fin_cases t
    exacts [(hspec 0).specX, (hspec 0).specY, (hspec 1).specX, (hspec 1).specY,
      (hspec 2).specX, (hspec 2).specY]
  have hcerts : ∀ t i, IsEEFXCertificate M (v i) (μ.alloc t i) (certs t i) i := fun t i ↦ by
    dsimp only [μ, certs, assembleSixLottery, assembleSixCerts] at t ⊢; fin_cases t
    exacts [(hspec 0).certX_ok i, (hspec 0).certY_ok i, (hspec 1).certX_ok i,
      (hspec 1).certY_ok i, (hspec 2).certX_ok i, (hspec 2).certY_ok i]
  have himp := fun t ↦
    threeAgentExPostSpec_implies_eimmx hM hv hnn hδ0 hδ1 (μ.isAlloc t) (hexpost t)
  exact ⟨assembleSixLottery_supportSize res halloc, hprop, hexpost, fun t ↦ (himp t).1, hcerts,
    fun t i ↦ (himp t).2.1 i, fun t i ↦ (himp t).2.2.1 i, fun t i ↦ (himp t).2.2.2 i⟩

/-- Lemma 3.2 (`lem:main-lemma`): Exact (`δ = 0`) per-divider existence. -/
theorem lemma_three_agent_main {M : Set α} (hM : M.Finite)
    {v : Fin 3 → Set α → ℝ} (hv : ∀ i, GameTheory.IsAdditiveOn M (v i))
    (hnn : ∀ i, GameTheory.IsNonnegOn M (v i)) (i : Fin 3) :
    ∃ res : DividerResult α, DividerRunSpec M v 0 i res := by
  classical
  obtain ⟨B, hB, hBeq⟩ := exists_mms_partition hM 3 (v i)
  set Mi := realloc hM (v i) B
  have hMi_alloc := realloc_isAllocationOn hM (v i) hB
  have hMi_efx := realloc_isEFXSatisfied hM (hv i) (hnn i) hB
  have hMi_mms : (1 - (0 : ℝ)) * mmsVal M 3 (v i) ≤ GameTheory.bundleMin Mi (v i) := by
    rw [sub_zero, one_mul, hBeq]; exact realloc_bundleMin_ge hM (hv i) (hnn i) hB
  let oracle2 : Fin 3 → Set α → Set α × Set α := fun l S ↦
    if h : S.Finite then
      let Q := (exists_mms_partition h 2 (v l)).choose
      (Q 0, Q 1)
    else (S, ∅)
  refine ⟨alg1DividerRun hM v i Mi (fun s ↦ hMi_alloc.subset s) oracle2,
    alg1DividerRun_spec hM hv hnn le_rfl (by norm_num) i hMi_alloc hMi_efx hMi_mms ?_⟩
  intro _ sA l _ sX _
  have hfin : (Mi sA ∪ Mi sX).Finite :=
    hM.subset (Set.union_subset (hMi_alloc.subset _) (hMi_alloc.subset _))
  dsimp only [oracle2]
  rw [dite_eq_left_of_eq_true (eq_true hfin)]
  obtain ⟨hQ, hQm⟩ := (exists_mms_partition hfin 2 (v l)).choose_spec
  have hp : pairAlloc ((exists_mms_partition hfin 2 (v l)).choose 0)
      ((exists_mms_partition hfin 2 (v l)).choose 1) =
      (exists_mms_partition hfin 2 (v l)).choose := by funext s; fin_cases s <;> simp
  refine ⟨by rwa [hp], ?_⟩
  rw [sub_zero, one_mul]
  exact hQm.le.trans
    (le_min (GameTheory.bundleMin_le _ (v l) 0) (GameTheory.bundleMin_le _ (v l) 1))

/-- Theorem 1.1 (`thm:three-agents-main`) and Lemma F.1:
For `n = 3` agents with additive nonnegative valuations over finite `M`, there exists a uniform
randomized allocation `μ` supported on 6 allocations that is ex-ante proportional and ex-post
`ThreeAgentExPostSpec` (hence `IMMX`, `EEFX`, `9/10`-MMS, and `RMMS`). -/
theorem theorem_three_agents_main {M : Set α} (hM : M.Finite)
    {v : Fin 3 → Set α → ℝ} (hv : ∀ i, GameTheory.IsAdditiveOn M (v i))
    (hnn : ∀ i, GameTheory.IsNonnegOn M (v i)) :
    ∃ μ : RandomizedAllocation M 3,
      μ.supportSize = 6 ∧ IsExAnteProp μ v ∧
      (∀ t, ThreeAgentExPostSpec M v 0 (μ.alloc t)) ∧
      (∀ t, IsIMMX M 3 v (μ.alloc t)) ∧
      (∀ t i, IsEEFXSatisfied M (v i) (Fin 3) i (μ.alloc t i)) ∧
      (∀ t, IsAlphaMMS M v (μ.alloc t) (9 / 10)) ∧
      (∀ t, IsRMMS M v (μ.alloc t)) := by
  choose res hres using lemma_three_agent_main hM hv hnn
  obtain ⟨hsup, hprop, hspec, himmx, _, heefx, h910, hrmms⟩ :=
    assembleSixLottery_spec hM hv hnn le_rfl (by norm_num) hres
  refine ⟨_, hsup, ?_, hspec, ?_, heefx, ?_, ?_⟩
  · rw [isExAnteProp_iff]; intro i; simpa using (isExAnteAlphaProp_iff.mp hprop) i
  · intro t; rw [isIMMX_iff]; intro i; simpa using (isAlphaIMMX_iff.mp (himmx t)) i
  · intro t; rw [isAlphaMMS_iff]; intro i; simpa using h910 t i
  · intro t; rw [isRMMS_iff]; intro i; simpa using hrmms t i

end AssemblyAndExistence

/-! ### Lemma 3.1 (`alg1FromOracles`), Theorem 3.1 (Verification), and Theorem 3.2 (FPTAS) -/

section ExplicitOracleAndFPTAS

/-- Exact 2-way MMS oracle query list needed by Algorithm 1 for divider `i` given `Mi`:
empty (`0` queries) in Case 1, and the `4` pair-union queries `(l, Mi sA ∪ Mi sX)` in Case 2. -/
noncomputable def alg1DividerQueries2 (v : Fin 3 → Set α → ℝ) (i : Fin 3)
    (Mi : Fin 3 → Set α) : List (Fin 3 × Set α) :=
  open scoped Classical in
  if alg1DividerCase1 v i Mi then []
  else
    let sA := topSlot (v (other1 i)) Mi
    [(other1 i, Mi sA ∪ Mi (other1 sA)), (other1 i, Mi sA ∪ Mi (other2 sA)),
     (other2 i, Mi sA ∪ Mi (other1 sA)), (other2 i, Mi sA ∪ Mi (other2 sA))]

/-- Combined Stage 2 list of 2-way MMS oracle queries across all 3 dividers given `P3`. -/
noncomputable def alg1Stage2Queries {M : Set α} (hM : M.Finite) (v : Fin 3 → Set α → ℝ)
    (P3 : Fin 3 → Fin 3 → Set α) : List (Fin 3 × Set α) :=
  alg1DividerQueries2 v 0 (realloc hM (v 0) (P3 0)) ++
  alg1DividerQueries2 v 1 (realloc hM (v 1) (P3 1)) ++
  alg1DividerQueries2 v 2 (realloc hM (v 2) (P3 2))

/-- Each divider issues at most `4` two-way MMS oracle queries (`0` in Case 1, `4` in Case 2). -/
lemma alg1DividerQueries2_length_le (v : Fin 3 → Set α → ℝ) (i : Fin 3) (Mi : Fin 3 → Set α) :
    (alg1DividerQueries2 v i Mi).length ≤ 4 := by
  unfold alg1DividerQueries2; split_ifs <;> simp

/-- Stage 2 makes at most `12` two-way MMS oracle queries (`3 + 12 = 15` total with `P3`). -/
lemma alg1Stage2Queries_length_le {M : Set α} (hM : M.Finite) (v : Fin 3 → Set α → ℝ)
    (P3 : Fin 3 → Fin 3 → Set α) : (alg1Stage2Queries hM v P3).length ≤ 12 := by
  simp only [alg1Stage2Queries, List.length_append]
  have h0 := alg1DividerQueries2_length_le v 0 (realloc hM (v 0) (P3 0))
  have h1 := alg1DividerQueries2_length_le v 1 (realloc hM (v 1) (P3 1))
  have h2 := alg1DividerQueries2_length_le v 2 (realloc hM (v 2) (P3 2))
  omega

/-- Per-divider results of Algorithm 1 driven SOLELY by `(P3, ans2)` (zero internal exact-MMS
existence calls). -/
noncomputable def alg1FromOraclesRuns {M : Set α} (hM : M.Finite) (v : Fin 3 → Set α → ℝ)
    (P3 : Fin 3 → Fin 3 → Set α) (hP3_alloc : ∀ i, GameTheory.IsAllocationOn M (P3 i))
    (ans2 : ∀ q ∈ alg1Stage2Queries hM v P3,
      {Q : Set α × Set α // GameTheory.IsAllocationOn q.2 (pairAlloc Q.1 Q.2) ∧
        mmsVal q.2 2 (v q.1) ≤ min (v q.1 Q.1) (v q.1 Q.2)}) :
    Fin 3 → DividerResult α := fun i ↦
  open scoped Classical in
  let Mi := realloc hM (v i) (P3 i)
  let hMi_sub : ∀ s, Mi s ⊆ M := fun s ↦ (realloc_isAllocationOn hM (v i) (hP3_alloc i)).subset s
  let oracle2 : Fin 3 → Set α → Set α × Set α := fun l S ↦
    if h : (l, S) ∈ alg1Stage2Queries hM v P3 then (ans2 (l, S) h).val else (S, ∅)
  alg1DividerRun hM v i Mi hMi_sub oracle2

private lemma alg1FromOraclesRuns_spec {M : Set α} (hM : M.Finite)
    {v : Fin 3 → Set α → ℝ} (hv : ∀ i, GameTheory.IsAdditiveOn M (v i))
    (hnn : ∀ i, GameTheory.IsNonnegOn M (v i))
    (P3 : Fin 3 → Fin 3 → Set α)
    (hP3_alloc : ∀ i, GameTheory.IsAllocationOn M (P3 i))
    (hP3_mms : ∀ i, mmsVal M 3 (v i) ≤ GameTheory.bundleMin (P3 i) (v i))
    (ans2 : ∀ q ∈ alg1Stage2Queries hM v P3,
      {Q : Set α × Set α // GameTheory.IsAllocationOn q.2 (pairAlloc Q.1 Q.2) ∧
        mmsVal q.2 2 (v q.1) ≤ min (v q.1 Q.1) (v q.1 Q.2)}) (i : Fin 3) :
    DividerRunSpec M v 0 i (alg1FromOraclesRuns hM v P3 hP3_alloc ans2 i) := by
  classical
  dsimp only [alg1FromOraclesRuns]
  refine alg1DividerRun_spec hM hv hnn le_rfl (by norm_num) i
    (realloc_isAllocationOn hM (v i) (hP3_alloc i))
    (realloc_isEFXSatisfied hM (hv i) (hnn i) (hP3_alloc i))
    (by simp only [sub_zero, one_mul]
        exact (hP3_mms i).trans (realloc_bundleMin_ge hM (hv i) (hnn i) (hP3_alloc i))) ?_
  intro hnot1 sA l hl sX hsX
  have hmem_i : (l, realloc hM (v i) (P3 i) sA ∪ realloc hM (v i) (P3 i) sX) ∈
      alg1DividerQueries2 v i (realloc hM (v i) (P3 i)) := by
    unfold alg1DividerQueries2; simp only [hnot1, ↓reduceIte]
    simp only [Finset.mem_insert, Finset.mem_singleton] at hl hsX
    rcases hl with rfl | rfl <;> rcases hsX with rfl | rfl <;> simp [sA]
  have hmem : (l, realloc hM (v i) (P3 i) sA ∪ realloc hM (v i) (P3 i) sX) ∈
      alg1Stage2Queries hM v P3 := by
    simp only [alg1Stage2Queries, List.mem_append]
    fin_cases i; exacts [Or.inl (Or.inl hmem_i), Or.inl (Or.inr hmem_i), Or.inr hmem_i]
  dsimp only
  simp only [hmem, ↓reduceDIte]
  obtain ⟨hQa, hQm⟩ := (ans2 _ hmem).prop
  exact ⟨hQa, by simpa using hQm⟩

/-- Explicit 6-allocation lottery built solely from `(P3, ans2)` (Lemma 3.1). -/
noncomputable def alg1FromOracles {M : Set α} (hM : M.Finite)
    {v : Fin 3 → Set α → ℝ} (hv : ∀ i, GameTheory.IsAdditiveOn M (v i))
    (hnn : ∀ i, GameTheory.IsNonnegOn M (v i))
    (P3 : Fin 3 → Fin 3 → Set α)
    (hP3_alloc : ∀ i, GameTheory.IsAllocationOn M (P3 i))
    (hP3_mms : ∀ i, mmsVal M 3 (v i) ≤ GameTheory.bundleMin (P3 i) (v i))
    (ans2 : ∀ q ∈ alg1Stage2Queries hM v P3,
      {Q : Set α × Set α // GameTheory.IsAllocationOn q.2 (pairAlloc Q.1 Q.2) ∧
        mmsVal q.2 2 (v q.1) ≤ min (v q.1 Q.1) (v q.1 Q.2)}) :
    RandomizedAllocation M 3 :=
  assembleSixLottery (alg1FromOraclesRuns hM v P3 hP3_alloc ans2) fun i ↦
    let h := alg1FromOraclesRuns_spec hM hv hnn P3 hP3_alloc hP3_mms ans2 i
    ⟨h.allocX, h.allocY⟩

/-- Explicit 6 × 3 matrix of EEFX certificates accompanying `alg1FromOracles`. -/
noncomputable def alg1FromOraclesCerts {M : Set α} (hM : M.Finite)
    {v : Fin 3 → Set α → ℝ} (hv : ∀ i, GameTheory.IsAdditiveOn M (v i))
    (hnn : ∀ i, GameTheory.IsNonnegOn M (v i))
    (P3 : Fin 3 → Fin 3 → Set α)
    (hP3_alloc : ∀ i, GameTheory.IsAllocationOn M (P3 i))
    (hP3_mms : ∀ i, mmsVal M 3 (v i) ≤ GameTheory.bundleMin (P3 i) (v i))
    (ans2 : ∀ q ∈ alg1Stage2Queries hM v P3,
      {Q : Set α × Set α // GameTheory.IsAllocationOn q.2 (pairAlloc Q.1 Q.2) ∧
        mmsVal q.2 2 (v q.1) ≤ min (v q.1 Q.1) (v q.1 Q.2)}) :
    Fin (alg1FromOracles hM hv hnn P3 hP3_alloc hP3_mms ans2).supportSize →
      Fin 3 → Fin 3 → Set α :=
  assembleSixCerts (alg1FromOraclesRuns hM v P3 hP3_alloc ans2) fun i ↦
    let h := alg1FromOraclesRuns_spec hM hv hnn P3 hP3_alloc hP3_mms ans2 i
    ⟨h.allocX, h.allocY⟩

/-- Lemma 3.1 (`lem:poly-time-3`):
The explicit oracle-driven lottery `alg1FromOracles` built solely from `P3` and `ans2` uses at
most `15` MMS oracle calls (`3` three-way + `≤ 12` two-way) and achieves all Theorem 1.1
guarantees (ex-ante PROP, support 6, ex-post `ThreeAgentExPostSpec`, `IMMX`, explicit EEFX
certificates, `9/10`-MMS, and `RMMS`). -/
theorem lemma_poly_time_3 {M : Set α} (hM : M.Finite)
    {v : Fin 3 → Set α → ℝ} (hv : ∀ i, GameTheory.IsAdditiveOn M (v i))
    (hnn : ∀ i, GameTheory.IsNonnegOn M (v i))
    (P3 : Fin 3 → Fin 3 → Set α)
    (hP3_alloc : ∀ i, GameTheory.IsAllocationOn M (P3 i))
    (hP3_mms : ∀ i, mmsVal M 3 (v i) ≤ GameTheory.bundleMin (P3 i) (v i))
    (ans2 : ∀ q ∈ alg1Stage2Queries hM v P3,
      {Q : Set α × Set α // GameTheory.IsAllocationOn q.2 (pairAlloc Q.1 Q.2) ∧
        mmsVal q.2 2 (v q.1) ≤ min (v q.1 Q.1) (v q.1 Q.2)}) :
    let μ := alg1FromOracles hM hv hnn P3 hP3_alloc hP3_mms ans2
    let certs := alg1FromOraclesCerts hM hv hnn P3 hP3_alloc hP3_mms ans2
    3 + (alg1Stage2Queries hM v P3).length ≤ 15 ∧
      μ.supportSize = 6 ∧ IsExAnteProp μ v ∧
      (∀ t, ThreeAgentExPostSpec M v 0 (μ.alloc t)) ∧
      (∀ t, IsIMMX M 3 v (μ.alloc t)) ∧
      (∀ t i, IsEEFXCertificate M (v i) (μ.alloc t i) (certs t i) i) ∧
      (∀ t i, IsEEFXSatisfied M (v i) (Fin 3) i (μ.alloc t i)) ∧
      (∀ t, IsAlphaMMS M v (μ.alloc t) (9 / 10)) ∧
      (∀ t, IsRMMS M v (μ.alloc t)) := by
  intro μ certs
  dsimp only [μ, certs, alg1FromOracles, alg1FromOraclesCerts]
  obtain ⟨hsup, hprop, hspec, himmx, hcerts, heefx, h910, hrmms⟩ :=
    assembleSixLottery_spec hM hv hnn le_rfl (by norm_num)
      (alg1FromOraclesRuns_spec hM hv hnn P3 hP3_alloc hP3_mms ans2)
  refine ⟨by have := alg1Stage2Queries_length_le hM v P3; omega, hsup, ?_, hspec, ?_, hcerts, heefx,
    ?_, ?_⟩
  · rw [isExAnteProp_iff]; intro i; simpa using (isExAnteAlphaProp_iff.mp hprop) i
  · intro t; rw [isIMMX_iff]; intro i; simpa using (isAlphaIMMX_iff.mp (himmx t)) i
  · intro t; rw [isAlphaMMS_iff]; intro i; simpa using h910 t i
  · intro t; rw [isRMMS_iff]; intro i; simpa using hrmms t i

/-- Agent `i`'s FPTAS estimate `mHat i` of `MMS(v i, 3)` computed directly from `fptasMMS3`. -/
noncomputable def fptasApproxMMS {M : Set α} (hM : M.Finite) (v : Set α → ℝ) (ε : ℝ) : ℝ :=
  GameTheory.bundleMin (fptasMMS3 hM v ε) v

/-- Theorem 3.1 (`lem:verification`):
Given the explicit 6-allocation distribution `μ := alg1FromOracles ...` and its explicit EEFX
certificate matrix `certs := alg1FromOraclesCerts ...`, each agent `i` computes the explicit
FPTAS estimate `mHat i := fptasApproxMMS hM (v i) ε` (with DP table size
`≤ (⌈9|M|/ε⌉ + 2)²`), and verifies in polynomial time:
1. ex-ante proportionality over the 6 supporting allocations,
2. explicit EEFX certification `IsEEFXCertificate M (v i) (μ.alloc t i) (certs t i) i`, and
3. ex-post `(1 - ε) * mHat i` or (`EFX` and `(9 / 10 - ε) * mHat i`), with
   `(1 - ε) * MMS_i ≤ mHat i ≤ MMS_i`. -/
theorem theorem_verification {M : Set α} (hM : M.Finite)
    {v : Fin 3 → Set α → ℝ} (hv : ∀ i, GameTheory.IsAdditiveOn M (v i))
    (hnn : ∀ i, GameTheory.IsNonnegOn M (v i))
    (P3 : Fin 3 → Fin 3 → Set α)
    (hP3_alloc : ∀ i, GameTheory.IsAllocationOn M (P3 i))
    (hP3_mms : ∀ i, mmsVal M 3 (v i) ≤ GameTheory.bundleMin (P3 i) (v i))
    (ans2 : ∀ q ∈ alg1Stage2Queries hM v P3,
      {Q : Set α × Set α // GameTheory.IsAllocationOn q.2 (pairAlloc Q.1 Q.2) ∧
        mmsVal q.2 2 (v q.1) ≤ min (v q.1 Q.1) (v q.1 Q.2)})
    {ε : ℝ} (hε : 0 < ε) :
    let μ := alg1FromOracles hM hv hnn P3 hP3_alloc hP3_mms ans2
    let certs := alg1FromOraclesCerts hM hv hnn P3 hP3_alloc hP3_mms ans2
    let mHat : Fin 3 → ℝ := fun i ↦ fptasApproxMMS hM (v i) ε
    μ.supportSize = 6 ∧
      IsExAnteProp μ v ∧
      (∀ i, (1 - ε) * mmsVal M 3 (v i) ≤ mHat i ∧ mHat i ≤ mmsVal M 3 (v i)) ∧
      (∀ t i, IsEEFXCertificate M (v i) (μ.alloc t i) (certs t i) i) ∧
      (∀ t i, (1 - ε) * mHat i ≤ v i (μ.alloc t i) ∨
        (IsEFXSatisfied (v i) (μ.alloc t) i ∧ (9 / 10 - ε) * mHat i ≤ v i (μ.alloc t i))) ∧
      (∀ i, (fptasMMS3Table hM (v i) ε).length ≤
        (Nat.ceil (9 * (hM.toFinset.card : ℝ) / ε) + 2) ^ 2) := by
  intro μ certs mHat
  obtain ⟨_, hsup, hprop, _, himmx, hcerts, _, h910, _⟩ :=
    lemma_poly_time_3 hM hv hnn P3 hP3_alloc hP3_mms ans2
  have hhat : ∀ i, 0 ≤ fptasApproxMMS hM (v i) ε ∧
      (1 - ε) * mmsVal M 3 (v i) ≤ fptasApproxMMS hM (v i) ε ∧
      fptasApproxMMS hM (v i) ε ≤ mmsVal M 3 (v i) ∧
      (fptasMMS3Table hM (v i) ε).length ≤
        (Nat.ceil (9 * (hM.toFinset.card : ℝ) / ε) + 2) ^ 2 := fun i ↦ by
    obtain ⟨hA, hbm, htab⟩ := fptasMMS3_spec hM (hv i) (hnn i) hε
    exact ⟨GameTheory.le_bundleMin_iff.mpr fun j ↦
        (hv i).nonneg_of_isNonnegOn (hnn i) (hA.subset j) (hA.finite hM j),
      GameTheory.le_bundleMin_iff.mpr hbm, bundleMin_le_mmsVal hM hA, htab⟩
  refine ⟨hsup, hprop, fun i ↦ ⟨(hhat i).2.1, (hhat i).2.2.1⟩, hcerts, fun t i ↦ ?_,
    fun i ↦ (hhat i).2.2.2⟩
  obtain ⟨hnn_m, _, hm_le, _⟩ := hhat i
  rcases (isIMMX_iff.mp (himmx t)) i with hmms | hefx
  · left; nlinarith
  · right; have h9 := (isAlphaMMS_iff.mp (h910 t)) i; exact ⟨hefx, by nlinarith⟩

/-- Stage 1 3-way FPTAS partitions for `alg1FPTASLottery` at `δ = min ε (1 / 10)`. -/
noncomputable def alg1FPTASP3 {M : Set α} (hM : M.Finite) (v : Fin 3 → Set α → ℝ) (ε : ℝ) :
    Fin 3 → Fin 3 → Set α :=
  fun i ↦ fptasMMS3 hM (v i) (min ε (1 / 10 : ℝ))

lemma alg1FPTASP3_apply {M : Set α} (hM : M.Finite) (v : Fin 3 → Set α → ℝ) (ε : ℝ) (i : Fin 3) :
    alg1FPTASP3 hM v ε i = fptasMMS3 hM (v i) (min ε (1 / 10 : ℝ)) := by
  rfl

/-- Stage 2 2-way FPTAS oracle for `alg1FPTASLottery` at `δ = min ε (1 / 10)`. -/
noncomputable def alg1FPTASOracle2 {M : Set α} (hM : M.Finite) (v : Fin 3 → Set α → ℝ) (ε : ℝ) :
    Fin 3 → Set α → Set α × Set α := fun l S ↦
  let Q := fptasMMS2 (hM.subset (Set.inter_subset_left : M ∩ S ⊆ M)) (v l) (min ε (1 / 10 : ℝ))
  (Q 0, Q 1)

lemma alg1FPTASOracle2_apply {M : Set α} (hM : M.Finite) (v : Fin 3 → Set α → ℝ) (ε : ℝ)
    (l : Fin 3) (S : Set α) :
    alg1FPTASOracle2 hM v ε l S =
      (fptasMMS2 (hM.subset (Set.inter_subset_left : M ∩ S ⊆ M)) (v l) (min ε (1 / 10 : ℝ)) 0,
       fptasMMS2 (hM.subset (Set.inter_subset_left : M ∩ S ⊆ M)) (v l) (min ε (1 / 10 : ℝ)) 1) := by
  rfl

/-- Per-divider results of FPTAS-instantiated Algorithm 1. -/
noncomputable def alg1FPTASRuns {M : Set α} (hM : M.Finite)
    {v : Fin 3 → Set α → ℝ} (hv : ∀ i, GameTheory.IsAdditiveOn M (v i))
    (hnn : ∀ i, GameTheory.IsNonnegOn M (v i)) {ε : ℝ} (hε : 0 < ε) :
    Fin 3 → DividerResult α := fun i ↦
  let hδ : 0 < min ε (1 / 10 : ℝ) := lt_min hε (by norm_num)
  let hA := (fptasMMS3_spec hM (hv i) (hnn i) hδ).1
  let Mi := realloc hM (v i) (alg1FPTASP3 hM v ε i)
  alg1DividerRun hM v i Mi (fun s ↦ (realloc_isAllocationOn hM (v i) hA).subset s)
    (alg1FPTASOracle2 hM v ε)

private lemma alg1FPTASRuns_spec {M : Set α} (hM : M.Finite)
    {v : Fin 3 → Set α → ℝ} (hv : ∀ i, GameTheory.IsAdditiveOn M (v i))
    (hnn : ∀ i, GameTheory.IsNonnegOn M (v i)) {ε : ℝ} (hε : 0 < ε) (i : Fin 3) :
    DividerRunSpec M v (min ε (1 / 10 : ℝ)) i (alg1FPTASRuns hM hv hnn hε i) := by
  set δ := min ε (1 / 10 : ℝ)
  have hδ : 0 < δ := lt_min hε (by norm_num)
  obtain ⟨hA, hbm, _⟩ := fptasMMS3_spec hM (hv i) (hnn i) hδ
  have hMi_alloc := realloc_isAllocationOn hM (v i) hA
  dsimp only [alg1FPTASRuns]
  refine alg1DividerRun_spec hM hv hnn (le_of_lt hδ) ((min_le_right _ _).trans (by norm_num)) i
    hMi_alloc (realloc_isEFXSatisfied hM (hv i) (hnn i) hA)
    ((GameTheory.le_bundleMin_iff.mpr hbm).trans (realloc_bundleMin_ge hM (hv i) (hnn i) hA)) ?_
  intro _ sA l _ sX _
  set S := realloc hM (v i) (fptasMMS3 hM (v i) δ) sA ∪
    realloc hM (v i) (fptasMMS3 hM (v i) δ) sX
  have hSM : S ⊆ M := Set.union_subset (hMi_alloc.subset _) (hMi_alloc.subset _)
  have hEq : M ∩ S = S := Set.inter_eq_right.mpr hSM
  obtain ⟨hQ, hQbm, _⟩ := fptasMMS2_spec (hM.subset (Set.inter_subset_left : M ∩ S ⊆ M))
    ((hv l).mono Set.inter_subset_left)
    (GameTheory.isNonnegOn_iff.mpr fun g hg ↦ GameTheory.isNonnegOn_iff.mp (hnn l) g hg.1) hδ
  have hp : pairAlloc (alg1FPTASOracle2 hM v ε l S).1 (alg1FPTASOracle2 hM v ε l S).2 =
      fptasMMS2 (hM.subset (Set.inter_subset_left : M ∩ S ⊆ M)) (v l) δ := by
    funext s; fin_cases s <;> simp [alg1FPTASOracle2, δ]
  dsimp only [alg1FPTASP3]
  refine ⟨?_, ?_⟩
  · rw [hp]; convert hQ using 1; exact hEq.symm
  · have hEq_mms : mmsVal S 2 (v l) = mmsVal (M ∩ S) 2 (v l) := by rw [hEq]
    rw [hEq_mms]; exact le_min (hQbm 0) (hQbm 1)

/-- Explicit polynomial-time FPTAS 6-allocation lottery for Theorem 3.2 (`thm:bobw-poly-approx`). -/
noncomputable def alg1FPTASLottery {M : Set α} (hM : M.Finite)
    {v : Fin 3 → Set α → ℝ} (hv : ∀ i, GameTheory.IsAdditiveOn M (v i))
    (hnn : ∀ i, GameTheory.IsNonnegOn M (v i)) {ε : ℝ} (hε : 0 < ε) :
    RandomizedAllocation M 3 :=
  assembleSixLottery (alg1FPTASRuns hM hv hnn hε) fun i ↦
    let h := alg1FPTASRuns_spec hM hv hnn hε i
    ⟨h.allocX, h.allocY⟩

/-- Explicit EEFX certificate matrix accompanying `alg1FPTASLottery`. -/
noncomputable def alg1FPTASCerts {M : Set α} (hM : M.Finite)
    {v : Fin 3 → Set α → ℝ} (hv : ∀ i, GameTheory.IsAdditiveOn M (v i))
    (hnn : ∀ i, GameTheory.IsNonnegOn M (v i)) {ε : ℝ} (hε : 0 < ε) :
    Fin (alg1FPTASLottery hM hv hnn hε).supportSize → Fin 3 → Fin 3 → Set α :=
  assembleSixCerts (alg1FPTASRuns hM hv hnn hε) fun i ↦
    let h := alg1FPTASRuns_spec hM hv hnn hε i
    ⟨h.allocX, h.allocY⟩

/-- Theorem 3.2 (`thm:bobw-poly-approx`) and Remark 3.1 (`remark1`):
The explicit FPTAS lottery `alg1FPTASLottery hM hv hnn hε` (with `δ = min ε (1/10)`,
3-way DP tables of size `≤ (⌈9|M|/δ⌉ + 2)²`, `≤ 12` two-way DP calls each of size
`≤ ⌈4|M|/δ⌉ + 2`, and explicit EEFX certificates `alg1FPTASCerts`) achieves:
1. ex-ante `(1 - ε)`-proportionality with support size 6,
2. ex-post `(EFX + PROP, EFX + (9/10 - ε)-MMS, EEFX + (1 - ε)-MMS)`,
3. ex-post `(1 - ε)`-IMMX, EEFX, `(9 / 10 - ε)`-MMS, and `(1 - ε)`-RMMS. -/
theorem theorem_three_agents_fptas_approx {M : Set α} (hM : M.Finite)
    {v : Fin 3 → Set α → ℝ} (hv : ∀ i, GameTheory.IsAdditiveOn M (v i))
    (hnn : ∀ i, GameTheory.IsNonnegOn M (v i)) {ε : ℝ} (hε : 0 < ε) :
    let δ := min ε (1 / 10 : ℝ)
    let μ := alg1FPTASLottery hM hv hnn hε
    let certs := alg1FPTASCerts hM hv hnn hε
    μ.supportSize = 6 ∧
      IsExAnteAlphaProp μ v (1 - ε) ∧
      (∀ t, ∃ c s d : Fin 3, c ≠ s ∧ c ≠ d ∧ s ≠ d ∧
        IsEFXSatisfied (v c) (μ.alloc t) c ∧ propShare M 3 (v c) ≤ v c (μ.alloc t c) ∧
        IsEFXSatisfied (v s) (μ.alloc t) s ∧
          (9 / 10 - ε) * mmsVal M 3 (v s) ≤ v s (μ.alloc t s) ∧
        IsEEFXSatisfied M (v d) (Fin 3) d (μ.alloc t d) ∧
          (1 - ε) * mmsVal M 3 (v d) ≤ v d (μ.alloc t d)) ∧
      (∀ t, IsAlphaIMMX M 3 v (μ.alloc t) (1 - ε)) ∧
      (∀ t i, IsEEFXCertificate M (v i) (μ.alloc t i) (certs t i) i) ∧
      (∀ t, IsAlphaMMS M v (μ.alloc t) (9 / 10 - ε)) ∧
      (∀ t, IsAlphaRMMS M v (μ.alloc t) (1 - ε)) ∧
      (∀ i, (fptasMMS3Table hM (v i) δ).length ≤
        (Nat.ceil (9 * (hM.toFinset.card : ℝ) / δ) + 2) ^ 2) ∧
      (∀ q ∈ alg1Stage2Queries hM v (alg1FPTASP3 hM v ε),
        (fptasMMS2Table (hM.subset (Set.inter_subset_left : M ∩ q.2 ⊆ M)) (v q.1) δ).length ≤
          Nat.ceil (4 * (hM.toFinset.card : ℝ) / δ) + 2) ∧
      3 + (alg1Stage2Queries hM v (alg1FPTASP3 hM v ε)).length ≤ 15 := by
  intro δ μ certs
  dsimp only [μ, certs, alg1FPTASLottery, alg1FPTASCerts]
  have hδ : 0 < δ := lt_min hε (by norm_num)
  have hδ_le_ε : δ ≤ ε := min_le_left _ _
  have hδ_le_10 : δ ≤ 1 / 10 := min_le_right _ _
  obtain ⟨hsup, hprop, hspec, himmx, hcerts, _, h910, hrmms⟩ :=
    assembleSixLottery_spec hM hv hnn (le_of_lt hδ) (hδ_le_10.trans (by norm_num))
      (alg1FPTASRuns_spec hM hv hnn hε)
  have hprop_nn : ∀ i, 0 ≤ propShare M 3 (v i) := fun i ↦ by
    rw [propShare_def]
    exact div_nonneg ((hv i).nonneg_of_isNonnegOn (hnn i) Set.Subset.rfl hM) (by positivity)
  have hmms_nn : ∀ i, 0 ≤ mmsVal M 3 (v i) := fun i ↦ mmsVal_nonneg hM 3 (hv i) (hnn i)
  have hrmms_nn : ∀ i, 0 ≤ rmmsVal M 3 (v i) := fun i ↦ rmmsVal_nonneg hM 3 (hv i) (hnn i)
  refine ⟨hsup, ?_, ?_, ?_, hcerts, ?_, ?_,
    fun i ↦ (fptasMMS3_spec hM (hv i) (hnn i) hδ).2.2, ?_,
    by have := alg1Stage2Queries_length_le hM v (alg1FPTASP3 hM v ε); omega⟩
  · rw [isExAnteAlphaProp_iff]; intro i; nlinarith [(isExAnteAlphaProp_iff.mp hprop) i, hprop_nn i]
  · intro t
    obtain ⟨c, s, d, hcs, hcd, hsd, hefx_c, hpc, hefx_s, hms, _, heefx_d, hmd⟩ :=
      threeAgentExPostSpec_iff.mp (hspec t)
    exact ⟨c, s, d, hcs, hcd, hsd, hefx_c, hpc, hefx_s,
      (le_min (by nlinarith [hmms_nn s]) (by nlinarith [hmms_nn s])).trans hms,
      heefx_d, by nlinarith [hmms_nn d]⟩
  · intro t; rw [isAlphaIMMX_iff]; intro i
    rcases (isAlphaIMMX_iff.mp (himmx t)) i with hm | he
    · exact Or.inl (by nlinarith [hmms_nn i])
    · exact Or.inr he
  · intro t; rw [isAlphaMMS_iff]; intro i; nlinarith [h910 t i, hmms_nn i]
  · intro t; rw [isAlphaRMMS_iff]; intro i; nlinarith [hrmms t i, hrmms_nn i]
  · intro q _
    have hfinq := hM.subset (Set.inter_subset_left : M ∩ q.2 ⊆ M)
    have htab := (fptasMMS2_spec hfinq ((hv q.1).mono Set.inter_subset_left)
      (GameTheory.isNonnegOn_iff.mpr fun g hg ↦
        GameTheory.isNonnegOn_iff.mp (hnn q.1) g hg.1) hδ).2.2
    have hcard : (hfinq.toFinset.card : ℝ) ≤ (hM.toFinset.card : ℝ) := by
      exact_mod_cast Finset.card_le_card fun x hx ↦
        (Set.Finite.mem_toFinset hM).mpr ((Set.Finite.mem_toFinset hfinq).mp hx).1
    have hceil : Nat.ceil (4 * (hfinq.toFinset.card : ℝ) / δ) ≤
        Nat.ceil (4 * (hM.toFinset.card : ℝ) / δ) :=
      Nat.ceil_mono (div_le_div_of_nonneg_right (by linarith) (le_of_lt hδ))
    omega

end ExplicitOracleAndFPTAS

end Papers.arxiv_2602_14668
