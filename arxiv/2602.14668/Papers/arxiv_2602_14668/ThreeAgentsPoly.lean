/-
Copyright (c) 2026 Gefen Frosh. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gefen Frosh
-/
module

public import Papers.arxiv_2602_14668.Defs
public import Papers.arxiv_2602_14668.FPTAS
public import Papers.arxiv_2602_14668.ThreeAgentsCore
public import Papers.arxiv_2602_14668.ThreeAgentsExistence
public import Papers.arxiv_2602_14668.ThreeAgentsPolyStages

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Near-Optimal Polynomial-Time BoBW Fairness for Three Additive Agents

Formalizes Section 5 and Appendix D of arXiv:2602.14668v2 on top of `ThreeAgentsPolyStages.lean`:
- Stage 1 (`polyStage1CrossEval`): cross-evaluation of `(1 - δ)`-MMS 3-partitions computed via
  `fptasMMS3`, choosing `Minit i` maximizing `bundleMin · (v i)` over the 3 agents' partitions.
- Stages 2–3 (`polyStage23Runs`): running `stage23DividerRun` with `Minit` and the 2-way FPTAS
  oracle `alg1FPTASOracle2` (fixing Subcase 2.B errors via `twoAgentBoBWEfxPair`).
- Stages 4–5 (`stage4Run`, `stage5Run`): two deterministic adoption rounds using
  `adoptionConstruct`, proving Lemma D.3 (`lem:two-copy-prop`).
- Theorem 5.1 (`theorem_three_agents_poly_bobw`): proved directly on the explicit 5-stage
  polynomial-time lottery `threeAgentsPolyBoBW`, achieving **exact** ex-ante proportionality,
  support size 6, ex-post `PolyExPostSpec` (hence `(1 - ε)`-IMMX and `(9 / 10 - ε)`-MMS), and
  explicit polynomial DP table size bounds.
-/

public section

open scoped BigOperators

namespace Papers.arxiv_2602_14668

variable {α : Type*}

/-! ## Explicit Stages 4 & 5: Two Deterministic Adoption Rounds -/

section StagesFourAndFive

/-- Output of Stage 4 for agent `k`: allocations `(X, Y)`, updated certificate map `C`, and
whether agent `k` adopted in Stage 4. -/
structure Stage4AgentResult (α : Type*) where
  /-- First allocation for agent `k` after Stage 4. -/
  X : Fin 3 → Set α
  /-- Second allocation for agent `k` after Stage 4. -/
  Y : Fin 3 → Set α
  /-- Updated certificate partition map `C` for Stage 5. -/
  C : Fin 3 → Fin 3 → Set α
  /-- Whether agent `k` adopted a Stage-3 certificate in Stage 4. -/
  adopted : Bool

/-- Named specification of Stage 4 for agent `k`. -/
structure Stage4AgentSpec (M : Set α) (v : Fin 3 → Set α → ℝ) (ε : ℝ) (k : Fin 3)
    (s3 : Fin 3 → Stage3DividerResult α) (res : Stage4AgentResult α) : Prop where
  allocX : GameTheory.IsAllocationOn M res.X
  allocY : GameTheory.IsAllocationOn M res.Y
  specX : PolyExPostSpec M v ε res.X
  specY : PolyExPostSpec M v ε res.Y
  mono : min (v k ((s3 k).X k)) (v k ((s3 k).Y k)) ≤ min (v k (res.X k)) (v k (res.Y k))
  dom3 : ∀ r, r ≠ k →
    GameTheory.bundleMin ((s3 r).C k) (v k) ≤ min (v k (res.X k)) (v k (res.Y k))
  if_false : res.adopted = false → res.X = (s3 k).X ∧ res.Y = (s3 k).Y ∧ res.C = (s3 k).C
  if_true : res.adopted = true →
    (∀ t, res.C t = res.X) ∧ (∀ t, IsAdoptionSafe M v ε res.X t) ∧
    (∀ r, r ≠ k → v r M - GameTheory.bundleMin res.X (v r) ≤ v r (res.X r) + v r (res.Y r)) ∧
    GameTheory.bundleMin res.X (v k) ≤ min (v k (res.X k)) (v k (res.Y k))

/-- Explicit Stage 4 adoption step for agent `k`: compares her current worst-case guarantee
against the best Stage-3 certificate `(s3 r).C k` (`r ≠ k`), adopting via `adoptionConstruct`
if strictly better. -/
noncomputable def stage4AgentRun (v : Fin 3 → Set α → ℝ) (s3 : Fin 3 → Stage3DividerResult α)
    (k : Fin 3) : Stage4AgentResult α :=
  open scoped Classical in
  let r1 := other1 k
  let r2 := other2 k
  let bestR :=
    if GameTheory.bundleMin ((s3 r2).C k) (v k) ≤ GameTheory.bundleMin ((s3 r1).C k) (v k)
    then r1 else r2
  let S := (s3 bestR).C k
  if min (v k ((s3 k).X k)) (v k ((s3 k).Y k)) < GameTheory.bundleMin S (v k) then
    let ad := adoptionConstruct v k S
    ⟨ad.X, ad.Y, fun _ ↦ ad.X, true⟩
  else
    ⟨(s3 k).X, (s3 k).Y, (s3 k).C, false⟩

/-- Output of Stage 5 for agent `k`: final allocations `(X, Y)`, whether `k` adopted in Stage 5,
and the source agent `src` whose Stage-4 partition was adopted. -/
structure Stage5AgentResult (α : Type*) where
  /-- First final allocation for agent `k` after Stage 5. -/
  X : Fin 3 → Set α
  /-- Second final allocation for agent `k` after Stage 5. -/
  Y : Fin 3 → Set α
  /-- Whether agent `k` adopted a Stage-4 certificate in Stage 5. -/
  adopted : Bool
  /-- Source agent whose Stage-4 partition was adopted (when `adopted = true`). -/
  src : Fin 3

/-- Named specification of Stage 5 for agent `k`. -/
structure Stage5AgentSpec (M : Set α) (v : Fin 3 → Set α → ℝ) (ε : ℝ) (k : Fin 3)
    (s4 : Fin 3 → Stage4AgentResult α) (res : Stage5AgentResult α) : Prop where
  allocX : GameTheory.IsAllocationOn M res.X
  allocY : GameTheory.IsAllocationOn M res.Y
  specX : PolyExPostSpec M v ε res.X
  specY : PolyExPostSpec M v ε res.Y
  mono : min (v k ((s4 k).X k)) (v k ((s4 k).Y k)) ≤ min (v k (res.X k)) (v k (res.Y k))
  dom4 : ∀ r, r ≠ k →
    GameTheory.bundleMin ((s4 r).C k) (v k) ≤ min (v k (res.X k)) (v k (res.Y k))
  if_false : res.adopted = false → res.X = (s4 k).X ∧ res.Y = (s4 k).Y
  if_true : res.adopted = true →
    res.src ≠ k ∧ (s4 res.src).adopted = true ∧
    ∀ r, r ≠ k →
      v r M - GameTheory.bundleMin (s4 res.src).X (v r) ≤ v r (res.X r) + v r (res.Y r)

/-- Explicit Stage 5 adoption step for agent `k`. -/
noncomputable def stage5AgentRun (v : Fin 3 → Set α → ℝ) (s4 : Fin 3 → Stage4AgentResult α)
    (k : Fin 3) : Stage5AgentResult α :=
  open scoped Classical in
  let r1 := other1 k
  let r2 := other2 k
  let bestR :=
    if GameTheory.bundleMin ((s4 r2).C k) (v k) ≤ GameTheory.bundleMin ((s4 r1).C k) (v k)
    then r1 else r2
  let S := (s4 bestR).C k
  if min (v k ((s4 k).X k)) (v k ((s4 k).Y k)) < GameTheory.bundleMin S (v k) then
    let ad := adoptionConstruct v k S
    ⟨ad.X, ad.Y, true, bestR⟩
  else
    ⟨(s4 k).X, (s4 k).Y, false, k⟩

private lemma best_other_ge (f : Fin 3 → ℝ) (k : Fin 3) :
    let bestR := if f (other2 k) ≤ f (other1 k) then other1 k else other2 k
    bestR ≠ k ∧ ∀ r, r ≠ k → f r ≤ f bestR := by
  classical
  intro bestR
  obtain ⟨hk1, hk2, _⟩ := other_distinct k
  refine ⟨by dsimp only [bestR]; split_ifs; exacts [hk1.symm, hk2.symm], fun r hr ↦ ?_⟩
  rcases other_cover k r hr with rfl | rfl <;> dsimp only [bestR] <;> split_ifs with h
  exacts [le_rfl, le_of_not_ge h, h, le_rfl]

/-- Specification of Stage 4 (`stage4AgentRun`) for agent `k`. -/
lemma stage4AgentRun_spec {M : Set α} (hM : M.Finite)
    {v : Fin 3 → Set α → ℝ} (hv : ∀ i, GameTheory.IsAdditiveOn M (v i))
    (hnn : ∀ i, GameTheory.IsNonnegOn M (v i)) {ε : ℝ}
    {Minit : Fin 3 → Fin 3 → Set α} {s3 : Fin 3 → Stage3DividerResult α}
    (hStage1 : ∀ i r, GameTheory.bundleMin (Minit r) (v i) ≤ GameTheory.bundleMin (Minit i) (v i))
    (hStage1_mms : ∀ i, (1 - ε) * mmsVal M 3 (v i) ≤ GameTheory.bundleMin (Minit i) (v i))
    (hs3 : ∀ i, Stage3DividerSpec M v ε i (Minit i) (s3 i)) (k : Fin 3) :
    Stage4AgentSpec M v ε k s3 (stage4AgentRun v s3 k) := by
  classical
  dsimp only [stage4AgentRun]
  set bestR := if GameTheory.bundleMin ((s3 (other2 k)).C k) (v k) ≤
      GameTheory.bundleMin ((s3 (other1 k)).C k) (v k) then other1 k else other2 k
  set S := (s3 bestR).C k
  obtain ⟨hbest_ne, hbest_max⟩ := best_other_ge (fun r ↦ GameTheory.bundleMin ((s3 r).C k) (v k)) k
  by_cases hlt : min (v k ((s3 k).X k)) (v k ((s3 k).Y k)) < GameTheory.bundleMin S (v k)
  · simp only [hlt, ↓reduceIte]
    have hcur_ge : GameTheory.bundleMin (Minit bestR) (v k) ≤
        min (v k ((s3 k).X k)) (v k ((s3 k).Y k)) :=
      (hStage1 k bestR).trans (le_min (hs3 k).divX (hs3 k).divY)
    have hS_safe : IsAdoptionSafe M v ε S k :=
      ((hs3 bestR).cert_safe k hbest_ne.symm).elim
        (fun hle ↦ (not_lt_of_ge (hle.trans hcur_ge) hlt).elim) id
    have hS_mms : (1 - ε) * mmsVal M 3 (v k) ≤ GameTheory.bundleMin S (v k) :=
      (hStage1_mms k).trans ((le_min (hs3 k).divX (hs3 k).divY).trans (le_of_lt hlt))
    have had := adoptionConstruct_spec hM hv hnn k hS_safe hS_mms
    have hbm_X : ∀ t, GameTheory.bundleMin (adoptionConstruct v k S).X (v t) =
        GameTheory.bundleMin S (v t) := fun t ↦ by
      rw [had.eqX]; exact bundleMin_comp_equiv _ (v t)
    refine ⟨had.allocX, had.allocY, had.specX, had.specY,
      (le_of_lt hlt).trans (le_min had.selfX had.selfY),
      fun r hr ↦ (hbest_max r hr).trans (le_min had.selfX had.selfY),
      fun h ↦ by simp at h, fun _ ↦ ⟨fun _ ↦ rfl, had.safeX,
        fun r hr ↦ by rw [hbm_X r]; exact had.tot_other r hr,
        by rw [hbm_X k]; exact le_min had.selfX had.selfY⟩⟩
  · simp only [hlt, ↓reduceIte]
    push Not at hlt
    exact ⟨(hs3 k).allocX, (hs3 k).allocY, (hs3 k).specX, (hs3 k).specY, le_rfl,
      fun r hr ↦ (hbest_max r hr).trans hlt, fun _ ↦ ⟨rfl, rfl, rfl⟩, fun h ↦ by simp at h⟩

/-- Specification of Stage 5 (`stage5AgentRun`) for agent `k`. -/
lemma stage5AgentRun_spec {M : Set α} (hM : M.Finite)
    {v : Fin 3 → Set α → ℝ} (hv : ∀ i, GameTheory.IsAdditiveOn M (v i))
    (hnn : ∀ i, GameTheory.IsNonnegOn M (v i)) {ε : ℝ}
    {Minit : Fin 3 → Fin 3 → Set α} {s3 : Fin 3 → Stage3DividerResult α}
    {s4 : Fin 3 → Stage4AgentResult α}
    (hStage1_mms : ∀ i, (1 - ε) * mmsVal M 3 (v i) ≤ GameTheory.bundleMin (Minit i) (v i))
    (hs3 : ∀ i, Stage3DividerSpec M v ε i (Minit i) (s3 i))
    (hs4 : ∀ i, Stage4AgentSpec M v ε i s3 (s4 i)) (k : Fin 3) :
    Stage5AgentSpec M v ε k s4 (stage5AgentRun v s4 k) := by
  classical
  dsimp only [stage5AgentRun]
  set bestR := if GameTheory.bundleMin ((s4 (other2 k)).C k) (v k) ≤
      GameTheory.bundleMin ((s4 (other1 k)).C k) (v k) then other1 k else other2 k
  set S := (s4 bestR).C k
  obtain ⟨hbest_ne, hbest_max⟩ := best_other_ge (fun r ↦ GameTheory.bundleMin ((s4 r).C k) (v k)) k
  by_cases hlt : min (v k ((s4 k).X k)) (v k ((s4 k).Y k)) < GameTheory.bundleMin S (v k)
  · simp only [hlt, ↓reduceIte]
    have had4_best : (s4 bestR).adopted = true := by
      cases h : (s4 bestR).adopted
      · have hCeq := ((hs4 bestR).if_false h).2.2
        have hle := (hs4 k).dom3 bestR hbest_ne
        rw [← hCeq] at hle
        exact (not_lt_of_ge hle hlt).elim
      · rfl
    obtain ⟨hC4_eq, hX4_safe, _, _⟩ := (hs4 bestR).if_true had4_best
    have hS_eq : S = (s4 bestR).X := hC4_eq k
    have hS_safe : IsAdoptionSafe M v ε S k := hS_eq ▸ hX4_safe k
    have hS_mms : (1 - ε) * mmsVal M 3 (v k) ≤ GameTheory.bundleMin S (v k) :=
      (hStage1_mms k).trans ((le_min (hs3 k).divX (hs3 k).divY).trans
        ((hs4 k).mono.trans (le_of_lt hlt)))
    have had := adoptionConstruct_spec hM hv hnn k hS_safe hS_mms
    refine ⟨had.allocX, had.allocY, had.specX, had.specY,
      (le_of_lt hlt).trans (le_min had.selfX had.selfY),
      fun r hr ↦ (hbest_max r hr).trans (le_min had.selfX had.selfY),
      fun h ↦ by simp at h,
      fun _ ↦ ⟨hbest_ne, had4_best, fun r hr ↦ by rw [← hS_eq]; exact had.tot_other r hr⟩⟩
  · simp only [hlt, ↓reduceIte]
    push Not at hlt
    exact ⟨(hs4 k).allocX, (hs4 k).allocY, (hs4 k).specX, (hs4 k).specY, le_rfl,
      fun r hr ↦ (hbest_max r hr).trans hlt, fun _ ↦ ⟨rfl, rfl⟩, fun h ↦ by simp at h⟩

private lemma stage5_pair_prop {M : Set α} {v : Fin 3 → Set α → ℝ} {ε : ℝ}
    {Minit : Fin 3 → Fin 3 → Set α} {s3 : Fin 3 → Stage3DividerResult α}
    {s4 : Fin 3 → Stage4AgentResult α} {s5 : Fin 3 → Stage5AgentResult α}
    (hStage1 : ∀ i r, GameTheory.bundleMin (Minit r) (v i) ≤ GameTheory.bundleMin (Minit i) (v i))
    (hs3 : ∀ i, Stage3DividerSpec M v ε i (Minit i) (s3 i))
    (hs4 : ∀ i, Stage4AgentSpec M v ε i s3 (s4 i))
    (hs5 : ∀ i, Stage5AgentSpec M v ε i s4 (s5 i))
    (k l : Fin 3) (hlk : l ≠ k) :
    v k M - min (v k ((s5 k).X k)) (v k ((s5 k).Y k)) ≤
      v k ((s5 l).X k) + v k ((s5 l).Y k) := by
  set val_k := min (v k ((s5 k).X k)) (v k ((s5 k).Y k))
  have hval4 : min (v k ((s4 k).X k)) (v k ((s4 k).Y k)) ≤ val_k := (hs5 k).mono
  have hval3 : min (v k ((s3 k).X k)) (v k ((s3 k).Y k)) ≤ val_k := (hs4 k).mono.trans hval4
  cases had5l : (s5 l).adopted
  · obtain ⟨hX5l, hY5l⟩ := (hs5 l).if_false had5l
    rw [hX5l, hY5l]
    cases had4l : (s4 l).adopted
    · obtain ⟨hX4l, hY4l, _⟩ := (hs4 l).if_false had4l
      rw [hX4l, hY4l]
      have h1 : GameTheory.bundleMin (Minit l) (v k) ≤ val_k :=
        (hStage1 k l).trans ((le_min (hs3 k).divX (hs3 k).divY).trans hval3)
      have h2 : GameTheory.bundleMin ((s3 l).C k) (v k) ≤ val_k :=
        ((hs4 k).dom3 l hlk).trans hval4
      linarith [(hs3 l).tot_other k hlk.symm, max_le h1 h2]
    · obtain ⟨hC4l, _, htot4l, _⟩ := (hs4 l).if_true had4l
      have hbm : GameTheory.bundleMin (s4 l).X (v k) ≤ val_k := by
        rw [← hC4l k]; exact (hs5 k).dom4 l hlk
      linarith [htot4l k hlk.symm]
  · obtain ⟨_, had4_src, htot5l⟩ := (hs5 l).if_true had5l
    have hbm : GameTheory.bundleMin (s4 (s5 l).src).X (v k) ≤ val_k := by
      by_cases hsk : (s5 l).src = k
      · rw [hsk]; exact (((hs4 k).if_true (hsk ▸ had4_src)).2.2.2).trans hval4
      · rw [← ((hs4 (s5 l).src).if_true had4_src).1 k]; exact (hs5 k).dom4 (s5 l).src hsk
    linarith [htot5l k hlk.symm]

/-- Explicit 6-allocation assembly from Stages 4 & 5 (Observation D.1, Lemma D.2, Lemma D.3). -/
noncomputable def stagesFourFiveLottery {M : Set α} (v : Fin 3 → Set α → ℝ)
    (s3 : Fin 3 → Stage3DividerResult α)
    (halloc5 : ∀ k, GameTheory.IsAllocationOn M (stage5AgentRun v (stage4AgentRun v s3) k).X ∧
      GameTheory.IsAllocationOn M (stage5AgentRun v (stage4AgentRun v s3) k).Y) :
    RandomizedAllocation M 3 :=
  let s5 := stage5AgentRun v (stage4AgentRun v s3)
  uniformLottery (k := 6) ![(s5 0).X, (s5 0).Y, (s5 1).X, (s5 1).Y, (s5 2).X, (s5 2).Y]
    (fun t ↦ by fin_cases t; exacts [(halloc5 0).1, (halloc5 0).2, (halloc5 1).1, (halloc5 1).2,
      (halloc5 2).1, (halloc5 2).2])

/-- Specification of Stages 4 & 5 (`stagesFourFiveLottery`): exact ex-ante proportionality,
support size 6, and `PolyExPostSpec M v ε` on every realization. -/
theorem stagesFourFiveLottery_spec {M : Set α} (hM : M.Finite)
    {v : Fin 3 → Set α → ℝ} (hv : ∀ i, GameTheory.IsAdditiveOn M (v i))
    (hnn : ∀ i, GameTheory.IsNonnegOn M (v i)) {ε : ℝ}
    {Minit : Fin 3 → Fin 3 → Set α} {s3 : Fin 3 → Stage3DividerResult α}
    (hStage1 : ∀ i r, GameTheory.bundleMin (Minit r) (v i) ≤ GameTheory.bundleMin (Minit i) (v i))
    (hStage1_mms : ∀ i, (1 - ε) * mmsVal M 3 (v i) ≤ GameTheory.bundleMin (Minit i) (v i))
    (hs3 : ∀ i, Stage3DividerSpec M v ε i (Minit i) (s3 i)) :
    let hs4 := stage4AgentRun_spec hM hv hnn hStage1 hStage1_mms hs3
    let hs5 := stage5AgentRun_spec hM hv hnn hStage1_mms hs3 hs4
    let μ := stagesFourFiveLottery v s3 fun k ↦ ⟨(hs5 k).allocX, (hs5 k).allocY⟩
    μ.supportSize = 6 ∧ IsExAnteProp μ v ∧ ∀ t, PolyExPostSpec M v ε (μ.alloc t) := by
  intro hs4 hs5 μ
  refine ⟨by simp [μ, stagesFourFiveLottery], ?_, ?_⟩
  · rw [isExAnteProp_iff]; intro k
    rw [propShare_def]
    dsimp only [μ, stagesFourFiveLottery]
    rw [uniformLottery_expectedVal, Fin.sum_univ_six]
    dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    set s5 := stage5AgentRun v (stage4AgentRun v s3)
    have hself : 2 * min (v k ((s5 k).X k)) (v k ((s5 k).Y k)) ≤
        v k ((s5 k).X k) + v k ((s5 k).Y k) := by
      linarith [min_le_left (v k ((s5 k).X k)) (v k ((s5 k).Y k)),
        min_le_right (v k ((s5 k).X k)) (v k ((s5 k).Y k))]
    fin_cases k
    · simp only [Fin.zero_eta] at hself ⊢
      linarith [stage5_pair_prop hStage1 hs3 hs4 hs5 0 1 (by decide),
        stage5_pair_prop hStage1 hs3 hs4 hs5 0 2 (by decide), hself]
    · simp only [Fin.mk_one] at hself ⊢
      linarith [stage5_pair_prop hStage1 hs3 hs4 hs5 1 0 (by decide),
        stage5_pair_prop hStage1 hs3 hs4 hs5 1 2 (by decide), hself]
    · simp only [Fin.reduceFinMk] at hself ⊢
      linarith [stage5_pair_prop hStage1 hs3 hs4 hs5 2 0 (by decide),
        stage5_pair_prop hStage1 hs3 hs4 hs5 2 1 (by decide), hself]
  · dsimp only [μ, stagesFourFiveLottery]; rw [uniformLottery_forall_alloc]; intro t; fin_cases t
    exacts [(hs5 0).specX, (hs5 0).specY, (hs5 1).specX, (hs5 1).specY,
      (hs5 2).specX, (hs5 2).specY]

end StagesFourAndFive

/-! ## Explicit 5-Stage End-to-End Algorithm & Theorem 5.1 (`thm:bobw-poly`) -/

section EndToEndPolyBoBW

/-- Deterministic argmax over `Fin 3` for a real-valued score. -/
noncomputable def argmaxFin3 (f : Fin 3 → ℝ) : Fin 3 :=
  open scoped Classical in
  if f 1 ≤ f 0 ∧ f 2 ≤ f 0 then 0 else if f 2 ≤ f 1 then 1 else 2

private lemma argmaxFin3_ge (f : Fin 3 → ℝ) (s : Fin 3) : f s ≤ f (argmaxFin3 f) := by
  classical
  dsimp only [argmaxFin3]; split_ifs with h0 h1
  · fin_cases s; exacts [le_rfl, h0.1, h0.2]
  · push Not at h0; fin_cases s <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
    · by_cases h10 : f 1 ≤ f 0
      · linarith [h0 h10]
      · linarith
    · exact le_rfl
    · exact h1
  · push Not at h0 h1; fin_cases s <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
    · by_cases h10 : f 1 ≤ f 0
      · linarith [h0 h10]
      · linarith
    · exact le_of_lt h1
    · exact le_rfl

/-- Stage 1 cross-evaluation: computes raw 3-way FPTAS partitions `alg1FPTASP3 hM v ε` and picks,
for each agent `i`, the partition maximizing `bundleMin · (v i)`. -/
noncomputable def polyStage1Partitions {M : Set α} (hM : M.Finite) (v : Fin 3 → Set α → ℝ)
    (ε : ℝ) : Fin 3 → Fin 3 → Set α :=
  let Praw := alg1FPTASP3 hM v ε
  fun i ↦ Praw (argmaxFin3 fun r ↦ GameTheory.bundleMin (Praw r) (v i))

/-- Combined Stage 2 list of 2-way FPTAS queries across all 3 dividers from
`polyStage1Partitions`. -/
noncomputable def polyStage2Queries {M : Set α} (hM : M.Finite) (v : Fin 3 → Set α → ℝ)
    (ε : ℝ) : List (Fin 3 × Set α) :=
  let Minit := polyStage1Partitions hM v ε
  alg1DividerQueries2 v 0 (Minit 0) ++
  alg1DividerQueries2 v 1 (Minit 1) ++
  alg1DividerQueries2 v 2 (Minit 2)

/-- Stage 2–3 runs of Theorem 5.1 driven by `polyStage1Partitions` and `alg1FPTASOracle2`. -/
noncomputable def polyStage23Runs {M : Set α} (hM : M.Finite)
    {v : Fin 3 → Set α → ℝ} (hv : ∀ i, GameTheory.IsAdditiveOn M (v i))
    (hnn : ∀ i, GameTheory.IsNonnegOn M (v i)) {ε : ℝ} (hε : 0 < ε) :
    Fin 3 → Stage3DividerResult α := fun i ↦
  let hδ : 0 < min ε (1 / 10 : ℝ) := lt_min hε (by norm_num)
  let Minit := polyStage1Partitions hM v ε
  let hsub : ∀ s, Minit i s ⊆ M := fun s ↦ by
    dsimp only [Minit, polyStage1Partitions]; rw [alg1FPTASP3_apply]
    exact (fptasMMS3_spec hM (hv _) (hnn _) hδ).1.subset s
  stage23DividerRun hM v i (Minit i) hsub (alg1FPTASOracle2 hM v ε)

private lemma polyStage23Runs_spec {M : Set α} (hM : M.Finite)
    {v : Fin 3 → Set α → ℝ} (hv : ∀ i, GameTheory.IsAdditiveOn M (v i))
    (hnn : ∀ i, GameTheory.IsNonnegOn M (v i)) {ε : ℝ} (hε : 0 < ε) (i : Fin 3) :
    Stage3DividerSpec M v ε i (polyStage1Partitions hM v ε i)
      (polyStage23Runs hM hv hnn hε i) := by
  set δ := min ε (1 / 10 : ℝ)
  have hδ : 0 < δ := lt_min hε (by norm_num)
  have hPraw : ∀ r, GameTheory.IsAllocationOn M (alg1FPTASP3 hM v ε r) ∧
      (1 - δ) * mmsVal M 3 (v r) ≤ GameTheory.bundleMin (alg1FPTASP3 hM v ε r) (v r) := fun r ↦ by
    rw [alg1FPTASP3_apply]
    obtain ⟨hA, hbm, _⟩ := fptasMMS3_spec hM (hv r) (hnn r) hδ
    exact ⟨hA, GameTheory.le_bundleMin_iff.mpr hbm⟩
  have hMi_alloc : GameTheory.IsAllocationOn M (polyStage1Partitions hM v ε i) := (hPraw _).1
  have hMi_mms : (1 - δ) * mmsVal M 3 (v i) ≤
      GameTheory.bundleMin (polyStage1Partitions hM v ε i) (v i) :=
    (hPraw i).2.trans (argmaxFin3_ge (fun r ↦ GameTheory.bundleMin (alg1FPTASP3 hM v ε r) (v i)) i)
  dsimp only [polyStage23Runs]
  refine stage23DividerRun_spec hM hv hnn (le_of_lt hδ)
    ((min_le_right _ _).trans (by norm_num)) (min_le_left _ _) i hMi_alloc hMi_mms ?_
  intro _ sA l _ sX _
  set S := polyStage1Partitions hM v ε i sA ∪ polyStage1Partitions hM v ε i sX
  have hSM : S ⊆ M := Set.union_subset (hMi_alloc.subset _) (hMi_alloc.subset _)
  have hEq : M ∩ S = S := Set.inter_eq_right.mpr hSM
  obtain ⟨hQ, hQbm, _⟩ := fptasMMS2_spec (hM.subset (Set.inter_subset_left : M ∩ S ⊆ M))
    ((hv l).mono Set.inter_subset_left)
    (GameTheory.isNonnegOn_iff.mpr fun g hg ↦ GameTheory.isNonnegOn_iff.mp (hnn l) g hg.1) hδ
  have hp : pairAlloc (alg1FPTASOracle2 hM v ε l S).1 (alg1FPTASOracle2 hM v ε l S).2 =
      fptasMMS2 (hM.subset (Set.inter_subset_left : M ∩ S ⊆ M)) (v l) δ := by
    funext s; rw [alg1FPTASOracle2_apply]; fin_cases s <;> simp [δ]
  dsimp only
  refine ⟨?_, ?_⟩
  · rw [hp]; convert hQ using 1; exact hEq.symm
  · have hEq_mms : mmsVal S 2 (v l) = mmsVal (M ∩ S) 2 (v l) := by rw [hEq]
    rw [hEq_mms, alg1FPTASOracle2_apply]; exact le_min (hQbm 0) (hQbm 1)

private lemma polyStage1_props {M : Set α} (hM : M.Finite)
    {v : Fin 3 → Set α → ℝ} (hv : ∀ i, GameTheory.IsAdditiveOn M (v i))
    (hnn : ∀ i, GameTheory.IsNonnegOn M (v i)) {ε : ℝ} (hε : 0 < ε) :
    (∀ i r, GameTheory.bundleMin (polyStage1Partitions hM v ε r) (v i) ≤
        GameTheory.bundleMin (polyStage1Partitions hM v ε i) (v i)) ∧
      (∀ i, (1 - ε) * mmsVal M 3 (v i) ≤
        GameTheory.bundleMin (polyStage1Partitions hM v ε i) (v i)) := by
  set δ := min ε (1 / 10 : ℝ)
  have hδ : 0 < δ := lt_min hε (by norm_num)
  refine ⟨fun i r ↦ argmaxFin3_ge (fun s ↦ GameTheory.bundleMin (alg1FPTASP3 hM v ε s) (v i)) _,
    fun i ↦ ?_⟩
  obtain ⟨_, hbm, _⟩ := fptasMMS3_spec hM (hv i) (hnn i) hδ
  have h0 : (1 - δ) * mmsVal M 3 (v i) ≤ GameTheory.bundleMin (alg1FPTASP3 hM v ε i) (v i) := by
    rw [alg1FPTASP3_apply]; exact GameTheory.le_bundleMin_iff.mpr hbm
  have h1 : (1 - δ) * mmsVal M 3 (v i) ≤
      GameTheory.bundleMin (polyStage1Partitions hM v ε i) (v i) :=
    h0.trans (argmaxFin3_ge (fun s ↦ GameTheory.bundleMin (alg1FPTASP3 hM v ε s) (v i)) i)
  have hδ_le : δ ≤ ε := min_le_left _ _
  have hmms_nn := mmsVal_nonneg hM 3 (hv i) (hnn i)
  nlinarith

/-- Explicit 5-stage polynomial-time BoBW lottery for three additive agents (Theorem 5.1):
Stage 1 (`polyStage1Partitions`) → Stages 2–3 (`polyStage23Runs`) → Stages 4–5
(`stagesFourFiveLottery`). -/
noncomputable def threeAgentsPolyBoBW {M : Set α} (hM : M.Finite)
    {v : Fin 3 → Set α → ℝ} (hv : ∀ i, GameTheory.IsAdditiveOn M (v i))
    (hnn : ∀ i, GameTheory.IsNonnegOn M (v i)) {ε : ℝ} (hε : 0 < ε) :
    RandomizedAllocation M 3 :=
  let s3 := polyStage23Runs hM hv hnn hε
  let hp1 := polyStage1_props hM hv hnn hε
  let hs3 := polyStage23Runs_spec hM hv hnn hε
  let hs4 := stage4AgentRun_spec hM hv hnn hp1.1 hp1.2 hs3
  let hs5 := stage5AgentRun_spec hM hv hnn hp1.2 hs3 hs4
  stagesFourFiveLottery v s3 fun k ↦ ⟨(hs5 k).allocX, (hs5 k).allocY⟩

/-- Theorem 5.1 (`thm:bobw-poly`, Polynomial-time BoBW for three agents):
For any `ε > 0` and any 3 agents with additive nonnegative valuations over a finite set `M`,
the explicit 5-stage polynomial-time lottery `μ := threeAgentsPolyBoBW hM hv hnn hε`
(with `δ = min ε (1 / 10)`, 3-way DP tables of size `≤ (⌈9|M|/δ⌉ + 2)²`, `≤ 12` two-way DP
calls each of size `≤ ⌈4|M|/δ⌉ + 2`, and Algorithm 4 Stage-3 repair) satisfies:
1. `μ.supportSize = 6` and **exact** ex-ante proportionality (`IsExAnteProp μ v`),
2. every allocation in the support satisfies `PolyExPostSpec M v ε`:
   - one agent is EFX-satisfied and receives `≥ PROP`,
   - one agent receives `≥ (9 / 10 - ε) * MMS` and is EFX-satisfied, OR receives `≥ (1 - ε) * MMS`,
   - one agent receives `≥ (1 - ε) * MMS`,
3. hence every realized allocation is `(1 - ε)`-IMMX and `(9 / 10 - ε)`-MMS. -/
theorem theorem_three_agents_poly_bobw {M : Set α} (hM : M.Finite)
    {v : Fin 3 → Set α → ℝ} (hv : ∀ i, GameTheory.IsAdditiveOn M (v i))
    (hnn : ∀ i, GameTheory.IsNonnegOn M (v i)) {ε : ℝ} (hε : 0 < ε) :
    let δ := min ε (1 / 10 : ℝ)
    let μ := threeAgentsPolyBoBW hM hv hnn hε
    μ.supportSize = 6 ∧
      IsExAnteProp μ v ∧
      (∀ t, PolyExPostSpec M v ε (μ.alloc t)) ∧
      (∀ t, IsAlphaIMMX M 3 v (μ.alloc t) (1 - ε)) ∧
      (∀ t, IsAlphaMMS M v (μ.alloc t) (9 / 10 - ε)) ∧
      (∀ i, (fptasMMS3Table hM (v i) δ).length ≤
        (Nat.ceil (9 * (hM.toFinset.card : ℝ) / δ) + 2) ^ 2) ∧
      (∀ q ∈ polyStage2Queries hM v ε,
        (fptasMMS2Table (hM.subset (Set.inter_subset_left : M ∩ q.2 ⊆ M)) (v q.1) δ).length ≤
          Nat.ceil (4 * (hM.toFinset.card : ℝ) / δ) + 2) ∧
      (polyStage2Queries hM v ε).length ≤ 12 := by
  intro δ μ
  dsimp only [μ, threeAgentsPolyBoBW]
  have hδ : 0 < δ := lt_min hε (by norm_num)
  obtain ⟨hStage1, hStage1_ε⟩ := polyStage1_props hM hv hnn hε
  obtain ⟨hsup, hprop, hspec⟩ := stagesFourFiveLottery_spec hM hv hnn hStage1 hStage1_ε
    (polyStage23Runs_spec hM hv hnn hε)
  have himp := fun t ↦ polyExPostSpec_implies_immx_and_mms hM hv hnn (le_of_lt hε) (hspec t)
  refine ⟨hsup, hprop, hspec, fun t ↦ (himp t).1, fun t ↦ (himp t).2,
    fun i ↦ (fptasMMS3_spec hM (hv i) (hnn i) hδ).2.2, ?_, ?_⟩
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
  · simp only [polyStage2Queries, List.length_append]
    have h0 := alg1DividerQueries2_length_le v 0 (polyStage1Partitions hM v ε 0)
    have h1 := alg1DividerQueries2_length_le v 1 (polyStage1Partitions hM v ε 1)
    have h2 := alg1DividerQueries2_length_le v 2 (polyStage1Partitions hM v ε 2)
    omega

end EndToEndPolyBoBW

end Papers.arxiv_2602_14668
