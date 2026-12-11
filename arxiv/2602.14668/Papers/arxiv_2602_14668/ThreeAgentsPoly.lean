/-
Copyright (c) 2026 Gefen Frosh. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gefen Frosh
-/
module

public import Papers.arxiv_2602_14668.Defs
public import Papers.arxiv_2602_14668.Realloc
public import Papers.arxiv_2602_14668.CoarseAtomic910
public import Papers.arxiv_2602_14668.FPTAS
public import Papers.arxiv_2602_14668.TwoAgents
public import Papers.arxiv_2602_14668.ThreeAgentsExistence

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Near-Optimal Polynomial-Time BoBW Fairness for Three Additive Agents

Formalization of Section 5 and Appendix D of arXiv:2602.14668v2:
- Stage 1: Cross-evaluation of `(1 - ε)`-MMS 3-partitions computed via the 3-agent MMS FPTAS
  (`FPTAS.lean`), choosing `M^t` maximizing `bundleMin` for each agent `t`.
- Stage 2: Running Algorithm 1 (`ThreeAgentsExistence.lean`) initialized with `M^t` (without
  `Realloc`) and `(1 - ε)`-MMS 2-partitions from the 2-agent MMS FPTAS.
- Stage 3: Fixing Subcase 2.B cut-and-choose errors via Algorithm 4 (`twoAgentBoBW_efx_pair` from
  `TwoAgents.lean`), proving Lemma D.1 (`lem:stage-3-guarantees`).
- Stages 4 & 5: Two adoption rounds where agents may adopt better worst-case-guarantee certificates,
  proving Observation D.1 (`obs:adoption-no-new`), Lemma D.2 (`lem:copy-stage-guarantees`), and
  Lemma D.3 (`lem:two-copy-prop`).
- Theorem 5.1 (`thm:bobw-poly`): Unconditional polynomial-time FPTAS achieving **exact** ex-ante
  proportionality, support size 6, ex-post `(9 / 10 - ε)`-MMS, and `(1 - ε)`-IMMX.
-/

public section

open scoped BigOperators

namespace Papers.arxiv_2602_14668

variable {α : Type*}

/-! ## Ex-Post Specification & Adoption-Safety Primitives -/

section PolySpecs

/-- An agent `i` is well-served by slot `s` of a 3-partition `P` in Theorem 5.1 if either she
receives at least `(1 - ε) * MMS_i`, OR she is EFX-satisfied at `s` and receives at least
`(9 / 10 - ε) * MMS_i`. -/
def PolyGoodFor (M : Set α) (v : Set α → ℝ) (ε : ℝ) (P : Fin 3 → Set α) (s : Fin 3) : Prop :=
  (1 - ε) * mmsVal M 3 v ≤ v (P s) ∨
    (IsEFXSatisfied v P s ∧ (9 / 10 - ε) * mmsVal M 3 v ≤ v (P s))

/-- Ex-post per-allocation fairness specification of Theorem 5.1 (`thm:bobw-poly`):
one agent is EFX-satisfied and receives `≥ PROP`, one agent satisfies `PolyGoodFor`, and one
agent receives `≥ (1 - ε) * MMS`. -/
def PolyExPostSpec (M : Set α) (v : Fin 3 → Set α → ℝ) (ε : ℝ) (A : Fin 3 → Set α) : Prop :=
  ∃ c s d : Fin 3, c ≠ s ∧ c ≠ d ∧ s ≠ d ∧
    IsEFXSatisfied (v c) A c ∧ propShare M 3 (v c) ≤ v c (A c) ∧
    PolyGoodFor M (v s) ε A s ∧
    (1 - ε) * mmsVal M 3 (v d) ≤ v d (A d)

lemma polyExPostSpec_implies_immx_and_mms {M : Set α} (hM : M.Finite)
    {v : Fin 3 → Set α → ℝ} (hv : ∀ i, GameTheory.IsAdditiveOn M (v i))
    (hnn : ∀ i, GameTheory.IsNonnegOn M (v i)) {ε : ℝ} (hε : 0 ≤ ε)
    {A : Fin 3 → Set α} (hspec : PolyExPostSpec M v ε A) :
    IsAlphaIMMX M 3 v A (1 - ε) ∧ IsAlphaMMS M v A (9 / 10 - ε) := by
  obtain ⟨c, s, d, hcs, hcd, hsd, hefx_c, hprop_c, hgood_s, hmms_d⟩ := hspec
  have hcover : ∀ i : Fin 3, i = c ∨ i = s ∨ i = d := fin3_cover hcs hcd hsd
  have hmms_nn : ∀ i, 0 ≤ mmsVal M 3 (v i) := fun i ↦ mmsVal_nonneg hM 3 (hv i) (hnn i)
  have hmms_le : ∀ i, mmsVal M 3 (v i) ≤ propShare M 3 (v i) :=
    fun i ↦ mmsVal_le_propShare hM 3 (hv i)
  refine ⟨?_, ?_⟩
  · rw [isAlphaIMMX_iff]; intro i
    rcases hcover i with rfl | rfl | rfl
    · right; exact hefx_c
    · rcases hgood_s with hm | ⟨he, _⟩
      · left; exact hm
      · right; exact he
    · left; exact hmms_d
  · rw [isAlphaMMS_iff]; intro i
    rcases hcover i with rfl | rfl | rfl
    · have := hmms_nn i; have := hmms_le i; nlinarith
    · rcases hgood_s with hm | ⟨_, h9⟩
      · have := hmms_nn i; nlinarith
      · exact h9
    · have := hmms_nn i; nlinarith

/-- `PolyGoodFor` is upward-closed in bundle value within the same 3-partition `P`. -/
private lemma polyGoodFor_of_le {M : Set α} (hM : M.Finite) {v : Set α → ℝ}
    (hv : GameTheory.IsAdditiveOn M v) (hnn : GameTheory.IsNonnegOn M v) {ε : ℝ}
    {P : Fin 3 → Set α} (hP : GameTheory.IsAllocationOn M P) {s1 s2 : Fin 3}
    (hgood : PolyGoodFor M v ε P s1) (hle : v (P s1) ≤ v (P s2)) :
    PolyGoodFor M v ε P s2 := by
  rcases hgood with hm | ⟨hefx, h9⟩
  · exact Or.inl (hm.trans hle)
  · right
    refine ⟨?_, h9.trans hle⟩
    rw [isEFXSatisfied_iff]
    intro k hk
    by_cases hks1 : k = s1
    · subst hks1
      exact efxDominates_of_le hM hv hnn (hP.subset k) hle
    · have hdom := (isEFXSatisfied_iff.mp hefx) k hks1
      rw [efxDominates_iff] at hdom ⊢
      intro g hg
      exact (hdom g hg).trans hle

/-- `PolyGoodFor` is invariant under permuting the 3 bundles of `P`. -/
private lemma polyGoodFor_comp_equiv {M : Set α} {v : Set α → ℝ} {ε : ℝ}
    {P : Fin 3 → Set α} (e : Fin 3 ≃ Fin 3) (s : Fin 3) :
    PolyGoodFor M v ε (P ∘ e) s ↔ PolyGoodFor M v ε P (e s) := by
  unfold PolyGoodFor
  refine or_congr Iff.rfl (and_congr ?_ Iff.rfl)
  simp only [isEFXSatisfied_iff, Function.comp_apply]
  constructor
  · intro h k hk
    have := h (e.symm k) (fun heq ↦ hk (by simpa using congrArg e heq))
    simpa using this
  · intro h k hk
    exact h (e k) (e.injective.ne hk)

/-- A 3-partition `P` of `M` is adoption-safe for adopter `k` if every non-adopter `r ≠ k` has at
least two distinct bundles in `P` satisfying `PolyGoodFor M (v r) ε P`. -/
def IsAdoptionSafe (M : Set α) (v : Fin 3 → Set α → ℝ) (ε : ℝ)
    (P : Fin 3 → Set α) (k : Fin 3) : Prop :=
  GameTheory.IsAllocationOn M P ∧
  ∀ r : Fin 3, r ≠ k → ∃ s1 s2 : Fin 3, s1 ≠ s2 ∧
    PolyGoodFor M (v r) ε P s1 ∧ PolyGoodFor M (v r) ε P s2

/-- Two-partition permutation construction for adoption (Stages 4 & 5) and Lemma D.2
(`lem:copy-stage-guarantees`): given any adoption-safe partition `S` for adopter `k` whose minimum
bundle for `k` is `≥ (1 - ε) * MMS_k`, constructs two permutations `X_k, Y_k` of `S` such that:
1. Both `X_k, Y_k` are allocations of `M` with the same underlying bundles as `S` (hence the same
   `bundleMin` for every agent, establishing Observation D.1 `obs:adoption-no-new`),
2. Both `X_k, Y_k` satisfy `PolyExPostSpec M v ε`,
3. `k` receives `≥ bundleMin S (v k)` in both `X_k` and `Y_k`,
4. Both non-adopters `r ≠ k` receive `v_r(X_k r) + v_r(Y_k r) ≥ v_r(M) - bundleMin S (v r)`,
5. `X_k` and `Y_k` are `IsAdoptionSafe` for ALL agents `t : Fin 3` (covering Stage 5!). -/
theorem adoption_construct_spec {M : Set α} (hM : M.Finite)
    {v : Fin 3 → Set α → ℝ} (hv : ∀ i, GameTheory.IsAdditiveOn M (v i))
    (hnn : ∀ i, GameTheory.IsNonnegOn M (v i)) {ε : ℝ}
    (k : Fin 3) {S : Fin 3 → Set α}
    (hsafe : IsAdoptionSafe M v ε S k)
    (hk_mms : (1 - ε) * mmsVal M 3 (v k) ≤ GameTheory.bundleMin S (v k)) :
    ∃ (Xk Yk : Fin 3 → Set α) (eX eY : Fin 3 ≃ Fin 3),
      Xk = S ∘ eX ∧ Yk = S ∘ eY ∧
      GameTheory.IsAllocationOn M Xk ∧
      GameTheory.IsAllocationOn M Yk ∧
      PolyExPostSpec M v ε Xk ∧
      PolyExPostSpec M v ε Yk ∧
      GameTheory.bundleMin S (v k) ≤ v k (Xk k) ∧
      GameTheory.bundleMin S (v k) ≤ v k (Yk k) ∧
      (∀ r : Fin 3, r ≠ k → v r M - GameTheory.bundleMin S (v r) ≤ v r (Xk r) + v r (Yk r)) ∧
      (∀ t : Fin 3, IsAdoptionSafe M v ε Xk t) ∧
      (∀ t : Fin 3, IsAdoptionSafe M v ε Yk t) := by
  obtain ⟨hS_alloc, hS_good⟩ := hsafe
  let j := other1 k
  let i := other2 k
  obtain ⟨hkj, hki, hji⟩ := other_distinct k
  -- Helper: build one sequential-picking permutation `(first, second, k)` of `S`.
  have hpick : ∀ (a b : Fin 3) (hka : k ≠ a) (hkb : k ≠ b) (hab : a ≠ b),
      ∃ (W : Fin 3 → Set α) (e : Fin 3 ≃ Fin 3),
        W = S ∘ e ∧
        GameTheory.IsAllocationOn M W ∧
        PolyExPostSpec M v ε W ∧
        (∀ s, v a (S s) ≤ v a (W a)) ∧
        (∃ s0 : Fin 3, s0 ≠ e a ∧ s0 ≠ e b ∧ v b (S s0) ≤ v b (W b)) := by
    intro a b hka hkb hab
    -- Agent `a` picks her top bundle `sa` in `S`.
    obtain ⟨sa, _, hsa⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin 3))
      (fun s ↦ v a (S s)) ⟨0, Finset.mem_univ 0⟩
    have hex2 : ∃ s1 s2 : Fin 3, sa ≠ s1 ∧ sa ≠ s2 ∧ s1 ≠ s2 := by
      fin_cases sa
      · exact ⟨1, 2, by decide, by decide, by decide⟩
      · exact ⟨0, 2, by decide, by decide, by decide⟩
      · exact ⟨0, 1, by decide, by decide, by decide⟩
    obtain ⟨s1, s2, hsa1, hsa2, hs12⟩ := hex2
    -- Agent `b` picks the better of `s1, s2`; `k` gets the remaining one.
    let sb : Fin 3 := if v b (S s2) ≤ v b (S s1) then s1 else s2
    let sk : Fin 3 := if v b (S s2) ≤ v b (S s1) then s2 else s1
    have hsb_ge_sk : v b (S sk) ≤ v b (S sb) := by
      dsimp only [sb, sk]; split_ifs with h
      · exact h
      · exact le_of_not_ge h
    have hdis : sa ≠ sb ∧ sa ≠ sk ∧ sb ≠ sk := by
      dsimp only [sb, sk]; split_ifs
      · exact ⟨hsa1, hsa2, hs12⟩
      · exact ⟨hsa2, hsa1, hs12.symm⟩
    obtain ⟨hsab, hsak, hsbk⟩ := hdis
    let e : Fin 3 ≃ Fin 3 := (perm3 hab hka.symm hkb.symm).trans (perm3 hsab hsak hsbk).symm
    let W : Fin 3 → Set α := S ∘ e
    have hW_alloc : GameTheory.IsAllocationOn M W := isAllocationOn_comp_equiv hS_alloc e
    have hea : e a = sa := by simp [e]
    have heb : e b = sb := by simp [e]
    have hek : e k = sk := by simp [e]
    have hWa_top : ∀ s, v a (S s) ≤ v a (W a) := fun s ↦ by
      change v a (S s) ≤ v a (S (e a)); rw [hea]; exact hsa s (Finset.mem_univ s)
    have hWa_efx : IsEFXSatisfied (v a) W a :=
      top_isEFXSatisfied hM (hv a) (hnn a) hW_alloc fun t ↦ hWa_top (e t)
    have hWa_prop : propShare M 3 (v a) ≤ v a (W a) := by
      rw [propShare_def]
      have hsum : v a (S 0) + v a (S 1) + v a (S 2) = v a M := by
        have hs := ((hv a).sum_of_isAllocationOn hS_alloc hM).symm
        simpa [Fin.sum_univ_three, add_assoc] using hs
      linarith [hWa_top 0, hWa_top 1, hWa_top 2]
    -- Show `b` gets `PolyGoodFor M (v b) ε W b` using the 2 good bundles of `b` in `S`.
    obtain ⟨g1, g2, hg12, hgood1, hgood2⟩ := hS_good b hkb.symm
    have hg_avail : ∃ g : Fin 3, (g = sb ∨ g = sk) ∧ PolyGoodFor M (v b) ε S g := by
      have hall : ∀ s : Fin 3, s = sa ∨ s = sb ∨ s = sk := fin3_cover hsab hsak hsbk
      rcases hall g1 with rfl | h1 | h1
      · rcases hall g2 with h2 | h2 | h2
        · exact (hg12 h2.symm).elim
        · exact ⟨g2, Or.inl h2, hgood2⟩
        · exact ⟨g2, Or.inr h2, hgood2⟩
      · exact ⟨g1, Or.inl h1, hgood1⟩
      · exact ⟨g1, Or.inr h1, hgood1⟩
    obtain ⟨g, hg_mem, hg_good⟩ := hg_avail
    have hWb_good_S : PolyGoodFor M (v b) ε S sb := by
      rcases hg_mem with rfl | rfl
      · exact hg_good
      · exact polyGoodFor_of_le hM (hv b) (hnn b) hS_alloc hg_good hsb_ge_sk
    have hWb_good : PolyGoodFor M (v b) ε W b :=
      (polyGoodFor_comp_equiv e b).mpr (by rwa [heb])
    have hWk_mms : (1 - ε) * mmsVal M 3 (v k) ≤ v k (W k) := by
      change _ ≤ v k (S (e k))
      exact hk_mms.trans (GameTheory.bundleMin_le S (v k) (e k))
    have hspec : PolyExPostSpec M v ε W :=
      ⟨a, b, k, hab, hka.symm, hkb.symm, hWa_efx, hWa_prop, hWb_good, hWk_mms⟩
    exact ⟨W, e, rfl, hW_alloc, hspec, hWa_top,
      ⟨sk, by rw [hea]; exact hsak.symm, by rw [heb]; exact hsbk.symm,
        by change v b (S sk) ≤ v b (S (e b)); rw [heb]; exact hsb_ge_sk⟩⟩
  obtain ⟨Xk, eX, hXk_eq, hXk_alloc, hXk_spec, hXj_top, ⟨sx, hsxj, hsxi, hXi_ge⟩⟩ :=
    hpick j i hkj hki hji
  obtain ⟨Yk, eY, hYk_eq, hYk_alloc, hYk_spec, hYi_top, ⟨sy, hsyi, hsyj, hYj_ge⟩⟩ :=
    hpick i j hki hkj hji.symm
  -- Safe for all agents on any permutation `S ∘ e`:
  have hsafe_all : ∀ (e : Fin 3 ≃ Fin 3) (t : Fin 3), IsAdoptionSafe M v ε (S ∘ e) t := by
    intro e t
    refine ⟨isAllocationOn_comp_equiv hS_alloc e, fun r _ ↦ ?_⟩
    by_cases hrk : r = k
    · subst hrk
      refine ⟨0, 1, by decide, ?_, ?_⟩
      · exact Or.inl (hk_mms.trans (GameTheory.bundleMin_le S (v r) (e 0)))
      · exact Or.inl (hk_mms.trans (GameTheory.bundleMin_le S (v r) (e 1)))
    · obtain ⟨s1, s2, hs12, h1, h2⟩ := hS_good r hrk
      refine ⟨e.symm s1, e.symm s2, e.symm.injective.ne hs12, ?_, ?_⟩
      · exact (polyGoodFor_comp_equiv e _).mpr (by simpa using h1)
      · exact (polyGoodFor_comp_equiv e _).mpr (by simpa using h2)
  have htot : ∀ r : Fin 3, r ≠ k →
      v r M - GameTheory.bundleMin S (v r) ≤ v r (Xk r) + v r (Yk r) := by
    intro r hrk
    have hsum_r : ∀ a b c : Fin 3, a ≠ b → a ≠ c → b ≠ c →
        v r (S a) + v r (S b) + v r (S c) = v r M := by
      intro a b c hab hac hbc
      have hs := ((hv r).sum_of_isAllocationOn hS_alloc hM).symm
      rw [← Equiv.sum_comp (perm3 hab hac hbc).symm (fun s ↦ v r (S s)), Fin.sum_univ_three] at hs
      simpa using hs
    have hcover_r : r = j ∨ r = i := other_cover k r hrk
    rcases hcover_r with rfl | rfl
    · -- `r = j`: `v j (Xk j)` is top of `S`, `v j (Yk j) ≥ v j (S sy)` where `sy ∉ {eY i, eY j}`.
      have hne_ij : eY i ≠ eY j := eY.injective.ne hji.symm
      have hsum := hsum_r (eY i) (eY j) sy hne_ij hsyi.symm hsyj.symm
      have htop1 := hXj_top (eY i)
      have htop2 := hXj_top (eY j)
      have hYj_eq : v j (Yk j) = v j (S (eY j)) := by rw [hYk_eq]; rfl
      obtain ⟨smin, hsmin⟩ := GameTheory.exists_eq_bundleMin S (v j)
      rcases fin3_cover hne_ij hsyi.symm hsyj.symm smin with rfl | rfl | rfl <;> linarith
    · -- `r = i`: symmetric!
      have hne_ji : eX j ≠ eX i := eX.injective.ne hji
      have hsum := hsum_r (eX j) (eX i) sx hne_ji hsxj.symm hsxi.symm
      have htop1 := hYi_top (eX j)
      have htop2 := hYi_top (eX i)
      have hXi_eq : v i (Xk i) = v i (S (eX i)) := by rw [hXk_eq]; rfl
      obtain ⟨smin, hsmin⟩ := GameTheory.exists_eq_bundleMin S (v i)
      rcases fin3_cover hne_ji hsxj.symm hsxi.symm smin with rfl | rfl | rfl <;> linarith
  refine ⟨Xk, Yk, eX, eY, hXk_eq, hYk_eq, hXk_alloc, hYk_alloc, hXk_spec, hYk_spec,
    by rw [hXk_eq]; exact GameTheory.bundleMin_le S (v k) (eX k),
    by rw [hYk_eq]; exact GameTheory.bundleMin_le S (v k) (eY k),
    htot, by rw [hXk_eq]; exact hsafe_all eX, by rw [hYk_eq]; exact hsafe_all eY⟩

/-- Observation D.1 (`obs:adoption-no-new`) helper: permuting the slots of a 3-allocation preserves
`bundleMin` for every valuation `v`. -/
lemma bundleMin_comp_equiv {P : Fin 3 → Set α} (e : Fin 3 ≃ Fin 3) (v : Set α → ℝ) :
    GameTheory.bundleMin (P ∘ e) v = GameTheory.bundleMin P v := by
  apply le_antisymm
  · rw [GameTheory.le_bundleMin_iff]; intro s
    have h := GameTheory.bundleMin_le (P ∘ e) v (e.symm s)
    simpa using h
  · rw [GameTheory.le_bundleMin_iff]; intro s
    exact GameTheory.bundleMin_le P v (e s)

end PolySpecs

/-! ## Stages 1–3: Cross-Evaluation, Modified Algorithm 1, and Cut-and-Choose Fix -/

section StagesOneToThree

/-- Lemma D.1 (`lem:stage-3-guarantees`) + Stage 1–3 construction:
Given `(1 - δ)`-MMS 3-partitions `Minit i` (after Stage 1 cross-evaluation, so
`bundleMin (Minit r) (v i) ≤ bundleMin (Minit i) (v i)` for all `i, r`), and `(1 - δ)`-MMS
2-partition oracles, Stages 2 & 3 construct for each divider `i : Fin 3`:
- two 3-allocations `Xi, Yi` satisfying `PolyExPostSpec M v ε`,
- divider lower bound `bundleMin (Minit i) (v i) ≤ min(v i (Xi i), v i (Yi i))`,
- two adoption-safe certificates `Ci t` (for `t ≠ i`) such that for every `t ≠ i`,
  `v t M - max (bundleMin (Minit i) (v t)) (bundleMin (Ci t) (v t)) ≤ v t (Xi t) + v t (Yi t)`. -/
theorem stages_two_three_divider {M : Set α} (hM : M.Finite)
    {v : Fin 3 → Set α → ℝ} (hv : ∀ i, GameTheory.IsAdditiveOn M (v i))
    (hnn : ∀ i, GameTheory.IsNonnegOn M (v i))
    {ε δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) (hδ_ε : δ ≤ ε) (_hδ_10 : δ ≤ 1 / 10)
    (i : Fin 3)
    {Mi : Fin 3 → Set α} (hMi_alloc : GameTheory.IsAllocationOn M Mi)
    (hMi_mms : (1 - δ) * mmsVal M 3 (v i) ≤ GameTheory.bundleMin Mi (v i))
    (h2oracle : ∀ (l : Fin 3) (S : Set α), S ⊆ M →
      ∃ X Y : Set α, GameTheory.IsAllocationOn S (pairAlloc X Y) ∧
        (1 - δ) * mmsVal S 2 (v l) ≤ min (v l X) (v l Y)) :
    ∃ (Xi Yi : Fin 3 → Set α) (Ci : Fin 3 → Fin 3 → Set α),
      GameTheory.IsAllocationOn M Xi ∧
      GameTheory.IsAllocationOn M Yi ∧
      PolyExPostSpec M v ε Xi ∧
      PolyExPostSpec M v ε Yi ∧
      GameTheory.bundleMin Mi (v i) ≤ v i (Xi i) ∧
      GameTheory.bundleMin Mi (v i) ≤ v i (Yi i) ∧
      (∀ t : Fin 3, t ≠ i →
        GameTheory.bundleMin (Ci t) (v t) ≤ GameTheory.bundleMin Mi (v t) ∨
        IsAdoptionSafe M v ε (Ci t) t) ∧
      (∀ t : Fin 3, t ≠ i →
        v t M - max (GameTheory.bundleMin Mi (v t)) (GameTheory.bundleMin (Ci t) (v t)) ≤
          v t (Xi t) + v t (Yi t)) := by
  let j := other1 i
  let k := other2 i
  obtain ⟨hij, hik, hjk⟩ := other_distinct i
  have hcover : ∀ t : Fin 3, t ≠ i → t = j ∨ t = k := other_cover i
  have hmms_nn : ∀ t, 0 ≤ mmsVal M 3 (v t) := fun t ↦ mmsVal_nonneg hM 3 (hv t) (hnn t)
  have hMi_val_eps : ∀ s, (1 - ε) * mmsVal M 3 (v i) ≤ v i (Mi s) := fun s ↦ by
    have h1 := hMi_mms.trans (GameTheory.bundleMin_le Mi (v i) s)
    have := hmms_nn i; nlinarith
  have htop_prop : ∀ (l : Fin 3) (P : Fin 3 → Set α) (s : Fin 3),
      GameTheory.IsAllocationOn M P → (∀ r, v l (P r) ≤ v l (P s)) →
      propShare M 3 (v l) ≤ v l (P s) := by
    intro l P s hP hmax
    rw [propShare_def]
    have hsum : v l (P 0) + v l (P 1) + v l (P 2) = v l M := by
      have hs := ((hv l).sum_of_isAllocationOn hP hM).symm
      simpa [Fin.sum_univ_three, add_assoc] using hs
    linarith [hmax 0, hmax 1, hmax 2]
  have htop_sum : ∀ (l : Fin 3) (P : Fin 3 → Set α) (s : Fin 3),
      GameTheory.IsAllocationOn M P → (∀ r, v l (P r) ≤ v l (P s)) →
      v l M - GameTheory.bundleMin P (v l) ≤ 2 * v l (P s) := by
    intro l P s hP hmax
    have hsum : v l (P 0) + v l (P 1) + v l (P 2) = v l M := by
      have hs := ((hv l).sum_of_isAllocationOn hP hM).symm
      simpa [Fin.sum_univ_three, add_assoc] using hs
    obtain ⟨smin, hsmin⟩ := GameTheory.exists_eq_bundleMin P (v l)
    match smin with
    | 0 => linarith [hmax 1, hmax 2]
    | 1 => linarith [hmax 0, hmax 2]
    | 2 => linarith [hmax 0, hmax 1]
  have hdiv_two_good : ∀ (P1 P2 L : Set α) (sL : Fin 3),
      GameTheory.IsAllocationOn M (tripleAlloc P1 P2 L) → L = Mi sL →
      ∃ s1 s2 : Fin 3, s1 ≠ s2 ∧
        PolyGoodFor M (v i) ε (tripleAlloc P1 P2 L) s1 ∧
        PolyGoodFor M (v i) ε (tripleAlloc P1 P2 L) s2 := by
    intro P1 P2 L sL hT hL
    have hsumT : v i P1 + v i P2 + v i L = v i M := by
      have hs := ((hv i).sum_of_isAllocationOn hT hM).symm
      simpa [Fin.sum_univ_three, add_assoc] using hs
    have hsumM : v i (Mi 0) + v i (Mi 1) + v i (Mi 2) = v i M := by
      have hs := ((hv i).sum_of_isAllocationOn hMi_alloc hM).symm
      simpa [Fin.sum_univ_three, add_assoc] using hs
    have hP12 : 2 * ((1 - ε) * mmsVal M 3 (v i)) ≤ v i P1 + v i P2 := by
      have h0 := hMi_val_eps 0; have h1 := hMi_val_eps 1; have h2 := hMi_val_eps 2
      match sL with
      | 0 => rw [hL] at hsumT; linarith
      | 1 => rw [hL] at hsumT; linarith
      | 2 => rw [hL] at hsumT; linarith
    have hL_ok : PolyGoodFor M (v i) ε (tripleAlloc P1 P2 L) 2 :=
      Or.inl (by simpa [hL] using hMi_val_eps sL)
    rcases le_total (v i P1) (v i P2) with h12 | h21
    · exact ⟨1, 2, by decide, Or.inl (by simp; linarith), hL_ok⟩
    · exact ⟨0, 2, by decide, Or.inl (by simp; linarith), hL_ok⟩
  have h910_eps : ∀ (l : Fin 3) {x : ℝ},
      (1 - δ) * ((9 / 10 : ℝ) * mmsVal M 3 (v l)) ≤ x →
      (9 / 10 - ε) * mmsVal M 3 (v l) ≤ x := by
    intro l x hx
    have := hmms_nn l; nlinarith
  -- Case split: Case 1 vs Case 2 on `Mi`.
  by_cases hcase1 : ∃ sj sk : Fin 3, sj ≠ sk ∧
      (∀ r, v j (Mi r) ≤ v j (Mi sj)) ∧ (∀ r, v k (Mi r) ≤ v k (Mi sk))
  · obtain ⟨sj, sk, hsjk, hmax_j, hmax_k⟩ := hcase1
    have hex_si : ∃ si : Fin 3, si ≠ sj ∧ si ≠ sk := by
      fin_cases sj <;> fin_cases sk <;> first
        | exact (hsjk rfl).elim | exact ⟨0, by decide, by decide⟩
        | exact ⟨1, by decide, by decide⟩ | exact ⟨2, by decide, by decide⟩
    obtain ⟨si, hsij, hsik⟩ := hex_si
    let X : Fin 3 → Set α := assignTriple i j k (Mi si) (Mi sj) (Mi sk)
    have hMi_triple : GameTheory.IsAllocationOn M (tripleAlloc (Mi si) (Mi sj) (Mi sk)) := by
      let e : Fin 3 ≃ Fin 3 := (perm3 hsij hsik hsjk).symm
      have hc : tripleAlloc (Mi si) (Mi sj) (Mi sk) = Mi ∘ e := by
        funext s; match s with
          | 0 => simp [e]
          | 1 => simp [e]
          | 2 => simp [e]
      rw [hc]; exact isAllocationOn_comp_equiv hMi_alloc e
    have hX_alloc : GameTheory.IsAllocationOn M X :=
      assignTriple_isAllocationOn hij hik hjk hMi_triple
    have hXi : X i = Mi si := assignTriple_apply_i _ _ _
    have hXj : X j = Mi sj := assignTriple_apply_j hij.symm _ _ _
    have hXk : X k = Mi sk := assignTriple_apply_k hik.symm hjk.symm _ _ _
    have hX_mem : ∀ r, ∃ s, X r = Mi s := fun r ↦ by
      rcases fin3_cover hij hik hjk r with rfl | rfl | rfl
      · exact ⟨si, hXi⟩
      · exact ⟨sj, hXj⟩
      · exact ⟨sk, hXk⟩
    have hX_efx_j : IsEFXSatisfied (v j) X j :=
      top_isEFXSatisfied hM (hv j) (hnn j) hX_alloc fun r ↦ by
        rcases hX_mem r with ⟨s, hs⟩; rw [hs, hXj]; exact hmax_j s
    have hX_efx_k : IsEFXSatisfied (v k) X k :=
      top_isEFXSatisfied hM (hv k) (hnn k) hX_alloc fun r ↦ by
        rcases hX_mem r with ⟨s, hs⟩; rw [hs, hXk]; exact hmax_k s
    have hprop_j : propShare M 3 (v j) ≤ v j (X j) := by
      rw [hXj]; exact htop_prop j Mi sj hMi_alloc hmax_j
    have hprop_k : propShare M 3 (v k) ≤ v k (X k) := by
      rw [hXk]; exact htop_prop k Mi sk hMi_alloc hmax_k
    have hspec : PolyExPostSpec M v ε X :=
      ⟨j, k, i, hjk, hij.symm, hik.symm, hX_efx_j, hprop_j,
        Or.inl (by have := mmsVal_le_propShare hM 3 (hv k); have := hmms_nn k; nlinarith),
        by rw [hXi]; exact hMi_val_eps si⟩
    refine ⟨X, X, fun _ ↦ Mi, hX_alloc, hX_alloc, hspec, hspec,
      by rw [hXi]; exact GameTheory.bundleMin_le Mi (v i) si,
      by rw [hXi]; exact GameTheory.bundleMin_le Mi (v i) si,
      fun _ _ ↦ Or.inl le_rfl, fun t ht ↦ ?_⟩
    rw [max_self]
    rcases hcover t ht with rfl | rfl
    · rw [hXj]; linarith [htop_sum j Mi sj hMi_alloc hmax_j]
    · rw [hXk]; linarith [htop_sum k Mi sk hMi_alloc hmax_k]
  · -- Case 2: Both `j` and `k` share a unique top-valued bundle `A = Mi sA`.
    have hex_sA : ∃ sA sB sC : Fin 3, sA ≠ sB ∧ sA ≠ sC ∧ sB ≠ sC ∧
        v j (Mi sB) ≤ v j (Mi sA) ∧ v j (Mi sC) ≤ v j (Mi sA) ∧
        v k (Mi sB) ≤ v k (Mi sA) ∧ v k (Mi sC) ≤ v k (Mi sA) := by
      have hmax_ex : ∀ l : Fin 3, ∃ s : Fin 3, ∀ r, v l (Mi r) ≤ v l (Mi s) := fun l ↦ by
        obtain ⟨s, _, hs⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin 3))
          (fun r ↦ v l (Mi r)) ⟨0, Finset.mem_univ 0⟩
        exact ⟨s, fun r ↦ hs r (Finset.mem_univ r)⟩
      obtain ⟨sj, hsj⟩ := hmax_ex j
      obtain ⟨sk, hsk⟩ := hmax_ex k
      have heq : sj = sk := by by_contra hne; exact hcase1 ⟨sj, sk, hne, hsj, hsk⟩
      subst heq
      have hex2 : ∃ sB sC : Fin 3, sj ≠ sB ∧ sj ≠ sC ∧ sB ≠ sC := by
        fin_cases sj
        · exact ⟨1, 2, by decide, by decide, by decide⟩
        · exact ⟨0, 2, by decide, by decide, by decide⟩
        · exact ⟨0, 1, by decide, by decide, by decide⟩
      obtain ⟨sB, sC, hAB, hAC, hBC⟩ := hex2
      exact ⟨sj, sB, sC, hAB, hAC, hBC, hsj sB, hsj sC, hsk sB, hsk sC⟩
    obtain ⟨sA, sB, sC, hsAB, hsAC, hsBC, hjBA, hjCA, hkBA, hkCA⟩ := hex_sA
    let A := Mi sA; let B := Mi sB; let C := Mi sC
    have hABC : GameTheory.IsAllocationOn M (tripleAlloc A B C) := by
      let e : Fin 3 ≃ Fin 3 := (perm3 hsAB hsAC hsBC).symm
      have hc : tripleAlloc A B C = Mi ∘ e := by
        funext s; match s with
          | 0 => simp [A, e]
          | 1 => simp [B, e]
          | 2 => simp [C, e]
      rw [hc]; exact isAllocationOn_comp_equiv hMi_alloc e
    have hbm_ABC : ∀ l, GameTheory.bundleMin (tripleAlloc A B C) (v l) =
        GameTheory.bundleMin Mi (v l) := fun l ↦ by
      let e : Fin 3 ≃ Fin 3 := (perm3 hsAB hsAC hsBC).symm
      have hc : tripleAlloc A B C = Mi ∘ e := by
        funext s; match s with
          | 0 => simp [A, e]
          | 1 => simp [B, e]
          | 2 => simp [C, e]
      rw [hc]; exact bundleMin_comp_equiv e (v l)
    have hABM : A ∪ B ⊆ M :=
      Set.union_subset (by simpa using hABC.subset 0) (by simpa using hABC.subset 1)
    have hACM : A ∪ C ⊆ M :=
      Set.union_subset (by simpa using hABC.subset 0) (by simpa using hABC.subset 2)
    obtain ⟨Pj1, Pj2, Zj, Lj, hZLj, hPj_pair, hPj_tri, hPj_efx, hPj_maxBC, _, hPj_910⟩ :=
      nondivider_repartition_guarantees hM (hv j) (hnn j) hABC hjBA hjCA hδ0 hδ1
        (h2oracle j (A ∪ B) hABM) (h2oracle j (A ∪ C) hACM)
    obtain ⟨Pk1, Pk2, Zk, Lk, hZLk, hPk_pair, hPk_tri, hPk_efx, hPk_maxBC, _, hPk_910⟩ :=
      nondivider_repartition_guarantees hM (hv k) (hnn k) hABC hkBA hkCA hδ0 hδ1
        (h2oracle k (A ∪ B) hABM) (h2oracle k (A ∪ C) hACM)
    -- Helper: `tripleAlloc Pr1 Pr2 Lr` is adoption-safe for `l` whenever `Pr1, Pr2` are EFX &
    -- `≥ (9/10 - ε) * MMS` for `r`, and `Lr ∈ {B, C}`.
    have hsafe_tri : ∀ (r l : Fin 3) (hir : i ≠ r) (hil : i ≠ l) (hrl : r ≠ l)
        (Pr1 Pr2 Zr Lr : Set α),
        ((Zr = B ∧ Lr = C) ∨ (Zr = C ∧ Lr = B)) →
        GameTheory.IsAllocationOn M (tripleAlloc Pr1 Pr2 Lr) →
        (∀ s : Fin 3, s ≠ 2 → IsEFXSatisfied (v r) (tripleAlloc Pr1 Pr2 Lr) s) →
        (9 / 10 - ε) * mmsVal M 3 (v r) ≤ min (v r Pr1) (v r Pr2) →
        IsAdoptionSafe M v ε (tripleAlloc Pr1 Pr2 Lr) l := by
      intro r l hir hil hrl Pr1 Pr2 Zr Lr hZLr htri hefx_r h910_r
      refine ⟨htri, fun t htl ↦ ?_⟩
      have hti_or : t = i ∨ t = r := by
        rcases fin3_cover hir hil hrl t with rfl | rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr rfl
        · exact (htl rfl).elim
      rcases hti_or with rfl | rfl
      · rcases hZLr with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact hdiv_two_good Pr1 Pr2 C sC htri rfl
        · exact hdiv_two_good Pr1 Pr2 B sB htri rfl
      · exact ⟨0, 1, by decide,
          Or.inr ⟨hefx_r 0 (by decide), by simpa using h910_r.trans (min_le_left _ _)⟩,
          Or.inr ⟨hefx_r 1 (by decide), by simpa using h910_r.trans (min_le_right _ _)⟩⟩
    -- Helper: build a Subcase 2.A allocation `W = assignTriple i r l Zr A Lr`.
    have h2A_alloc : ∀ (r l : Fin 3) (hir : i ≠ r) (hil : i ≠ l) (hrl : r ≠ l)
        (Pr1 Pr2 Zr Lr : Set α),
        ((Zr = B ∧ Lr = C) ∨ (Zr = C ∧ Lr = B)) →
        GameTheory.IsAllocationOn M (tripleAlloc Pr1 Pr2 Lr) →
        v r B ≤ v r A → v r C ≤ v r A →
        max (v l Pr1) (v l Pr2) < v l Lr →
        let W := assignTriple i r l Zr A Lr
        GameTheory.IsAllocationOn M W ∧
        PolyExPostSpec M v ε W ∧
        GameTheory.bundleMin Mi (v i) ≤ v i (W i) ∧
        v r M - GameTheory.bundleMin Mi (v r) ≤ 2 * v r (W r) ∧
        v l M - GameTheory.bundleMin (tripleAlloc Pr1 Pr2 Lr) (v l) ≤ 2 * v l (W l) := by
      intro r l hir hil hrl Pr1 Pr2 Zr Lr hZLr hPr_tri hrBA hrCA hlt W
      have hAZL : GameTheory.IsAllocationOn M (tripleAlloc Zr A Lr) := by
        rcases hZLr with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · let e : Fin 3 ≃ Fin 3 := Equiv.swap 0 1
          have hc : tripleAlloc B A C = tripleAlloc A B C ∘ e := by
            funext s; fin_cases s <;> simp [e, Equiv.swap_apply_def]
          rw [hc]; exact isAllocationOn_comp_equiv hABC e
        · let e : Fin 3 ≃ Fin 3 := (Equiv.swap 1 2).trans (Equiv.swap 0 2)
          have hc : tripleAlloc C A B = tripleAlloc A B C ∘ e := by
            funext s; match s with
              | 0 => simp [e, Equiv.swap_apply_def]
              | 1 => simp [e]
              | 2 => simp [e, Equiv.swap_apply_def]
          rw [hc]; exact isAllocationOn_comp_equiv hABC e
      have hW_alloc : GameTheory.IsAllocationOn M W :=
        assignTriple_isAllocationOn hir hil hrl hAZL
      have hWi : W i = Zr := assignTriple_apply_i _ _ _
      have hWr : W r = A := assignTriple_apply_j hir.symm _ _ _
      have hWl : W l = Lr := assignTriple_apply_k hil.symm hrl.symm _ _ _
      have hZr_idx : ∃ sZ : Fin 3, Zr = Mi sZ := by
        rcases hZLr with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact ⟨sB, rfl⟩
        · exact ⟨sC, rfl⟩
      obtain ⟨sZ, hZeq⟩ := hZr_idx
      have hW_efx_r : IsEFXSatisfied (v r) W r :=
        top_isEFXSatisfied hM (hv r) (hnn r) hW_alloc fun t ↦ by
          by_cases hti : t = i
          · subst hti; rw [hWi, hWr]; rcases hZLr with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption
          · by_cases htr : t = r
            · subst htr; exact le_rfl
            · have htl : t = l := by
                rcases fin3_cover hir hil hrl t with rfl | rfl | rfl
                · exact (hti rfl).elim
                · exact (htr rfl).elim
                · rfl
              subst htl; rw [hWl, hWr]; rcases hZLr with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption
      have hprop_r : propShare M 3 (v r) ≤ v r (W r) := by
        rw [hWr]; simpa using htop_prop r (tripleAlloc A B C) 0 hABC fun s ↦ by
          fin_cases s <;> simp [hrBA, hrCA]
      have hprop_l : propShare M 3 (v l) ≤ v l (W l) := by
        rw [hWl]; simpa using htop_prop l (tripleAlloc Pr1 Pr2 Lr) 2 hPr_tri fun s ↦ by
          match s with
          | 0 => simpa using le_of_lt ((le_max_left _ _).trans_lt hlt)
          | 1 => simpa using le_of_lt ((le_max_right _ _).trans_lt hlt)
          | 2 => exact le_rfl
      have hspecW : PolyExPostSpec M v ε W :=
        ⟨r, l, i, hrl, hir.symm, hil.symm, hW_efx_r, hprop_r,
          Or.inl (by have := mmsVal_le_propShare hM 3 (hv l); have := hmms_nn l; nlinarith),
          by rw [hWi, hZeq]; exact hMi_val_eps sZ⟩
      have hsum_r : v r M - GameTheory.bundleMin Mi (v r) ≤ 2 * v r (W r) := by
        rw [← hbm_ABC r, hWr]
        simpa using htop_sum r (tripleAlloc A B C) 0 hABC fun s ↦ by
          fin_cases s <;> simp [hrBA, hrCA]
      have hsum_l :
          v l M - GameTheory.bundleMin (tripleAlloc Pr1 Pr2 Lr) (v l) ≤ 2 * v l (W l) := by
        rw [hWl]
        simpa using htop_sum l (tripleAlloc Pr1 Pr2 Lr) 2 hPr_tri fun s ↦ by
          match s with
          | 0 => simpa using le_of_lt ((le_max_left _ _).trans_lt hlt)
          | 1 => simpa using le_of_lt ((le_max_right _ _).trans_lt hlt)
          | 2 => exact le_rfl
      exact ⟨hW_alloc, hspecW, by rw [hWi, hZeq]; exact GameTheory.bundleMin_le Mi (v i) sZ,
        hsum_r, hsum_l⟩
    -- Check Subcase 2.A!
    by_cases h2Aj : max (v k Pj1) (v k Pj2) < v k Lj
    · have hW1 := h2A_alloc j k hij hik hjk Pj1 Pj2 Zj Lj hZLj hPj_tri hjBA hjCA h2Aj
      let W1 := assignTriple i j k Zj A Lj
      have hsafe_k : IsAdoptionSafe M v ε (tripleAlloc Pj1 Pj2 Lj) k :=
        hsafe_tri j k hij hik hjk Pj1 Pj2 Zj Lj hZLj hPj_tri hPj_efx (h910_eps j hPj_910)
      by_cases h2Ak : max (v j Pk1) (v j Pk2) < v j Lk
      · have hW2 := h2A_alloc k j hik hij hjk.symm Pk1 Pk2 Zk Lk hZLk hPk_tri hkBA hkCA h2Ak
        let W2 := assignTriple i k j Zk A Lk
        have hsafe_j : IsAdoptionSafe M v ε (tripleAlloc Pk1 Pk2 Lk) j :=
          hsafe_tri k j hik hij hjk.symm Pk1 Pk2 Zk Lk hZLk hPk_tri hPk_efx (h910_eps k hPk_910)
        let Ci : Fin 3 → Fin 3 → Set α :=
          fun t ↦ if t = j then tripleAlloc Pk1 Pk2 Lk else tripleAlloc Pj1 Pj2 Lj
        have hCij : Ci j = tripleAlloc Pk1 Pk2 Lk := by simp [Ci]
        have hCik : Ci k = tripleAlloc Pj1 Pj2 Lj := by
          dsimp only [Ci]; exact ite_eq_right_iff.mpr fun h ↦ (hjk.symm h).elim
        refine ⟨W1, W2, Ci, hW1.1, hW2.1, hW1.2.1, hW2.2.1, hW1.2.2.1, hW2.2.2.1,
          fun t ht ↦ ?_, fun t ht ↦ ?_⟩
        · rcases hcover t ht with rfl | rfl
          · exact Or.inr (by rw [hCij]; exact hsafe_j)
          · exact Or.inr (by rw [hCik]; exact hsafe_k)
        · rcases hcover t ht with rfl | rfl
          · rw [hCij]
            have h1 := hW1.2.2.2.1; have h2 := hW2.2.2.2.2
            have hm1 := le_max_left (GameTheory.bundleMin Mi (v j))
              (GameTheory.bundleMin (tripleAlloc Pk1 Pk2 Lk) (v j))
            have hm2 := le_max_right (GameTheory.bundleMin Mi (v j))
              (GameTheory.bundleMin (tripleAlloc Pk1 Pk2 Lk) (v j))
            linarith
          · rw [hCik]
            have h1 := hW1.2.2.2.2; have h2 := hW2.2.2.2.1
            have hm1 := le_max_left (GameTheory.bundleMin Mi (v k))
              (GameTheory.bundleMin (tripleAlloc Pj1 Pj2 Lj) (v k))
            have hm2 := le_max_right (GameTheory.bundleMin Mi (v k))
              (GameTheory.bundleMin (tripleAlloc Pj1 Pj2 Lj) (v k))
            linarith
      · let Ci : Fin 3 → Fin 3 → Set α :=
          fun t ↦ if t = j then Mi else tripleAlloc Pj1 Pj2 Lj
        have hCij : Ci j = Mi := by simp [Ci]
        have hCik : Ci k = tripleAlloc Pj1 Pj2 Lj := by
          dsimp only [Ci]; exact ite_eq_right_iff.mpr fun h ↦ (hjk.symm h).elim
        refine ⟨W1, W1, Ci, hW1.1, hW1.1, hW1.2.1, hW1.2.1, hW1.2.2.1, hW1.2.2.1,
          fun t ht ↦ ?_, fun t ht ↦ ?_⟩
        · rcases hcover t ht with rfl | rfl
          · exact Or.inl (by rw [hCij])
          · exact Or.inr (by rw [hCik]; exact hsafe_k)
        · rcases hcover t ht with rfl | rfl
          · rw [hCij, max_self]; linarith [hW1.2.2.2.1]
          · rw [hCik]
            have hm2 := le_max_right (GameTheory.bundleMin Mi (v k))
              (GameTheory.bundleMin (tripleAlloc Pj1 Pj2 Lj) (v k))
            linarith [hW1.2.2.2.2]
    · by_cases h2Ak : max (v j Pk1) (v j Pk2) < v j Lk
      · have hW2 := h2A_alloc k j hik hij hjk.symm Pk1 Pk2 Zk Lk hZLk hPk_tri hkBA hkCA h2Ak
        let W2 := assignTriple i k j Zk A Lk
        have hsafe_j : IsAdoptionSafe M v ε (tripleAlloc Pk1 Pk2 Lk) j :=
          hsafe_tri k j hik hij hjk.symm Pk1 Pk2 Zk Lk hZLk hPk_tri hPk_efx (h910_eps k hPk_910)
        let Ci : Fin 3 → Fin 3 → Set α :=
          fun t ↦ if t = k then Mi else tripleAlloc Pk1 Pk2 Lk
        have hCij : Ci j = tripleAlloc Pk1 Pk2 Lk := by
          dsimp only [Ci]; exact ite_eq_right_iff.mpr fun h ↦ (hjk h).elim
        have hCik : Ci k = Mi := by simp [Ci]
        refine ⟨W2, W2, Ci, hW2.1, hW2.1, hW2.2.1, hW2.2.1, hW2.2.2.1, hW2.2.2.1,
          fun t ht ↦ ?_, fun t ht ↦ ?_⟩
        · rcases hcover t ht with rfl | rfl
          · exact Or.inr (by rw [hCij]; exact hsafe_j)
          · exact Or.inl (by rw [hCik])
        · rcases hcover t ht with rfl | rfl
          · rw [hCij]
            have hm2 := le_max_right (GameTheory.bundleMin Mi (v j))
              (GameTheory.bundleMin (tripleAlloc Pk1 Pk2 Lk) (v j))
            linarith [hW2.2.2.2.2]
          · rw [hCik, max_self]; linarith [hW2.2.2.2.1]
      · -- Subcase 2.B (Stage 2 + Stage 3 fix via `twoAgentBoBW_efx_pair`)!
        push Not at h2Aj h2Ak
        -- Build Stage 2 allocation `R^r` (subdivider `r`, chooser `l`, divider `i` gets `Lr`).
        have h2B_build : ∀ (r l : Fin 3) (hir : i ≠ r) (hil : i ≠ l) (hrl : r ≠ l)
            (Pr1 Pr2 Zr Lr : Set α),
            ((Zr = B ∧ Lr = C) ∨ (Zr = C ∧ Lr = B)) →
            GameTheory.IsAllocationOn M (tripleAlloc Pr1 Pr2 Lr) →
            (∀ s : Fin 3, s ≠ 2 → IsEFXSatisfied (v r) (tripleAlloc Pr1 Pr2 Lr) s) →
            (9 / 10 - ε) * mmsVal M 3 (v r) ≤ min (v r Pr1) (v r Pr2) →
            v l Lr ≤ max (v l Pr1) (v l Pr2) →
            ∃ R : Fin 3 → Set α,
              GameTheory.IsAllocationOn M R ∧
              PolyExPostSpec M v ε R ∧
              IsAdoptionSafe M v ε R l ∧
              R i = Lr ∧
              (R r = Pr1 ∧ R l = Pr2 ∨ R r = Pr2 ∧ R l = Pr1) ∧
              v l (R r) ≤ v l (R l) ∧
              v l (R i) ≤ v l (R l) ∧
              min (v r Pr1) (v r Pr2) ≤ v r (R r) := by
          intro r l hir hil hrl Pr1 Pr2 Zr Lr hZLr hPr_tri hPr_efx hPr_910 hnot2A
          have hLr_idx : ∃ sL : Fin 3, Lr = Mi sL := by
            rcases hZLr with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact ⟨sC, rfl⟩
            · exact ⟨sB, rfl⟩
          obtain ⟨sL, hLeq⟩ := hLr_idx
          have hchoose : ∃ Bc Bs : Set α,
              ((Bs = Pr1 ∧ Bc = Pr2) ∨ (Bs = Pr2 ∧ Bc = Pr1)) ∧
              v l Bs ≤ v l Bc ∧
              v l Lr ≤ v l Bc ∧
              ∃ e : Fin 3 ≃ Fin 3,
                tripleAlloc Lr Bs Bc = tripleAlloc Pr1 Pr2 Lr ∘ e ∧ e 1 ≠ 2 := by
            rcases le_total (v l Pr1) (v l Pr2) with hle | hle
            · refine ⟨Pr2, Pr1, Or.inl ⟨rfl, rfl⟩, hle, by rwa [max_eq_right hle] at hnot2A,
                (Equiv.swap 1 2).trans (Equiv.swap 0 2), ?_, by decide⟩
              funext s; match s with
                | 0 => simp [Equiv.swap_apply_def]
                | 1 => simp
                | 2 => simp [Equiv.swap_apply_def]
            · refine ⟨Pr1, Pr2, Or.inr ⟨rfl, rfl⟩, hle, by rwa [max_eq_left hle] at hnot2A,
                Equiv.swap 0 2, ?_, by decide⟩
              funext s; match s with
                | 0 => simp
                | 1 => simp [Equiv.swap_apply_def]
                | 2 => simp
          obtain ⟨Bc, Bs, hcases, hle_l, hL_le_l, eT, htri_eq, he1⟩ := hchoose
          have htri_R : GameTheory.IsAllocationOn M (tripleAlloc Lr Bs Bc) := by
            rw [htri_eq]; exact isAllocationOn_comp_equiv hPr_tri eT
          let eA : Fin 3 ≃ Fin 3 := perm3 hir hil hrl
          let R : Fin 3 → Set α := assignTriple i r l Lr Bs Bc
          have hR_comp : R = tripleAlloc Pr1 Pr2 Lr ∘ (eA.trans eT) := by
            funext t
            have h1 : R t = tripleAlloc Lr Bs Bc (eA t) := by
              rcases fin3_cover hir hil hrl t with rfl | rfl | rfl
              · simp [R, eA]
              · simp [R, eA, hir.symm]
              · simp [R, eA, hil.symm, hrl.symm]
            rw [h1, htri_eq]; rfl
          have hR_alloc : GameTheory.IsAllocationOn M R :=
            assignTriple_isAllocationOn hir hil hrl htri_R
          have hRi : R i = Lr := assignTriple_apply_i _ _ _
          have hRr : R r = Bs := assignTriple_apply_j hir.symm _ _ _
          have hRl : R l = Bc := assignTriple_apply_k hil.symm hrl.symm _ _ _
          have hR_efx_l : IsEFXSatisfied (v l) R l :=
            top_isEFXSatisfied hM (hv l) (hnn l) hR_alloc fun t ↦ by
              by_cases hti : t = i
              · subst hti; rw [hRi, hRl]; exact hL_le_l
              · by_cases htr : t = r
                · subst htr; rw [hRr, hRl]; exact hle_l
                · have htl : t = l := by
                    rcases fin3_cover hir hil hrl t with rfl | rfl | rfl
                    · exact (hti rfl).elim
                    · exact (htr rfl).elim
                    · rfl
                  subst htl; exact le_rfl
          have hprop_l : propShare M 3 (v l) ≤ v l (R l) := by
            rw [hRl]; simpa using htop_prop l (tripleAlloc Lr Bs Bc) 2 htri_R fun s ↦ by
              fin_cases s <;> simp [hL_le_l, hle_l]
          have hR_good_r : PolyGoodFor M (v r) ε R r := by
            rw [hR_comp, polyGoodFor_comp_equiv]
            have heAr : eA r = 1 := by simp [eA]
            have hne2 : (eA.trans eT) r ≠ 2 := by simpa [heAr] using he1
            refine Or.inr ⟨hPr_efx _ hne2, ?_⟩
            have hmem : tripleAlloc Pr1 Pr2 Lr ((eA.trans eT) r) = Pr1 ∨
                tripleAlloc Pr1 Pr2 Lr ((eA.trans eT) r) = Pr2 := by
              generalize (eA.trans eT) r = s at hne2 ⊢
              fin_cases s
              · exact Or.inl (by simp)
              · exact Or.inr (by simp)
              · exact (hne2 rfl).elim
            rcases hmem with h1 | h2
            · rw [h1]; exact hPr_910.trans (min_le_left _ _)
            · rw [h2]; exact hPr_910.trans (min_le_right _ _)
          have hspecR : PolyExPostSpec M v ε R :=
            ⟨l, r, i, hrl.symm, hil.symm, hir.symm, hR_efx_l, hprop_l, hR_good_r,
              by rw [hRi, hLeq]; exact hMi_val_eps sL⟩
          have hsafeR : IsAdoptionSafe M v ε R l := by
            have hsafe_t := hsafe_tri r l hir hil hrl Pr1 Pr2 Zr Lr hZLr hPr_tri hPr_efx hPr_910
            refine ⟨hR_alloc, fun t htl ↦ ?_⟩
            obtain ⟨s1, s2, hs12, hg1, hg2⟩ := hsafe_t.2 t htl
            let e := eA.trans eT
            refine ⟨e.symm s1, e.symm s2, e.symm.injective.ne hs12, ?_, ?_⟩
            · rw [hR_comp, polyGoodFor_comp_equiv]; simpa [e] using hg1
            · rw [hR_comp, polyGoodFor_comp_equiv]; simpa [e] using hg2
          have hmin_r : min (v r Pr1) (v r Pr2) ≤ v r (R r) := by
            rw [hRr]; rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact min_le_left _ _
            · exact min_le_right _ _
          exact ⟨R, hR_alloc, hspecR, hsafeR, hRi, by rw [hRr, hRl]; exact hcases,
            by rw [hRr, hRl]; exact hle_l, by rw [hRi, hRl]; exact hL_le_l, hmin_r⟩
        obtain ⟨Rj, hRj_alloc, hRj_spec, hRj_safe, hRji, hRj_cases, hRj_le, hRj_i_le, hRj_min⟩ :=
          h2B_build j k hij hik hjk Pj1 Pj2 Zj Lj hZLj hPj_tri hPj_efx (h910_eps j hPj_910) h2Aj
        obtain ⟨Rk, hRk_alloc, hRk_spec, hRk_safe, hRki, hRk_cases, hRk_le, hRk_i_le, hRk_min⟩ :=
          h2B_build k j hik hij hjk.symm Pk1 Pk2 Zk Lk hZLk hPk_tri hPk_efx
            (h910_eps k hPk_910) h2Ak
        have hmin_eq_Pj : min (v j (Rj j)) (v j (Rj k)) = min (v j Pj1) (v j Pj2) := by
          rcases hRj_cases with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · rw [h1, h2]
          · rw [h1, h2, min_comm]
        have hmin_eq_Pk : min (v k (Rk k)) (v k (Rk j)) = min (v k Pk1) (v k Pk2) := by
          rcases hRk_cases with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · rw [h1, h2]
          · rw [h1, h2, min_comm]
        -- Stage 3 cut-and-choose replacement when `r` prefers `min(v_r (Rl r), v_r (Rl l))`.
        have hstage3_fix : ∀ (r l : Fin 3) (hir : i ≠ r) (hil : i ≠ l) (hrl : r ≠ l)
            (Pl1 Pl2 Zl Ll : Set α) (Rl : Fin 3 → Set α),
            ((Zl = B ∧ Ll = C) ∨ (Zl = C ∧ Ll = B)) →
            GameTheory.IsAllocationOn (A ∪ Zl) (pairAlloc Pl1 Pl2) →
            Rl i = Ll →
            (Rl l = Pl1 ∧ Rl r = Pl2 ∨ Rl l = Pl2 ∧ Rl r = Pl1) →
            v r Ll ≤ min (v r (Rl r)) (v r (Rl l)) →
            v l Ll ≤ min (v l (Rl r)) (v l (Rl l)) →
            (9 / 10 - ε) * mmsVal M 3 (v r) ≤ min (v r (Rl r)) (v r (Rl l)) →
            (9 / 10 - ε) * mmsVal M 3 (v l) ≤ min (v l (Rl r)) (v l (Rl l)) →
            ∃ (Xn Yn : Fin 3 → Set α) (Cn : Fin 3 → Fin 3 → Set α),
              GameTheory.IsAllocationOn M Xn ∧
              GameTheory.IsAllocationOn M Yn ∧
              PolyExPostSpec M v ε Xn ∧
              PolyExPostSpec M v ε Yn ∧
              GameTheory.bundleMin Mi (v i) ≤ v i (Xn i) ∧
              GameTheory.bundleMin Mi (v i) ≤ v i (Yn i) ∧
              (∀ t : Fin 3, t ≠ i →
                GameTheory.bundleMin (Cn t) (v t) ≤ GameTheory.bundleMin Mi (v t) ∨
                IsAdoptionSafe M v ε (Cn t) t) ∧
              (∀ t : Fin 3, t ≠ i →
                v t M - max (GameTheory.bundleMin Mi (v t)) (GameTheory.bundleMin (Cn t) (v t)) ≤
                  v t (Xn t) + v t (Yn t)) := by
          intro r l hir hil hrl Pl1 Pl2 Zl Ll Rl hZLl hPl_pair hRli hRl_cases
            hr_ge_L hl_ge_L hr_910 hl_910
          let T := Ll
          let Tbar := A ∪ Zl
          have hTbar_sub : Tbar ⊆ M := by
            rcases hZLl with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact hABM
            · exact hACM
          have hTbar_fin : Tbar.Finite := hM.subset hTbar_sub
          have hT_sub : T ⊆ M := by
            rcases hZLl with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · simpa using hABC.subset 2
            · simpa using hABC.subset 1
          have hTbar_T_union : Tbar ∪ T = M := by
            obtain ⟨hU, _, _, _⟩ := isAllocationOn_tripleAlloc_iff.mp hABC
            rcases hZLl with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact hU
            · dsimp only [Tbar, T]
              rw [Set.union_assoc, Set.union_comm C B, ← Set.union_assoc]; exact hU
          have hTbar_T_disj : Disjoint Tbar T := by
            obtain ⟨_, hAB, hAC, hBC⟩ := isAllocationOn_tripleAlloc_iff.mp hABC
            rcases hZLl with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact Disjoint.union_left hAC hBC
            · exact Disjoint.union_left hAB hBC.symm
          have hRl_pair : GameTheory.IsAllocationOn Tbar (pairAlloc (Rl r) (Rl l)) := by
            rcases hRl_cases with ⟨h1, h2⟩ | ⟨h1, h2⟩
            · rw [h1, h2]
              obtain ⟨hu, hd⟩ := isAllocationOn_pairAlloc_iff.mp hPl_pair
              exact isAllocationOn_pairAlloc_iff.mpr ⟨by rw [Set.union_comm]; exact hu, hd.symm⟩
            · rw [h1, h2]; exact hPl_pair
          let v2 : Fin 2 → Set α → ℝ := fun s ↦ if s = 0 then v r else v l
          have hv2 : ∀ s, GameTheory.IsAdditiveOn Tbar (v2 s) := fun s ↦ by
            fin_cases s
            · exact (hv r).mono hTbar_sub
            · exact (hv l).mono hTbar_sub
          have hnn2 : ∀ s, GameTheory.IsNonnegOn Tbar (v2 s) := fun s ↦ by
            fin_cases s
            · exact GameTheory.isNonnegOn_iff.mpr fun g hg ↦
                GameTheory.isNonnegOn_iff.mp (hnn r) g (hTbar_sub hg)
            · exact GameTheory.isNonnegOn_iff.mpr fun g hg ↦
                GameTheory.isNonnegOn_iff.mp (hnn l) g (hTbar_sub hg)
          obtain ⟨A0, A1, hA0, hA1, hA0_efx, hA1_efx, hA0_min, hA1_min, _, _, hsum0, hsum1⟩ :=
            twoAgentBoBW_efx_pair hTbar_fin hv2 hnn2 (X0 := (Rl r, Rl l)) (X1 := (Rl r, Rl l))
              hRl_pair hRl_pair
          let Z0 := cutChooseAlloc v2 1 A0
          let Z1 := cutChooseAlloc v2 0 A1
          have hZ0_alloc : GameTheory.IsAllocationOn Tbar Z0 := cutChooseAlloc_alloc v2 1 hA0
          have hZ1_alloc : GameTheory.IsAllocationOn Tbar Z1 := cutChooseAlloc_alloc v2 0 hA1
          -- Build 3-allocations `Xn` (`l` picks first) and `Yn` (`r` picks first).
          have hbuild3 : ∀ (Z : Fin 2 → Set α) (a b : Fin 3) (hia : i ≠ a) (hib : i ≠ b)
              (hab : a ≠ b) (pA : Set α × Set α),
              GameTheory.IsAllocationOn Tbar (pairAlloc pA.1 pA.2) →
              (∀ s, IsEFXSatisfied (v a) (pairAlloc pA.1 pA.2) s) →
              v a T ≤ min (v a pA.1) (v a pA.2) →
              (9 / 10 - ε) * mmsVal M 3 (v a) ≤ min (v a pA.1) (v a pA.2) →
              v b T ≤ v b Tbar / 2 →
              GameTheory.IsAllocationOn Tbar Z →
              ((Z 0 = pA.1 ∧ Z 1 = pA.2) ∨ (Z 0 = pA.2 ∧ Z 1 = pA.1)) →
              v b (Z 0) ≤ v b (Z 1) →
              let W := assignTriple i a b T (Z 0) (Z 1)
              GameTheory.IsAllocationOn M W ∧
              PolyExPostSpec M v ε W ∧
              IsAdoptionSafe M v ε W b ∧
              GameTheory.bundleMin Mi (v i) ≤ v i (W i) := by
            intro Z a b hia hib hab pA hpA hpA_efx ha_T ha_910 hb_T hZ_alloc hZ_cases hb_le W
            obtain ⟨hZU, hZD⟩ := isAllocationOn_pairAlloc_iff.mp (by
              have hp : pairAlloc (Z 0) (Z 1) = Z := by funext s; fin_cases s <;> simp
              rwa [hp] : GameTheory.IsAllocationOn Tbar (pairAlloc (Z 0) (Z 1)))
            have hT_Z_tri : GameTheory.IsAllocationOn M (tripleAlloc (Z 0) (Z 1) T) := by
              rw [isAllocationOn_tripleAlloc_iff]
              exact ⟨by rw [hZU, hTbar_T_union], hZD,
                hTbar_T_disj.mono_left (hZU ▸ Set.subset_union_left),
                hTbar_T_disj.mono_left (hZU ▸ Set.subset_union_right)⟩
            have hT_Z_tri' : GameTheory.IsAllocationOn M (tripleAlloc T (Z 0) (Z 1)) := by
              let e : Fin 3 ≃ Fin 3 := (Equiv.swap 1 2).trans (Equiv.swap 0 2)
              have hc : tripleAlloc T (Z 0) (Z 1) = tripleAlloc (Z 0) (Z 1) T ∘ e := by
                funext s; match s with
                  | 0 => simp [e, Equiv.swap_apply_def]
                  | 1 => simp [e]
                  | 2 => simp [e, Equiv.swap_apply_def]
              rw [hc]; exact isAllocationOn_comp_equiv hT_Z_tri e
            have hW_alloc : GameTheory.IsAllocationOn M W :=
              assignTriple_isAllocationOn hia hib hab hT_Z_tri'
            have hWi : W i = T := assignTriple_apply_i _ _ _
            have hWa : W a = Z 0 := assignTriple_apply_j hia.symm _ _ _
            have hWb : W b = Z 1 := assignTriple_apply_k hib.symm hab.symm _ _ _
            have hZ_sum_b : v b (Z 0) + v b (Z 1) = v b Tbar := by
              have hs := (((hv b).mono hTbar_sub).sum_of_isAllocationOn hZ_alloc hTbar_fin).symm
              simpa [Fin.sum_univ_two] using hs
            have hb_top_T : v b T ≤ v b (Z 1) := by linarith
            have hW_efx_b : IsEFXSatisfied (v b) W b :=
              top_isEFXSatisfied hM (hv b) (hnn b) hW_alloc fun t ↦ by
                by_cases hti : t = i
                · subst hti; rw [hWi, hWb]; exact hb_top_T
                · by_cases hta : t = a
                  · subst hta; rw [hWa, hWb]; exact hb_le
                  · have htb : t = b := by
                      rcases fin3_cover hia hib hab t with rfl | rfl | rfl
                      · exact (hti rfl).elim
                      · exact (hta rfl).elim
                      · rfl
                    subst htb; exact le_rfl
            have hprop_b : propShare M 3 (v b) ≤ v b (W b) := by
              rw [hWb]; simpa using htop_prop b (tripleAlloc T (Z 0) (Z 1)) 2 hT_Z_tri' fun s ↦ by
                fin_cases s <;> simp [hb_top_T, hb_le]
            -- Both `Z 0` and `Z 1` are EFX-satisfied and `≥ (9/10 - ε) * MMS_a`.
            have htri_efx_a : ∀ s : Fin 3, s ≠ 2 →
                IsEFXSatisfied (v a) (tripleAlloc (Z 0) (Z 1) T) s := by
              intro s hs
              rw [isEFXSatisfied_iff]; intro t ht
              have hpZ_efx : ∀ u : Fin 2, IsEFXSatisfied (v a) (pairAlloc (Z 0) (Z 1)) u := by
                rcases hZ_cases with ⟨h0, h1⟩ | ⟨h0, h1⟩
                · rw [h0, h1]; exact hpA_efx
                · rw [h0, h1]; intro u
                  have hsw : pairAlloc pA.2 pA.1 = pairAlloc pA.1 pA.2 ∘ Equiv.swap 0 1 := by
                    funext q; fin_cases q <;> simp
                  rw [hsw, isEFXSatisfied_iff]; intro q hq
                  exact (isEFXSatisfied_iff.mp (hpA_efx (Equiv.swap 0 1 u))) (Equiv.swap 0 1 q)
                    ((Equiv.swap 0 1).injective.ne hq)
              have hmin_Z : v a T ≤ min (v a (Z 0)) (v a (Z 1)) := by
                rcases hZ_cases with ⟨h0, h1⟩ | ⟨h0, h1⟩
                · rw [h0, h1]; exact ha_T
                · rw [h0, h1, min_comm]; exact ha_T
              fin_cases s
              · fin_cases t
                · exact (ht rfl).elim
                · simpa using (isEFXSatisfied_iff.mp (hpZ_efx 0)) 1 (by decide)
                · exact efxDominates_of_le hM (hv a) (hnn a) (hT_Z_tri.subset 2)
                    (by simpa using hmin_Z.trans (min_le_left _ _))
              · fin_cases t
                · simpa using (isEFXSatisfied_iff.mp (hpZ_efx 1)) 0 (by decide)
                · exact (ht rfl).elim
                · exact efxDominates_of_le hM (hv a) (hnn a) (hT_Z_tri.subset 2)
                    (by simpa using hmin_Z.trans (min_le_right _ _))
              · exact (hs rfl).elim
            have hmin_Z_910 : (9 / 10 - ε) * mmsVal M 3 (v a) ≤ min (v a (Z 0)) (v a (Z 1)) := by
              rcases hZ_cases with ⟨h0, h1⟩ | ⟨h0, h1⟩
              · rw [h0, h1]; exact ha_910
              · rw [h0, h1, min_comm]; exact ha_910
            let eW : Fin 3 ≃ Fin 3 := perm3 hab hia.symm hib.symm
            have hW_comp : W = tripleAlloc (Z 0) (Z 1) T ∘ eW := by
              funext t
              rcases fin3_cover hia hib hab t with rfl | rfl | rfl
              · simp [W, eW]
              · simp [W, eW, hia.symm]
              · simp [W, eW, hib.symm, hab.symm]
            have hW_good_a : PolyGoodFor M (v a) ε W a := by
              rw [hW_comp, polyGoodFor_comp_equiv]
              have heWa : eW a = 0 := by simp [eW]
              rw [heWa]
              exact Or.inr ⟨htri_efx_a 0 (by decide),
                by simpa using hmin_Z_910.trans (min_le_left _ _)⟩
            have hT_idx : ∃ sT : Fin 3, T = Mi sT := by
              rcases hZLl with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · exact ⟨sC, rfl⟩
              · exact ⟨sB, rfl⟩
            obtain ⟨sT, hTeq⟩ := hT_idx
            have hspecW : PolyExPostSpec M v ε W :=
              ⟨b, a, i, hab.symm, hib.symm, hia.symm, hW_efx_b, hprop_b, hW_good_a,
                by rw [hWi, hTeq]; exact hMi_val_eps sT⟩
            have hsafeW : IsAdoptionSafe M v ε W b := by
              have hs_tri := hsafe_tri a b hia hib hab (Z 0) (Z 1) Zl T hZLl hT_Z_tri
                htri_efx_a hmin_Z_910
              refine ⟨hW_alloc, fun t htb ↦ ?_⟩
              obtain ⟨s1, s2, hs12, hg1, hg2⟩ := hs_tri.2 t htb
              refine ⟨eW.symm s1, eW.symm s2, eW.symm.injective.ne hs12, ?_, ?_⟩
              · rw [hW_comp, polyGoodFor_comp_equiv]; simpa using hg1
              · rw [hW_comp, polyGoodFor_comp_equiv]; simpa using hg2
            exact ⟨hW_alloc, hspecW, hsafeW,
              by rw [hWi, hTeq]; exact GameTheory.bundleMin_le Mi (v i) sT⟩
          -- Check `T ≤ Tbar / 2` for both `r` and `l`.
          have hTbar_sum_r : v r (Rl r) + v r (Rl l) = v r Tbar := by
            have hs := (((hv r).mono hTbar_sub).sum_of_isAllocationOn hRl_pair hTbar_fin).symm
            simpa [Fin.sum_univ_two] using hs
          have hTbar_sum_l : v l (Rl r) + v l (Rl l) = v l Tbar := by
            have hs := (((hv l).mono hTbar_sub).sum_of_isAllocationOn hRl_pair hTbar_fin).symm
            simpa [Fin.sum_univ_two] using hs
          have hr_T_half : v r T ≤ v r Tbar / 2 := by
            have := min_le_left (v r (Rl r)) (v r (Rl l))
            have := min_le_right (v r (Rl r)) (v r (Rl l))
            linarith
          have hl_T_half : v l T ≤ v l Tbar / 2 := by
            have := min_le_left (v l (Rl r)) (v l (Rl l))
            have := min_le_right (v l (Rl r)) (v l (Rl l))
            linarith
          have hZ0_cases : (Z0 0 = A0.1 ∧ Z0 1 = A0.2) ∨ (Z0 0 = A0.2 ∧ Z0 1 = A0.1) := by
            simpa [Z0] using cutChooseAlloc_cases v2 1 A0
          have hZ0_le_l : v l (Z0 0) ≤ v l (Z0 1) := by
            have hp : v2 1 (Z0 1) = max (v2 1 A0.1) (v2 1 A0.2) := cutChooseAlloc_picker_val v2 1 A0
            change v l (Z0 1) = max (v l A0.1) (v l A0.2) at hp
            rcases hZ0_cases with ⟨h0, _⟩ | ⟨h0, _⟩
            · rw [hp, h0]; exact le_max_left _ _
            · rw [hp, h0]; exact le_max_right _ _
          have hZ1_cases : (Z1 1 = A1.1 ∧ Z1 0 = A1.2) ∨ (Z1 1 = A1.2 ∧ Z1 0 = A1.1) := by
            simpa [Z1] using cutChooseAlloc_cases v2 0 A1
          have hZ1_le_r : v r (Z1 1) ≤ v r (Z1 0) := by
            have hp : v2 0 (Z1 0) = max (v2 0 A1.1) (v2 0 A1.2) := cutChooseAlloc_picker_val v2 0 A1
            change v r (Z1 0) = max (v r A1.1) (v r A1.2) at hp
            rcases hZ1_cases with ⟨h1, _⟩ | ⟨h1, _⟩
            · rw [hp, h1]; exact le_max_left _ _
            · rw [hp, h1]; exact le_max_right _ _
          -- Build `Xn` (from `Z0`, `a = r, b = l`) and `Yn` (from `Z1 ∘ swap`, `a = l, b = r`).
          have hXn := hbuild3 Z0 r l hir hil hrl A0 hA0
            (by simpa [v2] using hA0_efx) (hr_ge_L.trans (by simpa [v2] using hA0_min))
            (hr_910.trans (by simpa [v2] using hA0_min)) hl_T_half hZ0_alloc hZ0_cases hZ0_le_l
          have hYn := hbuild3 (Z1 ∘ Equiv.swap 0 1) l r hil hir hrl.symm A1 hA1
            (by simpa [v2] using hA1_efx) (hl_ge_L.trans (by simpa [v2] using hA1_min))
            (hl_910.trans (by simpa [v2] using hA1_min)) hr_T_half
            (isAllocationOn_comp_equiv hZ1_alloc (Equiv.swap 0 1))
            (by simpa [Equiv.swap_apply_def] using hZ1_cases)
            (by simpa [Equiv.swap_apply_def] using hZ1_le_r)
          let Xn := assignTriple i r l T (Z0 0) (Z0 1)
          let Yn := assignTriple i l r T (Z1 1) (Z1 0)
          let Cn : Fin 3 → Fin 3 → Set α := fun t ↦ if t = l then Xn else Yn
          have hYn_eq :
              Yn = assignTriple i l r T ((Z1 ∘ Equiv.swap 0 1) 0) ((Z1 ∘ Equiv.swap 0 1) 1) := by
            simp [Yn]
          rw [← hYn_eq] at hYn
          have hM_sum : ∀ t, v t M = v t Tbar + v t T := fun t ↦ by
            have := (hv t).union hTbar_sub hT_sub hTbar_fin (hM.subset hT_sub) hTbar_T_disj
            rwa [hTbar_T_union] at this
          have hZ0_sum : ∀ t, v t (Z0 0) + v t (Z0 1) = v t Tbar := fun t ↦ by
            have hs := (((hv t).mono hTbar_sub).sum_of_isAllocationOn hZ0_alloc hTbar_fin).symm
            simpa [Fin.sum_univ_two] using hs
          have hZ1_sum : ∀ t, v t (Z1 0) + v t (Z1 1) = v t Tbar := fun t ↦ by
            have hs := (((hv t).mono hTbar_sub).sum_of_isAllocationOn hZ1_alloc hTbar_fin).symm
            simpa [Fin.sum_univ_two] using hs
          have hr_Z0_ge_T : v r T ≤ v r (Z0 0) := by
            have h1 : min (v r A0.1) (v r A0.2) ≤ v r (Z0 0) := by
              rcases hZ0_cases with ⟨h0, _⟩ | ⟨h0, _⟩
              · rw [h0]; exact min_le_left _ _
              · rw [h0]; exact min_le_right _ _
            have hmin0 : min (v r (Rl r)) (v r (Rl l)) ≤ min (v r A0.1) (v r A0.2) := by
              simpa [v2] using hA0_min
            exact hr_ge_L.trans (hmin0.trans h1)
          have hl_Z1_ge_T : v l T ≤ v l (Z1 1) := by
            have h1 : min (v l A1.1) (v l A1.2) ≤ v l (Z1 1) := by
              rcases hZ1_cases with ⟨h1, _⟩ | ⟨h1, _⟩
              · rw [h1]; exact min_le_left _ _
              · rw [h1]; exact min_le_right _ _
            have hmin1 : min (v l (Rl r)) (v l (Rl l)) ≤ min (v l A1.1) (v l A1.2) := by
              simpa [v2] using hA1_min
            exact hl_ge_L.trans (hmin1.trans h1)
          refine ⟨Xn, Yn, Cn, hXn.1, hYn.1, hXn.2.1, hYn.2.1, hXn.2.2.2, hYn.2.2.2,
            fun t ht ↦ ?_, fun t ht ↦ ?_⟩
          · rcases fin3_cover hir hil hrl t with hti | htr | htl
            · exact (ht hti).elim
            · rw [htr]; exact Or.inr (by simpa [Cn, hrl] using hYn.2.2.1)
            · rw [htl]; exact Or.inr (by simpa [Cn] using hXn.2.2.1)
          · rcases fin3_cover hir hil hrl t with hti | htr | htl
            · exact (ht hti).elim
            · rw [htr]; simp only [Cn, hrl, ↓reduceIte]
              have hXnr : Xn r = Z0 0 := assignTriple_apply_j hir.symm _ _ _
              have hYnr : Yn r = Z1 0 := assignTriple_apply_k hir.symm hrl _ _ _
              have hmax_ge :=
                le_max_right (GameTheory.bundleMin Mi (v r)) (GameTheory.bundleMin Yn (v r))
              have hsum0' : v r Tbar ≤ v r (Z0 0) + v r (Z1 0) := by simpa [v2] using hsum0
              rw [hXnr, hYnr, hM_sum r]
              obtain ⟨smin, hsmin⟩ := GameTheory.exists_eq_bundleMin Yn (v r)
              have := hZ1_sum r
              rcases fin3_cover hir hil hrl smin with rfl | rfl | rfl
              · simp only [Yn, assignTriple_apply_i] at hsmin; linarith
              · simp only [Yn, assignTriple_apply_k hir.symm hrl] at hsmin; linarith
              · simp only [Yn, assignTriple_apply_j hil.symm] at hsmin; linarith
            · rw [htl]; simp only [Cn, ↓reduceIte]
              have hXnl : Xn l = Z0 1 := assignTriple_apply_k hil.symm hrl.symm _ _ _
              have hYnl : Yn l = Z1 1 := assignTriple_apply_j hil.symm _ _ _
              have hmax_ge :=
                le_max_right (GameTheory.bundleMin Mi (v l)) (GameTheory.bundleMin Xn (v l))
              have hsum1' : v l Tbar ≤ v l (Z0 1) + v l (Z1 1) := by simpa [v2] using hsum1
              rw [hXnl, hYnl, hM_sum l]
              obtain ⟨smin, hsmin⟩ := GameTheory.exists_eq_bundleMin Xn (v l)
              have := hZ0_sum l
              rcases fin3_cover hir hil hrl smin with rfl | rfl | rfl
              · simp only [Xn, assignTriple_apply_i] at hsmin; linarith
              · simp only [Xn, assignTriple_apply_j hir.symm] at hsmin; linarith
              · simp only [Xn, assignTriple_apply_k hil.symm hrl.symm] at hsmin; linarith
        -- Check whether Stage 3 triggers for `j`, or for `k`, or neither!
        by_cases htrig_j : min (v j (Rj j)) (v j (Rj k)) < min (v j (Rk j)) (v j (Rk k))
        · have hj_ge_Lk : v j Lk ≤ min (v j (Rk j)) (v j (Rk k)) := by
            have h1 : v j Lk ≤ max (v j B) (v j C) := by
              rcases hZLk with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · exact le_max_right _ _
              · exact le_max_left _ _
            linarith [h1.trans hPj_maxBC, hmin_eq_Pj]
          have hk_ge_Lk : v k Lk ≤ min (v k (Rk j)) (v k (Rk k)) := by
            have h1 : v k Lk ≤ max (v k B) (v k C) := by
              rcases hZLk with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · exact le_max_right _ _
              · exact le_max_left _ _
            rw [min_comm, hmin_eq_Pk]; exact h1.trans hPk_maxBC
          have hj_910 : (9 / 10 - ε) * mmsVal M 3 (v j) ≤ min (v j (Rk j)) (v j (Rk k)) := by
            linarith [h910_eps j hPj_910, hmin_eq_Pj]
          have hk_910 : (9 / 10 - ε) * mmsVal M 3 (v k) ≤ min (v k (Rk j)) (v k (Rk k)) := by
            rw [min_comm, hmin_eq_Pk]; exact h910_eps k hPk_910
          exact hstage3_fix j k hij hik hjk Pk1 Pk2 Zk Lk Rk hZLk hPk_pair hRki hRk_cases
            hj_ge_Lk hk_ge_Lk hj_910 hk_910
        · by_cases htrig_k : min (v k (Rk k)) (v k (Rk j)) < min (v k (Rj k)) (v k (Rj j))
          · have hk_ge_Lj : v k Lj ≤ min (v k (Rj k)) (v k (Rj j)) := by
              have h1 : v k Lj ≤ max (v k B) (v k C) := by
                rcases hZLj with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
                · exact le_max_right _ _
                · exact le_max_left _ _
              linarith [h1.trans hPk_maxBC, hmin_eq_Pk]
            have hj_ge_Lj : v j Lj ≤ min (v j (Rj k)) (v j (Rj j)) := by
              have h1 : v j Lj ≤ max (v j B) (v j C) := by
                rcases hZLj with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
                · exact le_max_right _ _
                · exact le_max_left _ _
              rw [min_comm, hmin_eq_Pj]; exact h1.trans hPj_maxBC
            have hk_910 : (9 / 10 - ε) * mmsVal M 3 (v k) ≤ min (v k (Rj k)) (v k (Rj j)) := by
              linarith [h910_eps k hPk_910, hmin_eq_Pk]
            have hj_910 : (9 / 10 - ε) * mmsVal M 3 (v j) ≤ min (v j (Rj k)) (v j (Rj j)) := by
              rw [min_comm, hmin_eq_Pj]; exact h910_eps j hPj_910
            exact hstage3_fix k j hik hij hjk.symm Pj1 Pj2 Zj Lj Rj hZLj hPj_pair hRji hRj_cases
              hk_ge_Lj hj_ge_Lj hk_910 hj_910
          · -- Neither triggers Stage 3: keep `(Rj, Rk)` with `Ci j = Rk` and `Ci k = Rj`!
            push Not at htrig_j htrig_k
            let Ci : Fin 3 → Fin 3 → Set α := fun t ↦ if t = j then Rk else Rj
            have hRji_bm : GameTheory.bundleMin Mi (v i) ≤ v i (Rj i) := by
              rw [hRji]; rcases hZLj with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · exact GameTheory.bundleMin_le Mi (v i) sC
              · exact GameTheory.bundleMin_le Mi (v i) sB
            have hRki_bm : GameTheory.bundleMin Mi (v i) ≤ v i (Rk i) := by
              rw [hRki]; rcases hZLk with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · exact GameTheory.bundleMin_le Mi (v i) sC
              · exact GameTheory.bundleMin_le Mi (v i) sB
            have hCij : Ci j = Rk := by simp [Ci]
            have hCik : Ci k = Rj := by
              dsimp only [Ci]; exact ite_eq_right_iff.mpr fun h ↦ (hjk.symm h).elim
            refine ⟨Rj, Rk, Ci, hRj_alloc, hRk_alloc, hRj_spec, hRk_spec, hRji_bm, hRki_bm,
              fun t ht ↦ ?_, fun t ht ↦ ?_⟩
            · rcases hcover t ht with rfl | rfl
              · exact Or.inr (by rw [hCij]; exact hRk_safe)
              · exact Or.inr (by rw [hCik]; exact hRj_safe)
            · rcases hcover t ht with rfl | rfl
              · rw [hCij]
                have hsum : v j (Rk i) + v j (Rk j) + v j (Rk k) = v j M := by
                  have hs := ((hv j).sum_of_isAllocationOn hRk_alloc hM).symm
                  rw [← Equiv.sum_comp (perm3 hij hik hjk).symm (fun s ↦ v j (Rk s)),
                    Fin.sum_univ_three] at hs
                  simpa using hs
                have hRj_ge_Rkk : v j (Rk k) ≤ v j (Rj j) := by
                  have hmin_rk : min (v j (Rk j)) (v j (Rk k)) = v j (Rk k) := min_eq_right hRk_le
                  rw [hmin_rk] at htrig_j
                  exact htrig_j.trans (min_le_left _ _)
                have hRj_ge_Rki : v j (Rk i) ≤ v j (Rj j) := by
                  have h1 : v j Lk ≤ max (v j B) (v j C) := by
                    rcases hZLk with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
                    · exact le_max_right _ _
                    · exact le_max_left _ _
                  rw [hRki]; exact (h1.trans hPj_maxBC).trans hRj_min
                have hmax_ge := le_max_right (GameTheory.bundleMin Mi (v j))
                  (GameTheory.bundleMin Rk (v j))
                obtain ⟨smin, hsmin⟩ := GameTheory.exists_eq_bundleMin Rk (v j)
                rcases fin3_cover hij hik hjk smin with rfl | rfl | rfl <;> linarith
              · rw [hCik]
                have hsum : v k (Rj i) + v k (Rj j) + v k (Rj k) = v k M := by
                  have hs := ((hv k).sum_of_isAllocationOn hRj_alloc hM).symm
                  rw [← Equiv.sum_comp (perm3 hij hik hjk).symm (fun s ↦ v k (Rj s)),
                    Fin.sum_univ_three] at hs
                  simpa using hs
                have hRk_ge_Rjj : v k (Rj j) ≤ v k (Rk k) := by
                  have hmin_rj : min (v k (Rj k)) (v k (Rj j)) = v k (Rj j) := min_eq_right hRj_le
                  rw [hmin_rj] at htrig_k
                  exact htrig_k.trans (min_le_left _ _)
                have hRk_ge_Rji : v k (Rj i) ≤ v k (Rk k) := by
                  have h1 : v k Lj ≤ max (v k B) (v k C) := by
                    rcases hZLj with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
                    · exact le_max_right _ _
                    · exact le_max_left _ _
                  rw [hRji]; exact (h1.trans hPk_maxBC).trans hRk_min
                have hmax_ge := le_max_right (GameTheory.bundleMin Mi (v k))
                  (GameTheory.bundleMin Rj (v k))
                obtain ⟨smin, hsmin⟩ := GameTheory.exists_eq_bundleMin Rj (v k)
                rcases fin3_cover hij hik hjk smin with rfl | rfl | rfl <;> linarith

end StagesOneToThree

/-! ## Stages 4 & 5: Two Adoption Rounds and Theorem 5.1 (`thm:bobw-poly`) -/

section StagesFourFiveAndMain

/-- Stages 4 & 5 (Observation D.1, Lemma D.2, Lemma D.3):
Given the Stage 1 cross-evaluated partitions `Minit` and the Stage 3 allocations `(X3, Y3)` and
certificates `C3`, executing two adoption rounds produces 6 allocations `(X5, Y5)` whose uniform
lottery is **exactly** ex-ante proportional and satisfies `PolyExPostSpec M v ε` on every
realization. -/
theorem stages_four_five_exact_prop {M : Set α} (hM : M.Finite)
    {v : Fin 3 → Set α → ℝ} (hv : ∀ i, GameTheory.IsAdditiveOn M (v i))
    (hnn : ∀ i, GameTheory.IsNonnegOn M (v i)) {ε : ℝ}
    {Minit X3 Y3 : Fin 3 → Fin 3 → Set α}
    {C3 : Fin 3 → Fin 3 → Fin 3 → Set α}
    (hStage1 : ∀ i r, GameTheory.bundleMin (Minit r) (v i) ≤ GameTheory.bundleMin (Minit i) (v i))
    (hStage1_mms : ∀ i, (1 - ε) * mmsVal M 3 (v i) ≤ GameTheory.bundleMin (Minit i) (v i))
    (hX3_alloc : ∀ i, GameTheory.IsAllocationOn M (X3 i))
    (hY3_alloc : ∀ i, GameTheory.IsAllocationOn M (Y3 i))
    (hX3_spec : ∀ i, PolyExPostSpec M v ε (X3 i))
    (hY3_spec : ∀ i, PolyExPostSpec M v ε (Y3 i))
    (hX3_div : ∀ i, GameTheory.bundleMin (Minit i) (v i) ≤ v i (X3 i i))
    (hY3_div : ∀ i, GameTheory.bundleMin (Minit i) (v i) ≤ v i (Y3 i i))
    (hC3_safe : ∀ i t, t ≠ i →
      GameTheory.bundleMin (C3 i t) (v t) ≤ GameTheory.bundleMin (Minit i) (v t) ∨
      IsAdoptionSafe M v ε (C3 i t) t)
    (hC3_sum : ∀ i t, t ≠ i →
      v t M - max (GameTheory.bundleMin (Minit i) (v t)) (GameTheory.bundleMin (C3 i t) (v t)) ≤
        v t (X3 i t) + v t (Y3 i t)) :
    ∃ μ : RandomizedAllocation M 3,
      μ.supportSize = 6 ∧
      IsExAnteProp μ v ∧
      (∀ t, PolyExPostSpec M v ε (μ.alloc t)) := by
  -- Stage 4: each agent `k` checks her two Stage-3 certificates `{C3 r k | r ≠ k}`.
  have hstage4_agent : ∀ k : Fin 3,
      ∃ (X4k Y4k : Fin 3 → Set α) (C4k : Fin 3 → Fin 3 → Set α) (ad4k : Bool),
        GameTheory.IsAllocationOn M X4k ∧
        GameTheory.IsAllocationOn M Y4k ∧
        PolyExPostSpec M v ε X4k ∧
        PolyExPostSpec M v ε Y4k ∧
        min (v k (X3 k k)) (v k (Y3 k k)) ≤ min (v k (X4k k)) (v k (Y4k k)) ∧
        (∀ r, r ≠ k → GameTheory.bundleMin (C3 r k) (v k) ≤ min (v k (X4k k)) (v k (Y4k k))) ∧
        (ad4k = false → X4k = X3 k ∧ Y4k = Y3 k ∧ C4k = C3 k) ∧
        (ad4k = true →
          (∀ t, C4k t = X4k) ∧
          (∀ t, IsAdoptionSafe M v ε X4k t) ∧
          (∀ r, r ≠ k → v r M - GameTheory.bundleMin X4k (v r) ≤ v r (X4k r) + v r (Y4k r)) ∧
          GameTheory.bundleMin X4k (v k) ≤ min (v k (X4k k)) (v k (Y4k k))) := by
    intro k
    let r1 := other1 k
    let r2 := other2 k
    obtain ⟨hkr1, hkr2, _⟩ := other_distinct k
    have hcov : ∀ r, r ≠ k → r = r1 ∨ r = r2 := other_cover k
    let bestR : Fin 3 :=
      if GameTheory.bundleMin (C3 r2 k) (v k) ≤ GameTheory.bundleMin (C3 r1 k) (v k) then r1 else r2
    have hbest_ne : bestR ≠ k := by
      dsimp only [bestR]; split_ifs
      · exact hkr1.symm
      · exact hkr2.symm
    have hbest_max : ∀ r, r ≠ k →
        GameTheory.bundleMin (C3 r k) (v k) ≤ GameTheory.bundleMin (C3 bestR k) (v k) := by
      intro r hr
      rcases hcov r hr with rfl | rfl <;> dsimp only [bestR] <;> split_ifs with h
      · exact le_rfl
      · exact le_of_not_ge h
      · exact h
      · exact le_rfl
    set S := C3 bestR k
    set cur := min (v k (X3 k k)) (v k (Y3 k k))
    by_cases hlt : cur < GameTheory.bundleMin S (v k)
    · -- Adopt `S`!
      have hcur_ge_Minit : GameTheory.bundleMin (Minit bestR) (v k) ≤ cur :=
        (hStage1 k bestR).trans (le_min (hX3_div k) (hY3_div k))
      have hS_safe : IsAdoptionSafe M v ε S k := by
        rcases hC3_safe bestR k hbest_ne.symm with hle | hsafe
        · exact (not_lt_of_ge (hle.trans hcur_ge_Minit) hlt).elim
        · exact hsafe
      have hS_mms : (1 - ε) * mmsVal M 3 (v k) ≤ GameTheory.bundleMin S (v k) :=
        (hStage1_mms k).trans ((le_min (hX3_div k) (hY3_div k)).trans (le_of_lt hlt))
      obtain ⟨Xk, Yk, eX, _, hXk_eq, _, hXk_a, hYk_a, hXk_s, hYk_s,
        hXk_k, hYk_k, htot, hXk_safe, _⟩ :=
        adoption_construct_spec hM hv hnn k hS_safe hS_mms
      have hbm_Xk : ∀ t, GameTheory.bundleMin Xk (v t) = GameTheory.bundleMin S (v t) := fun t ↦ by
        rw [hXk_eq]; exact bundleMin_comp_equiv eX (v t)
      refine ⟨Xk, Yk, fun _ ↦ Xk, true, hXk_a, hYk_a, hXk_s, hYk_s,
        (le_of_lt hlt).trans (le_min hXk_k hYk_k),
        fun r hr ↦ (hbest_max r hr).trans (le_min hXk_k hYk_k),
        fun h ↦ by simp at h, fun _ ↦ ⟨fun _ ↦ rfl, hXk_safe,
          fun r hr ↦ by rw [hbm_Xk r]; exact htot r hr,
          by rw [hbm_Xk k]; exact le_min hXk_k hYk_k⟩⟩
    · push Not at hlt
      exact ⟨X3 k, Y3 k, C3 k, false, hX3_alloc k, hY3_alloc k, hX3_spec k, hY3_spec k,
        le_rfl, fun r hr ↦ (hbest_max r hr).trans hlt, fun _ ↦ ⟨rfl, rfl, rfl⟩,
        fun h ↦ by simp at h⟩
  choose X4 Y4 C4 ad4 hX4_a hY4_a hX4_s hY4_s h4_mono h4_dom3 h4_false h4_true using hstage4_agent
  -- Stage 5: each agent `k` checks her two Stage-4 certificates `{C4 r k | r ≠ k}`.
  have hstage5_agent : ∀ k : Fin 3,
      ∃ (X5k Y5k : Fin 3 → Set α) (ad5k : Bool) (src5k : Fin 3),
        GameTheory.IsAllocationOn M X5k ∧
        GameTheory.IsAllocationOn M Y5k ∧
        PolyExPostSpec M v ε X5k ∧
        PolyExPostSpec M v ε Y5k ∧
        min (v k (X4 k k)) (v k (Y4 k k)) ≤ min (v k (X5k k)) (v k (Y5k k)) ∧
        (∀ r, r ≠ k → GameTheory.bundleMin (C4 r k) (v k) ≤ min (v k (X5k k)) (v k (Y5k k))) ∧
        (ad5k = false → X5k = X4 k ∧ Y5k = Y4 k) ∧
        (ad5k = true →
          src5k ≠ k ∧ ad4 src5k = true ∧
          ∀ r, r ≠ k →
            v r M - GameTheory.bundleMin (X4 src5k) (v r) ≤ v r (X5k r) + v r (Y5k r)) := by
    intro k
    let r1 := other1 k
    let r2 := other2 k
    obtain ⟨hkr1, hkr2, _⟩ := other_distinct k
    have hcov : ∀ r, r ≠ k → r = r1 ∨ r = r2 := other_cover k
    let bestR : Fin 3 :=
      if GameTheory.bundleMin (C4 r2 k) (v k) ≤ GameTheory.bundleMin (C4 r1 k) (v k) then r1 else r2
    have hbest_ne : bestR ≠ k := by
      dsimp only [bestR]; split_ifs
      · exact hkr1.symm
      · exact hkr2.symm
    have hbest_max : ∀ r, r ≠ k →
        GameTheory.bundleMin (C4 r k) (v k) ≤ GameTheory.bundleMin (C4 bestR k) (v k) := by
      intro r hr
      rcases hcov r hr with rfl | rfl <;> dsimp only [bestR] <;> split_ifs with h
      · exact le_rfl
      · exact le_of_not_ge h
      · exact h
      · exact le_rfl
    set S := C4 bestR k
    set cur := min (v k (X4 k k)) (v k (Y4 k k))
    by_cases hlt : cur < GameTheory.bundleMin S (v k)
    · -- Observation D.1: `bestR` MUST have adopted in Stage 4!
      have had4_best : ad4 bestR = true := by
        cases h : ad4 bestR
        · exfalso
          have hCeq : C4 bestR = C3 bestR := (h4_false bestR h).2.2
          have hle := h4_dom3 k bestR hbest_ne
          rw [← hCeq] at hle
          exact not_lt_of_ge hle hlt
        · rfl
      have hS_eq : S = X4 bestR := (h4_true bestR had4_best).1 k
      have hS_safe : IsAdoptionSafe M v ε S k := by
        rw [hS_eq]; exact (h4_true bestR had4_best).2.1 k
      have hS_mms : (1 - ε) * mmsVal M 3 (v k) ≤ GameTheory.bundleMin S (v k) :=
        (hStage1_mms k).trans ((le_min (hX3_div k) (hY3_div k)).trans
          ((h4_mono k).trans (le_of_lt hlt)))
      obtain ⟨Xk, Yk, _, _, _, _, hXk_a, hYk_a, hXk_s, hYk_s, hXk_k, hYk_k, htot, _, _⟩ :=
        adoption_construct_spec hM hv hnn k hS_safe hS_mms
      refine ⟨Xk, Yk, true, bestR, hXk_a, hYk_a, hXk_s, hYk_s,
        (le_of_lt hlt).trans (le_min hXk_k hYk_k),
        fun r hr ↦ (hbest_max r hr).trans (le_min hXk_k hYk_k),
        fun h ↦ by simp at h,
        fun _ ↦ ⟨hbest_ne, had4_best, fun r hr ↦ by rw [← hS_eq]; exact htot r hr⟩⟩
    · push Not at hlt
      exact ⟨X4 k, Y4 k, false, k, hX4_a k, hY4_a k, hX4_s k, hY4_s k,
        le_rfl, fun r hr ↦ (hbest_max r hr).trans hlt, fun _ ↦ ⟨rfl, rfl⟩,
        fun h ↦ by simp at h⟩
  choose X5 Y5 ad5 src5 hX5_a hY5_a hX5_s hY5_s h5_mono h5_dom4 h5_false h5_true using hstage5_agent
  -- Lemma D.3 (`lem:two-copy-prop`): verify exact ex-ante proportionality!
  have hpair_prop : ∀ k l : Fin 3, l ≠ k →
      v k M - min (v k (X5 k k)) (v k (Y5 k k)) ≤ v k (X5 l k) + v k (Y5 l k) := by
    intro k l hlk
    set val_k := min (v k (X5 k k)) (v k (Y5 k k))
    have hval_ge_4 : min (v k (X4 k k)) (v k (Y4 k k)) ≤ val_k := h5_mono k
    have hval_ge_3 : min (v k (X3 k k)) (v k (Y3 k k)) ≤ val_k := (h4_mono k).trans hval_ge_4
    cases had5l : ad5 l
    · obtain ⟨hX5l, hY5l⟩ := h5_false l had5l
      rw [hX5l, hY5l]
      cases had4l : ad4 l
      · -- Neither Stage 4 nor Stage 5 modified `l`: use Stage 3 bound + Stage 1 & Stage 4!
        obtain ⟨hX4l, hY4l, _⟩ := h4_false l had4l
        rw [hX4l, hY4l]
        have h1 : GameTheory.bundleMin (Minit l) (v k) ≤ val_k :=
          (hStage1 k l).trans ((le_min (hX3_div k) (hY3_div k)).trans hval_ge_3)
        have h2 : GameTheory.bundleMin (C3 l k) (v k) ≤ val_k :=
          (h4_dom3 k l hlk).trans hval_ge_4
        have hsum := hC3_sum l k hlk.symm
        have hmax : max (GameTheory.bundleMin (Minit l) (v k))
            (GameTheory.bundleMin (C3 l k) (v k)) ≤ val_k := max_le h1 h2
        linarith
      · -- `l` adopted in Stage 4 (not Stage 5): `k` saw `C4 l k = X4 l` in Stage 5!
        obtain ⟨hC4l, _, htot4l, _⟩ := h4_true l had4l
        have hbm : GameTheory.bundleMin (X4 l) (v k) ≤ val_k := by
          rw [← hC4l k]; exact h5_dom4 k l hlk
        linarith [htot4l k hlk.symm]
    · -- `l` adopted `X4 (src5 l)` in Stage 5, where `src5 l ≠ l` adopted in Stage 4!
      obtain ⟨hsrc_ne, had4_src, htot5l⟩ := h5_true l had5l
      have hbm : GameTheory.bundleMin (X4 (src5 l)) (v k) ≤ val_k := by
        by_cases hsk : src5 l = k
        · rw [hsk]
          exact ((h4_true k (hsk ▸ had4_src)).2.2.2).trans hval_ge_4
        · have hC4src := (h4_true (src5 l) had4_src).1 k
          rw [← hC4src]; exact h5_dom4 k (src5 l) hsk
      linarith [htot5l k hlk.symm]
  -- Assemble the 6-allocation uniform lottery!
  let allocs' : Fin 6 → (Fin 3 → Set α) := ![X5 0, Y5 0, X5 1, Y5 1, X5 2, Y5 2]
  have hallocs : ∀ t : Fin 6, GameTheory.IsAllocationOn M (allocs' t) := fun t ↦ by
    fin_cases t <;> first | exact hX5_a _ | exact hY5_a _
  let μ := uniformLottery (k := 6) allocs' hallocs
  refine ⟨μ, by simp [μ], ?_, ?_⟩
  · rw [isExAnteProp_iff]; intro k
    rw [propShare_def, uniformLottery_expectedVal, Fin.sum_univ_six]
    dsimp only [allocs', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    have hself : 2 * min (v k (X5 k k)) (v k (Y5 k k)) ≤ v k (X5 k k) + v k (Y5 k k) := by
      have := min_le_left (v k (X5 k k)) (v k (Y5 k k))
      have := min_le_right (v k (X5 k k)) (v k (Y5 k k))
      linarith
    fin_cases k
    · simp only [Fin.zero_eta] at hself ⊢
      linarith [hpair_prop 0 1 (by decide), hpair_prop 0 2 (by decide), hself]
    · simp only [Fin.mk_one] at hself ⊢
      linarith [hpair_prop 1 0 (by decide), hpair_prop 1 2 (by decide), hself]
    · simp only [Fin.reduceFinMk] at hself ⊢
      linarith [hpair_prop 2 0 (by decide), hpair_prop 2 1 (by decide), hself]
  · rw [uniformLottery_forall_alloc]; intro t
    fin_cases t <;> first | exact hX5_s _ | exact hY5_s _

/-- Theorem 5.1 (`thm:bobw-poly`, Polynomial-time BoBW for three agents):
For any `ε > 0` and any 3 agents with additive nonnegative valuations over a finite set `M`,
the 5-stage polynomial-time FPTAS (instantiated unconditionally with the 3-agent and 2-agent
MMS FPTAS from `FPTAS.lean` and Algorithm 4 from `TwoAgents.lean`) computes a uniform randomized
allocation `μ` of support size 6 such that:
1. `μ` is **exactly** ex-ante proportional,
2. every allocation in the support satisfies `PolyExPostSpec M v ε`:
   - one agent is EFX-satisfied and receives `≥ PROP`,
   - one agent receives `≥ (9 / 10 - ε) * MMS` and is EFX-satisfied, OR receives `≥ (1 - ε) * MMS`,
   - one agent receives `≥ (1 - ε) * MMS`,
3. hence every realized allocation is `(1 - ε)`-IMMX and `(9 / 10 - ε)`-MMS. -/
theorem theorem_three_agents_poly_bobw {M : Set α} (hM : M.Finite)
    {v : Fin 3 → Set α → ℝ} (hv : ∀ i, GameTheory.IsAdditiveOn M (v i))
    (hnn : ∀ i, GameTheory.IsNonnegOn M (v i)) {ε : ℝ} (hε : 0 < ε) :
    ∃ μ : RandomizedAllocation M 3,
      μ.supportSize = 6 ∧
      IsExAnteProp μ v ∧
      (∀ t, PolyExPostSpec M v ε (μ.alloc t)) ∧
      (∀ t, IsAlphaIMMX M 3 v (μ.alloc t) (1 - ε)) ∧
      (∀ t, IsAlphaMMS M v (μ.alloc t) (9 / 10 - ε)) := by
  set δ := min ε (1 / 10 : ℝ)
  have hδ_pos : 0 < δ := lt_min hε (by norm_num)
  have hδ0 : 0 ≤ δ := le_of_lt hδ_pos
  have hδ1 : δ ≤ 1 := (min_le_right _ _).trans (by norm_num)
  have hδ_ε : δ ≤ ε := min_le_left _ _
  have hδ_10 : δ ≤ 1 / 10 := min_le_right _ _
  -- Stage 1: compute `(1 - δ)`-MMS 3-partitions via `exists_fptas_mms3` and cross-evaluate.
  have hraw : ∀ i : Fin 3, ∃ P : Fin 3 → Set α,
      GameTheory.IsAllocationOn M P ∧
      (1 - δ) * mmsVal M 3 (v i) ≤ GameTheory.bundleMin P (v i) := fun i ↦ by
    obtain ⟨P, hP, hbm⟩ := exists_fptas_mms3 hM (hv i) (hnn i) hδ_pos
    exact ⟨P, hP, GameTheory.le_bundleMin_iff.mpr hbm⟩
  choose Praw hPraw_alloc hPraw_mms using hraw
  have hstage1_pick : ∀ i : Fin 3, ∃ r : Fin 3,
      ∀ s : Fin 3, GameTheory.bundleMin (Praw s) (v i) ≤ GameTheory.bundleMin (Praw r) (v i) := by
    intro i
    obtain ⟨r, _, hr⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin 3))
      (fun s ↦ GameTheory.bundleMin (Praw s) (v i)) ⟨0, Finset.mem_univ 0⟩
    exact ⟨r, fun s ↦ hr s (Finset.mem_univ s)⟩
  choose bestIdx hbestIdx using hstage1_pick
  let Minit : Fin 3 → Fin 3 → Set α := fun i ↦ Praw (bestIdx i)
  have hMinit_alloc : ∀ i, GameTheory.IsAllocationOn M (Minit i) := fun i ↦ hPraw_alloc (bestIdx i)
  have hStage1 : ∀ i r,
      GameTheory.bundleMin (Minit r) (v i) ≤ GameTheory.bundleMin (Minit i) (v i) :=
    fun i r ↦ hbestIdx i (bestIdx r)
  have hStage1_δ : ∀ i, (1 - δ) * mmsVal M 3 (v i) ≤ GameTheory.bundleMin (Minit i) (v i) :=
    fun i ↦ (hPraw_mms i).trans (hbestIdx i i)
  have hStage1_ε : ∀ i,
      (1 - ε) * mmsVal M 3 (v i) ≤ GameTheory.bundleMin (Minit i) (v i) := fun i ↦ by
    have h1 := hStage1_δ i
    have hm_nn := mmsVal_nonneg hM 3 (hv i) (hnn i)
    nlinarith
  -- 2-agent MMS FPTAS oracle for Stage 2.
  have h2oracle : ∀ (l : Fin 3) (S : Set α), S ⊆ M →
      ∃ X Y : Set α, GameTheory.IsAllocationOn S (pairAlloc X Y) ∧
        (1 - δ) * mmsVal S 2 (v l) ≤ min (v l X) (v l Y) := by
    intro l S hSM
    obtain ⟨Q, hQ, hbm⟩ := exists_fptas_mms2 (hM.subset hSM) ((hv l).mono hSM)
      (GameTheory.isNonnegOn_iff.mpr fun g hg ↦ GameTheory.isNonnegOn_iff.mp (hnn l) g (hSM hg))
      hδ_pos
    refine ⟨Q 0, Q 1, ?_, ?_⟩
    · have hp : pairAlloc (Q 0) (Q 1) = Q := by funext s; fin_cases s <;> simp
      rwa [hp]
    · exact le_min (hbm 0) (hbm 1)
  -- Stages 2 & 3 for each divider `i : Fin 3`.
  have hs23 : ∀ i : Fin 3, ∃ (Xi Yi : Fin 3 → Set α) (Ci : Fin 3 → Fin 3 → Set α),
      GameTheory.IsAllocationOn M Xi ∧
      GameTheory.IsAllocationOn M Yi ∧
      PolyExPostSpec M v ε Xi ∧
      PolyExPostSpec M v ε Yi ∧
      GameTheory.bundleMin (Minit i) (v i) ≤ v i (Xi i) ∧
      GameTheory.bundleMin (Minit i) (v i) ≤ v i (Yi i) ∧
      (∀ t : Fin 3, t ≠ i →
        GameTheory.bundleMin (Ci t) (v t) ≤ GameTheory.bundleMin (Minit i) (v t) ∨
        IsAdoptionSafe M v ε (Ci t) t) ∧
      (∀ t : Fin 3, t ≠ i →
        v t M - max (GameTheory.bundleMin (Minit i) (v t)) (GameTheory.bundleMin (Ci t) (v t)) ≤
          v t (Xi t) + v t (Yi t)) :=
    fun i ↦ stages_two_three_divider hM hv hnn hδ0 hδ1 hδ_ε hδ_10 i
      (hMinit_alloc i) (hStage1_δ i) h2oracle
  choose X3 Y3 C3 hX3_a hY3_a hX3_s hY3_s hX3_d hY3_d hC3_safe hC3_sum using hs23
  -- Stages 4 & 5!
  obtain ⟨μ, hsup, hprop, hspec⟩ :=
    stages_four_five_exact_prop hM hv hnn hStage1 hStage1_ε hX3_a hY3_a hX3_s hY3_s
      hX3_d hY3_d hC3_safe hC3_sum
  refine ⟨μ, hsup, hprop, hspec, ?_, ?_⟩
  · intro t
    exact (polyExPostSpec_implies_immx_and_mms hM hv hnn (le_of_lt hε) (hspec t)).1
  · intro t
    exact (polyExPostSpec_implies_immx_and_mms hM hv hnn (le_of_lt hε) (hspec t)).2

end StagesFourFiveAndMain

end Papers.arxiv_2602_14668
