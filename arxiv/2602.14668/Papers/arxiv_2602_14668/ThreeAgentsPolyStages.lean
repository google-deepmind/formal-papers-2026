/-
Copyright (c) 2026 Gefen Frosh. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gefen Frosh
-/
module

public import Papers.arxiv_2602_14668.Defs
public import Papers.arxiv_2602_14668.TwoAgents
public import Papers.arxiv_2602_14668.ThreeAgentsCore

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Three-Agent Polynomial-Time BoBW: Adoption Primitive & Stages 2–3

Core explicit constructions for Section 5 and Appendix D of arXiv:2602.14668v2:
- `PolyGoodFor`, `PolyExPostSpec`, `IsAdoptionSafe`
- Explicit adoption permutation construction `adoptionConstruct` and its specification
  `adoptionConstruct_spec` (Observation D.1 & Lemma D.2)
- Explicit Stage 3 cut-and-choose repair `stage3FixPair` using `twoAgentBoBWEfxPair`
- Explicit Stage 2–3 per-divider algorithm `stage23DividerRun` and its specification
  `stage23DividerRun_spec` (Lemma D.1)
-/

public section

open scoped BigOperators

namespace Papers.arxiv_2602_14668

variable {α : Type*}

/-! ## Ex-Post Specification & Explicit Adoption Primitive -/

section PolySpecsAndAdoption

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
  have hcover := fin3_cover hcs hcd hsd
  have hmms_nn : ∀ i, 0 ≤ mmsVal M 3 (v i) := fun i ↦ mmsVal_nonneg hM 3 (hv i) (hnn i)
  have hmms_le : ∀ i, mmsVal M 3 (v i) ≤ propShare M 3 (v i) :=
    fun i ↦ mmsVal_le_propShare hM 3 (hv i)
  refine ⟨?_, ?_⟩
  · rw [isAlphaIMMX_iff]; intro i
    rcases hcover i with rfl | rfl | rfl
    · exact Or.inr hefx_c
    · rcases hgood_s with hm | ⟨he, _⟩; exacts [Or.inl hm, Or.inr he]
    · exact Or.inl hmms_d
  · rw [isAlphaMMS_iff]; intro i
    rcases hcover i with rfl | rfl | rfl
    · have := hmms_nn i; have := hmms_le i; nlinarith
    · rcases hgood_s with hm | ⟨_, h9⟩
      · have := hmms_nn i; nlinarith
      · exact h9
    · have := hmms_nn i; nlinarith

/-- `PolyGoodFor` is upward-closed in bundle value within the same 3-partition `P`. -/
lemma polyGoodFor_of_le {M : Set α} (hM : M.Finite) {v : Set α → ℝ}
    (hv : GameTheory.IsAdditiveOn M v) (hnn : GameTheory.IsNonnegOn M v) {ε : ℝ}
    {P : Fin 3 → Set α} (hP : GameTheory.IsAllocationOn M P) {s1 s2 : Fin 3}
    (hgood : PolyGoodFor M v ε P s1) (hle : v (P s1) ≤ v (P s2)) :
    PolyGoodFor M v ε P s2 := by
  rcases hgood with hm | ⟨hefx, h9⟩
  · exact Or.inl (hm.trans hle)
  · refine Or.inr ⟨?_, h9.trans hle⟩
    rw [isEFXSatisfied_iff]; intro k hk
    by_cases hks1 : k = s1
    · subst hks1; exact efxDominates_of_le hM hv hnn (hP.subset k) hle
    · rw [efxDominates_iff]; intro g hg
      exact (efxDominates_iff.mp ((isEFXSatisfied_iff.mp hefx) k hks1) g hg).trans hle

/-- `PolyGoodFor` is invariant under permuting the 3 bundles of `P`. -/
lemma polyGoodFor_comp_equiv {M : Set α} {v : Set α → ℝ} {ε : ℝ}
    {P : Fin 3 → Set α} (e : Fin 3 ≃ Fin 3) (s : Fin 3) :
    PolyGoodFor M v ε (P ∘ e) s ↔ PolyGoodFor M v ε P (e s) := by
  unfold PolyGoodFor
  refine or_congr Iff.rfl (and_congr ?_ Iff.rfl)
  simp only [isEFXSatisfied_iff, Function.comp_apply]
  exact ⟨fun h k hk ↦ by simpa using h (e.symm k) (fun heq ↦ hk (by simpa using congrArg e heq)),
    fun h k hk ↦ h (e k) (e.injective.ne hk)⟩

/-- Observation D.1 (`obs:adoption-no-new`) helper: permuting the slots of a 3-allocation preserves
`bundleMin` for every valuation `v`. -/
lemma bundleMin_comp_equiv {P : Fin 3 → Set α} (e : Fin 3 ≃ Fin 3) (v : Set α → ℝ) :
    GameTheory.bundleMin (P ∘ e) v = GameTheory.bundleMin P v := by
  apply le_antisymm
  · rw [GameTheory.le_bundleMin_iff]; intro s
    simpa using GameTheory.bundleMin_le (P ∘ e) v (e.symm s)
  · rw [GameTheory.le_bundleMin_iff]; intro s
    exact GameTheory.bundleMin_le P v (e s)

/-- A 3-partition `P` of `M` is adoption-safe for adopter `k` if every non-adopter `r ≠ k` has at
least two distinct bundles in `P` satisfying `PolyGoodFor M (v r) ε P`. -/
def IsAdoptionSafe (M : Set α) (v : Fin 3 → Set α → ℝ) (ε : ℝ)
    (P : Fin 3 → Set α) (k : Fin 3) : Prop :=
  GameTheory.IsAllocationOn M P ∧
  ∀ r : Fin 3, r ≠ k → ∃ s1 s2 : Fin 3, s1 ≠ s2 ∧
    PolyGoodFor M (v r) ε P s1 ∧ PolyGoodFor M (v r) ε P s2

/-- Explicit sequential-picking permutation of `S` for order `(a, b, k)`:
agent `a` takes `topSlot (v a) S`, agent `b` takes the better of the remaining two slots,
and adopter `k` receives the third slot. -/
noncomputable def adoptionPickPerm (v : Fin 3 → Set α → ℝ) (a b k : Fin 3)
    (hab : a ≠ b) (hak : a ≠ k) (hbk : b ≠ k) (S : Fin 3 → Set α) : Fin 3 ≃ Fin 3 :=
  open scoped Classical in
  let sa := topSlot (v a) S
  let s1 := other1 sa
  let s2 := other2 sa
  let hdis := other_distinct sa
  if v b (S s2) ≤ v b (S s1) then
    (perm3 hab hak hbk).trans (perm3 hdis.1 hdis.2.1 hdis.2.2).symm
  else
    (perm3 hab hak hbk).trans (perm3 hdis.2.1 hdis.1 hdis.2.2.symm).symm

/-- Output of the explicit adoption construction (`adoptionConstruct`). -/
structure AdoptionResult (α : Type*) where
  /-- First adopted allocation (`S ∘ eX`). -/
  X : Fin 3 → Set α
  /-- Second adopted allocation (`S ∘ eY`). -/
  Y : Fin 3 → Set α
  /-- Permutation yielding `X` from the adopted partition `S`. -/
  eX : Fin 3 ≃ Fin 3
  /-- Permutation yielding `Y` from the adopted partition `S`. -/
  eY : Fin 3 ≃ Fin 3

/-- Explicit two-permutation adoption construction (Stages 4 & 5, Lemma D.2):
builds `X = S ∘ eX` with order `(other1 k, other2 k, k)` and `Y = S ∘ eY` with order
`(other2 k, other1 k, k)`. -/
noncomputable def adoptionConstruct (v : Fin 3 → Set α → ℝ) (k : Fin 3) (S : Fin 3 → Set α) :
    AdoptionResult α :=
  let j := other1 k
  let i := other2 k
  let h := other_distinct k
  let eX := adoptionPickPerm v j i k h.2.2 h.1.symm h.2.1.symm S
  let eY := adoptionPickPerm v i j k h.2.2.symm h.2.1.symm h.1.symm S
  ⟨S ∘ eX, S ∘ eY, eX, eY⟩

/-- Named post-condition for `adoptionConstruct`. -/
structure AdoptionSpec (M : Set α) (v : Fin 3 → Set α → ℝ) (ε : ℝ) (k : Fin 3)
    (S : Fin 3 → Set α) (res : AdoptionResult α) : Prop where
  eqX : res.X = S ∘ res.eX
  eqY : res.Y = S ∘ res.eY
  allocX : GameTheory.IsAllocationOn M res.X
  allocY : GameTheory.IsAllocationOn M res.Y
  specX : PolyExPostSpec M v ε res.X
  specY : PolyExPostSpec M v ε res.Y
  selfX : GameTheory.bundleMin S (v k) ≤ v k (res.X k)
  selfY : GameTheory.bundleMin S (v k) ≤ v k (res.Y k)
  tot_other : ∀ r : Fin 3, r ≠ k →
    v r M - GameTheory.bundleMin S (v r) ≤ v r (res.X r) + v r (res.Y r)
  safeX : ∀ t : Fin 3, IsAdoptionSafe M v ε res.X t
  safeY : ∀ t : Fin 3, IsAdoptionSafe M v ε res.Y t

private lemma top_prop_of_alloc {M : Set α} (hM : M.Finite) {u : Set α → ℝ}
    (hu : GameTheory.IsAdditiveOn M u) {P : Fin 3 → Set α} (hP : GameTheory.IsAllocationOn M P)
    {s : Fin 3} (hmax : ∀ r, u (P r) ≤ u (P s)) : propShare M 3 u ≤ u (P s) := by
  rw [propShare_def]
  have hsum : u (P 0) + u (P 1) + u (P 2) = u M := by
    simpa [Fin.sum_univ_three, add_assoc] using (hu.sum_of_isAllocationOn hP hM).symm
  linarith [hmax 0, hmax 1, hmax 2]

private lemma top_sum_of_alloc {M : Set α} (hM : M.Finite) {u : Set α → ℝ}
    (hu : GameTheory.IsAdditiveOn M u) {P : Fin 3 → Set α} (hP : GameTheory.IsAllocationOn M P)
    {s : Fin 3} (hmax : ∀ r, u (P r) ≤ u (P s)) :
    u M - GameTheory.bundleMin P u ≤ 2 * u (P s) := by
  have hsum : u (P 0) + u (P 1) + u (P 2) = u M := by
    simpa [Fin.sum_univ_three, add_assoc] using (hu.sum_of_isAllocationOn hP hM).symm
  obtain ⟨smin, hsmin⟩ := GameTheory.exists_eq_bundleMin P u
  fin_cases smin <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] at hsmin
  · linarith [hmax 1, hmax 2]
  · linarith [hmax 0, hmax 2]
  · linarith [hmax 0, hmax 1]

private lemma adoptionPickPerm_spec {M : Set α} (hM : M.Finite)
    {v : Fin 3 → Set α → ℝ} (hv : ∀ i, GameTheory.IsAdditiveOn M (v i))
    (hnn : ∀ i, GameTheory.IsNonnegOn M (v i)) {ε : ℝ}
    {a b k : Fin 3} (hab : a ≠ b) (hak : a ≠ k) (hbk : b ≠ k) {S : Fin 3 → Set α}
    (hsafe : IsAdoptionSafe M v ε S k)
    (hk_mms : (1 - ε) * mmsVal M 3 (v k) ≤ GameTheory.bundleMin S (v k)) :
    let e := adoptionPickPerm v a b k hab hak hbk S
    let W := S ∘ e
    GameTheory.IsAllocationOn M W ∧ PolyExPostSpec M v ε W ∧
      (∀ s, v a (S s) ≤ v a (W a)) ∧ v b (S (e k)) ≤ v b (W b) := by
  classical
  intro e W
  obtain ⟨hS_alloc, hS_good⟩ := hsafe
  let sa := topSlot (v a) S; let s1 := other1 sa; let s2 := other2 sa
  obtain ⟨hs1, hs2, hs12⟩ := other_distinct sa
  have hea : e a = sa := by
    dsimp only [e, adoptionPickPerm]; split_ifs <;> simp [sa]
  have hbe : v b (S (e k)) ≤ v b (S (e b)) := by
    dsimp only [e, adoptionPickPerm]; split_ifs with h
    · simpa [s1, s2] using h
    · simpa [s1, s2] using le_of_not_ge h
  have hW_alloc : GameTheory.IsAllocationOn M W := isAllocationOn_comp_equiv hS_alloc e
  have hWa_top : ∀ s, v a (S s) ≤ v a (W a) := fun s ↦ by
    dsimp only [W, Function.comp_apply]; rw [hea]; exact topSlot_ge (v a) S s
  have hWa_efx : IsEFXSatisfied (v a) W a :=
    top_isEFXSatisfied hM (hv a) (hnn a) hW_alloc fun t ↦ hWa_top (e t)
  have hWa_prop : propShare M 3 (v a) ≤ v a (W a) := by
    dsimp only [W, Function.comp_apply]; rw [hea]
    exact top_prop_of_alloc hM (hv a) hS_alloc (topSlot_ge (v a) S)
  obtain ⟨g1, g2, hg12, hgood1, hgood2⟩ := hS_good b hbk
  have hcov := fin3_cover (e.injective.ne hab) (e.injective.ne hak) (e.injective.ne hbk)
  have hg_avail : ∃ g : Fin 3, (g = e b ∨ g = e k) ∧ PolyGoodFor M (v b) ε S g := by
    rcases hcov g1 with h1 | h1 | h1
    · rcases hcov g2 with h2 | h2 | h2
      · exact (hg12 (h1.trans h2.symm)).elim
      · exact ⟨g2, Or.inl h2, hgood2⟩
      · exact ⟨g2, Or.inr h2, hgood2⟩
    · exact ⟨g1, Or.inl h1, hgood1⟩
    · exact ⟨g1, Or.inr h1, hgood1⟩
  obtain ⟨g, hg_mem, hg_good⟩ := hg_avail
  have hWb_good : PolyGoodFor M (v b) ε W b := (polyGoodFor_comp_equiv e b).mpr <| by
    rcases hg_mem with rfl | rfl
    · exact hg_good
    · exact polyGoodFor_of_le hM (hv b) (hnn b) hS_alloc hg_good hbe
  have hWk_mms : (1 - ε) * mmsVal M 3 (v k) ≤ v k (W k) :=
    hk_mms.trans (GameTheory.bundleMin_le S (v k) (e k))
  exact ⟨hW_alloc, ⟨a, b, k, hab, hak, hbk, hWa_efx, hWa_prop, hWb_good, hWk_mms⟩, hWa_top, hbe⟩

/-- Lemma D.2 (`lem:copy-stage-guarantees`) & Observation D.1 (`obs:adoption-no-new`),
proved directly on the explicit `adoptionConstruct v k S`. -/
theorem adoptionConstruct_spec {M : Set α} (hM : M.Finite)
    {v : Fin 3 → Set α → ℝ} (hv : ∀ i, GameTheory.IsAdditiveOn M (v i))
    (hnn : ∀ i, GameTheory.IsNonnegOn M (v i)) {ε : ℝ}
    (k : Fin 3) {S : Fin 3 → Set α}
    (hsafe : IsAdoptionSafe M v ε S k)
    (hk_mms : (1 - ε) * mmsVal M 3 (v k) ≤ GameTheory.bundleMin S (v k)) :
    AdoptionSpec M v ε k S (adoptionConstruct v k S) := by
  have ⟨hS_alloc, hS_good⟩ := hsafe
  let j := other1 k; let i := other2 k
  obtain ⟨hkj, hki, hji⟩ := other_distinct k
  let res := adoptionConstruct v k S
  obtain ⟨hXa, hXs, hXj_top, hXi_ge⟩ :=
    adoptionPickPerm_spec hM hv hnn hji hkj.symm hki.symm hsafe hk_mms
  obtain ⟨hYa, hYs, hYi_top, hYj_ge⟩ :=
    adoptionPickPerm_spec hM hv hnn hji.symm hki.symm hkj.symm hsafe hk_mms
  have hsafe_all : ∀ (e : Fin 3 ≃ Fin 3) (t : Fin 3), IsAdoptionSafe M v ε (S ∘ e) t :=
    fun e t ↦ ⟨isAllocationOn_comp_equiv hS_alloc e, fun r _ ↦ by
      by_cases hrk : r = k
      · subst hrk
        exact ⟨0, 1, by decide,
          Or.inl (hk_mms.trans (GameTheory.bundleMin_le S (v r) (e 0))),
          Or.inl (hk_mms.trans (GameTheory.bundleMin_le S (v r) (e 1)))⟩
      · obtain ⟨s1, s2, hs12, h1, h2⟩ := hS_good r hrk
        exact ⟨e.symm s1, e.symm s2, e.symm.injective.ne hs12,
          (polyGoodFor_comp_equiv e _).mpr (by simpa using h1),
          (polyGoodFor_comp_equiv e _).mpr (by simpa using h2)⟩⟩
  have hsum_r : ∀ (r a b c : Fin 3), a ≠ b → a ≠ c → b ≠ c →
      v r (S a) + v r (S b) + v r (S c) = v r M := fun r a b c hab hac hbc ↦ by
    have hs := ((hv r).sum_of_isAllocationOn hS_alloc hM).symm
    rw [← Equiv.sum_comp (perm3 hab hac hbc).symm (fun s ↦ v r (S s)), Fin.sum_univ_three] at hs
    simpa using hs
  have htot : ∀ r : Fin 3, r ≠ k →
      v r M - GameTheory.bundleMin S (v r) ≤ v r (res.X r) + v r (res.Y r) := fun r hrk ↦ by
    rcases other_cover k r hrk with rfl | rfl
    · have h1 := res.eY.injective.ne hji.symm
      have h2 := res.eY.injective.ne hki.symm
      have h3 := res.eY.injective.ne hkj.symm
      have hsum := hsum_r j (res.eY i) (res.eY j) (res.eY k) h1 h2 h3
      have htop1 := hXj_top (res.eY i); have htop2 := hXj_top (res.eY j)
      obtain ⟨smin, hsmin⟩ := GameTheory.exists_eq_bundleMin S (v j)
      rcases fin3_cover h1 h2 h3 smin with hsm | hsm | hsm
      · rw [hsm] at hsmin
        dsimp only [res, adoptionConstruct, Function.comp_apply] at hsum hsmin htop1 htop2 hYj_ge ⊢
        linarith
      · rw [hsm] at hsmin
        dsimp only [res, adoptionConstruct, Function.comp_apply] at hsum hsmin htop1 htop2 hYj_ge ⊢
        linarith
      · rw [hsm] at hsmin
        dsimp only [res, adoptionConstruct, Function.comp_apply] at hsum hsmin htop1 htop2 hYj_ge ⊢
        linarith
    · have h1 := res.eX.injective.ne hji
      have h2 := res.eX.injective.ne hkj.symm
      have h3 := res.eX.injective.ne hki.symm
      have hsum := hsum_r i (res.eX j) (res.eX i) (res.eX k) h1 h2 h3
      have htop1 := hYi_top (res.eX j); have htop2 := hYi_top (res.eX i)
      obtain ⟨smin, hsmin⟩ := GameTheory.exists_eq_bundleMin S (v i)
      rcases fin3_cover h1 h2 h3 smin with hsm | hsm | hsm
      · rw [hsm] at hsmin
        dsimp only [res, adoptionConstruct, Function.comp_apply] at hsum hsmin htop1 htop2 hXi_ge ⊢
        linarith
      · rw [hsm] at hsmin
        dsimp only [res, adoptionConstruct, Function.comp_apply] at hsum hsmin htop1 htop2 hXi_ge ⊢
        linarith
      · rw [hsm] at hsmin
        dsimp only [res, adoptionConstruct, Function.comp_apply] at hsum hsmin htop1 htop2 hXi_ge ⊢
        linarith
  exact ⟨rfl, rfl, hXa, hYa, hXs, hYs,
    GameTheory.bundleMin_le S (v k) (res.eX k), GameTheory.bundleMin_le S (v k) (res.eY k),
    htot, hsafe_all res.eX, hsafe_all res.eY⟩

end PolySpecsAndAdoption

/-! ## Explicit Stage 2–3 Per-Divider Algorithm (`stage23DividerRun`) -/

section StageTwoThree

/-- Output of Stages 2–3 for a single divider `i`: two 3-allocations `(X, Y)` and
adoption-safe certificates `C t` for non-dividers `t ≠ i`. -/
structure Stage3DividerResult (α : Type*) where
  /-- First allocation emitted for divider `i` after Stage 3. -/
  X : Fin 3 → Set α
  /-- Second allocation emitted for divider `i` after Stage 3. -/
  Y : Fin 3 → Set α
  /-- Per-agent adoption-safe certificate partition `C t` for each `t ≠ i`. -/
  C : Fin 3 → Fin 3 → Set α

/-- Named post-condition for Stages 2–3 (`lem:stage-3-guarantees`). -/
structure Stage3DividerSpec (M : Set α) (v : Fin 3 → Set α → ℝ) (ε : ℝ) (i : Fin 3)
    (Mi : Fin 3 → Set α) (res : Stage3DividerResult α) : Prop where
  allocX : GameTheory.IsAllocationOn M res.X
  allocY : GameTheory.IsAllocationOn M res.Y
  specX : PolyExPostSpec M v ε res.X
  specY : PolyExPostSpec M v ε res.Y
  divX : GameTheory.bundleMin Mi (v i) ≤ v i (res.X i)
  divY : GameTheory.bundleMin Mi (v i) ≤ v i (res.Y i)
  cert_safe : ∀ t : Fin 3, t ≠ i →
    GameTheory.bundleMin (res.C t) (v t) ≤ GameTheory.bundleMin Mi (v t) ∨
      IsAdoptionSafe M v ε (res.C t) t
  tot_other : ∀ t : Fin 3, t ≠ i →
    v t M - max (GameTheory.bundleMin Mi (v t)) (GameTheory.bundleMin (res.C t) (v t)) ≤
      v t (res.X t) + v t (res.Y t)

/-- Explicit Stage 3 cut-and-choose repair using `twoAgentBoBWEfxPair` on `M \ Ll`:
produces `(Xn, Yn, Cn)` deterministically without existential choice. -/
noncomputable def stage3FixPair {M : Set α} (hM : M.Finite) (v : Fin 3 → Set α → ℝ)
    (i r l : Fin 3) (Ll : Set α) (Rl : Fin 3 → Set α) : Stage3DividerResult α :=
  let v2 : Fin 2 → Set α → ℝ := fun s ↦ if s = 0 then v r else v l
  let pair := twoAgentBoBWEfxPair (hM.subset (Set.sdiff_subset (s := M) (t := Ll)))
    v2 (Rl r, Rl l) (Rl r, Rl l)
  let Z0 := cutChooseAlloc v2 1 pair.1
  let Z1 := cutChooseAlloc v2 0 pair.2
  let Xn := assignTriple i r l Ll (Z0 0) (Z0 1)
  let Yn := assignTriple i l r Ll (Z1 1) (Z1 0)
  ⟨Xn, Yn, fun t ↦ if t = l then Xn else Yn⟩

/-- Explicit deterministic Stage 2–3 algorithm for divider `i` given her Stage 1 partition `Mi`
and a 2-way approximate MMS oracle `oracle2`. -/
noncomputable def stage23DividerRun {M : Set α} (hM : M.Finite) (v : Fin 3 → Set α → ℝ)
    (i : Fin 3) (Mi : Fin 3 → Set α) (hMi_sub : ∀ s, Mi s ⊆ M)
    (oracle2 : Fin 3 → Set α → Set α × Set α) : Stage3DividerResult α := by
  classical
  let j := other1 i; let k := other2 i
  if h1 : alg1DividerCase1 v i Mi then
    let h1' := alg1DividerCase1_iff.mp h1
    let sj := h1'.choose; let sk := h1'.choose_spec.choose
    let si : Fin 3 := if (0 : Fin 3) ≠ sj ∧ (0 : Fin 3) ≠ sk then 0
      else if (1 : Fin 3) ≠ sj ∧ (1 : Fin 3) ≠ sk then 1 else 2
    let X := assignTriple i j k (Mi si) (Mi sj) (Mi sk)
    exact ⟨X, X, fun _ ↦ Mi⟩
  else
    let sA := topSlot (v j) Mi; let sB := other1 sA; let sC := other2 sA
    let A := Mi sA; let B := Mi sB; let C := Mi sC
    have hABM : A ∪ B ⊆ M := Set.union_subset (hMi_sub sA) (hMi_sub sB)
    have hACM : A ∪ C ⊆ M := Set.union_subset (hMi_sub sA) (hMi_sub sC)
    let rj := nondividerRepartition hM (v j) A B C
      (oracle2 j (A ∪ B)) (oracle2 j (A ∪ C)) hABM hACM
    let rk := nondividerRepartition hM (v k) A B C
      (oracle2 k (A ∪ B)) (oracle2 k (A ∪ C)) hABM hACM
    if max (v k rj.P1) (v k rj.P2) < v k rj.L then
      let W1 := assignTriple i j k rj.Z A rj.L
      if max (v j rk.P1) (v j rk.P2) < v j rk.L then
        let W2 := assignTriple i k j rk.Z A rk.L
        exact ⟨W1, W2, fun t ↦ if t = j then tripleAlloc rk.P1 rk.P2 rk.L
          else tripleAlloc rj.P1 rj.P2 rj.L⟩
      else
        exact ⟨W1, W1, fun t ↦ if t = j then Mi else tripleAlloc rj.P1 rj.P2 rj.L⟩
    else if max (v j rk.P1) (v j rk.P2) < v j rk.L then
      let W2 := assignTriple i k j rk.Z A rk.L
      exact ⟨W2, W2, fun t ↦ if t = k then Mi else tripleAlloc rk.P1 rk.P2 rk.L⟩
    else
      let Rj := subcase2BAlloc v i j k rj
      let Rk := subcase2BAlloc v i k j rk
      if min (v j (Rj j)) (v j (Rj k)) < min (v j (Rk j)) (v j (Rk k)) then
        exact stage3FixPair hM v i j k rk.L Rk
      else if min (v k (Rk k)) (v k (Rk j)) < min (v k (Rj k)) (v k (Rj j)) then
        exact stage3FixPair hM v i k j rj.L Rj
      else
        exact ⟨Rj, Rk, fun t ↦ if t = j then Rk else Rj⟩

private lemma stage23_div_two_good {M : Set α} (hM : M.Finite) {v : Set α → ℝ}
    (hv : GameTheory.IsAdditiveOn M v) {ε : ℝ} {Mi : Fin 3 → Set α}
    (hMi_alloc : GameTheory.IsAllocationOn M Mi)
    (hMi_eps : ∀ s, (1 - ε) * mmsVal M 3 v ≤ v (Mi s))
    {P1 P2 L : Set α} {sL : Fin 3} (hT : GameTheory.IsAllocationOn M (tripleAlloc P1 P2 L))
    (hL : L = Mi sL) :
    ∃ s1 s2 : Fin 3, s1 ≠ s2 ∧
      PolyGoodFor M v ε (tripleAlloc P1 P2 L) s1 ∧
      PolyGoodFor M v ε (tripleAlloc P1 P2 L) s2 := by
  have hsumT : v P1 + v P2 + v L = v M := by
    simpa [Fin.sum_univ_three, add_assoc] using (hv.sum_of_isAllocationOn hT hM).symm
  have hsumM : v (Mi 0) + v (Mi 1) + v (Mi 2) = v M := by
    simpa [Fin.sum_univ_three, add_assoc] using (hv.sum_of_isAllocationOn hMi_alloc hM).symm
  have hP12 : 2 * ((1 - ε) * mmsVal M 3 v) ≤ v P1 + v P2 := by
    have h0 := hMi_eps 0; have h1 := hMi_eps 1; have h2 := hMi_eps 2
    fin_cases sL <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] at hL <;>
      (rw [hL] at hsumT; linarith)
  have hL_ok : PolyGoodFor M v ε (tripleAlloc P1 P2 L) 2 :=
    Or.inl (by simpa [hL] using hMi_eps sL)
  rcases le_total (v P1) (v P2) with h12 | h21
  · exact ⟨1, 2, by decide, Or.inl (by simp only [tripleAlloc_one]; linarith), hL_ok⟩
  · exact ⟨0, 2, by decide, Or.inl (by simp only [tripleAlloc_zero]; linarith), hL_ok⟩

private lemma stage23_safe_tri {M : Set α} (hM : M.Finite) {v : Fin 3 → Set α → ℝ}
    (hv : ∀ t, GameTheory.IsAdditiveOn M (v t)) {ε : ℝ}
    {i r l sB sC : Fin 3} (hir : i ≠ r) (hil : i ≠ l) (hrl : r ≠ l)
    {Mi : Fin 3 → Set α} (hMi_alloc : GameTheory.IsAllocationOn M Mi)
    (hMi_eps : ∀ s, (1 - ε) * mmsVal M 3 (v i) ≤ v i (Mi s))
    {P1 P2 Z L : Set α} (hZL : (Z = Mi sB ∧ L = Mi sC) ∨ (Z = Mi sC ∧ L = Mi sB))
    (htri : GameTheory.IsAllocationOn M (tripleAlloc P1 P2 L))
    (hefx_r : ∀ s : Fin 3, s ≠ 2 → IsEFXSatisfied (v r) (tripleAlloc P1 P2 L) s)
    (h910_r : (9 / 10 - ε) * mmsVal M 3 (v r) ≤ min (v r P1) (v r P2)) :
    IsAdoptionSafe M v ε (tripleAlloc P1 P2 L) l := by
  refine ⟨htri, fun t htl ↦ ?_⟩
  rcases fin3_cover hir hil hrl t with rfl | rfl | rfl
  · rcases hZL with ⟨_, hL⟩ | ⟨_, hL⟩
    · exact stage23_div_two_good hM (hv t) hMi_alloc hMi_eps htri hL
    · exact stage23_div_two_good hM (hv t) hMi_alloc hMi_eps htri hL
  · exact ⟨0, 1, by decide,
      Or.inr ⟨hefx_r 0 (by decide), by simpa using h910_r.trans (min_le_left _ _)⟩,
      Or.inr ⟨hefx_r 1 (by decide), by simpa using h910_r.trans (min_le_right _ _)⟩⟩
  · exact (htl rfl).elim

private lemma stage23_case1_spec {M : Set α} (hM : M.Finite) {v : Fin 3 → Set α → ℝ}
    (hv : ∀ t, GameTheory.IsAdditiveOn M (v t)) (hnn : ∀ t, GameTheory.IsNonnegOn M (v t))
    {ε : ℝ} (hε0 : 0 ≤ ε) (i : Fin 3) {Mi : Fin 3 → Set α}
    (hMi_alloc : GameTheory.IsAllocationOn M Mi)
    (hMi_eps : ∀ s, (1 - ε) * mmsVal M 3 (v i) ≤ v i (Mi s))
    {sj sk : Fin 3} (hsjk : sj ≠ sk)
    (hmax_j : ∀ r, v (other1 i) (Mi r) ≤ v (other1 i) (Mi sj))
    (hmax_k : ∀ r, v (other2 i) (Mi r) ≤ v (other2 i) (Mi sk)) :
    let si : Fin 3 := if (0 : Fin 3) ≠ sj ∧ (0 : Fin 3) ≠ sk then 0
      else if (1 : Fin 3) ≠ sj ∧ (1 : Fin 3) ≠ sk then 1 else 2
    let X := assignTriple i (other1 i) (other2 i) (Mi si) (Mi sj) (Mi sk)
    Stage3DividerSpec M v ε i Mi ⟨X, X, fun _ ↦ Mi⟩ := by
  intro si X
  let j := other1 i; let k := other2 i
  obtain ⟨hij, hik, hjk⟩ := other_distinct i
  have hsi : si ≠ sj ∧ si ≠ sk := by dsimp only [si]; fin_cases sj <;> fin_cases sk <;> simp_all
  obtain ⟨hsij, hsik⟩ := hsi
  have hMi_tri : GameTheory.IsAllocationOn M (tripleAlloc (Mi si) (Mi sj) (Mi sk)) := by
    have hc : tripleAlloc (Mi si) (Mi sj) (Mi sk) = Mi ∘ (perm3 hsij hsik hsjk).symm := by
      funext s; fin_cases s <;> simp
    rw [hc]; exact isAllocationOn_comp_equiv hMi_alloc _
  have hX_alloc : GameTheory.IsAllocationOn M X := assignTriple_isAllocationOn hij hik hjk hMi_tri
  have hXi : X i = Mi si := assignTriple_apply_i _ _ _
  have hXj : X j = Mi sj := assignTriple_apply_j hij.symm _ _ _
  have hXk : X k = Mi sk := assignTriple_apply_k hik.symm hjk.symm _ _ _
  have hX_efx_j : IsEFXSatisfied (v j) X j :=
    top_isEFXSatisfied hM (hv j) (hnn j) hX_alloc fun r ↦ by
      rcases fin3_cover hij hik hjk r with rfl | rfl | rfl <;>
        simp [j, k, hXi, hXj, hXk, hmax_j]
  have hprop_j : propShare M 3 (v j) ≤ v j (X j) :=
    hXj ▸ top_prop_of_alloc hM (hv j) hMi_alloc hmax_j
  have hprop_k : propShare M 3 (v k) ≤ v k (X k) :=
    hXk ▸ top_prop_of_alloc hM (hv k) hMi_alloc hmax_k
  have hmms_k : (1 - ε) * mmsVal M 3 (v k) ≤ v k (X k) := by
    have := mmsVal_le_propShare hM 3 (hv k); have := mmsVal_nonneg hM 3 (hv k) (hnn k); nlinarith
  have hspec : PolyExPostSpec M v ε X :=
    ⟨j, k, i, hjk, hij.symm, hik.symm, hX_efx_j, hprop_j, Or.inl hmms_k, hXi ▸ hMi_eps si⟩
  refine ⟨hX_alloc, hX_alloc, hspec, hspec,
    by dsimp only; rw [hXi]; exact GameTheory.bundleMin_le Mi (v i) si,
    by dsimp only; rw [hXi]; exact GameTheory.bundleMin_le Mi (v i) si,
    fun _ _ ↦ Or.inl le_rfl, fun t ht ↦ ?_⟩
  dsimp only; rw [max_self]
  rcases other_cover i t ht with rfl | rfl
  · dsimp only [j] at hXj; rw [hXj]; linarith [top_sum_of_alloc hM (hv j) hMi_alloc hmax_j]
  · dsimp only [k] at hXk; rw [hXk]; linarith [top_sum_of_alloc hM (hv k) hMi_alloc hmax_k]

private lemma stage23_2A_single_spec {M : Set α} (hM : M.Finite) {v : Fin 3 → Set α → ℝ}
    (hv : ∀ t, GameTheory.IsAdditiveOn M (v t)) (hnn : ∀ t, GameTheory.IsNonnegOn M (v t))
    {ε δ : ℝ} (hε0 : 0 ≤ ε) {i r l sA sB sC : Fin 3}
    (hir : i ≠ r) (hil : i ≠ l) (hrl : r ≠ l) (hsAB : sA ≠ sB) (hsAC : sA ≠ sC) (hsBC : sB ≠ sC)
    {Mi : Fin 3 → Set α} (hMi_eps : ∀ s, (1 - ε) * mmsVal M 3 (v i) ≤ v i (Mi s))
    (hABC : GameTheory.IsAllocationOn M (tripleAlloc (Mi sA) (Mi sB) (Mi sC)))
    (hrBA : v r (Mi sB) ≤ v r (Mi sA)) (hrCA : v r (Mi sC) ≤ v r (Mi sA))
    {rch : RepartitionChoice α}
    (hspec_r : RepartitionSpec M (Mi sA) (Mi sB) (Mi sC) (v r) δ rch)
    (hlt : max (v l rch.P1) (v l rch.P2) < v l rch.L) :
    let W := assignTriple i r l rch.Z (Mi sA) rch.L
    GameTheory.IsAllocationOn M W ∧ PolyExPostSpec M v ε W ∧
      GameTheory.bundleMin Mi (v i) ≤ v i (W i) ∧
      v r M - GameTheory.bundleMin Mi (v r) ≤ 2 * v r (W r) ∧
      v l M - GameTheory.bundleMin (tripleAlloc rch.P1 rch.P2 rch.L) (v l) ≤ 2 * v l (W l) := by
  intro W
  have hbm_ABC : GameTheory.bundleMin (tripleAlloc (Mi sA) (Mi sB) (Mi sC)) (v r) =
      GameTheory.bundleMin Mi (v r) := by
    have hc : tripleAlloc (Mi sA) (Mi sB) (Mi sC) = Mi ∘ (perm3 hsAB hsAC hsBC).symm := by
      funext s; fin_cases s <;> simp
    rw [hc]; exact bundleMin_comp_equiv _ (v r)
  have hAZL : GameTheory.IsAllocationOn M (tripleAlloc rch.Z (Mi sA) rch.L) := by
    rcases hspec_r.zl with ⟨hZ, hL⟩ | ⟨hZ, hL⟩ <;> rw [hZ, hL]
    · have hc : tripleAlloc (Mi sB) (Mi sA) (Mi sC) =
          tripleAlloc (Mi sA) (Mi sB) (Mi sC) ∘ Equiv.swap 0 1 := by
        funext s; fin_cases s <;> simp [Equiv.swap_apply_def]
      rw [hc]; exact isAllocationOn_comp_equiv hABC _
    · let e : Fin 3 ≃ Fin 3 := (Equiv.swap 1 2).trans (Equiv.swap 0 2)
      have hc : tripleAlloc (Mi sC) (Mi sA) (Mi sB) = tripleAlloc (Mi sA) (Mi sB) (Mi sC) ∘ e := by
        funext s; fin_cases s <;> simp [e, Equiv.swap_apply_def]
      rw [hc]; exact isAllocationOn_comp_equiv hABC e
  have hW_alloc : GameTheory.IsAllocationOn M W := assignTriple_isAllocationOn hir hil hrl hAZL
  have hWi : W i = rch.Z := assignTriple_apply_i _ _ _
  have hWr : W r = Mi sA := assignTriple_apply_j hir.symm _ _ _
  have hWl : W l = rch.L := assignTriple_apply_k hil.symm hrl.symm _ _ _
  obtain ⟨sZ, hZeq⟩ : ∃ sZ, rch.Z = Mi sZ := by
    rcases hspec_r.zl with ⟨hZ, _⟩ | ⟨hZ, _⟩; exacts [⟨sB, hZ⟩, ⟨sC, hZ⟩]
  have hW_efx_r : IsEFXSatisfied (v r) W r :=
    top_isEFXSatisfied hM (hv r) (hnn r) hW_alloc fun t ↦ by
      rcases fin3_cover hir hil hrl t with rfl | rfl | rfl
      · rw [hWi, hWr]; rcases hspec_r.zl with ⟨hZ, _⟩ | ⟨hZ, _⟩ <;> rw [hZ] <;> assumption
      · exact le_rfl
      · rw [hWl, hWr]; rcases hspec_r.zl with ⟨_, hL⟩ | ⟨_, hL⟩ <;> rw [hL] <;> assumption
  have htop_r : ∀ s, v r (tripleAlloc (Mi sA) (Mi sB) (Mi sC) s) ≤
      v r (tripleAlloc (Mi sA) (Mi sB) (Mi sC) 0) := fun s ↦ by fin_cases s <;> simp [hrBA, hrCA]
  have htop_l : ∀ s, v l (tripleAlloc rch.P1 rch.P2 rch.L s) ≤
      v l (tripleAlloc rch.P1 rch.P2 rch.L 2) := fun s ↦ by
    fin_cases s
    · simpa using le_of_lt ((le_max_left _ _).trans_lt hlt)
    · simpa using le_of_lt ((le_max_right _ _).trans_lt hlt)
    · exact le_rfl
  have hprop_r : propShare M 3 (v r) ≤ v r (W r) := by
    rw [hWr]; simpa using top_prop_of_alloc hM (hv r) hABC htop_r
  have hprop_l : propShare M 3 (v l) ≤ v l (W l) := by
    rw [hWl]; simpa using top_prop_of_alloc hM (hv l) hspec_r.triAlloc htop_l
  have hmms_l : (1 - ε) * mmsVal M 3 (v l) ≤ v l (W l) := by
    have := mmsVal_le_propShare hM 3 (hv l); have := mmsVal_nonneg hM 3 (hv l) (hnn l); nlinarith
  have hspecW : PolyExPostSpec M v ε W :=
    ⟨r, l, i, hrl, hir.symm, hil.symm, hW_efx_r, hprop_r, Or.inl hmms_l,
      by rw [hWi, hZeq]; exact hMi_eps sZ⟩
  exact ⟨hW_alloc, hspecW, by rw [hWi, hZeq]; exact GameTheory.bundleMin_le Mi (v i) sZ,
    by rw [← hbm_ABC, hWr]; simpa using top_sum_of_alloc hM (hv r) hABC htop_r,
    by rw [hWl]; simpa using top_sum_of_alloc hM (hv l) hspec_r.triAlloc htop_l⟩

private lemma stage23_2B_single_spec {M : Set α} (hM : M.Finite) {v : Fin 3 → Set α → ℝ}
    (hv : ∀ t, GameTheory.IsAdditiveOn M (v t)) (hnn : ∀ t, GameTheory.IsNonnegOn M (v t))
    {ε δ : ℝ} (hδ0 : 0 ≤ δ) (hδ_ε : δ ≤ ε) {i r l sA sB sC : Fin 3}
    (hir : i ≠ r) (hil : i ≠ l) (hrl : r ≠ l)
    {Mi : Fin 3 → Set α} (hMi_alloc : GameTheory.IsAllocationOn M Mi)
    (hMi_eps : ∀ s, (1 - ε) * mmsVal M 3 (v i) ≤ v i (Mi s))
    {rch : RepartitionChoice α}
    (hspec_r : RepartitionSpec M (Mi sA) (Mi sB) (Mi sC) (v r) δ rch)
    (hnot2A : v l rch.L ≤ max (v l rch.P1) (v l rch.P2)) :
    let R := subcase2BAlloc v i r l rch
    GameTheory.IsAllocationOn M R ∧ PolyExPostSpec M v ε R ∧ IsAdoptionSafe M v ε R l ∧
      R i = rch.L ∧ ((R r = rch.P1 ∧ R l = rch.P2) ∨ (R r = rch.P2 ∧ R l = rch.P1)) ∧
      v l (R r) ≤ v l (R l) ∧ min (v r rch.P1) (v r rch.P2) ≤ v r (R r) ∧
      GameTheory.bundleMin Mi (v i) ≤ v i (R i) := by
  classical
  intro R
  let Bs := if v l rch.P1 ≤ v l rch.P2 then rch.P1 else rch.P2
  let Bc := if v l rch.P1 ≤ v l rch.P2 then rch.P2 else rch.P1
  have hReq : R = assignTriple i r l rch.L Bs Bc := subcase2BAlloc_def v i r l rch
  obtain ⟨sL, hLeq⟩ : ∃ sL, rch.L = Mi sL := by
    rcases hspec_r.zl with ⟨_, hL⟩ | ⟨_, hL⟩; exacts [⟨sC, hL⟩, ⟨sB, hL⟩]
  have h910_r : (9 / 10 - ε) * mmsVal M 3 (v r) ≤ min (v r rch.P1) (v r rch.P2) := by
    have := mmsVal_nonneg hM 3 (hv r) (hnn r); nlinarith [hspec_r.ge_910]
  have hperm : ∃ eT : Fin 3 ≃ Fin 3,
      tripleAlloc rch.L Bs Bc = tripleAlloc rch.P1 rch.P2 rch.L ∘ eT ∧
      eT 1 ≠ 2 ∧ v l Bs ≤ v l Bc ∧ v l rch.L ≤ v l Bc := by
    dsimp only [Bs, Bc]; split_ifs with hle
    · refine ⟨(Equiv.swap 1 2).trans (Equiv.swap 0 2), ?_, by decide, hle,
        by rwa [max_eq_right hle] at hnot2A⟩
      funext s; fin_cases s <;> simp [Equiv.swap_apply_def]
    · push Not at hle
      refine ⟨Equiv.swap 0 2, ?_, by decide, le_of_lt hle,
        by rwa [max_eq_left (le_of_lt hle)] at hnot2A⟩
      funext s; fin_cases s <;> simp [Equiv.swap_apply_def]
  obtain ⟨eT, htri_eq, he1, hle_l, hL_le_l⟩ := hperm
  have htri_R : GameTheory.IsAllocationOn M (tripleAlloc rch.L Bs Bc) :=
    htri_eq ▸ isAllocationOn_comp_equiv hspec_r.triAlloc eT
  let eA : Fin 3 ≃ Fin 3 := perm3 hir hil hrl
  have hR_comp : R = tripleAlloc rch.P1 rch.P2 rch.L ∘ (eA.trans eT) := by
    funext t; rw [hReq]
    rcases fin3_cover hir hil hrl t with ht | ht | ht <;> rw [ht]
    · have h0 := congrFun htri_eq 0
      simp only [Function.comp_apply, tripleAlloc_zero] at h0
      rw [Function.comp_apply, Equiv.trans_apply]
      dsimp only [eA]
      rw [perm3_apply_i, assignTriple_apply_i]
      exact h0
    · have h1 := congrFun htri_eq 1
      simp only [Function.comp_apply, tripleAlloc_one] at h1
      simp only [Function.comp_apply, Equiv.trans_apply, eA, perm3_apply_j hir hil hrl,
        assignTriple_apply_j hir.symm, h1]
    · have h2 := congrFun htri_eq 2
      simp only [Function.comp_apply, tripleAlloc_two] at h2
      simp only [Function.comp_apply, Equiv.trans_apply, eA, perm3_apply_k hir hil hrl,
        assignTriple_apply_k hil.symm hrl.symm, h2]
  have hR_alloc : GameTheory.IsAllocationOn M R :=
    hReq ▸ assignTriple_isAllocationOn hir hil hrl htri_R
  have hRi : R i = rch.L := hReq ▸ assignTriple_apply_i (k := l) _ _ _
  have hRr : R r = Bs := hReq ▸ assignTriple_apply_j (k := l) hir.symm _ _ _
  have hRl : R l = Bc := hReq ▸ assignTriple_apply_k hil.symm hrl.symm _ _ _
  have hR_efx_l : IsEFXSatisfied (v l) R l :=
    top_isEFXSatisfied hM (hv l) (hnn l) hR_alloc fun t ↦ by
      rcases fin3_cover hir hil hrl t with rfl | rfl | rfl
      exacts [by rw [hRi, hRl]; exact hL_le_l, by rw [hRr, hRl]; exact hle_l, le_rfl]
  have hprop_l : propShare M 3 (v l) ≤ v l (R l) := by
    rw [hRl]; simpa using top_prop_of_alloc hM (hv l) htri_R (s := 2) fun s ↦ by
      fin_cases s <;> simp [hL_le_l, hle_l]
  have hR_good_r : PolyGoodFor M (v r) ε R r := by
    rw [hR_comp, polyGoodFor_comp_equiv]
    have hne2 : (eA.trans eT) r ≠ 2 := by simpa [eA] using he1
    refine Or.inr ⟨hspec_r.efx _ hne2, ?_⟩
    generalize (eA.trans eT) r = s at hne2 ⊢
    fin_cases s
    · simpa using h910_r.trans (min_le_left _ _)
    · simpa using h910_r.trans (min_le_right _ _)
    · exact (hne2 rfl).elim
  have hsafeR : IsAdoptionSafe M v ε R l := by
    have hs := stage23_safe_tri hM hv hir hil hrl hMi_alloc hMi_eps hspec_r.zl
      hspec_r.triAlloc hspec_r.efx h910_r
    refine ⟨hR_alloc, fun t htl ↦ ?_⟩
    obtain ⟨s1, s2, hs12, hg1, hg2⟩ := hs.2 t htl
    refine ⟨(eA.trans eT).symm s1, (eA.trans eT).symm s2, (eA.trans eT).symm.injective.ne hs12,
      by rw [hR_comp, polyGoodFor_comp_equiv]; simpa using hg1,
      by rw [hR_comp, polyGoodFor_comp_equiv]; simpa using hg2⟩
  have hcases : (R r = rch.P1 ∧ R l = rch.P2) ∨ (R r = rch.P2 ∧ R l = rch.P1) := by
    rw [hRr, hRl]; dsimp only [Bs, Bc]; split_ifs; exacts [Or.inl ⟨rfl, rfl⟩, Or.inr ⟨rfl, rfl⟩]
  have hmin_r : min (v r rch.P1) (v r rch.P2) ≤ v r (R r) := by
    rw [hRr]; dsimp only [Bs]; split_ifs; exacts [min_le_left _ _, min_le_right _ _]
  exact ⟨hR_alloc, ⟨l, r, i, hrl.symm, hil.symm, hir.symm, hR_efx_l, hprop_l, hR_good_r,
      by rw [hRi, hLeq]; exact hMi_eps sL⟩, hsafeR, hRi, hcases,
    by rw [hRr, hRl]; exact hle_l, hmin_r,
    by rw [hRi, hLeq]; exact GameTheory.bundleMin_le Mi (v i) sL⟩

private lemma stage3_build3_spec {M T Tbar : Set α} (hM : M.Finite)
    {v : Fin 3 → Set α → ℝ} (hv : ∀ t, GameTheory.IsAdditiveOn M (v t))
    (hnn : ∀ t, GameTheory.IsNonnegOn M (v t)) {ε : ℝ}
    {i a b sB sC : Fin 3} (hia : i ≠ a) (hib : i ≠ b) (hab : a ≠ b)
    {Mi : Fin 3 → Set α} (hMi_alloc : GameTheory.IsAllocationOn M Mi)
    (hMi_eps : ∀ s, (1 - ε) * mmsVal M 3 (v i) ≤ v i (Mi s))
    {Zl : Set α} (hZL : (Zl = Mi sB ∧ T = Mi sC) ∨ (Zl = Mi sC ∧ T = Mi sB))
    (hTbar_sub : Tbar ⊆ M) (hTbar_T_union : Tbar ∪ T = M) (hTbar_T_disj : Disjoint Tbar T)
    {Z : Fin 2 → Set α} {pA : Set α × Set α}
    (hpA_efx : ∀ s, IsEFXSatisfied (v a) (pairAlloc pA.1 pA.2) s)
    (ha_T : v a T ≤ min (v a pA.1) (v a pA.2))
    (ha_910 : (9 / 10 - ε) * mmsVal M 3 (v a) ≤ min (v a pA.1) (v a pA.2))
    (hb_T : v b T ≤ v b Tbar / 2) (hZ_alloc : GameTheory.IsAllocationOn Tbar Z)
    (hZ_cases : (Z 0 = pA.1 ∧ Z 1 = pA.2) ∨ (Z 0 = pA.2 ∧ Z 1 = pA.1))
    (hb_le : v b (Z 0) ≤ v b (Z 1)) :
    let W := assignTriple i a b T (Z 0) (Z 1)
    GameTheory.IsAllocationOn M W ∧ PolyExPostSpec M v ε W ∧ IsAdoptionSafe M v ε W b ∧
      GameTheory.bundleMin Mi (v i) ≤ v i (W i) := by
  intro W
  have hZp : pairAlloc (Z 0) (Z 1) = Z := by funext s; fin_cases s <;> simp
  obtain ⟨hZU, hZD⟩ := isAllocationOn_pairAlloc_iff.mp (hZp.symm ▸ hZ_alloc)
  have hT_Z_tri : GameTheory.IsAllocationOn M (tripleAlloc (Z 0) (Z 1) T) :=
    isAllocationOn_tripleAlloc_iff.mpr ⟨by rw [hZU, hTbar_T_union], hZD,
      hTbar_T_disj.mono_left (hZU ▸ Set.subset_union_left),
      hTbar_T_disj.mono_left (hZU ▸ Set.subset_union_right)⟩
  have hT_Z_tri' : GameTheory.IsAllocationOn M (tripleAlloc T (Z 0) (Z 1)) := by
    let e : Fin 3 ≃ Fin 3 := (Equiv.swap 1 2).trans (Equiv.swap 0 2)
    have hc : tripleAlloc T (Z 0) (Z 1) = tripleAlloc (Z 0) (Z 1) T ∘ e := by
      funext s; fin_cases s <;> simp [e, Equiv.swap_apply_def]
    rw [hc]; exact isAllocationOn_comp_equiv hT_Z_tri e
  have hW_alloc : GameTheory.IsAllocationOn M W := assignTriple_isAllocationOn hia hib hab hT_Z_tri'
  have hWi : W i = T := assignTriple_apply_i _ _ _
  have hWa : W a = Z 0 := assignTriple_apply_j hia.symm _ _ _
  have hWb : W b = Z 1 := assignTriple_apply_k hib.symm hab.symm _ _ _
  have hZ_sum_b : v b (Z 0) + v b (Z 1) = v b Tbar := by
    simpa [Fin.sum_univ_two] using
      (((hv b).mono hTbar_sub).sum_of_isAllocationOn hZ_alloc (hM.subset hTbar_sub)).symm
  have hb_top_T : v b T ≤ v b (Z 1) := by linarith
  have hW_efx_b : IsEFXSatisfied (v b) W b :=
    top_isEFXSatisfied hM (hv b) (hnn b) hW_alloc fun t ↦ by
      rcases fin3_cover hia hib hab t with rfl | rfl | rfl
      exacts [by rw [hWi, hWb]; exact hb_top_T, by rw [hWa, hWb]; exact hb_le, le_rfl]
  have hprop_b : propShare M 3 (v b) ≤ v b (W b) := by
    rw [hWb]; simpa using top_prop_of_alloc hM (hv b) hT_Z_tri' (s := 2) fun s ↦ by
      fin_cases s <;> simp [hb_top_T, hb_le]
  have htri_efx_a : ∀ s : Fin 3, s ≠ 2 → IsEFXSatisfied (v a) (tripleAlloc (Z 0) (Z 1) T) s := by
    intro s hs; rw [isEFXSatisfied_iff]; intro t ht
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
    funext t; rcases fin3_cover hia hib hab t with rfl | rfl | rfl
    · simp [W, eW]
    · simp [W, eW, hia.symm]
    · simp [W, eW, hib.symm, hab.symm]
  have hW_good_a : PolyGoodFor M (v a) ε W a := by
    rw [hW_comp, polyGoodFor_comp_equiv]
    have heWa : eW a = 0 := by simp [eW]
    rw [heWa]; exact Or.inr ⟨htri_efx_a 0 (by decide),
      by simpa using hmin_Z_910.trans (min_le_left _ _)⟩
  obtain ⟨sT, hTeq⟩ : ∃ sT, T = Mi sT := by
    rcases hZL with ⟨_, hT⟩ | ⟨_, hT⟩; exacts [⟨sC, hT⟩, ⟨sB, hT⟩]
  have hsafeW : IsAdoptionSafe M v ε W b := by
    have hs := stage23_safe_tri hM hv hia hib hab hMi_alloc hMi_eps hZL hT_Z_tri
      htri_efx_a hmin_Z_910
    refine ⟨hW_alloc, fun t htb ↦ ?_⟩
    obtain ⟨s1, s2, hs12, hg1, hg2⟩ := hs.2 t htb
    refine ⟨eW.symm s1, eW.symm s2, eW.symm.injective.ne hs12,
      by rw [hW_comp, polyGoodFor_comp_equiv]; simpa using hg1,
      by rw [hW_comp, polyGoodFor_comp_equiv]; simpa using hg2⟩
  exact ⟨hW_alloc, ⟨b, a, i, hab.symm, hib.symm, hia.symm, hW_efx_b, hprop_b, hW_good_a,
      by rw [hWi, hTeq]; exact hMi_eps sT⟩, hsafeW,
    by rw [hWi, hTeq]; exact GameTheory.bundleMin_le Mi (v i) sT⟩

private lemma stage3FixPair_spec {M : Set α} (hM : M.Finite) {v : Fin 3 → Set α → ℝ}
    (hv : ∀ t, GameTheory.IsAdditiveOn M (v t)) (hnn : ∀ t, GameTheory.IsNonnegOn M (v t))
    {ε : ℝ} {i r l sA sB sC : Fin 3} (hir : i ≠ r) (hil : i ≠ l) (hrl : r ≠ l)
    {Mi : Fin 3 → Set α} (hMi_alloc : GameTheory.IsAllocationOn M Mi)
    (hMi_eps : ∀ s, (1 - ε) * mmsVal M 3 (v i) ≤ v i (Mi s))
    (hABC : GameTheory.IsAllocationOn M (tripleAlloc (Mi sA) (Mi sB) (Mi sC)))
    {Pl1 Pl2 Zl Ll : Set α} {Rl : Fin 3 → Set α}
    (hZLl : (Zl = Mi sB ∧ Ll = Mi sC) ∨ (Zl = Mi sC ∧ Ll = Mi sB))
    (hPl_pair : GameTheory.IsAllocationOn (Mi sA ∪ Zl) (pairAlloc Pl1 Pl2))
    (hRl_cases : (Rl l = Pl1 ∧ Rl r = Pl2) ∨ (Rl l = Pl2 ∧ Rl r = Pl1))
    (hr_ge_L : v r Ll ≤ min (v r (Rl r)) (v r (Rl l)))
    (hl_ge_L : v l Ll ≤ min (v l (Rl r)) (v l (Rl l)))
    (hr_910 : (9 / 10 - ε) * mmsVal M 3 (v r) ≤ min (v r (Rl r)) (v r (Rl l)))
    (hl_910 : (9 / 10 - ε) * mmsVal M 3 (v l) ≤ min (v l (Rl r)) (v l (Rl l))) :
    Stage3DividerSpec M v ε i Mi (stage3FixPair hM v i r l Ll Rl) := by
  let Tbar : Set α := M \ Ll
  have hTbar_sub : Tbar ⊆ M := Set.sdiff_subset
  have hTbar_fin : Tbar.Finite := hM.subset hTbar_sub
  have hT_sub : Ll ⊆ M := by
    rcases hZLl with ⟨_, hL⟩ | ⟨_, hL⟩; exacts [hL ▸ hMi_alloc.subset sC, hL ▸ hMi_alloc.subset sB]
  have hTbar_eq : Tbar = Mi sA ∪ Zl := by
    obtain ⟨hU, hAB, hAC, hBC⟩ := isAllocationOn_tripleAlloc_iff.mp hABC
    ext x; simp only [Tbar, Set.mem_sdiff, Set.mem_union]
    rcases hZLl with ⟨hZ, hL⟩ | ⟨hZ, hL⟩ <;> rw [hZ, hL, ← hU]
    · exact ⟨fun ⟨hx, hnot⟩ ↦ by
          rcases hx with (h | h) | h; exacts [Or.inl h, Or.inr h, (hnot h).elim],
        fun hx ↦ hx.elim (fun h ↦ ⟨Or.inl (Or.inl h), Set.disjoint_left.mp hAC h⟩)
          (fun h ↦ ⟨Or.inl (Or.inr h), Set.disjoint_left.mp hBC h⟩)⟩
    · exact ⟨fun ⟨hx, hnot⟩ ↦ by
          rcases hx with (h | h) | h; exacts [Or.inl h, (hnot h).elim, Or.inr h],
        fun hx ↦ hx.elim (fun h ↦ ⟨Or.inl (Or.inl h), Set.disjoint_left.mp hAB h⟩)
          (fun h ↦ ⟨Or.inr h, Set.disjoint_left.mp hBC.symm h⟩)⟩
  have hTbar_T_union : Tbar ∪ Ll = M := Set.sdiff_union_of_subset hT_sub
  have hTbar_T_disj : Disjoint Tbar Ll := disjoint_sdiff_self_left
  have hRl_pair : GameTheory.IsAllocationOn Tbar (pairAlloc (Rl r) (Rl l)) := by
    rw [hTbar_eq]; rcases hRl_cases with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [h1, h2]
      obtain ⟨hu, hd⟩ := isAllocationOn_pairAlloc_iff.mp hPl_pair
      exact isAllocationOn_pairAlloc_iff.mpr ⟨by rw [Set.union_comm]; exact hu, hd.symm⟩
    · rw [h1, h2]; exact hPl_pair
  let v2 : Fin 2 → Set α → ℝ := fun s ↦ if s = 0 then v r else v l
  have hv2 : ∀ s, GameTheory.IsAdditiveOn Tbar (v2 s) := fun s ↦ by
    fin_cases s; exacts [(hv r).mono hTbar_sub, (hv l).mono hTbar_sub]
  have hnn2 : ∀ s, GameTheory.IsNonnegOn Tbar (v2 s) := fun s ↦ by
    fin_cases s
    · exact GameTheory.isNonnegOn_iff.mpr fun g hg ↦
        GameTheory.isNonnegOn_iff.mp (hnn r) g (hTbar_sub hg)
    · exact GameTheory.isNonnegOn_iff.mpr fun g hg ↦
        GameTheory.isNonnegOn_iff.mp (hnn l) g (hTbar_sub hg)
  obtain ⟨hA0, hA1, hA0_efx, hA1_efx, hA0_min, hA1_min, _, _, hsum0, hsum1⟩ :=
    twoAgentBoBW_efx_pair hTbar_fin hv2 hnn2 (X0 := (Rl r, Rl l)) (X1 := (Rl r, Rl l))
      hRl_pair hRl_pair
  set pair := twoAgentBoBWEfxPair hTbar_fin v2 (Rl r, Rl l) (Rl r, Rl l)
  set Z0 := cutChooseAlloc v2 1 pair.1
  set Z1 := cutChooseAlloc v2 0 pair.2
  have hZ0_alloc : GameTheory.IsAllocationOn Tbar Z0 := cutChooseAlloc_alloc v2 1 hA0
  have hZ1_alloc : GameTheory.IsAllocationOn Tbar Z1 := cutChooseAlloc_alloc v2 0 hA1
  have hr_T_half : v r Ll ≤ v r Tbar / 2 := by
    have hsum : v r (Rl r) + v r (Rl l) = v r Tbar := by
      simpa [Fin.sum_univ_two] using
        (((hv r).mono hTbar_sub).sum_of_isAllocationOn hRl_pair hTbar_fin).symm
    linarith [min_le_left (v r (Rl r)) (v r (Rl l)), min_le_right (v r (Rl r)) (v r (Rl l))]
  have hl_T_half : v l Ll ≤ v l Tbar / 2 := by
    have hsum : v l (Rl r) + v l (Rl l) = v l Tbar := by
      simpa [Fin.sum_univ_two] using
        (((hv l).mono hTbar_sub).sum_of_isAllocationOn hRl_pair hTbar_fin).symm
    linarith [min_le_left (v l (Rl r)) (v l (Rl l)), min_le_right (v l (Rl r)) (v l (Rl l))]
  have hZ0_cases : (Z0 0 = pair.1.1 ∧ Z0 1 = pair.1.2) ∨ (Z0 0 = pair.1.2 ∧ Z0 1 = pair.1.1) := by
    simpa [Z0] using cutChooseAlloc_cases v2 1 pair.1
  have hZ0_le_l : v l (Z0 0) ≤ v l (Z0 1) := by
    have hp := cutChooseAlloc_picker_val v2 1 pair.1
    simp only [v2, show (1 : Fin 2) ≠ 0 by decide, ↓reduceIte] at hp
    rcases hZ0_cases with ⟨h0, _⟩ | ⟨h0, _⟩
    · rw [hp, h0]; exact le_max_left _ _
    · rw [hp, h0]; exact le_max_right _ _
  have hZ1_cases : (Z1 1 = pair.2.1 ∧ Z1 0 = pair.2.2) ∨ (Z1 1 = pair.2.2 ∧ Z1 0 = pair.2.1) := by
    simpa [Z1] using cutChooseAlloc_cases v2 0 pair.2
  have hZ1_le_r : v r (Z1 1) ≤ v r (Z1 0) := by
    have hp := cutChooseAlloc_picker_val v2 0 pair.2
    simp only [v2, ↓reduceIte] at hp
    rcases hZ1_cases with ⟨h1, _⟩ | ⟨h1, _⟩
    · rw [hp, h1]; exact le_max_left _ _
    · rw [hp, h1]; exact le_max_right _ _
  obtain ⟨hXna, hXns, hXn_safe, hXn_i⟩ := stage3_build3_spec hM hv hnn hir hil hrl hMi_alloc hMi_eps
    hZLl hTbar_sub hTbar_T_union hTbar_T_disj (by simpa [v2] using hA0_efx)
    (hr_ge_L.trans (by simpa [v2] using hA0_min)) (hr_910.trans (by simpa [v2] using hA0_min))
    hl_T_half hZ0_alloc hZ0_cases hZ0_le_l
  obtain ⟨hYna, hYns, hYn_safe, hYn_i⟩ := stage3_build3_spec hM hv hnn hil hir hrl.symm hMi_alloc
    hMi_eps hZLl hTbar_sub hTbar_T_union hTbar_T_disj (by simpa [v2] using hA1_efx)
    (hl_ge_L.trans (by simpa [v2] using hA1_min)) (hl_910.trans (by simpa [v2] using hA1_min))
    hr_T_half (isAllocationOn_comp_equiv hZ1_alloc (Equiv.swap 0 1))
    (by simpa [Equiv.swap_apply_def] using hZ1_cases)
    (by simpa [Equiv.swap_apply_def] using hZ1_le_r)
  have hYn_eq : assignTriple i l r Ll (Z1 1) (Z1 0) =
      assignTriple i l r Ll ((Z1 ∘ Equiv.swap 0 1) 0) ((Z1 ∘ Equiv.swap 0 1) 1) := by simp
  rw [← hYn_eq] at hYna hYns hYn_safe hYn_i
  have hM_sum : ∀ t, v t M = v t Tbar + v t Ll := fun t ↦ by
    have := (hv t).union hTbar_sub hT_sub hTbar_fin (hM.subset hT_sub) hTbar_T_disj
    rwa [hTbar_T_union] at this
  have hZ0_sum : v l (Z0 0) + v l (Z0 1) = v l Tbar := by
    simpa [Fin.sum_univ_two] using
      (((hv l).mono hTbar_sub).sum_of_isAllocationOn hZ0_alloc hTbar_fin).symm
  have hZ1_sum : v r (Z1 0) + v r (Z1 1) = v r Tbar := by
    simpa [Fin.sum_univ_two] using
      (((hv r).mono hTbar_sub).sum_of_isAllocationOn hZ1_alloc hTbar_fin).symm
  have hA0_min' : min (v r (Rl r)) (v r (Rl l)) ≤ min (v r pair.1.1) (v r pair.1.2) := by
    simpa [v2] using hA0_min
  have hA1_min' : min (v l (Rl r)) (v l (Rl l)) ≤ min (v l pair.2.1) (v l pair.2.2) := by
    simpa [v2] using hA1_min
  have hr_Z0_ge_T : v r Ll ≤ v r (Z0 0) :=
    hr_ge_L.trans (hA0_min'.trans <|
      hZ0_cases.elim (fun h ↦ h.1 ▸ min_le_left _ _) (fun h ↦ h.1 ▸ min_le_right _ _))
  have hl_Z1_ge_T : v l Ll ≤ v l (Z1 1) :=
    hl_ge_L.trans (hA1_min'.trans <|
      hZ1_cases.elim (fun h ↦ h.1 ▸ min_le_left _ _) (fun h ↦ h.1 ▸ min_le_right _ _))
  refine ⟨hXna, hYna, hXns, hYns, hXn_i, hYn_i, fun t ht ↦ ?_, fun t ht ↦ ?_⟩
  · rcases fin3_cover hir hil hrl t with ht' | ht' | ht' <;> rw [ht']
    · exact (ht ht').elim
    · exact Or.inr (by simpa [stage3FixPair, hrl] using hYn_safe)
    · exact Or.inr (by simpa [stage3FixPair] using hXn_safe)
  · dsimp only [stage3FixPair]
    rcases fin3_cover hir hil hrl t with ht' | ht' | ht' <;> rw [ht']
    · exact (ht ht').elim
    · simp only [hrl, ↓reduceIte]
      have hXnr : assignTriple i r l Ll (Z0 0) (Z0 1) r = Z0 0 :=
        assignTriple_apply_j hir.symm _ _ _
      have hYnr : assignTriple i l r Ll (Z1 1) (Z1 0) r = Z1 0 :=
        assignTriple_apply_k hir.symm hrl _ _ _
      have hsum0' : v r Tbar ≤ v r (Z0 0) + v r (Z1 0) := by simpa [v2] using hsum0
      have hmax_ge := le_max_right (GameTheory.bundleMin Mi (v r))
        (GameTheory.bundleMin (assignTriple i l r Ll (Z1 1) (Z1 0)) (v r))
      rw [hXnr, hYnr, hM_sum r]
      obtain ⟨smin, hsmin⟩ :=
        GameTheory.exists_eq_bundleMin (assignTriple i l r Ll (Z1 1) (Z1 0)) (v r)
      rcases fin3_cover hir hil hrl smin with hsm | hsm | hsm <;> rw [hsm] at hsmin
      · simp only [assignTriple_apply_i] at hsmin; linarith
      · simp only [assignTriple_apply_k hir.symm hrl] at hsmin; linarith
      · simp only [assignTriple_apply_j hil.symm] at hsmin; linarith
    · simp only [↓reduceIte]
      have hXnl : assignTriple i r l Ll (Z0 0) (Z0 1) l = Z0 1 :=
        assignTriple_apply_k hil.symm hrl.symm _ _ _
      have hYnl : assignTriple i l r Ll (Z1 1) (Z1 0) l = Z1 1 :=
        assignTriple_apply_j hil.symm _ _ _
      have hsum1' : v l Tbar ≤ v l (Z0 1) + v l (Z1 1) := by simpa [v2] using hsum1
      have hmax_ge := le_max_right (GameTheory.bundleMin Mi (v l))
        (GameTheory.bundleMin (assignTriple i r l Ll (Z0 0) (Z0 1)) (v l))
      rw [hXnl, hYnl, hM_sum l]
      obtain ⟨smin, hsmin⟩ :=
        GameTheory.exists_eq_bundleMin (assignTriple i r l Ll (Z0 0) (Z0 1)) (v l)
      rcases fin3_cover hir hil hrl smin with hsm | hsm | hsm <;> rw [hsm] at hsmin
      · simp only [assignTriple_apply_i] at hsmin; linarith
      · simp only [assignTriple_apply_j hir.symm] at hsmin; linarith
      · simp only [assignTriple_apply_k hil.symm hrl.symm] at hsmin; linarith

private lemma stage23_2B_no_trigger_sum {M : Set α} (hM : M.Finite) {v : Set α → ℝ}
    (hv : GameTheory.IsAdditiveOn M v) {i t o : Fin 3} (hit : i ≠ t) (hio : i ≠ o) (hto : t ≠ o)
    {Mi Rt Ro : Fin 3 → Set α} (hRo_alloc : GameTheory.IsAllocationOn M Ro)
    (hRo_le : v (Ro o) ≤ v (Ro t))
    (hnotrig : min (v (Ro t)) (v (Ro o)) ≤ min (v (Rt t)) (v (Rt o)))
    (hRt_ge_Roi : v (Ro i) ≤ v (Rt t)) :
    v M - max (GameTheory.bundleMin Mi v) (GameTheory.bundleMin Ro v) ≤ v (Rt t) + v (Ro t) := by
  have hsum : v (Ro i) + v (Ro t) + v (Ro o) = v M := by
    have hs := (hv.sum_of_isAllocationOn hRo_alloc hM).symm
    rw [← Equiv.sum_comp (perm3 hit hio hto).symm (fun s ↦ v (Ro s)), Fin.sum_univ_three] at hs
    simpa [add_assoc] using hs
  have hRt_ge_Roo : v (Ro o) ≤ v (Rt t) := by
    rw [min_eq_right hRo_le] at hnotrig; exact hnotrig.trans (min_le_left _ _)
  have hmax_ge := le_max_right (GameTheory.bundleMin Mi v) (GameTheory.bundleMin Ro v)
  obtain ⟨smin, hsmin⟩ := GameTheory.exists_eq_bundleMin Ro v
  rcases fin3_cover hit hio hto smin with rfl | rfl | rfl <;> linarith

/-- Lemma D.1 (`lem:stage-3-guarantees`): Complete specification of the explicit Stage 2–3
algorithm `stage23DividerRun`. -/
theorem stage23DividerRun_spec {M : Set α} (hM : M.Finite)
    {v : Fin 3 → Set α → ℝ} (hv : ∀ i, GameTheory.IsAdditiveOn M (v i))
    (hnn : ∀ i, GameTheory.IsNonnegOn M (v i))
    {ε δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) (hδ_ε : δ ≤ ε) (i : Fin 3)
    {Mi : Fin 3 → Set α} (hMi_alloc : GameTheory.IsAllocationOn M Mi)
    (hMi_mms : (1 - δ) * mmsVal M 3 (v i) ≤ GameTheory.bundleMin Mi (v i))
    {oracle2 : Fin 3 → Set α → Set α × Set α}
    (horacle2 : ¬ alg1DividerCase1 v i Mi →
      let sA := topSlot (v (other1 i)) Mi
      ∀ l ∈ ({other1 i, other2 i} : Finset (Fin 3)),
      ∀ sX ∈ ({other1 sA, other2 sA} : Finset (Fin 3)),
        let Q := oracle2 l (Mi sA ∪ Mi sX)
        GameTheory.IsAllocationOn (Mi sA ∪ Mi sX) (pairAlloc Q.1 Q.2) ∧
        (1 - δ) * mmsVal (Mi sA ∪ Mi sX) 2 (v l) ≤ min (v l Q.1) (v l Q.2)) :
    Stage3DividerSpec M v ε i Mi
      (stage23DividerRun hM v i Mi (fun s ↦ hMi_alloc.subset s) oracle2) := by
  classical
  have hε0 : 0 ≤ ε := hδ0.trans hδ_ε
  have hMi_eps : ∀ s, (1 - ε) * mmsVal M 3 (v i) ≤ v i (Mi s) := fun s ↦ by
    have h1 := hMi_mms.trans (GameTheory.bundleMin_le Mi (v i) s)
    have := mmsVal_nonneg hM 3 (hv i) (hnn i); nlinarith
  dsimp only [stage23DividerRun]
  by_cases h1 : alg1DividerCase1 v i Mi
  · simp only [h1, ↓reduceDIte]
    obtain ⟨hsjk, hmax_j, hmax_k⟩ := (alg1DividerCase1_iff.mp h1).choose_spec.choose_spec
    exact stage23_case1_spec hM hv hnn hε0 i hMi_alloc hMi_eps hsjk hmax_j hmax_k
  · simp only [h1, ↓reduceDIte]
    let j := other1 i; let k := other2 i
    obtain ⟨hij, hik, hjk⟩ := other_distinct i
    let sA := topSlot (v j) Mi; let sB := other1 sA; let sC := other2 sA
    obtain ⟨hsAB, hsAC, hsBC⟩ := other_distinct sA
    have hsAk : sA = topSlot (v k) Mi := by
      by_contra hne
      exact h1 (alg1DividerCase1_iff.mpr
        ⟨sA, topSlot (v k) Mi, hne, topSlot_ge (v j) Mi, topSlot_ge (v k) Mi⟩)
    have hjBA : v j (Mi sB) ≤ v j (Mi sA) := topSlot_ge (v j) Mi sB
    have hjCA : v j (Mi sC) ≤ v j (Mi sA) := topSlot_ge (v j) Mi sC
    have hkBA : v k (Mi sB) ≤ v k (Mi sA) := hsAk ▸ topSlot_ge (v k) Mi sB
    have hkCA : v k (Mi sC) ≤ v k (Mi sA) := hsAk ▸ topSlot_ge (v k) Mi sC
    have hABC : GameTheory.IsAllocationOn M (tripleAlloc (Mi sA) (Mi sB) (Mi sC)) := by
      have hc : tripleAlloc (Mi sA) (Mi sB) (Mi sC) = Mi ∘ (perm3 hsAB hsAC hsBC).symm := by
        funext s; fin_cases s <;> simp [sA, sB, sC]
      rw [hc]; exact isAllocationOn_comp_equiv hMi_alloc _
    have hABM : Mi sA ∪ Mi sB ⊆ M := Set.union_subset (hMi_alloc.subset sA) (hMi_alloc.subset sB)
    have hACM : Mi sA ∪ Mi sC ⊆ M := Set.union_subset (hMi_alloc.subset sA) (hMi_alloc.subset sC)
    let rj := nondividerRepartition hM (v j) (Mi sA) (Mi sB) (Mi sC)
      (oracle2 j (Mi sA ∪ Mi sB)) (oracle2 j (Mi sA ∪ Mi sC)) hABM hACM
    let rk := nondividerRepartition hM (v k) (Mi sA) (Mi sB) (Mi sC)
      (oracle2 k (Mi sA ∪ Mi sB)) (oracle2 k (Mi sA ∪ Mi sC)) hABM hACM
    have hrj : RepartitionSpec M (Mi sA) (Mi sB) (Mi sC) (v j) δ rj :=
      nondividerRepartition_spec hM (hv j) (hnn j) hABC hjBA hjCA hδ0 hδ1 hABM hACM
        (horacle2 h1 j (by simp [j]) sB (by simp [j, sA, sB]))
        (horacle2 h1 j (by simp [j]) sC (by simp [j, sA, sC]))
    have hrk : RepartitionSpec M (Mi sA) (Mi sB) (Mi sC) (v k) δ rk :=
      nondividerRepartition_spec hM (hv k) (hnn k) hABC hkBA hkCA hδ0 hδ1 hABM hACM
        (horacle2 h1 k (by simp [k]) sB (by simp [j, sA, sB]))
        (horacle2 h1 k (by simp [k]) sC (by simp [j, sA, sC]))
    have h910j : (9 / 10 - ε) * mmsVal M 3 (v j) ≤ min (v j rj.P1) (v j rj.P2) := by
      have := mmsVal_nonneg hM 3 (hv j) (hnn j); nlinarith [hrj.ge_910]
    have h910k : (9 / 10 - ε) * mmsVal M 3 (v k) ≤ min (v k rk.P1) (v k rk.P2) := by
      have := mmsVal_nonneg hM 3 (hv k) (hnn k); nlinarith [hrk.ge_910]
    by_cases h2Aj : max (v k rj.P1) (v k rj.P2) < v k rj.L
    · dsimp only [j, k, sA, sB, sC, rj, rk] at h2Aj ⊢
      simp only [h2Aj, ↓reduceDIte]
      obtain ⟨hW1a, hW1s, hW1i, hW1r, hW1l⟩ := stage23_2A_single_spec hM hv hnn hε0
        hij hik hjk hsAB hsAC hsBC hMi_eps hABC hjBA hjCA hrj h2Aj
      have hsafe_k := stage23_safe_tri hM hv hij hik hjk hMi_alloc hMi_eps hrj.zl
        hrj.triAlloc hrj.efx h910j
      by_cases h2Ak : max (v j rk.P1) (v j rk.P2) < v j rk.L
      · dsimp only [j, k, sA, sB, sC, rj, rk] at h2Ak ⊢
        simp only [h2Ak, ↓reduceDIte]
        obtain ⟨hW2a, hW2s, hW2i, hW2r, hW2l⟩ := stage23_2A_single_spec hM hv hnn hε0
          hik hij hjk.symm hsAB hsAC hsBC hMi_eps hABC hkBA hkCA hrk h2Ak
        have hsafe_j := stage23_safe_tri hM hv hik hij hjk.symm hMi_alloc hMi_eps hrk.zl
          hrk.triAlloc hrk.efx h910k
        refine ⟨hW1a, hW2a, hW1s, hW2s, hW1i, hW2i, fun t ht ↦ ?_, fun t ht ↦ ?_⟩
        · rcases other_cover i t ht with rfl | rfl
          · exact Or.inr (by simpa [j] using hsafe_j)
          · exact Or.inr (by simpa [j, k, hjk.symm] using hsafe_k)
        · rcases other_cover i t ht with rfl | rfl
          · simp only [↓reduceIte]
            linarith [le_max_left (GameTheory.bundleMin Mi (v j))
              (GameTheory.bundleMin (tripleAlloc rk.P1 rk.P2 rk.L) (v j)),
              le_max_right (GameTheory.bundleMin Mi (v j))
              (GameTheory.bundleMin (tripleAlloc rk.P1 rk.P2 rk.L) (v j))]
          · simp only [hjk.symm, ↓reduceIte]
            linarith [le_max_left (GameTheory.bundleMin Mi (v k))
              (GameTheory.bundleMin (tripleAlloc rj.P1 rj.P2 rj.L) (v k)),
              le_max_right (GameTheory.bundleMin Mi (v k))
              (GameTheory.bundleMin (tripleAlloc rj.P1 rj.P2 rj.L) (v k))]
      · dsimp only [j, k, sA, sB, sC, rj, rk] at h2Ak ⊢
        simp only [h2Ak, ↓reduceDIte]
        refine ⟨hW1a, hW1a, hW1s, hW1s, hW1i, hW1i, fun t ht ↦ ?_, fun t ht ↦ ?_⟩
        · rcases other_cover i t ht with rfl | rfl
          · exact Or.inl (by simp)
          · exact Or.inr (by simpa [j, k, hjk.symm] using hsafe_k)
        · rcases other_cover i t ht with rfl | rfl
          · simp only [↓reduceIte, max_self]; linarith
          · simp only [hjk.symm, ↓reduceIte]
            linarith [le_max_right (GameTheory.bundleMin Mi (v k))
              (GameTheory.bundleMin (tripleAlloc rj.P1 rj.P2 rj.L) (v k))]
    · dsimp only [j, k, sA, sB, sC, rj, rk] at h2Aj ⊢
      simp only [h2Aj, ↓reduceDIte]
      by_cases h2Ak : max (v j rk.P1) (v j rk.P2) < v j rk.L
      · dsimp only [j, k, sA, sB, sC, rj, rk] at h2Ak ⊢
        simp only [h2Ak, ↓reduceDIte]
        obtain ⟨hW2a, hW2s, hW2i, hW2r, hW2l⟩ := stage23_2A_single_spec hM hv hnn hε0
          hik hij hjk.symm hsAB hsAC hsBC hMi_eps hABC hkBA hkCA hrk h2Ak
        have hsafe_j := stage23_safe_tri hM hv hik hij hjk.symm hMi_alloc hMi_eps hrk.zl
          hrk.triAlloc hrk.efx h910k
        refine ⟨hW2a, hW2a, hW2s, hW2s, hW2i, hW2i, fun t ht ↦ ?_, fun t ht ↦ ?_⟩
        · rcases other_cover i t ht with rfl | rfl
          · exact Or.inr (by simpa [j, k, hjk] using hsafe_j)
          · exact Or.inl (by simp)
        · rcases other_cover i t ht with rfl | rfl
          · simp only [hjk, ↓reduceIte]
            linarith [le_max_right (GameTheory.bundleMin Mi (v j))
              (GameTheory.bundleMin (tripleAlloc rk.P1 rk.P2 rk.L) (v j))]
          · simp only [↓reduceIte, max_self]; linarith
      · dsimp only [j, k, sA, sB, sC, rj, rk] at h2Ak ⊢
        simp only [h2Ak, ↓reduceDIte]
        push Not at h2Aj h2Ak
        obtain ⟨hRja, hRjs, hRj_safe, hRji, hRj_cases, hRj_le, hRj_min, hRji_bm⟩ :=
          stage23_2B_single_spec hM hv hnn hδ0 hδ_ε hij hik hjk hMi_alloc hMi_eps hrj h2Aj
        obtain ⟨hRka, hRks, hRk_safe, hRki, hRk_cases, hRk_le, hRk_min, hRki_bm⟩ :=
          stage23_2B_single_spec hM hv hnn hδ0 hδ_ε hik hij hjk.symm hMi_alloc hMi_eps hrk h2Ak
        let Rj := subcase2BAlloc v i j k rj; let Rk := subcase2BAlloc v i k j rk
        have hmin_eq_Pj : min (v j (Rj j)) (v j (Rj k)) = min (v j rj.P1) (v j rj.P2) :=
          hRj_cases.elim (fun h ↦ by dsimp only [Rj, j, k]; rw [h.1, h.2])
            (fun h ↦ by dsimp only [Rj, j, k]; rw [h.1, h.2, min_comm])
        have hmin_eq_Pk : min (v k (Rk k)) (v k (Rk j)) = min (v k rk.P1) (v k rk.P2) :=
          hRk_cases.elim (fun h ↦ by dsimp only [Rk, j, k]; rw [h.1, h.2])
            (fun h ↦ by dsimp only [Rk, j, k]; rw [h.1, h.2, min_comm])
        have hj_Lk_le : v j rk.L ≤ min (v j rj.P1) (v j rj.P2) := by
          refine le_trans ?_ hrj.ge_maxBC
          rcases hrk.zl with ⟨_, h⟩ | ⟨_, h⟩ <;> rw [h]
          exacts [le_max_right _ _, le_max_left _ _]
        have hk_Lk_le : v k rk.L ≤ min (v k rk.P1) (v k rk.P2) := by
          refine le_trans ?_ hrk.ge_maxBC
          rcases hrk.zl with ⟨_, h⟩ | ⟨_, h⟩ <;> rw [h]
          exacts [le_max_right _ _, le_max_left _ _]
        have hk_Lj_le : v k rj.L ≤ min (v k rk.P1) (v k rk.P2) := by
          refine le_trans ?_ hrk.ge_maxBC
          rcases hrj.zl with ⟨_, h⟩ | ⟨_, h⟩ <;> rw [h]
          exacts [le_max_right _ _, le_max_left _ _]
        have hj_Lj_le : v j rj.L ≤ min (v j rj.P1) (v j rj.P2) := by
          refine le_trans ?_ hrj.ge_maxBC
          rcases hrj.zl with ⟨_, h⟩ | ⟨_, h⟩ <;> rw [h]
          exacts [le_max_right _ _, le_max_left _ _]
        by_cases htrig_j : min (v j (Rj j)) (v j (Rj k)) < min (v j (Rk j)) (v j (Rk k))
        · dsimp only [j, k, sA, sB, sC, rj, rk, Rj, Rk] at htrig_j ⊢
          simp only [htrig_j, ↓reduceDIte]
          exact stage3FixPair_spec hM hv hnn hij hik hjk hMi_alloc hMi_eps hABC hrk.zl
            hrk.pairAlloc hRk_cases (by linarith) (by rw [min_comm, hmin_eq_Pk]; exact hk_Lk_le)
            (by linarith) (by rw [min_comm, hmin_eq_Pk]; exact h910k)
        · dsimp only [j, k, sA, sB, sC, rj, rk, Rj, Rk] at htrig_j ⊢
          simp only [htrig_j, ↓reduceDIte]
          by_cases htrig_k : min (v k (Rk k)) (v k (Rk j)) < min (v k (Rj k)) (v k (Rj j))
          · dsimp only [j, k, sA, sB, sC, rj, rk, Rj, Rk] at htrig_k ⊢
            simp only [htrig_k, ↓reduceDIte]
            exact stage3FixPair_spec hM hv hnn hik hij hjk.symm hMi_alloc hMi_eps hABC hrj.zl
              hrj.pairAlloc hRj_cases (by linarith) (by rw [min_comm, hmin_eq_Pj]; exact hj_Lj_le)
              (by linarith) (by rw [min_comm, hmin_eq_Pj]; exact h910j)
          · dsimp only [j, k, sA, sB, sC, rj, rk, Rj, Rk] at htrig_k ⊢
            simp only [htrig_k, ↓reduceDIte]
            push Not at htrig_j htrig_k
            refine ⟨hRja, hRka, hRjs, hRks, hRji_bm, hRki_bm, fun t ht ↦ ?_, fun t ht ↦ ?_⟩
            · rcases other_cover i t ht with rfl | rfl
              · exact Or.inr (by simpa [j] using hRk_safe)
              · exact Or.inr (by simpa [j, k, hjk.symm] using hRj_safe)
            · rcases other_cover i t ht with rfl | rfl
              · simp only [↓reduceIte]
                exact stage23_2B_no_trigger_sum hM (hv j) hij hik hjk hRka hRk_le htrig_j
                  (hRki ▸ hj_Lk_le.trans hRj_min)
              · simp only [hjk.symm, ↓reduceIte]
                have h := stage23_2B_no_trigger_sum hM (hv k) hik hij hjk.symm (Mi := Mi) hRja
                  hRj_le htrig_k (hRji ▸ hk_Lj_le.trans hRk_min)
                linarith

end StageTwoThree

end Papers.arxiv_2602_14668
