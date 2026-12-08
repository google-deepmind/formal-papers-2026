/-
Copyright (c) 2026 Chunyang Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution:
   Formalization of: Hongyang Liu, Chunyang Wang, Yitong Yin, Yiyao Zhang, and Can Zhou,
   "A Counting and Sampling Lovász Local Lemma", arXiv:2608.08616v3,
   https://arxiv.org/abs/2608.08616 (author-contributed under the Google CLA and Apache-2.0).
-/

public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Pi
public import PaperLib.Combinatorics.LabeledTree.Cayley
public import PaperLib.Probability.Combinatorics.LocalLemmaDistribution

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Fintype.Card
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Probability.Distributions.Uniform
import Mathlib.Probability.Independence.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import PaperLib.Probability.Combinatorics.LovaszLocalLemma

/-!
# Preliminaries: CSPs, Dependency Graphs, 2-Trees, LLL, and Tree Enumeration

This module formalizes Sections 1 and 2 (and Lemma 12) of
Hongyang Liu, Chunyang Wang, Yitong Yin, Yiyao Zhang, and Can Zhou,
"A Counting and Sampling Lovász Local Lemma" (`arXiv:2608.08616v3`):

1. **Constraint Satisfaction Problems (`CSPFormula`)**: variable spaces `Assignment V Q`,
   constraint satisfaction/violation, solution sets `solSet` ($\Omega_{\mathcal{C}}$),
   partition functions `partitionFun` ($Z(\mathcal{C})$), uniform product probability
   `uniformProb` ($\mathbb{P}$), conditional probability `condProb`, uniform solution
   distribution `solMeasure` ($\mu_{\mathcal{C}}$), and the symmetric Counting and Sampling
   LLL Condition $4 e p (D + 1)^2 \le 1$ (`CountingLLLCondition`).
2. **Dependency graph, square graph, and $2$-trees** (Definitions 1–2): `depGraph`
   ($G(\mathcal{C})$), `sqGraph` ($G^2$), inclusive neighborhoods `inclNbr` ($\Gamma^+$)
   and `inclNbrTwo` ($\Gamma^{\le 2}$), `IsTwoTree`, and `twoTrees`
   ($\mathfrak{T}_{\mathcal{C},c_0}$).
3. **Disjoint-scope independence** under the uniform product distribution on `Assignment V Q`.
4. **Lovász Local Lemma (Theorem 2.1) and Haeupler–Saha–Srinivasan conditional LLL
   (Theorem 2.2)** proved directly via `PaperLib.Probability.Combinatorics.LocalLemmaDistribution`.
5. **Rooted connected-subset and $2$-tree enumeration** (Lemma 12, Lemma 1, Corollary 1)
   proved via `PaperLib.Combinatorics.LabeledTree.Cayley.fintypeCard_isTree`.
-/

public section

open Finset
open scoped BigOperators Nat

namespace Papers.arxiv_2608_08616

/-! ### 1. Constraint Satisfaction Problems and Uniform Product Probability -/

/-- A full assignment to variables `V` with finite variable domains `Q : V → Type*`. -/
abbrev Assignment (V : Type*) (Q : V → Type*) : Type _ :=
  ∀ v : V, Q v

/-- Restriction of a full assignment `σ` to a finite subset of variables `S`. -/
@[expose] def restrictAssign {V : Type*} {Q : V → Type*} (σ : Assignment V Q) (S : Finset V) :
    ∀ v : {v : V // v ∈ S}, Q v.1 :=
  fun v => σ v.1

/-- A Constraint Satisfaction Problem formula `Φ = (V, Q, C)` with finite variable scopes
and Boolean local constraint functions. -/
structure CSPFormula (V : Type*) (Q : V → Type*) (C : Type*) where
  /-- Scope `vbl(c) ⊆ V` of each constraint `c`. -/
  vbl : C → Finset V
  /-- Every constraint has nonempty scope. -/
  vbl_nonempty : ∀ c, (vbl c).Nonempty
  /-- Boolean evaluation function on local assignments to `vbl(c)`. -/
  eval : (c : C) → (∀ v : {v : V // v ∈ vbl c}, Q v.1) → Bool

namespace CSPFormula

variable {V : Type*} {Q : V → Type*} {C : Type*}

/-- Whether assignment `σ` satisfies constraint `c`. -/
@[expose] def satisfies (Φ : CSPFormula V Q C) (c : C) (σ : Assignment V Q) : Bool :=
  Φ.eval c (restrictAssign σ (Φ.vbl c))

/-- Whether assignment `σ` violates constraint `c`. -/
@[expose] def violates (Φ : CSPFormula V Q C) (c : C) (σ : Assignment V Q) : Bool :=
  !Φ.satisfies c σ

/-- Combined variable scope `vbl(𝒞) = ⋃_{c ∈ 𝒞} vbl(c)` of a constraint subfamily `𝒞`. -/
@[expose] def vblSet [DecidableEq V] (Φ : CSPFormula V Q C) (𝒞 : Finset C) : Finset V :=
  𝒞.biUnion Φ.vbl

/-- Solution set `Ω_𝒞` of assignments satisfying every constraint in `𝒞`. -/
@[expose] def solSet [Fintype V] [∀ v, Fintype (Q v)] [DecidableEq V]
    (Φ : CSPFormula V Q C) (𝒞 : Finset C) : Finset (Assignment V Q) :=
  Finset.univ.filter (fun σ => ∀ c ∈ 𝒞, Φ.satisfies c σ = true)

/-- Partition function `Z(𝒞) = |Ω_𝒞|`. -/
@[expose] def partitionFun [Fintype V] [∀ v, Fintype (Q v)] [DecidableEq V]
    (Φ : CSPFormula V Q C) (𝒞 : Finset C) : ℕ :=
  (Φ.solSet 𝒞).card

/-- Event `¬c` of assignments violating constraint `c`. -/
@[expose] def violSet [Fintype V] [∀ v, Fintype (Q v)] [DecidableEq V]
    (Φ : CSPFormula V Q C) (c : C) : Finset (Assignment V Q) :=
  Finset.univ.filter (fun σ => Φ.violates c σ = true)

/-- Joint violation event `⋀_{c ∈ T} ¬c`. -/
@[expose] def allViolSet [Fintype V] [∀ v, Fintype (Q v)] [DecidableEq V]
    (Φ : CSPFormula V Q C) (T : Finset C) : Finset (Assignment V Q) :=
  Finset.univ.filter (fun σ => ∀ c ∈ T, Φ.violates c σ = true)

end CSPFormula

section UniformProbability

variable {V : Type*} {Q : V → Type*}

/-- Uniform product probability `ℙ[E] = |E| / |Q|` on the finite assignment space. -/
@[expose] noncomputable def uniformProb [Fintype V] [DecidableEq V] [∀ v, Fintype (Q v)]
    (E : Finset (Assignment V Q)) : ℝ :=
  (E.card : ℝ) / (Fintype.card (Assignment V Q) : ℝ)

/-- Conditional probability `ℙ[E | F] = |E ∩ F| / |F|` (guarded by `F.Nonempty` in lemmas). -/
@[expose] noncomputable def condProb [Fintype V] [∀ v, DecidableEq (Q v)]
    (E F : Finset (Assignment V Q)) : ℝ :=
  ((E ∩ F).card : ℝ) / (F.card : ℝ)

lemma uniformProb_nonneg [Fintype V] [DecidableEq V] [∀ v, Fintype (Q v)]
    (E : Finset (Assignment V Q)) : 0 ≤ uniformProb E := by
  unfold uniformProb
  positivity

lemma uniformProb_le_one [Fintype V] [DecidableEq V] [∀ v, Fintype (Q v)]
    (E : Finset (Assignment V Q)) : uniformProb E ≤ 1 := by
  unfold uniformProb
  by_cases h0 : Fintype.card (Assignment V Q) = 0
  · simp [h0]
  · have hpos : (0 : ℝ) < Fintype.card (Assignment V Q) := by positivity
    rw [div_le_one hpos]
    exact_mod_cast Finset.card_le_univ E

lemma uniformProb_univ [Fintype V] [DecidableEq V] [∀ v, Fintype (Q v)] [∀ v, Nonempty (Q v)] :
    uniformProb (Finset.univ : Finset (Assignment V Q)) = 1 := by
  unfold uniformProb
  rw [Finset.card_univ, div_self (by positivity)]

lemma condProb_eq_div [Fintype V] [DecidableEq V] [∀ v, Fintype (Q v)]
    [∀ v, DecidableEq (Q v)] [∀ v, Nonempty (Q v)] (E F : Finset (Assignment V Q)) :
    condProb E F = uniformProb (E ∩ F) / uniformProb F := by
  unfold condProb uniformProb
  have hpos : (Fintype.card (Assignment V Q) : ℝ) ≠ 0 := by positivity
  field_simp [hpos]

lemma condProb_nonneg [Fintype V] [∀ v, DecidableEq (Q v)]
    (E F : Finset (Assignment V Q)) : 0 ≤ condProb E F := by
  unfold condProb
  positivity

lemma condProb_le_one [Fintype V] [∀ v, DecidableEq (Q v)]
    (E F : Finset (Assignment V Q)) : condProb E F ≤ 1 := by
  unfold condProb
  by_cases hF : F.card = 0
  · simp [hF]
  · have hpos : (0 : ℝ) < F.card := by positivity
    rw [div_le_one hpos]
    exact_mod_cast Finset.card_le_card Finset.inter_subset_right

end UniformProbability

namespace CSPFormula

variable {V : Type*} {Q : V → Type*} {C : Type*}

/-- Probability `ℙ[𝒞]` that all constraints in `𝒞` are satisfied. -/
@[expose] noncomputable def satProb [Fintype V] [∀ v, Fintype (Q v)] [DecidableEq V]
    (Φ : CSPFormula V Q C) (𝒞 : Finset C) : ℝ :=
  uniformProb (Φ.solSet 𝒞)

/-- Violation probability `p_c = ℙ[¬c]` of constraint `c`. -/
@[expose] noncomputable def violProb [Fintype V] [∀ v, Fintype (Q v)] [DecidableEq V]
    (Φ : CSPFormula V Q C) (c : C) : ℝ :=
  uniformProb (Φ.violSet c)

/-- Uniform solution distribution `μ_𝒞` on `Ω_𝒞` (zero outside `Ω_𝒞`). -/
@[expose] noncomputable def solMeasure [Fintype V] [∀ v, Fintype (Q v)] [DecidableEq V]
    [∀ v, DecidableEq (Q v)] (Φ : CSPFormula V Q C) (𝒞 : Finset C) (σ : Assignment V Q) : ℝ :=
  if σ ∈ Φ.solSet 𝒞 then (1 : ℝ) / (Φ.partitionFun 𝒞 : ℝ) else 0

lemma mem_solSet_iff [Fintype V] [∀ v, Fintype (Q v)] [DecidableEq V]
    (Φ : CSPFormula V Q C) (𝒞 : Finset C) (σ : Assignment V Q) :
    σ ∈ Φ.solSet 𝒞 ↔ ∀ c ∈ 𝒞, Φ.satisfies c σ = true := by
  simp [solSet]

lemma mem_violSet_iff [Fintype V] [∀ v, Fintype (Q v)] [DecidableEq V]
    (Φ : CSPFormula V Q C) (c : C) (σ : Assignment V Q) :
    σ ∈ Φ.violSet c ↔ Φ.satisfies c σ = false := by
  simp [violSet, violates]

lemma mem_allViolSet_iff [Fintype V] [∀ v, Fintype (Q v)] [DecidableEq V]
    (Φ : CSPFormula V Q C) (T : Finset C) (σ : Assignment V Q) :
    σ ∈ Φ.allViolSet T ↔ ∀ c ∈ T, Φ.satisfies c σ = false := by
  simp [allViolSet, violates]

lemma solSet_empty [Fintype V] [∀ v, Fintype (Q v)] [DecidableEq V]
    (Φ : CSPFormula V Q C) :
    Φ.solSet ∅ = Finset.univ := by
  ext σ; simp [solSet]

lemma partitionFun_empty [Fintype V] [∀ v, Fintype (Q v)] [DecidableEq V]
    (Φ : CSPFormula V Q C) :
    Φ.partitionFun ∅ = Fintype.card (Assignment V Q) := by
  simp [partitionFun, solSet_empty]

lemma solSet_anti [Fintype V] [∀ v, Fintype (Q v)] [DecidableEq V]
    (Φ : CSPFormula V Q C) {𝒞₁ 𝒞₂ : Finset C} (h : 𝒞₁ ⊆ 𝒞₂) :
    Φ.solSet 𝒞₂ ⊆ Φ.solSet 𝒞₁ := by
  intro σ hσ
  rw [mem_solSet_iff] at hσ ⊢
  exact fun c hc => hσ c (h hc)

lemma partitionFun_anti [Fintype V] [∀ v, Fintype (Q v)] [DecidableEq V]
    (Φ : CSPFormula V Q C) {𝒞₁ 𝒞₂ : Finset C} (h : 𝒞₁ ⊆ 𝒞₂) :
    Φ.partitionFun 𝒞₂ ≤ Φ.partitionFun 𝒞₁ :=
  Finset.card_le_card (Φ.solSet_anti h)

lemma solSet_union [Fintype V] [∀ v, Fintype (Q v)] [DecidableEq V] [DecidableEq C]
    [∀ v, DecidableEq (Q v)] (Φ : CSPFormula V Q C) (𝒞₁ 𝒞₂ : Finset C) :
    Φ.solSet (𝒞₁ ∪ 𝒞₂) = Φ.solSet 𝒞₁ ∩ Φ.solSet 𝒞₂ := by
  ext σ
  simp only [mem_solSet_iff, Finset.mem_union, Finset.mem_inter]
  exact ⟨fun h => ⟨fun c hc => h c (Or.inl hc), fun c hc => h c (Or.inr hc)⟩,
    fun ⟨h₁, h₂⟩ c hc => hc.elim (h₁ c) (h₂ c)⟩

lemma solSet_insert [Fintype V] [∀ v, Fintype (Q v)] [DecidableEq V] [DecidableEq C]
    [∀ v, DecidableEq (Q v)] (Φ : CSPFormula V Q C) (c : C) (𝒞 : Finset C) :
    Φ.solSet (insert c 𝒞) = Φ.solSet 𝒞 \ Φ.violSet c := by
  ext σ
  simp only [mem_solSet_iff, Finset.mem_insert, Finset.mem_sdiff, mem_violSet_iff]
  constructor
  · intro h
    refine ⟨fun c' hc' => h c' (Or.inr hc'), ?_⟩
    rw [h c (Or.inl rfl)]
    decide
  · rintro ⟨h𝒞, hnot⟩ c' (rfl | hc')
    · cases h : Φ.satisfies c' σ
      · exact absurd h hnot
      · rfl
    · exact h𝒞 c' hc'

lemma partitionFun_erase_eq_add [Fintype V] [∀ v, Fintype (Q v)] [DecidableEq V] [DecidableEq C]
    [∀ v, DecidableEq (Q v)] (Φ : CSPFormula V Q C) {𝒞 : Finset C} {c₀ : C} (hc₀ : c₀ ∈ 𝒞) :
    Φ.partitionFun (𝒞.erase c₀) =
      Φ.partitionFun 𝒞 + (Φ.violSet c₀ ∩ Φ.solSet (𝒞.erase c₀)).card := by
  have hdisj : Disjoint (Φ.solSet 𝒞) (Φ.violSet c₀ ∩ Φ.solSet (𝒞.erase c₀)) := by
    rw [Finset.disjoint_left]
    intro σ h₁ h₂
    rw [mem_solSet_iff] at h₁
    rw [Finset.mem_inter, mem_violSet_iff] at h₂
    have := h₁ c₀ hc₀
    rw [h₂.1] at this
    exact Bool.false_ne_true this
  have hunion : Φ.solSet 𝒞 ∪ (Φ.violSet c₀ ∩ Φ.solSet (𝒞.erase c₀)) = Φ.solSet (𝒞.erase c₀) := by
    ext σ
    simp only [Finset.mem_union, Finset.mem_inter, mem_solSet_iff, mem_violSet_iff,
      Finset.mem_erase]
    constructor
    · rintro (h | ⟨_, h⟩) c ⟨_, hc⟩
      · exact h c hc
      · exact h c ⟨by assumption, hc⟩
    · intro h
      cases h0 : Φ.satisfies c₀ σ with
      | false => exact Or.inr ⟨rfl, h⟩
      | true =>
        refine Or.inl fun c hc => ?_
        by_cases heq : c = c₀
        · subst heq; exact h0
        · exact h c ⟨heq, hc⟩
  calc Φ.partitionFun (𝒞.erase c₀)
      = (Φ.solSet (𝒞.erase c₀)).card := rfl
    _ = (Φ.solSet 𝒞 ∪ (Φ.violSet c₀ ∩ Φ.solSet (𝒞.erase c₀))).card := by rw [hunion]
    _ = Φ.partitionFun 𝒞 + (Φ.violSet c₀ ∩ Φ.solSet (𝒞.erase c₀)).card :=
        Finset.card_union_of_disjoint hdisj

end CSPFormula

/-! ### 2. Dependency Graph, Square Graph, Parameters, and 2-Trees -/

/-- The square graph `G^2` of a simple graph `G`: distinct vertices at distance `≤ 2`. -/
@[expose] def sqGraph {α : Type*} (G : SimpleGraph α) : SimpleGraph α where
  Adj u v := u ≠ v ∧ (G.Adj u v ∨ ∃ w, G.Adj u w ∧ G.Adj w v)
  symm := ⟨by
    rintro u v ⟨hne, h | ⟨w, h₁, h₂⟩⟩
    · exact ⟨hne.symm, Or.inl h.symm⟩
    · exact ⟨hne.symm, Or.inr ⟨w, h₂.symm, h₁.symm⟩⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- A $2$-tree in a simple graph `G` (Definition 2): a nonempty set `T` independent in `G`
and connected in `G^2`. -/
@[expose] def IsTwoTree {α : Type*} (G : SimpleGraph α) (T : Finset α) : Prop :=
  T.Nonempty ∧
    (∀ u ∈ T, ∀ v ∈ T, ¬G.Adj u v) ∧
    ((sqGraph G).induce (T : Set α)).Connected

namespace CSPFormula

variable {V : Type*} {Q : V → Type*} {C : Type*}

/-- Dependency graph `G(𝒞)` (Definition 1) as a `SimpleGraph C` with edges only inside `𝒞`. -/
@[expose] def depGraph [DecidableEq V] (Φ : CSPFormula V Q C) (𝒞 : Finset C) : SimpleGraph C where
  Adj c c' := c ∈ 𝒞 ∧ c' ∈ 𝒞 ∧ c ≠ c' ∧ (Φ.vbl c ∩ Φ.vbl c').Nonempty
  symm := ⟨by
    rintro c c' ⟨h₁, h₂, hne, ⟨v, hv⟩⟩
    exact ⟨h₂, h₁, hne.symm, ⟨v, by simpa [Finset.inter_comm] using hv⟩⟩⟩
  loopless := ⟨fun _ h => h.2.2.1 rfl⟩

instance instDecidableRelDepGraph [DecidableEq V] [DecidableEq C]
    (Φ : CSPFormula V Q C) (𝒞 : Finset C) : DecidableRel (Φ.depGraph 𝒞).Adj :=
  fun _ _ => inferInstanceAs (Decidable (_ ∧ _ ∧ _ ∧ _))

instance instDecidableRelSqDepGraph [DecidableEq V] [DecidableEq C]
    (Φ : CSPFormula V Q C) (𝒞 : Finset C) : DecidableRel (sqGraph (Φ.depGraph 𝒞)).Adj :=
  fun c u => decidable_of_iff
    (c ≠ u ∧ ((Φ.depGraph 𝒞).Adj c u ∨
      ∃ w ∈ 𝒞, (Φ.depGraph 𝒞).Adj c w ∧ (Φ.depGraph 𝒞).Adj w u))
    ⟨fun ⟨hne, h⟩ => ⟨hne, h.imp id fun ⟨w, _, h1, h2⟩ => ⟨w, h1, h2⟩⟩,
     fun ⟨hne, h⟩ => ⟨hne, h.imp id fun ⟨w, h1, h2⟩ => ⟨w, h1.2.1, h1, h2⟩⟩⟩

/-- Inclusive neighborhood `Γ^+_𝒞(𝒟)` in `G(𝒞)` (distance `≤ 1` from `𝒟`). -/
@[expose] def inclNbr [DecidableEq V] [DecidableEq C]
    (Φ : CSPFormula V Q C) (𝒞 𝒟 : Finset C) : Finset C :=
  𝒞.filter (fun c => c ∈ 𝒟 ∨ ∃ u ∈ 𝒟, (Φ.depGraph 𝒞).Adj c u)

/-- Inclusive distance-2 neighborhood `Γ^{≤2}_𝒞(𝒟)` in `G(𝒞)` (distance `≤ 2` from `𝒟`). -/
@[expose] def inclNbrTwo [DecidableEq V] [DecidableEq C]
    (Φ : CSPFormula V Q C) (𝒞 𝒟 : Finset C) : Finset C :=
  𝒞.filter (fun c => c ∈ 𝒟 ∨ ∃ u ∈ 𝒟, (sqGraph (Φ.depGraph 𝒞)).Adj c u)

/-- Dependency degree of `c` inside `𝒞`. -/
@[expose] def depDeg [DecidableEq V] [DecidableEq C]
    (Φ : CSPFormula V Q C) (𝒞 : Finset C) (c : C) : ℕ :=
  (𝒞.filter (fun c' => (Φ.depGraph 𝒞).Adj c c')).card

/-- Maximum dependency degree `D` of `𝒞`. -/
@[expose] def maxDepDeg [DecidableEq V] [DecidableEq C]
    (Φ : CSPFormula V Q C) (𝒞 : Finset C) : ℕ :=
  𝒞.sup (Φ.depDeg 𝒞)

/-- Maximum scope width `k` of `𝒞`. -/
@[expose] def maxWidth (Φ : CSPFormula V Q C) (𝒞 : Finset C) : ℕ :=
  𝒞.sup (fun c => (Φ.vbl c).card)

/-- Maximum violation probability `p` of `𝒞` (0 if `𝒞 = ∅`). -/
@[expose] noncomputable def maxViolProb [Fintype V] [∀ v, Fintype (Q v)] [DecidableEq V]
    (Φ : CSPFormula V Q C) (𝒞 : Finset C) : ℝ :=
  if h : 𝒞.Nonempty then (𝒞.image Φ.violProb).max' (h.image _) else 0

/-- Family `𝔗_{𝒞, c₀}` of all $2$-trees in `G(𝒞)` contained in `𝒞` and containing `c₀`. -/
@[expose] noncomputable def twoTrees [DecidableEq V]
    (Φ : CSPFormula V Q C) (𝒞 : Finset C) (c₀ : C) : Finset (Finset C) :=
  @Finset.filter (Finset C) (fun T => c₀ ∈ T ∧ IsTwoTree (Φ.depGraph 𝒞) T)
    (Classical.decPred _) 𝒞.powerset

lemma depGraph_mono [DecidableEq V] (Φ : CSPFormula V Q C) {𝒞₁ 𝒞₂ : Finset C} (h : 𝒞₁ ⊆ 𝒞₂)
    {c c' : C} (hadj : (Φ.depGraph 𝒞₁).Adj c c') : (Φ.depGraph 𝒞₂).Adj c c' :=
  ⟨h hadj.1, h hadj.2.1, hadj.2.2.1, hadj.2.2.2⟩

lemma depDeg_mono [DecidableEq V] [DecidableEq C] (Φ : CSPFormula V Q C)
    {𝒞₁ 𝒞₂ : Finset C} (h : 𝒞₁ ⊆ 𝒞₂) (c : C) :
    Φ.depDeg 𝒞₁ c ≤ Φ.depDeg 𝒞₂ c := by
  unfold depDeg
  refine Finset.card_le_card fun c' hc' => ?_
  rw [Finset.mem_filter] at hc' ⊢
  exact ⟨h hc'.1, Φ.depGraph_mono h hc'.2⟩

lemma depDeg_le_maxDepDeg [DecidableEq V] [DecidableEq C] (Φ : CSPFormula V Q C)
    {𝒞 : Finset C} {c : C} (hc : c ∈ 𝒞) :
    Φ.depDeg 𝒞 c ≤ Φ.maxDepDeg 𝒞 :=
  Finset.le_sup (f := Φ.depDeg 𝒞) hc

lemma violProb_le_maxViolProb [Fintype V] [∀ v, Fintype (Q v)] [DecidableEq V]
    (Φ : CSPFormula V Q C) {𝒞 : Finset C} {c : C} (hc : c ∈ 𝒞) :
    Φ.violProb c ≤ Φ.maxViolProb 𝒞 := by
  have hne : 𝒞.Nonempty := ⟨c, hc⟩
  unfold maxViolProb
  simp only [hne, ↓reduceDIte]
  exact Finset.le_max' _ _ (Finset.mem_image_of_mem _ hc)

end CSPFormula

/-- Maximum domain size `q = max_{v ∈ V} |Q_v|`. -/
@[expose] def maxDomainSize (V : Type*) (Q : V → Type*) [Fintype V] [∀ v, Fintype (Q v)] : ℕ :=
  Finset.univ.sup (fun v => Fintype.card (Q v))

/-- Condition 1 (Counting and Sampling LLL Condition, Eq. (2)): `4 e p (D + 1)^2 ≤ 1`. -/
@[expose] def CountingLLLCondition (p : ℝ) (D : ℕ) : Prop :=
  4 * Real.exp 1 * p * ((D : ℝ) + 1) ^ 2 ≤ 1

/-- Bundled local-lemma condition for a CSP formula `(Φ, 𝒞)` with parameters `(p, D)`. -/
structure CSPFormula.SatisfiesCountingLLL {V : Type*} {Q : V → Type*} {C : Type*}
    [Fintype V] [∀ v, Fintype (Q v)] [DecidableEq V] [DecidableEq C]
    (Φ : CSPFormula V Q C) (𝒞 : Finset C) (p : ℝ) (D : ℕ) : Prop where
  /-- Nonnegativity of violation bound `p`. -/
  p_nonneg : 0 ≤ p
  /-- Standing non-degeneracy `D ≥ 1`. -/
  one_le_D : 1 ≤ D
  /-- Dependency degree upper bound. -/
  depDeg_le : ∀ c ∈ 𝒞, Φ.depDeg 𝒞 c ≤ D
  /-- Violation probability upper bound. -/
  violProb_le : ∀ c ∈ 𝒞, Φ.violProb c ≤ p
  /-- Counting and Sampling LLL Condition `4 e p (D + 1)^2 ≤ 1`. -/
  lll : CountingLLLCondition p D

lemma CSPFormula.SatisfiesCountingLLL.mono {V : Type*} {Q : V → Type*} {C : Type*}
    [Fintype V] [∀ v, Fintype (Q v)] [DecidableEq V] [DecidableEq C]
    {Φ : CSPFormula V Q C} {𝒞 𝒟 : Finset C} {p : ℝ} {D : ℕ}
    (h : Φ.SatisfiesCountingLLL 𝒞 p D) (hsub : 𝒟 ⊆ 𝒞) :
    Φ.SatisfiesCountingLLL 𝒟 p D where
  p_nonneg := h.p_nonneg
  one_le_D := h.one_le_D
  depDeg_le c hc := (Φ.depDeg_mono hsub c).trans (h.depDeg_le c (hsub hc))
  violProb_le c hc := h.violProb_le c (hsub hc)
  lll := h.lll

/-! ### 3. Disjoint-Scope Independence on Product Assignment Spaces -/

section DisjointScopeIndependence

variable {V : Type*} {Q : V → Type*}

/-- An event `E ⊆ Assignment V Q` depends only on variables in `S`. -/
@[expose] def DependsOnlyOn (E : Finset (Assignment V Q)) (S : Finset V) : Prop :=
  ∀ σ τ : Assignment V Q, (∀ v ∈ S, σ v = τ v) → (σ ∈ E ↔ τ ∈ E)

lemma dependsOnlyOn_mono {E : Finset (Assignment V Q)} {S₁ S₂ : Finset V}
    (hE : DependsOnlyOn E S₁) (hsub : S₁ ⊆ S₂) : DependsOnlyOn E S₂ :=
  fun σ τ heq => hE σ τ (fun v hv => heq v (hsub hv))

lemma dependsOnlyOn_inter [Fintype V] [DecidableEq V] [∀ v, DecidableEq (Q v)]
    {E₁ E₂ : Finset (Assignment V Q)} {S₁ S₂ : Finset V}
    (h₁ : DependsOnlyOn E₁ S₁) (h₂ : DependsOnlyOn E₂ S₂) :
    DependsOnlyOn (E₁ ∩ E₂) (S₁ ∪ S₂) := by
  intro σ τ heq
  simp only [Finset.mem_inter]
  rw [h₁ σ τ (fun v hv => heq v (Finset.mem_union_left S₂ hv)),
      h₂ σ τ (fun v hv => heq v (Finset.mem_union_right S₁ hv))]

lemma dependsOnlyOn_solSet [Fintype V] [DecidableEq V] [∀ v, Fintype (Q v)]
    {C : Type*} (Φ : CSPFormula V Q C) (𝒞 : Finset C) :
    DependsOnlyOn (Φ.solSet 𝒞) (Φ.vblSet 𝒞) := by
  intro σ τ heq
  simp only [CSPFormula.mem_solSet_iff]
  refine forall₂_congr fun c hc => ?_
  have hres : restrictAssign σ (Φ.vbl c) = restrictAssign τ (Φ.vbl c) := by
    funext ⟨v, hv⟩
    exact heq v (Finset.mem_biUnion.mpr ⟨c, hc, hv⟩)
  simp [CSPFormula.satisfies, hres]

lemma dependsOnlyOn_violSet [Fintype V] [DecidableEq V] [∀ v, Fintype (Q v)]
    {C : Type*} (Φ : CSPFormula V Q C) (c : C) :
    DependsOnlyOn (Φ.violSet c) (Φ.vbl c) := by
  intro σ τ heq
  simp only [CSPFormula.mem_violSet_iff]
  have hres : restrictAssign σ (Φ.vbl c) = restrictAssign τ (Φ.vbl c) := by
    funext ⟨v, hv⟩
    exact heq v hv
  simp [CSPFormula.satisfies, hres]

lemma dependsOnlyOn_allViolSet [Fintype V] [DecidableEq V] [∀ v, Fintype (Q v)]
    {C : Type*} (Φ : CSPFormula V Q C) (T : Finset C) :
    DependsOnlyOn (Φ.allViolSet T) (Φ.vblSet T) := by
  intro σ τ heq
  simp only [CSPFormula.mem_allViolSet_iff]
  refine forall₂_congr fun c hc => ?_
  have hres : restrictAssign σ (Φ.vbl c) = restrictAssign τ (Φ.vbl c) := by
    funext ⟨v, hv⟩
    exact heq v (Finset.mem_biUnion.mpr ⟨c, hc, hv⟩)
  simp [CSPFormula.satisfies, hres]

/-- Product factorization of `uniformProb` for events depending on disjoint variable sets. -/
theorem uniformProb_inter_of_disjoint [Fintype V] [DecidableEq V] [∀ v, Fintype (Q v)]
    [∀ v, DecidableEq (Q v)] [∀ v, Nonempty (Q v)]
    {E₁ E₂ : Finset (Assignment V Q)} {S₁ S₂ : Finset V}
    (h₁ : DependsOnlyOn E₁ S₁) (h₂ : DependsOnlyOn E₂ S₂) (hdisj : Disjoint S₁ S₂) :
    uniformProb (E₁ ∩ E₂) = uniformProb E₁ * uniformProb E₂ := by
  let split3 : Assignment V Q ≃
      ((v : {v : V // v ∈ S₁}) → Q v.1) ×
      ((v : {v : V // v ∈ S₂}) → Q v.1) ×
      ((v : {v : V // v ∉ S₁ ∪ S₂}) → Q v.1) :=
    { toFun := fun σ => (fun v => σ v.1, fun v => σ v.1, fun v => σ v.1)
      invFun := fun ⟨p₁, p₂, p₃⟩ v =>
        if h1 : v ∈ S₁ then p₁ ⟨v, h1⟩
        else if h2 : v ∈ S₂ then p₂ ⟨v, h2⟩
        else p₃ ⟨v, by simp [h1, h2]⟩
      left_inv := fun σ => by
        funext v
        by_cases h1 : v ∈ S₁
        · simp [h1]
        · by_cases h2 : v ∈ S₂ <;> simp [h1, h2]
      right_inv := fun ⟨p₁, p₂, p₃⟩ => by
        refine Prod.ext ?_ (Prod.ext ?_ ?_)
        · funext ⟨v, hv⟩; simp [hv]
        · funext ⟨v, hv⟩
          have h1 : v ∉ S₁ := Finset.disjoint_right.mp hdisj hv
          simp [h1, hv]
        · funext ⟨v, hv⟩
          have h12 : v ∉ S₁ ∧ v ∉ S₂ := by simpa [Finset.mem_union] using hv
          simp [h12.1, h12.2] }
  let P₁ := Finset.univ.filter (fun f : (v : {v : V // v ∈ S₁}) → Q v.1 =>
    ∃ σ ∈ E₁, restrictAssign σ S₁ = f)
  let P₂ := Finset.univ.filter (fun f : (v : {v : V // v ∈ S₂}) → Q v.1 =>
    ∃ σ ∈ E₂, restrictAssign σ S₂ = f)
  let U₁ : Finset ((v : {v : V // v ∈ S₁}) → Q v.1) := Finset.univ
  let U₂ : Finset ((v : {v : V // v ∈ S₂}) → Q v.1) := Finset.univ
  let U₃ : Finset ((v : {v : V // v ∉ S₁ ∪ S₂}) → Q v.1) := Finset.univ
  have hcard_total : Fintype.card (Assignment V Q) = U₁.card * (U₂.card * U₃.card) := by
    rw [Fintype.card_congr split3, Fintype.card_prod, Fintype.card_prod]
    simp [U₁, U₂, U₃]
  have hcard_E1 : E₁.card = P₁.card * (U₂.card * U₃.card) := by
    have hbij : E₁.card = (P₁ ×ˢ (U₂ ×ˢ U₃)).card := by
      refine Finset.card_bij (fun σ _ => split3 σ) ?_ ?_ ?_
      · intro σ hσ
        simp only [Finset.mem_product, U₂, U₃, Finset.mem_univ, and_true, P₁, Finset.mem_filter,
          true_and]
        exact ⟨σ, hσ, rfl⟩
      · intro σ₁ _ σ₂ _ h; exact split3.injective h
      · intro p hp
        simp only [Finset.mem_product, P₁, Finset.mem_filter, Finset.mem_univ, true_and] at hp
        rcases hp.1 with ⟨σ₀, hσ₀, hres⟩
        refine ⟨split3.symm p, ?_, split3.apply_symm_apply p⟩
        refine (h₁ σ₀ (split3.symm p) ?_).mp hσ₀
        intro v hv
        have := congrFun hres ⟨v, hv⟩
        simpa [split3, restrictAssign, hv] using this
    rw [hbij, Finset.card_product, Finset.card_product]
  have hcard_E2 : E₂.card = U₁.card * (P₂.card * U₃.card) := by
    have hbij : E₂.card = (U₁ ×ˢ (P₂ ×ˢ U₃)).card := by
      refine Finset.card_bij (fun σ _ => split3 σ) ?_ ?_ ?_
      · intro σ hσ
        simp only [Finset.mem_product, U₁, U₃, Finset.mem_univ, true_and, and_true, P₂,
          Finset.mem_filter]
        exact ⟨σ, hσ, rfl⟩
      · intro σ₁ _ σ₂ _ h; exact split3.injective h
      · intro p hp
        simp only [Finset.mem_product, P₂, Finset.mem_filter, Finset.mem_univ, true_and] at hp
        rcases hp.2.1 with ⟨σ₀, hσ₀, hres⟩
        refine ⟨split3.symm p, ?_, split3.apply_symm_apply p⟩
        refine (h₂ σ₀ (split3.symm p) ?_).mp hσ₀
        intro v hv
        have h1 : v ∉ S₁ := Finset.disjoint_right.mp hdisj hv
        have := congrFun hres ⟨v, hv⟩
        simpa [split3, restrictAssign, h1, hv] using this
    rw [hbij, Finset.card_product, Finset.card_product]
  have hcard_inter : (E₁ ∩ E₂).card = P₁.card * (P₂.card * U₃.card) := by
    have hbij : (E₁ ∩ E₂).card = (P₁ ×ˢ (P₂ ×ˢ U₃)).card := by
      refine Finset.card_bij (fun σ _ => split3 σ) ?_ ?_ ?_
      · intro σ hσ
        rw [Finset.mem_inter] at hσ
        simp only [Finset.mem_product, U₃, Finset.mem_univ, and_true, P₁, P₂, Finset.mem_filter,
          true_and]
        exact ⟨⟨σ, hσ.1, rfl⟩, ⟨σ, hσ.2, rfl⟩⟩
      · intro σ₁ _ σ₂ _ h; exact split3.injective h
      · intro p hp
        simp only [Finset.mem_product, P₁, P₂, Finset.mem_filter, Finset.mem_univ, true_and] at hp
        rcases hp.1 with ⟨σ₁, hσ₁, hres₁⟩
        rcases hp.2.1 with ⟨σ₂, hσ₂, hres₂⟩
        refine ⟨split3.symm p, Finset.mem_inter.mpr ⟨?_, ?_⟩, split3.apply_symm_apply p⟩
        · refine (h₁ σ₁ (split3.symm p) ?_).mp hσ₁
          intro v hv
          have := congrFun hres₁ ⟨v, hv⟩
          simpa [split3, restrictAssign, hv] using this
        · refine (h₂ σ₂ (split3.symm p) ?_).mp hσ₂
          intro v hv
          have h1 : v ∉ S₁ := Finset.disjoint_right.mp hdisj hv
          have := congrFun hres₂ ⟨v, hv⟩
          simpa [split3, restrictAssign, h1, hv] using this
    rw [hbij, Finset.card_product, Finset.card_product]
  unfold uniformProb
  have hU1 : (U₁.card : ℝ) ≠ 0 := by
    have : 0 < Fintype.card ((v : {v : V // v ∈ S₁}) → Q v.1) := Fintype.card_pos
    simpa [U₁] using ne_of_gt (Nat.cast_pos.mpr this : (0 : ℝ) < _)
  have hU2 : (U₂.card : ℝ) ≠ 0 := by
    have : 0 < Fintype.card ((v : {v : V // v ∈ S₂}) → Q v.1) := Fintype.card_pos
    simpa [U₂] using ne_of_gt (Nat.cast_pos.mpr this : (0 : ℝ) < _)
  have hU3 : (U₃.card : ℝ) ≠ 0 := by
    have : 0 < Fintype.card ((v : {v : V // v ∉ S₁ ∪ S₂}) → Q v.1) := Fintype.card_pos
    simpa [U₃] using ne_of_gt (Nat.cast_pos.mpr this : (0 : ℝ) < _)
  rw [hcard_total, hcard_E1, hcard_E2, hcard_inter]
  push_cast
  field_simp [hU1, hU2, hU3]

/-- For an independent constraint set `T` in `G(𝒞)`, the joint violation probability factors
as `ℙ[⋀_{c ∈ T} ¬c] = ∏_{c ∈ T} p_c`. -/
theorem uniformProb_allViolSet_of_indep [Fintype V] [DecidableEq V] [∀ v, Fintype (Q v)]
    [∀ v, Nonempty (Q v)] {C : Type*} (Φ : CSPFormula V Q C) {𝒞 T : Finset C} (hT : T ⊆ 𝒞)
    (hind : ∀ u ∈ T, ∀ v ∈ T, ¬(Φ.depGraph 𝒞).Adj u v) :
    uniformProb (Φ.allViolSet T) = ∏ c ∈ T, Φ.violProb c := by
  classical
  induction T using Finset.induction with
  | empty =>
    have hE : Φ.allViolSet ∅ = Finset.univ := by ext σ; simp [CSPFormula.allViolSet]
    rw [hE, uniformProb_univ, Finset.prod_empty]
  | @insert a s ha ih =>
    have hs_sub : s ⊆ 𝒞 := Finset.Subset.trans (Finset.subset_insert a s) hT
    have hs_ind : ∀ u ∈ s, ∀ v ∈ s, ¬(Φ.depGraph 𝒞).Adj u v :=
      fun u hu v hv => hind u (Finset.mem_insert_of_mem hu) v (Finset.mem_insert_of_mem hv)
    have hdisj : Disjoint (Φ.vbl a) (Φ.vblSet s) := by
      rw [Finset.disjoint_right]
      intro v hv ha_v
      rw [CSPFormula.vblSet, Finset.mem_biUnion] at hv
      rcases hv with ⟨b, hb, hvb⟩
      have hne : a ≠ b := fun h => ha (h ▸ hb)
      have hadj : (Φ.depGraph 𝒞).Adj a b :=
        ⟨hT (Finset.mem_insert_self a s), hs_sub hb, hne, ⟨v, Finset.mem_inter.mpr ⟨ha_v, hvb⟩⟩⟩
      exact hind a (Finset.mem_insert_self a s) b (Finset.mem_insert_of_mem hb) hadj
    have hinter : Φ.allViolSet (insert a s) = Φ.violSet a ∩ Φ.allViolSet s := by
      ext σ
      simp only [CSPFormula.mem_allViolSet_iff, Finset.mem_insert, Finset.mem_inter,
        CSPFormula.mem_violSet_iff]
      exact ⟨fun h => ⟨h a (Or.inl rfl), fun b hb => h b (Or.inr hb)⟩,
        fun ⟨h₁, h₂⟩ b hb => hb.elim (fun he => he ▸ h₁) (h₂ b)⟩
    rw [hinter, uniformProb_inter_of_disjoint (dependsOnlyOn_violSet Φ a)
      (dependsOnlyOn_allViolSet Φ s) hdisj, ih hs_sub hs_ind, Finset.prod_insert ha,
      CSPFormula.violProb]

/-- Conditioning on an additional independent event leaves `condProb` unchanged. -/
theorem condProb_inter_right_of_disjoint [Fintype V] [∀ v, Finite (Q v)]
    [∀ v, DecidableEq (Q v)] [∀ v, Nonempty (Q v)]
    {E F G : Finset (Assignment V Q)} {S₁ S₂ : Finset V}
    (hE : DependsOnlyOn E S₁) (hF : DependsOnlyOn F S₁) (hG : DependsOnlyOn G S₂)
    (hdisj : Disjoint S₁ S₂) (hGne : G.Nonempty) :
    condProb E (F ∩ G) = condProb E F := by
  classical
  let _ : ∀ v, Fintype (Q v) := fun v => Fintype.ofFinite (Q v)
  have hEF : DependsOnlyOn (E ∩ F) S₁ := by
    have := dependsOnlyOn_inter hE hF
    simpa [Finset.union_idempotent] using this
  have hGpos : uniformProb G ≠ 0 := by
    unfold uniformProb
    have h1 : (0 : ℝ) < G.card := Nat.cast_pos.mpr hGne.card_pos
    have h2 : (0 : ℝ) < Fintype.card (Assignment V Q) := Nat.cast_pos.mpr Fintype.card_pos
    exact ne_of_gt (div_pos h1 h2)
  rw [condProb_eq_div, condProb_eq_div, ← Finset.inter_assoc,
      uniformProb_inter_of_disjoint hEF hG hdisj,
      uniformProb_inter_of_disjoint hF hG hdisj]
  field_simp [hGpos]

end DisjointScopeIndependence

/-! ### 4. Lovász Local Lemma (Theorem 2.1) and Conditional LLL (Theorem 2.2) -/

section LocalLemmaBridge

open MeasureTheory

/-- Discrete measurable space on each finite variable domain, scoped locally for the LLL bridge. -/
@[instance_reducible]
private def discreteMS (α : Type*) : MeasurableSpace α := ⊤

private lemma isProbabilityMeasure_uniformOfFinset_univ (α : Type*) [Fintype α] [Nonempty α]
    [MeasurableSpace α] [MeasurableSingletonClass α] :
    IsProbabilityMeasure (Measure.uniformOfFinset (Finset.univ : Finset α)) := by
  refine ⟨?_⟩
  rw [Measure.uniformOfFinset_apply]
  have hpos : (Fintype.card α : ENNReal) ≠ 0 := by positivity
  have htop : (Fintype.card α : ENNReal) ≠ ⊤ := ENNReal.natCast_ne_top _
  simp [ENNReal.div_self hpos htop]

/-- Uniform product probability measure on `Assignment V Q` with discrete coordinate σ-algebras. -/
private noncomputable def uniformProdMeasure (V : Type*) (Q : V → Type*)
    [Fintype V] [∀ v, Fintype (Q v)] :
    @Measure (Assignment V Q) (@MeasurableSpace.pi V Q (fun v => discreteMS (Q v))) :=
  letI : ∀ v, MeasurableSpace (Q v) := fun v => discreteMS (Q v)
  Measure.pi fun v => Measure.uniformOfFinset (Finset.univ : Finset (Q v))

private lemma uniformProdMeasure_real_eq {V : Type*} {Q : V → Type*}
    [Fintype V] [DecidableEq V] [∀ v, Fintype (Q v)] [∀ v, Nonempty (Q v)]
    (E : Finset (Assignment V Q)) :
    letI : ∀ v, MeasurableSpace (Q v) := fun v => discreteMS (Q v)
    (uniformProdMeasure V Q).real (E : Set (Assignment V Q)) = uniformProb E := by
  let _ : ∀ v, MeasurableSpace (Q v) := fun v => discreteMS (Q v)
  have _ : ∀ v, MeasurableSingletonClass (Q v) := fun _ => ⟨fun _ => trivial⟩
  have _ : ∀ v, IsProbabilityMeasure (Measure.uniformOfFinset (Finset.univ : Finset (Q v))) :=
    fun v => isProbabilityMeasure_uniformOfFinset_univ (Q v)
  have hsingle : ∀ σ : Assignment V Q,
      uniformProdMeasure V Q {σ} = (Fintype.card (Assignment V Q) : ENNReal)⁻¹ := by
    intro σ
    have hset : ({σ} : Set (Assignment V Q)) = Set.univ.pi (fun v => {σ v}) := by
      ext τ; simp [funext_iff]
    rw [hset, uniformProdMeasure, Measure.pi_pi]
    have hcard : (Fintype.card (Assignment V Q) : ENNReal) =
        ∏ v : V, (Fintype.card (Q v) : ENNReal) := by
      rw [Fintype.card_pi]; push_cast; rfl
    rw [hcard, ENNReal.prod_inv_distrib (fun _ _ _ _ _ => Or.inr (ENNReal.natCast_ne_top _))]
    refine Finset.prod_congr rfl fun v _ => ?_
    simp [Measure.uniformOfFinset_apply_singleton_of_mem (Finset.mem_univ (σ v))]
  have hE : (E : Set (Assignment V Q)) = ⋃ σ ∈ E, ({σ} : Set (Assignment V Q)) := by
    ext τ; simp
  have hmeas : uniformProdMeasure V Q (E : Set (Assignment V Q)) =
      (E.card : ENNReal) * (Fintype.card (Assignment V Q) : ENNReal)⁻¹ := by
    rw [hE, measure_biUnion_finset]
    · simp only [hsingle, Finset.sum_const, nsmul_eq_mul]
    · intro x _ y _ hxy
      exact Set.disjoint_singleton.mpr hxy
    · intro x _
      exact MeasurableSet.singleton x
  rw [measureReal_def, hmeas, ENNReal.toReal_mul, ENNReal.toReal_natCast,
    ENNReal.toReal_inv, ENNReal.toReal_natCast, uniformProb, div_eq_mul_inv]

private lemma measurableSet_blockSigma_of_dependsOnlyOn {V : Type*} {Q : V → Type*}
    [∀ v, Finite (Q v)] {E : Finset (Assignment V Q)} {S : Finset V} (hE : DependsOnlyOn E S) :
    letI : ∀ v, MeasurableSpace (Q v) := fun v => discreteMS (Q v)
    MeasurableSet[TauCeti.Probability.blockSigma (fun v (σ : Assignment V Q) => σ v) (S : Set V)]
      (E : Set (Assignment V Q)) := by
  let _ : ∀ v, MeasurableSpace (Q v) := fun v => discreteMS (Q v)
  rw [TauCeti.Probability.blockSigma_coe_eq_comap_finset_restrict]
  let P : Set ((v : {v : V // v ∈ S}) → Q v.1) :=
    {f | ∃ σ ∈ E, restrictAssign σ S = f}
  refine ⟨P, ?_, ?_⟩
  · -- Every subset of a finite discrete product is measurable under `MeasurableSpace.pi`.
    have _ : ∀ v : {v : V // v ∈ S}, MeasurableSingletonClass (Q v.1) :=
      fun _ => ⟨fun _ => trivial⟩
    have _ : MeasurableSingletonClass ((v : {v : V // v ∈ S}) → Q v.1) := inferInstance
    exact P.toFinite.measurableSet
  · ext σ
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, Finset.mem_coe, P]
    constructor
    · rintro ⟨τ, hτ, heq⟩
      refine (hE τ σ ?_).mp hτ
      intro v hv
      exact congrFun heq ⟨v, hv⟩
    · intro hσ
      exact ⟨σ, hσ, rfl⟩

/-- **Theorem 2.1 (Lovász Local Lemma for CSPs)** (`thm:locallemma`):
under the asymmetric LLL condition `Eq. (6)`, `ℙ[𝒞] ≥ ∏_{c ∈ 𝒞} (1 - x(c)) > 0`. -/
theorem csp_lovasz_local_lemma {V : Type*} {Q : V → Type*} {C : Type*}
    [Fintype V] [DecidableEq V] [∀ v, Fintype (Q v)] [∀ v, Nonempty (Q v)] [DecidableEq C]
    (Φ : CSPFormula V Q C) (𝒞 : Finset C) (x : C → ℝ)
    (hx : ∀ c ∈ 𝒞, 0 < x c ∧ x c < 1)
    (hlll : ∀ c ∈ 𝒞,
      Φ.violProb c ≤ x c * ∏ c' ∈ 𝒞.filter (fun c' => (Φ.depGraph 𝒞).Adj c c'), (1 - x c')) :
    0 < ∏ c ∈ 𝒞, (1 - x c) ∧ ∏ c ∈ 𝒞, (1 - x c) ≤ Φ.satProb 𝒞 := by
  let _ : ∀ v, MeasurableSpace (Q v) := fun v => discreteMS (Q v)
  have _ : ∀ v, MeasurableSingletonClass (Q v) := fun _ => ⟨fun _ => trivial⟩
  have _ : ∀ v, IsProbabilityMeasure (Measure.uniformOfFinset (Finset.univ : Finset (Q v))) :=
    fun v => isProbabilityMeasure_uniformOfFinset_univ (Q v)
  let P := uniformProdMeasure V Q
  have hΞ_meas : ∀ v : V, Measurable (fun σ : Assignment V Q => σ v) :=
    fun v => measurable_pi_apply v
  have hΞ_indep : ProbabilityTheory.iIndepFun (fun v (σ : Assignment V Q) => σ v) P :=
    ProbabilityTheory.iIndepFun_pi (fun _ => aemeasurable_id)
  let Dg : Digraph C :=
    ⟨fun c c' => c ≠ c' ∧ ¬Disjoint (Φ.vbl c : Set V) (Φ.vbl c' : Set V)⟩
  let A : C → Set (Assignment V Q) := fun c => (Φ.violSet c : Set (Assignment V Q))
  have hDep : ProbabilityTheory.IsEventDependencyDigraph Dg A P :=
    ProbabilityTheory.isEventDependencyDigraph_of_blockSigma hΞ_meas hΞ_indep
      (fun c => (Φ.vbl c : Set V))
      (fun c => measurableSet_blockSigma_of_dependsOnlyOn (dependsOnlyOn_violSet Φ c))
      (fun _ _ hne hnd => ⟨hne.symm, hnd⟩)
  have hprod_pos : 0 < ∏ c ∈ 𝒞, (1 - x c) :=
    Finset.prod_pos fun c hc => sub_pos.mpr (hx c hc).2
  refine ⟨hprod_pos, ?_⟩
  have hout : ∀ c ∈ 𝒞, Dg.outNeighborFinsetIn 𝒞 c =
      𝒞.filter (fun c' => (Φ.depGraph 𝒞).Adj c c') := by
    intro c hc
    ext c'
    simp only [Digraph.outNeighborFinsetIn_def, Finset.mem_filter, Dg, CSPFormula.depGraph,
      Set.not_disjoint_iff, Finset.mem_coe, Finset.Nonempty, Finset.mem_inter]
    constructor
    · rintro ⟨hc', hne, _, v, hv1, hv2⟩
      exact ⟨hc', hc, hc', hne.symm, v, hv1, hv2⟩
    · rintro ⟨hc', _, _, hne, v, hv1, hv2⟩
      exact ⟨hc', hne.symm, hne, v, hv1, hv2⟩
  have hA : ∀ c ∈ 𝒞, P.real (A c) ≤ x c * ∏ j ∈ Dg.outNeighborFinsetIn 𝒞 c, (1 - x j) := by
    intro c hc
    rw [hout c hc, uniformProdMeasure_real_eq]
    exact hlll c hc
  have _ : IsProbabilityMeasure P := hΞ_indep.iIndep.isProbabilityMeasure
  have hbound := ProbabilityTheory.asymmetric_lovasz_local_lemma_le hDep
    (fun c hc => ⟨le_of_lt (hx c hc).1, (hx c hc).2⟩) hA
  have hset_eq : (⋂ c ∈ 𝒞, (A c)ᶜ) = (Φ.solSet 𝒞 : Set (Assignment V Q)) := by
    ext σ
    simp only [Set.mem_iInter, Set.mem_compl_iff, A, Finset.mem_coe,
      CSPFormula.mem_violSet_iff, CSPFormula.mem_solSet_iff]
    refine forall₂_congr fun c _ => ?_
    cases Φ.satisfies c σ <;> simp
  rw [hset_eq, uniformProdMeasure_real_eq] at hbound
  exact hbound

/-- **Theorem 2.2 (Haeupler–Saha–Srinivasan Conditional LLL)** (`thm:HSS`):
for any event `E` determined by variables `S`, under the asymmetric LLL condition `Eq. (6)`,
`ℙ[E | 𝒞] ≤ ℙ[E] * ∏_{c ∈ 𝒞, vbl(c) ∩ S ≠ ∅} (1 - x(c))⁻¹`. -/
theorem csp_haeupler_saha_srinivasan {V : Type*} {Q : V → Type*} {C : Type*}
    [Fintype V] [DecidableEq V] [∀ v, Fintype (Q v)] [∀ v, DecidableEq (Q v)]
    [∀ v, Nonempty (Q v)] [DecidableEq C]
    (Φ : CSPFormula V Q C) (𝒞 : Finset C) (x : C → ℝ)
    (hx : ∀ c ∈ 𝒞, 0 < x c ∧ x c < 1)
    (hlll : ∀ c ∈ 𝒞,
      Φ.violProb c ≤ x c * ∏ c' ∈ 𝒞.filter (fun c' => (Φ.depGraph 𝒞).Adj c c'), (1 - x c'))
    (E : Finset (Assignment V Q)) (S : Finset V) (hE : DependsOnlyOn E S) :
    condProb E (Φ.solSet 𝒞) ≤
      uniformProb E *
        ∏ c ∈ 𝒞.filter (fun c => (Φ.vbl c ∩ S).Nonempty), (1 - x c)⁻¹ := by
  let _ : ∀ v, MeasurableSpace (Q v) := fun v => discreteMS (Q v)
  have _ : ∀ v, MeasurableSingletonClass (Q v) := fun _ => ⟨fun _ => trivial⟩
  have _ : ∀ v, IsProbabilityMeasure (Measure.uniformOfFinset (Finset.univ : Finset (Q v))) :=
    fun v => isProbabilityMeasure_uniformOfFinset_univ (Q v)
  let P := uniformProdMeasure V Q
  have hΞ_meas : ∀ v : V, Measurable (fun σ : Assignment V Q => σ v) :=
    fun v => measurable_pi_apply v
  have hΞ_indep : ProbabilityTheory.iIndepFun (fun v (σ : Assignment V Q) => σ v) P :=
    ProbabilityTheory.iIndepFun_pi (fun _ => aemeasurable_id)
  let Dg : Digraph C :=
    ⟨fun c c' => c ≠ c' ∧ ¬Disjoint (Φ.vbl c : Set V) (Φ.vbl c' : Set V)⟩
  let A : C → Set (Assignment V Q) := fun c => (Φ.violSet c : Set (Assignment V Q))
  have hout : ∀ c ∈ 𝒞, Dg.outNeighborFinsetIn 𝒞 c =
      𝒞.filter (fun c' => (Φ.depGraph 𝒞).Adj c c') := by
    intro c hc
    ext c'
    simp only [Digraph.outNeighborFinsetIn_def, Finset.mem_filter, Dg, CSPFormula.depGraph,
      Set.not_disjoint_iff, Finset.mem_coe, Finset.Nonempty, Finset.mem_inter]
    constructor
    · rintro ⟨hc', hne, _, v, hv1, hv2⟩
      exact ⟨hc', hc, hc', hne.symm, v, hv1, hv2⟩
    · rintro ⟨hc', _, _, hne, v, hv1, hv2⟩
      exact ⟨hc', hne.symm, hne, v, hv1, hv2⟩
  have hA : ∀ c ∈ 𝒞, P.real (A c) ≤ x c * ∏ j ∈ Dg.outNeighborFinsetIn 𝒞 c, (1 - x j) := by
    intro c hc
    rw [hout c hc, uniformProdMeasure_real_eq]
    exact hlll c hc
  let N := 𝒞.filter (fun c => (Φ.vbl c ∩ S).Nonempty)
  have hNsub : N ⊆ 𝒞 := Finset.filter_subset _ _
  have hNcover : ∀ j ∈ 𝒞, ¬Disjoint (S : Set V) (Φ.vbl j : Set V) → j ∈ N := by
    intro j hj hnd
    rw [Finset.mem_filter]
    refine ⟨hj, ?_⟩
    rw [Set.not_disjoint_iff] at hnd
    rcases hnd with ⟨v, hvS, hvj⟩
    exact ⟨v, Finset.mem_inter.mpr ⟨hvj, hvS⟩⟩
  have hbound := ProbabilityTheory.asymmetric_lovasz_local_lemma_inter_compl_le_of_blockSigma
    hΞ_meas hΞ_indep
    (fun c => measurableSet_blockSigma_of_dependsOnlyOn (dependsOnlyOn_violSet Φ c))
    (D := Dg) (fun _ _ hne hnd => ⟨hne.symm, hnd⟩)
    (fun c hc => ⟨le_of_lt (hx c hc).1, (hx c hc).2⟩) hA
    (measurableSet_blockSigma_of_dependsOnlyOn hE) hNsub hNcover
  have hset_eq : (⋂ c ∈ 𝒞, (A c)ᶜ) = (Φ.solSet 𝒞 : Set (Assignment V Q)) := by
    ext σ
    simp only [Set.mem_iInter, Set.mem_compl_iff, A, Finset.mem_coe,
      CSPFormula.mem_violSet_iff, CSPFormula.mem_solSet_iff]
    refine forall₂_congr fun c _ => ?_
    cases Φ.satisfies c σ <;> simp
  rw [hset_eq, ← Finset.coe_inter, uniformProdMeasure_real_eq, uniformProdMeasure_real_eq,
    uniformProdMeasure_real_eq] at hbound
  have hsat_pos : 0 < uniformProb (Φ.solSet 𝒞) := by
    have hlll_res := csp_lovasz_local_lemma Φ 𝒞 x hx hlll
    exact lt_of_lt_of_le hlll_res.1 hlll_res.2
  rw [condProb_eq_div, div_le_iff₀ hsat_pos]
  simpa [Finset.prod_inv_distrib] using hbound

/-- Arithmetic helper: under `4 e p (D + 1)^2 ≤ 1` and `1 ≤ D`, `1.2 p D ≤ 0.1` and
`p ≤ 1.2 p (1 - 1.2 p)^D`. -/
lemma countingLLL_weight_bound {p : ℝ} {D : ℕ} (hp0 : 0 ≤ p) (hD : 1 ≤ D)
    (hlll : CountingLLLCondition p D) :
    (1.2 : ℝ) * p * (D : ℝ) ≤ 0.1 ∧
    (1.2 : ℝ) * p < 1 ∧
    p ≤ (1.2 : ℝ) * p * (1 - (1.2 : ℝ) * p) ^ D := by
  have he : (2.71 : ℝ) < Real.exp 1 := by
    have := Real.exp_one_gt_d9
    linarith
  have hDpos : (1 : ℝ) ≤ (D : ℝ) := by exact_mod_cast hD
  have hDsq : (4 : ℝ) * (D : ℝ) ≤ ((D : ℝ) + 1) ^ 2 := by nlinarith
  have hpD : p * (D : ℝ) ≤ 1 / (16 * Real.exp 1) := by
    have h1 : 4 * Real.exp 1 * p * (4 * (D : ℝ)) ≤ 1 := by
      have : 4 * Real.exp 1 * p * (4 * (D : ℝ)) ≤ 4 * Real.exp 1 * p * ((D : ℝ) + 1) ^ 2 := by
        gcongr
      exact this.trans hlll
    have hpos : (0 : ℝ) < 16 * Real.exp 1 := by positivity
    rw [le_div_iff₀ hpos]
    linarith
  have h12pD : (1.2 : ℝ) * p * (D : ℝ) ≤ 0.1 := by
    have h1 : (1.2 : ℝ) / (16 * Real.exp 1) ≤ 0.1 := by
      rw [div_le_iff₀ (by positivity)]
      linarith
    calc (1.2 : ℝ) * p * (D : ℝ) = (1.2 : ℝ) * (p * (D : ℝ)) := by ring
      _ ≤ (1.2 : ℝ) * (1 / (16 * Real.exp 1)) := by gcongr
      _ = (1.2 : ℝ) / (16 * Real.exp 1) := by ring
      _ ≤ 0.1 := h1
  have h12p_lt : (1.2 : ℝ) * p < 1 := by
    have : (1.2 : ℝ) * p ≤ (1.2 : ℝ) * p * (D : ℝ) := by nlinarith
    linarith
  refine ⟨h12pD, h12p_lt, ?_⟩
  have hbern : 1 - (D : ℝ) * ((1.2 : ℝ) * p) ≤ (1 - (1.2 : ℝ) * p) ^ D := by
    have hge : (-2 : ℝ) ≤ -((1.2 : ℝ) * p) := by linarith
    have := one_add_mul_le_pow hge D
    simpa [sub_eq_add_neg, mul_comm] using this
  have h09 : (0.9 : ℝ) ≤ (1 - (1.2 : ℝ) * p) ^ D := by linarith
  have h108 : p ≤ (1.2 : ℝ) * p * 0.9 := by linarith
  calc p ≤ (1.2 : ℝ) * p * 0.9 := h108
    _ ≤ (1.2 : ℝ) * p * (1 - (1.2 : ℝ) * p) ^ D := by gcongr

/-- Under Condition 1, every subfamily `𝒟 ⊆ 𝒞` has strictly positive partition function
`Z(𝒟) > 0`. -/
theorem CSPFormula.partitionFun_pos_of_countingLLL {V : Type*} {Q : V → Type*} {C : Type*}
    [Fintype V] [DecidableEq V] [∀ v, Fintype (Q v)] [∀ v, Nonempty (Q v)] [DecidableEq C]
    (Φ : CSPFormula V Q C) {𝒞 : Finset C} {p : ℝ} {D : ℕ}
    (h : Φ.SatisfiesCountingLLL 𝒞 p D) :
    0 < Φ.partitionFun 𝒞 := by
  by_cases hp : p = 0
  · -- Every constraint has violation probability 0, so every assignment satisfies all constraints.
    have hall : Φ.solSet 𝒞 = Finset.univ := by
      ext σ
      simp only [CSPFormula.mem_solSet_iff, Finset.mem_univ, iff_true]
      intro c hc
      have hvp : Φ.violProb c = 0 :=
        le_antisymm ((h.violProb_le c hc).trans (by rw [hp])) (uniformProb_nonneg _)
      have hcard0 : (Φ.violSet c).card = 0 := by
        unfold CSPFormula.violProb uniformProb at hvp
        have hpos : (Fintype.card (Assignment V Q) : ℝ) ≠ 0 := by positivity
        have := (div_eq_zero_iff.mp hvp).resolve_right hpos
        exact_mod_cast this
      have hnot : σ ∉ Φ.violSet c := by
        rw [Finset.card_eq_zero.mp hcard0]; simp
      rw [CSPFormula.mem_violSet_iff] at hnot
      cases hsat : Φ.satisfies c σ
      · exact absurd hsat hnot
      · rfl
    rw [CSPFormula.partitionFun, hall, Finset.card_univ]
    exact Fintype.card_pos
  · have hp_pos : 0 < p := lt_of_le_of_ne h.p_nonneg (Ne.symm hp)
    obtain ⟨_, h12p_lt, hstep⟩ := countingLLL_weight_bound h.p_nonneg h.one_le_D h.lll
    have hsat := csp_lovasz_local_lemma Φ 𝒞 (fun _ => (1.2 : ℝ) * p)
      (fun _ _ => ⟨by positivity, h12p_lt⟩)
      (fun c hc => by
        rw [Finset.prod_const]
        have hdeg : (𝒞.filter (fun c' => (Φ.depGraph 𝒞).Adj c c')).card ≤ D :=
          h.depDeg_le c hc
        have hpow : (1 - (1.2 : ℝ) * p) ^ D ≤
            (1 - (1.2 : ℝ) * p) ^ (𝒞.filter (fun c' => (Φ.depGraph 𝒞).Adj c c')).card :=
          pow_le_pow_of_le_one (by linarith) (by linarith) hdeg
        calc Φ.violProb c ≤ p := h.violProb_le c hc
          _ ≤ (1.2 : ℝ) * p * (1 - (1.2 : ℝ) * p) ^ D := hstep
          _ ≤ (1.2 : ℝ) * p * (1 - (1.2 : ℝ) * p) ^
                (𝒞.filter (fun c' => (Φ.depGraph 𝒞).Adj c c')).card := by gcongr)
    have hpos : 0 < Φ.satProb 𝒞 := lt_of_lt_of_le hsat.1 hsat.2
    unfold CSPFormula.satProb uniformProb at hpos
    have hden : (0 : ℝ) < Fintype.card (Assignment V Q) := Nat.cast_pos.mpr Fintype.card_pos
    have hnum : (0 : ℝ) < (Φ.solSet 𝒞).card := (div_pos_iff_of_pos_right hden).mp hpos
    exact_mod_cast hnum

/-- Symmetric specialization of Theorem 2.2 under Condition 1 with weight `x(c) = 1.2 p`. -/
theorem CSPFormula.condProb_le_of_countingLLL {V : Type*} {Q : V → Type*} {C : Type*}
    [Fintype V] [DecidableEq V] [∀ v, Fintype (Q v)] [∀ v, DecidableEq (Q v)]
    [∀ v, Nonempty (Q v)] [DecidableEq C]
    (Φ : CSPFormula V Q C) {𝒞 : Finset C} {p : ℝ} {D : ℕ}
    (h : Φ.SatisfiesCountingLLL 𝒞 p D)
    (E : Finset (Assignment V Q)) (S : Finset V) (hE : DependsOnlyOn E S) :
    condProb E (Φ.solSet 𝒞) ≤
      uniformProb E *
        ((1 - (1.2 : ℝ) * p) ^ (𝒞.filter (fun c => (Φ.vbl c ∩ S).Nonempty)).card)⁻¹ := by
  by_cases hp : p = 0
  · have hall : Φ.solSet 𝒞 = Finset.univ := by
      ext σ
      simp only [CSPFormula.mem_solSet_iff, Finset.mem_univ, iff_true]
      intro c hc
      have hvp : Φ.violProb c = 0 :=
        le_antisymm ((h.violProb_le c hc).trans (by rw [hp])) (uniformProb_nonneg _)
      have hcard0 : (Φ.violSet c).card = 0 := by
        unfold CSPFormula.violProb uniformProb at hvp
        have hpos : (Fintype.card (Assignment V Q) : ℝ) ≠ 0 := by positivity
        exact_mod_cast (div_eq_zero_iff.mp hvp).resolve_right hpos
      have hnot : σ ∉ Φ.violSet c := by
        rw [Finset.card_eq_zero.mp hcard0]; simp
      rw [CSPFormula.mem_violSet_iff] at hnot
      cases hsat : Φ.satisfies c σ
      · exact absurd hsat hnot
      · rfl
    rw [hall, condProb_eq_div, Finset.inter_univ, uniformProb_univ, div_one, hp]
    simp
  · have hp_pos : 0 < p := lt_of_le_of_ne h.p_nonneg (Ne.symm hp)
    obtain ⟨_, h12p_lt, hstep⟩ := countingLLL_weight_bound h.p_nonneg h.one_le_D h.lll
    have hbound := csp_haeupler_saha_srinivasan Φ 𝒞 (fun _ => (1.2 : ℝ) * p)
      (fun _ _ => ⟨by positivity, h12p_lt⟩)
      (fun c hc => by
        rw [Finset.prod_const]
        have hdeg : (𝒞.filter (fun c' => (Φ.depGraph 𝒞).Adj c c')).card ≤ D :=
          h.depDeg_le c hc
        have hpow : (1 - (1.2 : ℝ) * p) ^ D ≤
            (1 - (1.2 : ℝ) * p) ^ (𝒞.filter (fun c' => (Φ.depGraph 𝒞).Adj c c')).card :=
          pow_le_pow_of_le_one (by linarith) (by linarith) hdeg
        calc Φ.violProb c ≤ p := h.violProb_le c hc
          _ ≤ (1.2 : ℝ) * p * (1 - (1.2 : ℝ) * p) ^ D := hstep
          _ ≤ (1.2 : ℝ) * p * (1 - (1.2 : ℝ) * p) ^
                (𝒞.filter (fun c' => (Φ.depGraph 𝒞).Adj c c')).card := by gcongr)
      E S hE
    simpa [Finset.prod_const, inv_pow] using hbound

end LocalLemmaBridge

/-! ### 5. Rooted Connected Subsets and 2-Tree Enumeration (Lemma 12, Lemma 1, Corollary 1) -/

section TreeCounting

/-- Rooted tree coefficient `υ_t = t^{t - 1} / t!` from Lemma 12. -/
@[expose] noncomputable def upsilon (t : ℕ) : ℝ :=
  (t : ℝ) ^ (t - 1) / (t.factorial : ℝ)

lemma upsilon_one : upsilon 1 = 1 := by
  simp [upsilon]

lemma upsilon_pos {t : ℕ} (ht : 1 ≤ t) : 0 < upsilon t := by
  unfold upsilon
  have htpos : (0 : ℝ) < (t : ℝ) := by exact_mod_cast ht
  positivity

/-- Elementary ratio bound `υ_t ≤ e^{t - 1}` for all `t ≥ 1`. -/
theorem upsilon_le_exp_pow {t : ℕ} (ht : 1 ≤ t) : upsilon t ≤ Real.exp 1 ^ (t - 1) := by
  induction t, ht using Nat.le_induction with
  | base => simp [upsilon]
  | succ m hm ih =>
    have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
    have hstep : upsilon (m + 1) = upsilon m * (1 + 1 / (m : ℝ)) ^ (m - 1) := by
      unfold upsilon
      rw [Nat.add_sub_cancel, Nat.factorial_succ]
      push_cast
      have h1 : (1 + 1 / (m : ℝ)) = ((m : ℝ) + 1) / (m : ℝ) := by field_simp
      rw [h1, div_pow]
      have hpow : ((m : ℝ) + 1) ^ m = ((m : ℝ) + 1) * ((m : ℝ) + 1) ^ (m - 1) := by
        cases m with
        | zero => omega
        | succ k => simp [pow_succ']
      rw [hpow]
      have hfact : (m.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
      have hm1 : ((m : ℝ) + 1) ≠ 0 := by positivity
      have hmpow : (m : ℝ) ^ (m - 1) ≠ 0 := by positivity
      field_simp [hfact, hm1, hmpow]
    have hratio : (1 + 1 / (m : ℝ)) ^ (m - 1) ≤ Real.exp 1 := by
      have hle : 1 + 1 / (m : ℝ) ≤ Real.exp (1 / (m : ℝ)) := by
        linarith [Real.add_one_le_exp (1 / (m : ℝ))]
      have hpow1 : (1 + 1 / (m : ℝ)) ^ (m - 1) ≤ Real.exp (1 / (m : ℝ)) ^ (m - 1) :=
        pow_le_pow_left₀ (by positivity) hle (m - 1)
      rw [← Real.exp_nat_mul] at hpow1
      have hmul : ((m - 1 : ℕ) : ℝ) * (1 / (m : ℝ)) ≤ 1 := by
        have hsub : ((m - 1 : ℕ) : ℝ) ≤ (m : ℝ) := by exact_mod_cast Nat.sub_le m 1
        rw [mul_one_div, div_le_one hm_pos]
        exact hsub
      exact hpow1.trans (Real.exp_le_exp.mpr hmul)
    calc upsilon (m + 1)
        = upsilon m * (1 + 1 / (m : ℝ)) ^ (m - 1) := hstep
      _ ≤ Real.exp 1 ^ (m - 1) * Real.exp 1 := by
          exact mul_le_mul ih hratio (by positivity) (by positivity)
      _ = Real.exp 1 ^ m := by
          cases m with
          | zero => omega
          | succ k => simp [pow_succ]

/-- Degree bound for the square graph: if every vertex of `G` has degree `≤ Δ`, then every
vertex of `sqGraph G` has degree `≤ Δ^2`. -/
theorem sqGraph_degree_le {α : Type*} [Fintype α]
    (G : SimpleGraph α) [DecidableRel G.Adj] [DecidableRel (sqGraph G).Adj]
    {Δ : ℕ} (hΔ : ∀ v : α, G.degree v ≤ Δ) (u : α) :
    (sqGraph G).degree u ≤ Δ ^ 2 := by
  classical
  have hsub : (sqGraph G).neighborFinset u ⊆
      G.neighborFinset u ∪
        (G.neighborFinset u).biUnion (fun w => (G.neighborFinset w).erase u) := by
    intro v hv
    rw [SimpleGraph.mem_neighborFinset] at hv
    rcases hv.2 with hadj | ⟨w, hw1, hw2⟩
    · exact Finset.mem_union_left _ ((G.mem_neighborFinset _ _).mpr hadj)
    · refine Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨w, ?_, ?_⟩)
      · exact (G.mem_neighborFinset _ _).mpr hw1
      · exact Finset.mem_erase.mpr ⟨hv.1.symm, (G.mem_neighborFinset _ _).mpr hw2⟩
  have hcard_le : (sqGraph G).degree u ≤
      (G.neighborFinset u).card +
        ∑ w ∈ G.neighborFinset u, ((G.neighborFinset w).erase u).card := by
    calc (sqGraph G).degree u
        = ((sqGraph G).neighborFinset u).card := rfl
      _ ≤ (G.neighborFinset u ∪
            (G.neighborFinset u).biUnion (fun w => (G.neighborFinset w).erase u)).card :=
          Finset.card_le_card hsub
      _ ≤ (G.neighborFinset u).card +
            ((G.neighborFinset u).biUnion (fun w => (G.neighborFinset w).erase u)).card :=
          Finset.card_union_le _ _
      _ ≤ (G.neighborFinset u).card +
            ∑ w ∈ G.neighborFinset u, ((G.neighborFinset w).erase u).card :=
          Nat.add_le_add_left Finset.card_biUnion_le _
  have hterm : ∀ w ∈ G.neighborFinset u, ((G.neighborFinset w).erase u).card ≤ Δ - 1 := by
    intro w hw
    have huw : u ∈ G.neighborFinset w :=
      (G.mem_neighborFinset _ _).mpr ((G.mem_neighborFinset _ _).mp hw).symm
    rw [Finset.card_erase_of_mem huw]
    exact Nat.sub_le_sub_right (hΔ w) 1
  have hsum : ∑ w ∈ G.neighborFinset u, ((G.neighborFinset w).erase u).card ≤
      (G.neighborFinset u).card * (Δ - 1) := by
    calc ∑ w ∈ G.neighborFinset u, ((G.neighborFinset w).erase u).card
        ≤ ∑ _w ∈ G.neighborFinset u, (Δ - 1) := Finset.sum_le_sum hterm
      _ = (G.neighborFinset u).card * (Δ - 1) := by simp
  have hdu : (G.neighborFinset u).card ≤ Δ := hΔ u
  cases Δ with
  | zero =>
    have h0 : (G.neighborFinset u).card = 0 := Nat.le_zero.mp hdu
    omega
  | succ d =>
    have : (G.neighborFinset u).card + (G.neighborFinset u).card * d =
        (G.neighborFinset u).card * (d + 1) := by ring
    calc (sqGraph G).degree u
        ≤ (G.neighborFinset u).card + (G.neighborFinset u).card * d := by
          simpa using hcard_le.trans (Nat.add_le_add_left hsum _)
      _ = (G.neighborFinset u).card * (d + 1) := this
      _ ≤ (d + 1) * (d + 1) := Nat.mul_le_mul_right (d + 1) hdu
      _ = (d + 1) ^ 2 := by ring

/-- Counting graph homomorphisms from a finite tree rooted at `r` into a graph of maximum degree
`≤ Δ` with prescribed root image `v`: at most `Δ^(|V(T)| - 1)` homomorphisms. -/
private lemma card_tree_hom_fixed_root.{u, w} {U : Type u} {α : Type w} [Fintype U] [DecidableEq U]
    [Fintype α] [DecidableEq α] (T : SimpleGraph U) [DecidableRel T.Adj] (hT : T.IsTree) (r : U)
    (G : SimpleGraph α) [DecidableRel G.Adj] {Δ : ℕ} (hΔ : ∀ x : α, G.degree x ≤ Δ) (v : α) :
    (Finset.univ.filter (fun f : U → α =>
      f r = v ∧ ∀ x y, T.Adj x y → G.Adj (f x) (f y))).card ≤ Δ ^ (Fintype.card U - 1) := by
  classical
  -- Strong induction on `n = Fintype.card U` by peeling a leaf `u₀ ≠ r`.
  suffices ∀ (n : ℕ) (U : Type u) [Fintype U] [DecidableEq U] (_ : Fintype.card U = n)
      (T : SimpleGraph U) [DecidableRel T.Adj] (_ : T.IsTree) (r : U),
      (Finset.univ.filter (fun f : U → α =>
        f r = v ∧ ∀ x y, T.Adj x y → G.Adj (f x) (f y))).card ≤ Δ ^ (n - 1) by
    exact this (Fintype.card U) U rfl T hT r
  intro n
  induction n with
  | zero =>
    intro U _ _ hn _ _ _ r
    exact absurd (Fintype.card_pos_iff.mpr ⟨r⟩) (by omega)
  | succ m ih =>
    intro U _ _ hn T _ hT r
    cases m with
    | zero =>
      -- Singleton tree: `f` is uniquely determined by `f r = v`.
      have hsub : (Finset.univ.filter (fun f : U → α =>
          f r = v ∧ ∀ x y, T.Adj x y → G.Adj (f x) (f y))).card ≤ 1 := by
        refine Finset.card_le_one.mpr ?_
        intro f₁ hf₁ f₂ hf₂
        rw [Finset.mem_filter] at hf₁ hf₂
        funext x
        have hxr : x = r := Fintype.card_le_one_iff.mp (by omega) x r
        rw [hxr, hf₁.2.1, hf₂.2.1]
      simpa using hsub
    | succ k =>
      -- Every tree on `k + 2 ≥ 2` vertices has a leaf `u₀ ≠ r`.
      have hcard2 : 2 ≤ Fintype.card U := by omega
      have _ : Nontrivial U := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
      -- Existence of a leaf `u₀ ≠ r` via `SimpleGraph.IsTree.sum_ncard_neighborSet_sub_one`.
      have hleaf : ∃ u₀ : U, u₀ ≠ r ∧ (T.neighborSet u₀).ncard = 1 := by
        by_contra hno
        push Not at hno
        have hpos : ∀ x : U, 1 ≤ (T.neighborSet x).ncard := fun x =>
          Nat.succ_le_of_lt (SimpleGraph.IsTree.pos_ncard_neighborSet hT x)
        have hsum_eq := SimpleGraph.IsTree.sum_ncard_neighborSet_sub_one hT
        have hsum_ge : Fintype.card U - 1 ≤ ∑ x : U, ((T.neighborSet x).ncard - 1) := by
          calc Fintype.card U - 1
              = (Finset.univ.erase r).card := by simp [Finset.card_erase_of_mem]
            _ = ∑ _x ∈ Finset.univ.erase r, 1 := by simp
            _ ≤ ∑ x ∈ Finset.univ.erase r, ((T.neighborSet x).ncard - 1) := by
                refine Finset.sum_le_sum fun x hx => ?_
                have hne : x ≠ r := (Finset.mem_erase.mp hx).1
                have := hpos x
                have := hno x hne
                omega
            _ ≤ ∑ x : U, ((T.neighborSet x).ncard - 1) :=
                Finset.sum_le_sum_of_subset (Finset.erase_subset _ _)
        omega
      rcases hleaf with ⟨u₀, hu₀_ne, hu₀_deg⟩
      obtain ⟨w, hw_set⟩ := Set.ncard_eq_one.mp hu₀_deg
      have hw_adj : T.Adj u₀ w := by
        have : w ∈ T.neighborSet u₀ := by rw [hw_set]; exact Set.mem_singleton w
        exact this
      have hw_ne : w ≠ u₀ := hw_adj.ne.symm
      let U' := {x : U // x ≠ u₀}
      let T' : SimpleGraph U' := T.induce {u₀}ᶜ
      have hT' : T'.IsTree := hT.induce_compl_singleton_of_neighborSet_eq_singleton hw_set
      have hcard' : Fintype.card U' = k + 1 := by
        have h1 := Fintype.card_subtype_compl (fun x : U => x = u₀)
        rw [Fintype.card_subtype_eq] at h1
        have h2 : Fintype.card U' = Fintype.card {x : U // ¬x = u₀} :=
          Fintype.card_congr (Equiv.refl _)
        omega
      let S := Finset.univ.filter (fun f : U → α =>
        f r = v ∧ ∀ x y, T.Adj x y → G.Adj (f x) (f y))
      let S' := Finset.univ.filter (fun g : U' → α =>
        g ⟨r, hu₀_ne.symm⟩ = v ∧ ∀ x y, T'.Adj x y → G.Adj (g x) (g y))
      have hih : S'.card ≤ Δ ^ ((k + 1) - 1) := ih U' hcard' T' hT' ⟨r, hu₀_ne.symm⟩
      -- Map each `f ∈ S` injectively into `(g ∈ S', a ∈ G.neighborFinset (g ⟨w, hw_ne⟩))`.
      have hcard_S : S.card ≤ S'.card * Δ := by
        let B := S'.sigma (fun g => G.neighborFinset (g ⟨w, hw_ne⟩))
        have hle_B : S.card ≤ B.card := by
          refine Finset.card_le_card_of_injOn
            (fun f => ⟨fun x : U' => f x.1, f u₀⟩) ?_ ?_
          · intro f hf
            rw [Finset.mem_coe, Finset.mem_filter] at hf
            rw [Finset.mem_coe, Finset.mem_sigma]
            refine ⟨?_, ?_⟩
            · rw [Finset.mem_filter]
              exact ⟨Finset.mem_univ _, hf.2.1, fun x y hxy => hf.2.2 x.1 y.1 hxy⟩
            · rw [SimpleGraph.mem_neighborFinset]
              exact hf.2.2 w u₀ hw_adj.symm
          · intro f₁ _ f₂ _ heq
            have h1 : (fun x : U' => f₁ x.1) = (fun x : U' => f₂ x.1) := by
              simpa using congrArg Sigma.fst heq
            have h2 : f₁ u₀ = f₂ u₀ := by
              simpa using congrArg Sigma.snd heq
            funext x
            by_cases hx : x = u₀
            · subst hx; exact h2
            · exact congrFun h1 ⟨x, hx⟩
        have hB_le : B.card ≤ S'.card * Δ := by
          rw [Finset.card_sigma]
          calc ∑ g ∈ S', (G.neighborFinset (g ⟨w, hw_ne⟩)).card
              ≤ ∑ _g ∈ S', Δ := Finset.sum_le_sum fun g _ => hΔ (g ⟨w, hw_ne⟩)
            _ = S'.card * Δ := by simp
        exact hle_B.trans hB_le
      calc S.card ≤ S'.card * Δ := hcard_S
        _ ≤ Δ ^ ((k + 1) - 1) * Δ := Nat.mul_le_mul_right Δ hih
        _ = Δ ^ ((k + 1 + 1) - 1) := by simp [pow_succ]

/-- **Lemma 12 (`lem:rooted-tree-coefficients`, Borgs–Chayes–Kahn–Lovász Lemma 2.1(c))**:
In a graph of maximum degree `≤ Δ`, the number of connected vertex sets of size `t ≥ 1`
containing a fixed vertex `v` is at most `υ_t * Δ^(t - 1)`. -/
theorem card_connected_subsets_le_upsilon {α : Type*} [Fintype α]
    (G : SimpleGraph α) [DecidableRel G.Adj] {Δ : ℕ} (hΔ : ∀ u : α, G.degree u ≤ Δ)
    (v : α) {t : ℕ} (ht : 1 ≤ t) :
    ((@Finset.filter (Finset α)
      (fun S => v ∈ S ∧ S.card = t ∧ (G.induce (S : Set α)).Connected)
      (Classical.decPred _) Finset.univ).card : ℝ) ≤ upsilon t * (Δ : ℝ) ^ (t - 1) := by
  classical
  let Conn := @Finset.filter (Finset α)
    (fun S => v ∈ S ∧ S.card = t ∧ (G.induce (S : Set α)).Connected)
    (Classical.decPred _) Finset.univ
  -- For `t = 1`, the only set is `{v}`, so `Conn.card ≤ 1 = upsilon 1 * Δ^0`.
  by_cases ht1 : t = 1
  · subst ht1
    have hle1 : Conn.card ≤ 1 := by
      refine Finset.card_le_one.mpr ?_
      intro S₁ hS₁ S₂ hS₂
      simp only [Conn, Finset.mem_filter, Finset.mem_univ, true_and] at hS₁ hS₂
      have h1 : S₁ = {v} := Finset.card_eq_one.mp hS₁.2.1 |>.elim fun x hx => by
        have hv : v ∈ ({x} : Finset α) := hx ▸ hS₁.1
        rw [← Finset.mem_singleton.mp hv] at hx; exact hx
      have h2 : S₂ = {v} := Finset.card_eq_one.mp hS₂.2.1 |>.elim fun x hx => by
        have hv : v ∈ ({x} : Finset α) := hx ▸ hS₂.1
        rw [← Finset.mem_singleton.mp hv] at hx; exact hx
      rw [h1, h2]
    simpa [Conn, upsilon_one] using (Nat.cast_le (α := ℝ)).mpr hle1
  have ht2 : 2 ≤ t := by omega
  let r0 : Fin t := ⟨0, by omega⟩
  -- For each `S ∈ Conn`, pick a spanning tree of `G.induce S`.
  have hspan : ∀ S : Finset α, S ∈ Conn →
      ∃ T : SimpleGraph {x : α // x ∈ S}, T ≤ G.induce (S : Set α) ∧ T.IsTree := by
    intro S hS
    simp only [Conn, Finset.mem_filter, Finset.mem_univ, true_and] at hS
    exact SimpleGraph.Connected.exists_isTree_le hS.2.2
  -- Bijections `ψ : Fin t ≃ S` with `ψ r0 = ⟨v, _⟩`: there are `(t - 1)!` of them for each `S`.
  let rootLabelings (S : Finset α) :=
    Finset.univ.filter (fun (ψ : Fin t ≃ {x : α // x ∈ S}) => (ψ r0).1 = v)
  have hcard_labelings : ∀ S ∈ Conn, (rootLabelings S).card = (t - 1).factorial := by
    intro S hS
    simp only [Conn, Finset.mem_filter, Finset.mem_univ, true_and] at hS
    have hcardS : Fintype.card {x : α // x ∈ S} = t := by simp [hS.2.1]
    -- Bijection with equivalences `{i : Fin t // i ≠ r0} ≃ {x : {x // x ∈ S} // x ≠ ⟨v, hS.1⟩}`.
    let A := {i : Fin t // i ≠ r0}
    let B := {x : {x : α // x ∈ S} // x ≠ ⟨v, hS.1⟩}
    have hcardA : Fintype.card A = t - 1 := by
      have h1 := Fintype.card_subtype_compl (fun i : Fin t => i = r0)
      rw [Fintype.card_subtype_eq, Fintype.card_fin] at h1
      exact (Fintype.card_congr (Equiv.refl _)).trans h1
    have hcardB : Fintype.card B = t - 1 := by
      have h1 := Fintype.card_subtype_compl (fun x : {x : α // x ∈ S} => x = ⟨v, hS.1⟩)
      rw [Fintype.card_subtype_eq, hcardS] at h1
      exact (Fintype.card_congr (Equiv.refl _)).trans h1
    have hbij : (rootLabelings S).card = Fintype.card (A ≃ B) := by
      refine Finset.card_bij
        (fun ψ hψ =>
          { toFun := fun i => ⟨ψ i.1, fun h => i.2 (ψ.injective (by
              have h0 : ψ r0 = ⟨v, hS.1⟩ := Subtype.ext (Finset.mem_filter.mp hψ).2
              exact h.trans h0.symm))⟩
            invFun := fun y => ⟨ψ.symm y.1, fun h => y.2 (by
              have h0 : ψ r0 = ⟨v, hS.1⟩ := Subtype.ext (Finset.mem_filter.mp hψ).2
              calc y.1 = ψ (ψ.symm y.1) := (ψ.apply_symm_apply y.1).symm
                _ = ψ r0 := by rw [h]
                _ = ⟨v, hS.1⟩ := h0)⟩
            left_inv := fun i => by ext; simp
            right_inv := fun y => by ext; simp })
        (fun _ _ => Finset.mem_univ _) ?_ ?_
      · intro ψ₁ hψ₁ ψ₂ hψ₂ heq
        ext i
        by_cases hi : i = r0
        · subst hi
          rw [(Finset.mem_filter.mp hψ₁).2, (Finset.mem_filter.mp hψ₂).2]
        · exact congrArg (fun e : A ≃ B => (e ⟨i, hi⟩).1.1) heq
      · intro e _
        let ψ : Fin t ≃ {x : α // x ∈ S} :=
          { toFun := fun i => if hi : i = r0 then ⟨v, hS.1⟩ else (e ⟨i, hi⟩).1
            invFun := fun y => if hy : y = ⟨v, hS.1⟩ then r0 else (e.symm ⟨y, hy⟩).1
            left_inv := fun i => by
              by_cases hi : i = r0
              · subst hi; simp
              · have hne : (e ⟨i, hi⟩).1 ≠ ⟨v, hS.1⟩ := (e ⟨i, hi⟩).2
                simp [hi, hne]
            right_inv := fun y => by
              by_cases hy : y = ⟨v, hS.1⟩
              · subst hy; simp
              · have hne : (e.symm ⟨y, hy⟩).1 ≠ r0 := (e.symm ⟨y, hy⟩).2
                simp [hy, hne] }
        refine ⟨ψ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [ψ]⟩, ?_⟩
        ext ⟨i, hi⟩
        simp [ψ, hi]
    rw [hbij]
    have eAB : A ≃ B := Fintype.equivOfCardEq (hcardA.trans hcardB.symm)
    rw [Fintype.card_congr (Equiv.equivCongr (Equiv.refl A) eAB.symm), Fintype.card_perm, hcardA]
  -- Count pairs `(T_tree on Fin t, hom f : Fin t → α with f r0 = v)`.
  let Trees := Finset.univ.filter (fun T : SimpleGraph (Fin t) => T.IsTree)
  let Homs (T : SimpleGraph (Fin t)) :=
    Finset.univ.filter (fun f : Fin t → α => f r0 = v ∧ ∀ x y, T.Adj x y → G.Adj (f x) (f y))
  have hinj : (Conn.sigma rootLabelings).card ≤ (Trees.sigma Homs).card := by
    refine Finset.card_le_card_of_injOn
      (fun p =>
        let T_S := if hp : p.1 ∈ Conn then Classical.choose (hspan p.1 hp) else ⊥
        let T_fin : SimpleGraph (Fin t) := T_S.comap p.2
        ⟨T_fin, fun i => (p.2 i).1⟩) ?_ ?_
    · intro ⟨S, ψ⟩ hp
      rw [Finset.mem_coe, Finset.mem_sigma] at hp
      rcases hp with ⟨hS, hψ⟩
      let T_S := Classical.choose (hspan S hS)
      have hTS := Classical.choose_spec (hspan S hS)
      have htree_fin : (T_S.comap ψ).IsTree := by
        have hiso : T_S.comap ψ ≃g T_S :=
          { toEquiv := ψ
            map_rel_iff' := Iff.rfl }
        exact SimpleGraph.Iso.isTree_iff hiso |>.mpr hTS.2
      rw [Finset.mem_coe, Finset.mem_sigma]
      refine ⟨?_, ?_⟩
      · rw [Finset.mem_filter]
        exact ⟨Finset.mem_univ _, by simpa [hS, T_S] using htree_fin⟩
      · rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ _, (Finset.mem_filter.mp hψ).2, fun x y hxy => ?_⟩
        have hxy' : T_S.Adj (ψ x) (ψ y) := by simpa [hS, T_S] using hxy
        exact hTS.1 hxy'
    · intro ⟨S₁, ψ₁⟩ _ ⟨S₂, ψ₂⟩ _ heq
      have hf : (fun i : Fin t => (ψ₁ i).1) = (fun i : Fin t => (ψ₂ i).1) := by
        simpa using congrArg Sigma.snd heq
      have hS_eq : S₁ = S₂ := by
        ext x
        constructor
        · intro hx
          have h1 := congrFun hf (ψ₁.symm ⟨x, hx⟩)
          have hx' : x = (ψ₂ (ψ₁.symm ⟨x, hx⟩)).1 := by simpa using h1
          rw [hx']; exact (ψ₂ _).2
        · intro hx
          have h1 := congrFun hf (ψ₂.symm ⟨x, hx⟩)
          have hx' : (ψ₁ (ψ₂.symm ⟨x, hx⟩)).1 = x := by simpa using h1
          rw [← hx']; exact (ψ₁ _).2
      subst hS_eq
      refine Sigma.ext rfl (heq_of_eq ?_)
      ext i
      exact congrFun hf i
  have hLHS : (Conn.sigma rootLabelings).card = Conn.card * (t - 1).factorial := by
    rw [Finset.card_sigma]
    calc ∑ S ∈ Conn, (rootLabelings S).card
        = ∑ _S ∈ Conn, (t - 1).factorial := Finset.sum_congr rfl fun S hS => hcard_labelings S hS
      _ = Conn.card * (t - 1).factorial := by simp
  have hTrees : Trees.card = t ^ (t - 2) := by
    have _ : Nonempty (Fin t) := ⟨r0⟩
    have h := SimpleGraph.fintypeCard_isTree (Fin t)
    simpa [Trees, Fintype.card_subtype] using h
  have hRHS : (Trees.sigma Homs).card ≤ t ^ (t - 2) * Δ ^ (t - 1) := by
    rw [Finset.card_sigma]
    calc ∑ T ∈ Trees, (Homs T).card
        ≤ ∑ _T ∈ Trees, Δ ^ (t - 1) := Finset.sum_le_sum fun T hT => by
          have hcard := card_tree_hom_fixed_root T (Finset.mem_filter.mp hT).2 r0 G hΔ v
          rw [Fintype.card_fin] at hcard
          refine le_trans (le_of_eq ?_) hcard
          congr 1; ext f; simp [Homs]
      _ = Trees.card * Δ ^ (t - 1) := by simp
      _ = t ^ (t - 2) * Δ ^ (t - 1) := by rw [hTrees]
  have hnat : Conn.card * (t - 1).factorial ≤ t ^ (t - 2) * Δ ^ (t - 1) := by
    linarith
  have hreal : (Conn.card : ℝ) * ((t - 1).factorial : ℝ) ≤
      (t : ℝ) ^ (t - 2) * (Δ : ℝ) ^ (t - 1) := by
    exact_mod_cast hnat
  have hfact_pos : (0 : ℝ) < ((t - 1).factorial : ℝ) :=
    Nat.cast_pos.mpr (Nat.factorial_pos _)
  rw [← le_div_iff₀ hfact_pos] at hreal
  have hupsilon_eq : (t : ℝ) ^ (t - 2) / ((t - 1).factorial : ℝ) = upsilon t := by
    unfold upsilon
    have htfact : (t.factorial : ℝ) = (t : ℝ) * ((t - 1).factorial : ℝ) := by
      cases t with
      | zero => omega
      | succ k => simp [Nat.factorial_succ]
    have htpow : (t : ℝ) ^ (t - 1) = (t : ℝ) * (t : ℝ) ^ (t - 2) := by
      cases t with
      | zero => omega
      | succ k =>
        cases k with
        | zero => omega
        | succ m => simp [pow_succ']
    have ht_ne : (t : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [htfact, htpow]
    field_simp [ht_ne, ne_of_gt hfact_pos]
  calc (Conn.card : ℝ)
      ≤ (t : ℝ) ^ (t - 2) * (Δ : ℝ) ^ (t - 1) / ((t - 1).factorial : ℝ) := hreal
    _ = ((t : ℝ) ^ (t - 2) / ((t - 1).factorial : ℝ)) * (Δ : ℝ) ^ (t - 1) := by ring
    _ = upsilon t * (Δ : ℝ) ^ (t - 1) := by rw [hupsilon_eq]

/-- **Lemma 1 (`lemma:number-of-component`)**: at most `(e Δ)^{t - 1}` connected vertex sets
of size `t ≥ 1` containing `v`. -/
theorem card_connected_subsets_le_exp_mul_pow {α : Type*} [Fintype α]
    (G : SimpleGraph α) [DecidableRel G.Adj] {Δ : ℕ} (hΔ : ∀ u : α, G.degree u ≤ Δ)
    (v : α) {t : ℕ} (ht : 1 ≤ t) :
    ((@Finset.filter (Finset α)
      (fun S => v ∈ S ∧ S.card = t ∧ (G.induce (S : Set α)).Connected)
      (Classical.decPred _) Finset.univ).card : ℝ) ≤ (Real.exp 1 * (Δ : ℝ)) ^ (t - 1) := by
  calc _ ≤ upsilon t * (Δ : ℝ) ^ (t - 1) := card_connected_subsets_le_upsilon G hΔ v ht
    _ ≤ Real.exp 1 ^ (t - 1) * (Δ : ℝ) ^ (t - 1) := by
        gcongr; exact upsilon_le_exp_pow ht
    _ = (Real.exp 1 * (Δ : ℝ)) ^ (t - 1) := (mul_pow _ _ _).symm

/-- Sharp `υ_t`-bound for rooted $2$-trees of size `t ≥ 1` (Corollary 1 + Lemma 12). -/
theorem card_twoTrees_size_le_upsilon {V : Type*} {Q : V → Type*} {C : Type*}
    [Finite C] [DecidableEq V] [DecidableEq C]
    (Φ : CSPFormula V Q C) {𝒞 : Finset C} {D : ℕ}
    (hD : ∀ c ∈ 𝒞, Φ.depDeg 𝒞 c ≤ D) (c₀ : C) {t : ℕ} (ht : 1 ≤ t) :
    (((Φ.twoTrees 𝒞 c₀).filter (fun T => T.card = t)).card : ℝ) ≤
      upsilon t * ((D : ℝ) ^ 2) ^ (t - 1) := by
  let _ : Fintype C := Fintype.ofFinite C
  have hdegG : ∀ u : C, (Φ.depGraph 𝒞).degree u ≤ D := by
    intro u
    by_cases hu : u ∈ 𝒞
    · have hsub : (Φ.depGraph 𝒞).neighborFinset u ⊆
          𝒞.filter (fun c' => (Φ.depGraph 𝒞).Adj u c') := by
        intro w hw
        rw [SimpleGraph.mem_neighborFinset] at hw
        exact Finset.mem_filter.mpr ⟨hw.2.1, hw⟩
      exact (Finset.card_le_card hsub).trans (hD u hu)
    · have hemp : (Φ.depGraph 𝒞).neighborFinset u = ∅ := by
        ext w
        rw [SimpleGraph.mem_neighborFinset]
        simp [CSPFormula.depGraph, hu]
      simp [SimpleGraph.degree, hemp]
  have hdegSq : ∀ u : C, (sqGraph (Φ.depGraph 𝒞)).degree u ≤ D ^ 2 :=
    fun u => sqGraph_degree_le (Φ.depGraph 𝒞) hdegG u
  let Conn := @Finset.filter (Finset C)
    (fun S => c₀ ∈ S ∧ S.card = t ∧ ((sqGraph (Φ.depGraph 𝒞)).induce (S : Set C)).Connected)
    (Classical.decPred _) Finset.univ
  have hsub : (Φ.twoTrees 𝒞 c₀).filter (fun T => T.card = t) ⊆ Conn := by
    intro T hT
    simp only [Finset.mem_filter, CSPFormula.twoTrees, Conn, Finset.mem_univ, true_and] at hT ⊢
    exact ⟨hT.1.2.1, hT.2, hT.1.2.2.2.2⟩
  have hle : (((Φ.twoTrees 𝒞 c₀).filter (fun T => T.card = t)).card : ℝ) ≤ (Conn.card : ℝ) :=
    Nat.cast_le.mpr (Finset.card_le_card hsub)
  calc _ ≤ upsilon t * ((D ^ 2 : ℕ) : ℝ) ^ (t - 1) :=
        hle.trans (card_connected_subsets_le_upsilon (sqGraph (Φ.depGraph 𝒞)) hdegSq c₀ ht)
    _ = upsilon t * ((D : ℝ) ^ 2) ^ (t - 1) := by push_cast; rfl

/-- **Corollary 1 (`cor:num-2-tree`)**: at most `(e D^2)^{t - 1}` $2$-trees of size `t ≥ 1`
containing `c₀`. -/
theorem card_twoTrees_size_le_exp {V : Type*} {Q : V → Type*} {C : Type*}
    [Finite C] [DecidableEq V] [DecidableEq C]
    (Φ : CSPFormula V Q C) {𝒞 : Finset C} {D : ℕ}
    (hD : ∀ c ∈ 𝒞, Φ.depDeg 𝒞 c ≤ D) (c₀ : C) {t : ℕ} (ht : 1 ≤ t) :
    (((Φ.twoTrees 𝒞 c₀).filter (fun T => T.card = t)).card : ℝ) ≤
      (Real.exp 1 * (D : ℝ) ^ 2) ^ (t - 1) := by
  calc _ ≤ upsilon t * ((D : ℝ) ^ 2) ^ (t - 1) := card_twoTrees_size_le_upsilon Φ hD c₀ ht
    _ ≤ Real.exp 1 ^ (t - 1) * ((D : ℝ) ^ 2) ^ (t - 1) := by
        gcongr; exact upsilon_le_exp_pow ht
    _ = (Real.exp 1 * (D : ℝ) ^ 2) ^ (t - 1) := (mul_pow _ _ _).symm

end TreeCounting

end Papers.arxiv_2608_08616
