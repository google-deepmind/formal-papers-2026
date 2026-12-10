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
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Pi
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
# Core Preliminaries: CSPs, Dependency Graphs, 2-Trees, and Local Lemma Bridge

This module formalizes the core Section 1 and Section 2 foundations of
Hongyang Liu, Chunyang Wang, Yitong Yin, Yiyao Zhang, and Can Zhou,
"A Counting and Sampling Lovász Local Lemma" (`arXiv:2608.08616v3`):

1. **Constraint Satisfaction Problems (`CSPFormula`, Section 2.1)**: variable spaces
   `Assignment V Q`, constraint satisfaction/violation, solution sets `solSet`
   ($\Omega_{\mathcal{C}}$), partition functions `partitionFun` ($Z(\mathcal{C})$),
   uniform product probability `uniformProb` ($\mathbb{P}$), conditional probability
   `condProb`, uniform solution distribution `solMeasure` ($\mu_{\mathcal{C}}$), and
   **Condition 1.1** (`cond:sym-counting-LLL`, $4 e p (D + 1)^2 \le 1$,
   `CountingLLLCondition`).
2. **Dependency graph, square graph, and $2$-trees** (**Definition 2.3**
   `def:dependency-graph`, **Definition 2.4** `definition:2-tree`): `depGraph`
   ($G(\mathcal{C})$), `sqGraph` ($G^2$), inclusive neighborhoods `inclNbr` ($\Gamma^+$)
   and `inclNbrTwo` ($\Gamma^{\le 2}$), `IsTwoTree`, and `twoTrees`
   ($\mathfrak{T}_{\mathcal{C},c_0}$).
3. **Disjoint-scope independence** under the uniform product distribution on `Assignment V Q`.
4. **Lovász Local Lemma (Theorem 2.1, `thm:locallemma`) and Haeupler–Saha–Srinivasan
   conditional LLL (Theorem 2.2, `thm:HSS`)** proved directly via
   `PaperLib.Probability.Combinatorics.LocalLemmaDistribution`.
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
    have hsat := h₁ c₀ hc₀
    rw [h₂.1] at hsat
    exact Bool.false_ne_true hsat
  have hunion : Φ.solSet 𝒞 ∪ (Φ.violSet c₀ ∩ Φ.solSet (𝒞.erase c₀)) = Φ.solSet (𝒞.erase c₀) := by
    ext σ
    simp only [Finset.mem_union, Finset.mem_inter, mem_solSet_iff, mem_violSet_iff,
      Finset.mem_erase]
    constructor
    · rintro (h | ⟨_, h⟩) c ⟨hne, hc⟩
      · exact h c hc
      · exact h c ⟨hne, hc⟩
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

/-- A $2$-tree in a simple graph `G` (**Definition 2.4**, `definition:2-tree`): a nonempty set
`T` independent in `G` and connected in `G^2`. -/
@[expose] def IsTwoTree {α : Type*} (G : SimpleGraph α) (T : Finset α) : Prop :=
  T.Nonempty ∧
    (∀ u ∈ T, ∀ v ∈ T, ¬G.Adj u v) ∧
    ((sqGraph G).induce (T : Set α)).Connected

/-- A $2$-tree is nonempty. -/
lemma IsTwoTree.nonempty {α : Type*} {G : SimpleGraph α} {T : Finset α}
    (hT : IsTwoTree G T) : T.Nonempty :=
  hT.1

/-- A $2$-tree is an independent set in `G`. -/
lemma IsTwoTree.indep {α : Type*} {G : SimpleGraph α} {T : Finset α}
    (hT : IsTwoTree G T) : ∀ u ∈ T, ∀ v ∈ T, ¬G.Adj u v :=
  hT.2.1

/-- A $2$-tree induces a connected subgraph in `G^2`. -/
lemma IsTwoTree.connected {α : Type*} {G : SimpleGraph α} {T : Finset α}
    (hT : IsTwoTree G T) : ((sqGraph G).induce (T : Set α)).Connected :=
  hT.2.2

/-- Every singleton `{c₀}` is a $2$-tree in any simple graph `G`. -/
lemma IsTwoTree.singleton {α : Type*} (G : SimpleGraph α) (c₀ : α) :
    IsTwoTree G {c₀} := by
  refine ⟨Finset.singleton_nonempty c₀, ?_, ?_⟩
  · intro u hu v hv
    rw [Finset.mem_singleton.mp hu, Finset.mem_singleton.mp hv]
    exact G.loopless.irrefl _
  · have : Nonempty {x : α // x ∈ (↑({c₀} : Finset α) : Set α)} :=
      ⟨⟨c₀, Finset.mem_coe.mpr (Finset.mem_singleton_self c₀)⟩⟩
    refine SimpleGraph.Connected.mk fun a b => ?_
    have ha : a.1 = c₀ := Finset.mem_singleton.mp (Finset.mem_coe.mp a.2)
    have hb : b.1 = c₀ := Finset.mem_singleton.mp (Finset.mem_coe.mp b.2)
    have hab : a = b := Subtype.ext (ha.trans hb.symm)
    subst hab
    exact SimpleGraph.Reachable.refl a

namespace CSPFormula

variable {V : Type*} {Q : V → Type*} {C : Type*}

/-- Dependency graph `G(𝒞)` (**Definition 2.3**, `def:dependency-graph`) as a `SimpleGraph C`
with edges only inside `𝒞`. -/
@[expose] def depGraph [DecidableEq V] (Φ : CSPFormula V Q C) (𝒞 : Finset C) : SimpleGraph C where
  Adj c c' := c ∈ 𝒞 ∧ c' ∈ 𝒞 ∧ c ≠ c' ∧ (Φ.vbl c ∩ Φ.vbl c').Nonempty
  symm := ⟨by
    rintro c c' ⟨h₁, h₂, hne, ⟨v, hv⟩⟩
    exact ⟨h₂, h₁, hne.symm, ⟨v, by simpa [Finset.inter_comm] using hv⟩⟩⟩
  loopless := ⟨fun _ ⟨_, _, hne, _⟩ => hne rfl⟩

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

/-- Membership characterization for the rooted $2$-tree family `Φ.twoTrees 𝒞 c₀`. -/
lemma mem_twoTrees_iff [DecidableEq V]
    (Φ : CSPFormula V Q C) (𝒞 : Finset C) (c₀ : C) (T : Finset C) :
    T ∈ Φ.twoTrees 𝒞 c₀ ↔ T ⊆ 𝒞 ∧ c₀ ∈ T ∧ IsTwoTree (Φ.depGraph 𝒞) T := by
  simp [twoTrees]

/-- Every constraint `c₀ ∈ 𝒞` forms a singleton $2$-tree `{c₀} ∈ Φ.twoTrees 𝒞 c₀`. -/
lemma singleton_mem_twoTrees [DecidableEq V]
    (Φ : CSPFormula V Q C) {𝒞 : Finset C} {c₀ : C} (hc₀ : c₀ ∈ 𝒞) :
    ({c₀} : Finset C) ∈ Φ.twoTrees 𝒞 c₀ := by
  rw [mem_twoTrees_iff]
  exact ⟨Finset.singleton_subset_iff.mpr hc₀, Finset.mem_singleton_self c₀,
    IsTwoTree.singleton (Φ.depGraph 𝒞) c₀⟩

lemma depGraph_mono [DecidableEq V] (Φ : CSPFormula V Q C) {𝒞₁ 𝒞₂ : Finset C} (h : 𝒞₁ ⊆ 𝒞₂)
    {c c' : C} (hadj : (Φ.depGraph 𝒞₁).Adj c c') : (Φ.depGraph 𝒞₂).Adj c c' := by
  rcases hadj with ⟨h1, h2, hne, hv⟩
  exact ⟨h h1, h h2, hne, hv⟩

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

/-- **Condition 1.1** (`cond:sym-counting-LLL`, Counting and Sampling LLL Condition):
`4 e p (D + 1)^2 ≤ 1`. -/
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
  /-- Condition 1.1 (`cond:sym-counting-LLL`): `4 e p (D + 1)^2 ≤ 1`. -/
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

/-- Three-way coordinate splitting of `Assignment V Q` along disjoint variable sets `S₁, S₂`. -/
private def splitAssign3 [DecidableEq V] {S₁ S₂ : Finset V} (hdisj : Disjoint S₁ S₂) :
    Assignment V Q ≃
      ((v : {v : V // v ∈ S₁}) → Q v.1) ×
      ((v : {v : V // v ∈ S₂}) → Q v.1) ×
      ((v : {v : V // v ∉ S₁ ∪ S₂}) → Q v.1) where
  toFun σ := (restrictAssign σ S₁, restrictAssign σ S₂, fun v => σ v.1)
  invFun p v :=
    if h1 : v ∈ S₁ then p.1 ⟨v, h1⟩
    else if h2 : v ∈ S₂ then p.2.1 ⟨v, h2⟩
    else p.2.2 ⟨v, by simp [h1, h2]⟩
  left_inv σ := by
    funext v
    by_cases h1 : v ∈ S₁
    · simp [restrictAssign, h1]
    · by_cases h2 : v ∈ S₂ <;> simp [restrictAssign, h1, h2]
  right_inv p := by
    rcases p with ⟨p₁, p₂, p₃⟩
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · funext ⟨v, hv⟩; simp [restrictAssign, hv]
    · funext ⟨v, hv⟩
      have h1 : v ∉ S₁ := Finset.disjoint_right.mp hdisj hv
      simp [restrictAssign, h1, hv]
    · funext ⟨v, hv⟩
      have h12 : v ∉ S₁ ∧ v ∉ S₂ := by simpa [Finset.mem_union] using hv
      simp [h12.1, h12.2]

/-- Projection of an assignment event `E` onto a variable subset `S`. -/
private def restrictEvent [DecidableEq V] [∀ v, Fintype (Q v)]
    [∀ v, DecidableEq (Q v)] (E : Finset (Assignment V Q)) (S : Finset V) :
    Finset ((v : {v : V // v ∈ S}) → Q v.1) :=
  Finset.univ.filter (fun f => ∃ σ ∈ E, restrictAssign σ S = f)

private lemma mem_iff_restrictAssign_mem [DecidableEq V] [∀ v, Fintype (Q v)]
    [∀ v, DecidableEq (Q v)] {E : Finset (Assignment V Q)} {S : Finset V}
    (hE : DependsOnlyOn E S) (σ : Assignment V Q) :
    σ ∈ E ↔ restrictAssign σ S ∈ restrictEvent E S := by
  simp only [restrictEvent, Finset.mem_filter, Finset.mem_univ, true_and]
  refine ⟨fun hσ => ⟨σ, hσ, rfl⟩, fun ⟨τ, hτ, hres⟩ => ?_⟩
  exact (hE τ σ fun v hv => congrFun hres ⟨v, hv⟩).mp hτ

private lemma card_eq_of_splitAssign3_iff [Fintype V] [DecidableEq V] [∀ v, Fintype (Q v)]
    {S₁ S₂ : Finset V} (hdisj : Disjoint S₁ S₂)
    (E : Finset (Assignment V Q))
    (A : Finset ((v : {v : V // v ∈ S₁}) → Q v.1))
    (B : Finset ((v : {v : V // v ∈ S₂}) → Q v.1))
    (hiff : ∀ σ : Assignment V Q, σ ∈ E ↔
      restrictAssign σ S₁ ∈ A ∧ restrictAssign σ S₂ ∈ B) :
    E.card = A.card * (B.card * Fintype.card ((v : {v : V // v ∉ S₁ ∪ S₂}) → Q v.1)) := by
  let U₃ : Finset ((v : {v : V // v ∉ S₁ ∪ S₂}) → Q v.1) := Finset.univ
  have hbij : E.card = (A ×ˢ (B ×ˢ U₃)).card := by
    refine Finset.card_bij (fun σ _ => splitAssign3 hdisj σ) ?_ ?_ ?_
    · intro σ hσ
      obtain ⟨hA, hB⟩ := (hiff σ).mp hσ
      exact Finset.mem_product.mpr ⟨hA, Finset.mem_product.mpr ⟨hB, Finset.mem_univ _⟩⟩
    · intro σ₁ _ σ₂ _ h
      exact (splitAssign3 hdisj).injective h
    · intro p hp
      simp only [Finset.mem_product, U₃, Finset.mem_univ, and_true] at hp
      refine ⟨(splitAssign3 hdisj).symm p, (hiff _).mpr ?_,
        (splitAssign3 hdisj).apply_symm_apply p⟩
      have hact := (splitAssign3 hdisj).apply_symm_apply p
      have h1 : restrictAssign ((splitAssign3 hdisj).symm p) S₁ = p.1 :=
        congrArg Prod.fst hact
      have h2 : restrictAssign ((splitAssign3 hdisj).symm p) S₂ = p.2.1 :=
        congrArg (fun x => x.2.1) hact
      rw [h1, h2]
      exact hp
  rw [hbij, Finset.card_product, Finset.card_product, Finset.card_univ]

/-- Product factorization of `uniformProb` for events depending on disjoint variable sets. -/
theorem uniformProb_inter_of_disjoint [Fintype V] [DecidableEq V] [∀ v, Fintype (Q v)]
    [∀ v, DecidableEq (Q v)] [∀ v, Nonempty (Q v)]
    {E₁ E₂ : Finset (Assignment V Q)} {S₁ S₂ : Finset V}
    (h₁ : DependsOnlyOn E₁ S₁) (h₂ : DependsOnlyOn E₂ S₂) (hdisj : Disjoint S₁ S₂) :
    uniformProb (E₁ ∩ E₂) = uniformProb E₁ * uniformProb E₂ := by
  let P₁ := restrictEvent E₁ S₁
  let P₂ := restrictEvent E₂ S₂
  let U₁ : Finset ((v : {v : V // v ∈ S₁}) → Q v.1) := Finset.univ
  let U₂ : Finset ((v : {v : V // v ∈ S₂}) → Q v.1) := Finset.univ
  let c₃ := Fintype.card ((v : {v : V // v ∉ S₁ ∪ S₂}) → Q v.1)
  have hcard_total : Fintype.card (Assignment V Q) = U₁.card * (U₂.card * c₃) := by
    rw [Fintype.card_congr (splitAssign3 hdisj), Fintype.card_prod, Fintype.card_prod]
    simp [U₁, U₂, c₃]
  have hcard_E1 : E₁.card = P₁.card * (U₂.card * c₃) :=
    card_eq_of_splitAssign3_iff hdisj E₁ P₁ U₂ fun σ => by
      simpa [U₂, P₁] using mem_iff_restrictAssign_mem h₁ σ
  have hcard_E2 : E₂.card = U₁.card * (P₂.card * c₃) :=
    card_eq_of_splitAssign3_iff hdisj E₂ U₁ P₂ fun σ => by
      simpa [U₁, P₂] using mem_iff_restrictAssign_mem h₂ σ
  have hcard_inter : (E₁ ∩ E₂).card = P₁.card * (P₂.card * c₃) :=
    card_eq_of_splitAssign3_iff hdisj (E₁ ∩ E₂) P₁ P₂ fun σ => by
      simp only [Finset.mem_inter, P₁, P₂, mem_iff_restrictAssign_mem h₁,
        mem_iff_restrictAssign_mem h₂]
  have hU1 : (U₁.card : ℝ) ≠ 0 := by
    simpa [U₁] using ne_of_gt
      (Nat.cast_pos.mpr (Fintype.card_pos (α := (v : {v : V // v ∈ S₁}) → Q v.1)) : (0 : ℝ) < _)
  have hU2 : (U₂.card : ℝ) ≠ 0 := by
    simpa [U₂] using ne_of_gt
      (Nat.cast_pos.mpr (Fintype.card_pos (α := (v : {v : V // v ∈ S₂}) → Q v.1)) : (0 : ℝ) < _)
  have hc3 : (c₃ : ℝ) ≠ 0 :=
    ne_of_gt (Nat.cast_pos.mpr Fintype.card_pos : (0 : ℝ) < _)
  unfold uniformProb
  rw [hcard_total, hcard_E1, hcard_E2, hcard_inter]
  push_cast
  field_simp [hU1, hU2, hc3]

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
  · have _ : ∀ v : {v : V // v ∈ S}, MeasurableSingletonClass (Q v.1) :=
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

/-- Directed scope-overlap graph used to invoke `LocalLemmaDistribution`. -/
private def depDigraph {V : Type*} {Q : V → Type*} {C : Type*}
    (Φ : CSPFormula V Q C) : Digraph C :=
  ⟨fun c c' => c ≠ c' ∧ ¬Disjoint (Φ.vbl c : Set V) (Φ.vbl c' : Set V)⟩

private lemma depDigraph_outNeighborFinsetIn {V : Type*} {Q : V → Type*} {C : Type*}
    [DecidableEq V] [DecidableEq C] (Φ : CSPFormula V Q C) {𝒞 : Finset C} {c : C}
    (hc : c ∈ 𝒞) :
    (depDigraph Φ).outNeighborFinsetIn 𝒞 c = 𝒞.filter (fun c' => (Φ.depGraph 𝒞).Adj c c') := by
  ext c'
  simp only [Digraph.outNeighborFinsetIn_def, Finset.mem_filter, depDigraph, CSPFormula.depGraph,
    Set.not_disjoint_iff, Finset.mem_coe, Finset.Nonempty, Finset.mem_inter]
  constructor
  · rintro ⟨hc', hne, _, v, hv1, hv2⟩
    exact ⟨hc', hc, hc', hne.symm, v, hv1, hv2⟩
  · rintro ⟨hc', _, _, hne, v, hv1, hv2⟩
    exact ⟨hc', hne.symm, hne, v, hv1, hv2⟩

private lemma iInter_compl_violSet_eq_solSet {V : Type*} {Q : V → Type*} {C : Type*}
    [Fintype V] [DecidableEq V] [∀ v, Fintype (Q v)]
    (Φ : CSPFormula V Q C) (𝒞 : Finset C) :
    (⋂ c ∈ 𝒞, ((Φ.violSet c : Set (Assignment V Q))ᶜ)) =
      (Φ.solSet 𝒞 : Set (Assignment V Q)) := by
  ext σ
  simp only [Set.mem_iInter, Set.mem_compl_iff, Finset.mem_coe,
    CSPFormula.mem_violSet_iff, CSPFormula.mem_solSet_iff]
  refine forall₂_congr fun c _ => ?_
  cases Φ.satisfies c σ <;> simp

/-- **Theorem 2.1 (Lovász Local Lemma for CSPs)** (`thm:locallemma`):
under the asymmetric LLL condition, `ℙ[𝒞] ≥ ∏_{c ∈ 𝒞} (1 - x(c)) > 0`. -/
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
  let A : C → Set (Assignment V Q) := fun c => (Φ.violSet c : Set (Assignment V Q))
  have hDep : ProbabilityTheory.IsEventDependencyDigraph (depDigraph Φ) A P :=
    ProbabilityTheory.isEventDependencyDigraph_of_blockSigma hΞ_meas hΞ_indep
      (fun c => (Φ.vbl c : Set V))
      (fun c => measurableSet_blockSigma_of_dependsOnlyOn (dependsOnlyOn_violSet Φ c))
      (fun _ _ hne hnd => ⟨hne.symm, hnd⟩)
  have hprod_pos : 0 < ∏ c ∈ 𝒞, (1 - x c) :=
    Finset.prod_pos fun c hc => sub_pos.mpr (hx c hc).2
  refine ⟨hprod_pos, ?_⟩
  have hA : ∀ c ∈ 𝒞,
      P.real (A c) ≤ x c * ∏ j ∈ (depDigraph Φ).outNeighborFinsetIn 𝒞 c, (1 - x j) := by
    intro c hc
    rw [depDigraph_outNeighborFinsetIn Φ hc, uniformProdMeasure_real_eq]
    exact hlll c hc
  have _ : IsProbabilityMeasure P := hΞ_indep.iIndep.isProbabilityMeasure
  have hbound := ProbabilityTheory.asymmetric_lovasz_local_lemma_le hDep
    (fun c hc => ⟨le_of_lt (hx c hc).1, (hx c hc).2⟩) hA
  rw [iInter_compl_violSet_eq_solSet Φ 𝒞, uniformProdMeasure_real_eq] at hbound
  exact hbound

/-- **Theorem 2.2 (Haeupler–Saha–Srinivasan Conditional LLL)** (`thm:HSS`):
for any event `E` determined by variables `S`, under the asymmetric LLL condition,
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
  let A : C → Set (Assignment V Q) := fun c => (Φ.violSet c : Set (Assignment V Q))
  have hA : ∀ c ∈ 𝒞,
      P.real (A c) ≤ x c * ∏ j ∈ (depDigraph Φ).outNeighborFinsetIn 𝒞 c, (1 - x j) := by
    intro c hc
    rw [depDigraph_outNeighborFinsetIn Φ hc, uniformProdMeasure_real_eq]
    exact hlll c hc
  let N := 𝒞.filter (fun c => (Φ.vbl c ∩ S).Nonempty)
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
    (D := depDigraph Φ) (fun _ _ hne hnd => ⟨hne.symm, hnd⟩)
    (fun c hc => ⟨le_of_lt (hx c hc).1, (hx c hc).2⟩) hA
    (measurableSet_blockSigma_of_dependsOnlyOn hE) (Finset.filter_subset _ _) hNcover
  rw [iInter_compl_violSet_eq_solSet Φ 𝒞, ← Finset.coe_inter, uniformProdMeasure_real_eq,
    uniformProdMeasure_real_eq, uniformProdMeasure_real_eq] at hbound
  have hsat_pos : 0 < uniformProb (Φ.solSet 𝒞) := by
    have hlll_res := csp_lovasz_local_lemma Φ 𝒞 x hx hlll
    exact lt_of_lt_of_le hlll_res.1 hlll_res.2
  rw [condProb_eq_div, div_le_iff₀ hsat_pos]
  simpa [Finset.prod_inv_distrib] using hbound

/-- Arithmetic helper: under Condition 1.1 (`4 e p (D + 1)^2 ≤ 1`) and `1 ≤ D`,
`1.2 p D ≤ 0.1`, `1.2 p < 1`, and `p ≤ 1.2 p (1 - 1.2 p)^D`. -/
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

private lemma solSet_eq_univ_of_violProb_zero {V : Type*} {Q : V → Type*} {C : Type*}
    [Fintype V] [DecidableEq V] [∀ v, Fintype (Q v)] [∀ v, Nonempty (Q v)]
    (Φ : CSPFormula V Q C) {𝒞 : Finset C} (hzero : ∀ c ∈ 𝒞, Φ.violProb c ≤ 0) :
    Φ.solSet 𝒞 = Finset.univ := by
  ext σ
  simp only [CSPFormula.mem_solSet_iff, Finset.mem_univ, iff_true]
  intro c hc
  have hvp : Φ.violProb c = 0 := le_antisymm (hzero c hc) (uniformProb_nonneg _)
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

private lemma countingLLL_asymmetric_bound {V : Type*} {Q : V → Type*} {C : Type*}
    [Fintype V] [DecidableEq V] [∀ v, Fintype (Q v)] [DecidableEq C]
    (Φ : CSPFormula V Q C) {𝒞 : Finset C} {p : ℝ} {D : ℕ}
    (h : Φ.SatisfiesCountingLLL 𝒞 p D) :
    ∀ c ∈ 𝒞, Φ.violProb c ≤
      ((1.2 : ℝ) * p) *
        ∏ _c' ∈ 𝒞.filter (fun c' => (Φ.depGraph 𝒞).Adj c c'), (1 - (1.2 : ℝ) * p) := by
  obtain ⟨_, h12p_lt, hstep⟩ := countingLLL_weight_bound h.p_nonneg h.one_le_D h.lll
  intro c hc
  rw [Finset.prod_const]
  have hdeg : (𝒞.filter (fun c' => (Φ.depGraph 𝒞).Adj c c')).card ≤ D := h.depDeg_le c hc
  have hpow : (1 - (1.2 : ℝ) * p) ^ D ≤
      (1 - (1.2 : ℝ) * p) ^ (𝒞.filter (fun c' => (Φ.depGraph 𝒞).Adj c c')).card :=
    pow_le_pow_of_le_one (by linarith) (by linarith [h.p_nonneg]) hdeg
  calc Φ.violProb c ≤ p := h.violProb_le c hc
    _ ≤ (1.2 : ℝ) * p * (1 - (1.2 : ℝ) * p) ^ D := hstep
    _ ≤ (1.2 : ℝ) * p * (1 - (1.2 : ℝ) * p) ^
          (𝒞.filter (fun c' => (Φ.depGraph 𝒞).Adj c c')).card := by
        have h12p_nn : 0 ≤ (1.2 : ℝ) * p := by linarith [h.p_nonneg]
        gcongr

/-- Under Condition 1.1 (`cond:sym-counting-LLL`), every subfamily `𝒟 ⊆ 𝒞` has strictly positive
partition function `Z(𝒟) > 0`. -/
theorem CSPFormula.partitionFun_pos_of_countingLLL {V : Type*} {Q : V → Type*} {C : Type*}
    [Fintype V] [DecidableEq V] [∀ v, Fintype (Q v)] [∀ v, Nonempty (Q v)] [DecidableEq C]
    (Φ : CSPFormula V Q C) {𝒞 : Finset C} {p : ℝ} {D : ℕ}
    (h : Φ.SatisfiesCountingLLL 𝒞 p D) :
    0 < Φ.partitionFun 𝒞 := by
  by_cases hp : p = 0
  · have hall : Φ.solSet 𝒞 = Finset.univ :=
      solSet_eq_univ_of_violProb_zero Φ fun c hc => (h.violProb_le c hc).trans (by rw [hp])
    rw [CSPFormula.partitionFun, hall, Finset.card_univ]
    exact Fintype.card_pos
  · have hp_pos : 0 < p := lt_of_le_of_ne h.p_nonneg (Ne.symm hp)
    obtain ⟨_, h12p_lt, _⟩ := countingLLL_weight_bound h.p_nonneg h.one_le_D h.lll
    have hsat := csp_lovasz_local_lemma Φ 𝒞 (fun _ => (1.2 : ℝ) * p)
      (fun _ _ => ⟨by positivity, h12p_lt⟩) (countingLLL_asymmetric_bound Φ h)
    have hpos : 0 < Φ.satProb 𝒞 := lt_of_lt_of_le hsat.1 hsat.2
    unfold CSPFormula.satProb uniformProb at hpos
    have hden : (0 : ℝ) < Fintype.card (Assignment V Q) := Nat.cast_pos.mpr Fintype.card_pos
    have hnum : (0 : ℝ) < (Φ.solSet 𝒞).card := (div_pos_iff_of_pos_right hden).mp hpos
    exact_mod_cast hnum

/-- Symmetric specialization of **Theorem 2.2** (`thm:HSS`) under **Condition 1.1**
(`cond:sym-counting-LLL`) with weight `x(c) = 1.2 p`. -/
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
  · have hall : Φ.solSet 𝒞 = Finset.univ :=
      solSet_eq_univ_of_violProb_zero Φ fun c hc => (h.violProb_le c hc).trans (by rw [hp])
    rw [hall, condProb_eq_div, Finset.inter_univ, uniformProb_univ, div_one, hp]
    simp
  · have hp_pos : 0 < p := lt_of_le_of_ne h.p_nonneg (Ne.symm hp)
    obtain ⟨_, h12p_lt, _⟩ := countingLLL_weight_bound h.p_nonneg h.one_le_D h.lll
    have hbound := csp_haeupler_saha_srinivasan Φ 𝒞 (fun _ => (1.2 : ℝ) * p)
      (fun _ _ => ⟨by positivity, h12p_lt⟩) (countingLLL_asymmetric_bound Φ h) E S hE
    simpa [Finset.prod_const, inv_pow] using hbound

end LocalLemmaBridge

end Papers.arxiv_2608_08616
