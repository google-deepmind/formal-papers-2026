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

public import Papers.arxiv_2611_05981.ConnectTransfer
public import Papers.arxiv_2611_05981.ConnectAlgorithm
import Mathlib.Tactic.Linarith

/-!
# From the actual coupled walks and repair outputs to the transfer events

A multiset has a fixed indexing for checking a repair certificate. The rule itself
takes the multiset, the assignment defining retention, the terminal assignment and
the initial repair set. Consequently it cannot see which clauses came from which draw.
-/

namespace Papers.arxiv_2611_05981

public section

open Finset Augmentation Spread

noncomputable section

namespace ConnectEvents

variable {n k m b t : ℕ} {ρ : ℝ}

/-- A fixed enumeration of clause occurrences, retaining all copies. -/
@[expose] def indexed (S : Multiset (RandomClause n k)) : FormulaDraw n k S.toList.length :=
  S.toList.get

theorem indexed_mem (S : Multiset (RandomClause n k)) (c : RandomClause n k) :
    c ∈ S ↔ ∃ j ∈ univ, indexed S j = c := by
  rw [← Multiset.mem_toList, List.mem_iff_get]
  simp only [indexed, mem_univ, true_and]

/-- The subformula retained by the interpolation assignment. -/
@[expose] def kept (S : Multiset (RandomClause n k)) (z : Assignment n) :
    Finset (Fin S.toList.length) :=
  univ.filter fun j ↦ (sat (drawClause (indexed S j)) z).Nonempty

/-- Omitted clauses with at most one true literal at the terminal assignment. -/
@[expose] def exceptionalClauses (S : Multiset (RandomClause n k)) (z y : Assignment n) :
    Finset (Fin S.toList.length) :=
  univ.filter fun j ↦ j ∉ kept S z ∧ (sat (drawClause (indexed S j)) y).card ≤ 1

/-- Successful certified repairs for all permitted initial sets. -/
@[expose] def Repairs (R : RepairRule n k) (ρ : ℝ) (S : Multiset (RandomClause n k))
    (z y : Assignment n) : Prop :=
  ∀ W : Finset (Fin n), 2 * (W.card : ℝ) ≤ ρ ^ 2 * n →
    ∃ U a, R S z y W = some (U, a) ∧
      IsGoodRepair (drawFormula (indexed S)) (kept S z) y W U a ρ

/-- The precise walk, exceptional-clause and repair tests in §7. -/
@[expose] def walkEvents (b t : ℕ) (ρ : ℝ) (reg : Set (Multiset (RandomClause n k)))
    (R : RepairRule n k) : ConnectEvents n k b t where
  regular := reg
  close := blockClose (ρ ^ 2 * n / 8)
  few := fun i x S ↦ {us |
    let z := interpolate (x 0) (x 1) b i
    let y := multisetTerminal S (x 0) (x 1) b (List.ofFn us) i
    ((exceptionalClauses S z y).card : ℝ) ≤ ρ ^ 4 * n}
  repair := fun i x S ↦ {us |
    let z := interpolate (x 0) (x 1) b i
    let y := multisetTerminal S (x 0) (x 1) b (List.ofFn us) i
    Repairs R ρ S z y}

open scoped Classical in
/-- Original subformula inside the augmented enumeration. Extra copies of an
identical clause make the same satisfaction test. -/
private def original (d : FormulaDraw n k m) (S : Multiset (RandomClause n k))
    (I : Finset (Fin m)) : Finset (Fin S.toList.length) :=
  univ.filter fun j ↦ ∃ i ∈ I, d i = indexed S j

private theorem satisfies_original {d : FormulaDraw n k m} {S : Multiset (RandomClause n k)}
    (hs : ∀ i, d i ∈ S) {z : Assignment n} {I : Finset (Fin m)} :
    Satisfies (drawFormula (indexed S)) (original d S I) z ↔ Satisfies (drawFormula d) I z := by
  constructor
  · intro h i hi
    obtain ⟨j, hj, hji⟩ := (indexed_mem S _).mp (hs i)
    have ht := h j (mem_filter.mpr ⟨hj, i, hi, hji.symm⟩)
    simpa only [drawFormula, hji] using ht
  · intro h j hj
    obtain ⟨i, hi, hij⟩ := (mem_filter.mp hj).2
    simpa only [drawFormula, hij] using h i hi

private theorem path_original {d : FormulaDraw n k m} {S : Multiset (RandomClause n k)}
    (hs : ∀ i, d i ∈ S) {σ τ : Assignment n} {w : List (Fin n)} {I : Finset (Fin m)}
    (h : SatisfyingPath (drawFormula (indexed S)) (original d S I) σ τ w) :
    SatisfyingPath (drawFormula d) I σ τ w := by
  induction h with
  | nil h => exact .nil ((satisfies_original hs).mp h)
  | cons i h _ ih => exact .cons i ((satisfies_original hs).mp h) ih

/-- The routing property of a repair on the augmented formula applies to every
subformula of the original one. The empty index set leaves the start unrestricted. -/
private theorem repair_original {d : FormulaDraw n k m} {S : Multiset (RandomClause n k)}
    (hs : ∀ i, d i ∈ S) {z y a : Assignment n} {W U : Finset (Fin n)}
    (h : IsGoodRepair (drawFormula (indexed S)) (kept S z) y W U a ρ)
    (hρ : 0 < ρ) (hρ' : ρ < 1) :
    IsGoodRepair (drawFormula d) ∅ y W U a ρ := by
  refine isGoodRepair_of_size ?_ hρ hρ' h.size
  have hr := h.isRepair
  refine ⟨fun i hi ↦ (notMem_empty i hi).elim, hr.contains, ?_, hr.agrees, ?_⟩
  · exact (satisfies_original hs).mp fun j _ ↦ hr.target j (mem_univ j)
  · intro I x hx ha
    obtain ⟨w, hp, hl⟩ := hr.paths (original d S I) x ((satisfies_original hs).mpr hx) ha
    exact ⟨w, path_original hs hp, hl⟩

/-- All required calls to Repair and FindPath succeed on the three good events.
The returned concatenation uses the original formula, even for repeated clauses. -/
theorem candidate_of_good (hb : 0 < b) (hρ : 0 < ρ) (hρ' : ρ < 1)
    {reg : Set (Multiset (RandomClause n k))} {R : RepairRule n k}
    {d a : FormulaDraw n k m} {σ τ : Assignment n} {us : Schedule n t}
    (hσ : σ ∈ drawSolutions d) (hτ : τ ∈ drawSolutions d)
    (hg : (walkEvents b t ρ reg R).Good ![σ, τ] (augmented σ τ d a) us) :
    ∃ w, ConnectAlgorithm.candidate R b d a σ τ us = some w ∧
      SatisfyingPath (drawFormula d) univ σ τ w ∧
      w.length ≤ 2 * t + 2 * b * n ∧ (w.length : ℝ) ≤ 2 * t + b * (ρ * n) := by
  let S := augmented σ τ d a
  have hs (i : Fin m) : d i ∈ S := by
    unfold S augmented bag
    exact Multiset.mem_add.mpr (.inl (Multiset.mem_sum.mpr
      ⟨i, mem_univ _, Multiset.mem_singleton_self _⟩))
  let x := multisetTerminal S σ τ b (List.ofFn us)
  have hc (i : ℕ) (hi : i < b) : 8 * (hammingDist (x i) (x (i + 1)) : ℝ) ≤ ρ ^ 2 * n := by
    have hd : (hammingDist (x i) (x (i + 1)) : ℝ) ≤ ρ ^ 2 * n / 8 := hg.2.1 ⟨i, hi⟩
    linarith only [hd]
  have hr (i : ℕ) (hi : i < b) : Repairs R ρ S (interpolate σ τ b i) (x i) :=
    hg.2.2.2 ⟨i, hi⟩
  obtain ⟨pl, hl⟩ := ConnectAlgorithm.moves_path hs hσ (List.ofFn us)
  obtain ⟨pr, hl'⟩ := ConnectAlgorithm.moves_path hs hτ (List.ofFn us)
  have hx0 : x 0 = (List.ofFn us).foldl (multisetStep S σ) σ := by
    simp [x, multisetTerminal]
  have hxb : x b = (List.ofFn us).foldl (multisetStep S τ) τ := by
    simp [x, multisetTerminal, interpolate_last _ _ hb]
  rw [← hx0] at pl
  rw [← hxb] at pr
  rw [List.length_ofFn] at hl hl'
  refine ConnectAlgorithm.joinRepairs_good
    (call := fun i ↦ R S (interpolate σ τ b i) (x i)) hρ hρ' pl pr hl hl' hc ?_
  intro i hi W hw
  obtain ⟨U, y, heq, hgood⟩ := hr i hi W hw
  exact ⟨U, y, heq, repair_original hs hgood hρ hρ'⟩

/-- Success and both length estimates for the nonempty-clause branch of Algorithm 2. -/
theorem connect_of_good (hm : 1 ≤ m) (hb : 0 < b) (hρ : 0 < ρ) (hρ' : ρ < 1)
    {reg : Set (Multiset (RandomClause n k))} {R : RepairRule n k}
    {d a : FormulaDraw n k m} {σ τ : Assignment n} {us : Schedule n t}
    (hσ : σ ∈ drawSolutions d) (hτ : τ ∈ drawSolutions d)
    (hg : (walkEvents b t ρ reg R).Good ![σ, τ] (augmented σ τ d a) us) :
    ∃ w, connect R b d a σ τ us = some w ∧ SatisfyingPath (drawFormula d) univ σ τ w ∧
      w.length ≤ 2 * t + 2 * b * n ∧ (w.length : ℝ) ≤ 2 * t + b * (ρ * n) := by
  obtain ⟨w, h, hp, hl, hl'⟩ := candidate_of_good hb hρ hρ' hσ hτ hg
  exact ⟨w, connect_of_candidate hm h hp hl, hp, hl, hl'⟩

/-- The good events suffice for the short-path premise of the general transfer. -/
theorem walkEvents_shortPaths (hb : 0 < b) (hρ : 0 < ρ) (hρ' : ρ < 1)
    (reg : Set (Multiset (RandomClause n k))) (R : RepairRule n k) :
    (walkEvents b t ρ reg R).ShortPaths m (2 * t + 2 * b * n) := by
  intro d a σ hσ τ hτ us hg
  obtain ⟨w, _, hp, hl, _⟩ := candidate_of_good hb hρ hρ' hσ hτ hg
  exact ⟨w, hp, hl⟩

/-- The regularity and exception event in Lemma 7.7(ii) at a fixed start. -/
@[expose] def exceptionRate (t : ℕ) (ρ : ℝ) (reg : Set (Multiset (RandomClause n k)))
    (z : Assignment n) (S : Multiset (RandomClause n k)) : ℝ :=
  scheduleRate (fun us : Schedule n t ↦
    let y := (List.ofFn us).foldl (multisetStep S z) z
    S ∈ reg ∧ ¬ ((exceptionalClauses S z y).card : ℝ) ≤ ρ ^ 4 * n)

/-- Failure to certify every required repair under the side conditions of Lemma 7.4. -/
@[expose] def repairFailureRate (t : ℕ) (ρ : ℝ) (reg : Set (Multiset (RandomClause n k)))
    (R : RepairRule n k) (z : Assignment n) (S : Multiset (RandomClause n k)) : ℝ :=
  scheduleRate (fun us : Schedule n t ↦
    let y := (List.ofFn us).foldl (multisetStep S z) z
    S ∈ reg ∧ ((exceptionalClauses S z y).card : ℝ) ≤ ρ ^ 4 * n ∧ ¬ Repairs R ρ S z y)

/-- The Poisson inputs need only be established for one fixed starting assignment
at a time. The interpolated starting points are determined before sampling. -/
theorem bounds_of_fixed_start (hkn : k ≤ n) (Ereg : Set (Multiset (RandomClause n k)))
    (R : RepairRule n k)
    (hreg : (∑ d : FormulaDraw n k m, drawMass hkn d *
      (walkEvents b t ρ Ereg R).originalRate hkn d none) ≤ 1 / (n : ℝ) ^ 4)
    (hclose : ∀ i, (∑ d : FormulaDraw n k m, drawMass hkn d *
      (walkEvents b t ρ Ereg R).originalRate hkn d (some i)) ≤ Real.exp (-4 * n / (b : ℝ)))
    (hexc : ∀ z, poissonMass (clauseWeight hkn) (exceptionRate t ρ Ereg z) m ≤
      2 * Real.exp (-4 * ρ ^ 10 * n))
    (hrep : ∀ z, poissonMass (clauseWeight hkn) (repairFailureRate t ρ Ereg R z) m ≤
      Real.exp (-(ρ ^ 8) * n)) :
    (walkEvents b t ρ Ereg R).Bounds hkn m ρ where
  regularity := hreg
  proximity := hclose
  exceptions x i := hexc (interpolate (x 0) (x 1) b i)
  repairs x i := hrep (interpolate (x 0) (x 1) b i)

open scoped Classical in
/-- Conditional form of the nonempty-clause part of Theorem 1.1, with coupled
Glauber walks and a prescribed repair rule. No path hypothesis is required. -/
theorem typical_of_walk_bounds (hk : 2 ≤ k) (hkn : k ≤ n) (hm : 1 ≤ m)
    (hα : (m : ℝ) / n ≤ 2 ^ k / 512) (hb : 0 < b) (hρ : 0 < ρ) (hρ' : ρ < 1)
    (reg : Set (Multiset (RandomClause n k))) (R : RepairRule n k)
    (h : (walkEvents b t ρ reg R).Bounds hkn m ρ)
    (hcount : ∑ d : FormulaDraw n k m with ¬ CountCut d, drawMass hkn d ≤ 1 / (2 * (n : ℝ)))
    (herror : connectBound n k m b ρ ≤ 1 / (4 * (n : ℝ) ^ 2)) :
    1 - 1 / (n : ℝ) ≤
      ∑ d : FormulaDraw n k m with
        Typical (drawFormula d) ((walkEvents b t ρ reg R).success hkn d) (2 * t + 2 * b * n),
        drawMass hkn d :=
  typical_of_connect_bounds hk hkn hm hα _ h (walkEvents_shortPaths hb hρ hρ' reg R) hcount herror

end ConnectEvents

variable {n k : ℕ}

/-- For an empty formula the coordinate-flip branch succeeds for all endpoints,
with at most one flip per variable. -/
theorem typical_empty (hn : 0 < n) (F : Formula n 0) : Typical F (fun _ _ ↦ 1) n := by
  have hall (x : Assignment n) : x ∈ solutions F univ := by
    exact mem_solutions.mpr fun j _ ↦ Fin.elim0 j
  have hs : (solutions F univ).Nonempty := ⟨fun _ ↦ false, hall _⟩
  refine typical_of_pairFailure hn hs (fun _ _ _ _ ↦ ⟨zero_le_one, le_rfl⟩) ?_ ?_
  · intro σ _ τ _ _
    obtain ⟨w, _, hp, hw⟩ := connect_empty F σ τ
    refine ⟨w, hp, ?_⟩
    rw [hw, ← card_delta]
    simpa using card_le_univ (delta σ τ)
  · have hpos : 0 < ((solutions F univ).card : ℝ) := Nat.cast_pos.mpr (card_pos.mpr hs)
    simp only [pairFailure, hs, ↓reduceIte, sum_const, nsmul_eq_mul, mul_one, sq]
    rw [div_self (mul_pos hpos hpos).ne', sub_self]
    positivity

open scoped Classical in
/-- The zero-clause branch of Theorem 1.1 has probability one and needs no
solution-count or Poisson estimates. -/
theorem typical_empty_probability (hn : 0 < n) (hkn : k ≤ n) :
    (∑ d : FormulaDraw n k 0 with Typical (drawFormula d) (fun _ _ ↦ 1) n,
      drawMass hkn d) = 1 := by
  rw [filter_true_of_mem (fun d _ ↦ typical_empty hn (drawFormula d))]
  exact sum_drawMass hkn

end

end

end Papers.arxiv_2611_05981
