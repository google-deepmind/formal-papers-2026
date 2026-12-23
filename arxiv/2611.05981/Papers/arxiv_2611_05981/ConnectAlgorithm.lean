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

public import Papers.arxiv_2611_05981.ConnectTransferEvents
public import Papers.arxiv_2611_05981.BlockInterpolation
public import Papers.arxiv_2611_05981.Connect
import Mathlib.Tactic.Linarith

/-!
# Algorithm 2 given a repair procedure

The random inputs are an auxiliary draw and a shared update schedule. All steps,
including the final path check, are executable given the repair procedure.
-/

namespace Papers.arxiv_2611_05981

public section

open Finset Augmentation Spread BooleanFunction

variable {n k m b t : ℕ}

/-- A deterministic repair procedure on the augmented multiset. Failure is `none`. -/
abbrev RepairRule (n k : ℕ) :=
  Multiset (RandomClause n k) → Assignment n → Assignment n → Finset (Fin n) →
    Option (Finset (Fin n) × Assignment n)

/-- Check every visited assignment and the final endpoint. -/
def verifyPath (F : Formula n m) (τ : Assignment n) : Assignment n → List (Fin n) → Bool
  | σ, [] => decide (Satisfies F univ σ ∧ σ = τ)
  | σ, i :: w => decide (Satisfies F univ σ) && verifyPath F τ (flipCoord i σ) w

theorem verifyPath_iff {F : Formula n m} {σ τ : Assignment n} {w : List (Fin n)} :
    verifyPath F τ σ w = true ↔ SatisfyingPath F univ σ τ w := by
  induction w generalizing σ with
  | nil =>
    rw [verifyPath, decide_eq_true_eq]
    constructor
    · rintro ⟨hs, rfl⟩
      exact .nil hs
    · intro h
      cases h with
      | nil hs => exact ⟨hs, rfl⟩
  | cons i w ih =>
    rw [verifyPath, Bool.and_eq_true, decide_eq_true_eq, ih]
    constructor
    · exact fun h ↦ .cons i h.1 h.2
    · intro h
      cases h with
      | cons _ hs hp => exact ⟨hs, hp⟩

namespace ConnectAlgorithm

/-- The flips in an endpoint walk, omitting stationary steps. -/
@[expose] def moves (S : Multiset (RandomClause n k)) (z : Assignment n) :
    Assignment n → List (Fin n × Bool) → List (Fin n)
  | _, [] => []
  | x, u :: us =>
    let y := multisetStep S z x u
    let rest := moves S z y us
    if y = x then rest else u.1 :: rest

theorem moves_path {d : FormulaDraw n k m} {S : Multiset (RandomClause n k)}
    (hs : ∀ i, d i ∈ S) {z : Assignment n} (hz : z ∈ drawSolutions d)
    (us : List (Fin n × Bool)) :
    SatisfyingPath (drawFormula d) univ z (us.foldl (multisetStep S z) z) (moves S z z us) ∧
      (moves S z z us).length ≤ us.length := by
  have hz' := mem_solutions.mp hz
  have hstep (x : Assignment n) (hx : Satisfies (drawFormula d) univ x) (u : Fin n × Bool) :
      Satisfies (drawFormula d) univ (multisetStep S z x u) := by
    unfold multisetStep
    split
    · next h => exact fun j hj ↦ h.2 (d j) (hs j) (hz' j hj)
    · exact hx
  suffices h : ∀ x, Satisfies (drawFormula d) univ x →
      SatisfyingPath (drawFormula d) univ x (us.foldl (multisetStep S z) x) (moves S z x us) ∧
        (moves S z x us).length ≤ us.length from h z hz'
  intro x hx
  induction us generalizing x with
  | nil => exact ⟨.nil hx, le_rfl⟩
  | cons u us ih =>
    obtain ⟨hp, hl⟩ := ih _ (hstep x hx u)
    simp only [moves, List.foldl_cons, List.length_cons]
    split
    · next he =>
      rw [he] at hp hl ⊢
      exact ⟨hp, hl.trans (Nat.le_succ _)⟩
    · next hne =>
      have he : multisetStep S z x u = flipCoord u.1 x := by
        unfold multisetStep at hne ⊢
        split
        · rfl
        · next h => exact (hne (ite_eq_right h)).elim
      refine ⟨.cons u.1 hx ?_, by rw [List.length_cons]; omega⟩
      rw [← he]
      exact hp

/-- Both rounds of repair and the calls to Algorithm 4. Each default projection
is guarded by a check that its repair call succeeded. -/
@[expose] def joinRepairs (F : Formula n m) (b : ℕ) (x : ℕ → Assignment n)
    (call : ℕ → Finset (Fin n) → Option (Finset (Fin n) × Assignment n))
    (left right : List (Fin n)) : Option (List (Fin n)) :=
  let attempt := fun i W ↦ (call i W).getD (∅, x i)
  let first := fun i ↦ if i = 0 ∨ i = b then (∅, x i) else attempt i ∅
  let U := fun i ↦ (first i).1
  let y := fun i ↦ (first i).2
  let second := fun i ↦ attempt i (bridgeSet x U i)
  if (∀ i : Fin b, i.val ≠ 0 → (call i ∅).isSome) ∧
      (∀ i : Fin b, (call i (bridgeSet x U i)).isSome) then
    assemblePath F univ y (fun i ↦ (second i).2) b left right
  else none

/-- On good runs the requested sets fit within the repair threshold, so none of
the required calls returns failure. -/
theorem joinRepairs_good {F : Formula n m} {x : ℕ → Assignment n}
    {call : ℕ → Finset (Fin n) → Option (Finset (Fin n) × Assignment n)}
    {σ τ : Assignment n} {left right : List (Fin n)} {ρ : ℝ}
    (hρ : 0 < ρ) (hρ' : ρ < 1)
    (pl : SatisfyingPath F univ σ (x 0) left) (pr : SatisfyingPath F univ τ (x b) right)
    (hl : left.length ≤ t) (hl' : right.length ≤ t)
    (hc : ∀ i < b, 8 * (hammingDist (x i) (x (i + 1)) : ℝ) ≤ ρ ^ 2 * n)
    (hr : ∀ i < b, ∀ W : Finset (Fin n), 2 * (W.card : ℝ) ≤ ρ ^ 2 * n →
      ∃ U a, call i W = some (U, a) ∧ IsGoodRepair F ∅ (x i) W U a ρ) :
    ∃ w, joinRepairs F b x call left right = some w ∧ SatisfyingPath F univ σ τ w ∧
      w.length ≤ 2 * t + 2 * b * n ∧ (w.length : ℝ) ≤ 2 * t + b * (ρ * n) := by
  let attempt := fun i W ↦ (call i W).getD (∅, x i)
  let first := fun i ↦ if i = 0 ∨ i = b then (∅, x i) else attempt i ∅
  let U := fun i ↦ (first i).1
  let y := fun i ↦ (first i).2
  let second := fun i ↦ attempt i (bridgeSet x U i)
  have htry (i : ℕ) (hi : i < b) (W : Finset (Fin n)) (hw : 2 * (W.card : ℝ) ≤ ρ ^ 2 * n) :
      (call i W).isSome ∧ IsGoodRepair F ∅ (x i) W (attempt i W).1 (attempt i W).2 ρ := by
    obtain ⟨A, r, heq, hg⟩ := hr i hi W hw
    unfold attempt
    rw [heq]
    exact ⟨rfl, hg⟩
  have hempty : 2 * ((∅ : Finset (Fin n)).card : ℝ) ≤ ρ ^ 2 * n := by
    rw [card_empty, Nat.cast_zero, mul_zero]
    positivity
  have hfirst (i : ℕ) (hi : i ≤ b) :
      (U i = ∅ ∧ y i = x i ∧ Satisfies F univ (x i)) ∨
        IsGoodRepair F ∅ (x i) ∅ (U i) (y i) ρ := by
    by_cases he : i = 0 ∨ i = b
    · left
      refine ⟨by simp [U, first, he], by simp [y, first, he], ?_⟩
      rcases he with rfl | rfl
      · exact pl.reverse.start
      · exact pr.reverse.start
    · right
      have hg := (htry i (lt_of_le_of_ne hi (fun h ↦ he (.inr h))) ∅ hempty).2
      simpa only [U, y, first, ite_eq_right he] using hg
  have hsecond (i : ℕ) (hi : i < b) (hw : 2 * ((bridgeSet x U i).card : ℝ) ≤ ρ ^ 2 * n) :
      IsGoodRepair F ∅ (x i) (bridgeSet x U i) (second i).1 (second i).2 ρ :=
    (htry i hi _ hw).2
  have hU (i : ℕ) (hi : i ≤ b) : 8 * ((U i).card : ℝ) ≤ ρ ^ 2 * n := by
    rcases hfirst i hi with he | hg
    · rw [he.1, card_empty, Nat.cast_zero, mul_zero]
      positivity
    · have hu := hg.size
      rw [card_empty, Nat.cast_zero, mul_zero, zero_add] at hu
      apply le_of_mul_le_mul_left _ hρ
      linarith
  have hW (i : ℕ) (hi : i < b) : 2 * ((bridgeSet x U i).card : ℝ) ≤ ρ ^ 2 * n := by
    linarith [bridgeSet_size (hU i hi.le) (hU (i + 1) hi) (hc i hi)]
  have hcalls : (∀ i : Fin b, i.val ≠ 0 → (call i ∅).isSome) ∧
      (∀ i : Fin b, (call i (bridgeSet x U i)).isSome) :=
    ⟨fun i _ ↦ (htry i i.isLt ∅ hempty).1, fun i ↦ (htry i i.isLt _ (hW i i.isLt)).1⟩
  have hy0 : y 0 = x 0 := by simp [y, first]
  have hyb : y b = x b := by simp [y, first]
  rw [← hy0] at pl
  rw [← hyb] at pr
  unfold joinRepairs
  dsimp only
  rw [ite_eq_left hcalls]
  exact connect_of_goodRepairs (J := fun _ ↦ ∅) (V := fun i ↦ (second i).1)
    (t := fun i ↦ (second i).2) hρ hρ' pl pr hl hl' hfirst hc hsecond

/-- Couple every interpolation walk with the same schedule, record the endpoint
moves, and apply the two rounds of repair and greedy routing. -/
@[expose] def candidate (R : RepairRule n k) (b : ℕ) (d a : FormulaDraw n k m)
    (σ τ : Assignment n) (us : Schedule n t) : Option (List (Fin n)) :=
  let S := augmented σ τ d a
  let x := multisetTerminal S σ τ b (List.ofFn us)
  joinRepairs (drawFormula d) b x (fun i ↦ R S (interpolate σ τ b i) (x i))
    (moves S σ σ (List.ofFn us)) (moves S τ τ (List.ofFn us))

end ConnectAlgorithm

/-- Algorithm 2. The auxiliary draw and schedule are supplied explicitly. A failed
call or an invalid path returns `none`, and an empty formula uses the direct route. -/
@[expose] def connect (R : RepairRule n k) (b : ℕ) (d a : FormulaDraw n k m)
    (σ τ : Assignment n) (us : Schedule n t) : Option (List (Fin n)) :=
  if m = 0 then greedyRoute (drawFormula d) univ τ (hammingDist σ τ) σ
  else do
    let w ← ConnectAlgorithm.candidate R b d a σ τ us
    if w.length ≤ 2 * t + 2 * b * n ∧ verifyPath (drawFormula d) τ σ w then some w else none

/-- The empty-formula branch succeeds for every pair independently of all random bits. -/
theorem connect_zero (R : RepairRule n k) (b : ℕ) (d a : FormulaDraw n k 0)
    (σ τ : Assignment n) (us : Schedule n t) :
    ∃ w, connect R b d a σ τ us = some w ∧ SatisfyingPath (drawFormula d) univ σ τ w ∧
      w.length = hammingDist σ τ := by
  simp only [connect, ↓reduceIte]
  exact connect_empty _ _ _

/-- A verified result is sound even for an arbitrary repair rule, including one
that can return incorrect data. -/
theorem connect_correct {R : RepairRule n k} {d a : FormulaDraw n k m} {σ τ : Assignment n}
    {us : Schedule n t} {w : List (Fin n)} (h : connect R b d a σ τ us = some w) :
    SatisfyingPath (drawFormula d) univ σ τ w ∧
      w.length ≤ if m = 0 then n else 2 * t + 2 * b * n := by
  by_cases hm : m = 0
  · subst m
    obtain ⟨v, hv, hp, hlen⟩ := connect_zero R b d a σ τ us
    obtain rfl := Option.some.inj (hv.symm.trans h)
    refine ⟨hp, ?_⟩
    rw [hlen, ← card_delta, ite_eq_left rfl]
    simpa using card_le_univ (delta σ τ)
  rw [ite_eq_right hm]
  cases hc : ConnectAlgorithm.candidate R b d a σ τ us with
  | none => simp [connect, hm, hc] at h
  | some v =>
    simp only [connect, hm, ↓reduceIte, hc] at h
    change (if v.length ≤ 2 * t + 2 * b * n ∧ verifyPath (drawFormula d) τ σ v then
      some v else none) = some w at h
    split at h
    · next hh =>
      obtain rfl := Option.some.inj h
      exact ⟨verifyPath_iff.mp hh.2, hh.1⟩
    · contradiction

/-- The verifier accepts every legal candidate within budget. -/
theorem connect_of_candidate {R : RepairRule n k} {d a : FormulaDraw n k m} {σ τ : Assignment n}
    {us : Schedule n t} {w : List (Fin n)} (hm : 1 ≤ m)
    (h : ConnectAlgorithm.candidate R b d a σ τ us = some w)
    (hp : SatisfyingPath (drawFormula d) univ σ τ w) (hl : w.length ≤ 2 * t + 2 * b * n) :
    connect R b d a σ τ us = some w := by
  simp [connect, Nat.ne_of_gt hm, h, hl, verifyPath_iff.mpr hp]

end

end Papers.arxiv_2611_05981
