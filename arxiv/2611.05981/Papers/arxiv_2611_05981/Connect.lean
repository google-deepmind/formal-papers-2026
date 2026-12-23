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

public import Papers.arxiv_2611_05981.FindPath
public import Papers.arxiv_2611_05981.Stationarity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Joining the path segments of Connect

The deterministic path assembly in Algorithm 2 and §7.1. The ambient formula `F`
represents Φ₊ and the indices `I` specify Φ. The input consists of two endpoint walks,
the terminal assignments and the outputs of the repair calls. Only the first `b + 1`
entries of vertex data and the first `b` entries of bridge data are used.
-/

namespace Papers.arxiv_2611_05981

public section

open Finset

variable {n m b N : ℕ} {F : Formula n m} {I : Finset (Fin m)}
  {J : ℕ → Finset (Fin m)} {x y t : ℕ → Assignment n}
  {U V : ℕ → Finset (Fin n)} {σ τ : Assignment n} {left right : List (Fin n)}
  {ρ : ℝ}

/-- Initial set for the second round of repairs in Algorithm 2. -/
@[expose] def bridgeSet (x : ℕ → Assignment n) (U : ℕ → Finset (Fin n)) (i : ℕ) :
    Finset (Fin n) :=
  U i ∪ U (i + 1) ∪ delta (x i) (x (i + 1))

/-- A successful common repair contains all disagreements needed by both endpoints.
Algorithm 4 then uses at most twice its size in flips, in particular at most `2n`. -/
theorem bridge_correct {i : ℕ}
    (hr : IsRepair F (J i) (x i) (bridgeSet x U i) (V i) (t i))
    (hs : Satisfies F I (y i)) (hs' : Satisfies F I (y (i + 1)))
    (ha : AgreesOutside (U i) (y i) (x i))
    (ha' : AgreesOutside (U (i + 1)) (y (i + 1)) (x (i + 1))) :
    ∃ w, findPath F I (y i) (y (i + 1)) (t i) = some w ∧
      SatisfyingPath F I (y i) (y (i + 1)) w ∧ w.length ≤ 2 * (V i).card ∧
      w.length ≤ 2 * n := by
  have hu : AgreesOutside (V i) (y i) (x i) := by
    apply agreesOutside_iff.mpr
    intro j hj
    exact agreesOutside_iff.mp ha j fun h ↦
      hj (hr.contains (mem_union_left _ (mem_union_left _ h)))
  have hu' : AgreesOutside (V i) (y (i + 1)) (x i) := by
    apply agreesOutside_iff.mpr
    intro j hj
    have h : j ∉ U (i + 1) := fun h ↦
      hj (hr.contains (mem_union_left _ (mem_union_right _ h)))
    have heq : x i j = x (i + 1) j := of_not_not fun hn ↦
      hj (hr.contains (mem_union_right _ (mem_delta.mpr hn)))
    exact (agreesOutside_iff.mp ha' j h).trans heq.symm
  obtain ⟨w, hw, hp, _, hl⟩ := findPath_correct hr hs hs' hu hu'
  have hcard : (V i).card ≤ n := by simpa using card_le_univ (V i)
  exact ⟨w, hw, hp, hl, hl.trans (Nat.mul_le_mul_left 2 hcard)⟩

/-- Run the first `b` calls to Algorithm 4 in order, propagating failure. -/
@[expose] def connectBridges (F : Formula n m) (I : Finset (Fin m)) (y t : ℕ → Assignment n) :
    ℕ → Option (List (Fin n))
  | 0 => some []
  | i + 1 => do
    let path ← connectBridges F I y t i
    let bridge ← findPath F I (y i) (y (i + 1)) (t i)
    return path ++ bridge

/-- The final concatenation in Algorithm 2. Each walk is supplied in its original
direction, from an input endpoint to a terminal assignment. -/
@[expose] def assemblePath (F : Formula n m) (I : Finset (Fin m)) (y t : ℕ → Assignment n)
    (b : ℕ) (left right : List (Fin n)) : Option (List (Fin n)) :=
  (connectBridges F I y t b).map fun path ↦ left ++ path ++ right.reverse

private theorem connectBridges_correct {K : ℝ}
    (hs : ∀ i ≤ b, Satisfies F I (y i)) (ha : ∀ i ≤ b, AgreesOutside (U i) (y i) (x i))
    (hr : ∀ i < b, IsRepair F (J i) (x i) (bridgeSet x U i) (V i) (t i))
    (hv : ∀ i < b, 2 * ((V i).card : ℝ) ≤ K) :
    ∃ w, connectBridges F I y t b = some w ∧ SatisfyingPath F I (y 0) (y b) w ∧
      w.length ≤ 2 * b * n ∧ (w.length : ℝ) ≤ b * K := by
  induction b with
  | zero => exact ⟨[], rfl, .nil (hs 0 le_rfl), by simp, by simp⟩
  | succ i ih =>
    obtain ⟨a, ha', pa, la, ba⟩ := ih (fun j hj ↦ hs j (by omega)) (fun j hj ↦ ha j (by omega))
      (fun j hj ↦ hr j (by omega)) (fun j hj ↦ hv j (by omega))
    obtain ⟨c, hc, pc, lc, bc⟩ := bridge_correct (hr i (Nat.lt_succ_self i))
      (hs i (by omega)) (hs _ le_rfl) (ha i (by omega)) (ha _ le_rfl)
    refine ⟨a ++ c, by simp [connectBridges, ha', hc], pa.append pc, ?_, ?_⟩
    · rw [List.length_append, Nat.mul_succ, Nat.add_mul]
      exact Nat.add_le_add la bc
    · have hkc : (c.length : ℝ) ≤ 2 * (V i).card := by exact_mod_cast lc
      rw [List.length_append, Nat.cast_add, Nat.cast_succ, add_mul, one_mul]
      exact add_le_add ba (hkc.trans (hv i (Nat.lt_succ_self i)))

private theorem assemblePath_correct {K : ℝ}
    (pl : SatisfyingPath F I σ (y 0) left) (pr : SatisfyingPath F I τ (y b) right)
    (hl : left.length ≤ N) (hl' : right.length ≤ N)
    (hs : ∀ i ≤ b, Satisfies F I (y i)) (ha : ∀ i ≤ b, AgreesOutside (U i) (y i) (x i))
    (hr : ∀ i < b, IsRepair F (J i) (x i) (bridgeSet x U i) (V i) (t i))
    (hv : ∀ i < b, 2 * ((V i).card : ℝ) ≤ K) :
    ∃ w, assemblePath F I y t b left right = some w ∧ SatisfyingPath F I σ τ w ∧
      w.length ≤ 2 * N + 2 * b * n ∧ (w.length : ℝ) ≤ 2 * N + b * K := by
  obtain ⟨w, hw, hp, ha', hK⟩ := connectBridges_correct hs ha hr hv
  refine ⟨left ++ w ++ right.reverse, by simp [assemblePath, hw],
    (pl.append hp).append pr.reverse, ?_, ?_⟩
  · rw [List.length_append, List.length_reverse, List.length_append]
    omega
  · rw [List.length_append, List.length_reverse, List.length_append, Nat.cast_add, Nat.cast_add]
    linarith [(Nat.cast_le.mpr hl : (left.length : ℝ) ≤ N),
      (Nat.cast_le.mpr hl' : (right.length : ℝ) ≤ N)]

private theorem endpoint_properties {i : ℕ}
    (hi : (U i = ∅ ∧ y i = x i ∧ Satisfies F I (x i)) ∨
      IsRepair F (J i) (x i) ∅ (U i) (y i)) :
    Satisfies F I (y i) ∧ AgreesOutside (U i) (y i) (x i) := by
  rcases hi with ⟨_, heq, hs⟩ | hr
  · rw [heq]
    exact ⟨hs, agreesOutside_iff.mpr fun _ _ ↦ rfl⟩
  · exact ⟨fun j _ ↦ hr.target j (mem_univ _), hr.agrees⟩

/-- The unconditional length guarantee for every successful assembly in Algorithm 2.
The end walks have their stationary steps removed. A vertex is either an unchanged
solution or the output of a first-round repair. -/
theorem connect_of_repairs
    (pl : SatisfyingPath F I σ (y 0) left) (pr : SatisfyingPath F I τ (y b) right)
    (hl : left.length ≤ N) (hl' : right.length ≤ N)
    (hfirst : ∀ i ≤ b, (U i = ∅ ∧ y i = x i ∧ Satisfies F I (x i)) ∨
      IsRepair F (J i) (x i) ∅ (U i) (y i))
    (hr : ∀ i < b, IsRepair F (J i) (x i) (bridgeSet x U i) (V i) (t i)) :
    ∃ w, assemblePath F I y t b left right = some w ∧ SatisfyingPath F I σ τ w ∧
      w.length ≤ 2 * N + 2 * b * n := by
  have hv (i : ℕ) (_hi : i < b) : 2 * ((V i).card : ℝ) ≤ 2 * (n : ℝ) := by
    have hc : (V i).card ≤ n := by simpa using card_le_univ (V i)
    exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hc) (by norm_num)
  obtain ⟨w, hw, hp, hlen, _⟩ := assemblePath_correct pl pr hl hl'
    (fun i hi ↦ (endpoint_properties (hfirst i hi)).1)
    (fun i hi ↦ (endpoint_properties (hfirst i hi)).2) hr hv
  exact ⟨w, hw, hp, hlen⟩

/-- Counting the three contributions to a common repair's initial set in §7.1. -/
theorem bridgeSet_size {i : ℕ} (h : 8 * ((U i).card : ℝ) ≤ ρ ^ 2 * n)
    (h' : 8 * ((U (i + 1)).card : ℝ) ≤ ρ ^ 2 * n)
    (hd : 8 * (hammingDist (x i) (x (i + 1)) : ℝ) ≤ ρ ^ 2 * n) :
    8 * ((bridgeSet x U i).card : ℝ) ≤ 3 * ρ ^ 2 * n := by
  have hc : (bridgeSet x U i).card ≤
      (U i).card + (U (i + 1)).card + hammingDist (x i) (x (i + 1)) := by
    rw [← card_delta]
    exact (card_union_le _ _).trans (Nat.add_le_add_right (card_union_le _ _) _)
  have hcast : ((bridgeSet x U i).card : ℝ) ≤
      (U i).card + ((U (i + 1)).card : ℝ) + hammingDist (x i) (x (i + 1)) := by
    exact_mod_cast hc
  linarith

/-- Deterministic length bound on the good events in §7.1. The second-round guarantee
is only required for sets within its size threshold. The proof verifies that threshold
for each set generated by the algorithm. -/
theorem connect_of_goodRepairs (hρ : 0 < ρ) (hρ' : ρ < 1)
    (pl : SatisfyingPath F I σ (y 0) left) (pr : SatisfyingPath F I τ (y b) right)
    (hl : left.length ≤ N) (hl' : right.length ≤ N)
    (hfirst : ∀ i ≤ b, (U i = ∅ ∧ y i = x i ∧ Satisfies F I (x i)) ∨
      IsGoodRepair F (J i) (x i) ∅ (U i) (y i) ρ)
    (hclose : ∀ i < b, 8 * (hammingDist (x i) (x (i + 1)) : ℝ) ≤ ρ ^ 2 * n)
    (hr : ∀ i < b, 2 * ((bridgeSet x U i).card : ℝ) ≤ ρ ^ 2 * n →
      IsGoodRepair F (J i) (x i) (bridgeSet x U i) (V i) (t i) ρ) :
    ∃ w, assemblePath F I y t b left right = some w ∧ SatisfyingPath F I σ τ w ∧
      w.length ≤ 2 * N + 2 * b * n ∧ (w.length : ℝ) ≤ 2 * N + b * (ρ * n) := by
  have hp : 0 ≤ ρ ^ 2 * n := by positivity
  have hU (i : ℕ) (hi : i ≤ b) : 8 * ((U i).card : ℝ) ≤ ρ ^ 2 * n := by
    rcases hfirst i hi with ⟨he, _, _⟩ | hg
    · simpa [he] using hp
    · have hu := hg.size
      rw [card_empty, Nat.cast_zero, mul_zero, zero_add] at hu
      apply le_of_mul_le_mul_left _ hρ
      linarith
  have hW (i : ℕ) (hi : i < b) : 2 * ((bridgeSet x U i).card : ℝ) ≤ ρ ^ 2 * n := by
    linarith [bridgeSet_size (hU i hi.le) (hU (i + 1) hi) (hclose i hi)]
  have hV (i : ℕ) (hi : i < b) : 2 * ((V i).card : ℝ) ≤ ρ * n := by
    apply le_of_mul_le_mul_left _ (show 0 < 4 * ρ by positivity)
    linarith [(hr i hi (hW i hi)).size, hW i hi, mul_le_mul_of_nonneg_right hρ'.le hp]
  have hY (i : ℕ) (hi : i ≤ b) := endpoint_properties
    ((hfirst i hi).imp_right IsGoodRepair.isRepair)
  exact assemblePath_correct pl pr hl hl' (fun i hi ↦ (hY i hi).1) (fun i hi ↦ (hY i hi).2)
    (fun i hi ↦ (hr i hi (hW i hi)).isRepair) hV

/-- The zero-clause branch of Algorithm 2. Every disagreement is legal, so the
least-candidate rule flips the differing coordinates in increasing order. -/
theorem connect_empty (F : Formula n 0) (σ τ : Assignment n) :
    ∃ w, greedyRoute F univ τ (hammingDist σ τ) σ = some w ∧
      SatisfyingPath F univ σ τ w ∧ w.length = hammingDist σ τ := by
  have hs (J : Finset (Fin 0)) (z : Assignment n) : Satisfies F J z := fun j ↦ Fin.elim0 j
  have hr : IsRepair F univ σ ∅ univ τ := by
    refine isRepair_of_progress (hs _ _) (empty_subset _) (hs _ _) (agreesOutside_univ _ _) ?_
    intro J z _ _ hne
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hne
    exact ⟨i, hi, hs _ _⟩
  exact hr.greedyRoute_correct (hs _ _) (agreesOutside_univ _ _)

/-- An explicit bridge between distinct terminal assignments in the good-repair regime.
The left walk flips a third variable before the bridge changes variable zero. -/
theorem connect_witness :
    ∃ (F : Formula 64 1) (x : ℕ → Assignment 64) (σ : Assignment 64),
      (∀ j, (F j).vars.card = 2) ∧ σ ≠ x 1 ∧
      SatisfyingPath F univ σ (x 0) [2] ∧ Satisfies F univ (x 1) ∧
      hammingDist (x 0) (x 1) = 1 ∧
      IsGoodRepair F univ (x 0) (bridgeSet x (fun _ ↦ ∅) 0) {0} (x 0) (1 / 2) ∧
      ∃ w, assemblePath F univ x (fun _ ↦ x 0) 1 [2] [] = some w ∧
        SatisfyingPath F univ σ (x 1) w ∧ (w.length : ℝ) ≤ 2 + 1 / 2 * 64 := by
  let F : Formula 64 1 := fun _ ↦ ⟨{0, 1}, fun _ ↦ true⟩
  let z : Assignment 64 := fun _ ↦ true
  let x : ℕ → Assignment 64 := fun i ↦ if i = 0 then z else BooleanFunction.flipCoord 0 z
  let σ := BooleanFunction.flipCoord 2 z
  let U : ℕ → Finset (Fin 64) := fun _ ↦ ∅
  have hs (a : Assignment 64) (ha : a 1 = true) : Satisfies F univ a := by
    intro j _
    exact ⟨1, mem_sat.mpr ⟨by simp [F], ha⟩⟩
  have hx (i : ℕ) : Satisfies F univ (x i) := by
    apply hs
    unfold x
    split
    · rfl
    · rw [BooleanFunction.flipCoord_of_ne z (by decide : (1 : Fin 64) ≠ 0)]
  have hσ : Satisfies F univ σ := by
    apply hs
    exact BooleanFunction.flipCoord_of_ne z (by decide : (1 : Fin 64) ≠ 2)
  have pl : SatisfyingPath F univ σ (x 0) [2] := by
    refine .cons 2 hσ ?_
    unfold σ
    rw [BooleanFunction.flipCoord_flipCoord]
    exact .nil (hx 0)
  have hd : delta (x 0) (x 1) = {0} := by
    ext j
    by_cases hj : j = 0
    · subst j
      simp [x]
    · simp [x, hj, BooleanFunction.flipCoord_of_ne z hj]
  have hdist : hammingDist (x 0) (x 1) = 1 := by rw [← card_delta, hd, card_singleton]
  have hg : IsGoodRepair F univ (x 0) (bridgeSet x U 0) {0} (x 0) (1 / 2) := by
    have hw : bridgeSet x U 0 = {0} := by simp [bridgeSet, U, hd]
    refine isGoodRepair_of_size ?_ (by norm_num) (by norm_num) (by rw [hw]; norm_num)
    refine isRepair_of_progress (hx 0) (by rw [hw]) (hx 0)
      (agreesOutside_iff.mpr fun _ _ ↦ rfl) ?_
    intro J a ha _ hne
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hne
    refine ⟨i, hi, (satisfies_flip_iff ha i).mpr ?_⟩
    intro j _ hf
    have hi' : i ∈ sat (F j) a := hf.symm ▸ mem_singleton_self i
    exact hi (mem_sat.mp hi').2
  refine ⟨F, x, σ, fun _ ↦ by simp [F], ?_, pl, hx 1, hdist, hg, ?_⟩
  · intro he
    have hz := congrFun he 0
    simp [σ, x, z, BooleanFunction.flipCoord_apply] at hz
  · obtain ⟨w, hw, hp, _, hlen⟩ := connect_of_goodRepairs
      (b := 1) (N := 1) (J := fun _ ↦ univ) (U := U) (V := fun _ ↦ {0})
      (x := x) (t := fun _ ↦ x 0) (ρ := 1 / 2)
      (by norm_num) (by norm_num) pl (.nil (hx 1)) (by simp) (by simp)
      (fun i _ ↦ .inl ⟨rfl, rfl, hx i⟩)
      (by
        intro i hi
        obtain rfl : i = 0 := by omega
        norm_num [hdist])
      (by
        intro i hi _
        obtain rfl : i = 0 := by omega
        exact hg)
    exact ⟨w, hw, hp, by simpa using hlen⟩

/-- Keep precisely those proposals at which the current assignment changes. -/
def acceptedMoves {k : ℕ} (G : Mask n k m) :
    Assignment n → List (Fin n × Bool) → List (Fin n)
  | _, [] => []
  | z, u :: us =>
    let z' := glauberStep G z u
    let rest := acceptedMoves G z' us
    if z' = z then rest else u.1 :: rest

/-- For either endpoint, the retained clauses include every occurrence of the
original formula. Removing stationary steps gives a satisfying path in that formula. -/
theorem glauberWalk_path {k : ℕ} {d : FormulaDraw n k m}
    (hσ : Satisfies (drawFormula d) I σ) (us : List (Fin n × Bool)) :
    SatisfyingPath (drawFormula d) I σ (glauberWalk (mask d σ) σ us)
      (acceptedMoves (mask d σ) σ us) ∧
      (acceptedMoves (mask d σ) σ us).length ≤ us.length := by
  let G := mask d σ
  have hs (z : Assignment n) (hz : SolvesMask G z) : Satisfies (drawFormula d) I z := by
    intro j hj
    apply solvesMask_iff.mp hz j (d j)
    unfold G mask
    exact ite_eq_left (hσ j hj)
  have hpath (z : Assignment n) (hz : SolvesMask G z) :
      SatisfyingPath (drawFormula d) I z (us.foldl (glauberStep G) z)
        (acceptedMoves G z us) ∧ (acceptedMoves G z us).length ≤ us.length := by
    induction us generalizing z with
    | nil => exact ⟨.nil (hs z hz), le_rfl⟩
    | cons u us ih =>
      obtain ⟨hp, hl⟩ := ih _ (glauberStep_solves hz u)
      simp only [acceptedMoves, List.foldl_cons, List.length_cons]
      split
      · rename_i he
        rw [he] at hp hl ⊢
        exact ⟨hp, hl.trans (Nat.le_succ _)⟩
      · rename_i hne
        have he : glauberStep G z u = BooleanFunction.flipCoord u.1 z := by
          unfold glauberStep at hne ⊢
          split
          · rfl
          · rename_i hno
            exact (hne (ite_eq_right hno)).elim
        refine ⟨.cons u.1 (hs z hz) ?_, by rw [List.length_cons]; omega⟩
        rw [← he]
        exact hp
  exact hpath σ (solvesMask_start d σ)

/-- Deterministic assembly using the two Glauber walks with a shared update sequence.
Here `d` records the augmented formula, and `I` selects the original clauses. -/
theorem connect_from_walks {k : ℕ} {d : FormulaDraw n k m} (us : List (Fin n × Bool))
    (hσ : Satisfies (drawFormula d) I σ) (hτ : Satisfies (drawFormula d) I τ)
    (h0 : y 0 = glauberWalk (mask d σ) σ us) (hb : y b = glauberWalk (mask d τ) τ us)
    (hfirst : ∀ i ≤ b, (U i = ∅ ∧ y i = x i ∧ Satisfies (drawFormula d) I (x i)) ∨
      IsRepair (drawFormula d) (J i) (x i) ∅ (U i) (y i))
    (hr : ∀ i < b, IsRepair (drawFormula d) (J i) (x i) (bridgeSet x U i) (V i) (t i)) :
    ∃ w, assemblePath (drawFormula d) I y t b (acceptedMoves (mask d σ) σ us)
      (acceptedMoves (mask d τ) τ us) = some w ∧
      SatisfyingPath (drawFormula d) I σ τ w ∧ w.length ≤ 2 * us.length + 2 * b * n := by
  obtain ⟨pl, hl⟩ := glauberWalk_path hσ us
  obtain ⟨pr, hl'⟩ := glauberWalk_path hτ us
  rw [← h0] at pl
  rw [← hb] at pr
  exact connect_of_repairs pl pr hl hl' hfirst hr


/-- A shared proposal can be rejected at one endpoint and accepted at the other.
The example exercises both the common repair and the reversal of a nonempty walk. -/
theorem connect_walks_witness :
    ∃ (d : FormulaDraw 2 2 1) (σ τ : Assignment 2) (y : ℕ → Assignment 2),
      σ ≠ τ ∧ Satisfies (drawFormula d) univ σ ∧ Satisfies (drawFormula d) univ τ ∧
      acceptedMoves (mask d σ) σ [(0, true)] = [] ∧
      acceptedMoves (mask d τ) τ [(0, true)] = [0] ∧
      ∃ w, assemblePath (drawFormula d) univ y (fun _ ↦ y 1) 1 [] [0] = some w ∧
        SatisfyingPath (drawFormula d) univ σ τ w ∧ w.length ≤ 6 := by
  let s : Scope 2 2 := ⟨univ, by simp⟩
  let d : FormulaDraw 2 2 1 := fun _ ↦ ⟨s, fun _ ↦ true⟩
  let σ : Assignment 2 := fun i ↦ decide (i = 0)
  let τ : Assignment 2 := fun i ↦ decide (i = 1)
  let y : ℕ → Assignment 2 := fun i ↦ if i = 0 then σ else fun _ ↦ true
  let us : List (Fin 2 × Bool) := [(0, true)]
  have hσ : Satisfies (drawFormula d) univ σ := by decide +revert
  have hτ : Satisfies (drawFormula d) univ τ := by decide +revert
  have h0 : y 0 = glauberWalk (mask d σ) σ us := by decide +revert
  have h1 : y 1 = glauberWalk (mask d τ) τ us := by decide +revert
  have hl : acceptedMoves (mask d σ) σ us = [] := by decide +revert
  have hr : acceptedMoves (mask d τ) τ us = [0] := by decide +revert
  refine ⟨d, σ, τ, y, by decide +revert, hσ, hτ, hl, hr, ?_⟩
  have hs : Satisfies (drawFormula d) univ (y 1) := by decide +revert
  have hfirst (i : ℕ) (hi : i ≤ 1) : Satisfies (drawFormula d) univ (y i) := by
    rcases Nat.eq_zero_or_pos i with h | h
    · subst i
      exact hσ
    · rw [show i = 1 by omega]
      exact hs
  have hrepair : IsRepair (drawFormula d) univ (y 0) (bridgeSet y (fun _ ↦ ∅) 0) univ (y 1) := by
    refine isRepair_of_progress hσ (subset_univ _) hs (agreesOutside_univ _ _) ?_
    intro J a ha _ hne
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hne
    refine ⟨i, hi, (satisfies_flip_iff ha i).mpr ?_⟩
    intro j _ hf
    have hi' : i ∈ sat (drawFormula d j) a := hf.symm ▸ mem_singleton_self i
    apply hi
    simpa [drawFormula, drawClause, y, d, s] using (mem_sat.mp hi').2
  obtain ⟨w, hw, hp, hlen⟩ := connect_from_walks (x := y) (J := fun _ ↦ univ)
    (V := fun _ ↦ univ) (U := fun _ ↦ ∅) (t := fun _ ↦ y 1) (b := 1) us hσ hτ h0 h1
    (fun i hi ↦ .inl ⟨rfl, rfl, hfirst i hi⟩)
    (by
      intro i hi
      obtain rfl : i = 0 := by omega
      exact hrepair)
  rw [hl, hr] at hw
  exact ⟨w, hw, hp, hlen⟩

end

end Papers.arxiv_2611_05981
