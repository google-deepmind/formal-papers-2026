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

public import Papers.arxiv_2611_05981.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Greedy routing via a common repair target

Definition 7.3, Algorithm 4 and the deterministic path argument of Lemma 7.5 in
`chapter/connectivity.tex`. A path is stored as its initial assignment and a list of
coordinates. Each coordinate determines the next assignment by a single flip.
-/

namespace Papers.arxiv_2611_05981

public section

open BooleanFunction

variable {n m : ℕ} {F : Formula n m} {I I₀ : Finset (Fin m)}
  {x y y' z t : Assignment n} {U W : Finset (Fin n)} {moves : List (Fin n)}

/-- A satisfying path, indexed by its endpoints and list of flips. -/
inductive SatisfyingPath (F : Formula n m) (I : Finset (Fin m)) :
    Assignment n → Assignment n → List (Fin n) → Prop
  | nil {x : Assignment n} (hx : Satisfies F I x) : SatisfyingPath F I x x []
  | cons {x y : Assignment n} {w : List (Fin n)} (i : Fin n) (hx : Satisfies F I x)
      (h : SatisfyingPath F I (flipCoord i x) y w) : SatisfyingPath F I x y (i :: w)

/-- The initial vertex of a satisfying path satisfies the formula. -/
theorem SatisfyingPath.start (h : SatisfyingPath F I x y moves) : Satisfies F I x := by
  cases h with
  | nil hx => exact hx
  | cons _ hx _ => exact hx

/-- Concatenating paths identifies the shared endpoint. -/
theorem SatisfyingPath.append {rest : List (Fin n)} (h : SatisfyingPath F I x y moves)
    (h' : SatisfyingPath F I y z rest) : SatisfyingPath F I x z (moves ++ rest) := by
  induction h with
  | nil _ => exact h'
  | cons i hx _ ih => exact .cons i hx (ih h')

/-- Single-coordinate flips are involutions, so reversing the list traverses the path back. -/
theorem SatisfyingPath.reverse (h : SatisfyingPath F I x y moves) :
    SatisfyingPath F I y x moves.reverse := by
  induction h with
  | nil hx => exact .nil hx
  | cons i hx h ih =>
    rw [List.reverse_cons]
    exact ih.append (.cons i h.start (by rw [flipCoord_flipCoord]; exact .nil hx))

/-- Flipping a disagreeing coordinate removes precisely that disagreement. -/
theorem hammingDist_flip_of_ne {i : Fin n} (hi : x i ≠ t i) :
    hammingDist (flipCoord i x) t + 1 = hammingDist x t := by
  have hin : i ∉ delta (flipCoord i x) t := by simp [hi]
  have hd : delta x t = insert i (delta (flipCoord i x) t) := by
    ext j
    by_cases hj : j = i
    · subst j
      simp [hi]
    · simp [hj, flipCoord_of_ne x hj]
  rw [← card_delta, ← card_delta x t, hd, Finset.card_insert_of_notMem hin]

/-- Every satisfying path has at least the Hamming distance many flips. -/
theorem SatisfyingPath.hamming_le (h : SatisfyingPath F I x y moves) :
    hammingDist x y ≤ moves.length := by
  induction h with
  | nil _ => simp
  | @cons x y w i hx h ih =>
    have hone : hammingDist x (flipCoord i x) = 1 := by
      have hi : x i ≠ flipCoord i x i := by simp
      simpa using (hammingDist_flip_of_ne hi).symm
    have htri := hammingDist_triangle x (flipCoord i x) y
    rw [List.length_cons]
    omega

/-- The first flip of a nonconstant shortest path is a legal disagreement. -/
theorem SatisfyingPath.first_of_shortest (h : SatisfyingPath F I x t moves)
    (hl : moves.length = hammingDist x t) (hne : x ≠ t) :
    ∃ i, x i ≠ t i ∧ Satisfies F I (flipCoord i x) := by
  cases h with
  | nil _ => exact (hne rfl).elim
  | @cons x t w i hx h =>
    refine ⟨i, ?_, h.start⟩
    intro heq
    have hi : flipCoord i x i ≠ t i := by simp [← heq]
    have hd := hammingDist_flip_of_ne hi
    rw [flipCoord_flipCoord] at hd
    have hle := h.hamming_le
    rw [List.length_cons] at hl
    omega

/-- Agreement off a repair set. -/
def AgreesOutside (U : Finset (Fin n)) (z x : Assignment n) : Prop :=
  ∀ i ∉ U, z i = x i

/-- Definition 7.3. The ambient formula is Φ₊, and I₀ indexes the clauses of Φ₀.
The shortest-path property is required for every subformula, including the empty one. -/
structure IsRepair (F : Formula n m) (I₀ : Finset (Fin m)) (x : Assignment n)
    (W U : Finset (Fin n)) (t : Assignment n) : Prop where
  initial : Satisfies F I₀ x
  contains : W ⊆ U
  target : Satisfies F Finset.univ t
  agrees : AgreesOutside U t x
  paths : ∀ (J : Finset (Fin m)) (z : Assignment n), Satisfies F J z →
    AgreesOutside U z x →
      ∃ w, SatisfyingPath F J z t w ∧ w.length = hammingDist z t

/-- Definition 7.3 with a positive repair scale. The size inequality has been
multiplied by `8ρ` to keep the definition free of division. -/
def IsGoodRepair (F : Formula n m) (I₀ : Finset (Fin m)) (x : Assignment n)
    (W U : Finset (Fin n)) (t : Assignment n) (ρ : ℝ) : Prop :=
  IsRepair F I₀ x W U t ∧ 0 < ρ ∧ ρ < 1 ∧ 8 * ρ * U.card ≤ 4 * W.card + ρ ^ 3 * n

theorem IsGoodRepair.isRepair {ρ : ℝ} (h : IsGoodRepair F I₀ x W U t ρ) :
    IsRepair F I₀ x W U t := h.1

theorem isGoodRepair_of_size {ρ : ℝ} (h : IsRepair F I₀ x W U t) (hp : 0 < ρ) (hρ : ρ < 1)
    (hs : 8 * ρ * U.card ≤ 4 * W.card + ρ ^ 3 * n) : IsGoodRepair F I₀ x W U t ρ :=
  ⟨h, hp, hρ, hs⟩

theorem IsGoodRepair.size {ρ : ℝ} (h : IsGoodRepair F I₀ x W U t ρ) :
    8 * ρ * U.card ≤ 4 * W.card + ρ ^ 3 * n := h.2.2.2

theorem agreesOutside_iff : AgreesOutside U z x ↔ ∀ i ∉ U, z i = x i := Iff.rfl

theorem agreesOutside_univ (z x : Assignment n) : AgreesOutside Finset.univ z x := by
  simp [AgreesOutside]

/-- One clause scan marks the variable of each singleton true-literal set. -/
def forcedVariables (F : Formula n m) (I : Finset (Fin m)) (z : Assignment n) :
    Finset (Fin n) :=
  I.biUnion fun j ↦
    let s := sat (F j) z
    if s.card = 1 then s else ∅

/-- The unmarked disagreements are the candidates on line 4 of Algorithm 4. -/
def candidates (F : Formula n m) (I : Finset (Fin m)) (z t : Assignment n) :
    Finset (Fin n) :=
  delta z t \ forcedVariables F I z

theorem mem_forcedVariables {i : Fin n} :
    i ∈ forcedVariables F I z ↔ ∃ j ∈ I, Forces (F j) z i := by
  simp only [forcedVariables, Finset.mem_biUnion]
  constructor
  · rintro ⟨j, hj, hi⟩
    refine ⟨j, hj, ?_⟩
    split at hi
    · rename_i hs
      obtain ⟨v, hv⟩ := Finset.card_eq_one.mp hs
      rw [hv, Finset.mem_singleton] at hi
      exact hi.symm ▸ hv
    · exact (Finset.notMem_empty i hi).elim
  · rintro ⟨j, hj, hi⟩
    refine ⟨j, hj, ?_⟩
    change sat (F j) z = {i} at hi
    simp [hi]

/-- The candidates can be computed by scanning all forcing clauses, even on
a call whose input has yet to pass a satisfaction check. -/
theorem mem_candidates_raw {i : Fin n} :
    i ∈ candidates F I z t ↔ z i ≠ t i ∧ ¬∃ j ∈ I, Forces (F j) z i := by
  rw [candidates, Finset.mem_sdiff, mem_delta, mem_forcedVariables]

/-- The clause scan is equivalent to testing legality of each proposed flip. -/
theorem mem_candidates (hz : Satisfies F I z) {i : Fin n} :
    i ∈ candidates F I z t ↔ z i ≠ t i ∧ Satisfies F I (flipCoord i z) := by
  simp [candidates, mem_forcedVariables, satisfies_flip_iff hz]

/-- One branch of Algorithm 4. The fuel is the initial Hamming distance.
Returning `none` detects an invalid input without picking a default coordinate. -/
@[expose] def greedyRoute (F : Formula n m) (I : Finset (Fin m)) (t : Assignment n) :
    ℕ → Assignment n → Option (List (Fin n))
  | 0, z => if z = t then some [] else none
  | d + 1, z =>
    let A := candidates F I z t
    if h : A.Nonempty then
      let i := A.min' h
      (greedyRoute F I t d (flipCoord i z)).map (i :: ·)
    else none

/-- Algorithm 4 joins the route from `y` to `t` to the reversed route from `y'` to `t`. -/
@[expose] def findPath (F : Formula n m) (I : Finset (Fin m)) (y y' t : Assignment n) :
    Option (List (Fin n)) := do
  let a ← greedyRoute F I t (hammingDist y t) y
  let b ← greedyRoute F I t (hammingDist y' t) y'
  return a ++ b.reverse

theorem AgreesOutside.hamming_le (hz : AgreesOutside U z x) (ht : AgreesOutside U t x) :
    hammingDist z t ≤ U.card := by
  rw [← card_delta]
  refine Finset.card_le_card fun i hi ↦ ?_
  by_contra hu
  exact mem_delta.mp hi ((hz i hu).trans (ht i hu).symm)

private theorem greedyRoute_of_progress (ht : AgreesOutside U t x)
    (hp : ∀ a, Satisfies F I a → AgreesOutside U a x → a ≠ t →
      (candidates F I a t).Nonempty)
    (hz : Satisfies F I z) (hu : AgreesOutside U z x) {d : ℕ} (hd : hammingDist z t = d) :
    ∃ w, greedyRoute F I t d z = some w ∧ SatisfyingPath F I z t w ∧ w.length = d := by
  induction d generalizing z with
  | zero =>
    obtain rfl := hammingDist_eq_zero.mp hd
    exact ⟨[], by simp [greedyRoute], .nil hz, rfl⟩
  | succ d ih =>
    have hne : z ≠ t := hammingDist_pos.mp (hd ▸ Nat.succ_pos d)
    have hA := hp z hz hu hne
    let i := (candidates F I z t).min' hA
    have hi : i ∈ candidates F I z t := Finset.min'_mem _ _
    obtain ⟨hneq, hsat⟩ := (mem_candidates hz).mp hi
    have hnew : AgreesOutside U (flipCoord i z) x := by
      intro j hj
      have hji : j ≠ i := by
        rintro rfl
        exact hneq ((hu i hj).trans (ht i hj).symm)
      exact (flipCoord_of_ne z hji).trans (hu j hj)
    have hdist : hammingDist (flipCoord i z) t = d :=
      Nat.succ.inj ((hammingDist_flip_of_ne hneq).trans hd)
    obtain ⟨w, hw, hpath, hlen⟩ := ih hsat hnew hdist
    refine ⟨i :: w, ?_, .cons i hz hpath, by rw [List.length_cons, hlen]⟩
    simp only [greedyRoute, dite_eq_left hA]
    rw [hw]
    rfl

/-- The geodesic property of a repair guarantees progress from *any* intermediate
solution. This is why picking the least legal disagreement cannot get stuck. -/
theorem IsRepair.greedyRoute_correct (hr : IsRepair F I₀ x W U t)
    (hz : Satisfies F I z) (hu : AgreesOutside U z x) :
    ∃ w, greedyRoute F I t (hammingDist z t) z = some w ∧
      SatisfyingPath F I z t w ∧ w.length = hammingDist z t := by
  refine greedyRoute_of_progress hr.agrees ?_ hz hu rfl
  intro a ha hau hne
  obtain ⟨w, hw, hl⟩ := hr.paths I a ha hau
  obtain ⟨i, hi⟩ := hw.first_of_shortest hl hne
  exact ⟨i, (mem_candidates ha).mpr hi⟩

/-- Lemma 7.5. Algorithm 4 returns a satisfying path of exactly the sum of the
Hamming distances to the repair target, with at most twice the repair set size in flips. -/
theorem findPath_correct (hr : IsRepair F I₀ x W U t)
    (hy : Satisfies F I y) (hy' : Satisfies F I y')
    (hu : AgreesOutside U y x) (hu' : AgreesOutside U y' x) :
    ∃ w, findPath F I y y' t = some w ∧ SatisfyingPath F I y y' w ∧
      w.length = hammingDist y t + hammingDist y' t ∧ w.length ≤ 2 * U.card := by
  obtain ⟨a, ha, hpa, hla⟩ := hr.greedyRoute_correct hy hu
  obtain ⟨b, hb, hpb, hlb⟩ := hr.greedyRoute_correct hy' hu'
  refine ⟨a ++ b.reverse, by simp [findPath, ha, hb], hpa.append hpb.reverse, ?_, ?_⟩
  · rw [List.length_append, List.length_reverse, hla, hlb]
  · rw [List.length_append, List.length_reverse, hla, hlb, two_mul]
    exact Nat.add_le_add (hu.hamming_le hr.agrees) (hu'.hamming_le hr.agrees)

/-- A useful converse to progress from a repair. If every nonterminal solution of
every subformula admits a legal disagreement, the greedy routes witness the repair. -/
theorem isRepair_of_progress (hx : Satisfies F I₀ x) (hw : W ⊆ U)
    (ht : Satisfies F Finset.univ t) (hu : AgreesOutside U t x)
    (hp : ∀ J a, Satisfies F J a → AgreesOutside U a x → a ≠ t →
      ∃ i, a i ≠ t i ∧ Satisfies F J (flipCoord i a)) :
    IsRepair F I₀ x W U t := by
  refine ⟨hx, hw, ht, hu, fun J z hz hzu ↦ ?_⟩
  have hprog : ∀ a, Satisfies F J a → AgreesOutside U a x → a ≠ t →
      (candidates F J a t).Nonempty := by
    intro a ha hau hne
    obtain ⟨i, hi⟩ := hp J a ha hau hne
    exact ⟨i, (mem_candidates ha).mpr hi⟩
  obtain ⟨w, _, hpath, hlen⟩ := greedyRoute_of_progress hu hprog hz hzu rfl
  exact ⟨w, hpath, hlen⟩

/-- The deterministic implication in §7.5. With the disagreement set as the initial
repair set, a good repair joins nearby solutions within the claimed linear budget. -/
theorem findPath_of_goodRepair {ρ : ℝ}
    (hr : IsGoodRepair F I₀ x (delta x y) U t ρ)
    (hx : Satisfies F I x) (hy : Satisfies F I y)
    (hnear : 2 * (hammingDist x y : ℝ) ≤ ρ ^ 2 * n) :
    ∃ w, findPath F I x y t = some w ∧ SatisfyingPath F I x y w ∧
      (w.length : ℝ) ≤ ρ * n := by
  obtain ⟨hr, hρ, hρ', hu⟩ := hr
  have hyu : AgreesOutside U y x := by
    intro i hi
    exact Eq.symm (of_not_not fun h ↦ hi (hr.contains (mem_delta.mpr h)))
  obtain ⟨w, hw, hpath, _, hwU⟩ := findPath_correct hr hx hy (fun _ _ ↦ rfl) hyu
  refine ⟨w, hw, hpath, ?_⟩
  rw [card_delta] at hu
  have hle : (w.length : ℝ) ≤ 2 * U.card := by exact_mod_cast hwU
  have hp : 0 ≤ ρ ^ 2 * n := by positivity
  apply hle.trans
  apply le_of_mul_le_mul_left _ (show 0 < 4 * ρ by positivity)
  nlinarith [mul_le_mul_of_nonneg_right hρ'.le hp]

/-- Non-vacuity for both branches of Algorithm 4. For the positive binary clause
`x₀ ∨ x₁`, the two one-hot assignments are connected via the all-true target.
Each of the two moves is necessary. The clause rules out the all-false assignment. -/
theorem findPath_witness :
    ∃ (F : Formula 2 1) (x y t : Assignment 2),
      (∀ j, (F j).vars.card = 2) ∧ ¬ Satisfies F Finset.univ (fun _ ↦ false) ∧
      IsGoodRepair F Finset.univ x (delta x y) Finset.univ t (1 / 2) ∧
      Satisfies F Finset.univ y ∧ hammingDist x t = 1 ∧ hammingDist y t = 1 ∧
      hammingDist x y = 2 ∧ findPath F Finset.univ x y t = some [1, 0] := by
  let F : Formula 2 1 := fun _ ↦ ⟨Finset.univ, fun _ ↦ true⟩
  let x : Assignment 2 := fun i ↦ decide (i = 0)
  let y : Assignment 2 := fun i ↦ decide (i = 1)
  let t : Assignment 2 := fun _ ↦ true
  have hr : IsRepair F Finset.univ x (delta x y) Finset.univ t := by
    refine isRepair_of_progress (by decide +revert) (Finset.subset_univ _)
      (by decide +revert) (by simp [AgreesOutside]) ?_
    intro J a ha _ hne
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hne
    refine ⟨i, hi, (satisfies_flip_iff ha i).mpr ?_⟩
    intro j _ hf
    have hi' : i ∈ sat (F j) a := hf.symm ▸ Finset.mem_singleton_self i
    exact hi (mem_sat.mp hi').2
  refine ⟨F, x, y, t, ?_, ?_, ⟨hr, by norm_num, by norm_num, ?_⟩, ?_, ?_, ?_, ?_, ?_⟩
  all_goals clear hr
  · intro j
    simp [F]
  · decide +revert
  · have hd : (delta x y).card = 2 := by decide +revert
    norm_num [hd]
  all_goals decide +revert

/-! ## Scan counts in Lemma 7.5

We count visits to variables, clauses and literals in the scan implementation in §7.4.
The clause pass in `forcedVariables` visits each clause and all its literals. Two variable
passes suffice to initialize marks and find the least unmarked disagreement. The model
charges a full pass even if a search stops early. It does not count implementation-specific
operations on Lean's representation of finite sets.
-/

/-- Number of entries scanned in one iteration, before writing the next path vertex. -/
@[expose] def stepScans (F : Formula n m) (I : Finset (Fin m)) : ℕ :=
  2 * n + ∑ j ∈ I, (1 + (F j).vars.card)

/-- Execution of a single branch with its scan count. The last equality test scans
the variables once more. Each recursive step uses the actual least legal coordinate. -/
inductive BranchScans (F : Formula n m) (I : Finset (Fin m)) (t : Assignment n) :
    Assignment n → List (Fin n) → ℕ → Prop
  | done : BranchScans F I t t [] n
  | step {z : Assignment n} {w : List (Fin n)} {c : ℕ}
      (h : (candidates F I z t).Nonempty)
      (tail : BranchScans F I t (flipCoord ((candidates F I z t).min' h) z) w c) :
      BranchScans F I t z ((candidates F I z t).min' h :: w) (c + stepScans F I)

/-- Every successful branch admits the indicated scan execution. -/
theorem branchScans_of_success {d : ℕ} (h : greedyRoute F I t d z = some moves) :
    BranchScans F I t z moves (n + d * stepScans F I) ∧ moves.length = d := by
  induction d generalizing z moves with
  | zero =>
    simp only [greedyRoute] at h
    split at h
    · rename_i heq
      subst z
      cases h
      rw [Nat.zero_mul, Nat.add_zero]
      exact ⟨.done, rfl⟩
    · contradiction
  | succ d ih =>
    simp only [greedyRoute] at h
    split at h
    · rename_i hA
      obtain ⟨w, hw, rfl⟩ := Option.map_eq_some_iff.mp h
      rw [Nat.succ_mul, ← Nat.add_assoc]
      obtain ⟨hscan, hlen⟩ := ih hw
      exact ⟨.step hA hscan, by rw [List.length_cons, hlen]⟩
    · contradiction

/-- Lemma 7.5 in the scan model. In addition to the two branches, charge both initial
Hamming distances, the move list and all `w.length + 1` assignments of the output. -/
theorem findPath_scan_bound {k : ℕ} (hk : ∀ j ∈ I, (F j).vars.card ≤ k)
    (hw : findPath F I y y' t = some moves) :
    ∃ a b ca cb, moves = a ++ b.reverse ∧ BranchScans F I t y a ca ∧
      BranchScans F I t y' b cb ∧
      ca + cb + 2 * n + moves.length + (moves.length + 1) * n ≤
        (13 + 2 * k) * n * (n + I.card) := by
  cases ha : greedyRoute F I t (hammingDist y t) y with
  | none => simp [findPath, ha] at hw
  | some a =>
    cases hb : greedyRoute F I t (hammingDist y' t) y' with
    | none => simp [findPath, ha, hb] at hw
    | some b =>
      have heq : moves = a ++ b.reverse := by simpa [findPath, ha, hb] using hw.symm
      subst moves
      obtain ⟨hsa, hla⟩ := branchScans_of_success ha
      obtain ⟨hsb, hlb⟩ := branchScans_of_success hb
      refine ⟨a, b, _, _, rfl, hsa, hsb, ?_⟩
      rw [List.length_append, List.length_reverse, hla, hlb]
      have h1 : hammingDist y t ≤ n := by
        simpa using hammingDist_le_card_fintype (x := y) (y := t)
      have h2 : hammingDist y' t ≤ n := by
        simpa using hammingDist_le_card_fintype (x := y') (y := t)
      have hs : stepScans F I ≤ 2 * n + I.card * (1 + k) := by
        unfold stepScans
        apply Nat.add_le_add_left
        calc
          _ ≤ ∑ _j ∈ I, (1 + k) := Finset.sum_le_sum fun j hj ↦ Nat.add_le_add_left (hk j hj) _
          _ = _ := by simp
      apply le_trans (b := n + n * (2 * n + I.card * (1 + k)) +
        (n + n * (2 * n + I.card * (1 + k))) + 2 * n + (n + n) + (n + n + 1) * n)
      · gcongr
      · nlinarith [Nat.le_mul_self n]

end

end Papers.arxiv_2611_05981
