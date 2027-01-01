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
import Mathlib.Data.Finset.Max

/-!
# Terminal assignments in the repair algorithm

The singleton allocations of Algorithm 3 come from trees, with priorities given
by reverse insertion order and then decreasing depth. The other allocations are
pairs. A finite injection argument handles both kinds of allocation at once.
-/

namespace Papers.arxiv_2611_05981

public section

open Finset BooleanFunction

variable {n m : ℕ} {F : Formula n m} {x y z : Assignment n}
  {U W : Finset (Fin n)} {I J : Finset (Fin m)}

/-- Definition 7.10. Occurrences in `J` have disjoint pairs of representatives.
Values of `pairs` off `J` are irrelevant. -/
structure PairMatching (F : Formula n m) (J : Finset (Fin m)) where
  /-- The two representatives of each matched clause. -/
  pairs : Fin m → Finset (Fin n)
  /-- Each representative belongs to the clause. -/
  within : ∀ j ∈ J, pairs j ⊆ (F j).vars
  /-- Every matched clause has two distinct representatives. -/
  size : ∀ j ∈ J, (pairs j).card = 2
  /-- No variable represents distinct matched clauses. -/
  unique : ∀ i ∈ J, ∀ j ∈ J, ∀ v ∈ pairs i, v ∈ pairs j → i = j

/-- Matched variables `V(M)`. -/
@[expose] def PairMatching.variables (M : PairMatching F J) : Finset (Fin n) := J.biUnion M.pairs

/-- Terminal data for Lemma 7.4. Singletons must precede the tree variables
that originally satisfied their clause. -/
structure RepairAllocation (F : Formula n m) (x y : Assignment n) (U : Finset (Fin n)) where
  /-- Variables of the surviving trees. -/
  trees : Finset (Fin n)
  /-- Order of the tree flips. Smaller ranks are earlier. -/
  rank : Fin n → ℕ
  /-- Private representatives of a clause, denoted by `U_C`. -/
  reps : Fin m → Finset (Fin n)
  /-- The target is unchanged outside the repair set. -/
  agrees : AgreesOutside U y x
  /-- Every retained tree variable is flipped at the target. -/
  flipped : ∀ v ∈ trees, x v ≠ y v
  /-- Every clause whose initial true literals lie in `U` receives representatives. -/
  covered : ∀ j, sat (F j) x ⊆ U → (reps j).Nonempty
  /-- Representatives satisfy their clause at the target. -/
  trueAtTarget : ∀ j, reps j ⊆ sat (F j) y
  /-- Each variable serves at most one clause. -/
  unique : ∀ i j v, v ∈ reps i → v ∈ reps j → i = j
  /-- Singletons arise from a tree root or a child. -/
  singleton : ∀ j w, reps j = {w} →
    w ∈ trees ∧ ∀ v ∈ sat (F j) x, v ∈ trees → rank w < rank v

namespace RepairAllocation

variable (A : RepairAllocation F x y U)

include A in
theorem satisfies : Satisfies F univ y := by
  intro j _
  by_cases h : sat (F j) x ⊆ U
  · exact (A.covered j h).mono (A.trueAtTarget j)
  · obtain ⟨v, hv, hn⟩ := not_subset.mp h
    obtain ⟨hc, ht⟩ := mem_sat.mp hv
    exact ⟨v, mem_sat.mpr ⟨hc, (agreesOutside_iff.mp A.agrees v hn).trans ht⟩⟩

/-- Every representative of a blocking clause still disagrees with the target. -/
theorem blocked (hz : AgreesOutside U z x) {v : Fin n} (hv : v ∈ delta z y)
    {j : Fin m} (hf : Forces (F j) z v) :
    (A.reps j).Nonempty ∧ A.reps j ⊆ delta z y := by
  have he : sat (F j) z = {v} := hf
  have hdiff := mem_delta.mp hv
  constructor
  · apply A.covered
    intro w hw
    by_contra hn
    obtain ⟨hc, ht⟩ := mem_sat.mp hw
    have hwz : w ∈ sat (F j) z :=
      mem_sat.mpr ⟨hc, (agreesOutside_iff.mp hz w hn).trans ht⟩
    rw [he, mem_singleton] at hwz
    subst w
    exact hdiff ((agreesOutside_iff.mp hz v hn).trans (agreesOutside_iff.mp A.agrees v hn).symm)
  · intro w hw
    apply mem_delta.mpr
    intro h
    obtain ⟨hc, ht⟩ := mem_sat.mp (A.trueAtTarget j hw)
    have hwz : w ∈ sat (F j) z := mem_sat.mpr ⟨hc, h.trans ht⟩
    rw [he, mem_singleton] at hwz
    exact hdiff (hwz ▸ h)

include A in
/-- If every disagreement were forced, choosing one representative per
blocking clause would inject the disagreements into themselves. Surjectivity
would make every blocking allocation a singleton, contradicting minimal rank. -/
theorem progress (hz : Satisfies F J z) (hu : AgreesOutside U z x) (hne : z ≠ y) :
    ∃ i, z i ≠ y i ∧ Satisfies F J (flipCoord i z) := by
  by_contra! hn
  let D := delta z y
  have hblocked (v : ↥D) : ∃ j, Forces (F j) z v.val := by
    by_contra! h
    exact hn _ (mem_delta.mp v.property) ((satisfies_flip_iff hz _).mpr (fun j _ => h j))
  choose c hc using hblocked
  have hinj : Function.Injective c := by
    intro v w he
    have h1 : sat (F (c v)) z = {v.val} := hc v
    have h2 : sat (F (c w)) z = {w.val} := hc w
    rw [he] at h1
    exact Subtype.ext (singleton_inj.mp (h1.symm.trans h2))
  have hex (v : ↥D) : ∃ w : ↥D, w.val ∈ A.reps (c v) := by
    obtain ⟨⟨w, hw⟩, hs⟩ := A.blocked hu v.property (hc v)
    exact ⟨⟨w, hs hw⟩, hw⟩
  choose f hf using hex
  have hsurj : Function.Surjective f := by
    apply Finite.surjective_of_injective
    intro v w he
    exact hinj (A.unique _ _ _ (hf v) (by rw [he]; exact hf w))
  have hsingle (v : ↥D) : A.reps (c v) = {(f v).val} := by
    apply Subset.antisymm _ (singleton_subset_iff.mpr (hf v))
    intro i hi
    have hm : i ∈ D := (A.blocked hu v.property (hc v)).2 hi
    obtain ⟨w, hw⟩ := hsurj ⟨i, hm⟩
    have he : w = v := hinj (A.unique _ _ i (by simpa [hw] using hf w) hi)
    rw [he] at hw
    exact mem_singleton.mpr (congrArg Subtype.val hw).symm
  have ht (v : ↥D) : v.val ∈ A.trees := by
    obtain ⟨w, rfl⟩ := hsurj v
    exact (A.singleton _ _ (hsingle w)).1
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hne
  obtain ⟨v, hv, hmin⟩ := D.exists_min_image A.rank ⟨i, mem_delta.mpr hi⟩
  let a : ↥D := ⟨v, hv⟩
  have hxv : x v = z v := by
    have h1 : x v ≠ y v := A.flipped v (ht a)
    have h2 : z v ≠ y v := mem_delta.mp hv
    revert h1 h2
    cases x v <;> cases z v <;> cases y v <;> decide
  have htrue : v ∈ sat (F (c a)) z := (hc a).symm ▸ mem_singleton_self _
  obtain ⟨hm, he⟩ := mem_sat.mp htrue
  have hx : v ∈ sat (F (c a)) x := mem_sat.mpr ⟨hm, hxv.trans he⟩
  exact (A.singleton _ _ (hsingle a)).2 v hx (ht a) |>.not_ge (hmin _ (f a).property)

include A in
/-- The terminal allocation supplies the full path property for every subformula. -/
theorem isRepair (hx : Satisfies F I x) (hw : W ⊆ U) : IsRepair F I x W U y :=
  isRepair_of_progress hx hw A.satisfies A.agrees fun _ _ => A.progress

end RepairAllocation

/-- A terminal matching needs no tree order when it covers every endangered
clause. The argument still allows clauses outside the matching. -/
def PairMatching.allocation (M : PairMatching F J) (ha : AgreesOutside U y x)
    (hJ : ∀ j, sat (F j) x ⊆ U → j ∈ J)
    (ht : ∀ j ∈ J, M.pairs j ⊆ sat (F j) y) : RepairAllocation F x y U where
  trees := ∅
  rank := fun _ => 0
  reps := fun j => if j ∈ J then M.pairs j else ∅
  agrees := ha
  flipped := by simp
  covered := by
    intro j hj
    have h := hJ j hj
    rw [ite_eq_left h, ← card_pos, M.size j h]
    decide
  trueAtTarget := by
    intro j
    split
    next h => exact ht j h
    next => exact empty_subset _
  unique := by
    intro i j v hi hj
    split at hi
    next hi' =>
      split at hj
      next hj' => exact M.unique i hi' j hj' v hi hj
      next => simp at hj
    next => simp at hi
  singleton := by
    intro j w he
    split at he
    next hj =>
      have hs := M.size j hj
      rw [he, card_singleton] at hs
      contradiction
    next => simp at he

/-- A nonempty matching which changes the initial assignment, and a nonconstant
geodesic from a different solution of the full formula. -/
theorem matching_repair_witness :
    ∃ (F : Formula 2 1) (x y : Assignment 2) (M : PairMatching F univ),
      M.variables = univ ∧ x ≠ y ∧ IsRepair F univ x ∅ univ y ∧
      ∃ w, SatisfyingPath F univ x y w ∧ w.length = 1 := by
  let G : Formula 2 1 := fun _ => ⟨univ, fun _ => true⟩
  let a : Assignment 2 := fun i => decide (i = 0)
  let b : Assignment 2 := fun _ => true
  let M : PairMatching G univ :=
    { pairs := fun _ => univ
      within := fun _ _ => Subset.refl _
      size := fun _ _ => card_fin _
      unique := fun _ _ _ _ _ _ _ => Subsingleton.elim _ _ }
  have h : ∀ j ∈ univ, M.pairs j ⊆ sat (G j) b := by decide
  have hx : Satisfies G univ a := by decide
  have hr := (M.allocation (agreesOutside_univ b a) (fun j _ => mem_univ j) h).isRepair
    hx (empty_subset _)
  obtain ⟨w, hw, he⟩ := hr.paths univ a hx (agreesOutside_univ a a)
  exact ⟨G, a, b, M, by decide, by decide, hr, w, hw, he.trans (by decide)⟩

end

end Papers.arxiv_2611_05981
