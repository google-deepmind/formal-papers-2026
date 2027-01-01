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

public import Papers.arxiv_2611_05981.BallSensitivity
public import Papers.arxiv_2611_05981.Repair
public import Papers.arxiv_2611_05981.StarCore
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Combinatorics.Hall.Finite
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Hall's condition for pair matching

The Hall step in the proof of Lemma 7.12 treats each indexed occurrence as two left
vertices of the bipartite graph. Local sparsity bounds the number of occurrences
supported on any small nonempty set of variables, including repeated clauses.
-/

namespace Papers.arxiv_2611_05981

public section

open Finset

variable {n m k D : ℕ} {F : Formula n m} {J : Finset (Fin m)} {ρ η : ℝ}

/-- Definition 7.2(ii) with the denominator `k` cleared. The test uses the full indexed
family of clauses contained in each nonempty small variable set. -/
@[expose] def LocalSparsity (F : Formula n m) (k : ℕ) (ρ : ℝ) : Prop :=
  ∀ A : Finset (Fin n), A.Nonempty → (A.card : ℝ) ≤ ρ * n →
    k * (retained F A).card < 2 * A.card

open scoped Classical in
/-- Definition 7.2(i) with the cutoff `D` and allowed fraction `η` explicit. -/
@[expose] def LocalTreeStructure (F : Formula n m) (k D : ℕ) (η : ℝ) : Prop :=
  (1 - η) * n ≤ ((univ.filter (LocallyTreeStructured F univ (2 * k + 4) D)).card : ℝ)

/-- Definition 7.2. Both thresholds and the degree cutoff are parameters. -/
@[expose] def FormulaRegular (F : Formula n m) (k D : ℕ) (ρ η : ℝ) : Prop :=
  LocalTreeStructure F k D η ∧ LocalSparsity F k ρ

/-- Definition 7.2 at the paper's prescribed `ρ` and `η`. The degree cutoff `D` remains
a parameter. Width zero is excluded before taking logarithms or dividing. -/
def RegularAtWidth (F : Formula n m) (k D : ℕ) : Prop :=
  if k = 0 then False else
    FormulaRegular F k D ((k : ℝ) ^ (100 * ⌈Real.log k ^ 6⌉₊))⁻¹
      (Real.log k ^ 10 / (64 * k))

/-- The choice of two different variable representatives per selected clause amounts
to a single injective choice function on two copies of each clause. -/
private def pairMatchingOfCopies (f : ↥J × Bool → Fin n) (hi : Function.Injective f)
    (hf : ∀ a, f a ∈ (F a.1.val).vars) : PairMatching F J where
  pairs j := if hj : j ∈ J then univ.image (fun b => f (⟨j, hj⟩, b)) else ∅
  within := by
    intro j hj v hv
    rw [dite_eq_left hj] at hv
    obtain ⟨b, _, rfl⟩ := mem_image.mp hv
    exact hf (⟨j, hj⟩, b)
  size := by
    intro j hj
    rw [dite_eq_left hj, card_image_of_injective]
    · simp
    · exact fun _ _ he => congrArg Prod.snd (hi he)
  unique := by
    intro i hi' j hj v hvi hvj
    rw [dite_eq_left hi'] at hvi
    rw [dite_eq_left hj] at hvj
    obtain ⟨a, _, ha⟩ := mem_image.mp hvi
    obtain ⟨b, _, hb⟩ := mem_image.mp hvj
    exact congrArg (fun c : ↥J × Bool => c.1.val) (hi (ha.trans hb.symm))

private theorem copies_le_twice (s : Finset (↥J × Bool)) (A : Finset (Fin m))
    (ha : ∀ a ∈ s, a.1.val ∈ A) : s.card ≤ 2 * A.card := by
  let f := fun a : ↥J × Bool => (a.1.val, a.2)
  have hi : Function.Injective f := by
    intro a b he
    exact Prod.ext (Subtype.ext (congrArg Prod.fst he))
      (congrArg (fun e : Fin m × Bool => e.2) he)
  have hsub : s.image f ⊆ A ×ˢ (univ : Finset Bool) := by
    intro b hb
    obtain ⟨a, hs, rfl⟩ := mem_image.mp hb
    exact mem_product.mpr ⟨ha a hs, mem_univ _⟩
  simpa only [card_image_of_injective _ hi, card_product, card_univ, Fintype.card_bool,
    Nat.mul_comm A.card] using card_le_card hsub

/-- Hall's inequality for an arbitrary subset of the copies, allowing either or both
copies of each occurrence. The empty family does not require a sparsity test. -/
theorem LocalSparsity.hall (h : LocalSparsity F k ρ) (hk : 4 ≤ k)
    (hw : ∀ j ∈ J, (F j).vars.Nonempty) (hJ : 2 * (J.card : ℝ) ≤ ρ * n)
    (s : Finset (↥J × Bool)) :
    s.card ≤ (s.biUnion fun a => (F a.1.val).vars).card := by
  let A := s.biUnion fun a => (F a.1.val).vars
  by_contra! hlt
  have hs := copies_le_twice s J fun a _ => a.1.property
  have hs' : s.card ≤ 2 * (retained F A).card := by
    apply copies_le_twice
    intro a ha
    exact mem_retained.mpr fun v hv => mem_biUnion.mpr ⟨a, ha, hv⟩
  have hn : A.Nonempty := by
    obtain ⟨a, ha⟩ := card_pos.mp ((Nat.zero_le _).trans_lt hlt)
    obtain ⟨v, hv⟩ := hw a.1.val a.1.property
    exact ⟨v, mem_biUnion.mpr ⟨a, ha, hv⟩⟩
  have hsmall : (A.card : ℝ) ≤ ρ * n := by
    apply le_trans _ hJ
    exact_mod_cast (hlt.le.trans hs)
  have hls := h A hn hsmall
  have h4 := (Nat.mul_le_mul_right (retained F A).card hk).trans_lt hls
  change A.card < s.card at hlt
  omega

/-- The Hall step of Lemma 7.12. In particular, one may take `J` here to be the old
clause set with the selected occurrence inserted. This gives existence of the enlarged
matching, independently of the order of the augmenting paths. -/
theorem LocalSparsity.pair_matching (h : LocalSparsity F k ρ) (hk : 4 ≤ k)
    (hw : ∀ j ∈ J, (F j).vars.Nonempty) (hJ : 2 * (J.card : ℝ) ≤ ρ * n) :
    Nonempty (PairMatching F J) := by
  obtain ⟨f, hi, hf⟩ := (all_card_le_biUnion_card_iff_existsInjective'
    (fun a : ↥J × Bool => (F a.1.val).vars)).mp (h.hall hk hw hJ)
  exact ⟨pairMatchingOfCopies f hi hf⟩

theorem FormulaRegular.pair_matching (h : FormulaRegular F k D ρ η) (hk : 4 ≤ k)
    (hw : ∀ j, (F j).vars.card = k) (hJ : 2 * (J.card : ℝ) < ρ * n) :
    Nonempty (PairMatching F J) := by
  apply h.2.pair_matching hk _ hJ.le
  intro j _
  rw [← card_pos, hw]
  omega

/-- The Hall argument applies directly to the enlarged family in Algorithm 3. -/
theorem RegularAtWidth.match_insert (h : RegularAtWidth F k D) (hk : 4 ≤ k)
    (hw : ∀ j, (F j).vars.card = k) (c : Fin m)
    (hJ : 2 * ((insert c J).card : ℝ) < ((k : ℝ) ^ (100 * ⌈Real.log k ^ 6⌉₊))⁻¹ * n) :
    Nonempty (PairMatching F (insert c J)) := by
  rw [RegularAtWidth, ite_eq_right (show k ≠ 0 by omega)] at h
  exact h.pair_matching hk hw hJ

/-- Two overlapping width-four clauses have disjoint representatives. Here `ρ n`
is strictly between four and five. Each set tested by sparsity contains at most one
clause and the bound is nonvacuous on each of the two scopes. -/
theorem localSparsity_example :
    ∃ G : Formula 6 2, (∀ j, (G j).vars.card = 4) ∧ LocalSparsity G 4 (3 / 4) ∧
      2 * ((univ : Finset (Fin 2)).card : ℝ) < 3 / 4 * 6 ∧ Nonempty (PairMatching G univ) := by
  let G : Formula 6 2 := fun j =>
    ⟨if j = 0 then {0, 1, 2, 3} else {2, 3, 4, 5}, fun _ => true⟩
  have hw : ∀ j, (G j).vars.card = 4 := by decide
  have hi : ∀ i j, (G i).vars = (G j).vars → i = j := by decide
  have h : LocalSparsity G 4 (3 / 4) := by
    intro A ha hA
    have hb : A.card ≤ 4 := by
      by_contra! hn
      have hn' : (5 : ℝ) ≤ A.card := by exact_mod_cast (show 5 ≤ A.card by omega)
      norm_num at hA
      linarith
    have he (j) (hj : j ∈ retained G A) : (G j).vars = A :=
      eq_of_subset_of_card_le (mem_retained.mp hj) (by rw [hw]; exact hb)
    have hs : (retained G A).card ≤ 1 :=
      card_le_one.mpr fun i hi' j hj => hi i j ((he i hi').trans (he j hj).symm)
    by_cases hp : (retained G A).Nonempty
    · obtain ⟨j, hj⟩ := hp
      have h4 := hw j
      rw [he j hj] at h4
      omega
    · have h0 := card_pos.mpr ha
      rw [← card_pos] at hp
      omega
  refine ⟨G, hw, h, by norm_num, h.pair_matching le_rfl ?_ (by norm_num)⟩
  exact fun j _ => card_pos.mp (by rw [hw]; decide)

end

end Papers.arxiv_2611_05981
