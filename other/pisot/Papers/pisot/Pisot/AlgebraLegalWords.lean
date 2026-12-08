/- Released under Apache 2.0 license as described in the file LICENSE. -/
module

public import Papers.pisot.Pisot.NativeIterates
public import Papers.pisot.Pisot.Target
public import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Tactic

public section

/-! Proper prefixes are lifted through one substitution by locating the
parent of the first letter after the cut. Extending a block at the right
ensures both cuts have such a letter, even at a superword boundary. -/

namespace Papers.pisot.Pisot.Native

variable {alphabetCard : ℕ} [AlphabetSize alphabetCard]

open scoped BigOperators

/-- The finite collection of populations of strict prefixes of first-level
substitution words. A whole substitution word is excluded. -/
noncomputable def properPrefixDigits (σ : Substitution) : Finset Population :=
  Finset.univ.biUnion (fun a : Letter ↦ (Finset.range (σ a).length).image
    (fun j ↦ population ((σ a).take j)))

theorem mem_properPrefixDigits (σ : Substitution) (a : Letter)
    (p : Word) (c : Letter) (q : Word) (he : σ a = p ++ c :: q) :
    population p ∈ properPrefixDigits σ := by
  classical
  apply Finset.mem_biUnion.mpr
  refine ⟨a, Finset.mem_univ _, Finset.mem_image.mpr ⟨p.length, ?_, ?_⟩⟩
  · simp [he]
  · rw [he, List.take_left]

theorem remove_last_prefix_digit (σ : Substitution) (w p : Word) (b : Letter) (q : Word)
    (hw : substitute σ w = p ++ b :: q) :
    ∃ (parent : Word) (a : Letter) (tail : Word) (d : Population),
      w = parent ++ a :: tail ∧ d ∈ properPrefixDigits σ ∧
        population p = pushPopulation σ (population parent) + d := by
  induction w generalizing p with
  | nil => simp [substitute] at hw
  | cons a w ih =>
    change σ a ++ substitute σ w = p ++ b :: q at hw
    have after (r : Word) (hp : p = σ a ++ r) (hr : substitute σ w = r ++ b :: q) :
        ∃ (parent : Word) (c : Letter) (tail : Word) (d : Population),
          a :: w = parent ++ c :: tail ∧ d ∈ properPrefixDigits σ ∧
            population p = pushPopulation σ (population parent) + d := by
      obtain ⟨parent, c, tail, d, hpar, hd, hpop⟩ := ih r hr
      refine ⟨a :: parent, c, tail, d, by simp [hpar], hd, ?_⟩
      simp [hp, population, population_append, hpop, add_assoc]
    rcases List.append_eq_append_iff.mp hw with ⟨r, hp, hr⟩ | ⟨r, hp, hr⟩
    · exact after r hp hr
    · cases r with
      | nil =>
        exact after [] (by simpa using hp.symm) (by simpa using hr.symm)
      | cons c r =>
        exact ⟨[], a, w, population p, rfl, mem_properPrefixDigits σ a p c r hp,
          by simp [population]⟩

/-- Every prefix ending immediately before a specified letter in a level-n
supertile is the sum of n substituted first-level proper prefix populations. -/
theorem superword_proper_prefix_expansion (σ : Substitution) (n : ℕ)
    (a : Letter) (p : Word) (b : Letter) (q : Word)
    (hw : iterWord σ n [a] = p ++ b :: q) :
    ∃ d : Fin n → Population, (∀ j, d j ∈ properPrefixDigits σ) ∧
      population p = ∑ j : Fin n, (pushPopulation σ)^[j.val] (d j) := by
  induction n generalizing p b q with
  | zero =>
    have hlen := congrArg List.length hw
    simp [iterWord] at hlen
    have hp : p = [] := List.length_eq_zero_iff.mp (by omega)
    refine ⟨Fin.elim0, (fun j ↦ Fin.elim0 j), ?_⟩
    simp [hp, population]
  | succ n ih =>
    obtain ⟨parent, c, tail, d, hpar, hd, he⟩ :=
      remove_last_prefix_digit σ (iterWord σ n [a]) p b q hw
    obtain ⟨v, hv, hs⟩ := ih parent c tail hpar
    refine ⟨Fin.cons d v, (fun j ↦ Fin.cases hd hv j), ?_⟩
    rw [he, hs, map_sum, Fin.sum_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ, Fin.val_zero, Fin.val_succ,
      Function.iterate_zero_apply, Function.iterate_succ_apply']
    abel

/-- When a word has a legal right extension, its two endpoints correspond to
proper prefixes in one and the same supertile. -/
theorem right_extended_legal_population (σ : Substitution) (w : Word) (x : Letter)
    (hw : LegalWord σ (w ++ [x])) :
    ∃ (n : ℕ) (d e : Fin n → Population),
      (∀ j, d j ∈ properPrefixDigits σ) ∧ (∀ j, e j ∈ properPrefixDigits σ) ∧
        population w = (∑ j : Fin n, (pushPopulation σ)^[j.val] (d j)) -
          ∑ j : Fin n, (pushPopulation σ)^[j.val] (e j) := by
  obtain ⟨n, a, p, q, hsuper⟩ := hw
  have hr : iterWord σ n [a] = (p ++ w) ++ x :: q := by
    simpa [List.append_assoc] using hsuper
  have hl : ∃ (b : Letter) (rest : Word), iterWord σ n [a] = p ++ b :: rest := by
    cases w with
    | nil => exact ⟨x, q, by simpa using hr⟩
    | cons b tail => exact ⟨b, tail ++ x :: q, by simpa [List.append_assoc] using hr⟩
  obtain ⟨b, rest, hl⟩ := hl
  obtain ⟨d, hd, hds⟩ := superword_proper_prefix_expansion σ n a (p ++ w) x q hr
  obtain ⟨e, he, hes⟩ := superword_proper_prefix_expansion σ n a p b rest hl
  refine ⟨n, d, e, hd, he, ?_⟩
  rw [← hds, ← hes, population_append]
  abel

theorem legal_block_population_expansion (σ : Substitution) (x : Subshift σ) (i : ℤ) (l : ℕ) :
    ∃ (n : ℕ) (d e : Fin n → Population),
      (∀ j, d j ∈ properPrefixDigits σ) ∧ (∀ j, e j ∈ properPrefixDigits σ) ∧
        population (block x.val i l) = (∑ j : Fin n, (pushPopulation σ)^[j.val] (d j)) -
          ∑ j : Fin n, (pushPopulation σ)^[j.val] (e j) := by
  apply right_extended_legal_population σ _ (x.val (i + (l : ℤ)))
  simpa [block, List.range_succ] using x.property i (l + 1)

/-- A summable estimate for the stable row on the explicit finite digit set
uniformly bounds discrepancies of all legal bi-infinite blocks. -/
theorem legal_block_discrepancy_of_summable (σ : Substitution) (u : Population →+ ℝ)
    (bound : ℕ → ℝ) (hpos : ∀ j, 0 ≤ bound j) (hsum : Summable bound)
    (hb : ∀ j d, d ∈ properPrefixDigits σ → |u ((pushPopulation σ)^[j] d)| ≤ bound j)
    (x : Subshift σ) (i : ℤ) (l : ℕ) :
    |u (population (block x.val i l))| ≤ 2 * ∑' j, bound j := by
  obtain ⟨n, d, e, hd, he, hp⟩ := legal_block_population_expansion σ x i l
  have hs (v : Fin n → Population) (hv : ∀ j, v j ∈ properPrefixDigits σ) :
      |∑ j : Fin n, u ((pushPopulation σ)^[j.val] (v j))| ≤ ∑' j, bound j := by
    calc
      _ ≤ ∑ j : Fin n, |u ((pushPopulation σ)^[j.val] (v j))| :=
        Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ j : Fin n, bound j.val := Finset.sum_le_sum (fun j _ ↦ hb j.val (v j) (hv j))
      _ = ∑ j ∈ Finset.range n, bound j := Fin.sum_univ_eq_sum_range bound n
      _ ≤ ∑' j, bound j := hsum.sum_le_tsum _ (fun j _ ↦ hpos j)
  rw [hp, map_sub, map_sum, map_sum]
  exact (abs_sub _ _).trans (by linarith [hs d hd, hs e he])

end Papers.pisot.Pisot.Native
