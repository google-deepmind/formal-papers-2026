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

public import Papers.arxiv_2611_05981.Rigidity
public import Papers.arxiv_2611_05981.Localization
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Finite examples for the geometric arguments

A directed cycle of implications has exactly two solutions and a genuine gap in
flippable-set sizes. A single clause instead allows a nonconstant walk in the
sublevel graph with a nonempty forced disagreement.
-/

namespace Papers.arxiv_2611_05981

public section

open Finset AuxiliaryCore

/-- Three cyclic implications. The solutions are the constant assignments. -/
def implicationCycle : Formula 3 3 :=
  fun i => ⟨{i, i + 1}, fun v => decide (v = i)⟩

theorem cycle_satisfies (x : Assignment 3) :
    Satisfies implicationCycle univ x ↔ x = (fun _ => true) ∨ x = (fun _ => false) := by
  have he : x = ![x 0, x 1, x 2] := by
    funext v
    fin_cases v <;> rfl
  rw [he]
  generalize x 0 = a
  generalize x 1 = b
  generalize x 2 = c
  cases a <;> cases b <;> cases c <;> decide

/-- Every variable is in the core, yet the two constant assignments disagree
on all three variables. There is no flippable set of size one or two. -/
theorem cycle_gap :
    let x : Assignment 3 := fun _ => true
    Satisfies implicationCycle univ x ∧ starCore implicationCycle x = univ ∧
      StarFlippable implicationCycle x univ ∧ FlippableGap implicationCycle x 1 := by
  intro x
  have hf (v : Fin 3) : Forces (implicationCycle v) x v := by
    ext i
    by_cases hv : i = v <;> simp [implicationCycle, x, hv]
  have hc : starCore implicationCycle x = univ := by
    apply Subset.antisymm (subset_univ _)
    apply SelfSupporting.subset_starCore
    exact fun v _ => ⟨v, mem_retained.mpr (subset_univ _), hf v⟩
  have hy := (cycle_satisfies (fun _ => false)).mpr (.inr rfl)
  have ht := core_difference_flippable implicationCycle x hy
  have hd : delta x (fun _ => false) = univ := by ext; simp [x]
  rw [hc, hd, inter_univ] at ht
  refine ⟨(cycle_satisfies x).mpr (.inl rfl), hc, ht, ?_⟩
  intro S hs hsize
  have hsucc (v : Fin 3) (hv : v ∈ S) : v + 1 ∈ S := by
    obtain ⟨w, hw, hn, hS⟩ := hs.2 v hv v
      (mem_retained.mpr (by rw [hc]; exact subset_univ _)) (hf v)
    have he : w = v + 1 := by simpa [implicationCycle, hn] using hw
    exact he ▸ hS
  have hs' : (S.card : ℝ) ≤ 2 := by linarith
  have hsmall : S.card ≤ 2 := by exact_mod_cast hs'
  have hzero : ∀ A : Finset (Fin 3), A.card ≤ 2 → (∀ i ∈ A, i + 1 ∈ A) → A.card = 0 := by
    decide
  simp [hzero S hsmall hsucc]

/-- Two equally large regions with a strict energy barrier between them. -/
theorem cycle_shattered : Shattered implicationCycle 1 0 (1 / 2) := by
  let t : Assignment 3 := fun _ => true
  let f : Assignment 3 := fun _ => false
  have htf : t ≠ f := by
    intro he
    exact (by decide : true ≠ false) (congrFun he 0)
  have hs : solutions implicationCycle univ = {t, f} := by
    ext v
    rw [mem_solutions, cycle_satisfies, mem_insert, mem_singleton]
  have hcard : (solutions implicationCycle univ).card = 2 := by simp [hs, htf]
  apply shattered_of_region_bound (by decide) (by rw [hs]; exact insert_nonempty _ _)
  intro x hx
  have step {y z : Assignment 3} (e : SublevelEdge implicationCycle 1 0 y z) : False := by
    have hy := (cycle_satisfies y).mp (energy_eq_zero.mp (Nat.eq_zero_of_le_zero e.1))
    have hz := (cycle_satisfies z).mp (energy_eq_zero.mp (Nat.eq_zero_of_le_zero e.2.1))
    have hne := e.2.2.1
    have hd := e.2.2.2
    rcases hy with rfl | rfl <;> rcases hz with rfl | rfl
    · exact hne rfl
    · exact (by decide : ¬ hammingDist t f ≤ 1) hd
    · exact (by decide : ¬ hammingDist f t ≤ 1) hd
    · exact hne rfl
  have hreg : region implicationCycle 1 0 x = {x} := by
    ext y
    rw [mem_region, mem_singleton]
    constructor
    · rintro ⟨_, p⟩
      induction p with
      | refl => rfl
      | tail _ e _ => exact (step e).elim
    · rintro rfl
      exact ⟨hx, .refl⟩
  rw [hreg, hcard, card_singleton]
  norm_num

/-- A real edge of the sublevel graph, ending at a nonsolution with a forced
disagreement. The incidence bound in Lemma 8.4 is attained. -/
theorem localization_witness :
    ∃ (F : Formula 3 1) (x y : Assignment 3),
      Satisfies F univ x ∧ (∀ j, (F j).vars.card = 2) ∧
      SparseIncidence F 2 1 (1 / 2) 2 4 ∧ NoWitness F x 1 (1 / 2) 2 4 ∧
      SublevelEdge F 1 1 x y ∧ energy F y = 1 ∧ changes F x y = {0} := by
  let F : Formula 3 1 := fun _ => ⟨{0, 1}, fun i => decide (i = 0)⟩
  let x : Assignment 3 := fun _ => true
  let y : Assignment 3 := fun i => decide (i ≠ 0)
  have hf (j : Fin 1) : sat (F j) x = {0} := by decide
  have hs (z : Assignment 3) : changes F x z ⊆ {0} := by
    intro v hv
    by_contra hn
    apply (mem_sdiff.mp hv).2
    apply mem_unforced.mpr
    intro j h
    exact hn (mem_singleton.mpr (singleton_inj.mp
      ((show sat (F j) x = {v} from h).symm.trans (hf j))))
  refine ⟨F, x, y, by decide, by decide, ?_, ?_, ?_, by decide, ?_⟩
  · intro Q _
    have hle : (incident F Q).card ≤ 1 := by simpa using card_le_univ (incident F Q)
    norm_num
    exact_mod_cast hle
  · intro z _ hw
    have hle : (changes F x z).card ≤ 1 := by simpa using card_le_card (hs z)
    have hcast : ((changes F x z).card : ℝ) ≤ 1 := by exact_mod_cast hle
    linarith [hw.2.1]
  · exact ⟨by decide, by decide, by decide, by decide⟩
  · refine Subset.antisymm (hs y) (singleton_subset_iff.mpr (mem_sdiff.mpr ⟨?_, ?_⟩))
    · exact mem_delta.mpr (by decide)
    · exact fun h => mem_unforced.mp h 0 (hf 0)

end

end Papers.arxiv_2611_05981
