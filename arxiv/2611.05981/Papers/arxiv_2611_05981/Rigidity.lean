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

public import Papers.arxiv_2611_05981.Geometry
public import Papers.arxiv_2611_05981.StarCore
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith

/-!
# Rigid variables and small components from a gap in flippable-set sizes

This is the deterministic argument at the end of §5. The threshold `a` is real
so the interval endpoints need no rounding assumptions.
-/

namespace Papers.arxiv_2611_05981

public section

open Finset Relation

variable {n m D : ℕ} {F : Formula n m} {x y z : Assignment n}
  {U S : Finset (Fin n)} {a : ℝ}

/-- Section 2. A solution in the Hamming ball reverses the specified variable. -/
@[expose] def Loose (F : Formula n m) (x : Assignment n) (r : ℝ) (v : Fin n) : Prop :=
  ∃ y, Satisfies F univ y ∧ (hammingDist x y : ℝ) ≤ r ∧ x v ≠ y v

/-- The gap event in Lemma 5.7. Its endpoints are both excluded. -/
@[expose] def FlippableGap (F : Formula n m) (x : Assignment n) (a : ℝ) : Prop :=
  ∀ S, StarFlippable F x S → (S.card : ℝ) ≤ 2 * a → (S.card : ℝ) < a

/-- The largest small flippable set contains every flippable set up to twice
the threshold. Closure under union is essential here. -/
theorem FlippableGap.largest (hg : FlippableGap F x a) (ha : 0 < a) :
    ∃ U, StarFlippable F x U ∧ (U.card : ℝ) < a ∧
      ∀ S, StarFlippable F x S → (S.card : ℝ) ≤ 2 * a → S ⊆ U := by
  classical
  let small := univ.filter fun S : Finset (Fin n) => StarFlippable F x S ∧ (S.card : ℝ) < a
  have hne : small.Nonempty := by
    refine ⟨∅, mem_filter.mpr ⟨mem_univ _, ⟨empty_subset _, ?_⟩, by simpa using ha⟩⟩
    simp
  obtain ⟨U, hU, hmax⟩ := small.exists_max_image card hne
  obtain ⟨hf, hu⟩ := (mem_filter.mp hU).2
  refine ⟨U, hf, hu, ?_⟩
  intro S hS hsize
  have hf' := hf.union hS
  have hle : ((U ∪ S).card : ℝ) ≤ (U.card : ℝ) + S.card := by
    exact_mod_cast card_union_le U S
  have hs := hg S hS hsize
  have hlt := hg _ hf' (by linarith)
  have heq := eq_of_subset_of_card_le (subset_union_left (s₁ := U) (s₂ := S))
    (hmax _ (mem_filter.mpr ⟨mem_univ _, hf', hlt⟩))
  exact (subset_union_right (s₁ := U) (s₂ := S)).trans heq.symm.subset

/-- Starting with fewer than `a` core disagreements, a step of length at most
`a` cannot jump across the gap. -/
theorem FlippableGap.step (hg : FlippableGap F x a)
    (hy : ((starCore F x ∩ delta x y).card : ℝ) < a)
    (hz : Satisfies F univ z) (hstep : (hammingDist y z : ℝ) ≤ a) :
    ((starCore F x ∩ delta x z).card : ℝ) < a := by
  have hsub : starCore F x ∩ delta x z ⊆ (starCore F x ∩ delta x y) ∪ delta y z := by
    intro v hv
    obtain ⟨hc, hd⟩ := mem_inter.mp hv
    by_cases he : x v = y v
    · exact mem_union_right _ (mem_delta.mpr (fun he' => mem_delta.mp hd (he.trans he')))
    · exact mem_union_left _ (mem_inter.mpr ⟨hc, mem_delta.mpr he⟩)
  have hcard := (card_le_card hsub).trans (card_union_le _ _)
  rw [card_delta] at hcard
  apply hg _ (core_difference_flippable F x hz)
  have hcast := Nat.cast_le (α := ℝ) |>.mpr hcard
  rw [Nat.cast_add] at hcast
  linarith

theorem FlippableGap.walk (hg : FlippableGap F x a) (ha : 0 < a) (hd : (D : ℝ) ≤ a)
    (p : ReflTransGen (SublevelEdge F D 0) x y) :
    ((starCore F x ∩ delta x y).card : ℝ) < a := by
  induction p with
  | refl =>
    have he : delta x x = ∅ := by ext; simp
    simpa [he] using ha
  | tail _ e ih =>
    exact hg.step ih (energy_eq_zero.mp (Nat.eq_zero_of_le_zero e.2.1))
      ((Nat.cast_le.mpr e.2.2.2).trans hd)

/-- A family agreeing on `S` injects into assignments on the complement. -/
theorem card_le_of_fixed {A : Finset (Assignment n)}
    (h : ∀ y ∈ A, ∀ v ∈ S, x v = y v) : A.card ≤ 2 ^ Sᶜ.card := by
  let f (y : ↥A) (v : ↥(Sᶜ)) := y.val v.val
  have hinj : Function.Injective f := by
    intro y z he
    apply Subtype.ext
    funext v
    by_cases hv : v ∈ S
    · exact (h y.val y.property v hv).symm.trans (h z.val z.property v hv)
    · exact congrFun he ⟨v, mem_compl.mpr hv⟩
  simpa only [Fintype.card_coe, Fintype.card_fun, Fintype.card_bool] using
    Fintype.card_le_of_injective f hinj

/-- The final geometric step of Theorem 5.1. A single set of rigid variables
works for all integer step sizes at most the gap threshold. -/
theorem rigid_of_gap (hg : FlippableGap F x a) (ha : 0 < a) :
    ∃ R : Finset (Fin n), R ⊆ starCore F x ∧
      ((starCore F x).card : ℝ) < R.card + a ∧
      (∀ v ∈ R, ¬ Loose F x a v) ∧
      ∀ D : ℕ, (D : ℝ) ≤ a →
        (∀ y ∈ region F D 0 x, ∀ v ∈ R, x v = y v) ∧
        (region F D 0 x).card ≤ 2 ^ Rᶜ.card := by
  obtain ⟨U, hU, hu, hmax⟩ := hg.largest ha
  let R := starCore F x \ U
  have fixed (y : Assignment n) (hy : Satisfies F univ y)
      (hsmall : ((starCore F x ∩ delta x y).card : ℝ) ≤ a) (v : Fin n) (hv : v ∈ R) :
      x v = y v := by
    by_contra hdiff
    obtain ⟨hc, hn⟩ := mem_sdiff.mp hv
    exact hn (hmax _ (core_difference_flippable F x hy) (by linarith)
      (mem_inter.mpr ⟨hc, mem_delta.mpr hdiff⟩))
  refine ⟨R, sdiff_subset, ?_, ?_, ?_⟩
  · have he : R.card + U.card = (starCore F x).card := card_sdiff_add_card_eq_card hU.1
    rw [← he, Nat.cast_add]
    exact add_lt_add_right hu _
  · rintro v hv ⟨y, hy, hd, hdiff⟩
    have hle : (starCore F x ∩ delta x y).card ≤ hammingDist x y := by
      rw [← card_delta]
      exact card_le_card inter_subset_right
    exact hdiff (fixed y hy ((Nat.cast_le.mpr hle).trans hd) v hv)
  · intro D hd
    have hall (y : Assignment n) (hy : y ∈ region F D 0 x) : ∀ v ∈ R, x v = y v := by
      obtain ⟨hsy, p⟩ := mem_region.mp hy
      exact fixed y hsy (hg.walk ha hd p).le
    exact ⟨hall, card_le_of_fixed hall⟩

end

end Papers.arxiv_2611_05981
