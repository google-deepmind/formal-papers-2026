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

public import Papers.arxiv_2611_05981.TreeCountState

/-!
# The effect of imposing one parent clause on the conditional count
-/

namespace Papers.arxiv_2611_05981.Reveal

public section

noncomputable section

open Finset TreeFlow SoftField

variable {n m k H L r s t d : ℕ} {F : Formula n m} {I K : Finset (Fin m)}
  {x y b : Assignment n} {o u v w : Fin n} {j a : Fin m} {U V R P : Finset (Fin n)}
variable {c : Bool} {z : Mark} {p : ℝ}

/-- The count at one value of the parent bit. -/
@[expose] def countAt (F : Formula n m) (I : Finset (Fin m)) (o : Fin n) (t r : ℕ)
    (v : Fin n) (x : Assignment n) (R : Finset (Fin n)) (K : Finset (Fin m))
    (c : Bool) : ℝ := (slice F I o t r v x R K c).card

theorem Fits.child_pin (h : Fits F I o t r v x R K c y) (hj : j ∈ branches F I o r v)
    (hu : u ∈ (F j).vars.erase v) (hp : u ∈ R) : y u = x u :=
  (mem_supportAt.mp (h.part j hj u hu)).2 u (self_below _ _ _ _ _ _) hp

theorem count_unchanged (hj : j ∈ branches F I o r v)
    (h : c = (F j).sign v ∨ ∃ u ∈ (F j).vars.erase v, u ∈ R ∧ x u = (F j).sign u) :
    countAt F I o t r v x R (insert j K) c = countAt F I o t r v x R K c := by
  rw [countAt, countAt, slice_insert]
  refine congrArg (fun A : Finset (Assignment n) ↦ (A.card : ℝ)) (filter_true_of_mem ?_)
  intro y hy
  have he := mem_slice.mp hy
  rcases h with h | ⟨u, hu, hp, h⟩
  · exact ⟨v, mem_sat.mpr ⟨(branch_mem hj).2, he.bit.trans h⟩⟩
  exact ⟨u, mem_sat.mpr ⟨(mem_erase.mp hu).2, (he.child_pin hj hu hp).trans h⟩⟩

theorem count_blocked (hj : j ∈ branches F I o r v) (hk : j ∈ K)
    (h : EffectAt F I o t r v x R j none) :
    countAt F I o t r v x R K (!x v) = 0 := by
  cases h with
  | block hit closed =>
    suffices slice F I o t r v x R K (!x v) = ∅ by simp [countAt, this]
    apply eq_empty_of_forall_notMem
    intro y hy
    have he := mem_slice.mp hy
    obtain ⟨u, hu⟩ := he.sat j hk
    obtain ⟨hu, hbit⟩ := mem_sat.mp hu
    by_cases hne : u = v
    · subst u
      rw [he.bit, ← hit] at hbit
      simp at hbit
    have he' := mem_erase.mpr ⟨hne, hu⟩
    have hc := closed u he'
    exact hc.2 ((he.child_pin hj he' hc.1).symm.trans hbit)

theorem count_jump (ha : ForestAt F I o H) (ht : r + 1 + t ≤ H)
    (hx : Satisfies F I x) (hv : v ∈ layer F I o r) (hj : j ∈ branches F I o r v)
    (hu : u ∈ (F j).vars.erase v) (hk : K ⊆ branches F I o r v) (hn : j ∉ K)
    (hc : c ≠ (F j).sign v)
    (closed : ∀ w ∈ (F j).vars.erase v, w ≠ u → w ∈ R ∧ x w ≠ (F j).sign w)
    (hm : probAt F I x (below F I o t (r + 1) u) R u ((F j).sign u) = p) :
    countAt F I o t r v x R (insert j K) c = countAt F I o t r v x R K c * p := by
  have he : slice F I o t r v x R (insert j K) c =
      (slice F I o t r v x R K c).filter fun y ↦ y u = (F j).sign u := by
    rw [slice_insert]
    refine filter_congr fun y hy ↦ ?_
    have hh := mem_slice.mp hy
    refine ⟨?_, fun e ↦ ⟨u, mem_sat.mpr ⟨(mem_erase.mp hu).2, e⟩⟩⟩
    rintro ⟨w, hw⟩
    obtain ⟨hw, he⟩ := mem_sat.mp hw
    by_cases hwv : w = v
    · subst w
      exact (hc (hh.bit.symm.trans he)).elim
    by_cases hwu : w = u
    · exact hwu ▸ he
    have h' := mem_erase.mpr ⟨hwv, hw⟩
    obtain ⟨hp, hm'⟩ := closed w h' hwu
    exact (hm' ((hh.child_pin hj h' hp).symm.trans he)).elim
  rw [countAt, he, slice_ratio ha ht hx hv hj hu hk hn, hm]
  rfl

end

end

end Papers.arxiv_2611_05981.Reveal
