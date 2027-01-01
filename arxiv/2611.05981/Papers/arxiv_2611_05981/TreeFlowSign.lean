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

public import Papers.arxiv_2611_05981.TreeFlowCloud
public import Mathlib.Data.Finset.Powerset

/-!
# Clause signs and the single free child
-/

namespace Papers.arxiv_2611_05981.TreeFlow

public section

noncomputable section

open Real SoftField Finset

/-- Literal satisfaction indicators on one ordered clause. -/
abbrev Shape (d : ℕ) := Bool × Finset (Fin d)

variable {d : ℕ} {S : Finset (Shape d)}

/-- Number of true literals at the planted assignment. -/
@[expose] def truths (s : Shape d) : ℕ := (if s.1 then 1 else 0) + s.2.card

/-- The sign patterns retained in the active formula. -/
@[expose] def active (d : ℕ) : Finset (Shape d) :=
  univ.filter fun s ↦ 1 ≤ truths s ∧ truths s ≤ 2

/-- All patterns of a clause satisfied by the planted assignment. -/
@[expose] def satisfied (d : ℕ) : Finset (Shape d) :=
  univ.filter fun s ↦ 1 ≤ truths s

/-- Both the full planted tree and the pruned tree contain the three
types that can give a nonzero contribution to a parent. -/
structure Admissible (S : Finset (Shape d)) : Prop where
  sound : S ⊆ satisfied d
  force : (true, ∅) ∈ S
  single : ∀ b i, (b, {i}) ∈ S

theorem active_admissible (d : ℕ) : Admissible (active d) := by
  refine ⟨fun s hs ↦ mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hs).2.1⟩,
    mem_filter.mpr ⟨mem_univ _, by simp [truths]⟩, ?_⟩
  intro b i
  refine mem_filter.mpr ⟨mem_univ _, ?_⟩
  cases b <;> simp [truths]

theorem satisfied_admissible (d : ℕ) : Admissible (satisfied d) :=
  let h := active_admissible d
  ⟨Subset.rfl, h.sound h.force, fun b i ↦ h.sound (h.single b i)⟩

theorem Admissible.three (h : Admissible S) (hd : 0 < d) : 3 ≤ S.card := by
  let i : Fin d := ⟨0, hd⟩
  have hs : ({(true, ∅), (true, {i}), (false, {i})} : Finset (Shape d)) ⊆ S := by
    simp only [insert_subset_iff, singleton_subset_iff]
    exact ⟨h.force, h.single _ _, h.single _ _⟩
  simpa using card_le_card hs

/-- Indices of free child roots. -/
@[expose] def live (m : Fin d → Message) := univ.filter fun j ↦ m j ≠ none

theorem mem_live {m : Fin d → Message} {i : Fin d} : i ∈ live m ↔ m i ≠ none := by
  simp [live]

theorem live_single {m : Fin d → Message} {i : Fin d} :
    live m = {i} ↔ m i ≠ none ∧ ∀ j, j ≠ i → m j = none := by
  constructor
  · intro he
    refine ⟨mem_live.mp (by rw [he]; simp), fun j hj ↦ ?_⟩
    by_contra hh
    exact hj (mem_singleton.mp (he ▸ mem_live.mpr hh : j ∈ ({i} : Finset (Fin d))))
  · rintro ⟨hi, hj⟩
    ext j
    rw [mem_live, mem_singleton]
    exact ⟨fun he ↦ by_contra fun h ↦ he (hj j h), fun he ↦ he.symm ▸ hi⟩

/-- Surviving contribution of a child when it is the unique free one. -/
@[expose] def special (s : Shape d) (i : Fin d) (z : Mark) : Mark :=
  if s = (true, ∅) then up (flip z)
  else if s = (true, {i}) then up z
  else if s = (false, {i}) then down z
  else 0

open scoped Classical in
/-- Without a single free child, only the pattern forced by the parent
can block the opposite planted value. -/
@[expose] def effect (s : Shape d) (m : Fin d → Message) : Message :=
  if h : ∃ i, live m = {i} then some (special s h.choose (data (m h.choose)))
  else if s = (true, ∅) then none else some 0

theorem effect_single {m : Fin d → Message} {i : Fin d} (he : live m = {i}) (s : Shape d) :
    effect s m = some (special s i (data (m i))) := by
  have hh : ∃ j, live m = {j} := ⟨i, he⟩
  have hi : hh.choose = i := singleton_inj.mp (hh.choose_spec.symm.trans he)
  rw [effect, dite_eq_left hh, hi]

theorem effect_other {m : Fin d → Message} (he : ¬∃ i, live m = {i}) (s : Shape d) :
    effect s m = if s = (true, ∅) then none else some 0 := by rw [effect, dite_eq_right he]

end

end

end Papers.arxiv_2611_05981.TreeFlow
