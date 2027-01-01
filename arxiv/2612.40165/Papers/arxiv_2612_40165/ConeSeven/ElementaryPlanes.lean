/-
Copyright 2026 Caius Folkerts.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Caius Folkerts, The lower bound theorem for cubical polytopes.
   arXiv:2612.40165v1, 24 December 2026.
   https://arxiv.org/abs/2612.40165v1
   The author retains copyright in the paper.
   Adapted from the author's Lean project at caiusdfolkerts/research,
   4b455f80df437627864bbf3b44ccd44e03a92de8. See README.md for changes and credit.
-/

public import Papers.arxiv_2612_40165.ConeSeven.ElementaryData

@[expose] public section

namespace Papers.arxiv_2612_40165

/-!
# Supporting planes through the centre of projection

A proper supporting plane through the centre cuts a box with a visible
fixed sign and at least one other fixed sign. Conversely, if the two kinds
of fixed signs occur, rescale their coefficients separately to make the
support value exactly zero.
-/

open Set Cubical.ConeSeven
open PolytopeGeometry

noncomputable section

namespace Cubical.ConeSeven.ElementaryData

variable {d : ℕ} (D : Data d)

/-- Nonzero normals giving supporting planes through the centre. -/
def Supporting (a : Index d → ℝ) : Prop := maximum D a = 0 ∧ a ≠ 0

/-- Contribution of one coordinate to the translated support value. -/
def term (a : Index d → ℝ) (i : Index d) : ℝ := |a i| - base D i * a i

theorem term_zero (a : Index d → ℝ) (i : Index d) : term D a i = 0 ↔ a i = 0 := by
  by_cases hi : i ∈ D.visible
  · rcases le_total (a i) 0 with h | h
    · simp only [term, base, mask, hi, ite_true, mul_one, abs_of_nonpos h]
      constructor <;> intro ha <;> linarith
    · simp only [term, base, mask, hi, ite_true, mul_one, abs_of_nonneg h]
      constructor <;> intro ha <;> linarith
  · simp [term, base, mask, hi]

theorem term_neg (a : Index d → ℝ) (i : Index d) :
    term D a i < 0 ↔ i ∈ D.visible ∧ 0 < a i := by
  by_cases hi : i ∈ D.visible
  · rcases le_total (a i) 0 with h | h
    · simp only [term, base, mask, hi, ite_true, mul_one, abs_of_nonpos h, true_and]
      constructor <;> intro ha <;> linarith
    · simp only [term, base, mask, hi, ite_true, mul_one, abs_of_nonneg h, true_and]
      constructor <;> intro ha <;> linarith
  · simp [term, base, mask, hi, abs_nonneg]

variable {D}

theorem Supporting.both {a : Index d → ℝ} (ha : Supporting D a) :
    (∃ i, term D a i < 0) ∧ (∃ j, 0 < term D a j) := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp ha.2
  have hn : term D a i ≠ 0 := fun h => hi ((term_zero D a i).mp h)
  have he : ∑ j, term D a j = 0 := ha.1
  constructor
  · by_contra! h
    exact he.le.not_gt (Finset.sum_pos' (fun j _ => h j)
      ⟨i, Finset.mem_univ _, (h i).lt_of_ne hn.symm⟩)
  · by_contra! h
    exact he.symm.le.not_gt (Finset.sum_neg' (fun j _ => h j)
      ⟨i, Finset.mem_univ _, (h i).lt_of_ne hn⟩)

/-- At most d-1 free directions for a proper exposed box. -/
theorem Supporting.card {a : Index d → ℝ} (ha : Supporting D a) : (zeroCoords a).card < d := by
  obtain ⟨⟨i, hi⟩, ⟨j, hj⟩⟩ := ha.both
  have hne : i ≠ j := by rintro rfl; exact hi.not_ge hj.le
  have hsub : ({i, j} : Finset (Index d)) ⊆ (zeroCoords a)ᶜ := by
    intro k hk
    rw [Finset.mem_compl, mem_zeroCoords, ← term_zero D a k]
    rcases Finset.mem_insert.mp hk with rfl | hk
    · exact hi.ne
    · rw [Finset.mem_singleton.mp hk]
      exact hj.ne'
  have hc := Finset.card_le_card hsub
  rw [Finset.card_compl, show Fintype.card (Index d) = d + 1 from Fintype.card_fin _,
    Finset.card_pair hne] at hc
  omega

theorem Supporting.visible_fixed {a : Index d → ℝ} (ha : Supporting D a) :
    ∃ i ∈ D.visible, i ∉ zeroCoords a ∧ signBit (a i) = true := by
  obtain ⟨i, hi⟩ := ha.both.1
  obtain ⟨hv, hp⟩ := (term_neg D _ _).mp hi
  exact ⟨i, hv, by simp [hp.ne'], by simp [signBit, hp.le]⟩

theorem Supporting.hidden_fixed {a : Index d → ℝ} (ha : Supporting D a) :
    ∃ j ∉ zeroCoords a, j ∉ D.visible ∨ signBit (a j) = false := by
  obtain ⟨j, hj⟩ := ha.both.2
  have hn : a j ≠ 0 := mt (term_zero D a j).mpr hj.ne'
  refine ⟨j, mt (mem_zeroCoords _ _).mp hn, ?_⟩
  by_cases hv : j ∈ D.visible
  · have hh : ¬0 ≤ a j := fun h =>
      hj.not_ge ((term_neg D a j).mpr ⟨hv, lt_of_le_of_ne h hn.symm⟩).le
    exact Or.inr (by simp [signBit, hh])
  exact Or.inl hv

variable (D)

/-- Pull a nonzero support direction of the projection back to a
supporting plane through the centre. -/
theorem exists_supporting {u : Fin d → ℝ} (hu : u ≠ 0) :
    ∃ a : Index d → ℝ, Supporting D a ∧ projected D a = u := by
  obtain ⟨v, _, hmax⟩ := Finset.univ.exists_max_image
    (fun x : Label D => point D x ⬝ᵥ u) Finset.univ_nonempty
  let r := point D v ⬝ᵥ u
  refine ⟨pull D u r, ⟨?_, ?_⟩, projected_pull D u r⟩
  · apply le_antisymm
    · apply maximum_nonpos
      intro x
      rw [raw_pull]
      exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (hmax _ (Finset.mem_univ _)))
        (depth_pos D _).le
    · have h := raw_le D v.val (pull D u r)
      rw [raw_pull, show point D v ⬝ᵥ u = r by rfl, sub_self, zero_mul] at h
      exact h
  · intro h
    apply hu
    rw [← projected_pull D u r, h]
    ext i
    simp [projected]

variable {D}

theorem Supporting.image {a : Index d → ℝ} (ha : Supporting D a) :
    code D '' winners (point D) (projected D a) = box (fun i => signBit (a i)) (zeroCoords a) := by
  let s : Word d := fun i => signBit (a i)
  obtain ⟨i, hi, hn, hv⟩ := ha.visible_fixed
  obtain ⟨j, hj, hj'⟩ := ha.hidden_fixed
  have hall (u : Word d) (hu : u ∈ box s (zeroCoords a)) : Fixed D.visible u ∅ := by
    refine ⟨⟨i, hi, by simp, (hu i hn).trans hv⟩, j, by simp, ?_⟩
    rw [hu j hj]
    exact hj'
  have hle (x : Label D) : point D x ⬝ᵥ projected D a ≤ a 0 := by
    have h := (raw_le D x.val a).trans_eq ha.1
    rw [← pull_projected D a, raw_pull] at h
    exact sub_nonpos.mp (nonpos_of_mul_nonpos_left h (depth_pos D _))
  have he (x : Label D) : point D x ⬝ᵥ projected D a = a 0 ↔ x.val ∈ box s (zeroCoords a) := by
    rw [← raw_eq_iff D x.val a, ha.1, ← sub_eq_zero]
    have h := raw_pull D x (projected D a) (a 0)
    rw [pull_projected] at h
    rw [h, mul_eq_zero, or_iff_left (depth_pos D _).ne']
  have hs : ∃ v, point D v ⬝ᵥ projected D a = a 0 :=
    ⟨⟨s, hall s (mem_box _ _)⟩, (he _).mpr (mem_box _ _)⟩
  ext u
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact (he x).mp ((mem_winners_iff hle hs x).mp hx)
  · intro hu
    let x : Label D := ⟨u, hall u hu⟩
    exact ⟨x, (mem_winners_iff hle hs x).mpr ((he x).mpr hu), rfl⟩

theorem proper_box {u : Fin d → ℝ} {s : Word d} {A : Finset (Index d)}
    (he : code D '' winners (point D) u = box s A) (ha : A.card < d + 1) :
    winners (point D) u ≠ Set.univ := by
  intro hall
  have hs : (code D '' Set.univ) ⊆ box s A := he ▸ hall ▸ Set.Subset.rfl
  have hn : A ≠ Finset.univ := by
    intro h
    rw [h, Finset.card_univ, Fintype.card_fin] at ha
    omega
  obtain ⟨i, _, hi⟩ := Finset.exists_of_ssubset ((Finset.subset_univ A).ssubset_of_ne hn)
  obtain ⟨y, hy⟩ := prescribe D i (!s i)
  have hv : y.val ∈ box s A := hs ⟨y, Set.mem_univ _, rfl⟩
  simpa [hy] using hv i hi

end Cubical.ConeSeven.ElementaryData

end
end Papers.arxiv_2612_40165
