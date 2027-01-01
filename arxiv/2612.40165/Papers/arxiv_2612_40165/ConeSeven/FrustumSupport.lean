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

public import Papers.arxiv_2612_40165.ConeSeven.LayerCode
public import Papers.arxiv_2612_40165.ConeSeven.Signs
public import Papers.arxiv_2612_40165.ConeSeven.Configuration

@[expose] public section

namespace Papers.arxiv_2612_40165

/-!
# A family of convex stacks with arbitrary length

Layer `r` is a six-cube of radius `(t+2)²-r²` at height `r`. The radii
are positive and strictly concave. A linear functional maximizes on a
single layer or on two consecutive layers, except when it is zero.
-/

open Set Cubical.ConeSeven
open PolytopeGeometry

noncomputable section

namespace Cubical.ConeSeven.Frusta

variable {t : ℕ}

/-- Half the side length of a layer, strictly concave in the height. -/
def radius (r : Layer t) : ℝ := ((t : ℝ) + 2) ^ 2 - (r.val : ℝ) ^ 2

theorem radius_pos (r : Layer t) : 0 < radius r := by
  have hr : (r.val : ℝ) < t + 2 := by exact_mod_cast r.isLt
  unfold radius
  nlinarith [Nat.cast_nonneg (α := ℝ) r.val]

/-- The vertex positions in real seven-space. -/
def point (x : Label t) : Fin 7 → ℝ :=
  Fin.cons (x.1.val : ℝ) (fun j => radius x.1 * signVal (x.2 j))

/-- A support functional given by a height coefficient and six lateral terms. -/
def direction (h : ℝ) (u : Fin 6 → ℝ) : Fin 7 → ℝ := Fin.cons h u

/-- The support value at height `r` for lateral norm `a`. -/
def profile (h a : ℝ) (r : Layer t) : ℝ := (r.val : ℝ) * h + radius r * a

/-- The support profile attains its maximum in this layer. -/
def peak (h a : ℝ) (r : Layer t) : Prop := ∀ j : Layer t, profile h a j ≤ profile h a r

theorem dot (r : Layer t) (s : Corner) (h : ℝ) (u : Fin 6 → ℝ) :
    point (r, s) ⬝ᵥ direction h u =
      (r.val : ℝ) * h + radius r * ∑ j, signVal (s j) * u j := by
  rw [dotProduct, Fin.sum_univ_succ]
  simp [point, direction, Finset.mul_sum, mul_assoc]

theorem dot_le (r : Layer t) (s : Corner) (h : ℝ) (u : Fin 6 → ℝ) :
    point (r, s) ⬝ᵥ direction h u ≤ profile h (supportValue u) r := by
  rw [dot, profile]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (score_le s u) (radius_pos r).le)

theorem dot_eq_iff (r : Layer t) (s : Corner) (h : ℝ) (u : Fin 6 → ℝ) :
    point (r, s) ⬝ᵥ direction h u = profile h (supportValue u) r ↔
      s ∈ box (fun i => signBit (u i)) (zeroCoords u) := by
  rw [dot, profile, add_right_inj, mul_right_inj' (radius_pos r).ne', score_eq_iff]

/-- Maximizing the height and the sign coordinates separately. -/
theorem winners_iff (x : Label t) (h : ℝ) (u : Fin 6 → ℝ) :
    x ∈ winners point (direction h u) ↔
      peak h (supportValue u) x.1 ∧ x.2 ∈ box (fun i => signBit (u i)) (zeroCoords u) := by
  let s := fun i => signBit (u i)
  have he (r : Layer t) := (dot_eq_iff r s h u).mpr (mem_box _ _)
  constructor
  · intro hx
    have hm (r : Layer t) : profile h (supportValue u) r ≤ point x ⬝ᵥ direction h u :=
      (he r).symm.trans_le (hx (r, s))
    have ht := le_antisymm (dot_le x.1 x.2 h u) (hm x.1)
    exact ⟨fun r => (hm r).trans_eq ht, (dot_eq_iff _ _ _ _).mp ht⟩
  · rintro ⟨hp, hs⟩ y
    exact (dot_le y.1 y.2 h u).trans ((hp y.1).trans_eq ((dot_eq_iff _ _ _ _).mpr hs).symm)

/-- Tilting the height by twice the desired layer number singles out that
layer. -/
theorem peak_single {a : ℝ} (ha : 0 < a) (r j : Layer t) :
    peak (2 * a * r.val) a j ↔ j = r := by
  have hd (k : Layer t) : profile (2 * a * r.val) a r - profile (2 * a * r.val) a k =
      a * ((k.val : ℝ) - r.val) ^ 2 := by unfold profile radius; ring
  constructor
  · intro h
    have hle := sub_nonpos.mpr (h r)
    rw [hd] at hle
    have he := le_antisymm (nonpos_of_mul_nonpos_right hle ha) (sq_nonneg _)
    have hval := sub_eq_zero.mp (sq_eq_zero_iff.mp he)
    exact Fin.ext (by exact_mod_cast hval)
  · rintro rfl k
    exact sub_nonneg.mp ((hd k).symm ▸ mul_nonneg ha.le (sq_nonneg _))

/-- The supporting tilt between two consecutive layers exposes both of
them and no others. -/
theorem peak_pair {a : ℝ} (ha : 0 < a) (i : Gap t) (j : Layer t) :
    peak (a * (2 * i.val + 1)) a j ↔ j = i.castSucc ∨ j = i.succ := by
  let h := a * (2 * i.val + 1)
  have hd (k : Layer t) : profile h a i.castSucc - profile h a k =
      a * (((k.val : ℝ) - i.val) * (k.val - (i.val : ℝ) - 1)) := by
    simp only [profile, radius, Fin.val_castSucc, h]
    ring
  have ht (k : Layer t) : profile h a k ≤ profile h a i.castSucc := by
    rw [← sub_nonneg, hd]
    apply mul_nonneg ha.le
    rcases le_or_gt k.val i.val with he | he
    · have hki : (k.val : ℝ) ≤ i.val := by exact_mod_cast he
      exact mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith)
    · have hki : (i.val : ℝ) + 1 ≤ k.val := by exact_mod_cast he
      exact mul_nonneg (by linarith) (by linarith)
  constructor
  · intro hp
    have he := sub_eq_zero.mpr (le_antisymm (hp i.castSucc) (ht j))
    rw [hd] at he
    rcases mul_eq_zero.mp ((mul_eq_zero.mp he).resolve_left ha.ne') with h1 | h2
    · left
      exact Fin.ext (by simpa using (show j.val = i.val by exact_mod_cast sub_eq_zero.mp h1))
    · right
      have hji : (j.val : ℝ) = i.val + 1 := by linarith
      exact Fin.ext (by simpa using (show j.val = i.val + 1 by exact_mod_cast hji))
  · rintro (rfl | rfl) k
    · exact ht k
    have he : profile h a i.castSucc = profile h a i.succ :=
      sub_eq_zero.mp (by rw [hd]; simp)
    exact (ht k).trans_eq he

/-- Two distinct maximizing layers force the same supporting tilt as in
the previous lemma. -/
theorem classify_peak {h a : ℝ} (ha : 0 ≤ a) (hne : h ≠ 0 ∨ a ≠ 0) (t : ℕ) :
    (∃ r : Layer t, ∀ j, peak h a j ↔ j = r) ∨
      (0 < a ∧ ∃ i : Gap t, ∀ j, peak h a j ↔ j = i.castSucc ∨ j = i.succ) := by
  have hex : ∃ r : Layer t, peak h a r := by
    obtain ⟨r, _, hr⟩ := Finset.univ.exists_max_image (profile (t := t) h a) Finset.univ_nonempty
    exact ⟨r, fun j => hr j (Finset.mem_univ _)⟩
  by_cases hu : ∀ r s : Layer t, peak h a r → peak h a s → r = s
  · obtain ⟨r, hr⟩ := hex
    exact Or.inl ⟨r, fun j => ⟨fun hj => hu j r hj hr, fun he => he.symm ▸ hr⟩⟩
  push Not at hu
  obtain ⟨r, s, hr, hs, hne'⟩ := hu
  have hlt : ∃ r s : Layer t, peak h a r ∧ peak h a s ∧ r.val < s.val := by
    rcases lt_or_gt_of_ne hne' with h | h
    · exact ⟨r, s, hr, hs, h⟩
    · exact ⟨s, r, hs, hr, h⟩
  obtain ⟨r, s, hr, hs, hrs⟩ := hlt
  have hrs' : (r.val : ℝ) < s.val := by exact_mod_cast hrs
  have he := le_antisymm (hs r) (hr s)
  have hz : ((s.val : ℝ) - r.val) * (h - a * (s.val + (r.val : ℝ))) = 0 := by
    unfold profile radius at he
    linarith
  have hh := sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left (sub_pos.mpr hrs').ne')
  have hp : 0 < a := lt_of_le_of_ne ha (by
    intro heq
    rw [← heq, zero_mul] at hh
    exact hne.elim (fun h => h hh) (fun h => h heq.symm))
  let i : Gap t := ⟨r.val, by omega⟩
  have hs' : s.val = r.val + 1 := by
    by_contra hbad
    have hlt : (r.val : ℝ) + 1 < s.val := by
      exact_mod_cast (show r.val + 1 < s.val by omega)
    have hv := hr i.succ
    have hv' : profile h a i.succ - profile h a r =
        a * ((s.val : ℝ) - r.val - 1) := by
      simp only [profile, radius, i, Fin.val_succ, Nat.cast_add, Nat.cast_one, hh]
      ring
    exact (not_lt_of_ge hv) (sub_pos.mp (hv'.symm ▸ mul_pos hp (by linarith)))
  have ht : h = a * (2 * i.val + 1) := by
    rw [hh, hs', Nat.cast_add, Nat.cast_one]
    dsimp [i]
    ring
  rw [ht]
  exact Or.inr ⟨hp, i, peak_pair hp i⟩

end Cubical.ConeSeven.Frusta

end
end Papers.arxiv_2612_40165
