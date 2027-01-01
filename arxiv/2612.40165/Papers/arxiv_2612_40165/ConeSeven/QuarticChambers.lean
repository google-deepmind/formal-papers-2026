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

public import Papers.arxiv_2612_40165.ConeSeven.QuadraticChambers

@[expose] public section

namespace Papers.arxiv_2612_40165

/-!
# Square faces in the quartic family

A product of two squares has the prescribed two double roots and no
other zeros on the interpolation grid. We only need free pairs in the
interior chain, so no endpoint corrections enter the asymptotic count.
-/

open Set Filter Topology Cubical.ConeSeven

noncomputable section

namespace Cubical.ConeSeven.AKN.Quartic

variable {r : ℕ}

/-- The limiting quartic parameters before perturbation. -/
def base (r : ℕ) : Params r := (0, quarticRows r)

theorem sample_pos {q : ℝ → ℝ} (h : ∀ t, 0 ≤ t → 0 < q t) (j : Fin 6) :
    0 < sampleFour q j := by
  have ha := h 0 le_rfl
  have hb := h 1 zero_le_one
  have hc := h 2 (by norm_num)
  have hd := h 3 (by norm_num)
  have he := div_pos (h 4 (by norm_num)) (by norm_num : (0 : ℝ) < 2)
  fin_cases j <;> first | exact ha | exact hb | exact hc | exact hd | exact he

theorem strict (s : Word r) : Exposes (base r) s ∅ :=
  base_strict (z := sampleFour fun _ => 1) s (sample_pos fun _ _ => one_pos)
    (fun i => by rw [quartic_const]; exact one_pos)

/-- Every pair of middle directions, permitting repetition for singletons. -/
theorem pair (s : Word r) (i j : Fin r) :
    Exposes (base r) s {.inl i.succ, .inl j.succ} := by
  let q (t : ℝ) := (t - location i) ^ 2 * (t - location j) ^ 2
  have hq (t : ℝ) (ht : 0 ≤ t) : 0 < q t :=
    mul_pos (sq_pos_of_ne_zero (sub_ne_zero.mpr ((location_neg i).trans_le ht).ne'))
      (sq_pos_of_ne_zero (sub_ne_zero.mpr ((location_neg j).trans_le ht).ne'))
  refine ⟨vector 1 (sampleFour q), ?_, ?_⟩
  · intro a ha
    rw [Finset.mem_insert, Finset.mem_singleton] at ha
    rcases ha with rfl | rfl <;> rw [base, base_middle, quartic_pair] <;> norm_num
  rintro (k | a) h
  · cases k using Fin.cases with
    | zero => exact one_pos
    | succ k =>
      have hi : k ≠ i := fun e => h (by simp [e])
      have hj : k ≠ j := fun e => h (by simp [e])
      rw [base, base_middle, quartic_pair]
      exact mul_pos (sq_pos_of_ne_zero (sub_ne_zero.mpr ((location_injective r).ne hi)))
        (sq_pos_of_ne_zero (sub_ne_zero.mpr ((location_injective r).ne hj)))
  rw [value_right, tail_vector]
  exact sample_pos hq a

theorem singleton (s : Word r) (i : Fin r) : Exposes (base r) s {.inl i.succ} := by
  simpa only [Finset.insert_eq_of_mem (Finset.mem_singleton_self _)] using pair s i i

theorem vertices (r : ℕ) : ∀ᶠ P in 𝓝 (base r), ∀ s, Exposes P s ∅ :=
  eventually_all.mpr fun s => (strict s).stable_empty

theorem squares (r : ℕ) : ∀ᶠ P in 𝓝 (base r),
    ∀ (s : Word r) (i j : Fin r), i ≠ j → Exposes P s {.inl i.succ, .inl j.succ} := by
  refine eventually_all.mpr fun s => eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
  by_cases h : i = j
  · exact Eventually.of_forall fun _ h' => (h' h).elim
  exact ((pair s i j).stable_pair (singleton s i) (singleton s j)
    (by simpa using h)).mono fun _ he _ => he

end Cubical.ConeSeven.AKN.Quartic

end
end Papers.arxiv_2612_40165
