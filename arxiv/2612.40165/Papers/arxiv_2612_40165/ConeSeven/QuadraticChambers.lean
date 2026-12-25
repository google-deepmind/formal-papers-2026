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

public import Papers.arxiv_2612_40165.ConeSeven.Interpolation
public import Papers.arxiv_2612_40165.ConeSeven.StableIncidences

@[expose] public section

namespace Papers.arxiv_2612_40165

/-!
# Edges in the quadratic family

The constant polynomial exposes every vertex. A square with a double
root at one sampled node exposes a single free direction. Among the four
anchors sharing the final node, redistribute its positive value instead.
-/

open Set Filter Topology Cubical.ConeSeven

noncomputable section

namespace Cubical.ConeSeven.AKN

variable {r : ℕ} {p : Rows r} {z : Z}

/-- A strictly positive test vector for a limiting system. -/
theorem base_strict (s : Word r) (hz : ∀ j, 0 < z j) (hp : ∀ i, 0 < p i ⬝ᵥ z) :
    Exposes (0, p) s ∅ := by
  refine ⟨vector 1 z, by simp, ?_⟩
  rintro (i | j) _
  · cases i using Fin.cases with
    | zero => rw [base_first]; exact one_pos
    | succ i => rw [base_middle]; exact hp i
  rw [value_right, tail_vector]
  exact hz j

/-- Expose any one of the interior chain coordinates. -/
theorem base_single (s : Word r) (i : Fin r) (hz : ∀ j, 0 < z j) (he : p i ⬝ᵥ z = 0)
    (hp : ∀ k, k ≠ i → 0 < p k ⬝ᵥ z) :
    Exposes (0, p) s {.inl i.succ} := by
  refine ⟨vector 1 z, ?_, ?_⟩
  · intro j hj
    rw [Finset.mem_singleton] at hj
    subst j
    rw [base_middle, he]
  rintro (k | j) h
  · cases k using Fin.cases with
    | zero => rw [base_first]; exact one_pos
    | succ k =>
      rw [base_middle]
      exact hp k (fun e => h (by simp [e]))
  rw [value_right, tail_vector]
  exact hz j

namespace Quadratic

/-- The limiting quadratic parameters before perturbation. -/
def base (r : ℕ) : Params r := (0, quadraticRows r)

theorem sample_pos {q : ℝ → ℝ} (h : ∀ t, 0 ≤ t → 0 < q t) (j : Fin 6) :
    0 < sampleTwo q j := by
  have ha := h 0 le_rfl
  have hb := h 1 zero_le_one
  have hc := div_pos (h 2 (by norm_num)) (by norm_num : (0 : ℝ) < 4)
  fin_cases j <;> first | exact ha | exact hb | exact hc

theorem const_positive (j : Fin 6) : 0 < sampleTwo (fun _ => 1) j := by
  fin_cases j <;> norm_num [sampleTwo]

theorem strict (s : Word r) : Exposes (base r) s ∅ :=
  base_strict s const_positive (fun i => by rw [quadratic_dot, quad_const]; exact one_pos)

theorem first (s : Word r) : Exposes (base r) s {.inl 0} := by
  refine ⟨vector 0 (sampleTwo fun _ => 1), ?_, ?_⟩
  · intro j hj
    rw [Finset.mem_singleton] at hj
    subst j
    rfl
  rintro (i | j) h
  · cases i using Fin.cases with
    | zero => exact (h (Finset.mem_singleton_self _)).elim
    | succ i =>
      rw [base, base_middle, quadratic_dot, quad_const]
      exact one_pos
  rw [value_right, tail_vector]
  exact const_positive j

theorem middle (s : Word r) (i : Fin r) : Exposes (base r) s {.inl i.succ} := by
  apply base_single (z := sampleTwo fun t => (t - location i) ^ 2)
  · intro j
    apply sample_pos
    intro t ht
    exact sq_pos_of_ne_zero (sub_ne_zero.mpr ((location_neg i).trans_le ht).ne')
  · rw [quadratic_dot, quad_square, sub_self]
    norm_num
  · intro k hk
    rw [quadratic_dot, quad_square]
    exact sq_pos_of_ne_zero (sub_ne_zero.mpr ((location_injective r).ne hk))

private theorem anchor_of (s : Word r) (j : Fin 6) (he : z j = 0)
    (hz : ∀ k, k ≠ j → 0 < z k) (hp : ∀ i : Fin r, 0 < quad z (location i)) :
    Exposes (base r) s {.inr j} := by
  refine ⟨vector 1 z, ?_, ?_⟩
  · intro a ha
    rw [Finset.mem_singleton] at ha
    subst a
    rwa [value_right, tail_vector]
  rintro (i | k) h
  · cases i using Fin.cases with
    | zero => exact one_pos
    | succ i =>
      rw [base, base_middle, quadratic_dot]
      exact hp i
  rw [value_right, tail_vector]
  exact hz k (fun e => h (by simp [e]))

theorem anchor (s : Word r) (j : Fin 6) : Exposes (base r) s {.inr j} := by
  by_cases h0 : j = 0
  · subst j
    apply anchor_of (z := sampleTwo fun t => (t - 0) ^ 2)
    · norm_num [sampleTwo]
    · intro k hk
      fin_cases k <;> norm_num [sampleTwo] at *
    · intro i
      rw [quad_square, sub_zero]
      exact sq_pos_of_ne_zero (location_neg i).ne
  by_cases h1 : j = 1
  · subst j
    apply anchor_of (z := sampleTwo fun t => (t - 1) ^ 2)
    · norm_num [sampleTwo]
    · intro k hk
      fin_cases k <;> norm_num [sampleTwo] at *
    · intro i
      rw [quad_square]
      exact sq_pos_of_ne_zero (sub_ne_zero.mpr ((location_neg i).trans one_pos).ne)
  let w : Z := fun k => if k = j then 0 else if k = 0 ∨ k = 1 then 1 else 1 / 3
  apply anchor_of (z := w)
  · simp [w]
  · intro k hk
    simp only [w, ite_eq_right hk]
    split <;> norm_num
  · intro i
    have he : lastFour w = 1 := by
      fin_cases j <;> norm_num [lastFour, w] at *
    rw [quad, he]
    have hw0 : w 0 = 1 := by simp [w, Ne.symm h0]
    have hw1 : w 1 = 1 := by simp [w, Ne.symm h1]
    rw [hw0, hw1]
    ring_nf
    exact one_pos

theorem singleton (s : Word r) (a : Index r) : Exposes (base r) s {a} := by
  cases a with
  | inl i =>
    cases i using Fin.cases with
    | zero => exact first s
    | succ i => exact middle s i
  | inr j => exact anchor s j

theorem vertices (r : ℕ) : ∀ᶠ P in 𝓝 (base r), ∀ s, Exposes P s ∅ :=
  eventually_all.mpr fun s => (strict s).stable_empty

theorem edges (r : ℕ) : ∀ᶠ P in 𝓝 (base r), ∀ s i, Exposes P s {i} :=
  eventually_all.mpr fun s => eventually_all.mpr fun i => (singleton s i).stable_single (strict s)

end Quadratic

end Cubical.ConeSeven.AKN

end
end Papers.arxiv_2612_40165
