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

public import Papers.arxiv_2612_40165.ConeSeven.Recurrence

@[expose] public section

namespace Papers.arxiv_2612_40165

/-!
# Interpolation for the two deformed-cube families

The interior chain nodes are the negative integers from `-r` through
`-1`. Quadratics are sampled at `0,1,2` and quartics at `0,1,2,3,4`.
We split the final sample across the remaining anchors. The identities
below check the actual row coefficients, including the split sample.
-/

open Set Cubical.ConeSeven

noncomputable section

namespace Cubical.ConeSeven.AKN

variable {r : ℕ}

/-- An integer interpolation node shifted to the left of the anchors. -/
def node (r k : ℕ) : ℝ := (k : ℝ) - (r + 1 : ℝ)

/-- The negative node attached to one recurrence row. -/
def location (i : Fin r) : ℝ := node r (i.val + 1)

theorem location_neg (i : Fin r) : location i < 0 := by
  rw [location, node, sub_neg]
  exact_mod_cast Nat.succ_lt_succ i.isLt

theorem location_injective (r : ℕ) : Function.Injective (location (r := r)) := by
  intro i j h
  rw [location, location, node, node, sub_left_inj] at h
  exact Fin.ext (Nat.succ.inj (by exact_mod_cast h))

theorem node_step (r k : ℕ) : node r (k + 1) = node r k + 1 := by
  simp only [node, Nat.cast_add, Nat.cast_one]
  ring

@[simp] theorem node_first (r : ℕ) : node r (r + 1) = 0 := by simp [node]

@[simp] theorem node_second (r : ℕ) : node r (r + 2) = 1 := by
  rw [node_step, node_first, zero_add]

@[simp] theorem node_third (r : ℕ) : node r (r + 3) = 2 := by
  rw [node_step, node_second]
  norm_num

@[simp] theorem base_first (p : Rows r) (s : Word r) (x : ℝ) (z : Z) :
    value (0, p) s (vector x z) (.inl 0) = x := rfl

theorem base_middle (p : Rows r) (s : Word r) (x : ℝ) (z : Z) (i : Fin r) :
    value (0, p) s (vector x z) (.inl i.succ) = p i ⬝ᵥ z := by
  rw [value_step, tail_vector]
  simp

/-- Combined weight of the last four anchors. -/
def lastFour (z : Z) : ℝ := z 2 + z 3 + z 4 + z 5

/-- Quadratic interpolant with values from the three groups of anchors. -/
def quad (z : Z) (x : ℝ) : ℝ :=
  (x - 1) * (x - 2) / 2 * z 0 - x * (x - 2) * z 1 + x * (x - 1) / 2 * lastFour z

/-- Lagrange coefficients for three interpolation nodes. -/
def quadraticRows (r : ℕ) : Rows r := fun i =>
  let x := location i
  let c := x * (x - 1) / 2
  ![(x - 1) * (x - 2) / 2, -(x * (x - 2)), c, c, c, c]

theorem quadratic_dot (i : Fin r) (z : Z) :
    quadraticRows r i ⬝ᵥ z = quad z (location i) := by
  simp [dotProduct, quadraticRows, Fin.sum_univ_succ, quad, lastFour]
  ring

@[simp] theorem quad_zero (z : Z) : quad z 0 = z 0 := by norm_num [quad]
@[simp] theorem quad_one (z : Z) : quad z 1 = z 1 := by norm_num [quad]
@[simp] theorem quad_two (z : Z) : quad z 2 = lastFour z := by norm_num [quad]

/-- Distribute the third sample equally over the last four anchors. -/
def sampleTwo (q : ℝ → ℝ) : Z := ![q 0, q 1, q 2 / 4, q 2 / 4, q 2 / 4, q 2 / 4]

theorem quad_const (x : ℝ) : quad (sampleTwo fun _ => 1) x = 1 := by
  simp [quad, sampleTwo, lastFour]
  ring

theorem quad_square (x a : ℝ) :
    quad (sampleTwo fun t => (t - a) ^ 2) x = (x - a) ^ 2 := by
  simp [quad, sampleTwo, lastFour]
  ring

/-- Three-point interpolation, also used to rule out distant zero pairs. -/
theorem quad_shift (z : Z) (x a : ℝ) :
    quad z (x - a) = a * (a + 1) / 2 * quad z (x - 1) +
      (1 - a ^ 2) * quad z x + a * (a - 1) / 2 * quad z (x + 1) := by
  unfold quad
  ring

/-- Lagrange coefficients for five interpolation nodes. -/
def quarticRows (r : ℕ) : Rows r := fun i =>
  let x := location i
  let c := x * (x - 1) * (x - 2) * (x - 3) / 24
  ![(x - 1) * (x - 2) * (x - 3) * (x - 4) / 24,
    -(x * (x - 2) * (x - 3) * (x - 4)) / 6,
    x * (x - 1) * (x - 3) * (x - 4) / 4,
    -(x * (x - 1) * (x - 2) * (x - 4)) / 6, c, c]

/-- Distribute the fifth sample equally over the last two anchors. -/
def sampleFour (q : ℝ → ℝ) : Z := ![q 0, q 1, q 2, q 3, q 4 / 2, q 4 / 2]

theorem quartic_const (i : Fin r) :
    quarticRows r i ⬝ᵥ sampleFour (fun _ => 1) = 1 := by
  simp [dotProduct, Fin.sum_univ_succ, quarticRows, sampleFour]
  ring

theorem quartic_pair (i : Fin r) (a b : ℝ) :
    quarticRows r i ⬝ᵥ sampleFour (fun t => (t - a) ^ 2 * (t - b) ^ 2) =
      (location i - a) ^ 2 * (location i - b) ^ 2 := by
  simp [dotProduct, Fin.sum_univ_succ, quarticRows, sampleFour]
  ring

end Cubical.ConeSeven.AKN

end
end Papers.arxiv_2612_40165
