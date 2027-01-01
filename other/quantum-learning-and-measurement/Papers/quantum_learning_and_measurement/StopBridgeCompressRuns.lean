/-
Copyright (c) 2026 Brian Mingus. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brian Mingus
-/

module
/- Source paper attribution (adapted work):
Brian Mingus, "Universal resource laws for quantum learning and measurement".
Copyright (c) 2026 Brian Mingus. https://doi.org/10.83249/73jk-ax37
Version 1, https://hexagonmath.org/2612.12543v1
Licensed under CC BY 4.0, https://creativecommons.org/licenses/by/4.0/
The paper is provided as is, without warranties, to the extent permitted by law.
See CC BY 4.0 Section 5, https://creativecommons.org/licenses/by/4.0/legalcode.en#s5
Modifications: I adapted the companion proofs to the Lean module system and the
Papers.quantum_learning_and_measurement namespace. See README.md for details.
Companion code (Apache 2.0): https://github.com/mingusb/quantum-learning-and-measurement
-/

public import Papers.quantum_learning_and_measurement.StopBridgeStretchConvex

@[expose] public section

namespace Papers.quantum_learning_and_measurement
open Matrix Finset Module
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate
  InnerProductSpace Kronecker
noncomputable section
namespace Phase.MemorySchedule
open Phase.VectorMemory

variable {p : ℕ}

namespace Timing

variable {α u v a b : ℝ} {k g s j : ℕ} {ls : List ℕ}

theorem longest_first (hα : 0 ≤ α) (h1 : α ≤ 1) (hu : 0 ≤ u)
    (hb : 0 < b) (ha : b ≤ a) :
    stretch α (stretch α u b) a ≤ stretch α (stretch α u a) b := by
  have ha' := hb.trans_le ha
  apply (sq_le_sq₀ (stretch_nonneg _ _ _) (stretch_nonneg _ _ _)).mp
  rw [stretch_sq hα (stretch_nonneg _ _ _) ha'.le,
    stretch_sq hα (stretch_nonneg _ _ _) hb.le,stretch_sq hα hu hb.le,stretch_sq hα hu ha'.le]
  linarith only [mul_le_mul_of_nonneg_left (stretch_chord hα h1 hu hb.le ha) hα]

/-- `gap` is given by `a - α*(stretch α u a-u)`. -/
def gap (α u a : ℝ) := a - α*(stretch α u a-u)

theorem gap_nonneg (hα : 0 ≤ α) (h1 : α ≤ 1) (hu : 0 ≤ u)
    (ha : 0 ≤ a) : 0 ≤ gap α u a := by
  unfold gap
  linarith only [mul_le_mul_of_nonneg_left (stretch_upper hα h1 hu ha) hα,
    mul_le_of_le_one_left ha h1]

theorem gap_ratio (hα : 0 ≤ α) (h1 : α ≤ 1) (hu : 0 ≤ u)
    (ha : 0 ≤ a) (hb : a ≤ b) : a*gap α u b ≤ b*gap α u a := by
  unfold gap
  linarith only [mul_le_mul_of_nonneg_left (stretch_chord hα h1 hu ha hb) hα]

theorem stretch_pair (hα : 0 ≤ α) (hu : 0 ≤ u) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    stretch α (stretch α u a) b ^ 2 = stretch α u (a+b) ^ 2 - 2*b*gap α u a := by
  rw [stretch_sq hα (stretch_nonneg _ _ _) hb,stretch_sq hα hu ha,
    stretch_sq hα hu (add_nonneg ha hb),gap]
  ring

theorem compress_pair (hα : 0 ≤ α) (h1 : α ≤ 1) (hu : 0 ≤ u)
    (ha : 1 ≤ a) (hb : 1 ≤ b) :
    stretch α (stretch α u a) b ≤ stretch α (stretch α u (a+b-1)) 1 := by
  have ha' := zero_lt_one.trans_le ha
  have hb' := zero_lt_one.trans_le hb
  have hd : a ≤ a+b-1 := by linarith only [hb]
  have he : a+b-1 ≤ a*b := by nlinarith only [mul_nonneg (sub_nonneg.mpr ha) (sub_nonneg.mpr hb)]
  have hh := (gap_ratio hα h1 hu ha'.le hd).trans
    (mul_le_mul_of_nonneg_right he (gap_nonneg hα h1 hu ha'.le))
  rw [mul_assoc] at hh
  have hg := (mul_le_mul_iff_right₀ ha').mp hh
  apply (sq_le_sq₀ (stretch_nonneg _ _ _) (stretch_nonneg _ _ _)).mp
  rw [stretch_pair hα hu ha'.le hb'.le,stretch_pair hα hu (ha'.le.trans hd) zero_le_one,
    sub_add_cancel]
  linarith only [hg]

/-- `walk` is given by `flow α u (ls.map (fun j => (j:ℝ)+1))`. -/
def walk (α u : ℝ) (ls : List ℕ) := flow α u (ls.map (fun j => (j:ℝ)+1))

@[simp] theorem walk_nil (α u : ℝ) : walk α u [] = u := rfl
theorem walk_cons (α u : ℝ) (g : ℕ) (ls : List ℕ) :
    walk α u (g::ls) = walk α (stretch α u (g+1)) ls := rfl

theorem walk_mono (hα : 0 ≤ α) (hu : 0 ≤ u) (hv : u ≤ v) (ls : List ℕ) :
    walk α u ls ≤ walk α v ls := by
  induction ls generalizing u v with
  | nil => exact hv
  | cons a ls ih =>
    rw [walk_cons,walk_cons]
    exact ih (stretch_nonneg _ _ _) (stretch_mono hα hu (by positivity) hv)

theorem pack (hα : 0 ≤ α) (h1 : α ≤ 1) (hu : 0 ≤ u) (g : ℕ) (ls : List ℕ) :
    walk α u (g::ls) ≤ walk α u ((g+ls.sum)::List.replicate ls.length 0) := by
  induction ls generalizing u g with
  | nil => simp
  | cons a ls ih =>
    rw [walk_cons]
    refine (ih (stretch_nonneg _ _ _) a).trans ?_
    rw [List.length_cons,List.replicate_succ,List.sum_cons,walk_cons,walk_cons,walk_cons]
    apply walk_mono hα (stretch_nonneg _ _ _)
    have he := compress_pair hα h1 hu (le_add_of_nonneg_left (Nat.cast_nonneg g))
      (le_add_of_nonneg_left (Nat.cast_nonneg (a+ls.sum)))
    rw [show (g:ℝ)+1+(((a+ls.sum : ℕ) : ℝ)+1)-1 = ((g+(a+ls.sum):ℕ):ℝ)+1 by
      push_cast; ring] at he
    simpa only [Nat.cast_zero,zero_add] using he

end Timing
end Phase.MemorySchedule
end

end Papers.quantum_learning_and_measurement
