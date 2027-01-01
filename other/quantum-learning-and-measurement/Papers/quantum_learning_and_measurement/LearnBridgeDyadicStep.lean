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

public import Papers.quantum_learning_and_measurement.LearnBridgeBoxControl

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Dyadic subdivision charges, including the singular corner
-/

open MeasureTheory Filter Finset
open scoped ENNReal Topology ComplexConjugate Real
noncomputable section
namespace QuantumLearning.Stationary

variable {x y t s w v : ℝ} {m n : ℤ}
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  {a b c : ℝ} {I J : Set ℝ} {f g : ℝ → E}

open Bessel
namespace Dual

variable {p : ℕ} {d u r : ℝ} {q : ℤ → ℂ}
variable {F : ℝ → ℂ} {M : ℝ}
variable {θ : ℝ}
variable [CompleteSpace E]

namespace Data

variable (h : Data F f g p d M)

include h

theorem triangle_step (hu : 0 < u) (hx : 0 ≤ x) (hy : y ≤ 1)
    (hr : y - x = u ^ p) (ht : u ^ p ≤ 1 / 2) :
    cost F f g (triangle x y) ≤ cost F f g (triangle x ((x+y)/2)) +
      cost F f g (triangle ((x+y)/2) y) + 6*d*u*u^p := by
  have hd := h.hd
  have h₀ : 0 < u^p := pow_pos hu _
  obtain ⟨q,hF,-⟩ := h.series
  refine (triangle_split hF h.hf h.hg hx hy (l := (x+y)/2)
    ⟨by linarith,by linarith⟩).trans (add_le_add le_rfl ?_)
  refine (h.box hu hx (by linarith) le_rfl (by linarith) hy
    (by linarith) (by linarith) (by linarith)).trans ?_
  rw [hr]
  exact (div_le_div_of_nonneg_left (by positivity)
    (by norm_num : (0:ℝ) < 1/2) (by linarith : 1/2 ≤ 1-u^p)).trans_eq (by ring)

theorem corner_step (hu : 0 < u) (hr : r = u ^ p) (ht : r ≤ 1 / 2) :
    cost F f g (corner r) ≤ cost F f g (corner (r/2)) + 12*d*u := by
  have h₀ : 0 < r := hr.symm ▸ pow_pos hu p
  obtain ⟨q,hF,-⟩ := h.series
  have he : 3*d*u*u^p / (r/2) = 6*d*u := by
    rw [← hr]
    field_simp
    ring
  have h₁ := h.box (x := 0) (y := r) (s := 1-r) (t := 1-r/2) hu
    le_rfl h₀.le (by linarith) (by linarith) (by linarith)
    (by linarith) (by linarith) (by linarith)
  have h₂ := h.box (x := r/2) (y := r) (s := 1-r/2) (t := 1) hu
    (by linarith) (by linarith) (by linarith) (by linarith) le_rfl
    (by linarith) (by linarith) (by linarith)
  rw [sub_zero,sub_sub_cancel,he] at h₁
  rw [sub_sub_cancel,he] at h₂
  refine (corner_split hF h.hf h.hg h₀.le (by linarith)).trans ?_
  linarith


end Data
end Dual
end QuantumLearning.Stationary
end

end Papers.quantum_learning_and_measurement
