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

public import Papers.quantum_learning_and_measurement.StopFilterDeriv

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Information of all stopping records

The likelihood in the Fisher formula is the actual ordered experiment
evaluated on a line in parameter space.  All early endings are summed,
and a record of zero nominal probability contributes zero.
-/

open Finset
noncomputable section
namespace QuantumLearning.StopFilter

open StopTail

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {n j t : ℕ} {q : ℕ → ℝ} {φ : ℕ → E → ℝ} {A : ℕ → E →L[ℝ] ℝ}

/-- `contribution` is given by `if 0 < f 0 then deriv f 0 ^ 2 / f 0 else 0`. -/
def contribution (f : ℝ → ℝ) : ℝ := if 0 < f 0 then deriv f 0 ^ 2 / f 0 else 0

/-- `information` is given by `∑ r, contribution (P r)`. -/
def information {Ω : Type*} [Fintype Ω] (P : Ω → ℝ → ℝ) : ℝ := ∑ r, contribution (P r)

/-- `along` is given by `f (x • v)`. -/
def along (v : E) (f : E → ℝ) (x : ℝ) : ℝ := f (x • v)

theorem along_deriv {f : E → ℝ} {D : E →L[ℝ] ℝ} (hd : HasFDerivAt f D 0) (v : E) :
    HasDerivAt (along v f) (D v) 0 := by
  have hv : HasDerivAt (fun x : ℝ => x • v) v 0 := by
    simpa using (hasDerivAt_id' (0 : ℝ)).smul_const v
  have hd' : HasFDerivAt f D ((0 : ℝ) • v) := by simpa using hd
  exact hd'.comp_hasDerivAt 0 hv

theorem early_information (h : Last n q t) (ha : AtOrigin n φ A) (hj : j < t) (v : E) :
    contribution (along v (early (tail n q) φ j)) = 0 := by
  rw [contribution, (along_deriv (early_deriv h ha hj) v).deriv]
  simp

theorem sign_sq (b : Bool) : sign b ^ 2 = 1 := by cases b <;> norm_num [sign]

theorem terminal_information (h : Last n q t) (ha : AtOrigin n φ A) (b : Bool) (v : E) :
    contribution (along v (terminal (tail n q) φ t b)) =
      (response (tail n q) A n v) ^ 2 / 2 := by
  have h₀ : along v (terminal (tail n q) φ t b) 0 = tail n q t / 2 := by
    simp [along, terminal_zero h ha]
  have hp := h.pos
  rw [contribution, h₀, ite_eq_left (by positivity),
    (along_deriv (terminal_deriv h ha b) v).deriv]
  change (sign b * √(tail n q t) / 2 * response (tail n q) A n v) ^ 2 /
    (tail n q t / 2) = _
  rw [mul_pow, div_pow, mul_pow, sign_sq, Real.sq_sqrt hp.le]
  field_simp

/-- Directional information of the unconditioned, normalized full record. -/
theorem full_information (h : Last n q t) (ha : AtOrigin n φ A) (v : E) :
    information (fun r => along v (law (tail n q) φ t r)) =
      (∑ i ∈ range n, A i v * √(tail n q i)) ^ 2 := by
  rw [information, Fintype.sum_sum_type, Fintype.sum_bool]
  have he : (∑ i : Fin t, contribution (along v (early (tail n q) φ i.val))) = 0 :=
    sum_eq_zero fun i _ => early_information h ha i.isLt v
  simp only [law, he, terminal_information h ha, response_at]
  ring

/-- Arbitrary real phase widths in a single parameter. -/
def gates (s : ℕ → ℝ) (j : ℕ) (x : ℝ) : ℝ := s j * x

theorem gates_origin (n : ℕ) (s : ℕ → ℝ) :
    AtOrigin n (gates s) (fun j => s j • ContinuousLinearMap.id ℝ ℝ) :=
  linear_origin n (fun j => s j • ContinuousLinearMap.id ℝ ℝ)

theorem scalar_information (h : Last n q t) (s : ℕ → ℝ) :
    information (law (tail n q) (gates s) t) =
      (∑ i ∈ range n, s i * √(tail n q i)) ^ 2 := by
  have he (f : ℝ → ℝ) : along (1 : ℝ) f = f := by ext; simp [along]
  simpa [he] using full_information h (gates_origin n s) 1

/-- Existence for every finite law, with gaps and trailing zeros allowed. -/
theorem attainment (hq : IsLaw n q) (s : ℕ → ℝ) :
    ∃ t, Last n q t ∧
      (∀ r x, 0 ≤ law (tail n q) (gates s) t r x) ∧
      (∀ x, ∑ r, law (tail n q) (gates s) t r x = 1) ∧
      (∀ j < n, (∑ r, if index r = j then law (tail n q) (gates s) t r 0 else 0) = q j) ∧
      information (law (tail n q) (gates s) t) =
        (∑ i ∈ range n, s i * √(tail n q i)) ^ 2 := by
  obtain ⟨t, ht⟩ := exists_last hq
  exact ⟨t, ht, nonneg _ _ _, normalized _ ht,
    fun _ hj => duration_zero ht (gates_origin n s) hj, scalar_information ht s⟩

theorem unit_information (h : Last n q t) :
    information (law (tail n q) (gates (fun _ => 1)) t) =
      (∑ i ∈ range n, √(tail n q i)) ^ 2 := by
  simpa using scalar_information h (fun _ => 1)

/-- The grid moment bound is saturated by a concrete normalized filter. -/
theorem sharp_filter (g : Grid n) {a : ℝ} (ha : 0 ≤ a) (hn : 0 < n) :
    ∃ t, Last n (g.atom a) t ∧
      information (law (tail n (g.atom a)) (gates g.width) t) =
        g.factor a * (g.second (g.atom a) + a * g.mean (g.atom a)) := by
  obtain ⟨hl, _, he⟩ := g.sharp ha hn
  obtain ⟨t, ht⟩ := exists_last hl
  exact ⟨t, ht, (scalar_information ht g.width).trans he⟩


end QuantumLearning.StopFilter
end

end Papers.quantum_learning_and_measurement
