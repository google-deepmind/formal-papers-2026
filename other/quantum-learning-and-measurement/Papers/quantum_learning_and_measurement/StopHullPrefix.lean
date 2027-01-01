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

public import Papers.quantum_learning_and_measurement.StopHullWeight
public import Papers.quantum_learning_and_measurement.StopHullGrouped

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Fisher bound for jointly normalized prefix effects

The triangle inequality is applied to the common derivative vector,
with one component per slot. The prefix specialization uses the exact
law of the stopping duration, retaining every other observed outcome.
-/

open Matrix Phase Finset
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator

noncomputable section
namespace QuantumLearning.StopHull.Tester
open WordFamily StopTail

section Family
variable {ι Ω : Type} {n : ι → Type} [DecidableEq ι]
  [∀ i, Fintype (n i)] [∀ i, DecidableEq (n i)]
  {R : Ω → Type} [Fintype Ω] [∀ w, Fintype (R w)]
  {slots : Ω → Finset ι} {S : Stream.Spaces n} {s : ι → ℝ}
  {X D : ∀ i, Mat (n i)} {J : Finset ι}
  {H : ∀ w, R w → Mat (Row n (slots w))}

theorem family_bound (h : Test slots S H) (hj : ∀ w, slots w ⊆ J)
    (L : ∀ i, Lift (S i) (X i) (D i) (s i)) :
    fisher slots H X D ≤ (∑ i ∈ J, s i * √(reach slots H X i)) ^ 2 := by
  obtain ⟨B,hb⟩ := factors h.total_psd
  let V := fun i => (L i).V
  let U := fun i => (L i).U
  have hd := h.derivative_bound (V := V) (U := U) (fun i => (L i).factor)
    (fun i => (L i).tangent) hb
  rw [deriv_sum hj] at hd
  have he : 2 * ‖∑ i ∈ J, component slots B V U i‖ ≤ ∑ i ∈ J, s i * √(reach slots H X i) := by
    apply le_trans (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by norm_num))
    rw [Finset.mul_sum]
    exact sum_le_sum fun i _ => component_bound h hb L i
  apply hd.trans
  rw [show (4 : ℝ) = 2^2 by norm_num, ← mul_pow]
  exact pow_le_pow_left₀ (by positivity) he 2

theorem family_information (h : Test slots S H) (hj : ∀ w, slots w ⊆ J)
    {f : ℝ → ∀ i, Mat (n i)} {t : ℝ} (hf : ∀ i, HasDerivAt (fun x => f x i) (D i) t)
    (L : ∀ i, Lift (S i) (f t i) (D i) (s i)) :
    information slots H f t ≤ (∑ i ∈ J, s i * √(reach slots H (f t) i)) ^ 2 := by
  rw [h.information_eq (fun i => (L i).physical) hf]
  exact family_bound h hj L

end Family

variable {m : ℕ} {g : Grid m} {n : ℕ → Type} [∀ i, Fintype (n i)]
  {R : Fin m → Type} [∀ w, Fintype (R w)]

/-- `calls` is given by `range (g.b (j.val + 1))`. -/
def calls (g : Grid m) (j : Fin m) := range (g.b (j.val + 1))

/-- `duration` is given by `if hj : j < m then weight (calls g) H X ⟨j,hj⟩ else 0`. -/
def duration (g : Grid m) (H : ∀ w, R w → Mat (Row n (calls g w)))
    (X : ∀ i, Mat (n i)) (j : ℕ) :=
  if hj : j < m then weight (calls g) H X ⟨j,hj⟩ else 0

variable {H : ∀ w, R w → Mat (Row n (calls g w))}
  {X D : ∀ i, Mat (n i)} {S : Stream.Spaces n} {s : ℕ → ℝ}

theorem reach_eq (g : Grid m) (H : ∀ w, R w → Mat (Row n (calls g w)))
    (X : ∀ i, Mat (n i)) (i : ℕ) :
    reach (calls g) H X i = callTail g (duration g H X) i := by
  rw [reach,callTail,← Fin.sum_univ_eq_sum_range]
  simp [duration,calls]

variable [∀ i, DecidableEq (n i)]

theorem duration_law (h : Test (calls g) S H) (hx : ∀ i, proc (S i) (X i)) :
    IsLaw m (duration g H X) := by
  constructor
  · intro i hi
    rw [duration,dite_eq_left hi]
    exact weight_nonneg h hx _
  · rw [← Fin.sum_univ_eq_sum_range]
    simpa only [duration,dite_eq_left (Fin.isLt _),Fin.eta,weight] using h.mass hx

theorem prefix_information (h : Test (calls g) S H)
    {f : ℝ → ∀ i, Mat (n i)} {t : ℝ} (hf : ∀ i, HasDerivAt (fun x => f x i) (D i) t)
    (L : ∀ i, Lift (S i) (f t i) (D i) (s i)) :
    information (calls g) H f t ≤ response m (cumulative g s) (duration g H (f t)) ^ 2 := by
  have hj (w : Fin m) : calls g w ⊆ range (g.b m) :=
    range_mono (duration_mono g w.isLt le_rfl)
  have hb := family_information h hj hf L
  rw [grouped_response]
  simpa only [reach_eq] using hb

/-- The rational optimizer bounds every such matrix tester with real probabilities. -/
theorem prefix_bellman (h : Test (calls g) S H)
    {f : ℝ → ∀ i, Mat (n i)} {t : ℝ} (hf : ∀ i, HasDerivAt (fun x => f x i) (D i) t)
    {w : ℕ → ℚ} (L : ∀ i, Lift (S i) (f t i) (D i) (embed w i)) (B : ℕ → ℚ) :
    information (calls g) H f t + (∑ i ∈ range m, duration g H (f t) i * embed B (i+1)) ≤
      ((solve (cumulative g w) B m).value : ℝ) := by
  have hq := duration_law h (fun i => (L i).physical)
  have hw (i) (_ : i < g.b m) : 0 ≤ w i := Rat.cast_nonneg.mp (L i).nonneg
  have hc := rational_correct (cumulative_zero g w) (cumulative_mono g w hw) B hq.pos
  have hu := hc.upper _ hq
  rw [objective,cumulative_embed] at hu
  exact (add_le_add_left (prefix_information h hf L) _).trans hu


end QuantumLearning.StopHull.Tester
end

end Papers.quantum_learning_and_measurement
