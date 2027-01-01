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

public import Papers.quantum_learning_and_measurement.StopBridgeProfile

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Classical alternatives at a common time

Different recorded settings give disjoint components of the amplitude
derivative. The total probability of using one of those settings is at
most one. Neither fact requires a fixed ordering of the tester.
-/

open Matrix Phase Phase.Metrology Finset
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate Kronecker

noncomputable section
namespace QuantumLearning.StopBridge


namespace Exclusive

open WordFamily StopHull.Tester

variable {ι Ω : Type} [DecidableEq ι] {A : Finset ι}
  {slots : Ω → Finset ι}

/-- `Alternatives` is given by `∀ w, ∀ i ∈ A, ∀ j ∈ A, i ∈ slots w → j ∈ slots w → i = j`. -/
def Alternatives (slots : Ω → Finset ι) (A : Finset ι) :=
  ∀ w, ∀ i ∈ A, ∀ j ∈ A, i ∈ slots w → j ∈ slots w → i = j

omit [DecidableEq ι] in
theorem Alternatives.norm_square (h : Alternatives slots A) (w : Ω)
    {f : ι → ℂ} (hf : ∀ i, i ∉ slots w → f i = 0) :
    ‖∑ i ∈ A, f i‖ ^ 2 = ∑ i ∈ A, ‖f i‖ ^ 2 := by
  classical
  by_cases he : ∃ i ∈ A, i ∈ slots w
  · obtain ⟨i,hi,hw⟩ := he
    have hz (j) (hj : j ∈ A) (hne : j ≠ i) : f j = 0 :=
      hf j fun h' => hne (h w j hj i hi h' hw)
    rw [sum_eq_single_of_mem i hi hz, sum_eq_single_of_mem i hi]
    exact fun j hj hne => by rw [hz j hj hne,norm_zero]; norm_num
  · have hz : ∀ i ∈ A, f i = 0 := fun i hi => hf i fun h' => he ⟨i,hi,h'⟩
    rw [sum_eq_zero hz, sum_eq_zero (f := fun i => ‖f i‖ ^ 2)]
    · simp
    intro i hi
    simp [hz i hi]

theorem Alternatives.sum_le (h : Alternatives slots A) (w : Ω) {p : ℝ} (hp : 0 ≤ p) :
    (∑ i ∈ A, if i ∈ slots w then p else 0) ≤ p := by
  by_cases he : ∃ i ∈ A, i ∈ slots w
  · obtain ⟨i,hi,hw⟩ := he
    rw [sum_eq_single_of_mem i hi, ite_eq_left hw]
    exact fun j hj hne => ite_eq_right fun h' => hne (h w j hj i hi h' hw)
  · rw [sum_eq_zero]
    · exact hp
    exact fun i hi => ite_eq_right fun h' => he ⟨i,hi,h'⟩

variable {n : ι → Type} [Fintype Ω] [∀ i, Fintype (n i)]

theorem Alternatives.orthogonal (h : Alternatives slots A)
    (B : ∀ w, Mat (Row n (slots w))) (V U : ∀ i, Mat (n i)) :
    ‖∑ i ∈ A, component slots B V U i‖ ^ 2 = ∑ i ∈ A, ‖component slots B V U i‖ ^ 2 := by
  simp only [EuclideanSpace.norm_sq_eq, WithLp.ofLp_sum, Finset.sum_apply]
  rw [sum_comm (s := A)]
  refine sum_congr rfl fun x _ => ?_
  apply h.norm_square x.1
  intro i hi
  simp [component,WordFamily.pack,insertAt,hi]

variable [∀ i, DecidableEq (n i)] {R : Ω → Type} [∀ w, Fintype (R w)]
  {S : Stream.Spaces n} {H : ∀ w, R w → Mat (Row n (slots w))}
  {X D : ∀ i, Mat (n i)} {s : ι → ℝ}

theorem Alternatives.reach_le (h : Alternatives slots A) (hh : Test slots S H)
    (hx : ∀ i, proc (S i) (X i)) : (∑ i ∈ A, reach slots H X i) ≤ 1 := by
  unfold reach
  rw [sum_comm]
  exact (sum_le_sum fun w _ => h.sum_le w (weight_nonneg hh hx w)).trans_eq (hh.mass hx)

theorem Alternatives.group_bound (h : Alternatives slots A) (hh : Test slots S H)
    {B : ∀ w, Mat (Row n (slots w))} (hb : ∀ w, (B w)ᴴ * B w = ∑ y, H w y)
    (L : ∀ i, Lift (S i) (X i) (D i) (s i)) {d : ℝ} (hd : 0 ≤ d)
    (hle : ∀ i ∈ A, s i ≤ d) :
    2 * ‖∑ i ∈ A, component slots B (fun i => (L i).V) (fun i => (L i).U) i‖ ≤ d := by
  have hx (i) := (L i).physical
  apply le_of_sq_le_sq _ hd
  rw [mul_pow,h.orthogonal]
  have hm := h.reach_le hh hx
  calc
    _ ≤ 2 ^ 2 * ∑ i ∈ A, reach slots H X i * (d^2/4) := by
      refine mul_le_mul_of_nonneg_left (sum_le_sum fun i hi => ?_) (by norm_num)
      have hsq := component_sq (Y := fun j => (L j).Y) (V := fun j => (L j).V)
        (U := fun j => (L j).U) (j := i) (s := s) hh hb hx (L i).majorant
        (fun j => (L j).factor) (L i).bounded
      exact hsq.trans (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
        (pow_le_pow_left₀ (L i).nonneg (hle i hi) 2) (by norm_num)) (reach_nonneg hh hx i))
    _ ≤ _ := by
      rw [← sum_mul]
      nlinarith only [mul_le_mul_of_nonneg_right hm (sq_nonneg d)]

end Exclusive
end QuantumLearning.StopBridge
end

end Papers.quantum_learning_and_measurement
