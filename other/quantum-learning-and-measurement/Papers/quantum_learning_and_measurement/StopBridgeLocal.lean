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

public import Papers.quantum_learning_and_measurement.StopBridgeReadout

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# The normalized report of one stopped block

At an early ending the report is zero. The terminal sign is divided by
the nominal survival amplitude. Its variance is one and its derivative
is the survival-weighted sum for all parameter directions simultaneously.
-/

open Matrix Phase Phase.Metrology Finset
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate Kronecker

noncomputable section
namespace QuantumLearning.StopBridge

namespace Block
open StopTail Qubit

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable (b : Block E) (u : b.Controls) {q : ℕ → ℝ} {t : ℕ}

/-- `report` is given by `if i = t then StopFilter.sign y / √(q t) else 0`. -/
def report (q : ℕ → ℝ) (t : ℕ) (i : ℕ) (y : Bool) :=
  if i = t then StopFilter.sign y / √(q t) else 0

omit [FiniteDimensional ℝ E] in
theorem last_pos (h : StopFilter.Last b.count q t) : 0 < q t := h.final_mass.symm ▸ h.pos

theorem state_deriv (h : StopFilter.Last b.count q t) (i : Fin b.count) (v : E) :
    Jet (line v (b.state u q t i)) (q i)
      (if i.val = t then √(q t) * b.gain u q v else 0) :=
  b.emit_deriv u h i.isLt v

theorem prob_origin (h : StopFilter.Last b.count q t) (i : Fin b.count) (y : Bool) :
    b.prob u q t i y 0 = if i.val = t then q t / 2 else if y then q i else 0 := by
  have hj := b.state_deriv u h i 0
  have he : line (0 : E) (b.state u q t i) 0 = b.state u q t i 0 := by simp [line]
  by_cases hi : i.val = t
  · have hz := hj.sign_zero y
    rw [read,he,hi] at hz
    simpa only [prob,detector,ite_eq_left hi] using hz
  have hz := hj.mass_zero
  rw [mass_rp,he] at hz
  cases y
  · simp [prob,detector,hi,rp]
  simpa [prob,detector,hi] using hz

theorem prob_deriv (h : StopFilter.Last b.count q t) (i : Fin b.count) (y : Bool) (v : E) :
    HasDerivAt (line v (b.prob u q t i y))
      (if i.val = t then √(q t) * b.gain u q v * StopFilter.sign y / 2 else 0) 0 := by
  have hj := b.state_deriv u h i v
  by_cases hi : i.val = t
  · rw [ite_eq_left hi] at hj ⊢
    have hh := hj.sign_deriv y
    have he : line v (b.prob u q t i y) = read sign (line v (b.state u q t i)) y := by
      funext x
      simp only [line,prob,detector,ite_eq_left hi,read]
    rw [he]
    exact hh
  rw [ite_eq_right hi]
  rw [ite_eq_right hi] at hj
  refine (hasDerivAt_rp hj.deriv (detector t i y)).congr_deriv ?_
  simp [rp]

omit [FiniteDimensional ℝ E] in
theorem prob_smooth (h : StopFilter.Last b.count q t) (i : Fin b.count) (v : E) :
    Smooth (observe v (b.prob u q t i)) := by
  obtain ⟨C,_,he⟩ := b.filters u h
  have he' : b.output C i = b.state u q t i := funext (he i)
  have hr := b.output_regular C v i
  rw [he'] at hr
  exact ⟨fun y x => rp_nonneg ((detector_povm t i).positive y) (hr.psd x),
    fun y => (hasDerivAt_rp hr.diff.hasDerivAt (detector t i y)).differentiableAt⟩

theorem prob_duration (h : StopFilter.Last b.count q t) (i : Fin b.count) :
    ∑ y, b.prob u q t i y 0 = q i := by
  rw [Fintype.sum_bool,prob_origin b u h,prob_origin b u h]
  split
  · rename_i hi
    rw [hi]
    ring
  simp

theorem report_centered (h : StopFilter.Last b.count q t) (i : Fin b.count) :
    ∑ y, report q t i y * b.prob u q t i y 0 = 0 := by
  by_cases hi : i.val = t
  · simp [prob_origin b u h,report,hi,StopFilter.sign]
    ring
  simp [report,hi]

theorem report_second (h : StopFilter.Last b.count q t) :
    ∑ i : Fin b.count, ∑ y, report q t i y ^ 2 * b.prob u q t i y 0 = 1 := by
  have hp := b.last_pos h
  rw [sum_eq_single_of_mem (⟨t,h.lt⟩ : Fin b.count) (mem_univ _)]
  · simp only [Fintype.sum_bool,report,ite_true,div_pow,StopFilter.sign_sq,
      Real.sq_sqrt hp.le,prob_origin b u h]
    field_simp
    ring
  intro i _ hi
  have he : i.val ≠ t := fun e => hi (Fin.ext e)
  simp [report,he]

theorem report_deriv (h : StopFilter.Last b.count q t) (v : E) :
    ∑ i : Fin b.count, ∑ y, report q t i y * deriv (line v (b.prob u q t i y)) 0 = b.gain u q v :=
        by
  have hp := Real.sqrt_pos.mpr (b.last_pos h)
  rw [sum_eq_single_of_mem (⟨t,h.lt⟩ : Fin b.count) (mem_univ _)]
  · simp only [Fintype.sum_bool,report,ite_true,fun i y => (b.prob_deriv u h i y v).deriv]
    simp only [StopFilter.sign,Bool.false_eq_true,ite_true,ite_false]
    field_simp
    ring
  intro i _ hi
  have he : i.val ≠ t := fun e => hi (Fin.ext e)
  simp [report,he]


end Block
end QuantumLearning.StopBridge
end

end Papers.quantum_learning_and_measurement
