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

public import Papers.quantum_learning_and_measurement.LearnBridgeLineBefore

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Earlier evolution and its first variation at the latest added time
-/

open MeasureTheory Filter Finset
open scoped ENNReal Topology ComplexConjugate Real
noncomputable section
namespace QuantumLearning.Stationary

namespace Lines
namespace Expansion

open Wick
variable {ι Y : Type} [MeasurableSpace Y] {i : ι} {q t s a b B C : ℝ}
  {f g : List (Stamp ι) → ℂ} {c d : ℝ → ℝ} {k r : ℕ} {l : List (Stamp ι)}
open QuantumLearning.Control.Volterra
open QuantumLearning.Control.Probe (Op)
open QuantumLearning.Control.Series (bound bound_sum)
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {F : ℝ → Op H} {G : ℝ}

open Wick.Receiver (stock)
variable [Fintype ι] (R : Receiver ι H G)

/-- `directed` is given by `(c t:ℂ) • R.factor (some (true,i)) t`. -/
def directed (i : ι) (c : ℝ → ℝ) (t : ℝ) : Op H :=
  (c t:ℂ) • R.factor (some (true,i)) t

theorem generator (i : ι) (hc : Envelope c a) : Generator (directed R i c) a where
  measurable := (Complex.continuous_ofReal.comp_stronglyMeasurable hc.strong).smul
    (R.factor_strong _)
  limited t := by
    rw [directed,norm_smul,Complex.norm_real,Real.norm_eq_abs]
    exact (mul_le_of_le_one_right (abs_nonneg _) (R.factor_bound _ _)).trans (hc.bound t)

theorem factor_star (i : ι) (t : ℝ) : star (R.factor (some (true,i)) t) =
    R.factor (some (false,i)) t := by
  rw [Receiver.factor,Receiver.factor,star_smul,(R.hermitian i t).star_eq]
  simp

theorem directed_star (i : ι) (c : ℝ → ℝ) (t : ℝ) :
    star (directed R i c t) = (c t:ℂ) • R.factor (some (false,i)) t := by
  rw [directed,star_smul,factor_star,Complex.star_def,Complex.conj_ofReal]

theorem directed_skew (i : ι) (c : ℝ → ℝ) : Skew (directed R i c) := by
  intro t
  rw [directed_star,directed]
  simp [Receiver.factor]

/-- `face` is given by `inner ℂ R.input ((star (evolve F 0 t) * R.product (stock l) * evolve F 0
t) R.input)`. -/
def face (F : ℝ → Op H) (t : ℝ) (l : List (Stamp ι)) :=
  inner ℂ R.input ((star (evolve F 0 t) * R.product (stock l) * evolve F 0 t) R.input)

/-- `project` is given by `(innerSL ℂ R.input).comp (ContinuousLinearMap.apply ℂ H R.input)`. -/
def project : Op H →L[ℂ] ℂ :=
  (innerSL ℂ R.input).comp (ContinuousLinearMap.apply ℂ H R.input)

theorem project_eq (X : Op H) : project R X = inner ℂ R.input (X R.input) := rfl

theorem face_bound (hf : Generator F a) (hs : Skew F) (hq : 0 ≤ q)
    (l : List (Stamp ι)) : ‖face R F q l‖ ≤ 1 := by
  have hu := hf.evolve_norm hs hq
  have hv : ‖star (evolve F 0 q)‖ ≤ 1 := by rwa [norm_star]
  exact (norm_inner_le_norm _ _).trans ((mul_le_of_le_one_left (norm_nonneg _) R.initial).trans
    (R.applied (Receiver.multiply (Receiver.multiply hv (R.product_bound _)) hu)))

theorem earlier_flux (i : ι) (c : ℝ → ℝ) (hl : Ahead q l)
    (ht : t ∈ Set.Ico 0 q) (hq : q ≤ 1) :
    project R (fluxAt (directed R i c) (R.product (stock l)) t) =
      act i c t (face R (directed R i c) t) l := by
  let U := evolve (directed R i c) 0 t
  change project R (star U *
    (star (directed R i c t) * R.product (stock l) +
      R.product (stock l) * directed R i c t) * U) = _
  rw [directed_star,directed]
  simp only [smul_mul_assoc,mul_smul_comm,mul_add,add_mul,map_add,map_smul,smul_eq_mul,
    act,face,hl.left ht hq,hl.right ht hq,Receiver.product_append,
    Receiver.product_cons,show R.product [] = 1 from rfl,mul_one,mul_assoc,project_eq,U]
  rfl

theorem face_integral (i : ι) (hc : Envelope c a) (hl : Ahead q l)
    (hq : q ∈ Set.Icc (0 : ℝ) 1) :
    face R (directed R i c) q l = R.word l + ∫ t in Set.Ico 0 q,
      act i c t (face R (directed R i c) t) l := by
  let O := R.product (stock l)
  let F := directed R i c
  have he := heisenberg (generator R i hc) O hq.1
  change project R (star (evolve F 0 q) * O * evolve F 0 q) =
    project R O + _
  rw [he,map_add,← (project R).integral_comp_comm (flux_int (generator R i hc) O q)]
  exact congrArg (project R O + ·)
    (setIntegral_congr_fun measurableSet_Ico fun _ ht => earlier_flux R i c hl ht hq.2)

theorem face_int (i : ι) (hc : Envelope c a) (hl : Ahead q l) (hq : q ≤ 1) :
    IntegrableOn (fun t => act i c t (face R (directed R i c) t) l) (Set.Ico 0 q) := by
  exact ((project R).integrable_comp (flux_int (generator R i hc) (R.product (stock l)) q)).congr
    ((ae_restrict_mem measurableSet_Ico).mono fun _ ht => earlier_flux R i c hl ht hq)


end Expansion
end Lines
end QuantumLearning.Stationary
end

end Papers.quantum_learning_and_measurement
