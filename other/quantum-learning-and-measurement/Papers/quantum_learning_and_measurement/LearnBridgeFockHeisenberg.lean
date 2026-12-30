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

public import Papers.quantum_learning_and_measurement.LearnBridgeFockRecurrence

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Actual Heisenberg evolution under the sum of all control channels
-/

open MeasureTheory Filter Finset
open scoped ENNReal Topology ComplexConjugate Real
noncomputable section
namespace QuantumLearning.Stationary
namespace Boson
namespace Dyson

open Wick
open QuantumLearning.Control.Volterra
open QuantumLearning.Control.Probe (Op)
open QuantumLearning.Control.Series (bound bound_sum)
open Lines.Expansion (subset_unit slice face face_bound fluxAt flux_int heisenberg Ahead)
variable {ι Y : Type} [Fintype ι] [MeasurableSpace Y] {q t s a b B C : ℝ}
  {f g : List (Stamp ι) → ℂ} {k r n : ℕ} {l : List (Stamp ι)}
  {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {M G : ℝ} (R : Receiver ι H G)

open Lines.Expansion (project project_eq factor_star)
open Wick.Receiver (stock)

/-- `directed` is given by `∑ i, (R.strength i:ℂ) • R.factor (some (true,i)) t`. -/
def directed (t : ℝ) : Op H :=
  ∑ i, (R.strength i:ℂ) • R.factor (some (true,i)) t

theorem generator : Generator (directed R) G where
  measurable := Finset.stronglyMeasurable_fun_sum _
    (fun i _ => (R.factor_strong (some (true,i))).const_smul (R.strength i : ℂ))
  limited t := (strength_budget R (fun i => R.factor (some (true,i)) t)
    zero_le_one (fun _ => R.factor_bound _ _)).trans_eq (mul_one _)

theorem directed_star (t : ℝ) :
    star (directed R t) = ∑ i, (R.strength i:ℂ) • R.factor (some (false,i)) t := by
  simp only [directed,star_sum,star_smul,factor_star,Complex.star_def,Complex.conj_ofReal]

theorem directed_skew : Skew (directed R) := by
  intro t
  rw [directed_star,directed]
  simp [Receiver.factor]

theorem earlier_flux (hl : Ahead q l) (ht : t ∈ Set.Ico 0 q) (hq : q ≤ 1) :
    project R (fluxAt (directed R) (R.product (stock l)) t) =
      act R t (face R (directed R) t) l := by
  let U := evolve (directed R) 0 t
  change project R (star U *
    (star (directed R t) * R.product (stock l) +
      R.product (stock l) * directed R t) * U) = _
  rw [directed_star,directed,act,Fintype.sum_prod_type,Fintype.sum_bool,add_comm]
  simp only [sum_mul,mul_sum,smul_mul_assoc,mul_smul_comm,mul_add,add_mul,map_add,map_sum,
    map_smul,smul_eq_mul,face,hl.left ht hq,hl.right ht hq,Receiver.product_append,
    Receiver.product_cons,show R.product [] = 1 from rfl,mul_one,mul_assoc,project_eq,U]
  rfl

theorem face_integral (hl : Ahead q l)
    (hq : q ∈ Set.Icc (0 : ℝ) 1) :
    face R (directed R) q l = R.word l + ∫ t in Set.Ico 0 q,
      act R t (face R (directed R) t) l := by
  let O := R.product (stock l)
  let F := directed R
  have he := heisenberg (generator R) O hq.1
  change project R (star (evolve F 0 q) * O * evolve F 0 q) =
    project R O + _
  rw [he,map_add,← (project R).integral_comp_comm (flux_int (generator R) O q)]
  exact congrArg (project R O + ·)
    (setIntegral_congr_fun measurableSet_Ico fun _ ht => earlier_flux R hl ht hq.2)

theorem face_int (hl : Ahead q l) (hq : q ≤ 1) :
    IntegrableOn (fun t => act R t (face R (directed R) t) l) (Set.Ico 0 q) := by
  exact ((project R).integrable_comp (flux_int (generator R) (R.product (stock l)) q)).congr
    ((ae_restrict_mem measurableSet_Ico).mono fun _ ht => earlier_flux R hl ht hq)



end Dyson
end Boson
end QuantumLearning.Stationary
end

end Papers.quantum_learning_and_measurement
