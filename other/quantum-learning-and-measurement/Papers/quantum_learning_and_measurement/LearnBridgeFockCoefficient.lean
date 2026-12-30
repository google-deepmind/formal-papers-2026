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

public import Papers.quantum_learning_and_measurement.LearnBridgeFockCube

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Equality of Volterra coefficients with the normalized cube integrals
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

theorem full_push (h : Tested f B) (l : List (Stamp ι)) :
    push R 1 f l = ∑ v : Slot ι, (R.strength v.2 : ℂ) *
      ∫ s, f (atTime v s :: l) ∂single := by
  change (∫ s, ∑ v : Slot ι, (R.strength v.2 : ℂ) * f (atTime v s::l) ∂single) = _
  rw [integral_finsetSum _ (fun v _ => (inserted_int h v l).const_mul _)]
  simp only [integral_const_mul]

theorem cell_push (h : Tested f B) (u : Row (Slot ι) k) (l : List (Stamp ι)) :
    cell u (push R 1 f) l =
      ∑ v : Slot ι, (R.strength v.2 : ℂ) * cell (Fin.cons v u) f l := by
  rw [cell]
  simp_rw [full_push R h,cell_step h]
  rw [integral_finsetSum _ (fun v _ => (cell_outer h u v l).const_mul _)]
  simp only [integral_const_mul]

theorem all_cells (h : Tested f B) (l : List (Stamp ι)) (k : ℕ) :
    (∑ u : Row (Slot ι) k, R.sizes u * cell u f l) = layer R 1 f k l := by
  induction k generalizing f B with
  | zero => simp [Receiver.sizes,cell,stamps,layer]
  | succ k ih =>
    have hf (F : List (Stamp ι) → ℂ) :
        layer R 1 F (k+1) = layer R 1 (push R 1 F) k := by
      clear ih
      induction k with
      | zero => rfl
      | succ k hk => exact congrArg (push R 1) hk
    let e : Slot ι × Row (Slot ι) k ≃ Row (Slot ι) (k+1) := Fin.consEquiv (fun _ => Slot ι)
    rw [hf,← ih (push_test R h ⟨zero_le_one,le_rfl⟩),← e.sum_comp,Fintype.sum_prod_type,
      sum_comm]
    refine sum_congr rfl fun u _ => ?_
    rw [cell_push R h,mul_sum]
    refine sum_congr rfl fun v _ => ?_
    change R.sizes (Fin.cons v u) * cell (Fin.cons v u) f l = _
    rw [Receiver.sizes,Fin.prod_univ_succ]
    simp only [Fin.cons_zero,Fin.cons_succ,Receiver.sizes]
    ring

theorem cube_formula (h : Tested f B) (k : ℕ) :
    coefficient R 1 f k [] = (k.factorial : ℂ)⁻¹ *
      ∑ u : Row (Slot ι) k, R.sizes u * ∫ t, f (stamps u t) ∂cube k := by
  simp only [coefficient,← all_cells R h,cell,List.append_nil,div_eq_inv_mul]


end Dyson
end Boson
end QuantumLearning.Stationary
end

end Papers.quantum_learning_and_measurement
