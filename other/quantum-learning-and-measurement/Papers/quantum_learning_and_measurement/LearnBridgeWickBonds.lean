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

public import Papers.quantum_learning_and_measurement.LearnBridgeWickList

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# A single pairing of arbitrarily many labelled contour positions
-/

open MeasureTheory Filter Finset
open scoped ENNReal Topology ComplexConjugate Real
noncomputable section
namespace QuantumLearning.Stationary

variable {x y t s w v : ℝ} {m n : ℤ}
variable {ι : Type} [Fintype ι] {M : ℝ}

namespace Wick
open QuantumLearning.Stationary.Dual

variable {G B C d : ℝ} {p : ℕ} {P Q : Spectrum ι M}
  {f g : List (Stamp ι) → ℂ} {l r : List (Stamp ι)}
variable {k N : ℕ}


/-- Abbreviation for `Row (Slot ι) (2*k)`. -/
abbrev Labels (ι : Type) (k : ℕ) := Row (Slot ι) (2*k)

/-- `bonds` in A single pairing of arbitrarily many labelled contour positions. -/
def bonds (P : Spectrum ι M) : (k : ℕ) → Labels ι k → Row ℝ (2*k) → ℂ
  | 0,_,_ => 1
  | k+1,u,t =>
    bond P (u 0) (u (Fin.succ (0 : Fin (2*k+1)))) (t 0,t (Fin.succ (0 : Fin (2*k+1)))) *
      bonds P k (fun i => u i.succ.succ) (fun i => t i.succ.succ)

theorem bonds_prepend (P : Spectrum ι M) (a : Slot ι × Slot ι) (z : Domain)
    (u : Labels ι k) (t : Row ℝ (2 * k)) :
    bonds P (k+1) (prepend a u) (prepend z t) =
      bond P a.1 a.2 z * bonds P k u t := by
  rw [bonds]
  simp only [prepend,Fin.cons_zero,Fin.cons_succ]

theorem bonds_strong (P : Spectrum ι M) (k : ℕ) (u : Labels ι k) :
    StronglyMeasurable (bonds P k u) := by
  induction k with
  | zero => exact stronglyMeasurable_const
  | succ k ih =>
    change StronglyMeasurable (fun t => bonds P (k+1) u t)
    simp only [bonds]
    exact ((bond_strong P _ _).comp_measurable
      ((measurable_pi_apply _).prodMk (measurable_pi_apply _))).mul
      ((ih _).comp_measurable (Measurable.of_eval fun i => measurable_pi_apply i.succ.succ))

theorem bonds_bound (P : Spectrum ι M) (k : ℕ) (u : Labels ι k) (t : Row ℝ (2 * k)) :
    ‖bonds P k u t‖ ≤ M^k := by
  induction k with
  | zero => simp [bonds]
  | succ k ih =>
    rw [bonds,norm_mul,pow_succ']
    exact mul_le_mul (bond_bound _ _ _ _) (ih _ _) (norm_nonneg _) P.nonneg

theorem Tested.bonds_integrable (h : Tested f B) (P : Spectrum ι M)
    (u : Labels ι k) (l : List (Stamp ι)) :
    Integrable (fun t => bonds P k u t * f (stamps u t ++ l)) (cube (2*k)) := by
  refine (integrable_const (M^k * B)).mono'
    ((bonds_strong P _ u).mul (h.stamps_strong u l)).aestronglyMeasurable
    (Eventually.of_forall fun t => ?_)
  rw [norm_mul]
  exact mul_le_mul (bonds_bound P _ _ _) (h.bounded _) (norm_nonneg _)
    (pow_nonneg P.nonneg _)


end Wick
end QuantumLearning.Stationary
end

end Papers.quantum_learning_and_measurement
