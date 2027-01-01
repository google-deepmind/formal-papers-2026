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

public import Papers.quantum_learning_and_measurement.LearnBridgeWeakKernels

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Each Wick matching converges weakly on the whole time cube
-/

open MeasureTheory Filter Finset
open scoped ENNReal Topology ComplexConjugate Real
noncomputable section
namespace QuantumLearning.Stationary
namespace Subsequence
open Calibration.Subsequence Wick

variable {X ι : Type} [Fintype ι] {M G B : ℝ}
  {D : X → Spectrum ι M} {z : ℕ → X} {k n : ℕ}

open scoped Classical in
theorem Kernels.products (h : Kernels D z) (k : ℕ) (u : Labels ι k) :
    Stable (cube (2*k)) (fun n => bonds (D (z n)) k u) := by
  induction k with
  | zero =>
    intro f hf
    simp only [bonds,one_mul]
    exact cauchySeq_const _
  | succ k ih =>
    let a := u 0
    let b := u (Fin.succ (0 : Fin (2*k+1)))
    let v : Labels ι k := fun i => u i.succ.succ
    have hc := (D (z 0)).nonneg
    have hm := (h.ordered a b).tensor (ih v) (fun _ => (bond_strong _ _ _).measurable)
      (fun _ => bond_bound _ _ _) hc (fun _ => (bonds_strong _ _ _).measurable)
      (fun _ => bonds_bound _ _ _) (pow_nonneg hc _)
    refine Stable.transport (extendTwo (2*k)) (extendTwo_preserves _) ?_
    have he (n : ℕ) :
        bonds (D (z n)) (k+1) u ∘ extendTwo (2*k) =
          fun p => bond (D (z n)) a b p.1 * bonds (D (z n)) k v p.2 := by
      funext p
      rcases p with ⟨t,r⟩
      simp only [Function.comp_apply,extendTwo_apply,bonds,prepend,Fin.cons_zero,
        Fin.cons_succ]
      rfl
    simpa only [he] using hm

open scoped Classical in
theorem Kernels.average (h : Kernels D z) {f : List (Stamp ι) → ℂ} (hf : Tested f B)
    (l : List (Stamp ι)) (u : Labels ι k) :
    CauchySeq (fun n => Wick.average (D (z n)) f l u) := by
  refine h.products k u (fun t => f (stamps u t ++ l)) ?_
  exact (integrable_const B).mono' (hf.stamps_strong u l).aestronglyMeasurable
    (Eventually.of_forall fun _ => hf.bounded _)


end Subsequence
end QuantumLearning.Stationary
end

end Papers.quantum_learning_and_measurement
