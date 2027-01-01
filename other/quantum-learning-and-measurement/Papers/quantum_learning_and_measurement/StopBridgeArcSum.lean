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

public import Papers.quantum_learning_and_measurement.StopBridgeArcInner
public import Papers.quantum_learning_and_measurement.StopBridgeEntropy

@[expose] public section

namespace Papers.quantum_learning_and_measurement
open Filter Metric MeasureTheory Real
open scoped Topology ComplexConjugate ENNReal
noncomputable section
namespace Phase.Certification.Integrated

variable {f g : ℂ → ℂ} {w z : ℂ} {r t a b : ℝ} {m n : ℕ}

open Finset
variable {X Y I D : Type} [Fintype X] [Fintype Y] [Fintype I] [Fintype D]
  {h : ℕ} {a₀ : Y → ℂ} {b₀ : X → Y → ℂ → ℂ} {N : Y → ℕ}

namespace PolynomialRecord
variable (P : PolynomialRecord a₀ b₀ N h)
include P

theorem integrated (B : X → ℝ → ℝ)
    (hb : ∀ x t, ‖innerValue a₀ b₀ x (circle t)‖ ≤ B x t) :
    ∑ x, information (B x) ≤ ENNReal.ofReal (h * calls a₀ N) := by
  refine (sum_le_sum fun x _ => (P.inner_schur x).inequality (hb x)).trans_eq ?_
  rw [← ENNReal.ofReal_sum_of_nonneg (fun x _ => (P.inner_schur x).derivative_nonneg),
    P.inner_total]

theorem sensitivity :
    ∑ x, information (fun t => affinity (squareLaw a₀) (altLaw b₀ x (circle t))) ≤
      ENNReal.ofReal (h * calls a₀ N) :=
  P.integrated _ (fun _ _ => affinity_inner _ _ _ _)

theorem fixed_sensitivity (n : ℕ) (he : ∀ y, N y = n) :
    ∑ x, information (fun t => affinity (squareLaw a₀) (altLaw b₀ x (circle t))) ≤
      ENNReal.ofReal ((h:ℝ) * n) := by
  rw [← P.fixed n he]
  exact P.sensitivity

omit P in
theorem coarse {a : Y × I → ℂ} {b : X → Y × I → ℂ → ℂ} {M : Y × I → ℕ}
    (H : PolynomialRecord a b M h) :
    ∑ x, information (fun t => affinity (fun y => ∑ i, squareLaw a (y,i))
      (fun y => ∑ i, altLaw b x (circle t) (y,i))) ≤ ENNReal.ofReal (h * calls a M) :=
  H.integrated _ (fun _ _ => (affinity_inner _ _ _ _).trans
    (grouped _ _ (fun _ => sq_nonneg _) (fun _ => sq_nonneg _)))

end PolynomialRecord
end Phase.Certification.Integrated
end

end Papers.quantum_learning_and_measurement
