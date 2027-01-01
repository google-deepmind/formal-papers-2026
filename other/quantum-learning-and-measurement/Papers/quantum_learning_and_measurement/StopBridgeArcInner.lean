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

public import Papers.quantum_learning_and_measurement.StopBridgeArcRecord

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

theorem inner_anchor (x : X) : innerValue a₀ b₀ x 1 = 1 := by
  simp only [innerValue,P.agree,Complex.conj_mul',← Complex.ofReal_pow,← Complex.ofReal_sum,
    P.normalize,Complex.ofReal_one]

theorem inner_analytic (x : X) : inside (innerValue a₀ b₀ x) := by
  intro z hz
  have hh (y : Y) : AnalyticAt ℂ (b₀ x y) z := P.analytic x y z hz
  unfold innerValue
  fun_prop

theorem inner_schur (x : X) : Schur (innerValue a₀ b₀ x) := by
  refine ⟨⟨P.inner_analytic x,P.inner_anchor x⟩,fun z hz => ?_⟩
  refine (affinity_inner _ _ _ _).trans ?_
  exact affinity_bound (fun _ => sq_nonneg _) (fun _ => sq_nonneg _)
    P.normalize (P.sphere x z hz)

theorem inner_derivative (x : X) :
    deriv (innerValue a₀ b₀ x) 1 = ∑ y, conj (a₀ y) * deriv (b₀ x y) 1 :=
  (HasDerivAt.fun_sum (u:=univ) (A:=fun y z => conj (a₀ y) * b₀ x y z)
    (fun y _ => ((P.analytic x y 1 one_in).differentiableAt.hasDerivAt).const_mul _)).deriv

theorem inner_total :
    ∑ x, (deriv (innerValue a₀ b₀ x) 1).re = (h:ℝ) * calls a₀ N := by
  simp only [P.inner_derivative,← Complex.re_sum]
  rw [sum_comm,calls,Finset.mul_sum,Complex.re_sum]
  refine sum_congr rfl fun y _ => ?_
  rw [← Finset.mul_sum,P.derivative,
    show conj (a₀ y) * ((h:ℂ) * N y * a₀ y) = (conj (a₀ y) * a₀ y) * h * N y by ring,
    Complex.conj_mul',← Complex.ofReal_pow]
  rw [← Complex.ofReal_natCast,← Complex.ofReal_natCast,← Complex.ofReal_mul,
    ← Complex.ofReal_mul,Complex.ofReal_re,squareLaw]
  ring

theorem fixed (n : ℕ) (he : ∀ y, N y = n) : calls a₀ N = n := by
  simp only [calls,he,← Finset.sum_mul,squareLaw,P.normalize,one_mul]

end PolynomialRecord
end Phase.Certification.Integrated
end

end Papers.quantum_learning_and_measurement
