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

public import Papers.quantum_learning_and_measurement.ResetBridgePriorTrees

@[expose] public section

namespace Papers.quantum_learning_and_measurement
open Matrix MeasureTheory Filter Set
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate Kronecker Topology
    ENNReal
noncomputable section
namespace QuantumLearning.Reset.CosinePrior
variable {κ Ω d D : Type} [Fintype κ] [DecidableEq κ] [Fintype Ω]
  [Fintype d] [DecidableEq d] [Fintype D] [DecidableEq D]
  {h B ε δ : ℝ}
open QuantumLearning.Block QuantumLearning.Block.Lower
variable {s : Split D d} {q : Coordinates d κ}
variable {p : Mat d → Ω → ℝ} {L : ℝ} {x : κ → ℝ} {e : Experiment κ Ω}

variable {k : ℕ}

/-- `weight` is given by `∏ i, p₀ (w i)`. -/
def weight (p₀ : Ω → ℝ) (w : Fin k → Ω) := ∏ i, p₀ (w i)
/-- `total` is given by `∑ i, f (w i)`. -/
def total (f : Ω → ℝ) (w : Fin k → Ω) := ∑ i, f (w i)

theorem weight_one {p₀ : Ω → ℝ} (hp : ∑ y, p₀ y = 1) (k : ℕ) :
    ∑ w : Fin k → Ω, weight p₀ w = 1 := by
  rw [show (∑ w : Fin k → Ω, weight p₀ w) = ∏ _ : Fin k, ∑ y, p₀ y from
    (Fintype.prod_sum (κ := fun _ => Ω) (fun _ : Fin k => p₀)).symm]
  simp [hp]

omit [Fintype Ω] in
theorem weight_pos {p₀ : Ω → ℝ} (hp : ∀ y, 0 ≤ p₀ y) (w : Fin k → Ω) :
    0 ≤ weight p₀ w := Finset.prod_nonneg fun _ _ => hp _

theorem add_one (p₀ f : Ω → ℝ) (g : ℝ → ℝ) (k : ℕ) :
    (∑ w : Fin (k+1) → Ω, weight p₀ w * g (total f w)) =
      ∑ y, p₀ y * ∑ w : Fin k → Ω, weight p₀ w * g (f y + total f w) := by
  rw [← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (k+1) => Ω)), Fintype.sum_prod_type]
  simp only [Fin.consEquiv_apply,weight,total,Fin.prod_univ_succ,Fin.sum_univ_succ,
    Fin.cons_zero,Fin.cons_succ,mul_assoc,Finset.mul_sum]

theorem total_centered {p₀ f : Ω → ℝ} (hp : ∑ y, p₀ y = 1)
    (hf : ∑ y, p₀ y * f y = 0) (k : ℕ) :
    (∑ w : Fin k → Ω, weight p₀ w * total f w) = 0 := by
  induction k with
  | zero => simp [total]
  | succ k ih =>
    rw [add_one p₀ f (fun t => t) k]
    simp only [mul_add,Finset.sum_add_distrib,← Finset.sum_mul,weight_one hp,ih,
      add_zero,one_mul,hf]

theorem variance {p₀ f : Ω → ℝ} (hp : ∑ y, p₀ y = 1)
    (hf : ∑ y, p₀ y * f y = 0) (k : ℕ) :
    (∑ w : Fin k → Ω, weight p₀ w * total f w ^ 2) =
      k * ∑ y, p₀ y * f y ^ 2 := by
  induction k with
  | zero => simp [total]
  | succ k ih =>
    rw [add_one p₀ f (fun t => t ^ 2) k]
    have he (y : Ω) (w : Fin k → Ω) :
        weight p₀ w * (f y + total f w)^2 =
          weight p₀ w * f y ^ 2 + 2*f y * (weight p₀ w * total f w) +
            weight p₀ w * total f w ^ 2 := by ring
    have hshift (y : Ω) :
        (∑ w : Fin k → Ω, weight p₀ w * (f y + total f w)^2) =
          f y ^ 2 + k * ∑ z, p₀ z * f z ^ 2 := by
      simp only [he,Finset.sum_add_distrib,← Finset.sum_mul,← Finset.mul_sum,
        weight_one hp,total_centered hp hf,ih,one_mul,mul_zero,add_zero]
    simp only [hshift,mul_add,Finset.sum_add_distrib,← Finset.sum_mul,hp,Nat.cast_succ]
    ring

end QuantumLearning.Reset.CosinePrior

end

end Papers.quantum_learning_and_measurement
