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

public import Papers.quantum_learning_and_measurement.LearnBridgeLocalEnergy

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Finite Fourier synthesis against a rectangle of vector tests
-/

open MeasureTheory Filter Finset
open scoped ENNReal Topology ComplexConjugate Real
noncomputable section
namespace QuantumLearning.Stationary

variable {x y t s w v : ℝ} {m n : ℤ}
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  {a b c : ℝ} {I J : Set ℝ} {f g : ℝ → E}

open Bessel
namespace Dual

variable {p : ℕ} {d u r : ℝ} {q : ℤ → ℂ}

/-- `pairing` is given by `F (z.1-z.2) * inner ℂ (f z.1) (g z.2)`. -/
def pairing (F : ℝ → ℂ) (f g : ℝ → E) (z : ℝ × ℝ) :=
  F (z.1-z.2) * inner ℂ (f z.1) (g z.2)

theorem entry (i : ℤ) (z : ℝ × ℝ) : pairing (tone (-i)) f g z =
    inner ℂ (tone i z.1 • f z.1) (tone i z.2 • g z.2) := by
  rw [pairing,tone_neg,tone,wave_lag,map_mul,starRingEnd_self_apply,
    inner_smul_left,inner_smul_right,← mul_assoc]

theorem prod_int (hf : IntegrableOn f I) (hg : IntegrableOn g J) :
    IntegrableOn (fun z : ℝ × ℝ => inner ℂ (f z.1) (g z.2)) (I ×ˢ J) := by
  change Integrable _ ((volume.prod volume).restrict _)
  rw [← Measure.prod_restrict]
  exact Integrable.op_fst_snd (op := inner ℂ) (by unfold Function.uncurry; fun_prop)
    ⟨1,fun x y => by rw [one_mul]; exact norm_inner_le_norm _ _⟩ hf hg

variable [CompleteSpace E]

theorem prod_eval (hf : IntegrableOn f I) (hg : IntegrableOn g J) :
    (∫ z in I ×ˢ J, inner ℂ (f z.1) (g z.2)) =
      inner ℂ (∫ t in I, f t) (∫ s in J, g s) := by
  have hi := prod_int hf hg
  change Integrable _ ((volume.prod volume).restrict _) at hi
  change (∫ z, inner ℂ (f z.1) (g z.2) ∂(volume.prod volume).restrict _) = _
  rw [← Measure.prod_restrict] at hi ⊢
  rw [integral_prod _ hi]
  simp_rw [integral_inner hg]
  rw [← inner_conj_symm (∫ t in I, f t) (∫ s in J, g s),← integral_inner hf,← integral_conj]
  simp_rw [inner_conj_symm]

theorem entry_eval (h : Test I f a) (k : Test J g b) (i : ℤ) :
    (∫ z in I ×ˢ J, pairing (tone (-i)) f g z) =
      inner ℂ (localCoeff I f i) (localCoeff J g i) := by
  simp_rw [entry]
  exact prod_eval (coeff_int h i) (coeff_int k i)

theorem finite_bound (hp : 1 ≤ p) (hd : 0 < d) (hu : 0 < u) (hq : Price p d q)
    (h : Test I f a) (k : Test J g b) (hi : volume.real I ≤ u ^ p)
    (hj : volume.real J ≤ u ^ p) (s : Finset ℤ) :
    ‖∑ i ∈ s, q i * ∫ z in I ×ˢ J, pairing (tone (-i)) f g z‖ ≤
      3*d*u*u^p*(a*b) := by
  simp_rw [entry_eval h k]
  let w i := ‖localCoeff I f i‖ * ‖localCoeff J g i‖
  have hb (i) : w i ≤ u^p * (u^p * (a*b)) := by
    refine (mul_le_mul ((coeff_bound h i).trans (mul_le_mul_of_nonneg_right hi h.nonneg))
      ((coeff_bound k i).trans (mul_le_mul_of_nonneg_right hj k.nonneg))
      (norm_nonneg _) (mul_nonneg (by positivity) h.nonneg)).trans_eq ?_
    ring
  refine (norm_sum_le _ _).trans ((sum_le_sum fun i _ => ?_).trans
    ((weighted_cutoff hp hd hu hq s (fun i => mul_nonneg (norm_nonneg _) (norm_nonneg _))
      hb).trans ?_))
  · rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (norm_inner_le_norm _ _) (norm_nonneg _)
  refine (add_le_add (mul_le_mul_of_nonneg_left (local_energy h k hi hj s)
    (by positivity : 0 ≤ d*u)) le_rfl).trans_eq ?_
  ring


end Dual
end QuantumLearning.Stationary
end

end Papers.quantum_learning_and_measurement
