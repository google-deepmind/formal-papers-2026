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

public import Papers.quantum_learning_and_measurement.ReceiverEnvelope

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# A common upper bound on every quadrature for signed phase velocities
-/

noncomputable section
namespace QuantumLearning.Receiver

open _root_.Papers.quantum_learning_and_measurement.Phase GuardedPhase
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate

variable {ι : Type} [Fintype ι] [DecidableEq ι] {v d : ι → ℝ} {Z : ι → Mat Wire}

theorem absolute_control (hv : ∀ i, Valid (v i)) (d : ι → ℝ)
    (hZ : ∀ i, cross channelSpace (Z i)) :
    ∃ b ∈ cube ι, Controls (coherence v Z) (slope v d Z)
      (response (fun i => |d i|) (lossRatios v) b) := by
  choose b hb hret hlocal using fun i => local_strength (hv i) (hZ i)
  have he : response (fun i => |d i|) (lossRatios v) b =
      (∑ i, |d i| * b i) * ∏ i, GuardedPhase.retained (v i) (b i) := response_product _ _ _
  refine ⟨b,hb,?_⟩
  rw [he]
  refine product_controls (fun i => mul_nonneg (abs_nonneg (d i)) (hb i).1) hret
    (fun i => retained_le_one (hv i) (b i)) ?_
  intro i w
  rw [velocities,derivative_eq,mul_left_comm w,Complex.re_ofReal_mul,
      mul_pow (|d i| * b i), mul_pow |d i|,sq_abs]
  have h := arbitrary_quadrature (hlocal i) w
  linarith only [mul_le_mul_of_nonneg_left h (sq_nonneg (d i))]

/-- `fading` is given by `99/100`. -/
def fading {n : ℕ} (_ : Fin n) : ℝ := 99/100

theorem fading_valid {n : ℕ} (i : Fin n) : Valid (fading i) := by
  norm_num [fading,Valid]

theorem fading_ratio {n : ℕ} :
    @lossRatios (Fin n) fading = (fun _ => costRatio) := by
  funext i
  norm_num [lossRatios,noise,fading,costRatio]

theorem controls_budget {n : ℕ} {ds : List ℕ} {q : ℝ}
    {x : Fin n → ℕ} {d : Fin n → ℝ} {Z : Fin n → Mat Wire}
    (h : PriceBound ds q) (he : List.ofFn x = ds) (hx : ∀ i, |d i| ≤ x i)
    (hZ : ∀ i, cross channelSpace (Z i)) :
    ∃ L : ℝ, Controls (coherence fading Z) (slope fading d Z) L ∧ L^2 ≤ q := by
  obtain ⟨b,hb,hc⟩ := absolute_control fading_valid d hZ
  rw [fading_ratio] at hc
  refine ⟨_,hc,le_trans ?_ (h x he b hb)⟩
  have hp := normalizer_pos (C := fun _ : Fin n => costRatio) (fun _ => costRatio_pos) b
  apply pow_le_pow_left₀
  · exact div_nonneg (Finset.sum_nonneg fun i _ =>
      mul_nonneg (abs_nonneg _) (hb i).1) hp.le
  · exact div_le_div_of_nonneg_right (Finset.sum_le_sum fun i _ =>
      mul_le_mul_of_nonneg_right (hx i) (hb i).1) hp.le

end QuantumLearning.Receiver


end

end Papers.quantum_learning_and_measurement
