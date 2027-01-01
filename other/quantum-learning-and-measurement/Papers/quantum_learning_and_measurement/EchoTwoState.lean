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

public import Papers.quantum_learning_and_measurement.EchoTwoThree
public import Papers.quantum_learning_and_measurement.EchoStateLower

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# State simulation requires the square-root repetition scale at m ≥ 2
-/

open Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate

noncomputable section
namespace Phase.UnitaryMemory
open QuantumLearning.Block.Lower

theorem echoTwo_cutoff {m : ℕ} (hm : 2 ≤ m) {δ : ℝ} (hd : 0 ≤ δ) :
    let t := min δ (1 / (2*(m : ℝ)))
    0 ≤ t ∧ t ≤ δ ∧ |(m : ℝ)*t| ≤ 1/2 ∧
      min 1 (((m : ℝ)*δ)^2) ≤ 4*((m : ℝ)*t)^2 := by
  have hmp : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  let b := 1 / (2*(m : ℝ))
  have hb : 0 < b := by unfold b; positivity
  have hmb : (m : ℝ)*b = 1/2 := by unfold b; field_simp
  have ht := le_min hd hb.le
  dsimp only
  refine ⟨ht,min_le_left _ _,?_,?_⟩
  · rw [abs_of_nonneg (mul_nonneg hmp.le ht)]
    exact (mul_le_mul_of_nonneg_left (min_le_right δ b) hmp.le).trans_eq hmb
  rcases le_total δ b with h|h
  · rw [min_eq_left h]
    exact (min_le_right _ _).trans (by nlinarith only [sq_nonneg ((m : ℝ)*δ)])
  rw [min_eq_right h, hmb]
  exact (min_le_left _ _).trans_eq (by norm_num)

theorem echoTwo_scale {m n : ℕ} (hm : 2 ≤ m) (hn : 1 ≤ n) {δ : ℝ} (hd : 0 ≤ δ) :
    let t := min δ (1 / (2*(m : ℝ)))
    min 1 (Real.sqrt n * ((m : ℝ)*δ)^2) / 38880 ≤
      min 1 (Real.sqrt n * (((m : ℝ)*t)^2 / 243)) / 40 := by
  have hn' : (1 : ℝ) ≤ Real.sqrt n := Real.one_le_sqrt.mpr (by exact_mod_cast hn)
  have ht := (echoTwo_cutoff hm hd).2.2.2
  have h1 := min_le_left (1 : ℝ) (Real.sqrt n * ((m : ℝ)*δ)^2)
  have h2 := min_le_right (1 : ℝ) (Real.sqrt n * ((m : ℝ)*δ)^2)
  have h3 : min 1 (Real.sqrt n * ((m : ℝ)*δ)^2) ≤
      Real.sqrt n * min 1 (((m : ℝ)*δ)^2) := by
    rw [mul_min_of_nonneg _ _ (Real.sqrt_nonneg n), mul_one]
    exact le_min (h1.trans hn') h2
  dsimp only
  rw [div_le_div_iff₀ (by norm_num) (by norm_num),
    min_mul_of_nonneg _ _ (show (0:ℝ) ≤ 38880 by norm_num)]
  have hb := mul_le_mul_of_nonneg_left ht (Real.sqrt_nonneg n)
  exact le_min (by linarith) (by linarith only [h3,hb])

theorem echoTwoState_witness {m : ℕ} (hm : 2 ≤ m) {δ : ℝ} (hd : 0 ≤ δ)
    (Φ : Mat (Fin 2 × Fin 2) →ₗ[ℂ] Mat (Fin 2))
    (hΦ : ∀ W : Mat (Fin 2), Wᴴ * W = 1 →
      (Φ (echoChoi W)).PosSemidef ∧ (Φ (echoChoi W)).trace = 1) :
    let t := min δ (1 / (2*(m : ℝ)))
    ∃ V : Mat (Fin 2), Vᴴ * V = 1 ∧ ‖V - 1‖ ≤ δ ∧
      ((m : ℝ)*t)^2 / 243 ≤
        ‖2 * Φ (echoChoi (pureGate m 1 V)) 0 1 - 2 * echoPlusOut (echoTwo m V) 0 1‖ := by
  obtain ⟨ht,hδ,hb,_⟩ := echoTwo_cutoff hm hd
  obtain ⟨hp,hq⟩ := hΦ _ echoPauliZ_unitary
  obtain ⟨s,hs,he⟩ := echoTwoThreePoint hm hb (echoStateTest Φ) (echoState_disk hp hq)
  refine ⟨echoZ s,echoZ_unitary s,(echoZ_ball s).trans ?_,?_⟩
  · rcases hs with rfl|rfl|rfl
    · simpa using hd
    · rwa [abs_of_nonneg ht]
    rwa [abs_neg,abs_of_nonneg ht]
  rw [echoTwo_pureGate_id hm]
  exact he

theorem echoTwoStateLower {m n : ℕ} (hm : 2 ≤ m) (hn : 1 ≤ n)
    {δ : ℝ} (hd : 0 ≤ δ) (Φ : Mat (Fin 2 × Fin 2) →ₗ[ℂ] Mat (Fin 2))
    (hΦ : ∀ W : Mat (Fin 2), Wᴴ * W = 1 →
      (Φ (echoChoi W)).PosSemidef ∧ (Φ (echoChoi W)).trace = 1) :
    ∃ V : Mat (Fin 2), Vᴴ * V = 1 ∧ ‖V - 1‖ ≤ δ ∧
      min 1 (Real.sqrt n * ((m : ℝ)*δ)^2) / 38880 ≤
        traceNorm (copies n (Φ (echoChoi (pureGate m 1 V))) -
          copies n (echoPlusOut (echoTwo m V)))/2 := by
  obtain ⟨V,hv,hball,he⟩ := echoTwoState_witness hm hd Φ hΦ
  obtain ⟨hx,tx⟩ := hΦ _ (pureGate_unitary (m := m) (U := 1) (by simp) hv)
  exact ⟨V,hv,hball,(echoTwo_scale hm hn hd).trans
    (tensor_entry (i := 0) (j := 1) hx (echoPlusOut_psd _) tx
      (echoPlusOut_trace (echoTwo_unitary m hv)) he hn)⟩

end Phase.UnitaryMemory
end

end Papers.quantum_learning_and_measurement
