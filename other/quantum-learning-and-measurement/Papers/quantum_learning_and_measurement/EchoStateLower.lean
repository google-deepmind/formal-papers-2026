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

public import Papers.quantum_learning_and_measurement.EchoObstructThree
public import Papers.quantum_learning_and_measurement.EchoEntry

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Uniform state-output obstruction for a single powered call
-/

open Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate

noncomputable section
namespace Phase.UnitaryMemory


open QuantumLearning.Block.Lower

theorem echoState_disk {X : Mat (Fin 2)} (hx : X.PosSemidef) (tx : X.trace = 1) :
    ‖2*X 0 1‖ ≤ 1 := by
  have hd := (Complex.nonneg_iff.mp hx.det_nonneg).1
  have he : X 1 0 = conj (X 0 1) := (hx.isHermitian.apply 1 0).symm
  have hi : (X 0 0).im = 0 := (Complex.nonneg_iff.mp hx.diag_nonneg).2.symm
  rw [det_fin_two,he,Complex.mul_conj,Complex.sub_re,Complex.ofReal_re,
    Complex.normSq_eq_norm_sq,Complex.mul_re,hi,zero_mul,sub_zero] at hd
  rw [trace_fin_two] at tx
  have ht := congrArg Complex.re tx
  rw [Complex.add_re,Complex.one_re] at ht
  rw [norm_mul,Complex.norm_ofNat]
  nlinarith only [hd, sq_nonneg ((X 0 0).re - (X 1 1).re),
    congrArg (fun a : ℝ => a^2) ht, sq_nonneg (‖X 0 1‖ - 1/2)]

theorem echoState_power (s : ℝ) (m : ℕ) :
    (echoZ s ^ m)ᴴ * (echoZ s ^ m) = 1 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ',conjTranspose_mul,Matrix.mul_assoc,← Matrix.mul_assoc (echoZ s)ᴴ,
      echoZ_unitary,Matrix.one_mul,ih]

/-- `echoStateTest` in uniform state-output obstruction for a single powered call. -/
def echoStateTest (Φ : Mat (Fin 2 × Fin 2) →ₗ[ℂ] Mat (Fin 2)) :
    Mat (Fin 2 × Fin 2) →ₗ[ℂ] ℂ where
  toFun B := 2 * Φ B 0 1
  map_add' A B := by rw [map_add,Matrix.add_apply,_root_.mul_add]
  map_smul' z B := by
    simp only [map_smul,Matrix.smul_apply,smul_eq_mul,RingHom.id_apply]
    ring

theorem echoState_scale {m n : ℕ} (hm : 4 ≤ m) (hn : 1 ≤ n)
    {δ : ℝ} (hd : 0 ≤ δ) :
    let t := min δ (1 / (2*(m : ℝ)))
    0 ≤ t ∧ t ≤ δ ∧ |(m : ℝ)*t| ≤ 1/2 ∧
      min 1 (Real.sqrt n * ((m : ℝ)*δ)^2) / (160*7^4) ≤
      min 1 (Real.sqrt n * ((1/7)^4 * ((m : ℝ)*t)^2)) / 40 := by
  have hmp : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  have hn' : (1 : ℝ) ≤ Real.sqrt n := Real.one_le_sqrt.mpr (by exact_mod_cast hn)
  let b := 1 / (2*(m : ℝ))
  have hb : 0 < b := by unfold b; positivity
  have hmb : (m : ℝ)*b = 1/2 := by unfold b; field_simp
  have ht := le_min hd hb.le
  dsimp only
  refine ⟨ht,min_le_left _ _,?_,?_⟩
  · rw [abs_of_nonneg (mul_nonneg hmp.le ht)]
    exact (mul_le_mul_of_nonneg_left (min_le_right δ b) hmp.le).trans_eq hmb
  have ha := min_le_left (1:ℝ) (Real.sqrt n * ((m : ℝ)*δ)^2)
  rw [div_le_div_iff₀ (by norm_num) (by norm_num),
    min_mul_of_nonneg _ _ (show (0:ℝ) ≤ 160*7^4 by norm_num)]
  refine le_min (by linarith only [ha]) ?_
  rcases le_total δ b with h|h
  · rw [min_eq_left h]
    have hp : 0 ≤ Real.sqrt n * ((m : ℝ)*δ)^2 := by positivity
    linarith only [hp, min_le_right (1:ℝ) (Real.sqrt n * ((m : ℝ)*δ)^2)]
  rw [min_eq_right h,hmb]
  linarith only [ha,hn']

/-- The processor is any linear Choi map taking all unitary channels
to density matrices. One of three qubit gates witnesses the loss,
even when the processor depends on the radius and number of trials. -/
theorem echo_state_lower {m n : ℕ} (hm : 4 ≤ m) (hn : 1 ≤ n)
    {δ : ℝ} (hd : 0 ≤ δ) (Φ : Mat (Fin 2 × Fin 2) →ₗ[ℂ] Mat (Fin 2))
    (hΦ : ∀ W : Mat (Fin 2), Wᴴ * W = 1 →
      (Φ (echoChoi W)).PosSemidef ∧ (Φ (echoChoi W)).trace = 1) :
    ∃ s : ℝ, ‖echoZ s - 1‖ ≤ δ ∧
      min 1 (Real.sqrt n * ((m : ℝ)*δ)^2) / (160*7^4) ≤
        traceNorm (copies n (Φ (echoChoi (echoZ s ^ m))) -
          copies n (echoPlusOut (echoComm (((m / 4 : ℕ) : ℝ)*s))))/2 := by
  let t := min δ (1 / (2*(m : ℝ)))
  obtain ⟨ht,hδ,hb,hscale⟩ := echoState_scale hm hn hd
  obtain ⟨hp,hq⟩ := hΦ _ echoPauliZ_unitary
  obtain ⟨s,hs,he⟩ := echoStateThreePoint hm hb (echoStateTest Φ) (echoState_disk hp hq)
  obtain ⟨hx,tx⟩ := hΦ _ (echoState_power s m)
  refine ⟨s,(echoZ_ball s).trans ?_,hscale.trans ?_⟩
  · rcases hs with rfl|rfl|rfl
    · simpa using hd
    · rwa [abs_of_nonneg ht]
    rwa [abs_neg,abs_of_nonneg ht]
  exact tensor_entry (i := 0) (j := 1) hx (echoPlusOut_psd _) tx
    (echoPlusOut_trace (echoComm_unitary _)) he hn

end Phase.UnitaryMemory




end

end Papers.quantum_learning_and_measurement
