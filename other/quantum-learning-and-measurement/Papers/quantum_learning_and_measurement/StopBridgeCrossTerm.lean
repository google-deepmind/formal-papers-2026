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

public import Papers.quantum_learning_and_measurement.StopBridgeProjectionMass

@[expose] public section

namespace Papers.quantum_learning_and_measurement

open Matrix Finset Module
open scoped Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate
  InnerProductSpace Kronecker
noncomputable section
namespace Phase.EchoMemory.Probes

variable {n a b ι κ η ω ρ : Type} [Fintype n] [DecidableEq n] [Fintype a] [DecidableEq a]
  [Fintype b] [DecidableEq b] [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  [Fintype η] [DecidableEq η] [Fintype ω] [DecidableEq ω] [Fintype ρ] [DecidableEq ρ]
  {s p t u v m : ℕ}
namespace Score

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  {P : E} {W : ι → E} {B : ω → E} {Y : ι → ω → E} {G : Mat ι}

omit [DecidableEq ω] [DecidableEq ι]

theorem Reference.left_overlap (hs : Reference P W) (hb : ∑ h, ‖B h‖ ^ 2 = 1) :
    ∑ i, ∑ h, ‖⟪W i,B h⟫_ℂ‖^2 ≤ 2 * (1 - mass P B) := by
  rw [sum_comm,← mass_complement hs.unit hb,Finset.mul_sum]
  refine sum_le_sum fun h _ => ?_
  simpa only [inner_sub_right,inner_smul_right,hs.centered,mul_zero,sub_zero] using
    hs.upper (B h - ⟪P,B h⟫_ℂ • P)

theorem right_overlap (hp : ‖P‖ ^ 2 = 1)
    (hy : ∑ i, ∑ h, ‖Y i h‖ ^ 2 = (Fintype.card ι : ℝ)) :
    ∑ i, ∑ h, ‖⟪Y i h,P⟫_ℂ‖^2 ≤ (Fintype.card ι : ℝ) := by
  rw [← hy]
  refine sum_le_sum fun i _ => sum_le_sum fun h _ => ?_
  simpa only [mul_pow,hp,mul_one] using
    pow_le_pow_left₀ (norm_nonneg _) (norm_inner_le_norm (𝕜:=ℂ) (Y i h) P) 2

theorem complex_product (X Y : ι → ω → ℂ) {r s : ℝ}
    (hx : ∑ i, ∑ h, ‖X i h‖ ^ 2 ≤ r)
    (hy : ∑ i, ∑ h, ‖Y i h‖ ^ 2 ≤ s) :
    ∑ i, ∑ h, (X i h * Y i h).re ≤ Real.sqrt (r * s) := by
  have hr : 0 ≤ r := le_trans (sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _) hx
  have ht := Real.sum_mul_le_sqrt_mul_sqrt univ
    (fun z : ι × ω => ‖X z.1 z.2‖) (fun z => ‖Y z.1 z.2‖)
  simp only [Fintype.sum_prod_type] at ht
  rw [Real.sqrt_mul hr]
  refine le_trans ?_ (ht.trans (mul_le_mul (Real.sqrt_le_sqrt hx) (Real.sqrt_le_sqrt hy)
    (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)))
  refine sum_le_sum fun i _ => sum_le_sum fun h _ => ?_
  rw [← norm_mul]
  exact Complex.re_le_norm _

theorem Reference.second_bound (hs : Reference P W) (hb : ∑ h, ‖B h‖ ^ 2 = 1)
    (hy : ∑ i, ∑ h, ‖Y i h‖ ^ 2 = (Fintype.card ι : ℝ)) :
    second P W B Y ≤ Real.sqrt (2 * (1 - mass P B) * Fintype.card ι) :=
  complex_product (fun i h => ⟪W i,B h⟫_ℂ) (fun i h => ⟪Y i h,P⟫_ℂ)
    (hs.left_overlap hb) (right_overlap hs.unit hy)

theorem Reference.first_bound (hs : Reference P W) (hb : ∑ h, ‖B h‖ ^ 2 = 1)
    (hy : ∑ i, ∑ h, ‖Y i h‖ ^ 2 = (Fintype.card ι : ℝ)) :
    first P W B Y ≤ Fintype.card ι := by
  have h := loss_nonnegative P W B Y
  rw [hs.deviation B hy] at h
  nlinarith only [h,mul_le_mul_of_nonneg_right (mass_bound hs.unit hb)
    (Nat.cast_nonneg (α:=ℝ) (Fintype.card ι))]

theorem Reference.first_deficit [Nonempty ι] (hs : Reference P W) (hb : ∑ h, ‖B h‖ ^ 2 = 1)
    (hy : ∑ i, ∑ h, ‖Y i h‖ ^ 2 = (Fintype.card ι : ℝ)) {τ : ℝ}
    (hl : mass P B * τ ≤ 1 - mass P B + loss P W B Y) :
    first P W B Y ≤ Fintype.card ι - mass P B * τ / 2 := by
  have hn : 1 ≤ (Fintype.card ι : ℝ) := by exact_mod_cast Fintype.card_pos
  rw [hs.deviation B hy] at hl
  nlinarith only [hl,mul_nonneg (sub_nonneg.mpr (mass_bound hs.unit hb)) (sub_nonneg.mpr hn)]

end Score
end Phase.EchoMemory.Probes
end

end Papers.quantum_learning_and_measurement
