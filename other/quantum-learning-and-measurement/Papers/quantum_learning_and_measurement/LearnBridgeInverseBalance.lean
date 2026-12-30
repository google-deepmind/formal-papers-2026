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

public import Papers.quantum_learning_and_measurement.LearnBridgeInverseParts

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# A uniform small-error range and inverse modulus
-/

open Filter
open scoped Topology
noncomputable section
namespace QuantumLearning.Control

variable {x B C δ : ℝ} {N : ℕ}

/-- `modulus` is given by `Real.exp (-(1/16) * decayScale (L δ))`. -/
def modulus (δ : ℝ) := Real.exp (-(1/16) * decayScale (L δ))

theorem scales_large (B C : ℝ) :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ), 0 < δ ∧ δ ≤ 1 ∧ 1 < L δ ∧
      1 ≤ Real.log (L δ) ∧ 512 ≤ Real.sqrt (L δ) ∧
      8 * Real.log C ≤ Real.log (L δ) ∧ 16 * B ≤ tailScale (L δ) := by
  have hl := Real.tendsto_log_atTop.comp L_tendsto
  have hs := Real.tendsto_sqrt_atTop.comp L_tendsto
  have ht := Real.tendsto_sqrt_atTop.comp hs
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
    (gt_mem_nhds (zero_lt_one : (0 : ℝ) < 1)), L_tendsto.eventually_gt_atTop 1,
    hl.eventually_ge_atTop 1, hs.eventually_ge_atTop 512,
    hl.eventually_ge_atTop (8*Real.log C), ht.eventually_ge_atTop (16*B)]
    with δ hδ hδ' hx h₁ h₂ h₃ h₄
  exact ⟨hδ, le_of_lt hδ', hx, h₁, h₂, h₃, h₄⟩

theorem balanced (hB : 0 ≤ B) (hC : 0 < C) :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ), 0 < δ ∧ δ ≤ 1 ∧
      ∃ N : ℕ, 1 ≤ N ∧ C^N * L δ^2 * δ^(1/(N : ℝ)) +
        (∑' j : ℕ, majorant 2 B (j+(N+1))) ≤ modulus δ := by
  filter_upwards [scales_large B C] with δ h
  obtain ⟨hδ,hδ',hx,hl,hs,hc,ht⟩ := h
  let N := ⌊orderScale (L δ)⌋₊
  have hhi : orderScale (L δ) ≤ (N : ℝ) + 1 := (Nat.lt_floor_add_one _).le
  have hlo : (N : ℝ) ≤ orderScale (L δ) := Nat.floor_le (orderScale_pos hx).le
  have hy := order_lower hx hs
  have hN : 1 ≤ N := by exact_mod_cast (show 1 ≤ (N : ℝ) by linarith only [hy, hhi])
  have hu := hs.trans (decay_lower (zero_lt_one.trans hx).le hl)
  refine ⟨hδ,hδ',N,hN,?_⟩
  exact (add_le_add (finite_part hδ hC rfl hx hu hy hc hN hlo)
    (tail_part hB hx hl hs ht hhi)).trans (sum_parts hu)

theorem modulus_limit : Tendsto modulus (𝓝[>] 0) (𝓝 0) := by
  apply Real.tendsto_exp_atBot.comp
  apply tendsto_atBot.mpr
  intro b
  filter_upwards [scales_large 0 1,
    (Real.tendsto_sqrt_atTop.comp L_tendsto).eventually_ge_atTop (-16*b)] with δ h h'
  obtain ⟨_,_,hx,hl,_⟩ := h
  change -16*b ≤ Real.sqrt (L δ) at h'
  change -(1/16) * decayScale (L δ) ≤ b
  linarith only [h', decay_lower (zero_lt_one.trans hx).le hl]


end QuantumLearning.Control
end

end Papers.quantum_learning_and_measurement
