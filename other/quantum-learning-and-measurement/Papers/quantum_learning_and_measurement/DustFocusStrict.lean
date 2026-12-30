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

public import Papers.quantum_learning_and_measurement.DustFocusKernel

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Strict positivity for any nonzero continuous change in the background tide
-/

noncomputable section
namespace QuantumLearning.Receiver.Grain.Focus

open Set MeasureTheory Matrix
open scoped Matrix.Norms.Operator

variable {T t : ℝ} {S : Mat} {K L : ℝ → Mat} (p : Path T S K)

variable (q : Path T S L)

theorem detects (hT : 0 < T) (hne : ∃ s ∈ Icc 0 T, L s ≠ K s) :
    ∃ t ∈ Ico 0 T, D p q t ≠ 0 := by
  by_contra! hall
  have hc := (D_cont p q).preimage_isClosed_of_isClosed isClosed_Icc
    (isClosed_singleton (x := (0:Mat)))
  have hsub : Ico 0 T ⊆ Icc 0 T ∩ D p q ⁻¹' {(0:Mat)} :=
    fun t ht => ⟨Ico_subset_Icc_self ht,hall t ht⟩
  have h := closure_minimal hsub hc
  rw [closure_Ico hT.ne] at h
  have heq (x : ℝ) (hx : x ∈ Icc 0 T) : D p q x = 0 := (h hx).2
  obtain ⟨s,hs,hne'⟩ := hne
  have hd := D_deriv p q hs
  rw [heq s hs] at hd
  simp only [mul_zero,zero_mul,sub_zero] at hd
  have h₀ : HasDerivWithinAt (D p q) 0 (Icc 0 T) s :=
    (hasDerivAt_const s (0:Mat)).hasDerivWithinAt.congr heq (heq s hs)
  have u := uniqueDiffOn_Icc hT s hs
  exact hne' (sub_eq_zero.mp ((hd.hasDerivWithinAt.derivWithin u).symm.trans
    (h₀.derivWithin u)))

theorem cost_positive (hT : 0 < T) (hne : ∃ s ∈ Icc 0 T, L s ≠ K s) :
    0 < ∫ t in (0:ℝ)..T, cost p q t := by
  apply intervalIntegral.integral_pos hT (cost_cont p q hT.le)
  · intro x hx
    have h := Ioc_subset_Icc_self hx
    change 0 ≤ trace (H p x*(D p q x*D p q x))
    rcases hx.2.eq_or_lt with he|he
    · rw [he,H_final,zero_mul,trace_zero]
    by_cases h₀ : D p q x = 0
    · rw [h₀,zero_mul,mul_zero,trace_zero]
    have hp := strictly_weighted p ⟨h.1,he⟩ h₀
    rw [D_symm p q h] at hp
    exact hp.le
  · obtain ⟨x,hx,h₀⟩ := detects p q hT hne
    have hp := strictly_weighted p hx h₀
    rw [D_symm p q (Ico_subset_Icc_self hx)] at hp
    exact ⟨x,Ico_subset_Icc_self hx,hp⟩

end QuantumLearning.Receiver.Grain.Focus


end

end Papers.quantum_learning_and_measurement
