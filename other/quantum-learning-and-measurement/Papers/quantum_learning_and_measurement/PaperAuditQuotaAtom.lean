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

public import Papers.quantum_learning_and_measurement.PaperAuditQuotaSpread

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# A variance bound on the largest point mass
-/

noncomputable section
namespace QuantumLearning.PaperAudit.Quota

open Finset

variable {N : ℕ} {p : ℕ → ℝ} {M : ℝ}

/-- A bound on the largest atom in terms of the variance, sharp for the
uniform law on consecutive integers. -/
theorem atom_bound (hp : ∑ i ∈ range N, p i = 1)
    (h : ∀ i < N, p i ∈ Set.Icc (0 : ℝ) M) :
    1 ≤ (12 * variance p N + 1) * M ^ 2 := by
  have hc : (∑ i ∈ range N, p i ^ 3) ≤ M^2 := by
    calc
      _ ≤ ∑ i ∈ range N, p i * M^2 := by
        refine sum_le_sum fun i hi => ?_
        obtain ⟨h₀,hm⟩ := h i (mem_range.mp hi)
        rw [show p i ^ 3 = p i * p i ^ 2 by ring]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h₀ hm 2) h₀
      _ = _ := by rw [← sum_mul,hp,one_mul]
  have ht := mark_identity hp
  simp only [sum_add_distrib, mul_assoc, ← mul_sum] at ht
  linarith only [ht,hc,variance_contraction hp h]

theorem atom_sqrt (hp : ∑ i ∈ range N, p i = 1)
    (h : ∀ i < N, p i ∈ Set.Icc (0 : ℝ) M) (hm : 0 ≤ M)
    {q : ℝ} (hq : 0 ≤ q) (hv : variance p N ≤ q) :
    1 ≤ Real.sqrt (12 * q + 1) * M := by
  have hq' : 0 ≤ 12 * q + 1 := by positivity
  have hh := (atom_bound hp h).trans
    (mul_le_mul_of_nonneg_right (show 12 * variance p N + 1 ≤ 12 * q + 1 by linarith)
      (sq_nonneg M))
  have hv' : (1:ℝ)^2 ≤ (Real.sqrt (12 * q + 1) * M)^2 := by
    rwa [one_pow, mul_pow, Real.sq_sqrt hq']
  nlinarith only [hv',show 0 ≤ Real.sqrt (12 * q + 1) * M by positivity]

end QuantumLearning.PaperAudit.Quota
end

end Papers.quantum_learning_and_measurement
