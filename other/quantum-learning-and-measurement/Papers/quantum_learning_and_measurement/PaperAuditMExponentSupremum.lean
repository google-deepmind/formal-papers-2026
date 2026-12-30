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

public import Papers.quantum_learning_and_measurement.PaperAuditMExponentLimit

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Optimizing over a family of tests

The family can depend on the list size and allowance. No compactness or
maximizing test is required. Even the tests witnessing the separate lower
bounds may differ from one another.
-/

open Filter Topology
noncomputable section
namespace QuantumLearning.PaperAudit.Quota

theorem supremum_bounds {n m : ℕ} {e : ℝ} {S : Set ℝ}
    (hL : ∀ j ≤ n, j ≤ m → ∃ x ∈ S, mass n e j ≤ x)
    (hU : ∀ x ∈ S, ∀ v ∈ Set.Ioc (0 : ℝ) 1, v ^ m * x ≤ (1 - e + e * v) ^ n) :
    (∀ j ≤ n, j ≤ m → mass n e j ≤ sSup S) ∧
    (∀ v ∈ Set.Ioc (0:ℝ) 1, v^m * sSup S ≤ (1-e+e*v)^n) := by
  obtain ⟨x,hx,_⟩ := hL 0 (Nat.zero_le _) (Nat.zero_le _)
  have hs : S.Nonempty := ⟨x,hx⟩
  have hb : BddAbove S := by
    refine ⟨1,fun y hy => ?_⟩
    simpa only [one_pow,one_mul,mul_one,sub_add_cancel] using
      hU y hy 1 ⟨zero_lt_one,le_rfl⟩
  constructor
  · intro j hj hm
    obtain ⟨y,hy,h⟩ := hL j hj hm
    exact h.trans (le_csSup hb hy)
  · intro v hv
    have hp := pow_pos hv.1 m
    rw [mul_comm,←le_div_iff₀ hp]
    exact csSup_le hs fun y hy => (le_div_iff₀ hp).mpr
      ((mul_comm y _).trans_le (hU y hy v hv))

theorem supremum_exponent {e q : ℝ} {S : ℕ → Set ℝ}
    (he : e ∈ Set.Ioo (0 : ℝ) 1) (hq : q ∈ Set.Ico (0 : ℝ) e)
    (hL : ∀ n : ℕ, ∀ j ≤ n, j ≤ ⌊(n:ℝ)*q⌋₊ → ∃ x ∈ S n, mass n e j ≤ x)
    (hU : ∀ n : ℕ, ∀ x ∈ S n, ∀ v ∈ Set.Ioc (0:ℝ) 1,
      v^⌊(n:ℝ)*q⌋₊ * x ≤ (1-e+e*v)^n) :
    Tendsto (fun n => -Real.log (sSup (S n)) / n) atTop (𝓝 (binaryDivergence q e)) :=
  floor_exponent (P := fun n => sSup (S n)) he hq
    (fun n => (supremum_bounds (hL n) (hU n)).1)
    (fun n => (supremum_bounds (hL n) (hU n)).2)


end QuantumLearning.PaperAudit.Quota
end

end Papers.quantum_learning_and_measurement
