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

public import Papers.quantum_learning_and_measurement.VectorLaw
public import Mathlib.Analysis.InnerProductSpace.PiL2

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Star generators on a probe with a private workspace

The distinguished probe level is indexed by `none`, the signal levels by
`some i`. A workspace vector at each level allows arbitrary entanglement.
The row inequality is a direct dual form of the complex contraction bound.
-/

noncomputable section
namespace Phase.VectorMemory
open scoped InnerProductSpace ComplexConjugate

/-- Abbreviation for `PiLp 2 (fun _ : Option (Fin p) => W)`. -/
abbrev Probe (p : ℕ) (W : Type*) := PiLp 2 (fun _ : Option (Fin p) => W)

variable {p : ℕ} {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W]

omit [InnerProductSpace ℂ W] in
lemma probe_norm_sq (x : Probe p W) :
    ‖x‖ ^ 2 = ‖x none‖ ^ 2 + ∑ i : Fin p, ‖x (some i)‖ ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2, Fintype.sum_option]

/-- The action of `(|i⟩⟨0| - |0⟩⟨i|) ⊗ id`. -/
def kick (i : Fin p) (x : Probe p W) : Probe p W :=
  WithLp.toLp 2 fun j => Option.elim j (-(x (some i))) fun r =>
    if r = i then x none else 0

lemma kick_inner (i : Fin p) (z x : Probe p W) :
    ⟪z, kick i x⟫_ℂ = ⟪z (some i), x none⟫_ℂ - ⟪z none, x (some i)⟫_ℂ := by
  rw [PiLp.inner_apply, Fintype.sum_option]
  simp [kick, apply_ite (inner ℂ _), sub_eq_add_neg, add_comm]

theorem kick_skew (i : Fin p) (x : Probe p W) : (⟪x, kick i x⟫_ℂ).re = 0 := by
  rw [kick_inner, Complex.sub_re, ← inner_conj_symm (x (some i)) (x none),
    Complex.conj_re, sub_self]

omit [InnerProductSpace ℂ W] in
lemma kick_norm_sq (i : Fin p) (x : Probe p W) :
    ‖kick i x‖ ^ 2 = ‖x (some i)‖ ^ 2 + ‖x none‖ ^ 2 := by
  rw [probe_norm_sq]
  simp [kick, apply_ite norm, ite_pow]

omit [InnerProductSpace ℂ W] in
lemma kick_le (i : Fin p) (x : Probe p W) : ‖kick i x‖ ^ 2 ≤ ‖x‖ ^ 2 := by
  rw [kick_norm_sq, probe_norm_sq, add_comm]
  exact add_le_add_right (Finset.single_le_sum (f := fun r => ‖x (some r)‖ ^ 2)
    (fun _ _ => sq_nonneg _) (Finset.mem_univ i)) _

omit [InnerProductSpace ℂ W] in
theorem kick_energy (x : Probe p W) : ∑ i, ‖kick i x‖ ^ 2 ≤ p * ‖x‖ ^ 2 := by
  calc
    _ ≤ ∑ _ : Fin p, ‖x‖ ^ 2 := Finset.sum_le_sum fun i _ => kick_le i x
    _ = _ := by simp

private lemma two_block_bound {ι : Type*} [Fintype ι] (a b : ℝ) (u v : ι → ℝ) :
    ∑ i, (u i * b + a * v i) ^ 2 ≤
      (a ^ 2 + ∑ i, u i ^ 2) * (b ^ 2 + ∑ i, v i ^ 2) := by
  have hc := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ u v
  have he (i : ι) : (u i * b + a * v i) ^ 2 =
      u i ^ 2 * b ^ 2 + a ^ 2 * v i ^ 2 + 2 * (a*b) * (u i * v i) := by ring
  simp_rw [he, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum]
  nlinarith only [hc, sq_nonneg (a*b - ∑ i, u i * v i)]

/-- Bessel bound for the new derivative columns against every test vector. -/
theorem kick_row (z x : Probe p W) :
    ∑ i, ‖⟪z, kick i x⟫_ℂ‖ ^ 2 ≤ ‖z‖ ^ 2 * ‖x‖ ^ 2 := by
  rw [probe_norm_sq z, probe_norm_sq x]
  refine le_trans (Finset.sum_le_sum ?_)
    (two_block_bound ‖z none‖ ‖x none‖ (fun i => ‖z (some i)‖) (fun i => ‖x (some i)‖))
  intro i _
  rw [kick_inner]
  exact pow_le_pow_left₀ (norm_nonneg _) ((norm_sub_le _ _).trans
    (add_le_add (norm_inner_le_norm _ _) (norm_inner_le_norm _ _))) _

end Phase.VectorMemory
end

end Papers.quantum_learning_and_measurement
