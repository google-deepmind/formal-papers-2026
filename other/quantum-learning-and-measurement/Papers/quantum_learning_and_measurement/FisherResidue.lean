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

public import Papers.quantum_learning_and_measurement.PhaseTensor
public import Mathlib.Tactic.Module

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# A two-sided elementary completion

Extend the two positive functionals separately on the subspace of
constant-value tests. Their average supplies the common deterministic
majorant. Their half-difference supplies the visible part of the operator.
The kernel of this construction is the real span of process differences.
-/

open Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate

noncomputable section
namespace Phase.Metrology

variable {n : Type*} [DecidableEq n] {V : Submodule ℝ (Mat n)}
  {A B R T : Mat n} {b : ℝ}

/-- Deterministic differences used for real and complex spans. -/
def differences (V : Submodule ℝ (Mat n)) : Set (Mat n) :=
  {D | ∃ P, proc V P ∧ D = P - 1}

/-- Complex combinations of the actual variations of the slice. -/
def variations (V : Submodule ℝ (Mat n)) : Submodule ℂ (Mat n) :=
  Submodule.span ℂ (differences V)

lemma differences_sub : Submodule.span ℝ (differences V) ≤ V := by
  apply Submodule.span_le.mpr
  rintro D ⟨P,hP,rfl⟩
  exact hP.2

lemma differences_complex (h : A ∈ Submodule.span ℝ (differences V)) :
    A ∈ variations V := by
  have hs : Submodule.span ℝ (differences V) ≤ (variations V).restrictScalars ℝ :=
    Submodule.span_le.mpr (fun _ hD => Submodule.subset_span hD)
  exact hs h

lemma variations_adj (h : A ∈ variations V) : Aᴴ ∈ variations V := by
  induction h using Submodule.span_induction with
  | mem P hP =>
    obtain ⟨X,hx,rfl⟩ := hP
    rw [conjTranspose_sub, hx.1.isHermitian.eq, conjTranspose_one]
    exact Submodule.subset_span ⟨X,hx,rfl⟩
  | zero => simp
  | add P Q _ _ hp hq =>
    rw [conjTranspose_add]
    exact (variations V).add_mem hp hq
  | smul c P _ hp =>
    rw [conjTranspose_smul]
    exact (variations V).smul_mem _ hp

variable [Fintype n]

omit [DecidableEq n] in
lemma rp_sub (A B C : Mat n) : rp A (B - C) = rp A B - rp A C := by
  simp [rp, mul_sub]

/-- All matrices testing at one common real value, also without positivity. -/
def flatTests (V : Submodule ℝ (Mat n)) : Submodule ℝ (Mat n) where
  carrier := {T | ∀ P, proc V P → rp P T = rp 1 T}
  zero_mem' := fun P _ => by simp
  add_mem' := by
    intro S T hS hT P hp
    rw [rp_add, rp_add, hS P hp, hT P hp]
  smul_mem' := by
    intro r T hT P hp
    rw [rp_smul, rp_smul, hT P hp]

lemma flatTests_one (hv : traceless V) : (1 : Mat n) ∈ flatTests V := by
  intro P hp
  rw [rp_one, rp_one, proc.trace_re hv hp, trace_one, Complex.natCast_re]

lemma flatTests_adj (h : T ∈ flatTests V) : Tᴴ ∈ flatTests V := by
  intro P hp
  rw [rp_conj hp.1.isHermitian, rp_conj (proc_one V).1.isHermitian, h P hp]

lemma flatTests_pos (hs : ∀ F, tester V F → 0 ≤ rp B F)
    (ht : T ∈ flatTests V) (hp : T.PosSemidef) : 0 ≤ rp B T := by
  rcases (Complex.nonneg_iff.mp hp.trace_nonneg).1.eq_or_lt with hz | hpos
  · rw [trace_re_zero hp hz.symm, rp_zero]
  have hf : tester V (T.trace.re⁻¹ • T) := by
    apply (tester_iff (hp.smul (by positivity))).mpr
    intro P hP
    rw [rp_smul, ht P hP, rp_one_left, inv_mul_cancel₀ hpos.ne']
  have h := hs _ hf
  rw [rp_smul, inv_mul_eq_div, le_div_iff₀ hpos, zero_mul] at h
  exact h

/-- Any Hermitian matrix nonnegative on every tester has a positive
representative modulo the real span of deterministic differences. -/
theorem flat_completion (hv : traceless V) (hh : B.IsHermitian)
    (hs : ∀ F, tester V F → 0 ≤ rp B F) :
    ∃ R : Mat n, R.PosSemidef ∧ R - B ∈ Submodule.span ℝ (differences V) := by
  have hp : ∀ T ∈ flatTests V, (T + Tᴴ).PosSemidef → 0 ≤ rp B T := by
    intro T ht hT
    have h := flatTests_pos hs ((flatTests V).add_mem ht (flatTests_adj ht)) hT
    rw [rp_add, rp_conj hh] at h
    linarith
  obtain ⟨R,hr,he⟩ := positive_trace_representation (flatTests V)
    (flatTests_one hv) (pairMap B) hp
  refine ⟨R,hr,mem_span_of_rp ?_⟩
  intro T hT
  have ht : T ∈ flatTests V := by
    intro P hP
    have h := hT (P - 1) ⟨P,hP,rfl⟩
    rw [rp_comm, rp_sub, rp_comm, rp_comm T 1, sub_eq_zero] at h
    exact h
  rw [rp_comm, rp_sub, rp_comm, rp_comm T B, he T ht]
  exact sub_self _

theorem scaled_of_difference (hv : traceless V) (hb : 0 ≤ b)
    (hp : A.PosSemidef) (ha : A - b • 1 ∈ V) :
    ∃ P, proc V P ∧ A = b • P := by
  rcases hb.eq_or_lt with hz | hpos
  · rw [← hz, zero_smul, sub_zero] at ha
    exact ⟨1,proc_one V,by rw [← hz, zero_smul, trace_re_zero hp (hv _ ha)]⟩
  refine ⟨b⁻¹ • A,⟨hp.smul (by positivity),?_⟩,(smul_inv_smul₀ hpos.ne' A).symm⟩
  have h := V.smul_mem b⁻¹ ha
  rwa [smul_sub, inv_smul_smul₀ hpos.ne'] at h

/-- Elementary completion, including zero radius. In particular
`B - E ∈ V` by `differences_sub` and `-bP ≤ E ≤ bP`. -/
theorem residue (hv : traceless V) (hh : B.IsHermitian) (hb : 0 ≤ b)
    (hs : ∀ F, tester V F → |rp F B| ≤ b) :
    ∃ P E, proc V P ∧ E.IsHermitian ∧
      B - E ∈ Submodule.span ℝ (differences V) ∧
      (b • P + E).PosSemidef ∧ (b • P - E).PosSemidef := by
  have hi : (b • (1 : Mat n)).IsHermitian := (PosSemidef.one.smul hb).isHermitian
  obtain ⟨R,hR,hr⟩ := flat_completion hv (hi.add hh) (by
    intro F hf
    rw [rp_comm, rp_add, rp_smul, rp_one, hf.trace, Complex.one_re, mul_one]
    linarith only [(abs_le.mp (hs F hf)).1])
  obtain ⟨S,hS,hs'⟩ := flat_completion hv (hi.sub hh) (by
    intro F hf
    rw [rp_comm, rp_sub, rp_smul, rp_one, hf.trace, Complex.one_re, mul_one]
    exact sub_nonneg.mpr (abs_le.mp (hs F hf)).2)
  let C := (1/2 : ℝ) • (R + S)
  let E := (1/2 : ℝ) • (R - S)
  have hc : C - b • 1 ∈ V := by
    rw [show C - b • 1 = (1/2 : ℝ) • ((R - (b • 1 + B)) + (S - (b • 1 - B))) by
      unfold C; module]
    exact V.smul_mem _ (V.add_mem (differences_sub hr) (differences_sub hs'))
  obtain ⟨P,hP,hC⟩ := scaled_of_difference hv hb ((hR.add hS).smul (by norm_num)) hc
  refine ⟨P,E,hP,(hR.isHermitian.sub hS.isHermitian).smul (star_trivial _),?_,?_,?_⟩
  · rw [show B - E = (1/2 : ℝ) • ((S - (b • 1 - B)) - (R - (b • 1 + B))) by
      unfold E; module]
    exact Submodule.smul_mem _ _ (Submodule.sub_mem _ hs' hr)
  · rw [← hC, show C + E = R by unfold C E; module]
    exact hR
  · rw [← hC, show C - E = S by unfold C E; module]
    exact hS


end Phase.Metrology
end

end Papers.quantum_learning_and_measurement
