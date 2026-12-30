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

public import Papers.quantum_learning_and_measurement.CombFactorPrefix

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Preserving every causal equation during approximation

We approximate in the finite real span of differences of the given
response. Every vector of this span is a Hermitian direction along which
the causal trace equations are preserved, with arbitrary real coefficients.
-/

noncomputable section
namespace QuantumLearning.CombFactor
open Matrix Finset
open scoped Matrix

variable {P : List Port}

theorem Response.sample {J : Response P} (h : J.Causal) {w : ℂ} (hw : w ∈ boundary) :
    ∃ K : Response P, K.Causal ∧ K.top = fun _ => J.top w := by
  induction J with
  | start => exact ⟨.start, trivial, rfl⟩
  | add p pre M ih =>
    rw [Response.Causal] at h
    obtain ⟨K, hk, he⟩ := ih h.1
    refine ⟨.add p K (fun _ => M w), ⟨hk, ?_⟩, rfl⟩
    intro z _
    rw [he]
    exact h.2 w (mem_boundary.mp hw)

theorem traceOut_affine {B H : Type} [Fintype B]
    (J K L : Matrix (B × H) (B × H) ℂ) (a : ℝ) :
    traceOut (J + a • (K - L)) = traceOut J + a • (traceOut K - traceOut L) := by
  ext i j
  simp only [traceOut, of_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply,
    sum_add_distrib, ← Finset.smul_sum, sum_sub_distrib]

theorem carry_affine {A H : Type} [DecidableEq A] (J K L : Matrix H H ℂ) (a : ℝ) :
    carry A (J + a • (K - L)) = carry A J + a • (carry A K - carry A L) := by
  ext ⟨b, i⟩ ⟨d, j⟩
  simp only [carry, kronecker_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply,
    mul_add, mul_smul_comm, mul_sub]

theorem Response.affine {J K L : Response P} (hj : J.Causal) (hk : K.Causal) (hl : L.Causal)
    (a : ℂ → ℝ) :
    ∃ R : Response P, R.Causal ∧ R.top = fun z => J.top z + a z • (K.top z - L.top z) := by
  induction J with
  | start =>
    cases K
    cases L
    exact ⟨.start, trivial, by simp [Response.top]⟩
  | add p pre M ih =>
    cases K with
    | add _ k N =>
      cases L with
      | add _ l O =>
        rw [Response.Causal] at hj hk hl
        obtain ⟨R, hr, he⟩ := ih hj.1 hk.1 hl.1
        refine ⟨.add p R (fun z => M z + a z • (N z - O z)), ⟨hr, ?_⟩, rfl⟩
        intro z hz
        dsimp only
        rw [traceOut_affine, hj.2 z hz, hk.2 z hz, hl.2 z hz, he, carry_affine]

/-- A direction for which arbitrary scalar modulation lifts to all prefixes. -/
structure CausalDirection (M : Sq P ℂ) : Prop where
  /-- `CausalDirection.hermitian` has type `M.IsHermitian`. -/
  hermitian : M.IsHermitian
  /-- `CausalDirection.lift` in preserving every causal equation during approximation. -/
  lift : ∀ J : Response P, J.Causal → ∀ a : ℂ → ℝ,
    ∃ K : Response P, K.Causal ∧ K.top = fun z => J.top z + a z • M

theorem CausalDirection.zero : CausalDirection (0 : Sq P ℂ) :=
  ⟨Matrix.isHermitian_zero, fun J h _ => ⟨J, h, by simp⟩⟩

theorem CausalDirection.add {M N : Sq P ℂ} (hm : CausalDirection M) (hn : CausalDirection N) :
    CausalDirection (M + N) := by
  refine ⟨hm.hermitian.add hn.hermitian, ?_⟩
  intro J h a
  obtain ⟨K, hk, he⟩ := hm.lift J h a
  obtain ⟨L, hl, hf⟩ := hn.lift K hk a
  exact ⟨L, hl, by simp only [hf, he, smul_add, add_assoc]⟩

theorem CausalDirection.smul {M : Sq P ℂ} (hm : CausalDirection M) (r : ℝ) :
    CausalDirection (r • M) := by
  refine ⟨hermitian_smul hm.hermitian r, ?_⟩
  intro J h a
  simp only [smul_smul]
  exact hm.lift J h (fun z => a z * r)

/-- Real linear span. The reference is fixed at 1. -/
def variation (J : Response P) : Submodule ℝ (Sq P ℂ) :=
  Submodule.span ℝ ((fun z => J.top z - J.top 1) '' boundary)

theorem variation_mem (J : Response P) {z : ℂ} (hz : z ∈ boundary) :
    J.top z - J.top 1 ∈ variation J :=
  Submodule.subset_span ⟨z, hz, rfl⟩

theorem variation_causal {J : Response P} (hj : J.Causal)
    (hh : ∀ z ∈ boundary, (J.top z).IsHermitian)
    {M : Sq P ℂ} (hm : M ∈ variation J) : CausalDirection M := by
  induction hm using Submodule.span_induction with
  | mem M h =>
    obtain ⟨z, hz, rfl⟩ := h
    have ho : (1 : ℂ) ∈ boundary := mem_boundary.mpr (by simp)
    obtain ⟨K, hk, he⟩ := Response.sample hj hz
    obtain ⟨L, hl, hf⟩ := Response.sample hj ho
    refine ⟨(hh z hz).sub (hh 1 ho), ?_⟩
    intro R hr a
    simpa only [he, hf] using Response.affine hr hk hl a
  | zero => exact .zero
  | add _ _ _ _ hx hy => exact hx.add hy
  | smul r _ _ hx => exact hx.smul r

theorem lift_sum {α : Type} (s : Finset α) (M : α → Sq P ℂ)
    (hm : ∀ i, CausalDirection (M i)) (a : α → ℂ → ℝ)
    {J : Response P} (h : J.Causal) :
    ∃ K : Response P, K.Causal ∧ K.top = fun z => J.top z + ∑ i ∈ s, a i z • M i := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨J, h, by simp⟩
  | @insert i s hi ih =>
    obtain ⟨K, hk, he⟩ := ih
    obtain ⟨L, hl, hf⟩ := (hm i).lift K hk (a i)
    exact ⟨L, hl, by simp only [hf, he, sum_insert hi, add_assoc, add_comm (a i _ • M i)]⟩

end QuantumLearning.CombFactor


end

end Papers.quantum_learning_and_measurement
