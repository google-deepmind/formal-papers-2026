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

public import Papers.quantum_learning_and_measurement.StreamEnvelope

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# The supremum over finite measurement records

Canonical finite labels suffice for the supremum. Product testers prove
nonemptiness. The amplitude envelope gives a common upper bound across
all record cardinalities.
-/

open Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate

noncomputable section
namespace Phase.Stream

open Phase.Metrology (supports_exists amp amp_sq amp_nonneg tag)

variable {ι Ω : Type} [Fintype ι] [DecidableEq ι] {n : ι → Type}
  [∀ i, Fintype (n i)] [∀ i, DecidableEq (n i)]
  {V : Spaces n} {X D U W F : ∀ i, Mat (n i)} {H : Ω → Mat (∀ i, n i)}
  {a β : ι → ℝ}

theorem testers_normalized (hf : ∀ i, tester (V i) (F i)) : normalized V (tensor F) := by
  intro Y hy
  rw [tensor_pair]
  exact Finset.prod_eq_one fun i _ => (trace_mul_comm _ _).trans ((hf i).2 _ (hy i))

/-- The defining set in jAll, with finite record types relabelled as Fin m. -/
def jointValues (V : Spaces n) (X D : ∀ i, Mat (n i)) : Set ℝ :=
  {v | ∃ (m : ℕ) (G : Fin m → Mat (∀ i, n i)), (∀ y, (G y).PosSemidef) ∧
    normalized V (∑ y, G y) ∧ v = fisher G X D}

theorem fisher_mem [Fintype Ω] (hH : ∀ y, (H y).PosSemidef) (ht : normalized V (∑ y, H y))
    (X D : ∀ i, Mat (n i)) : fisher H X D ∈ jointValues V X D := by
  let e := (Fintype.equivFin Ω).symm
  refine ⟨_,fun i => H (e i),fun i => hH _,?_,?_⟩
  · rwa [Equiv.sum_comp e H]
  · exact (Equiv.sum_comp e
      (fun y => rp (H y) (tangent X D) ^ 2 / rp (H y) (tensor X))).symm

omit [∀ i, DecidableEq (n i)] in
theorem fisher_nonneg [Fintype Ω] (hx : ∀ i, (X i).PosSemidef) (hH : ∀ y, (H y).PosSemidef)
    (D : ∀ i, Mat (n i)) : 0 ≤ fisher H X D :=
  Finset.sum_nonneg fun y _ => div_nonneg (sq_nonneg _) (rp_nonneg (hH y) (tensor_psd hx))

variable [∀ i, Nonempty (n i)]

lemma jointValues_nonempty (hv : ∀ i, traceless (V i)) (X D : ∀ i, Mat (n i)) :
    (jointValues V X D).Nonempty := by
  let F : ∀ i, Mat (n i) := fun i => ((Fintype.card (n i) : ℝ)⁻¹) • 1
  have hf : ∀ i, tester (V i) (F i) := fun i => uniform_tester (hv i)
  let G : Unit → Mat (∀ i, n i) := fun _ => tensor F
  have ht : normalized V (∑ y, G y) := by simpa [G] using testers_normalized hf
  exact ⟨_,fisher_mem (H := G) (fun _ => tensor_psd fun i => (hf i).1) ht X D⟩

theorem jAll_le (hv : ∀ i, traceless (V i)) {c : ℝ}
    (h : ∀ (m : ℕ) (G : Fin m → Mat (∀ i, n i)), (∀ y, (G y).PosSemidef) →
      normalized V (∑ y, G y) → fisher G X D ≤ c) : jAll V X D ≤ c := by
  apply csSup_le (jointValues_nonempty hv X D)
  rintro _ ⟨m,G,hG,ht,rfl⟩
  exact h m G hG ht

theorem jAll_sqrt_le (hv : ∀ i, traceless (V i)) {c : ℝ}
    (h : ∀ (m : ℕ) (G : Fin m → Mat (∀ i, n i)), (∀ y, (G y).PosSemidef) →
      normalized V (∑ y, G y) → Real.sqrt (fisher G X D) ≤ c) :
    Real.sqrt (jAll V X D) ≤ c := by
  obtain ⟨_,m,G,hG,ht,rfl⟩ := jointValues_nonempty hv X D
  exact Real.sqrt_le_iff.mpr ⟨(Real.sqrt_le_iff.mp (h m G hG ht)).1,
    jAll_le hv (fun _ _ hp hn => (Real.sqrt_le_iff.mp (h _ _ hp hn)).2)⟩

theorem jAll_envelope (hv : ∀ i, traceless (V i)) (hx : ∀ i, proc (V i) (X i))
    (hX : ∀ i, X i = U i * (U i)ᴴ)
    (hD : ∀ i, D i = W i * (U i)ᴴ + U i * (W i)ᴴ)
    (hau : ∀ i F, tester (V i) F → rp F (W i * (W i)ᴴ) ≤ a i ^ 2)
    (hb : ∀ i F, tester (V i) F → |((W i)ᴴ * F * U i).trace.im| ≤ β i)
    (hr : ∀ i F, tester (V i) F → rp F (D i) = 0) :
    Real.sqrt (jAll V X D) ≤
      2 * ((∑ i, β i) + Real.sqrt ((∑ i, a i ^ 2) + 2 * (∑ i, β i) ^ 2)) :=
  jAll_sqrt_le hv fun _ _ hG ht => fisher_envelope hv hx hX hD hau hb hr hG ht

theorem jointValues_bdd (hv : ∀ i, traceless (V i)) (hx : ∀ i, proc (V i) (X i))
    (hX : ∀ i, X i = U i * (U i)ᴴ)
    (hD : ∀ i, D i = W i * (U i)ᴴ + U i * (W i)ᴴ)
    (hr : ∀ i F, tester (V i) F → rp F (D i) = 0) : BddAbove (jointValues V X D) := by
  choose A ha using fun i => supports_exists (hv i) (U i) (W i)
  let s := fun i => amp (A i).1 (W i)
  let b := fun i => tag (U i) (W i) (A i).2
  have hs : ∀ i F, tester (V i) F → rp F (W i * (W i)ᴴ) ≤ s i ^ 2 := by
    intro i F hF
    have h := pow_le_pow_left₀ (amp_nonneg _ _) ((ha i).2.2.1 F hF) 2
    rwa [amp_sq hF.1] at h
  have hb : ∀ i F, tester (V i) F → |((W i)ᴴ * F * U i).trace.im| ≤ b i :=
    fun i _ hf => (ha i).abs hf
  refine ⟨(2 * radius s b) ^ 2,?_⟩
  rintro _ ⟨m,G,hG,ht,rfl⟩
  exact (Real.sqrt_le_iff.mp (fisher_envelope hv hx hX hD hs hb hr hG ht)).2

theorem fisher_le_jAll [Fintype Ω] (hv : ∀ i, traceless (V i)) (hx : ∀ i, proc (V i) (X i))
    (hX : ∀ i, X i = U i * (U i)ᴴ)
    (hD : ∀ i, D i = W i * (U i)ᴴ + U i * (W i)ᴴ)
    (hr : ∀ i F, tester (V i) F → rp F (D i) = 0)
    (hH : ∀ y, (H y).PosSemidef) (ht : normalized V (∑ y, H y)) :
    fisher H X D ≤ jAll V X D :=
  le_csSup (jointValues_bdd hv hx hX hD hr) (fisher_mem hH ht X D)

theorem jAll_nonneg (hv : ∀ i, traceless (V i)) (hx : ∀ i, proc (V i) (X i))
    (hX : ∀ i, X i = U i * (U i)ᴴ)
    (hD : ∀ i, D i = W i * (U i)ᴴ + U i * (W i)ᴴ)
    (hr : ∀ i F, tester (V i) F → rp F (D i) = 0) : 0 ≤ jAll V X D := by
  obtain ⟨_,m,G,hG,ht,rfl⟩ := jointValues_nonempty hv X D
  exact (fisher_nonneg (fun i => (hx i).1) hG D).trans (fisher_le_jAll hv hx hX hD hr hG ht)


end Phase.Stream
end

end Papers.quantum_learning_and_measurement
