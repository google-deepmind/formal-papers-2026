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

public import Papers.quantum_learning_and_measurement.StreamFisherExchange
public import Papers.quantum_learning_and_measurement.StreamIndependent

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Separating the list threshold into local saddle inequalities
-/

open Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate

noncomputable section
namespace Phase.Stream.ListFI

open Phase.Metrology

variable {ι : Type} [Fintype ι]

/-- This approximation step also applies to empty families. -/
lemma le_sum_csInf {S : ι → Set ℝ} {b : ℝ} (hn : ∀ i, (S i).Nonempty)
    (hb : ∀ v : ι → ℝ, (∀ i, v i ∈ S i) → b ≤ ∑ i, v i) : b ≤ ∑ i, sInf (S i) := by
  by_contra! h
  let ε := (b - (∑ i, sInf (S i))) / (Fintype.card ι + 1 : ℝ)
  have hp : 0 < ε := div_pos (sub_pos.mpr h) (by positivity)
  have he : ε * (Fintype.card ι + 1 : ℝ) = b - (∑ i, sInf (S i)) :=
    div_mul_cancel₀ _ (by positivity)
  choose v hv hv' using fun i => exists_lt_of_csInf_lt (hn i) (lt_add_of_pos_right _ hp)
  have hs := Finset.sum_le_sum (s := Finset.univ) (fun i _ => (hv' i).le)
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hs
  linarith only [he, hs, hb v hv, hp]

variable [DecidableEq ι] {n : ι → Type} [∀ i, Fintype (n i)] [∀ i, DecidableEq (n i)]
  [∀ i, Nonempty (n i)] {V : Spaces n} {X D U W : ∀ i, Mat (n i)}

/-- A common support vector, with each site's saddle threshold independent of its gauge. -/
theorem separate (hv : ∀ i, traceless (V i)) (hx : ∀ i, proc (V i) (X i))
    (hX : ∀ i, X i = U i * (U i)ᴴ)
    (hD : ∀ i, D i = W i * (U i)ᴴ + U i * (W i)ᴴ)
    (hr : ∀ i F, tester (V i) F → rp F (D i) = 0) :
    ∃ q ∈ ball ι, ∃ b : ι → ℝ, Real.sqrt (jAll V X D) ≤ 2*cq (lengthQ q)*(∑ i, b i) ∧
      ∀ i, ∃ F S, tester (V i) F ∧ S ∈ signedSet (V i) ∧
        ∀ h : Mat (n i), h.IsHermitian → b i ≤ fit (U i) (W i) (q i / cq (lengthQ q)) (F,S) h := by
  choose A ha using fun i h => supports_exists (hv i) (U i) (twist (U i) (W i) h)
  obtain ⟨q,hq,ht⟩ := joint_support hv hx hX hD hr ha
  let c := cq (lengthQ q)
  have hc : 0 < c := lt_of_lt_of_le zero_lt_one (cq_ge _)
  let R (i : ι) := {v : ℝ | ∃ h : Mat (n i), h.IsHermitian ∧
    v = fit (U i) (W i) (q i / c) (A i h) h}
  have hb : ∀ i, BddBelow (R i) := by
    intro i
    refine ⟨0,?_⟩
    rintro _ ⟨h,_,rfl⟩
    exact add_nonneg (mul_nonneg (div_nonneg (hq.1 i) hc.le) (amp_nonneg _ _)) (ha i h).nonneg
  have hn : ∀ i, (R i).Nonempty := fun _ => ⟨_,0,Matrix.isHermitian_zero,rfl⟩
  refine ⟨q,hq,fun i => sInf (R i),?_,?_⟩
  · have hl : Real.sqrt (jAll V X D)/2/c ≤ ∑ i, sInf (R i) := by
      apply le_sum_csInf hn
      intro v hv'
      choose h hh he using hv'
      have h1 := ht h hh
      rw [reward_eq] at h1
      rw [div_le_iff₀ hc,mul_comm]
      simp only [he]
      exact h1
    rw [div_le_iff₀ hc] at hl
    change _ ≤ 2*c*(∑ i, sInf (R i))
    linarith only [hl]
  intro i
  refine saddle_fit (hv i) (div_nonneg (hq.1 i) hc.le) ?_
  intro h hh
  exact ⟨_,_,(ha i h).1,(ha i h).2.1,csInf_le (hb i) ⟨h,hh,rfl⟩⟩


end Phase.Stream.ListFI
end

end Papers.quantum_learning_and_measurement
