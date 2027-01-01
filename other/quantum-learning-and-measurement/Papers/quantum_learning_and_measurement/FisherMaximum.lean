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

public import Papers.quantum_learning_and_measurement.FisherRecursion
public import Papers.quantum_learning_and_measurement.PhaseOptimum

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# The maximum tested velocity and its recurrence

The total effects are the sums of the two effects in Phase's compact
joint program. Thus an actual maximum replaces each amplitude supremum.
This also covers the empty tensor power.
-/

open Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate

noncomputable section
namespace Phase.Metrology

variable {n k : Type*} [Fintype n] [DecidableEq n] [Nonempty n] {M : ℕ}
  {V : Submodule ℝ (Mat n)} {T : Mat (Fin M → n)}

theorem totals_compact (M : ℕ) (V : Submodule ℝ (Mat n)) :
    IsCompact {T : Mat (Fin M → n) | T.PosSemidef ∧ normalized V T} := by
  convert (joint_compact M V).image (continuous_fst.add continuous_snd) using 1
  ext S
  constructor
  · rintro ⟨hs,ht⟩
    refine ⟨(S,0),⟨hs,PosSemidef.zero,?_⟩,?_⟩
    · simpa only [add_zero] using ht
    · exact add_zero _
  · rintro ⟨⟨H,K⟩,⟨hh,hk,ht⟩,rfl⟩
    exact ⟨hh.add hk,ht⟩

theorem totals_nonempty (M : ℕ) (hv : traceless V) :
    {T : Mat (Fin M → n) | T.PosSemidef ∧ normalized V T}.Nonempty := by
  have h := uniform_tester hv
  exact ⟨_,copies_psd M h.1,h.normalized M⟩

variable [Fintype k] {U W : Matrix n k ℂ} {X D : Mat n} {a b β r : ℝ}

/-- The set of amplitude norms on all normalized positive forms. -/
def amplitudeValues (V : Submodule ℝ (Mat n)) (M : ℕ) (U W : Matrix n k ℂ) : Set ℝ :=
  (fun T => Real.sqrt (rp T (energy M U W))) ''
    {T : Mat (Fin M → n) | T.PosSemidef ∧ normalized V T}

/-- The amplitude supremum A_M of the paper. -/
def maxAmplitude (V : Submodule ℝ (Mat n)) (M : ℕ) (U W : Matrix n k ℂ) : ℝ :=
  sSup (amplitudeValues V M U W)

theorem amplitude_greatest (hv : traceless V) (M : ℕ) (U W : Matrix n k ℂ) :
    IsGreatest (amplitudeValues V M U W) (maxAmplitude V M U W) := by
  have hc : Continuous (fun T => Real.sqrt (rp T (energy M U W))) :=
    (Complex.continuous_re.comp (continuous_id.matrix_mul continuous_const).matrix_trace).sqrt
  obtain ⟨S,hs,he⟩ := (totals_compact M V).exists_isMaxOn
    (totals_nonempty M hv) hc.continuousOn
  have hg : IsGreatest (amplitudeValues V M U W) (Real.sqrt (rp S (energy M U W))) := by
    refine ⟨⟨S,hs,rfl⟩,?_⟩
    rintro _ ⟨R,hR,rfl⟩
    exact isMaxOn_iff.mp he R hR
  rw [maxAmplitude, hg.csSup_eq]
  exact hg

lemma maxAmplitude_nonneg (hv : traceless V) (M : ℕ) (U W : Matrix n k ℂ) :
    0 ≤ maxAmplitude V M U W := by
  obtain ⟨T,_,he⟩ := (amplitude_greatest hv M U W).1
  rw [← he]
  exact Real.sqrt_nonneg _

theorem amplitude_attained (hv : traceless V) (M : ℕ) (U W : Matrix n k ℂ) :
    ∃ T : Mat (Fin M → n), T.PosSemidef ∧ normalized V T ∧
      rp T (energy M U W) = maxAmplitude V M U W ^ 2 := by
  obtain ⟨T,⟨hT,ht⟩,he⟩ := (amplitude_greatest hv M U W).1
  exact ⟨T,hT,ht,by rw [← he, Real.sq_sqrt (rp_nonneg hT (energy_psd _ _ _))]⟩

theorem amplitude_bound (hv : traceless V) (M : ℕ) (U W : Matrix n k ℂ) :
    energyBound V M U W (maxAmplitude V M U W) := by
  intro T hT ht
  have h := (amplitude_greatest hv M U W).2 ⟨T,⟨hT,ht⟩,rfl⟩
  have hs := pow_le_pow_left₀ (Real.sqrt_nonneg _) h 2
  rwa [Real.sq_sqrt (rp_nonneg hT (energy_psd _ _ _))] at hs

theorem amplitude_zero (hv : traceless V) (U W : Matrix n k ℂ) :
    maxAmplitude V 0 U W = 0 := by
  obtain ⟨T,_,he⟩ := (amplitude_greatest hv 0 U W).1
  rw [← he]
  simp [energy,velocity]

/-- Recurrence for the actual extrema at successive copy counts. -/
theorem amplitude_rec (hv : traceless V) (hx : proc V (U * Uᴴ))
    (hau : ∀ F, tester V F → rp F (W * Wᴴ) ≤ a ^ 2)
    (hb : 0 ≤ b) (he : visible V (W * Uᴴ) b) (M : ℕ) :
    maxAmplitude V (M+1) U W ^ 2 ≤ (M+1 : ℝ) * a ^ 2 +
      2 * (M+1 : ℝ) * b * maxAmplitude V M U W + (M+1 : ℝ) * M * b ^ 2 := by
  obtain ⟨T,hT,ht,h⟩ := amplitude_attained hv (M+1) U W
  rw [← h]
  exact energy_step hT ht hx hau hb he (maxAmplitude_nonneg hv _ _ _) (amplitude_bound hv _ _ _)

/-- The recurrence with the real and imaginary gauge radii shown separately. -/
theorem gauge_rec (hv : traceless V) (hx : proc V X)
    (hX : X = U * Uᴴ) (hD : D = W * Uᴴ + U * Wᴴ)
    (hau : ∀ F, tester V F → rp F (W * Wᴴ) ≤ a ^ 2)
    (hb : ∀ F, tester V F → |(Wᴴ * F * U).trace.im| ≤ β)
    (hr : ∀ F, tester V F → |rp F D| ≤ 2 * r) (M : ℕ) :
    maxAmplitude V (M+1) U W ^ 2 ≤ (M+1 : ℝ) * a ^ 2 +
      2 * (M+1 : ℝ) * (β+r) * maxAmplitude V M U W + (M+1 : ℝ) * M * (β+r) ^ 2 := by
  obtain ⟨hs,he⟩ := gauge_visible hv hD hb hr
  exact amplitude_rec hv (hX ▸ hx) hau hs he M


end Phase.Metrology
end

end Papers.quantum_learning_and_measurement
