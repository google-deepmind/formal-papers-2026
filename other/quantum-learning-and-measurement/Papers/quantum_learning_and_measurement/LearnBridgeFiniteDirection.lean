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

public import Papers.quantum_learning_and_measurement.LearnBridgeAngularQuadrature
public import Papers.quantum_learning_and_measurement.LearnBridgeNorm

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Simultaneous unbiasedness and concentration with finite outcomes
-/

open scoped ComplexOrder Matrix.Norms.L2Operator MatrixOrder
open Matrix Finset
noncomputable section
namespace QuantumLearning.Block.Learn

open MeasureTheory

variable {D : Type*} [Fintype D] [DecidableEq D] [Nonempty D]
  {t : ℕ} {ι : Type*} [Fintype ι] {Ω : Type} [Fintype Ω]
  {Q ρ : Mat D} {s : ℝ} {v : Vec D}

namespace Readout
variable (R : Readout D t Ω)

/-- `mean` is given by `∑ y, R.prob ρ y • R.report y`. -/
def mean (ρ : Mat D) := ∑ y, R.prob ρ y • R.report y
/-- `Unbiased` is given by `∀ ρ, Mixed ρ → R.mean ρ = (t:ℝ) • ρ`. -/
def Unbiased := ∀ ρ, Mixed ρ → R.mean ρ = (t:ℝ) • ρ

omit [Nonempty D] in
theorem mean_self (ρ : Mat D) : IsSelfAdjoint (R.mean ρ) := by
  unfold IsSelfAdjoint mean
  rw [star_sum]
  exact sum_congr rfl fun y _ =>
    (IsSelfAdjoint.smul (IsSelfAdjoint.all _) (R.hermitian y)).star_eq

theorem mean_on_test (ht : 0 < t) (hρ : Mixed ρ)
    (h : R.matches (mass Q)) :
    mass Q (R.mean ρ) = mass Q ((t:ℝ) • ρ) := by
  have hh := h ρ hρ
  have he' : (∫ H, mass Q H ∂reportLaw t ρ) = mass Q ((t:ℝ) • ρ) := by
    simp_rw [mass_comm Q]
    rw [mass_integral (reportLaw_int (f := fun X => X) t hρ continuous_id),
      expected_report ht hρ]
  rw [mass_comm, mean, mass_sum, ← he', ← hh]
  apply sum_congr rfl
  intro y _
  rw [mass_smul, mass_comm, mul_comm]

theorem unbiased_net (ht : 0 < t) {S : Finset (Vec D)} (hv : ∀ v ∈ S, ‖v‖ = 1)
    (hn : ∀ w, ‖w‖ = 1 → ∃ v ∈ S, dist w v ≤ 1 / 4)
    (h : ∀ v ∈ S, R.matches (mass (ray v))) : R.Unbiased := by
  intro ρ hρ
  apply sub_eq_zero.mp
  apply norm_le_zero_iff.mp
  have hh := (R.mean_self ρ).sub
    (IsSelfAdjoint.smul (IsSelfAdjoint.all (t:ℝ)) hρ.1.isSelfAdjoint)
  refine (norm_from_net hv hn hh (le_refl 0) ?_).trans_eq (mul_zero _)
  intro v hv'
  rw [mass_comm, mass_sub, mass_comm _ (ray v), mass_comm _ (ray v),
    R.mean_on_test ht hρ (h _ hv'), sub_self, abs_zero]

theorem controlled_angular (ht : 0 < t) (hv : ‖v‖ = 1) (hs : |s| ≤ 1 / 4)
    (h : R.matches (fun H => Real.exp (s * mass (ray v) H))) : R.Controlled (ray v) s := by
  intro ρ hρ
  apply le_trans _ (reportLaw_mgf ht hρ hv hs)
  let c := Real.exp (-(s * (t * mass (ray v) ρ)))
  have he (H : Mat D) : centeredExp t (ray v) ρ s H =
      c * Real.exp (s * mass (ray v) H) := by
    rw [centeredExp, mul_sub, sub_eq_neg_add, Real.exp_add]
  simp_rw [he]
  rw [integral_const_mul, ← h ρ hρ, Finset.mul_sum, MGF]
  apply le_of_eq
  apply sum_congr rfl
  intro y _
  rw [← mul_assoc]
  exact congrArg (· * R.prob ρ y) (he (R.report y))

end Readout

omit [Fintype ι] in
theorem finite_directional [Finite ι] (ht : 0 < t) (v : ι → Vec D) (z : ι → ℝ)
    (hv : ∀ j, ‖v j‖ = 1) (hs : ∀ j, |z j| ≤ 1 / 4) :
    ∃ (Ω : Type) (_ : Fintype Ω) (R : Readout D t Ω),
      R.Directional ∧ R.Unbiased ∧ ∀ j, R.Controlled (ray (v j)) (z j) := by
  let _ := Fintype.ofFinite ι
  obtain ⟨S, _, hS, hnet⟩ := unit_net D
  let f : S ⊕ ι → Mat D → ℝ
    | .inl x => mass (ray x.val)
    | .inr j => fun H => Real.exp (z j * mass (ray (v j)) H)
  have hf : ∀ j, Continuous (f j) := by
    rintro (x | j)
    · exact (Lower.pairL _).continuous
    · exact ((continuous_const (y := z j)).mul (Lower.pairL (ray (v j))).continuous).rexp
  obtain ⟨Ω, hΩ, R, hR, h⟩ := exact_readout ht f hf
  refine ⟨Ω, hΩ, R, hR, R.unbiased_net ht hS hnet (fun x hx => h (.inl ⟨x,hx⟩)), ?_⟩
  intro j
  exact R.controlled_angular ht (hv j) (hs j) (h (.inr j))


end QuantumLearning.Block.Learn
end

end Papers.quantum_learning_and_measurement
