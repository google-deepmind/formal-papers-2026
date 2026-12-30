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

public import Papers.quantum_learning_and_measurement.ReceiverSkyFreshEffect

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# A finite adaptive tree with arbitrary classical memory
-/

noncomputable section
namespace QuantumLearning.Receiver.Decision.Sky

open Set Filter Topology
open QuantumLearning.Receiver.Grain
open scoped Real RealInnerProductSpace ComplexConjugate

open QuantumLearning.Receiver

/-- At each step the choice of the next complete experiment can depend on
the whole record. A deterministic bit or a random decision is allowed at a leaf. -/
inductive classicalRecord : ℕ → (ℂ → ℝ) → Prop
  | guess (c : ℝ) (h : 0 ≤ c) (k : c ≤ 1) : classicalRecord 0 (fun _ => c)
  | observe {n m : ℕ} (f g : Fin m → ℂ → ℝ) (hf : ∀ i, fresh (f i))
      (hs : ∀ z : ℂ, ‖z‖=1 → ∑ i, f i z = 1)
      (ht : ∀ i, classicalRecord n (g i)) :
      classicalRecord (n+1) (fun z => ∑ i, f i z*g i z)

theorem affine_total {m : ℕ} {f : Fin m → ℂ → ℝ} (hf : ∀ i, fresh (f i))
    (hs : ∀ z : ℂ, ‖z‖=1 → ∑ i, f i z = 1) (z : ℂ) :
    ∑ i, f i z = 1 := by
  choose a b e using fun i => (hf i).1
  have h (w : ℂ) (hw : ‖w‖ = 1) : (∑ i, a i)+((∑ i, b i)*w).re = 1 := by
    have he := hs w hw
    simp only [e,Finset.sum_add_distrib] at he
    rwa [Finset.sum_mul,Complex.re_sum]
  have h₁ := h 1 norm_one
  have h₂ := h (-1) (by simp)
  have h₃ := h Complex.I Complex.norm_I
  simp only [mul_one,mul_neg,Complex.neg_re,Complex.mul_I_re] at h₁ h₂ h₃
  have he : ∑ i, b i = 0 := by
    apply Complex.ext
    · rw [Complex.zero_re];linarith
    · rw [Complex.zero_im];linarith
  simp only [e,Finset.sum_add_distrib,← Complex.re_sum,← Finset.sum_mul,he,zero_mul,
    Complex.zero_re,add_zero]
  linarith

theorem written_sum {n m : ℕ} {P : Fin m → ℂ → ℝ} (h : ∀ i, written n (P i)) :
    written n (fun z => ∑ i, P i z) := by
  have zero (j : ℕ) : written j (fun _ => 0) := by
    induction j with
    | zero => simpa only [zero_mul] using written.base.scale 0 le_rfl
    | succ j ih => simpa only [zero_mul] using ih.take 1 norm_one
  generalize (Finset.univ : Finset (Fin m)) = s
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using zero n
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i).add ih

theorem both_labels {P : ℂ → ℝ} {n : ℕ} (h : classicalRecord n P) :
    written n P ∧ written n (fun z => 1-P z) := by
  induction h with
  | guess c h k =>
    exact ⟨by simpa using written.base.scale c h,
      by simpa using written.base.scale (1-c) (sub_nonneg.mpr k)⟩
  | observe f g hf hs _ ih =>
    have e : (fun z => 1-∑ i, f i z*g i z) =
        fun z => ∑ i, f i z*(1-g i z) := by
      funext z
      simp only [mul_sub,mul_one,Finset.sum_sub_distrib,affine_total hf hs]
    rw [e]
    exact ⟨written_sum (fun i => append_fresh (hf i) (ih i).1),
      written_sum (fun i => append_fresh (hf i) (ih i).2)⟩

end QuantumLearning.Receiver.Decision.Sky

end

end Papers.quantum_learning_and_measurement
