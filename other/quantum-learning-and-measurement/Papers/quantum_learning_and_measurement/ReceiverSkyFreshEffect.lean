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

public import Papers.quantum_learning_and_measurement.ReceiverSkyWritten

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# A fresh phase use and any measurement reduce to a nonnegative affine response
-/

noncomputable section
namespace QuantumLearning.Receiver.Decision.Sky

open Set Filter Topology
open QuantumLearning.Receiver.Grain
open scoped Real RealInnerProductSpace ComplexConjugate

open QuantumLearning.Receiver
open scoped InnerProductSpace

/-- `fresh` is given by `(∃ (b : ℝ) (t : ℂ), ∀ z, f z = b + (t*z).re) ∧ ∀ z, ‖z‖ = 1 → 0 ≤ f z`.
-/
def fresh (f : ℂ → ℝ) :=
  (∃ (b : ℝ) (t : ℂ), ∀ z, f z = b + (t*z).re) ∧
  ∀ z, ‖z‖ = 1 → 0 ≤ f z

theorem fresh_outcome {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (x y : H) :
    ∃ f, fresh f ∧ ∀ z : ℂ, ‖z‖ = 1 → f z = ‖x+z • y‖^2 := by
  let b := ‖x‖^2+‖y‖^2
  let t := 2*⟪x,y⟫_ℂ
  let f (z : ℂ) := b+(t*z).re
  have hh (z : ℂ) (hz : ‖z‖=1) : f z = ‖x+z • y‖^2 := by
    rw [norm_add_sq (𝕜:=ℂ),inner_smul_right,norm_smul,hz,one_mul]
    unfold f b t
    rw [mul_assoc,mul_comm ⟪x,y⟫_ℂ]
    simp only [RCLike.re_to_complex,Complex.mul_re,Complex.re_ofNat,Complex.im_ofNat]
    ring
  exact ⟨f,⟨⟨b,t,fun _ => rfl⟩,fun z hz => (sq_nonneg _).trans_eq (hh z hz).symm⟩,hh⟩

theorem fresh_split {f : ℂ → ℝ} (hf : fresh f) :
    ∃ (u : ℂ) (a b : ℝ), ‖u‖=1 ∧ 0 ≤ a ∧ 0 ≤ b ∧
      ∀ z, f z = a*fringeTerm u z+b*fringeTerm (-u) z := by
  obtain ⟨⟨r,t,he⟩,hn⟩ := hf
  obtain ⟨u,hu,ht⟩ : ∃ u : ℂ, ‖u‖=1 ∧ t=(‖t‖:ℂ)*u := by
    by_cases h : t=0
    · exact ⟨1,norm_one,by simp [h]⟩
    have hp := norm_pos_iff.mpr h
    have hq : (‖t‖:ℂ) ≠ 0 := by exact_mod_cast hp.ne'
    exact ⟨t/(‖t‖:ℂ),by rw [norm_div,Complex.norm_real,Real.norm_eq_abs,
      abs_norm,div_self hp.ne'],(mul_div_cancel₀ _ hq).symm⟩
  have h : ‖t‖ ≤ r := by
    have h₁ := hn (-(conj u)) (by rw [norm_neg,Complex.norm_conj,hu])
    rw [he,ht,mul_assoc,mul_neg,Complex.mul_conj,← Complex.sq_norm,hu,one_pow,
        Complex.ofReal_one,mul_neg,mul_one,Complex.neg_re,Complex.ofReal_re] at h₁
    linarith only [h₁]
  refine ⟨u,(r+‖t‖)/2,(r-‖t‖)/2,hu,by linarith [norm_nonneg t],by linarith,?_⟩
  intro z
  rw [he]
  nth_rw 1 [ht]
  rw [mul_assoc,Complex.re_ofReal_mul,fringeTerm,fringeTerm,neg_mul,Complex.neg_re]
  ring

theorem append_fresh {f P : ℂ → ℝ} {n : ℕ} (hf : fresh f) (h : written n P) :
    written (n+1) (fun z => f z*P z) := by
  obtain ⟨u,a,b,hu,ha,hb,ht⟩ := fresh_split hf
  have he : (fun z => f z*P z) =
      fun z => a*(P z*fringeTerm u z)+b*(P z*fringeTerm (-u) z) := by
    funext z;rw [ht];ring
  rw [he]
  exact ((h.take u hu).scale a ha).add ((h.take (-u) (by rw [norm_neg,hu])).scale b hb)

end QuantumLearning.Receiver.Decision.Sky

end

end Papers.quantum_learning_and_measurement
