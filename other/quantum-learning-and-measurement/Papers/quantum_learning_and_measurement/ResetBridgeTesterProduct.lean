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

public import Papers.quantum_learning_and_measurement.PhaseParityFisher

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Product estimate for all outcomes of an unrestricted tester

This includes genuinely complex test arguments and an arbitrary finite
alphabet.  Only normalization on independently chosen processes is used.
-/

open Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate
open Phase Phase.Metrology

noncomputable section
namespace QuantumLearning.Reset.Testing

universe u v
variable {n : Type u} [Fintype n] [DecidableEq n] [Nonempty n]
variable {V : Submodule ℝ (Mat n)} {X Y F G Z J S T : Mat n} {M : ℕ}
variable {Ω : Type v} [Fintype Ω]


omit [DecidableEq n] [Nonempty n] in
theorem summation {H : Ω → Mat n} (hh : ∀ y, (H y).PosSemidef)
    (hb : (fromBlocks F J Jᴴ G).PosSemidef) :
    ∑ y, ‖(H y * J).trace‖ ≤ √(rp (∑ y, H y) F) * √(rp (∑ y, H y) G) := by
  have hf (y : Ω) := rp_nonneg (hh y) (psd_corner_left hb)
  have hg (y : Ω) := rp_nonneg (hh y) (psd_corner_right hb)
  have hp (T : Mat n) : rp (∑ y, H y) T = ∑ y, rp (H y) T := by
    simp only [rp,Matrix.sum_mul,trace_sum,Complex.re_sum]
  rw [hp,hp]
  refine le_trans ?_ (Real.sum_sqrt_mul_sqrt_le _ hf hg)
  apply Finset.sum_le_sum
  intro i _
  rw [← Real.sqrt_mul (hf i)]
  exact Real.le_sqrt_of_sq_le (block_cauchy (hh i) hb)

omit [Nonempty n] in
theorem all_events {H : Ω → Mat (Fin M → n)} {c : ℝ} (hd : dual V J c)
    (hh : ∀ y, (H y).PosSemidef) (ht : normalized V (∑ y, H y)) :
    ∑ y, ‖(H y * copies M J).trace‖ ≤ c^M := by
  obtain ⟨a,b,P,Q,ha,hb,hp,hq,hbq,rfl⟩ := hd
  have h := summation hh (block_copies_psd M hbq)
  rw [copies_smul,copies_smul,rp_smul,rp_smul,rp,rp,ht.copies hp,ht.copies hq,
    Complex.one_re,mul_one,mul_one,← Real.sqrt_mul (by positivity),← mul_pow] at h
  refine h.trans (Real.sqrt_le_iff.mpr ⟨by positivity,?_⟩)
  rw [pow_right_comm]
  exact pow_le_pow_left₀ (by positivity) (by linarith only [sq_nonneg (a-b)]) M

theorem product (hv : traceless V) (J : Mat n) {H : Ω → Mat (Fin M → n)}
    (hh : ∀ y, (H y).PosSemidef) (ht : normalized V (∑ y, H y)) :
    ∑ y, ‖(H y * copies M J).trace‖ ≤ support V J ^ M :=
  all_events (support_duality hv J).2.1 hh ht

theorem single (hv : traceless V) (J : Mat n) {H : Ω → Mat n}
    (hh : ∀ y, (H y).PosSemidef) (ht : tester V (∑ y, H y)) :
    ∑ y, ‖(H y * J).trace‖ ≤ support V J := by
  obtain ⟨a,b,P,Q,ha,hb,hp,hq,hbq,he⟩ := (support_duality hv J).2.1
  have h := summation hh hbq
  rw [rp_smul,rp_smul,rp_comm,rp_comm _ Q,ht.rp_eq hp,ht.rp_eq hq,mul_one,mul_one,
    ← Real.sqrt_mul ha] at h
  rw [← he]
  refine h.trans (Real.sqrt_le_iff.mpr ⟨by positivity,?_⟩)
  linarith only [sq_nonneg (a-b)]

theorem signed (hv : traceless V) (J : Mat n) {H : Ω → Mat n}
    (hh : ∀ y, (H y).PosSemidef) (ht : tester V (∑ y, H y)) :
    ∑ y, |rp (H y) J| ≤ support V J :=
  (Finset.sum_le_sum (fun y _ => Complex.abs_re_le_norm (H y * J).trace)).trans
    (single hv J hh ht)

end QuantumLearning.Reset.Testing

end

end Papers.quantum_learning_and_measurement
