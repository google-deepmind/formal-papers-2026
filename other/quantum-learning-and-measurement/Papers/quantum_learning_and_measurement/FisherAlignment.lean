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

public import Papers.quantum_learning_and_measurement.FisherArms

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Observable slope recovery from a common gauge threshold
-/

open Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate

noncomputable section
namespace Phase.Metrology

variable {n k : Type} [Fintype n] [Fintype k] [DecidableEq n] [DecidableEq k]
variable {F G H S X D : Mat n} {U W : Matrix n k ℂ} {V : Submodule ℝ (Mat n)}

variable {p t δ b s : ℝ}

omit [DecidableEq n] [DecidableEq k] in
theorem private_tangent (U : Matrix n k ℂ) (F G H : Mat n)
    (hp : H.PosSemidef) (he : p + t = 1) (hw : (p - t) ^ 2 ≤ δ ^ 2) (hd : δ ^ 2 ≤ 1 / 3)
    {h : Mat k} (hh : h.IsHermitian)
    (hs : rp (privateState U (p • F - t • G) - (p - t) • privateState U H) h ^ 2 ≤
      (δ ^ 2 - (p - t) ^ 2) * rp (privateState U H) (h * h)) :
    rp (privateState U (branch H F p)-privateState U (branch H G t)) h ^ 2 ≤
      radius δ ^2 * (Real.sqrt (reserve p)+Real.sqrt (reserve t))^2 *
        rp (privateState U H) (h*h) := by
  rw [branch_difference,rp_comm,rp_smul,rp_comm h,mul_pow]
  have h1 : 0 ≤ rp (privateState U H) (h*h) := by
    rw [← private_energy U H hh]
    exact ampSq_pos hp _
  apply (mul_le_mul_of_nonneg_left hs (sq_nonneg _)).trans
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (weight_error he hw hd) h1

theorem branch_close (hx : proc V (U * Uᴴ)) (hf : tester V F) (hg : tester V G)
    (hh : tester V H) (hp : 0 ≤ p) (ht : 0 ≤ t) (he : p + t = 1)
    (hd : 0 ≤ δ) (hd' : δ ^ 2 ≤ 1 / 3)
    (hb : ∀ h : Mat k, h.IsHermitian → b ≤ fit U W δ (H,p • F-t • G) h) :
    tester V (branch H F p) ∧ tester V (branch H G t) ∧
    privateClose (privateState U (branch H F p)) (privateState U (branch H G t)) (radius δ ^2) := by
  obtain ⟨hw,hs⟩ := centered_bound (signed_trace hx hf hg p t)
    (show (privateState U H).trace.re = 1 by rw [privateState_trace hx hh, Complex.one_re])
    (fun _ h => private_bound hh.1 hd hb h)
  have ha := reserve_nonneg he hw hd'
  have hc := reserve_nonneg (show t+p=1 by linarith only [he]) (show (t-p)^2 ≤ δ^2 by linarith only
      [hw]) hd'
  have h1 := branch_tester hf hh hp ha
  have h2 := branch_tester hg hh ht hc
  refine ⟨h1,h2,privateState_pos h1.1 U,privateState_pos h2.1 U,?_,?_,?_,?_⟩
  · rw [privateState_trace hx h1,Complex.one_re]
  · rw [privateState_trace hx h2,Complex.one_re]
  · rw [radius_sq]; linarith only [hd']
  intro Q
  exact basis_private (U := Q) ha hc (sq_nonneg (radius δ)) (privateState_pos hh.1 U)
    (branch_psd hf.1 hp U H) (branch_psd hg.1 ht U H)
    (fun h a => private_tangent U F G H hh.1 he hw hd' a (hs h a))

omit [DecidableEq k] in
theorem recovered_phase (hx : proc V X) (hX : X = U * Uᴴ) (hD : D = W * Uᴴ + U * Wᴴ)
    (hs : 0 ≤ s) (ha : ∀ F, tester V F → rp F (W * Wᴴ) ≤ s ^ 2)
    (hd : 0 ≤ δ) (hd' : δ ^ 2 ≤ 1 / 3) (hh : tester V H) (hS : S ∈ signedSet V)
    (hb : ∀ h : Mat k, h.IsHermitian → b ≤ fit U W δ (H,S) h) :
    ∃ Z, cross V Z ∧ rp X Z = 1-radius δ ^2/2 ∧
      b ≤ δ*s+(5/6)*((D*Z).trace.im + 2*s*radius δ) := by
  classical
  obtain ⟨F,G,hf,hg,p,t,hp,ht,he,rfl⟩ := signedSet_iff.mp hS
  have hx' : proc V (U*Uᴴ) := hX ▸ hx
  obtain ⟨h1,h2,hc⟩ := branch_close hx' hf hg hh hp ht he hd hd' hb
  obtain ⟨Z,hz,hr,hi⟩ := visible_slope h1 h2 hx hX hD hs (show 0 ≤ radius δ from
    Real.sqrt_nonneg _) ha hc
  exact ⟨Z,hz,hr,(branch_phase hx' hf hg hh hs (ha H hh) hd hb).trans
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left hi (by norm_num)))⟩

end Phase.Metrology


end

end Papers.quantum_learning_and_measurement
