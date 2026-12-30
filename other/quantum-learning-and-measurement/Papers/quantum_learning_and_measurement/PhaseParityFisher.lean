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

public import Papers.quantum_learning_and_measurement.PhaseParityTangent
public import Papers.quantum_learning_and_measurement.PhaseCubicSDP

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# The metrological lower bound with a concrete pair of effects

All quantities use the full joint tensor tangent and the joint information
supremum. A single maximizing SDP block and its own quadrature suffice.
-/

open Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate

noncomputable section
namespace Phase

open Metrology

variable {n : Type*} [Fintype n] [DecidableEq n] {V : Submodule ℝ (Mat n)}
variable {X D Z : Mat n} {m : ℕ}

/-- The signed derivative of the two quadratures realizes the powered
slope, whether or not the total derivative vanishes. -/
theorem cross.slope_experiment (hz : cross V Z) (m : ℕ) (hx : proc V X)
    (hd : D.IsHermitian) :
    ∃ (u : ℂ) (H K : Mat (Fin m → n)), u * conj u = 1 ∧ joint V H K ∧
      (∀ Y, proc V Y → rp H (copies m Y) = (1 + (u * (Y*Z).trace^m).re)/2) ∧
      rp H (tangent m X D) - rp K (tangent m X D) = sScore m X D Z := by
  obtain ⟨F,G,hf,hg,hb⟩ := hz
  obtain ⟨u,hu,he⟩ := align ((m:ℂ)*(X*Z).trace^(m-1)*(D*Z).trace)
  have ht : (tangent m X D).IsHermitian := by
    rw [IsHermitian,tangent_adj,hx.1.isHermitian.eq,hd.eq]
  refine ⟨u,_,_,hu,quadrature_joint m hf hg hb hu,
    fun Y hy => quadrature_probability m hf hg hy Z u,?_⟩
  rw [quadrature_difference ht, trace_power_tangent, he, Complex.ofReal_re,
    norm_mul, norm_mul, Complex.norm_natCast, norm_pow]
  rfl

variable {k : Type*} [Fintype k] {U : Matrix n k ℂ}

/-- The quadratic slope guarantee holds for every feasible cross block. -/
theorem cross.fisher_experiment (hz : cross V Z) (m : ℕ) (hx : proc V X)
    (hX : X = U * Uᴴ) (had : ∃ W, D = W * Uᴴ + U * Wᴴ) :
    ∃ (u : ℂ) (H K : Mat (Fin m → n)), u * conj u = 1 ∧ joint V H K ∧
      (∀ Y, proc V Y → rp H (copies m Y) = (1 + (u * (Y*Z).trace^m).re)/2) ∧
      rp H (tangent m X D) - rp K (tangent m X D) = sScore m X D Z ∧
      (sScore m X D Z)^2 ≤ fisher (bitEffects H K) X D := by
  obtain ⟨W,hD⟩ := had
  have hd : D.IsHermitian := hD.symm ▸ gram_derivative_hermitian U W
  obtain ⟨u,H,K,hu,hj,hp,he⟩ := hz.slope_experiment m hx hd
  exact ⟨u,H,K,hu,hj,hp,he,he ▸ hj.signed_le_fisher hx hX hD⟩

variable [Nonempty n]

/-- Any exact optimizer of the cubic objective produces a two-outcome
tester with information at least R². -/
theorem R_fisher_of_optimizer (hx : proc V X) (hX : X = U * Uᴴ)
    (had : ∃ W, D = W * Uᴴ + U * Wᴴ) (hv : traceless V) (hm : 1 ≤ m)
    (hz : cross V Z) (hy : scaledLoss m X Z ≤ 1 / 2) (he : rScore m X D Z = R V m X D) :
    ∃ (u : ℂ) (H K : Mat (Fin m → n)), u * conj u = 1 ∧ joint V H K ∧
      (∀ Y, proc V Y → rp H (copies m Y) = (1 + (u * (Y*Z).trace^m).re)/2) ∧
      rp H (tangent m X D) - rp K (tangent m X D) = sScore m X D Z ∧
      (R V m X D)^2 ≤ fisher (bitEffects H K) X D := by
  obtain ⟨u,H,K,hu,hj,hp,hs,hfi⟩ := hz.fisher_experiment m hx hX had
  obtain ⟨W,hD⟩ := had
  have hd : D.IsHermitian := hD.symm ▸ gram_derivative_hermitian U W
  have hr := he.symm.trans_le (rScore_le_sScore hm hx hz hy D)
  exact ⟨u,H,K,hu,hj,hp,hs,(pow_le_pow_left₀ (R_nonneg m hv hx hd) hr 2).trans hfi⟩

/-- The maximizer of the two-block SDP, its readout and its full
information are all witnessed in the same statement. -/
theorem R_fisher_experiment (hv : traceless V) (hx : proc V X) (hX : X = U * Uᴴ)
    (had : ∃ W, D = W * Uᴴ + U * Wᴴ) (hm : 1 ≤ m) :
    ∃ (Z : Mat n) (t₁ t₂ : ℝ) (u : ℂ) (H K : Mat (Fin m → n)),
      cubicSDP V m X D Z t₁ t₂ ∧
      (∀ W a b, cubicSDP V m X D W a b → b ≤ t₂) ∧
      R V m X D = m * t₂^4 ∧ rScore m X D Z = R V m X D ∧
      u * conj u = 1 ∧ joint V H K ∧
      (∀ Y, proc V Y → rp H (copies m Y) = (1 + (u * (Y*Z).trace^m).re)/2) ∧
      rp H (tangent m X D) - rp K (tangent m X D) = sScore m X D Z ∧
      (R V m X D)^2 ≤ fisher (bitEffects H K) X D ∧
      fisher (bitEffects H K) X D ≤ jAll V m X D := by
  have hd : D.IsHermitian := by
    obtain ⟨W,hD⟩ := had
    exact hD.symm ▸ gram_derivative_hermitian U W
  obtain ⟨Z,t₁,t₂,h,hmax,hval,he⟩ := R_sdp_attained hv hx hd hm
  obtain ⟨u,H,K,hu,hj,hp,hs,hfi⟩ := R_fisher_of_optimizer hx hX had hv hm h.1 h.2.1 he
  exact ⟨Z,t₁,t₂,u,H,K,h,hmax,hval,he,hu,hj,hp,hs,hfi,hj.fisher_le hv hx hX had⟩

theorem S_sq_le_jAll (hv : traceless V) (hx : proc V X) (hX : X = U * Uᴴ)
    (had : ∃ W, D = W * Uᴴ + U * Wᴴ) (m : ℕ) :
    (S V m X D)^2 ≤ jAll V m X D := by
  obtain ⟨Z,hz,he⟩ := S_attained hv m X D
  obtain ⟨_,_,_,_,hj,_,_,hfi⟩ := hz.fisher_experiment m hx hX had
  rw [← he]
  exact hfi.trans (hj.fisher_le hv hx hX had)

theorem R_sq_le_jAll (hv : traceless V) (hx : proc V X) (hX : X = U * Uᴴ)
    (had : ∃ W, D = W * Uᴴ + U * Wᴴ) (hm : 1 ≤ m) :
    (R V m X D)^2 ≤ jAll V m X D := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,hl,hu⟩ := R_fisher_experiment hv hx hX had hm
  exact hl.trans hu

/-- The full lower bound of the finite-budget metrology comparison. -/
theorem metrology_lower (hv : traceless V) (hx : proc V X) (hX : X = U * Uᴴ)
    (had : ∃ W, D = W * Uᴴ + U * Wᴴ) (hm : 1 ≤ m) :
    max (m * jOne V X D) ((R V m X D)^2) ≤ jAll V m X D :=
  max_le (independent_lower hv hx hX had m) (R_sq_le_jAll hv hx hX had hm)


end Phase
end

end Papers.quantum_learning_and_measurement
