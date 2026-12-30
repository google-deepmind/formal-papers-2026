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

public import Papers.quantum_learning_and_measurement.StopBridgeTestProbe

@[expose] public section

namespace Papers.quantum_learning_and_measurement

open Matrix Finset Module
open scoped Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate
  InnerProductSpace Kronecker
noncomputable section
namespace Phase.EchoMemory.Probes

variable {n a b ι κ η ω ρ : Type} [Fintype n] [DecidableEq n] [Fintype a] [DecidableEq a]
  [Fintype b] [DecidableEq b] [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  [Fintype η] [DecidableEq η] [Fintype ω] [DecidableEq ω] [Fintype ρ] [DecidableEq ρ]
  {s p t u v m : ℕ}
variable {P : Matrix b a ℂ} {W : ι → Matrix b a ℂ} {G : Mat ι}

/-- Fields of `Quality` for the companion construction: `nominal`, `center`, `products`, `stable`,
`total`. -/
structure Quality (P : Matrix b a ℂ) (W : ι → Matrix b a ℂ) (G : Mat ι) : Prop where
  /-- `Quality.nominal` has type `Pᴴ * P = 1`. -/
  nominal : Pᴴ * P = 1
  /-- `Quality.center` has type `∀ i, (W i)ᴴ * P = 0`. -/
  center : ∀ i, (W i)ᴴ * P = 0
  /-- `Quality.products` has type `∀ i j, (W i)ᴴ * W j = G i j • (1 : Mat a)`. -/
  products : ∀ i j, (W i)ᴴ * W j = G i j • (1 : Mat a)
  /-- `Quality.stable` has type `Window G`. -/
  stable : Window G
  /-- `Quality.total` has type `G.trace = Fintype.card ι`. -/
  total : G.trace = Fintype.card ι

/-- `directions` is given by `fun i => attach a (kick (H i)*C)`. -/
def directions (a : Type) [DecidableEq a] (C : Mat n) (H : ι → Mat n) :=
  fun i => attach a (kick (H i)*C)

theorem Suitable.quality {C : Mat n} {H : ι → Mat n} (hs : Suitable C H)
    (a : Type) [Fintype a] [DecidableEq a] :
    Quality (attach a C) (directions a C H) (gram (C*Cᴴ) H) := by
  refine ⟨attach_isometry hs.state,?_,?_,hs.stable,gram_trace hs.balanced hs.state⟩
  · intro i
    rw [directions,attach_gram,hs_attach,kick,conjTranspose_smul,(hs.hermitian i).eq,
      Matrix.mul_smul,trace_smul,hs.centered,smul_zero,zero_smul]
  intro i j
  rw [directions,directions,attach_gram,hs_act,kick_product (hs.hermitian i)]
  rfl

omit [DecidableEq b]
variable [Nonempty a]

theorem Quality.normalized (hq : Quality P W G) :
    Score.Reference (normalize P) (normalize ∘ W) := by
  have hn : (Fintype.card a : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have he (i j : ι) : ⟪normalize (W i),normalize (W j)⟫_ℂ = G i j := by
    rw [normalize_inner,hs,hq.products,trace_smul,smul_eq_mul,trace_one,mul_div_cancel_right₀ _ hn]
  refine ⟨?_,?_,?_,Score.bessel he hq.stable⟩
  · rw [normalize_norm,hs,hq.nominal,trace_one,Complex.natCast_re]
    exact div_self (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
  · intro i
    rw [Function.comp_apply,normalize_inner,hs,hq.center,trace_zero,zero_div]
  have ht := congrArg Complex.re hq.total
  rw [Matrix.trace,Complex.re_sum,Complex.natCast_re] at ht
  simp only [Function.comp_apply,← inner_self_eq_norm_sq (𝕜:=ℂ),he,RCLike.re_to_complex]
  exact ht

theorem Quality.agreement (hq : Quality P W G) : evaluation P P (outer P P) = 1 := by
  have hn : (Fintype.card a : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [eval_outer,normalize_inner,hs,hq.nominal,trace_one,div_self hn,mul_one,Complex.one_re]

theorem Quality.target (hq : Quality P W G) (m : ℕ) :
    statistic P W (fun i => (m : ℂ) • response P (W i)) = (m : ℝ) * Fintype.card ι := by
  have hn : (Fintype.card a : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [statistic]
  simp only [eval_scale,← Finset.mul_sum]
  congr 1
  rw [← hq.normalized.energy]
  apply sum_congr rfl
  intro i _
  have hp : ⟪normalize P,normalize P⟫_ℂ = 1 := by
    rw [normalize_inner,hs,hq.nominal,trace_one,div_self hn]
  have hz := hq.normalized.centered i
  rw [Function.comp_apply] at hz
  rw [eval_prime,hp,one_smul,hz,zero_mul,Complex.zero_re,add_zero,
    ← RCLike.re_to_complex,inner_self_eq_norm_sq]
  rfl

end Phase.EchoMemory.Probes
end

end Papers.quantum_learning_and_measurement
