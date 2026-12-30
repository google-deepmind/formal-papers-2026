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

public import Papers.quantum_learning_and_measurement.ResetBridgeArchive

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Charging the residual insertions

A readout on an arbitrary retained state and a new output contracts to
a one-slot test with precisely the trace of the old branch as scale.
This gives the residual bound without dividing by a branch probability.
-/

open Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate
open _root_.Papers.quantum_learning_and_measurement.Phase
    _root_.Papers.quantum_learning_and_measurement.Phase.Metrology

noncomputable section
namespace QuantumLearning.Reset

open scoped Kronecker
namespace Archive

variable {n α β γ ι : Type} [Fintype n] [DecidableEq n]
  [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
  [Fintype γ] [DecidableEq γ] [Fintype ι]
variable {V : Submodule ℝ (Mat n)} {X Y E R : Mat n} {M : ℕ}

variable {B : Matrix γ (Fin M → n) ℂ}

/-- `change` is given by `B * tangent M X R * Bᴴ`. -/
def change (B : Matrix γ (Fin M → n) ℂ) (X R : Mat n) : Mat γ :=
  B * tangent M X R * Bᴴ

omit [DecidableEq n] [Fintype γ] [DecidableEq γ] in
lemma change_add (B : Matrix γ (Fin M → n) ℂ) (X E R : Mat n) :
    change B X (E+R) = change B X E + change B X R := by
  rw [change,change,change,tangent_add,Matrix.mul_add,Matrix.add_mul]

omit [DecidableEq γ] in
lemma change_zero (hb : normalized V (Bᴴ * B)) (hx : proc V X)
    (hz : ∀ F, tester V F → rp F E = 0) : (change B X E).trace.re = 0 := by
  rw [change,trace_mul_cycle,← rp,tangent_slots,rp_sum]
  apply Finset.sum_eq_zero
  intro i _
  obtain ⟨F,hf,h⟩ := single_marginal (posSemidef_conjTranspose_mul_self B) hb i hx
  exact (h E).symm.trans (hz F hf)

variable [Nonempty n]

omit [DecidableEq γ] in
lemma change_bound (hv : traceless V) (hb : normalized V (Bᴴ * B)) (hx : proc V X)
    (R : Mat n) : |(change B X R).trace.re| ≤ M * support V R := by
  rw [change,trace_mul_cycle,← rp,tangent_slots,rp_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  suffices ∀ i : Fin M, |rp (Bᴴ*B) (slot i X R)| ≤ support V R by
    simpa using Finset.sum_le_sum (s := Finset.univ) (fun i _ => this i)
  intro i
  obtain ⟨F,hf,h⟩ := single_marginal (posSemidef_conjTranspose_mul_self B) hb i hx
  rw [← h,rp_comm]
  exact (Complex.abs_re_le_norm _).trans (hf.cross_self.norm_le_support hv R)

omit [DecidableEq n] [Nonempty n] in
lemma single_price {A D G F : Mat n} (hf : F.PosSemidef)
    (hh : (fromBlocks A D Dᴴ G).PosSemidef) :
    |rp F D| ≤ (rp F A + rp F G) / 2 := by
  refine (Complex.abs_re_le_norm _).trans ?_
  have ha := rp_nonneg hf (psd_corner_left hh)
  have hg := rp_nonneg hf (psd_corner_right hh)
  apply le_of_sq_le_sq _ (by positivity)
  linarith only [block_cauchy hf hh,sq_nonneg (rp F A - rp F G)]

lemma single_readout (hv : traceless V) (R : Mat n) {p : ℝ} {F G : Mat n}
    (hf : F.PosSemidef) (hg : G.PosSemidef)
    (h : ∀ X, proc V X → rp F X + rp G X = p) :
    |rp F R - rp G R| ≤ p * support V R := by
  obtain ⟨a,b,U,W,_,_,hu,hw,hp,he⟩ := (support_duality hv R).2.1
  have ha := single_price hf hp
  have hb := single_price hg hp
  rw [rp_smul,rp_smul] at ha hb
  rw [← he]
  refine (abs_sub _ _).trans ?_
  linarith only [ha,hb,congrArg (· * a) (h U hu),congrArg (· * b) (h W hw)]

omit [DecidableEq β] [DecidableEq γ] [Nonempty n] in
omit [DecidableEq n] in
lemma pull_slot (B : Matrix γ (Fin M → n) ℂ) (i : Fin M) (hx : X.PosSemidef)
    {Z : Mat β} (hz : Z.PosSemidef) {H : Mat (β × γ)} (hh : H.PosSemidef) :
    ∃ F : Mat n, F.PosSemidef ∧ ∀ R, rp F R = rp H (Z ⊗ₖ (B * slot i X R * Bᴴ)) := by
  classical
  refine pull_effect hh _ ?_ ?_ ?_ ?_
  · intro U W
    rw [slot_add,Matrix.mul_add,Matrix.add_mul,kronecker_add]
  · intro c U
    rw [← Complex.coe_smul,slot_smul,Complex.coe_smul,Matrix.mul_smul,Matrix.smul_mul,
      kronecker_smul]
  · intro T
    rw [conjTranspose_kronecker,hz.isHermitian.eq,conjTranspose_mul,conjTranspose_mul,
      conjTranspose_conjTranspose,slot_adj,hx.isHermitian.eq,Matrix.mul_assoc]
  · exact fun _ h => hz.kronecker ((slot_psd i hx h).mul_mul_conjTranspose_same B)

lemma residual_slot (hv : traceless V) (hb : normalized V (Bᴴ * B)) (i : Fin M)
    (hx : proc V X) (R : Mat n) {Z : Mat β} (hz : Z.PosSemidef)
    {P : Mat (β × γ) → ℝ} (hp : Readout P) :
    |P (Z ⊗ₖ (B * slot i X R * Bᴴ))| ≤ Z.trace.re * support V R := by
  obtain ⟨H,K,hh,hk,he,h⟩ := hp
  obtain ⟨F,hf,hF⟩ := pull_slot B i hx.1 hz hh
  obtain ⟨G,hg,hG⟩ := pull_slot B i hx.1 hz hk
  rw [h,← hF,← hG]
  apply single_readout hv R hf hg
  intro Y hy
  rw [hF,hG,rp_comm,rp_comm K,← rp_add,he,rp_one,trace_kronecker,trace_mul_cycle,
    slot_normalized hb i hx hy,mul_one]

theorem residual_bound (hv : traceless V) (hb : normalized V (Bᴴ * B))
    (hx : proc V X) (R : Mat n) {Z : Mat β} (hz : Z.PosSemidef)
    {P : Mat (β × γ) → ℝ} (hp : Readout P) :
    |P (Z ⊗ₖ change B X R)| ≤ Z.trace.re * M * support V R := by
  have hs (f : Fin M → Mat γ) : Z ⊗ₖ (∑ i, f i) = ∑ i, Z ⊗ₖ f i := by
    ext i j
    simp only [kroneckerMap_apply,Matrix.sum_apply,Finset.mul_sum]
  rw [change,tangent_slots,Matrix.mul_sum,Matrix.sum_mul,hs,hp.sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have h := Finset.sum_le_sum (s := Finset.univ) fun i _ => residual_slot hv hb i hx R hz hp
  simpa [mul_left_comm,mul_assoc] using h

theorem centered_residual (hv : traceless V) (hb : normalized V (Bᴴ * B))
    (hx : proc V X) (E R : Mat n)
    (hz' : ∀ F, tester V F → rp F (E + R) = 0)
    {Z : Mat β} (hz : Z.PosSemidef) {P : Mat (β × γ) → ℝ} (hp : Readout P) :
    |P (Z ⊗ₖ (change B X R + (change B X E).trace.re • output B X))| ≤
      2 * Z.trace.re * M * support V R := by
  have hu : |(change B X E).trace.re| ≤ M * support V R := by
    have hh := change_zero hb hx hz'
    rw [change_add,trace_add,Complex.add_re] at hh
    rw [eq_neg_of_add_eq_zero_left hh,abs_neg]
    exact change_bound hv hb hx R
  have hp' := hp.bounded (hz.kronecker (output_psd B hx.1))
  rw [trace_kronecker,output_trace hb hx,mul_one] at hp'
  rw [kronecker_add,kronecker_smul,hp.add,hp.smul]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul]
  linarith only [residual_bound hv hb hx R hz hp,mul_le_mul hu hp' (abs_nonneg _)
    (mul_nonneg (Nat.cast_nonneg _) (support_nonneg hv R))]

end Archive
end QuantumLearning.Reset

end

end Papers.quantum_learning_and_measurement
