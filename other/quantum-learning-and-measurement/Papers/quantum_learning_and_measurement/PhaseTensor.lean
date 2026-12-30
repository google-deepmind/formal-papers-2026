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

public import Papers.quantum_learning_and_measurement.PhaseDual

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Tensor powers and completely unrestricted two-outcome tests

Tensor factors are indexed by functions on `Fin M`. No decomposition of the
joint effects, causal or otherwise, occurs in the proof.
-/

open Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator Kronecker

noncomputable section
namespace Phase

variable {n : Type*} {M : ℕ}

/-- One independent matrix per copy, in ordered product coordinates. -/
def tensor (Y : Fin M → Mat n) : Mat (Fin M → n) :=
  Matrix.of fun i j => ∏ t, Y t (i t) (j t)

/-- Identical tensor factors. -/
def copies (M : ℕ) (X : Mat n) : Mat (Fin M → n) :=
  tensor fun _ => X

lemma copies_apply (M : ℕ) (X : Mat n) (i j : Fin M → n) :
    copies M X i j = ∏ t, X (i t) (j t) := rfl

theorem tensor_psd (Y : Fin M → Mat n) (hy : ∀ t, (Y t).PosSemidef) :
    (tensor Y).PosSemidef := by
  induction M with
  | zero =>
    convert posSemidef_vecMulVec_self_star (fun _ : Fin 0 → n => (1 : ℂ)) using 1
    ext i j
    simp [tensor, vecMulVec]
  | succ M ih =>
    let tail := fun t : Fin M => Y t.succ
    let split := fun i : Fin (M+1) → n => (i 0, fun t : Fin M => i t.succ)
    have hh := (hy 0).kronecker (ih tail (fun t => hy t.succ))
    convert hh.submatrix split using 1
    ext i j
    change (∏ t, Y t (i t) (j t)) =
      Y 0 (i 0) (j 0) * ∏ t : Fin M, Y t.succ (i t.succ) (j t.succ)
    rw [Fin.prod_univ_succ]

lemma copies_psd (M : ℕ) {X : Mat n} (hx : X.PosSemidef) :
    (copies M X).PosSemidef :=
  tensor_psd _ (fun _ => hx)

lemma copies_smul (M : ℕ) (r : ℝ) (X : Mat n) :
    copies M (r • X) = (r ^ M) • copies M X := by
  ext i j
  simp [copies_apply, Complex.real_smul, Finset.prod_mul_distrib]

lemma copies_adj (M : ℕ) (X : Mat n) : copies M Xᴴ = (copies M X)ᴴ := by
  ext i j
  simp [copies_apply]

/-- Select the two constant block strings of the full tensor product. -/
theorem block_copies_psd (M : ℕ) {A B J : Mat n}
    (h : (fromBlocks A J Jᴴ B).PosSemidef) :
    (fromBlocks (copies M A) (copies M J) (copies M J)ᴴ (copies M B)).PosSemidef := by
  let e : ((Fin M → n) ⊕ (Fin M → n)) → (Fin M → n ⊕ n) :=
    Sum.elim (fun i t => Sum.inl (i t)) (fun i t => Sum.inr (i t))
  rw [← copies_adj]
  convert (copies_psd M h).submatrix e using 1
  ext (i|i) (j|j) <;> rfl

variable [Fintype n] [DecidableEq n]
variable {V : Submodule ℝ (Mat n)} {J P Q : Mat n}
variable {T H K : Mat (Fin M → n)} {c : ℝ}

/-- Every independent list of deterministic processes has total weight one. -/
def normalized (V : Submodule ℝ (Mat n)) (T : Mat (Fin M → n)) : Prop :=
  ∀ Y : Fin M → Mat n, (∀ i, proc V (Y i)) → (T * tensor Y).trace = 1

/-- A two-outcome experiment has two positive effects and normalized total. -/
def joint (V : Submodule ℝ (Mat n)) (H K : Mat (Fin M → n)) : Prop :=
  H.PosSemidef ∧ K.PosSemidef ∧ normalized V (H + K)

lemma normalized.copies (ht : normalized V T) (hp : proc V P) :
    (T * Phase.copies M P).trace = 1 :=
  ht _ (fun _ => hp)

lemma joint.rp_sum (h : joint V H K) (hp : proc V P) :
    rp H (copies M P) + rp K (copies M P) = 1 := by
  have ht := congrArg Complex.re (h.2.2.copies hp)
  simpa only [rp, add_mul, trace_add, Complex.add_re, Complex.one_re] using ht

lemma joint.acceptance (h : joint V H K) (hp : proc V P) :
    rp H (copies M P) ∈ Set.Icc (0 : ℝ) 1 := by
  have h₁ := rp_nonneg h.1 (copies_psd M hp.1)
  have h₂ := rp_nonneg h.2.1 (copies_psd M hp.1)
  exact ⟨h₁, by linarith only [h₂, h.rp_sum hp]⟩

omit [Fintype n] [DecidableEq n] in
private lemma two_outcome_sq {x y a b c d : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (hx : x ^ 2 ≤ a * b) (hy : y ^ 2 ≤ c * d) :
    (x + y) ^ 2 ≤ (a + c) * (b + d) := by
  have hp : (x * y) ^ 2 ≤ (a * d) * (c * b) := by
    rw [mul_pow, show a * d * (c * b) = a * b * (c * d) by ring]
    exact mul_le_mul hx hy (sq_nonneg _) (by positivity)
  have hq : x * y ≤ (a * d + c * b) / 2 := by
    apply le_trans (le_abs_self _)
    apply (sq_le_sq₀ (abs_nonneg _) (by positivity)).mp
    rw [sq_abs]
    linarith only [hp, sq_nonneg (a * d - c * b)]
  linarith only [hx, hy, hq]

/-- Testing each corner of the block certificate and adding both outcomes. -/
theorem dual.tensor_bound (hd : dual V J c) (ht : joint V H K) :
    ‖(H * copies M J).trace‖ + ‖(K * copies M J).trace‖ ≤ c ^ M := by
  obtain ⟨a,b,P,Q,ha,hb,hp,hq,hbq,rfl⟩ := hd
  have hpow := block_copies_psd M hbq
  rw [copies_smul, copies_smul] at hpow
  have hleft := psd_corner_left hpow
  have hright := psd_corner_right hpow
  have hs := two_outcome_sq
    (rp_nonneg ht.1 hleft) (rp_nonneg ht.1 hright)
    (rp_nonneg ht.2.1 hleft) (rp_nonneg ht.2.1 hright)
    (block_cauchy ht.1 hpow) (block_cauchy ht.2.1 hpow)
  rw [rp_smul, rp_smul, rp_smul, rp_smul, ← mul_add, ← mul_add,
    ht.rp_sum hp, ht.rp_sum hq, mul_one, mul_one, ← mul_pow] at hs
  apply (sq_le_sq₀ (by positivity) (by positivity)).mp
  rw [pow_right_comm]
  exact hs.trans (pow_le_pow_left₀ (by positivity)
    (by linarith only [sq_nonneg (a - b)]) M)

/-- A support bound on single-copy feasible blocks controls every joint test. -/
theorem tensor_bound [Nonempty n] (hv : traceless V) (hs : ∀ Z, cross V Z → rp J Z ≤ c)
    (ht : joint V H K) :
    ‖(H * copies M J).trace‖ + ‖(K * copies M J).trace‖ ≤ c ^ M :=
  (dual_of_bound hv hs).tensor_bound ht


end Phase
end

end Papers.quantum_learning_and_measurement
