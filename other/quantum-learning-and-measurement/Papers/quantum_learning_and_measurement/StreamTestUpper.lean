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

public import Papers.quantum_learning_and_measurement.StreamTestPolynomial
public import Papers.quantum_learning_and_measurement.StreamTestOptimum

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# The upper bound for unrestricted binary discrimination

The joint loss estimate places the signed polynomial in the same ellipse
as for identical copies. A positive upper bound on the optimum suffices
for the rescaling, so letting this bound decrease to zero covers equal
lists and the empty product as well.
-/

open Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator

noncomputable section
namespace Phase.Stream

lemma exp_charge_le_sqrt_two : Real.exp (11/32) ≤ Real.sqrt 2 := by
  have h := Real.exp_bound' (x := 11 / 32) (by norm_num) (by norm_num) (n := 4) (by norm_num)
  norm_num [Finset.sum_range_succ, Nat.factorial] at h
  exact h.trans (Real.le_sqrt_of_sq_le (by norm_num))

variable {ι : Type} [Fintype ι] [DecidableEq ι] {n : ι → Type}
  [∀ i, Fintype (n i)] [∀ i, DecidableEq (n i)] [∀ i, Nonempty (n i)]
  {V : Spaces n} {X Y : ∀ i, Mat (n i)} {T H K : Mat (∀ i, n i)} {κ : ℝ}

/-- The full signed polynomial obeys the focal inequality before odd projection. -/
theorem joint.ellipse (ht : joint V H K) (hv : ∀ i, traceless (V i))
    (hx : ∀ i, proc (V i) (X i)) (hy : ∀ i, proc (V i) (Y i)) (hκ : 0 < κ)
    (hs : ∀ Z, (∀ i, cross (V i) (Z i)) → binaryScore X Y Z ≤ κ)
    (w : ℂ) (hw : ‖w‖ < 1) :
    ‖(binaryOutcome H X Y κ - binaryOutcome K X Y κ).eval w + 1‖ +
    ‖(binaryOutcome H X Y κ - binaryOutcome K X Y κ).eval w - 1‖ ≤ 2 * Real.sqrt 2 := by
  let A := binaryOutcome H X Y κ
  let B := binaryOutcome K X Y κ
  have hsum : A.eval w + B.eval w = 1 := ht.outcome_sum hx hy κ w
  have h₁ : (A - B).eval w + 1 = 2 * A.eval w := by
    rw [Polynomial.eval_sub, ← hsum]
    ring
  have h₂ : (A - B).eval w - 1 = -(2 * B.eval w) := by
    rw [Polynomial.eval_sub, ← hsum]
    ring
  change ‖(A - B).eval w + 1‖ + ‖(A - B).eval w - 1‖ ≤ _
  rw [h₁, h₂, norm_neg, norm_mul, norm_mul, Complex.norm_ofNat, ← mul_add]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  unfold A B
  rw [binaryOutcome_eval, binaryOutcome_eval]
  exact (ht.disk_certificate hv hx hy hκ hs hw.le).trans exp_charge_le_sqrt_two

theorem joint.bound_positive (ht : joint V H K) (hv : ∀ i, traceless (V i))
    (hx : ∀ i, proc (V i) (X i)) (hy : ∀ i, proc (V i) (Y i)) (hκ : 0 < κ)
    (hs : ∀ Z, (∀ i, cross (V i) (Z i)) → binaryScore X Y Z ≤ κ) :
    |rp H (tensor Y) - rp H (tensor X)| ≤ 21/32 * κ := by
  let A := binaryOutcome H X Y κ
  let B := binaryOutcome K X Y κ
  have he (w : ℂ) : (A - B).eval w = 2 * A.eval w - 1 := by
    have hsum : A.eval w + B.eval w = 1 := ht.outcome_sum hx hy κ w
    rw [Polynomial.eval_sub, ← hsum]
    ring
  obtain ⟨he₀,he₁⟩ := ht.endpoints hx hy hκ
  have hid : ‖((A - B).eval ((κ : ℂ) / 2) - (A - B).eval (-((κ : ℂ) / 2))) / 2‖ =
      |rp H (tensor Y) - rp H (tensor X)| := by
    rw [he, he]
    unfold A
    rw [he₀, he₁]
    rw [show (2 * (rp H (tensor Y) : ℂ) - 1 - (2 * (rp H (tensor X) : ℂ) - 1)) / 2 =
      ((rp H (tensor Y) - rp H (tensor X) : ℝ) : ℂ) by rw [Complex.ofReal_sub]; ring,
      Complex.norm_real, Real.norm_eq_abs]
  have hp := PhaseUpper.signed_polynomial (A - B) (ht.ellipse hv hx hy hκ hs) κ hκ.le
  rw [hid] at hp
  exact (hp (ht.advantage_le_one hx hy)).1

theorem joint.upper (ht : joint V H K) (hv : ∀ i, traceless (V i))
    (hx : ∀ i, proc (V i) (X i)) (hy : ∀ i, proc (V i) (Y i)) :
    |rp H (tensor Y) - rp H (tensor X)| ≤ min 1 (21/32 * kappa V X Y) := by
  refine le_min (ht.advantage_le_one hx hy) ?_
  apply le_of_forall_pos_le_add
  intro ε hε
  have hk := kappa_nonneg hv hx hy
  have hk' : 0 < kappa V X Y + ε := by positivity
  have h := ht.bound_positive hv hx hy hk' (fun _ hz =>
    (binaryScore_le_kappa hv hx hy hz).trans (le_add_of_nonneg_right hε.le))
  linarith only [h, hε]

theorem all_testers_upper (hv : ∀ i, traceless (V i))
    (hx : ∀ i, proc (V i) (X i)) (hy : ∀ i, proc (V i) (Y i))
    (hH : H.PosSemidef) (hK : (T - H).PosSemidef) (hT : normalized V T) :
    |(H * tensor Y).trace.re - (H * tensor X).trace.re| ≤ min 1 (21/32 * kappa V X Y) := by
  have ht : joint V H (T - H) := ⟨hH, hK, by rwa [add_sub_cancel]⟩
  exact ht.upper hv hx hy

/-- The maximum over every binary measurement normalized on independent inputs. -/
theorem tAll_upper (hv : ∀ i, traceless (V i))
    (hx : ∀ i, proc (V i) (X i)) (hy : ∀ i, proc (V i) (Y i)) :
    tAll V X Y ≤ min 1 (21/32 * kappa V X Y) := by
  obtain ⟨H,K,ht,he⟩ := tAll_attained hv X Y
  exact he ▸ ht.upper hv hx hy


end Phase.Stream
end

end Papers.quantum_learning_and_measurement
