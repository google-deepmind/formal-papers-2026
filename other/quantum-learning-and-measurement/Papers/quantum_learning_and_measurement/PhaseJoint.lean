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

public import Papers.quantum_learning_and_measurement.PhaseScore
public import Papers.quantum_learning_and_measurement.PhaseUpper

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# From joint tester normalization to the finite-budget upper bound

Independent real process normalization extends one tensor slot at a time to
a complex affine combination. The actual outcome polynomials are finite sums
of finite products. The zero-score case follows by taking all positive upper
bounds on the score.
-/

open Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator

noncomputable section
namespace Phase

variable {n : Type*} {M : ℕ} {X₀ X₁ : Mat n} {κ : ℝ}

private lemma tensor_update_apply (Y : Fin M → Mat n) (t : Fin M)
    (X : Mat n) (i j : Fin M → n) :
    tensor (Function.update Y t X) i j =
      X (i t) (j t) * ∏ k ∈ Finset.univ.erase t, Y k (i k) (j k) := by
  rw [tensor, of_apply, ← Finset.mul_prod_erase _ _ (Finset.mem_univ t),
    Function.update_self]
  congr 1
  apply Finset.prod_congr rfl
  intro k hk
  rw [Function.update_of_ne (Finset.ne_of_mem_erase hk)]

lemma tensor_split (Y : Fin M → Mat n) (t : Fin M) {a b : ℂ}
    (hy : Y t = a • X₀ + b • X₁) :
    tensor Y = a • tensor (Function.update Y t X₀) + b • tensor (Function.update Y t X₁) := by
  ext i j
  have h := tensor_update_apply Y t (Y t) i j
  rw [Function.update_eq_self, hy] at h
  rw [h, Matrix.add_apply, Matrix.smul_apply, Matrix.smul_apply, Matrix.add_apply,
    Matrix.smul_apply, Matrix.smul_apply, tensor_update_apply, tensor_update_apply]
  simp only [smul_eq_mul]
  ring

variable [Fintype n] [DecidableEq n] {V : Submodule ℝ (Mat n)}
variable {T H K : Mat (Fin M → n)}

/-- Independent normalization propagates through all complex affine combinations. -/
theorem normalized.affine (ht : normalized V T) (h₀ : proc V X₀) (h₁ : proc V X₁)
    {a b : ℂ} (hab : a + b = 1) :
    (T * Phase.copies M (a • X₀ + b • X₁)).trace = 1 := by
  have aux (s : Finset (Fin M)) (Y : Fin M → Mat n)
      (hs : ∀ i ∈ s, Y i = a • X₀ + b • X₁)
      (hy : ∀ i ∉ s, proc V (Y i)) : (T * tensor Y).trace = 1 := by
    induction s using Finset.induction_on generalizing Y with
    | empty => exact ht Y (fun i => hy i (Finset.notMem_empty i))
    | @insert t s hts ih =>
      have hu (X : Mat n) (hx : proc V X) :
          (T * tensor (Function.update Y t X)).trace = 1 := by
        apply ih
        · intro i hi
          rw [Function.update_of_ne (show i ≠ t from fun h => hts (h ▸ hi))]
          exact hs i (Finset.mem_insert_of_mem hi)
        · intro i hi
          by_cases he : i = t
          · rw [he, Function.update_self]
            exact hx
          · rw [Function.update_of_ne he]
            exact hy i (by simp [he,hi])
      rw [tensor_split Y t (hs t (Finset.mem_insert_self t s)), mul_add, Matrix.mul_smul,
        Matrix.mul_smul, trace_add, trace_smul, trace_smul, hu X₀ h₀, hu X₁ h₁,
        smul_eq_mul, smul_eq_mul, mul_one, mul_one, hab]
  exact aux Finset.univ (fun _ => a • X₀ + b • X₁) (fun _ _ => rfl)
    (fun i hi => (hi (Finset.mem_univ i)).elim)

theorem normalized.line (ht : normalized V T) (h₀ : proc V X₀) (h₁ : proc V X₁)
    (κ : ℝ) (w : ℂ) :
    (T * Phase.copies M (Phase.line X₀ X₁ κ w)).trace = 1 :=
  ht.affine h₀ h₁ (a := 1/2 - w/κ) (b := 1/2 + w/κ) (by ring)

open Polynomial in
/-- The acceptance polynomial, entry by entry. -/
def outcome (H : Mat (Fin M → n)) (X₀ X₁ : Mat n) (κ : ℝ) : Polynomial ℂ :=
  ∑ i, ∑ j, C (H i j) *
    ∏ t, ((C (1/2) - X * C (κ : ℂ)⁻¹) * C (X₀ (j t) (i t)) +
           (C (1/2) + X * C (κ : ℂ)⁻¹) * C (X₁ (j t) (i t)))

omit [DecidableEq n] in
theorem outcome_eval (H : Mat (Fin M → n)) (X₀ X₁ : Mat n) (κ : ℝ) (w : ℂ) :
    (outcome H X₀ X₁ κ).eval w = (H * copies M (line X₀ X₁ κ w)).trace := by
  simp only [outcome, Polynomial.eval_finsetSum, Polynomial.eval_mul,
    Polynomial.eval_prod, Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_C,
    Polynomial.eval_X, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, copies_apply,
    line, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, div_eq_mul_inv]

lemma joint.outcome_sum (ht : joint V H K) (h₀ : proc V X₀) (h₁ : proc V X₁)
    (κ : ℝ) (w : ℂ) :
    (outcome H X₀ X₁ κ).eval w + (outcome K X₀ X₁ κ).eval w = 1 := by
  rw [outcome_eval, outcome_eval, ← trace_add, ← add_mul, ht.2.2.line h₀ h₁]

/-- The absolute probability difference for a particular accept effect. -/
def advantage (H : Mat (Fin M → n)) (X₀ X₁ : Mat n) : ℝ :=
  |rp H (copies M X₁) - rp H (copies M X₀)|

lemma joint.advantage_le_one (ht : joint V H K) (h₀ : proc V X₀) (h₁ : proc V X₁) :
    advantage H X₀ X₁ ≤ 1 := by
  obtain ⟨ha,hb⟩ := ht.acceptance h₀
  obtain ⟨hc,hd⟩ := ht.acceptance h₁
  exact abs_le.mpr ⟨by linarith, by linarith⟩

variable [Nonempty n]

theorem joint.bound_positive (ht : joint V H K) (hv : traceless V) (hm : 1 ≤ M)
    (h₀ : proc V X₀) (h₁ : proc V X₁) (hk : 0 < κ)
    (hs : ∀ Z, cross V Z → score M X₀ X₁ Z ≤ κ) :
    advantage H X₀ X₁ ≤ 21/32 * κ := by
  have hsum := ht.outcome_sum h₀ h₁ κ
  have hloss (w : ℂ) (hw : ‖w‖ < 1) :
      ‖(outcome H X₀ X₁ κ).eval w‖ + ‖(outcome K X₀ X₁ κ).eval w‖ ≤
        (1 + (11 / 32 : ℝ) / M) ^ M := by
    rw [outcome_eval, outcome_eval]
    exact disk_certificate hv hm h₀ h₁ hk hs ht hw.le
  have he₀ : (outcome H X₀ X₁ κ).eval (-((κ : ℂ) / 2)) = (rp H (copies M X₀) : ℂ) := by
    rw [outcome_eval, line_left hk, trace_re_eq ht.1 (copies_psd M h₀.1)]
  have he₁ : (outcome H X₀ X₁ κ).eval ((κ : ℂ) / 2) = (rp H (copies M X₁) : ℂ) := by
    rw [outcome_eval, line_right hk, trace_re_eq ht.1 (copies_psd M h₁.1)]
  exact (PhaseUpper.outcome_polynomials M _ _ hsum hloss κ hk.le _ _
    (ht.acceptance h₀) (ht.acceptance h₁) he₀ he₁).1

/-- The upper bound for every joint experiment, including a zero optimal score. -/
theorem joint.upper (ht : joint V H K) (hv : traceless V) (hm : 1 ≤ M)
    (h₀ : proc V X₀) (h₁ : proc V X₁) :
    advantage H X₀ X₁ ≤ min 1 (21/32 * kappa V M X₀ X₁) := by
  refine le_min (ht.advantage_le_one h₀ h₁) ?_
  apply le_of_forall_pos_le_add
  intro ε hε
  have hk := kappa_nonneg M hv h₀ h₁
  have hk' : 0 < kappa V M X₀ X₁ + ε := by positivity
  have h := ht.bound_positive hv hm h₀ h₁ hk' (fun Z hz =>
    (score_le_kappa M hv h₀ h₁ hz).trans (le_add_of_nonneg_right hε.le))
  linarith only [h, hε]

/-- Equivalent statement using the total effect and its accept subeffect. -/
theorem all_testers_upper (hv : traceless V) (hm : 1 ≤ M) (h₀ : proc V X₀) (h₁ : proc V X₁)
    (hH : H.PosSemidef) (hK : (T - H).PosSemidef) (hT : normalized V T) :
    |(H * copies M X₁).trace.re - (H * copies M X₀).trace.re| ≤
      min 1 (21/32 * kappa V M X₀ X₁) := by
  have ht : joint V H (T - H) := ⟨hH, hK, by rwa [add_sub_cancel]⟩
  exact ht.upper hv hm h₀ h₁


end Phase
end

end Papers.quantum_learning_and_measurement
