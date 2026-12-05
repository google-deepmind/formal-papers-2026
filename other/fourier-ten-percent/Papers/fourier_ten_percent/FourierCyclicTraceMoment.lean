/-
Copyright (c) 2026 Muhammad Nadir Shah Khan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Muhammad Nadir Shah Khan
-/
module

/- Source paper attribution (adapted work):
Adapted from Muhammad Nadir Shah Khan's “A Lean-verified norm limit for a random
principal Fourier submatrix” (CC BY 4.0). The proof code is licensed under Apache 2.0.
Source: https://claude.ai/artifact/CGCA72AQ9DErRmjm2F6Jqw
Source license: https://creativecommons.org/licenses/by/4.0/
-/

public import Papers.fourier_ten_percent.FourierObservedWords
public import Papers.fourier_ten_percent.FourierCriticalDensity
public import Papers.fourier_ten_percent.RandomHistogramMode
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Cyclic centered traces under a single shared selector. The trace closes the two endpoints
of the open matrix word. The remaining sum uses one free site index for each diagonal letter. -/

namespace Papers.fourier_ten_percent

public noncomputable section

namespace FourierCyclicTraceMoment
open Finset Matrix RandomColorOpenPath RandomJointOpenPath FourierObservedWords
open scoped Matrix

variable {I Ω : Type*} [Fintype I]

/-- Normalized trace of the actual finite matrix. -/
@[expose] def normalizedTrace (A : Matrix I I ℂ) : ℂ := A.trace / Fintype.card I

/-- Product of transition coefficients along the path closed at its first site. -/
def coeff (edge : ℕ → Matrix I I ℂ) (o k : ℕ) (v : Fin (k + 1) → I) : ℂ :=
  pathCoeff edge o k (v 0) (v 0) (fun a => v a.succ)

/-- The diagonal closing letter followed by the interior letters of the path. -/
def letters (d : I → Ω → ℝ) (f : ℕ → I → Ω → ℝ) (o k : ℕ) :
    Fin (k+1) → I → Ω → ℝ :=
  Fin.cons d (fun a => f (o+a))

open Classical in
/-- The trace of an actual closed matrix word equals the singleton-cancelling site sum.
A coordinate visited by multiple factors reads the same sample each time. -/
theorem trace_closed_word (edge : ℕ → Matrix I I ℂ) (d : I → Ω → ℝ) (f : ℕ → I → Ω → ℝ)
    (σ : I → Ω) (o k : ℕ) :
    (diagonal (fun i => (d i (σ i) : ℂ)) * word edge f σ o k).trace =
      sitePathSum (letters d f o k) (coeff edge o k) σ := by
  classical
  unfold sitePathSum
  rw [← (Fin.consEquiv (fun _ : Fin (k+1) => I)).sum_comp
    (fun g => coeff edge o k g * (mono (fun a => letters d f o k a (g a)) g σ : ℂ)),
    Fintype.sum_prod_type]
  unfold Matrix.trace
  apply sum_congr rfl
  intro i _
  rw [diag_apply,diagonal_mul,word_entry]
  unfold sitePathSum
  rw [mul_sum]
  apply sum_congr rfl
  intro g _
  simp only [coeff,letters,Fin.consEquiv_apply,Fin.cons_zero,Fin.cons_succ,mono,
    Fin.prod_univ_succ,Complex.ofReal_mul]
  ring

open Classical in
/-- Every positive even moment of the normalized closed trace decays as n⁻²ʳ. -/
theorem flat_closed_trace_moment [Nonempty I] [Fintype Ω]
    (P : Law I Ω) (edge : ℕ → Matrix I I ℂ) (d : I → Ω → ℝ) (f : ℕ → I → Ω → ℝ)
    (hd : ∀ i, ∑ ω, P.p i ω * d i ω = 0) (hf : ∀ q i, ∑ ω, P.p i ω * f q i ω = 0)
    (bd : ∀ i ω, |d i ω| ≤ 1) (bf : ∀ q i ω, |f q i ω| ≤ 1)
    {C : ℝ} (hC : 0 ≤ C) (flat : ∀ q i j, ‖edge q i j‖ ≤ C / Real.sqrt (Fintype.card I))
    (o k r : ℕ) :
    (∑ σ : I → Ω, mass P σ * ‖normalizedTrace
       (diagonal (fun i => (d i (σ i) : ℂ)) * word edge f σ o k)‖^(2*r)) ≤
      ((r*(k+1) : ℕ) : ℝ)^(2*r*(k+1)) * C^(2*r*(k+1)) / (Fintype.card I : ℝ)^(2*r) := by
  let n : ℝ := Fintype.card I
  have hn : 0 < n := by dsimp [n]; exact_mod_cast Fintype.card_pos (α := I)
  have hb : 0 ≤ C / Real.sqrt n := div_nonneg hC (Real.sqrt_nonneg _)
  have hcenter (a : Fin (k+1)) (i : I) : ∑ ω, P.p i ω * letters d f o k a i ω = 0 := by
    refine Fin.cases (hd i) (fun j => hf (o+j) i) a
  have hcap (a : Fin (k+1)) (i : I) (ω : Ω) : |letters d f o k a i ω| ≤ 1 := by
    refine Fin.cases (bd i ω) (fun j => bf (o+j) i ω) a
  have est := RandomJointOpenPath.absolute_moment P (letters d f o k) hcenter hcap (coeff edge o k)
    (pow_nonneg hb (k+1)) (fun g => pathCoeff_bound edge hb flat o k (g 0) (g 0) _) r
  simp only [Fintype.card_fin,Nat.cast_mul,Nat.cast_pow] at est
  have hscale : n^(r*(k+1)) * (C/Real.sqrt n)^(2*r*(k+1)) = C^(2*r*(k+1)) := by
    rw [div_pow]
    have he : (Real.sqrt n)^(2*r*(k+1)) = n^(r*(k+1)) := by
      rw [Nat.mul_assoc, pow_mul, Real.sq_sqrt hn.le]
    rw [he]
    field_simp
  have hraw : (∑ σ : I → Ω, mass P σ * ‖sitePathSum (letters d f o k) (coeff edge o k) σ‖^(2*r)) ≤
      ((r*(k+1) : ℕ) : ℝ)^(2*r*(k+1)) * C^(2*r*(k+1)) := by
    apply est.trans_eq
    change _ * n^(r*(k+1)) * ((C/Real.sqrt n)^(k+1))^(2*r) = _
    rw [← pow_mul, Nat.mul_comm (k+1) (2*r),mul_assoc,hscale,Nat.cast_mul]
  simp only [normalizedTrace,trace_closed_word,norm_div,Complex.norm_natCast,
      div_pow,← mul_div_assoc,
    ← sum_div]
  exact div_le_div_of_nonneg_right hraw (by positivity)

open Classical in
/-- The cyclic trace is the normalized trace of the sampled product in the physical basis.
Only the equality of the observation bases at the two ends is needed. -/
theorem observed_closed_trace {B : Type*} (U : B → Matrix I I ℂ) (basis : ℕ → B)
    (d : I → Ω → ℝ) (f : ℕ → I → Ω → ℝ) (σ : I → Ω) (o k : ℕ)
    (hcycle : basis (o + k + 1) = basis o) :
    normalizedTrace ((U (basis o) * diagonal (fun i => (d i (σ i) : ℂ)) * (U (basis o))ᴴ) *
      sampledProduct U basis f σ o k) =
    normalizedTrace (diagonal (fun i => (d i (σ i) : ℂ)) * word (transitions U basis) f σ o k) := by
  have he := observed_word U basis f σ o k
  rw [hcycle] at he
  unfold normalizedTrace
  congr 1
  simp only [Matrix.mul_assoc]
  rw [Matrix.trace_mul_comm (U (basis o))]
  simp only [Matrix.mul_assoc,he]

end FourierCyclicTraceMoment

end

end Papers.fourier_ten_percent
