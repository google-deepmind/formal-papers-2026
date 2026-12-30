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

public import Mathlib.Analysis.Calculus.FDeriv.Pow
public import Papers.quantum_learning_and_measurement.StopFilter
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Derivatives of all ordered filter records

A gate phase may be any differentiable real function of a common
parameter in a real normed space. Its differential need not agree with
the other gates. All derivatives are taken at parameter zero.
-/

open Finset
noncomputable section
namespace QuantumLearning.StopFilter

open StopTail

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {n j t : ℕ} {q : ℕ → ℝ} {φ : ℕ → E → ℝ} {A : ℕ → E →L[ℝ] ℝ}

/-- Fields of `AtOrigin` for derivatives of all ordered filter records: `zero`, `deriv`. -/
structure AtOrigin (n : ℕ) (φ : ℕ → E → ℝ) (A : ℕ → E →L[ℝ] ℝ) : Prop where
  /-- `AtOrigin.zero` has type `∀ j < n, φ j 0 = 0`. -/
  zero : ∀ j < n, φ j 0 = 0
  /-- `AtOrigin.deriv` has type `∀ j < n, HasFDerivAt (φ j) (A j) 0`. -/
  deriv : ∀ j < n, HasFDerivAt (φ j) (A j) 0

theorem linear_origin (n : ℕ) (A : ℕ → E →L[ℝ] ℝ) :
    AtOrigin n (fun j => ⇑(A j)) A :=
  ⟨fun _ _ => map_zero _, fun j _ => (A j).hasFDerivAt⟩

/-- Twice the second amplitude's differential through the first k calls. -/
def response (p : ℕ → ℝ) (A : ℕ → E →L[ℝ] ℝ) (k : ℕ) : E →L[ℝ] ℝ :=
  ∑ i ∈ range k, √(p i) • A i

theorem response_at (p : ℕ → ℝ) (A : ℕ → E →L[ℝ] ℝ) (k : ℕ) (v : E) :
    response p A k v = ∑ i ∈ range k, A i v * √(p i) := by
  simp [response, mul_comm]

theorem full_response (h : Last n q t) (A : ℕ → E →L[ℝ] ℝ) :
    response (tail n q) A (t + 1) = response (tail n q) A n := by
  refine sum_subset (range_mono h.lt) fun i _ hi => ?_
  have hi' : t < i := le_of_not_gt (fun he => hi (mem_range.mpr he))
  simp [h.vanish i hi']

/-- The nominal first amplitude and the tangent in the second amplitude. -/
structure Amplitudes (u : E → State) (r : ℝ) (D : E →L[ℝ] ℝ) : Prop where
  /-- `Amplitudes.fst` has type `(u 0).1 = r`. -/
  fst : (u 0).1 = r
  /-- `Amplitudes.snd` has type `(u 0).2 = 0`. -/
  snd : (u 0).2 = 0
  /-- `Amplitudes.dfst` has type `HasFDerivAt (fun x => (u x).1) (0 : E →L[ℝ] ℝ) 0`. -/
  dfst : HasFDerivAt (fun x => (u x).1) (0 : E →L[ℝ] ℝ) 0
  /-- `Amplitudes.dsnd` has type `HasFDerivAt (fun x => (u x).2) ((2⁻¹ : ℝ) • D) 0`. -/
  dsnd : HasFDerivAt (fun x => (u x).2) ((2⁻¹ : ℝ) • D) 0

theorem Amplitudes.rotate_step {u : E → State} {r : ℝ} {D B : E →L[ℝ] ℝ}
    (hu : Amplitudes u r D) {ψ : E → ℝ} (hz : ψ 0 = 0) (hd : HasFDerivAt ψ B 0) :
    Amplitudes (fun x => rotate (ψ x) (u x)) r (D + r • B) := by
  have hc := (hd.const_mul (2⁻¹ : ℝ)).cos
  have hs := (hd.const_mul (2⁻¹ : ℝ)).sin
  constructor
  · simp [rotate, hz, hu.fst]
  · simp [rotate, hz, hu.snd]
  · refine ((hc.fun_mul hu.dfst).fun_sub (hs.fun_mul hu.dsnd)).congr_fderiv ?_
    simp [hz, hu.snd]
  · refine ((hs.fun_mul hu.dfst).fun_add (hc.fun_mul hu.dsnd)).congr_fderiv ?_
    ext v
    simp [hz, hu.fst]
    ring

theorem Amplitudes.keep_step {u : E → State} {D : E →L[ℝ] ℝ} {p : ℕ → ℝ}
    (hu : Amplitudes u (√(p j)) D) (hj : 0 < p j) (hn : 0 ≤ p (j + 1)) :
    Amplitudes (fun x => keep p j (u x)) (√(p (j + 1))) D := by
  refine ⟨?_, hu.snd, ?_, hu.dsnd⟩
  · simp only [keep, hu.fst, Real.sqrt_div hn, div_mul_cancel₀ _ (Real.sqrt_ne_zero'.mpr hj)]
  · exact (hu.dfst.const_mul _).congr_fderiv (smul_zero _)

theorem arrive_deriv (h : Last n q t) (ha : AtOrigin n φ A) (hj : j ≤ t) :
    Amplitudes (arrive (tail n q) φ j) (√(tail n q j)) (response (tail n q) A j) := by
  induction j with
  | zero =>
    simp only [h.law.tail_zero, Real.sqrt_one, response, range_zero, sum_empty]
    refine ⟨rfl, rfl, hasFDerivAt_const _ _, ?_⟩
    rw [smul_zero]
    exact hasFDerivAt_const _ _
  | succ j ih =>
    have hjn : j < n := (Nat.le_of_succ_le hj).trans_lt h.lt
    have hu := (ih (Nat.le_of_succ_le hj)).rotate_step (ha.zero j hjn) (ha.deriv j hjn)
    rw [response, sum_range_succ]
    exact hu.keep_step (h.reached (Nat.le_of_succ_le hj)) (h.law.tail_nonneg _)

theorem outgoing_deriv (h : Last n q t) (ha : AtOrigin n φ A) (hj : j ≤ t) :
    Amplitudes (outgoing (tail n q) φ j) (√(tail n q j)) (response (tail n q) A (j + 1)) := by
  rw [response, sum_range_succ]
  exact (arrive_deriv h ha hj).rotate_step (ha.zero j (hj.trans_lt h.lt))
    (ha.deriv j (hj.trans_lt h.lt))

/-- Nominal ending mass on each nonterminal record, including null records. -/
theorem early_zero (h : Last n q t) (ha : AtOrigin n φ A) (hj : j < t) :
    early (tail n q) φ j 0 = q j := by
  have hu := arrive_deriv h ha hj.le
  have hv := arrive_deriv h ha (show j + 1 ≤ t from hj)
  rw [early_mass φ h hj]
  simp only [mass, hu.fst, hu.snd, hv.fst, hv.snd, Real.sq_sqrt (h.law.tail_nonneg _)]
  rw [add_sub_add_right_eq_sub, tail_diff q (hj.trans h.lt)]

theorem early_deriv (h : Last n q t) (ha : AtOrigin n φ A) (hj : j < t) :
    HasFDerivAt (early (tail n q) φ j) (0 : E →L[ℝ] ℝ) 0 := by
  have hd := (outgoing_deriv h ha hj.le).dfst
  refine (((hd.const_mul _).pow 2).fun_add (hasFDerivAt_const (0 ^ 2 : ℝ) 0)).congr_fderiv ?_
  simp

theorem terminal_zero (h : Last n q t) (ha : AtOrigin n φ A) (b : Bool) :
    terminal (tail n q) φ t b 0 = tail n q t / 2 := by
  have hu := outgoing_deriv h ha le_rfl
  simp only [terminal, readout, hu.fst, hu.snd, mul_zero, add_zero,
    Real.sq_sqrt h.pos.le]
  ring

/-- The two terminal signs have opposite covectors of derivatives. -/
theorem terminal_deriv (h : Last n q t) (ha : AtOrigin n φ A) (b : Bool) :
    HasFDerivAt (terminal (tail n q) φ t b)
      ((sign b * √(tail n q t) / 2) • response (tail n q) A n) 0 := by
  have hu := outgoing_deriv h ha le_rfl
  rw [full_response h] at hu
  have hd := hu.dfst.fun_add (hu.dsnd.const_mul (sign b))
  refine ((hd.pow 2).const_mul (2⁻¹ : ℝ)).congr_fderiv ?_
  ext v
  simp [hu.fst, hu.snd]
  ring

/-- Forgetting the sign gives exactly the prescribed distribution of durations. -/
theorem duration_zero (h : Last n q t) (ha : AtOrigin n φ A) (hj : j < n) :
    (∑ r, if index r = j then law (tail n q) φ t r 0 else 0) = q j := by
  rw [Fintype.sum_sum_type, Fintype.sum_bool]
  change (∑ i : Fin t, if i.val = j then early (tail n q) φ i.val 0 else 0) +
    ((if t = j then terminal (tail n q) φ t true 0 else 0) +
      (if t = j then terminal (tail n q) φ t false 0 else 0)) = q j
  simp only [terminal_zero h ha]
  rw [Fin.sum_univ_eq_sum_range
    (fun i => if i = j then early (tail n q) φ i 0 else 0), sum_ite_eq']
  simp only [mem_range]
  rcases lt_trichotomy j t with hlt | rfl | hgt
  · simp [hlt, hlt.ne', early_zero h ha hlt]
  · simp only [lt_self_iff_false, ↓reduceIte, zero_add, h.final_mass]
    ring
  · simp [hgt.not_gt, hgt.ne, h.zero_mass hgt hj]


end QuantumLearning.StopFilter
end

end Papers.quantum_learning_and_measurement
