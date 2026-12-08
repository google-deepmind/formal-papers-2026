module

/-
Source paper: Zejia Chen, Chunyang Wang, and Xinyuan Zhang,
"Zero-freeness for Random Regular Graphs up to the Replica Symmetry Breaking Threshold",
arXiv:2610.40510v2 (2026), Section 5.1 (Proposition 5.3(2)) and Appendix D.3 (Proof of
Proposition 5.3(2) and Complex Outer-Box Cutoff for Lemma 5.5(1)).
-/

public import Papers.arxiv_2610_40510.ProfileMomentsCore
public import Papers.arxiv_2610_40510.ShortCycleFactors

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import TauCeti.Probability.Distributions.Uniform.Finite

/-!
# First-Moment Profile Bounds (Proposition 5.3(2)) and Complex Outer-Box Cutoff

Formalization of Proposition 5.3(2) (`prop:profile-moments`), the global real first-moment
polynomial bound, and the complex outer-box exponential cutoff in the proof of Lemma 5.5(1)
(Appendix D.3) of Zejia Chen, Chunyang Wang, and Xinyuan Zhang, *Zero-freeness for Random Regular
Graphs up to the Replica Symmetry Breaking Threshold* (arXiv:2610.40510v2).

This module re-exports both `Papers.arxiv_2610_40510.ProfileMomentsCore` (uniform Stirling bounds,
complex modulus rate `Ψ_z`, and Proposition 5.3(1)) and `Papers.arxiv_2610_40510.ShortCycleFactors`
(Definition 3.1, short-cycle counts, `(B1)`, trace factors `δ_ℓ(z)`, `(B3)`, and nonvanishing
`1 + δ_ℓ(z) ≠ 0`).

## Main declarations

* `finKLDivergence_edge_ge_two_mul_vertex`, `profileBetheRate_le_neg_eighth_sq`,
  `profileBetheRateEReal_le_neg_eighth_sq`, `profileBetheRate_le_neg_eighth_of_nonpos_eigenvalues`,
  `profileBetheRate_hardcore_le`, `profileBetheRate_potts_le`, `cmFirstMoment_real_le_poly`:
  Proposition 5.3(2), establishing `D_KL(Q ‖ P) ≥ 2 D_KL(ρ ‖ π)`,
  `Φ_s(ρ, Q) ≤ -(1/8) (‖ρ - π(s)‖₂² + ‖Q - P(s)‖_F²)`, explicit hardcore and Potts instantiations,
  and the global real first-moment upper bound `𝔼_{CM_{n,d}}[𝒵_G(s)] ≤ (n + 1)^C`.
* `complexProfileModRate_uniform_neg_gap`, `cmFirstMomentOnSet`, `complex_outer_box_cutoff`,
  `potts_outer_box_cutoff`, `hardcoreKernelFin2`, `hardcore_outer_box_cutoff`:
  uniform negative rate gap `Ψ_z(ρ, Q) ≤ -η` outside any open neighborhood `U` of `π(t)` on a
  complex disk `ball t r₀`, giving the uniform exponential tail cutoff
  `‖a_n(z) - a_{n,U}(z)‖ ≤ (n + 1)^C exp(-η n) → 0`.
-/

public section

open Complex Filter Matrix MeasureTheory Metric ProbabilityTheory Set Topology
open scoped BigOperators ENNReal Finset Matrix

namespace Papers.arxiv_2610_40510

/-! ### 1. Proposition 5.3(2): Global Quadratic Rate Bound and Real First-Moment Bound -/

section Prop53Part2AndGlobalMoment

private lemma half_le_log_two : (1 / 2 : ℝ) ≤ Real.log 2 := by
  have h1 : (1 / 2 : ℝ) ≤ Real.exp (-1 / 2 : ℝ) := by
    linarith [Real.add_one_le_exp (-1 / 2 : ℝ)]
  have h2 : Real.exp (1 / 2 : ℝ) ≤ 2 := by
    have hmul := mul_le_mul_of_nonneg_right h1 (Real.exp_pos (1 / 2 : ℝ)).le
    rw [show (-1 / 2 : ℝ) = -(1 / 2 : ℝ) by ring, Real.exp_neg,
      inv_mul_cancel₀ (Real.exp_pos _).ne'] at hmul
    linarith
  simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos (1 / 2 : ℝ)) h2

/-- **Entropy variational inequality (Appendix D.3, Proof of Prop. 5.3(2))**:
when `ρᵀ M ρ ≤ 1` for a symmetric nonnegative edge marginal `P₀` with positive vertex marginal
`π₀`, every edge marginal `(ρ, Q)` with `Q ≪ P₀` satisfies `D_KL(Q ‖ P₀) ≥ 2 D_KL(ρ ‖ π₀)`. -/
theorem finKLDivergence_edge_ge_two_mul_vertex {Ω : Type*} [Fintype Ω]
    {π₀ ρ : Ω → ℝ} {P₀ Q : Ω → Ω → ℝ}
    (hπ_pos : ∀ a : Ω, 0 < π₀ a) (hP_nn : ∀ a b : Ω, 0 ≤ P₀ a b)
    (hmarg : IsEdgeMarginal ρ Q) (hsupp : ∀ a b : Ω, P₀ a b = 0 → Q a b = 0)
    (hquad : ∑ a : Ω, ∑ b : Ω, ρ a * (P₀ a b / (π₀ a * π₀ b)) * ρ b ≤ 1) :
    2 * finKLDivergence ρ π₀ ≤
      finKLDivergence (Function.uncurry Q) (Function.uncurry P₀) := by
  let S : ℝ := ∑ a : Ω, ∑ b : Ω, ρ a * (P₀ a b / (π₀ a * π₀ b)) * ρ b
  have hQ_sum : ∑ a : Ω, ∑ b : Ω, Q a b = 1 := by
    simp_rw [hmarg.2.2.2.2]; exact hmarg.2.1
  have hQ_ex : ∃ a₀ b₀ : Ω, 0 < Q a₀ b₀ := by
    by_contra hall
    push Not at hall
    have h0 : ∑ a : Ω, ∑ b : Ω, Q a b = 0 := Finset.sum_eq_zero fun a _ ↦
      Finset.sum_eq_zero fun b _ ↦ le_antisymm (hall a b) (hmarg.2.2.1 a b)
    linarith
  rcases hQ_ex with ⟨a₀, b₀, hQ₀⟩
  have hS_pos : 0 < S := by
    have hP₀ : 0 < P₀ a₀ b₀ :=
      lt_of_le_of_ne (hP_nn a₀ b₀) (Ne.symm fun h ↦ hQ₀.ne' (hsupp a₀ b₀ h))
    have hρa₀ : 0 < ρ a₀ := hQ₀.trans_le (hmarg.2.2.2.2 a₀ ▸
      Finset.single_le_sum (fun b _ ↦ hmarg.2.2.1 a₀ b) (Finset.mem_univ b₀))
    have hρb₀ : 0 < ρ b₀ := hQ₀.trans_le (hmarg.2.2.2.2 b₀ ▸ hmarg.2.2.2.1 a₀ b₀ ▸
      Finset.single_le_sum (fun a _ ↦ hmarg.2.2.1 b₀ a) (Finset.mem_univ a₀))
    have hterm_pos : 0 < ρ a₀ * (P₀ a₀ b₀ / (π₀ a₀ * π₀ b₀)) * ρ b₀ := by
      have := hπ_pos a₀; have := hπ_pos b₀; positivity
    have hnn : ∀ a b : Ω, 0 ≤ ρ a * (P₀ a b / (π₀ a * π₀ b)) * ρ b := fun a b ↦ by
      have := hmarg.1 a; have := hmarg.1 b; have := hP_nn a b
      have := hπ_pos a; have := hπ_pos b; positivity
    exact hterm_pos.trans_le ((Finset.single_le_sum (fun b _ ↦ hnn a₀ b) (Finset.mem_univ b₀)).trans
      (Finset.single_le_sum (fun a _ ↦ Finset.sum_nonneg fun b _ ↦ hnn a b) (Finset.mem_univ a₀)))
  let R : Ω → Ω → ℝ := fun a b ↦ ρ a * (P₀ a b / (π₀ a * π₀ b)) * ρ b / S
  have hR_nn : ∀ p : Ω × Ω, 0 ≤ Function.uncurry R p := fun ⟨a, b⟩ ↦ by
    have := hmarg.1 a; have := hmarg.1 b; have := hP_nn a b
    have := hπ_pos a; have := hπ_pos b
    simp only [Function.uncurry, R]; positivity
  have hR_sum : ∑ p : Ω × Ω, Function.uncurry R p = 1 := by
    rw [Fintype.sum_prod_type]
    simp only [Function.uncurry, R, ← Finset.sum_div]
    exact div_self hS_pos.ne'
  have hQ_supp_R : ∀ p : Ω × Ω, Function.uncurry R p = 0 → Function.uncurry Q p = 0 := by
    rintro ⟨a, b⟩ hR0
    by_contra hQne
    have hQpos : 0 < Q a b := lt_of_le_of_ne (hmarg.2.2.1 a b) (Ne.symm hQne)
    have hPpos : 0 < P₀ a b := lt_of_le_of_ne (hP_nn a b) (Ne.symm fun h ↦ hQne (hsupp a b h))
    have hρa : 0 < ρ a := hQpos.trans_le (hmarg.2.2.2.2 a ▸
      Finset.single_le_sum (fun c _ ↦ hmarg.2.2.1 a c) (Finset.mem_univ b))
    have hρb : 0 < ρ b := hQpos.trans_le (hmarg.2.2.2.2 b ▸ hmarg.2.2.2.1 a b ▸
      Finset.single_le_sum (fun c _ ↦ hmarg.2.2.1 b c) (Finset.mem_univ a))
    have hRpos : 0 < Function.uncurry R (a, b) := by
      have := hπ_pos a; have := hπ_pos b
      simp only [Function.uncurry, R]; positivity
    exact hRpos.ne' hR0
  have hKL_QR : 0 ≤ finKLDivergence (Function.uncurry Q) (Function.uncurry R) :=
    finKLDivergence_nonneg (fun p ↦ hmarg.2.2.1 p.1 p.2)
      (by rw [Fintype.sum_prod_type]; exact hQ_sum) hR_nn hR_sum hQ_supp_R
  have hident : finKLDivergence (Function.uncurry Q) (Function.uncurry P₀) -
      finKLDivergence (Function.uncurry Q) (Function.uncurry R) =
      2 * finKLDivergence ρ π₀ - Real.log S := by
    simp only [finKLDivergence, Fintype.sum_prod_type, Function.uncurry, ← Finset.sum_sub_distrib]
    have hpt : ∀ a b : Ω, Q a b * Real.log (Q a b / P₀ a b) - Q a b * Real.log (Q a b / R a b) =
        Q a b * Real.log (ρ a / π₀ a) + Q a b * Real.log (ρ b / π₀ b) - Q a b * Real.log S := by
      intro a b
      by_cases hQ0 : Q a b = 0
      · simp [hQ0]
      have hQpos : 0 < Q a b := lt_of_le_of_ne (hmarg.2.2.1 a b) (Ne.symm hQ0)
      have hPpos : 0 < P₀ a b := lt_of_le_of_ne (hP_nn a b) (Ne.symm fun h ↦ hQ0 (hsupp a b h))
      have hρa : 0 < ρ a := hQpos.trans_le (hmarg.2.2.2.2 a ▸
        Finset.single_le_sum (fun c _ ↦ hmarg.2.2.1 a c) (Finset.mem_univ b))
      have hρb : 0 < ρ b := hQpos.trans_le (hmarg.2.2.2.2 b ▸ hmarg.2.2.2.1 a b ▸
        Finset.single_le_sum (fun c _ ↦ hmarg.2.2.1 b c) (Finset.mem_univ a))
      have hRpos : 0 < R a b := by
        have := hπ_pos a; have := hπ_pos b
        simp only [R]; positivity
      rw [← mul_sub, ← Real.log_div (div_pos hQpos hPpos).ne' (div_pos hQpos hRpos).ne',
        show (Q a b / P₀ a b) / (Q a b / R a b) = (ρ a / π₀ a) * (ρ b / π₀ b) / S by
          simp only [R]; field_simp [hQpos.ne', hPpos.ne', (hπ_pos a).ne', (hπ_pos b).ne',
            hS_pos.ne'],
        Real.log_div (mul_pos (div_pos hρa (hπ_pos a)) (div_pos hρb (hπ_pos b))).ne' hS_pos.ne',
        Real.log_mul (div_pos hρa (hπ_pos a)).ne' (div_pos hρb (hπ_pos b)).ne']
      ring
    simp_rw [hpt, Finset.sum_sub_distrib, Finset.sum_add_distrib]
    have hA : ∑ a : Ω, ∑ b : Ω, Q a b * Real.log (ρ a / π₀ a) =
        ∑ a : Ω, ρ a * Real.log (ρ a / π₀ a) :=
      Finset.sum_congr rfl fun a _ ↦ by rw [← Finset.sum_mul, hmarg.2.2.2.2 a]
    have hB : ∑ a : Ω, ∑ b : Ω, Q a b * Real.log (ρ b / π₀ b) =
        ∑ a : Ω, ρ a * Real.log (ρ a / π₀ a) := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun b _ ↦ by
        simp_rw [hmarg.2.2.2.1 _ b, ← Finset.sum_mul, hmarg.2.2.2.2 b]
    have hC : ∑ a : Ω, ∑ b : Ω, Q a b * Real.log S = Real.log S := by
      simp_rw [← Finset.sum_mul, hQ_sum, one_mul]
    rw [hA, hB, hC]; ring
  have hlogS : Real.log S ≤ 0 := Real.log_nonpos hS_pos.le hquad
  linarith

/-- **Proposition 5.3, Part 2 (`prop:profile-moments`)**: for `d ≥ 3`, whenever `ρᵀ M ρ ≤ 1`,
every edge marginal `(ρ, Q)` with `Q ≪ P₀` satisfies
`Φ(ρ, Q) ≤ -(1/8) (‖ρ - π₀‖₂² + ‖Q - P₀‖_F²)`. -/
theorem profileBetheRate_le_neg_eighth_sq {Ω : Type*} [Fintype Ω] {d : ℕ} (hd : 3 ≤ d)
    {π₀ ρ : Ω → ℝ} {P₀ Q : Ω → Ω → ℝ}
    (hπ_pos : ∀ a : Ω, 0 < π₀ a) (hπ_sum : ∑ a : Ω, π₀ a = 1)
    (hP_nn : ∀ a b : Ω, 0 ≤ P₀ a b) (hrow : ∀ a : Ω, ∑ b : Ω, P₀ a b = π₀ a)
    (hmarg : IsEdgeMarginal ρ Q) (hsupp : ∀ a b : Ω, P₀ a b = 0 → Q a b = 0)
    (hquad : ∑ a : Ω, ∑ b : Ω, ρ a * (P₀ a b / (π₀ a * π₀ b)) * ρ b ≤ 1) :
    profileBetheRate d π₀ P₀ ρ Q ≤
      -(1 / 8 : ℝ) * ((∑ a : Ω, (ρ a - π₀ a) ^ 2) + ∑ a : Ω, ∑ b : Ω, (Q a b - P₀ a b) ^ 2) := by
  have hd3 : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hQ_sum : ∑ p : Ω × Ω, Function.uncurry Q p = 1 := by
    rw [Fintype.sum_prod_type]; simp_rw [Function.uncurry, hmarg.2.2.2.2]; exact hmarg.2.1
  have hP_sum : ∑ p : Ω × Ω, Function.uncurry P₀ p = 1 := by
    rw [Fintype.sum_prod_type]; simp_rw [Function.uncurry, hrow]; exact hπ_sum
  have hD1_pin : (1 / 2 : ℝ) * ∑ a : Ω, (ρ a - π₀ a) ^ 2 ≤ finKLDivergence ρ π₀ :=
    finKLDivergence_sq_le hmarg.1 hmarg.2.1 (fun a ↦ (hπ_pos a).le) hπ_sum
      (fun a h0 ↦ absurd h0 (hπ_pos a).ne')
  have hD2_pin : (1 / 2 : ℝ) * ∑ a : Ω, ∑ b : Ω, (Q a b - P₀ a b) ^ 2 ≤
      finKLDivergence (Function.uncurry Q) (Function.uncurry P₀) := by
    have h := finKLDivergence_sq_le (fun p : Ω × Ω ↦ hmarg.2.2.1 p.1 p.2) hQ_sum
      (fun p : Ω × Ω ↦ hP_nn p.1 p.2) hP_sum (fun p hp ↦ hsupp p.1 p.2 hp)
    rw [Fintype.sum_prod_type] at h
    exact h
  have hD1_nn : 0 ≤ finKLDivergence ρ π₀ :=
    (by positivity : (0 : ℝ) ≤ (1 / 2) * ∑ a : Ω, (ρ a - π₀ a) ^ 2).trans hD1_pin
  have hD2_ge : 2 * finKLDivergence ρ π₀ ≤
      finKLDivergence (Function.uncurry Q) (Function.uncurry P₀) :=
    finKLDivergence_edge_ge_two_mul_vertex hπ_pos hP_nn hmarg hsupp hquad
  have hsq1_nn : 0 ≤ ∑ a : Ω, (ρ a - π₀ a) ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hPhi1 : profileBetheRate d π₀ P₀ ρ Q ≤ -finKLDivergence ρ π₀ := by
    unfold profileBetheRate; nlinarith
  have hPhi2 : profileBetheRate d π₀ P₀ ρ Q ≤
      -(1 / 2 : ℝ) * finKLDivergence (Function.uncurry Q) (Function.uncurry P₀) := by
    unfold profileBetheRate; nlinarith
  linarith

/-- Extended-real form of Proposition 5.3(2), handling `Q ⋬ P₀` (`Φ = ⊥`). -/
theorem profileBetheRateEReal_le_neg_eighth_sq {Ω : Type*} [Fintype Ω] {d : ℕ} (hd : 3 ≤ d)
    {π₀ ρ : Ω → ℝ} {P₀ Q : Ω → Ω → ℝ}
    (hπ_pos : ∀ a : Ω, 0 < π₀ a) (hπ_sum : ∑ a : Ω, π₀ a = 1)
    (hP_nn : ∀ a b : Ω, 0 ≤ P₀ a b) (hrow : ∀ a : Ω, ∑ b : Ω, P₀ a b = π₀ a)
    (hmarg : IsEdgeMarginal ρ Q)
    (hquad : ∑ a : Ω, ∑ b : Ω, ρ a * (P₀ a b / (π₀ a * π₀ b)) * ρ b ≤ 1) :
    profileBetheRateEReal d π₀ P₀ ρ Q ≤
      ((-(1 / 8 : ℝ) * ((∑ a : Ω, (ρ a - π₀ a) ^ 2) +
        ∑ a : Ω, ∑ b : Ω, (Q a b - P₀ a b) ^ 2) : ℝ) : EReal) := by
  by_cases hsupp : ∀ a b : Ω, P₀ a b = 0 → Q a b = 0
  · rw [profileBetheRateEReal, ite_eq_left hsupp, EReal.coe_le_coe_iff]
    exact profileBetheRate_le_neg_eighth_sq hd hπ_pos hπ_sum hP_nn hrow hmarg hsupp hquad
  · rw [profileBetheRateEReal, ite_eq_right hsupp]; exact bot_le

/-- Proposition 5.3(2) under nonpositive real nonconstant eigenvalues of `K_s`. -/
theorem profileBetheRate_le_neg_eighth_of_nonpos_eigenvalues {Ω : Type*} [Fintype Ω]
    {d : ℕ} (hd : 3 ≤ d) {bk : BetheKernel Ω} {s : ℝ} {π₀ : Ω → ℝ} {P₀ : Matrix Ω Ω ℝ}
    (hP_eq : ∀ a b : Ω, bk.P (s : ℂ) a b = (P₀ a b : ℂ))
    (hP_nn : ∀ a b : Ω, 0 ≤ P₀ a b) (hπ_pos : ∀ a : Ω, 0 < π₀ a)
    (hπ_sum : ∑ a : Ω, π₀ a = 1) (hP_symm : P₀.IsSymm) (hrow : ∀ a : Ω, ∑ b : Ω, P₀ a b = π₀ a)
    (hnonpos : ∀ κ : ℝ, IsNonconstantEigenvalue bk (s : ℂ) (κ : ℂ) → κ ≤ 0)
    {ρ : Ω → ℝ} {Q : Ω → Ω → ℝ} (hmarg : IsEdgeMarginal ρ Q)
    (hsupp : ∀ a b : Ω, P₀ a b = 0 → Q a b = 0) :
    profileBetheRate d π₀ P₀ ρ Q ≤
      -(1 / 8 : ℝ) * ((∑ a : Ω, (ρ a - π₀ a) ^ 2) + ∑ a : Ω, ∑ b : Ω, (Q a b - P₀ a b) ^ 2) :=
  profileBetheRate_le_neg_eighth_sq hd hπ_pos hπ_sum hP_nn hrow hmarg hsupp
    (quadForm_M_le_one_of_nonpos_eigenvalues hP_eq hπ_pos hπ_sum hP_symm hrow hnonpos hmarg.2.1)

/-- Explicit Proposition 5.3(2) instantiation for the hardcore model (`d ≥ 3`, `α ∈ (0, 1/2)`). -/
theorem profileBetheRate_hardcore_le {d : ℕ} (hd : 3 ≤ d) {α : ℝ} (hα : 0 < α) (hα2 : α < 1 / 2)
    {ρ : Bool → ℝ} {Q : Bool → Bool → ℝ} (hmarg : IsEdgeMarginal ρ Q)
    (hsupp : Q true true = 0) :
    let π₀ : Bool → ℝ := fun a ↦ if a then α else 1 - α
    let P₀ : Bool → Bool → ℝ := fun a b ↦ match a, b with
      | false, false => 1 - 2 * α | true, true => 0 | _, _ => α
    profileBetheRate d π₀ P₀ ρ Q ≤
      -(1 / 8 : ℝ) * ((∑ a : Bool, (ρ a - π₀ a) ^ 2) +
        ∑ a : Bool, ∑ b : Bool, (Q a b - P₀ a b) ^ 2) := by
  intro π₀ P₀
  exact profileBetheRate_le_neg_eighth_of_nonpos_eigenvalues (bk := hardcoreKernel d) hd (s := α)
    (π₀ := π₀) (P₀ := Matrix.of P₀)
    (fun a b ↦ by cases a <;> cases b <;> simp [hardcoreKernel, P₀])
    (fun a b ↦ by cases a <;> cases b <;> simp [P₀] <;> linarith)
    (fun a ↦ by cases a <;> simp [π₀] <;> linarith)
    (by simp [π₀])
    (by ext a b; cases a <;> cases b <;> rfl)
    (fun a ↦ by cases a <;> simp [π₀, P₀]; ring)
    (fun _ hκ ↦ hardcore_nonconstant_eigenvalue_nonpos d hα hα2 hκ)
    hmarg (fun a b h0 ↦ by
      cases a <;> cases b
      · exfalso; simp only [Matrix.of_apply, P₀] at h0; linarith
      · exfalso; simp only [Matrix.of_apply, P₀] at h0; linarith
      · exfalso; simp only [Matrix.of_apply, P₀] at h0; linarith
      · exact hsupp)

/-- Explicit Proposition 5.3(2) instantiation for the antiferromagnetic Potts / proper coloring
model (`d ≥ 3`, `q ≥ 2`, `β ∈ [0, 1]`). -/
theorem profileBetheRate_potts_le {d q : ℕ} (hd : 3 ≤ d) (hq : 2 ≤ q) {β : ℝ} (hβ0 : 0 ≤ β)
    (hβ1 : β ≤ 1) {ρ : Fin q → ℝ} {Q : Fin q → Fin q → ℝ} (hmarg : IsEdgeMarginal ρ Q)
    (hsupp : β = 0 → ∀ a : Fin q, Q a a = 0) :
    let π₀ : Fin q → ℝ := fun _ ↦ 1 / (q : ℝ)
    let P₀ : Fin q → Fin q → ℝ := fun a b ↦
      (if a = b then β else 1) / ((q : ℝ) * ((q : ℝ) - 1 + β))
    profileBetheRate d π₀ P₀ ρ Q ≤
      -(1 / 8 : ℝ) * ((∑ a : Fin q, (ρ a - π₀ a) ^ 2) +
        ∑ a : Fin q, ∑ b : Fin q, (Q a b - P₀ a b) ^ 2) := by
  intro π₀ P₀
  have hqR : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  have hden_pos : (0 : ℝ) < (q : ℝ) - 1 + β := by linarith
  exact profileBetheRate_le_neg_eighth_of_nonpos_eigenvalues (bk := pottsKernel d q) hd (s := β)
    (π₀ := π₀) (P₀ := Matrix.of P₀)
    (fun a b ↦ by simp only [pottsKernel, Matrix.of_apply, P₀]; split_ifs <;> push_cast <;> rfl)
    (fun a b ↦ by simp only [Matrix.of_apply, P₀]; split_ifs <;> positivity)
    (fun _ ↦ by dsimp only [π₀]; positivity)
    (by simp [π₀, Finset.sum_const, nsmul_eq_mul, mul_inv_cancel₀ (by linarith : (q : ℝ) ≠ 0)])
    (by ext a b; simp [P₀, eq_comm])
    (fun a ↦ by
      have hsum : (∑ b : Fin q, if a = b then β else (1 : ℝ)) = (q : ℝ) - 1 + β := by
        rw [show (∑ b : Fin q, if a = b then β else (1 : ℝ)) =
            (∑ b : Fin q, if b = a then β - 1 else 0) + ∑ _b : Fin q, (1 : ℝ) by
          rw [← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun b _ ↦ by by_cases h : a = b <;> simp [h, eq_comm]]
        simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Finset.sum_const,
          Finset.card_fin, nsmul_eq_mul, mul_one]; ring
      simp only [Matrix.of_apply, P₀, π₀, ← Finset.sum_div, hsum]
      field_simp [(by linarith : (q : ℝ) ≠ 0), hden_pos.ne'])
    (fun _ hκ ↦ potts_nonconstant_eigenvalue_nonpos d hq hβ0 hβ1 hκ)
    hmarg (fun a b h0 ↦ by
      simp only [Matrix.of_apply, P₀, div_eq_zero_iff,
        show (q : ℝ) * ((q : ℝ) - 1 + β) ≠ 0 by positivity, or_false] at h0
      by_cases hab : a = b
      · subst hab; simp only [↓reduceIte] at h0; exact hsupp h0 a
      · simp only [hab, ↓reduceIte, one_ne_zero] at h0)

/-- Finite set of all feasible integer profiles `(vCount, E)` at `(n, d, m)`. -/
@[expose] noncomputable def feasibleProfilesFinset (n d m : ℕ) :
    Finset ((Fin m → ℕ) × (Fin m → Fin m → ℕ)) :=
  open scoped Classical in
  ((Fintype.piFinset fun _ : Fin m ↦ Finset.range (n + 1)) ×ˢ
    (Fintype.piFinset fun _ : Fin m ↦ Fintype.piFinset fun _ : Fin m ↦
      Finset.range (d * n + 1))).filter
    fun p ↦ IsFeasibleProfile n d m p.1 p.2

theorem mem_feasibleProfilesFinset {n d m : ℕ} {p : (Fin m → ℕ) × (Fin m → Fin m → ℕ)} :
    p ∈ feasibleProfilesFinset n d m ↔ IsFeasibleProfile n d m p.1 p.2 := by
  classical
  simp only [feasibleProfilesFinset, Finset.mem_filter, Finset.mem_product, Fintype.mem_piFinset,
    Finset.mem_range, and_iff_right_iff_imp]
  intro hfeas
  refine ⟨fun a ↦ ?_, fun a b ↦ ?_⟩
  · have hle : p.1 a ≤ n := hfeas.1 ▸
      Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ a)
    omega
  · have h1 : p.2 a b ≤ d * p.1 a := hfeas.2.2.1 a ▸
      Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ b)
    have h2 : p.1 a ≤ n := hfeas.1 ▸
      Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ a)
    have h3 : d * p.1 a ≤ d * n := Nat.mul_le_mul_left d h2
    omega

theorem card_feasibleProfilesFinset_le (n d m : ℕ) (hd : 1 ≤ d) :
    (#(feasibleProfilesFinset n d m) : ℝ) ≤
      (d : ℝ) ^ (m * m) * ((n : ℝ) + 1) ^ (m + m * m) := by
  classical
  have hle_nat : #(feasibleProfilesFinset n d m) ≤ (n + 1) ^ m * (d * n + 1) ^ (m * m) := by
    calc #(feasibleProfilesFinset n d m)
        ≤ #((Fintype.piFinset fun _ : Fin m ↦ Finset.range (n + 1)) ×ˢ
            (Fintype.piFinset fun _ : Fin m ↦ Fintype.piFinset fun _ : Fin m ↦
              Finset.range (d * n + 1))) := Finset.card_filter_le _ _
      _ = (n + 1) ^ m * (d * n + 1) ^ (m * m) := by
            simp only [Finset.card_product, Fintype.card_piFinset, Finset.card_range,
              Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← pow_mul]
  have hdn : (d * n + 1 : ℕ) ≤ d * (n + 1) := by nlinarith
  have hnat2 : (n + 1) ^ m * (d * n + 1) ^ (m * m) ≤ d ^ (m * m) * (n + 1) ^ (m + m * m) := by
    calc (n + 1) ^ m * (d * n + 1) ^ (m * m)
        ≤ (n + 1) ^ m * (d * (n + 1)) ^ (m * m) :=
            Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hdn _)
      _ = d ^ (m * m) * (n + 1) ^ (m + m * m) := by rw [mul_pow, pow_add]; ring
  exact_mod_cast hle_nat.trans hnat2

theorem spinProfile_mem_feasibleProfilesFinset {n d m : ℕ} (σ : Fin n → Fin m)
    {g : RegPairing d n} (hg : SimpleGraph.IsPairing g) :
    spinProfile σ g ∈ feasibleProfilesFinset n d m := by
  rw [mem_feasibleProfilesFinset]
  refine ⟨?_, fun a b ↦ ?_, fun a ↦ ?_, fun a ↦ ?_⟩
  · simp only [spinProfile, vertexSpinCount]
    rw [← Finset.card_eq_sum_card_fiberwise (f := σ) (s := Finset.univ) (t := Finset.univ)
      (fun _ _ ↦ Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
  · simp only [spinProfile, halfEdgeEdgeCount]
    refine Finset.card_nbij g (fun x hx ↦ ?_) (fun _ _ _ _ h ↦ g.injective h) (fun y hy ↦ ?_)
    · rw [Finset.mem_coe, Finset.mem_filter] at hx ⊢
      exact ⟨Finset.mem_univ _, hx.2.2, by rw [hg.apply_apply]; exact hx.2.1⟩
    · rw [Finset.mem_coe, Finset.mem_filter] at hy
      exact ⟨g y, Finset.mem_coe.mpr (Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, hy.2.2, by rw [hg.apply_apply]; exact hy.2.1⟩), hg.apply_apply y⟩
  · simp only [spinProfile, halfEdgeEdgeCount, vertexSpinCount]
    have hfib : ∑ b : Fin m, #(Finset.univ.filter fun x : RegHalfEdge d n ↦
          σ x.1 = a ∧ σ (g x).1 = b) =
        #(Finset.univ.filter fun x : RegHalfEdge d n ↦ σ x.1 = a) := by
      rw [Finset.card_eq_sum_card_fiberwise (f := fun x : RegHalfEdge d n ↦ σ (g x).1)
        (t := Finset.univ) (fun _ _ ↦ Finset.mem_univ _)]
      exact Finset.sum_congr rfl fun b _ ↦ congrArg Finset.card (by ext x; simp)
    rw [hfib, show (Finset.univ.filter fun x : RegHalfEdge d n ↦ σ x.1 = a) =
        (Finset.univ.filter fun v : Fin n ↦ σ v = a).sigma (fun _ ↦ Finset.univ) by
      ext ⟨v, i⟩; simp,
      Finset.card_sigma, Finset.sum_const, smul_eq_mul, Finset.card_fin, mul_comm]
  · simp only [spinProfile, halfEdgeEdgeCount]
    let S : Finset (RegHalfEdge d n) :=
      Finset.univ.filter fun x : RegHalfEdge d n ↦ σ x.1 = a ∧ σ (g x).1 = a
    let Eset : Finset (Sym2 (RegHalfEdge d n)) := S.image fun x ↦ s(x, g x)
    have hcard : #S = ∑ e ∈ Eset, #(S.filter fun x ↦ s(x, g x) = e) :=
      Finset.card_eq_sum_card_fiberwise fun x hx ↦ Finset.mem_image_of_mem _ hx
    have h2 : ∀ e ∈ Eset, #(S.filter fun x ↦ s(x, g x) = e) = 2 := fun e he ↦ by
      rcases Finset.mem_image.mp he with ⟨x, hx, rfl⟩
      have hgx : g x ∈ S := by
        rw [Finset.mem_filter] at hx ⊢
        exact ⟨Finset.mem_univ _, hx.2.2, by rw [hg.apply_apply]; exact hx.2.1⟩
      have hset : S.filter (fun y ↦ s(y, g y) = s(x, g x)) = {x, g x} := by
        ext y; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton, Sym2.eq_iff]
        exact ⟨fun h ↦ h.2.elim (fun ⟨h1, _⟩ ↦ .inl h1) (fun ⟨h1, _⟩ ↦ .inr h1),
          fun h ↦ h.elim (fun h1 ↦ ⟨h1 ▸ hx, .inl ⟨h1, by rw [h1]⟩⟩)
            (fun h1 ↦ ⟨h1 ▸ hgx, .inr ⟨h1, by rw [h1, hg.apply_apply]⟩⟩)⟩
      rw [hset, Finset.card_pair (hg.apply_ne x).symm]
    rw [Finset.sum_congr rfl h2, Finset.sum_const, smul_eq_mul, mul_comm] at hcard
    exact ⟨#Eset, by change #S = #Eset + #Eset; omega⟩

/-- Exact profile decomposition of the configuration-model first moment `cmFirstMoment d n bk z`. -/
theorem cmFirstMoment_eq_sum_feasibleProfiles (d n m : ℕ) (bk : BetheKernel (Fin m)) (z : ℂ) :
    cmFirstMoment d n bk z =
      ∑ p ∈ feasibleProfilesFinset n d m, expectedProfileContrib d n m bk z p.1 p.2 := by
  let _ := instMeasurableSpaceRegPairing d n
  let _ := instDiscreteMeasurableSpaceRegPairing d n
  unfold cmFirstMoment expectedProfileContrib
  rw [cmMeasure, SimpleGraph.configPairingMeasure_def, Finset.integral_uniformOn_finset]
  simp_rw [Finset.integral_uniformOn_finset, ← Finset.smul_sum]
  congr 1
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun g hg ↦ ?_
  have hgP := SimpleGraph.mem_pairingFinset.mp hg
  unfold normPartitionFnPairing
  exact (Finset.sum_fiberwise_of_maps_to (s := Finset.univ)
    (t := feasibleProfilesFinset n d m) (g := fun σ : Fin n → Fin m ↦ spinProfile σ g)
    (fun σ _ ↦ spinProfile_mem_feasibleProfilesFinset σ hgP)
    (fun σ ↦ normConfigWeightPairing bk g z σ)).symm

/-- **Global real first-moment upper bound (Proposition 5.3(2), corollary)**:
for `d ≥ 3`, real nonnegative `P(s) = P₀` with positive vertex marginal `π₀` and `ρᵀ M(s) ρ ≤ 1`
on the simplex, there exists `C > 0` (independent of `n`) such that for all `n ≥ 1` with
`Even (d * n)`, `(cmFirstMoment d n bk (s : ℂ)).re ≤ (n + 1) ^ C`. -/
theorem cmFirstMoment_real_le_poly {d m : ℕ} (hd : 3 ≤ d)
    {bk : BetheKernel (Fin m)} {s : ℝ} {π₀ : Fin m → ℝ} {P₀ : Fin m → Fin m → ℝ}
    (hP_eq : ∀ a b : Fin m, bk.P (s : ℂ) a b = (P₀ a b : ℂ))
    (hP_nn : ∀ a b : Fin m, 0 ≤ P₀ a b) (hπ_pos : ∀ a : Fin m, 0 < π₀ a)
    (hπ_sum : ∑ a : Fin m, π₀ a = 1) (hrow : ∀ a : Fin m, ∑ b : Fin m, P₀ a b = π₀ a)
    (hquad : ∀ ρ : Fin m → ℝ, (∀ a, 0 ≤ ρ a) → ∑ a : Fin m, ρ a = 1 →
      ∑ a : Fin m, ∑ b : Fin m, ρ a * (P₀ a b / (π₀ a * π₀ b)) * ρ b ≤ 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ n ≥ 1, Even (d * n) →
      (cmFirstMoment d n bk (s : ℂ)).im = 0 ∧
      0 ≤ (cmFirstMoment d n bk (s : ℂ)).re ∧
      (cmFirstMoment d n bk (s : ℂ)).re ≤ ((n : ℝ) + 1) ^ C := by
  let C₁ : ℝ := ((m : ℝ) + 1) + 2 * (m : ℝ) * Real.log (d : ℝ) + 4 * ((m : ℝ) + 1)
  let C : ℝ := C₁ + ((m + m * m : ℕ) : ℝ) + 2 * ((m * m : ℕ) : ℝ) * Real.log (d : ℝ)
  have hlog_d_nn : 0 ≤ Real.log (d : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ d))
  have hC_pos : 0 < C := by
    have hC1_pos : 0 < C₁ := by dsimp only [C₁]; positivity
    dsimp only [C]; positivity
  refine ⟨C, hC_pos, fun n hn hS ↦ ?_⟩
  rw [cmFirstMoment_eq_sum_feasibleProfiles, Complex.im_sum, Complex.re_sum]
  have hpart : ∀ p ∈ feasibleProfilesFinset n d m,
      (expectedProfileContrib d n m bk (s : ℂ) p.1 p.2).im = 0 ∧
      0 ≤ (expectedProfileContrib d n m bk (s : ℂ) p.1 p.2).re ∧
      (expectedProfileContrib d n m bk (s : ℂ) p.1 p.2).re ≤
        Real.exp (C₁ * Real.log ((n : ℝ) + 1)) := fun p hp ↦ by
    have hfeas := mem_feasibleProfilesFinset.mp hp
    have h1 := prop_profile_moments_part1 (by omega) hn hS hP_eq hP_nn hπ_pos hrow hfeas
    refine ⟨h1.1, h1.2.1, ?_⟩
    by_cases hbot : profileBetheRateEReal d π₀ P₀
        (profileVertexDensity n m p.1) (profileEdgeDensity n d m p.2) = ⊥
    · rw [h1.2.2.1 hbot, Complex.zero_re]; exact (Real.exp_pos _).le
    · have hsupp : ∀ a b : Fin m, P₀ a b = 0 → profileEdgeDensity n d m p.2 a b = 0 := by
        by_contra hnot
        exact hbot (by rw [profileBetheRateEReal, ite_eq_right hnot])
      have hmarg := isEdgeMarginal_of_isFeasibleProfile (by omega) hn hfeas
      have hrate := profileBetheRate_le_neg_eighth_sq hd hπ_pos hπ_sum hP_nn hrow hmarg hsupp
        (hquad _ hmarg.1 hmarg.2.1)
      have hrate0 : profileBetheRate d π₀ P₀
          (profileVertexDensity n m p.1) (profileEdgeDensity n d m p.2) ≤ 0 := by
        have hsq1 : 0 ≤ ∑ a : Fin m, (profileVertexDensity n m p.1 a - π₀ a) ^ 2 :=
          Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
        have hsq2 : 0 ≤ ∑ a : Fin m, ∑ b : Fin m,
            (profileEdgeDensity n d m p.2 a b - P₀ a b) ^ 2 :=
          Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
        linarith
      exact (h1.2.2.2 hbot).trans (Real.exp_le_exp.mpr (by
        have hn_nn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
        nlinarith))
  refine ⟨Finset.sum_eq_zero fun p hp ↦ (hpart p hp).1,
    Finset.sum_nonneg fun p hp ↦ (hpart p hp).2.1, ?_⟩
  have hlog_n1 : (1 / 2 : ℝ) ≤ Real.log ((n : ℝ) + 1) := by
    have h2le : (2 : ℝ) ≤ (n : ℝ) + 1 := by
      have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      linarith
    exact half_le_log_two.trans (Real.log_le_log (by norm_num) h2le)
  have hd_pow : (d : ℝ) ^ (m * m) ≤ Real.exp (2 * ((m * m : ℕ) : ℝ) * Real.log (d : ℝ) *
      Real.log ((n : ℝ) + 1)) := by
    have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
    have hprod_nn : 0 ≤ ((m * m : ℕ) : ℝ) * Real.log (d : ℝ) :=
      mul_nonneg (Nat.cast_nonneg _) hlog_d_nn
    rw [← Real.exp_log (pow_pos hd_pos (m * m)), Real.log_pow]
    exact Real.exp_le_exp.mpr (by nlinarith)
  calc ∑ p ∈ feasibleProfilesFinset n d m, (expectedProfileContrib d n m bk (s : ℂ) p.1 p.2).re
      ≤ ∑ _p ∈ feasibleProfilesFinset n d m, Real.exp (C₁ * Real.log ((n : ℝ) + 1)) :=
          Finset.sum_le_sum fun p hp ↦ (hpart p hp).2.2
    _ = (#(feasibleProfilesFinset n d m) : ℝ) * Real.exp (C₁ * Real.log ((n : ℝ) + 1)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ((d : ℝ) ^ (m * m) * ((n : ℝ) + 1) ^ (m + m * m)) *
          Real.exp (C₁ * Real.log ((n : ℝ) + 1)) :=
          mul_le_mul_of_nonneg_right (card_feasibleProfilesFinset_le n d m (by omega))
            (Real.exp_pos _).le
    _ ≤ (Real.exp (2 * ((m * m : ℕ) : ℝ) * Real.log (d : ℝ) * Real.log ((n : ℝ) + 1)) *
          Real.exp (((m + m * m : ℕ) : ℝ) * Real.log ((n : ℝ) + 1))) *
          Real.exp (C₁ * Real.log ((n : ℝ) + 1)) := by
          have hpow_eq : ((n : ℝ) + 1) ^ (m + m * m) =
              Real.exp (((m + m * m : ℕ) : ℝ) * Real.log ((n : ℝ) + 1)) := by
            rw [← Real.exp_log (pow_pos (by positivity : (0 : ℝ) < (n : ℝ) + 1) _), Real.log_pow]
          rw [hpow_eq]
          gcongr
    _ = ((n : ℝ) + 1) ^ C := by
          rw [← Real.exp_add, ← Real.exp_add, Real.rpow_def_of_pos (by positivity)]
          congr 1; dsimp only [C]; ring

end Prop53Part2AndGlobalMoment

/-! ### 2. Complex Outer-Box Exponential Cutoff (Appendix D.3, Lemma 5.5(1)) -/

section ComplexOuterBoxCutoff

private lemma continuousAt_finset_sum_pm {α β γ : Type*} [TopologicalSpace α]
    [AddCommMonoid γ] [TopologicalSpace γ] [ContinuousAdd γ] {s : Finset β} {f : β → α → γ}
    {x : α} (hf : ∀ i ∈ s, ContinuousAt (f i) x) :
    ContinuousAt (fun y ↦ ∑ i ∈ s, f i y) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (continuousAt_const : ContinuousAt (fun _ : α ↦ (0 : γ)) x)
  | @insert a t ha ih =>
      have hsub : ContinuousAt (fun y ↦ f a y + ∑ i ∈ t, f i y) x :=
        (hf a (Finset.mem_insert_self a t)).add
          (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
      simpa [Finset.sum_insert ha] using hsub

private lemma continuous_finset_sum_pm {α β γ : Type*} [TopologicalSpace α]
    [AddCommMonoid γ] [TopologicalSpace γ] [ContinuousAdd γ] {s : Finset β} {f : β → α → γ}
    (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun y ↦ ∑ i ∈ s, f i y) :=
  continuous_iff_continuousAt.mpr fun _ ↦
    continuousAt_finset_sum_pm fun i hi ↦ (hf i hi).continuousAt

private lemma neg_mul_log_le_one {x : ℝ} (hx0 : 0 ≤ x) : -(x * Real.log x) ≤ 1 := by
  rcases hx0.eq_or_lt with rfl | hx_pos
  · simp
  · have h := Real.one_sub_inv_le_log_of_pos hx_pos
    have hmul := mul_le_mul_of_nonneg_left h hx_pos.le
    rw [mul_sub, mul_one, mul_inv_cancel₀ hx_pos.ne'] at hmul
    linarith

private lemma mul_log_nonpos_of_unit {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    x * Real.log x ≤ 0 :=
  mul_nonpos_of_nonneg_of_nonpos hx0 (Real.log_nonpos hx0 hx1)

private lemma isCompact_outer_edgeMarginals {Ω : Type*} [Fintype Ω]
    {U : Set (Ω → ℝ)} (hU : IsOpen U) :
    IsCompact {p : (Ω → ℝ) × (Ω → Ω → ℝ) | IsEdgeMarginal p.1 p.2 ∧ p.1 ∉ U} := by
  let B : Set ((Ω → ℝ) × (Ω → Ω → ℝ)) :=
    (Set.univ.pi fun _ : Ω ↦ Set.Icc (0 : ℝ) 1) ×ˢ
      (Set.univ.pi fun _ : Ω ↦ Set.univ.pi fun _ : Ω ↦ Set.Icc (0 : ℝ) 1)
  have hB_comp : IsCompact B :=
    (isCompact_univ_pi fun _ ↦ isCompact_Icc).prod
      (isCompact_univ_pi fun _ ↦ isCompact_univ_pi fun _ ↦ isCompact_Icc)
  have hsub : {p : (Ω → ℝ) × (Ω → Ω → ℝ) | IsEdgeMarginal p.1 p.2 ∧ p.1 ∉ U} ⊆ B := by
    rintro ⟨ρ, Q⟩ ⟨⟨hρ0, hρ1, hQ0, _, hQrow⟩, _⟩
    dsimp only at hρ0 hρ1 hQ0 hQrow
    refine ⟨fun a _ ↦ ⟨hρ0 a, hρ1 ▸ Finset.single_le_sum (fun b _ ↦ hρ0 b) (Finset.mem_univ a)⟩,
      fun a _ b _ ↦ ⟨hQ0 a b, ?_⟩⟩
    have h1 : Q a b ≤ ρ a := hQrow a ▸
      Finset.single_le_sum (fun c _ ↦ hQ0 a c) (Finset.mem_univ b)
    exact h1.trans (hρ1 ▸ Finset.single_le_sum (fun c _ ↦ hρ0 c) (Finset.mem_univ a))
  let S1 : Set ((Ω → ℝ) × (Ω → Ω → ℝ)) := ⋂ a : Ω, {p | 0 ≤ p.1 a}
  let S2 : Set ((Ω → ℝ) × (Ω → Ω → ℝ)) := {p | ∑ a : Ω, p.1 a = 1}
  let S3 : Set ((Ω → ℝ) × (Ω → Ω → ℝ)) := ⋂ a : Ω, ⋂ b : Ω, {p | 0 ≤ p.2 a b}
  let S4 : Set ((Ω → ℝ) × (Ω → Ω → ℝ)) := ⋂ a : Ω, ⋂ b : Ω, {p | p.2 a b = p.2 b a}
  let S5 : Set ((Ω → ℝ) × (Ω → Ω → ℝ)) := ⋂ a : Ω, {p | ∑ b : Ω, p.2 a b = p.1 a}
  let S6 : Set ((Ω → ℝ) × (Ω → Ω → ℝ)) := Prod.fst ⁻¹' Uᶜ
  have heq : {p : (Ω → ℝ) × (Ω → Ω → ℝ) | IsEdgeMarginal p.1 p.2 ∧ p.1 ∉ U} =
      ((((S1 ∩ S2) ∩ S3) ∩ S4) ∩ S5) ∩ S6 := by
    ext ⟨ρ, Q⟩
    simp only [S1, S2, S3, S4, S5, S6, Set.mem_ofPred_eq, IsEdgeMarginal, Set.mem_inter_iff,
      Set.mem_iInter, Set.mem_preimage, Set.mem_compl_iff]
    tauto
  have h1 : IsClosed S1 := isClosed_iInter fun a ↦
    isClosed_le continuous_const ((continuous_apply a).comp continuous_fst)
  have h2 : IsClosed S2 := isClosed_eq
    (continuous_finset_sum_pm fun a _ ↦ (continuous_apply a).comp continuous_fst) continuous_const
  have h3 : IsClosed S3 := isClosed_iInter fun a ↦ isClosed_iInter fun b ↦
    isClosed_le continuous_const
      ((continuous_apply b).comp ((continuous_apply a).comp continuous_snd))
  have h4 : IsClosed S4 := isClosed_iInter fun a ↦ isClosed_iInter fun b ↦
    isClosed_eq ((continuous_apply b).comp ((continuous_apply a).comp continuous_snd))
      ((continuous_apply a).comp ((continuous_apply b).comp continuous_snd))
  have h5 : IsClosed S5 := isClosed_iInter fun a ↦
    isClosed_eq (continuous_finset_sum_pm fun b _ ↦
      (continuous_apply b).comp ((continuous_apply a).comp continuous_snd))
      ((continuous_apply a).comp continuous_fst)
  have h6 : IsClosed S6 := hU.isClosed_compl.preimage continuous_fst
  have hclosed : IsClosed {p : (Ω → ℝ) × (Ω → Ω → ℝ) | IsEdgeMarginal p.1 p.2 ∧ p.1 ∉ U} := by
    rw [heq]
    exact ((((h1.inter h2).inter h3).inter h4).inter h5).inter h6
  exact hB_comp.of_isClosed_subset hclosed hsub

/-- **Uniform negative rate gap outside an open neighborhood `U` of `π(t)`** (Appendix D.3,
Proof of Lemma 5.5(1)): under Proposition 5.3(2) at real `t`, there exist `r₀ > 0` and `η > 0`
such that `Ψ_z(ρ, Q) ≤ -η` (in `EReal`) uniformly for all `z ∈ ball (t : ℂ) r₀` and all edge
marginals `(ρ, Q)` with `ρ ∉ U`. -/
theorem complexProfileModRate_uniform_neg_gap {Ω : Type*} [Fintype Ω] {d : ℕ} (hd : 3 ≤ d)
    {bk : BetheKernel Ω} {t : ℝ} {π₀ : Ω → ℝ} {P₀ : Ω → Ω → ℝ}
    (hP_eq : ∀ a b : Ω, bk.P (t : ℂ) a b = (P₀ a b : ℂ))
    (hP_nn : ∀ a b : Ω, 0 ≤ P₀ a b) (hπ_pos : ∀ a : Ω, 0 < π₀ a)
    (hπ_sum : ∑ a : Ω, π₀ a = 1) (hrow : ∀ a : Ω, ∑ b : Ω, P₀ a b = π₀ a)
    (hP_cont : ∀ a b : Ω, ContinuousAt (fun z ↦ bk.P z a b) (t : ℂ))
    (hquad : ∀ ρ : Ω → ℝ, (∀ a, 0 ≤ ρ a) → ∑ a : Ω, ρ a = 1 →
      ∑ a : Ω, ∑ b : Ω, ρ a * (P₀ a b / (π₀ a * π₀ b)) * ρ b ≤ 1)
    {U : Set (Ω → ℝ)} (hU_open : IsOpen U) (hπ_mem : π₀ ∈ U) :
    ∃ r₀ > 0, ∃ η > 0,
      (∀ z ∈ Metric.ball (t : ℂ) r₀, ∀ a : Ω, bk.π z a ≠ 0) ∧
      ∀ z ∈ Metric.ball (t : ℂ) r₀, ∀ (ρ : Ω → ℝ) (Q : Ω → Ω → ℝ),
        IsEdgeMarginal ρ Q → ρ ∉ U →
        complexProfileModRateEReal d bk z ρ Q ≤ ((-η : ℝ) : EReal) := by
  classical
  have hπC : ∀ a : Ω, bk.π (t : ℂ) a = (π₀ a : ℂ) := fun a ↦ by
    simp only [BetheKernel.π, hP_eq, ← Complex.ofReal_sum, hrow a]
  have hπ_t_ne : ∀ a : Ω, bk.π (t : ℂ) a ≠ 0 := fun a ↦ by
    rw [hπC a]; exact Complex.ofReal_ne_zero.mpr (hπ_pos a).ne'
  have hπ_cont : ∀ a : Ω, ContinuousAt (fun z ↦ bk.π z a) (t : ℂ) := fun a ↦
    continuousAt_finset_sum_pm fun b _ ↦ hP_cont a b
  have hM_cont : ∀ a b : Ω, ContinuousAt (fun z ↦ bk.M z a b) (t : ℂ) := fun a b ↦
    (hP_cont a b).div ((hπ_cont a).mul (hπ_cont b)) (mul_ne_zero (hπ_t_ne a) (hπ_t_ne b))
  have hMC : ∀ a b : Ω, bk.M (t : ℂ) a b = ((P₀ a b / (π₀ a * π₀ b) : ℝ) : ℂ) := fun a b ↦ by
    rw [BetheKernel.M, hP_eq a b, hπC a, hπC b, ← Complex.ofReal_mul, ← Complex.ofReal_div]
  -- Step 1: Uniform positive margin `2 * η` on `K` from `π₀ ∈ U`.
  obtain ⟨δ₀, hδ₀, hball_U⟩ := Metric.isOpen_iff.mp hU_open π₀ hπ_mem
  let η : ℝ := δ₀ ^ 2 / 16
  have hη_pos : 0 < η := by positivity
  let K : Set ((Ω → ℝ) × (Ω → Ω → ℝ)) := {p | IsEdgeMarginal p.1 p.2 ∧ p.1 ∉ U}
  have hK_comp : IsCompact K := isCompact_outer_edgeMarginals hU_open
  have hPhi_le_neg2η : ∀ p ∈ K, (∀ a b : Ω, P₀ a b = 0 → p.2 a b = 0) →
      profileBetheRate d π₀ P₀ p.1 p.2 ≤ -2 * η := by
    rintro ⟨ρ, Q⟩ ⟨hmarg, hnotU⟩ hsupp
    have hex : ∃ a : Ω, δ₀ ≤ |ρ a - π₀ a| := by
      by_contra hall; push Not at hall
      have hmem : ρ ∈ Metric.ball π₀ δ₀ := by
        rw [Metric.mem_ball, dist_pi_lt_iff hδ₀]
        exact fun a ↦ by simpa [Real.dist_eq] using hall a
      exact hnotU (hball_U hmem)
    rcases hex with ⟨a₀, ha₀⟩
    have hsq_ge : δ₀ ^ 2 ≤ ∑ a : Ω, (ρ a - π₀ a) ^ 2 := by
      calc δ₀ ^ 2 ≤ |ρ a₀ - π₀ a₀| ^ 2 := pow_le_pow_left₀ hδ₀.le ha₀ 2
        _ = (ρ a₀ - π₀ a₀) ^ 2 := sq_abs _
        _ ≤ ∑ a : Ω, (ρ a - π₀ a) ^ 2 :=
            Finset.single_le_sum (fun a _ ↦ sq_nonneg (ρ a - π₀ a)) (Finset.mem_univ a₀)
    have hsq2_nn : 0 ≤ ∑ a : Ω, ∑ b : Ω, (Q a b - P₀ a b) ^ 2 :=
      Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have hrate := profileBetheRate_le_neg_eighth_sq hd hπ_pos hπ_sum hP_nn hrow hmarg hsupp
      (hquad ρ hmarg.1 hmarg.2.1)
    dsimp only [η]; linarith
  -- Step 2: Uniform bound `B ≥ 1` on `‖π(z)‖`, `‖M(z)‖`, and `π(z) ≠ 0`, on `ball t r_base`.
  let B : ℝ := 1 + (∑ a : Ω, ‖bk.π (t : ℂ) a‖) + ∑ a : Ω, ∑ b : Ω, ‖bk.M (t : ℂ) a b‖
  have hB_ge1 : 1 ≤ B := by
    dsimp only [B]
    have h1 : 0 ≤ ∑ a : Ω, ‖bk.π (t : ℂ) a‖ := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
    have h2 : 0 ≤ ∑ a : Ω, ∑ b : Ω, ‖bk.M (t : ℂ) a b‖ :=
      Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
    linarith
  have hbase_ev : ∀ᶠ z in 𝓝 (t : ℂ),
      (∀ a : Ω, bk.π z a ≠ 0) ∧ (∀ a : Ω, ‖bk.π z a‖ ≤ B + 1) ∧
      (∀ a b : Ω, ‖bk.M z a b‖ ≤ B + 1) := by
    have h1 : ∀ᶠ z in 𝓝 (t : ℂ), ∀ a : Ω, bk.π z a ≠ 0 :=
      Filter.eventually_all.mpr fun a ↦ (hπ_cont a).eventually_ne (hπ_t_ne a)
    have h2 : ∀ᶠ z in 𝓝 (t : ℂ), ∀ a : Ω, ‖bk.π z a‖ ≤ B + 1 :=
      Filter.eventually_all.mpr fun a ↦ by
        have hlt : ‖bk.π (t : ℂ) a‖ < B + 1 := by
          have hle : ‖bk.π (t : ℂ) a‖ ≤ ∑ c : Ω, ‖bk.π (t : ℂ) c‖ :=
            Finset.single_le_sum (fun _ _ ↦ norm_nonneg _) (Finset.mem_univ a)
          have h2' : 0 ≤ ∑ c : Ω, ∑ d : Ω, ‖bk.M (t : ℂ) c d‖ :=
            Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
          dsimp only [B]; linarith
        exact ((hπ_cont a).norm.eventually (gt_mem_nhds hlt)).mono fun _ h ↦ h.le
    have h3 : ∀ᶠ z in 𝓝 (t : ℂ), ∀ a b : Ω, ‖bk.M z a b‖ ≤ B + 1 :=
      Filter.eventually_all.mpr fun a ↦ Filter.eventually_all.mpr fun b ↦ by
        have hlt : ‖bk.M (t : ℂ) a b‖ < B + 1 := by
          have hle : ‖bk.M (t : ℂ) a b‖ ≤ ∑ c : Ω, ∑ d : Ω, ‖bk.M (t : ℂ) c d‖ :=
            (Finset.single_le_sum (fun _ _ ↦ norm_nonneg _) (Finset.mem_univ b)).trans
              (Finset.single_le_sum (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)
                (Finset.mem_univ a))
          have h1' : 0 ≤ ∑ c : Ω, ‖bk.π (t : ℂ) c‖ := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
          dsimp only [B]; linarith
        exact ((hM_cont a b).norm.eventually (gt_mem_nhds hlt)).mono fun _ h ↦ h.le
    exact h1.and (h2.and h3)
  obtain ⟨r_base, hr_base, hbase⟩ := Metric.eventually_nhds_iff.mp hbase_ev
  -- Step 3: Local open neighborhood `W × ball t r` for each `p₀ ∈ K`.
  have hlocal : ∀ p₀ ∈ K, ∃ (W : Set ((Ω → ℝ) × (Ω → Ω → ℝ))) (r : ℝ),
      IsOpen W ∧ p₀ ∈ W ∧ 0 < r ∧ r ≤ r_base ∧
      ∀ z ∈ Metric.ball (t : ℂ) r, ∀ p ∈ W ∩ K,
        complexProfileModRateEReal d bk z p.1 p.2 ≤ ((-η : ℝ) : EReal) := by
    rintro ⟨ρ₀, Q₀⟩ hp₀
    have hB1_pos : (0 : ℝ) < B + 1 := by linarith
    have hlogB_nn : 0 ≤ Real.log (B + 1) := Real.log_nonneg (by linarith)
    by_cases hsupp₀ : ∀ a b : Ω, P₀ a b = 0 → Q₀ a b = 0
    · -- Case 2: `Q₀ ≪ P₀`. Drop zero-entry terms of `P₀` using `‖M_{ab}(z)‖ ≤ 1` near `t`.
      let S_pos : Finset (Ω × Ω) := Finset.univ.filter fun q : Ω × Ω ↦ P₀ q.1 q.2 ≠ 0
      have hzero_ev : ∀ᶠ z in 𝓝 (t : ℂ),
          ∀ a b : Ω, P₀ a b = 0 → ‖bk.M z a b‖ ≤ 1 :=
        Filter.eventually_all.mpr fun a ↦ Filter.eventually_all.mpr fun b ↦ by
          by_cases hP0 : P₀ a b = 0
          · have hMt0 : ‖bk.M (t : ℂ) a b‖ < 1 := by simp [hMC a b, hP0]
            exact ((hM_cont a b).norm.eventually (gt_mem_nhds hMt0)).mono fun _ h _ ↦ h.le
          · exact Eventually.of_forall fun _ h ↦ absurd h hP0
      let G : ((Ω → ℝ) × (Ω → Ω → ℝ)) × ℂ → ℝ := fun x ↦
        profileEntropicRate d x.1.1 x.1.2 +
          (∑ a : Ω, x.1.1 a * Real.log ‖bk.π x.2 a‖) +
          ((d : ℝ) / 2) * ∑ q ∈ S_pos, x.1.2 q.1 q.2 * Real.log ‖bk.M x.2 q.1 q.2‖
      have hG_cont : ContinuousAt G ((ρ₀, Q₀), (t : ℂ)) := by
        have hsnd : ContinuousAt (Prod.snd : ((Ω → ℝ) × (Ω → Ω → ℝ)) × ℂ → ℂ)
            ((ρ₀, Q₀), (t : ℂ)) := continuous_snd.continuousAt
        have h1 : ContinuousAt (fun x : ((Ω → ℝ) × (Ω → Ω → ℝ)) × ℂ ↦
            profileEntropicRate d x.1.1 x.1.2) ((ρ₀, Q₀), (t : ℂ)) := by
          have hc1 : Continuous (fun x : ((Ω → ℝ) × (Ω → Ω → ℝ)) × ℂ ↦
              ((d : ℝ) - 1) * ∑ a : Ω, x.1.1 a * Real.log (x.1.1 a)) :=
            continuous_const.mul (continuous_finset_sum_pm fun a _ ↦
              Real.continuous_mul_log.comp
                ((continuous_apply a).comp (continuous_fst.comp continuous_fst)))
          have hc2 : Continuous (fun x : ((Ω → ℝ) × (Ω → Ω → ℝ)) × ℂ ↦
              ((d : ℝ) / 2) * ∑ a : Ω, ∑ b : Ω, x.1.2 a b * Real.log (x.1.2 a b)) :=
            continuous_const.mul (continuous_finset_sum_pm fun a _ ↦
              continuous_finset_sum_pm fun b _ ↦
                Real.continuous_mul_log.comp ((continuous_apply b).comp
                  ((continuous_apply a).comp (continuous_snd.comp continuous_fst))))
          exact (hc1.sub hc2).continuousAt
        have h2 : ContinuousAt (fun x : ((Ω → ℝ) × (Ω → Ω → ℝ)) × ℂ ↦
            ∑ a : Ω, x.1.1 a * Real.log ‖bk.π x.2 a‖) ((ρ₀, Q₀), (t : ℂ)) :=
          continuousAt_finset_sum_pm fun a _ ↦
            (((continuous_apply a).comp (continuous_fst.comp continuous_fst)).continuousAt).mul
              ((ContinuousAt.comp (f := Prod.snd) (hπ_cont a) hsnd).norm.log
                (norm_ne_zero_iff.mpr (hπ_t_ne a)))
        have h3 : ContinuousAt (fun x : ((Ω → ℝ) × (Ω → Ω → ℝ)) × ℂ ↦
            ((d : ℝ) / 2) * ∑ q ∈ S_pos, x.1.2 q.1 q.2 * Real.log ‖bk.M x.2 q.1 q.2‖)
            ((ρ₀, Q₀), (t : ℂ)) :=
          continuousAt_const.mul (continuousAt_finset_sum_pm fun q hq ↦ by
            have hPne : P₀ q.1 q.2 ≠ 0 := (Finset.mem_filter.mp hq).2
            have hMne : bk.M (t : ℂ) q.1 q.2 ≠ 0 := by
              rw [hMC q.1 q.2, Complex.ofReal_ne_zero]
              exact div_ne_zero hPne (mul_pos (hπ_pos q.1) (hπ_pos q.2)).ne'
            have hQ_cont : ContinuousAt (fun x : ((Ω → ℝ) × (Ω → Ω → ℝ)) × ℂ ↦ x.1.2 q.1 q.2)
                ((ρ₀, Q₀), (t : ℂ)) :=
              ((continuous_apply q.2).comp
                ((continuous_apply q.1).comp (continuous_snd.comp continuous_fst))).continuousAt
            exact hQ_cont.mul ((ContinuousAt.comp (f := Prod.snd) (hM_cont q.1 q.2) hsnd).norm.log
              (norm_ne_zero_iff.mpr hMne)))
        exact (h1.add h2).add h3
      have hG_val : G ((ρ₀, Q₀), (t : ℂ)) = profileBetheRate d π₀ P₀ ρ₀ Q₀ := by
        rw [← complexProfileModRate_eq_profileBetheRate d hP_eq hP_nn hπ_pos hrow hp₀.1 hsupp₀]
        dsimp only [G, complexProfileModRate]
        congr 1; congr 1
        rw [← Fintype.sum_prod_type']
        exact Finset.sum_subset (Finset.filter_subset _ _) fun q _ hnot ↦ by
          have hP0 : P₀ q.1 q.2 = 0 := by
            by_contra hne
            exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩)
          simp [hsupp₀ q.1 q.2 hP0]
      have hG_lt : G ((ρ₀, Q₀), (t : ℂ)) < -η := by
        rw [hG_val]; linarith [hPhi_le_neg2η (ρ₀, Q₀) hp₀ hsupp₀]
      have hG_ev : ∀ᶠ x in 𝓝 ((ρ₀, Q₀), (t : ℂ)), G x < -η := hG_cont.eventually (gt_mem_nhds hG_lt)
      rw [nhds_prod_eq, Filter.eventually_prod_iff] at hG_ev
      rcases hG_ev with ⟨pW, hpW, pZ, hpZ, hpWZ⟩
      obtain ⟨W, hW_sub, hW_open, hp₀W⟩ := _root_.mem_nhds_iff.mp hpW
      obtain ⟨r₁, hr₁_pos, hr₁⟩ := Metric.eventually_nhds_iff.mp
        ((Filter.eventually_iff.mpr hpZ).and hzero_ev)
      let r : ℝ := min r₁ r_base
      refine ⟨W, r, hW_open, hp₀W, lt_min hr₁_pos hr_base, min_le_right _ _,
        fun z hz p hp ↦ ?_⟩
      by_cases hbot : complexProfileModRateEReal d bk z p.1 p.2 = ⊥
      · rw [hbot]; exact bot_le
      · have hok : (∀ a : Ω, bk.π z a = 0 → p.1 a = 0) ∧
            (∀ a b : Ω, bk.M z a b = 0 → p.2 a b = 0) := by
          by_contra hnot
          exact hbot (by rw [complexProfileModRateEReal, ite_eq_right hnot])
        rw [complexProfileModRateEReal, ite_eq_left hok, EReal.coe_le_coe_iff]
        have hz1 : dist z (t : ℂ) < r₁ := lt_of_lt_of_le (Metric.mem_ball.mp hz) (min_le_left _ _)
        have hG_le : complexProfileModRate d bk z p.1 p.2 ≤ G (p, z) := by
          dsimp only [complexProfileModRate, G]
          have hd_nn : (0 : ℝ) ≤ (d : ℝ) / 2 := by positivity
          have hsum_le : ∑ a : Ω, ∑ b : Ω, p.2 a b * Real.log ‖bk.M z a b‖ ≤
              ∑ q ∈ S_pos, p.2 q.1 q.2 * Real.log ‖bk.M z q.1 q.2‖ := by
            rw [← Fintype.sum_prod_type', ← Finset.sum_filter_add_sum_filter_not Finset.univ
              (fun q : Ω × Ω ↦ P₀ q.1 q.2 ≠ 0)]
            have hrem : ∑ q ∈ Finset.univ.filter (fun q : Ω × Ω ↦ ¬ P₀ q.1 q.2 ≠ 0),
                p.2 q.1 q.2 * Real.log ‖bk.M z q.1 q.2‖ ≤ 0 :=
              Finset.sum_nonpos fun q hq ↦ by
                have hP0 : P₀ q.1 q.2 = 0 := not_not.mp (Finset.mem_filter.mp hq).2
                exact mul_nonpos_of_nonneg_of_nonpos (hp.2.1.2.2.1 q.1 q.2)
                  (Real.log_nonpos (norm_nonneg _) ((hr₁ hz1).2 q.1 q.2 hP0))
            linarith
          linarith [mul_le_mul_of_nonneg_left hsum_le hd_nn]
        exact hG_le.trans (hpWZ (hW_sub hp.1) (hr₁ hz1).1).le
    · -- Case 1: `Q₀` charges a zero `(a₀, b₀)` of `P₀`.
      push Not at hsupp₀
      rcases hsupp₀ with ⟨a₀, b₀, hP0, hQ0_ne⟩
      have hQ0_pos : 0 < Q₀ a₀ b₀ := lt_of_le_of_ne (hp₀.1.2.2.1 a₀ b₀) (Ne.symm hQ0_ne)
      let c : ℝ := Q₀ a₀ b₀ / 2
      have hc_pos : 0 < c := half_pos hQ0_pos
      let W : Set ((Ω → ℝ) × (Ω → Ω → ℝ)) := {p | c < p.2 a₀ b₀}
      have hW_open : IsOpen W := isOpen_lt continuous_const
        ((continuous_apply b₀).comp ((continuous_apply a₀).comp continuous_snd))
      have hp₀W : (ρ₀, Q₀) ∈ W := by change c < Q₀ a₀ b₀; dsimp only [c]; linarith
      let M_max : ℝ := ((d : ℝ) / 2) * (Fintype.card Ω : ℝ) ^ 2 +
        (Fintype.card Ω : ℝ) * Real.log (B + 1) +
        ((d : ℝ) / 2) * (Fintype.card Ω : ℝ) ^ 2 * Real.log (B + 1)
      have hM_max_nn : 0 ≤ M_max := by dsimp only [M_max]; positivity
      have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
      let thresh : ℝ := Real.exp (-(M_max + η + 1) / (((d : ℝ) / 2) * c))
      have hthresh_pos : 0 < thresh := Real.exp_pos _
      have hM0_t : bk.M (t : ℂ) a₀ b₀ = 0 := by simp [hMC a₀ b₀, hP0]
      have hsmall_ev : ∀ᶠ z in 𝓝 (t : ℂ), ‖bk.M z a₀ b₀‖ < thresh :=
        (hM_cont a₀ b₀).norm.eventually (gt_mem_nhds (by simpa [hM0_t] using hthresh_pos))
      obtain ⟨r₁, hr₁_pos, hr₁⟩ := Metric.eventually_nhds_iff.mp hsmall_ev
      let r : ℝ := min r₁ r_base
      refine ⟨W, r, hW_open, hp₀W, lt_min hr₁_pos hr_base, min_le_right _ _,
        fun z hz p hp ↦ ?_⟩
      by_cases hbot : complexProfileModRateEReal d bk z p.1 p.2 = ⊥
      · rw [hbot]; exact bot_le
      · have hok : (∀ a : Ω, bk.π z a = 0 → p.1 a = 0) ∧
            (∀ a b : Ω, bk.M z a b = 0 → p.2 a b = 0) := by
          by_contra hnot
          exact hbot (by rw [complexProfileModRateEReal, ite_eq_right hnot])
        rw [complexProfileModRateEReal, ite_eq_left hok, EReal.coe_le_coe_iff]
        have hzb : dist z (t : ℂ) < r_base :=
          lt_of_lt_of_le (Metric.mem_ball.mp hz) (min_le_right _ _)
        have hz1 : dist z (t : ℂ) < r₁ := lt_of_lt_of_le (Metric.mem_ball.mp hz) (min_le_left _ _)
        have hM_pos : 0 < ‖bk.M z a₀ b₀‖ := norm_pos_iff.mpr fun h0 ↦ by
          have hQ0 : p.2 a₀ b₀ = 0 := hok.2 a₀ b₀ h0
          have hc_lt : c < p.2 a₀ b₀ := hp.1
          linarith
        have hlog_neg : Real.log ‖bk.M z a₀ b₀‖ ≤ -(M_max + η + 1) / (((d : ℝ) / 2) * c) := by
          have hlt := Real.log_lt_log hM_pos (hr₁ hz1)
          rw [Real.log_exp] at hlt; exact hlt.le
        have hterm_a0b0 : ((d : ℝ) / 2) * (p.2 a₀ b₀ * Real.log ‖bk.M z a₀ b₀‖) ≤
            -(M_max + η + 1) := by
          have hneg_rhs : -(M_max + η + 1) / (((d : ℝ) / 2) * c) < 0 :=
            div_neg_of_neg_of_pos (by linarith) (by positivity)
          have hlog_neg' : Real.log ‖bk.M z a₀ b₀‖ < 0 := hlog_neg.trans_lt hneg_rhs
          have hc_le : c ≤ p.2 a₀ b₀ := le_of_lt hp.1
          have h1 : p.2 a₀ b₀ * Real.log ‖bk.M z a₀ b₀‖ ≤ c * Real.log ‖bk.M z a₀ b₀‖ :=
            mul_le_mul_of_nonpos_right hc_le hlog_neg'.le
          have h2 : c * Real.log ‖bk.M z a₀ b₀‖ ≤ c * (-(M_max + η + 1) / (((d : ℝ) / 2) * c)) :=
            mul_le_mul_of_nonneg_left hlog_neg hc_pos.le
          have h3 := mul_le_mul_of_nonneg_left (h1.trans h2) (by positivity : (0 : ℝ) ≤ (d : ℝ) / 2)
          have hsimpl : ((d : ℝ) / 2) * (c * (-(M_max + η + 1) / (((d : ℝ) / 2) * c))) =
              -(M_max + η + 1) := by field_simp [hd_pos.ne', hc_pos.ne']
          linarith
        have hρ_le1 : ∀ a : Ω, p.1 a ≤ 1 := fun a ↦
          hp.2.1.2.1 ▸ Finset.single_le_sum (fun b _ ↦ hp.2.1.1 b) (Finset.mem_univ a)
        have hQ_le1 : ∀ a b : Ω, p.2 a b ≤ 1 := fun a b ↦
          (hp.2.1.2.2.2.2 a ▸ Finset.single_le_sum (fun c _ ↦ hp.2.1.2.2.1 a c)
            (Finset.mem_univ b)).trans (hρ_le1 a)
        have hd1_nn : (0 : ℝ) ≤ (d : ℝ) - 1 := by
          have hd3 : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
          linarith
        have hent1 : ((d : ℝ) - 1) * ∑ a : Ω, p.1 a * Real.log (p.1 a) ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos hd1_nn
            (Finset.sum_nonpos fun a _ ↦ mul_log_nonpos_of_unit (hp.2.1.1 a) (hρ_le1 a))
        have hent2 : -(((d : ℝ) / 2) * ∑ a : Ω, ∑ b : Ω, p.2 a b * Real.log (p.2 a b)) ≤
            ((d : ℝ) / 2) * (Fintype.card Ω : ℝ) ^ 2 := by
          have hsum_le : -(∑ a : Ω, ∑ b : Ω, p.2 a b * Real.log (p.2 a b)) ≤
              (Fintype.card Ω : ℝ) ^ 2 := by
            rw [← Finset.sum_neg_distrib]
            calc ∑ a : Ω, -(∑ b : Ω, p.2 a b * Real.log (p.2 a b))
                = ∑ a : Ω, ∑ b : Ω, -(p.2 a b * Real.log (p.2 a b)) :=
                    Finset.sum_congr rfl fun a _ ↦ by rw [Finset.sum_neg_distrib]
              _ ≤ ∑ _a : Ω, ∑ _b : Ω, (1 : ℝ) :=
                    Finset.sum_le_sum fun a _ ↦ Finset.sum_le_sum fun b _ ↦
                      neg_mul_log_le_one (hp.2.1.2.2.1 a b)
              _ = (Fintype.card Ω : ℝ) ^ 2 := by simp [sq]
          nlinarith
        have hπ_bd : ∑ a : Ω, p.1 a * Real.log ‖bk.π z a‖ ≤
            (Fintype.card Ω : ℝ) * Real.log (B + 1) := by
          calc ∑ a : Ω, p.1 a * Real.log ‖bk.π z a‖
              ≤ ∑ _a : Ω, Real.log (B + 1) := Finset.sum_le_sum fun a _ ↦ by
                  have hπ_pos_z : 0 < ‖bk.π z a‖ := norm_pos_iff.mpr ((hbase hzb).1 a)
                  have hlog : Real.log ‖bk.π z a‖ ≤ Real.log (B + 1) :=
                    Real.log_le_log hπ_pos_z ((hbase hzb).2.1 a)
                  exact (mul_le_mul_of_nonneg_left hlog (hp.2.1.1 a)).trans
                    (by nlinarith [hρ_le1 a, hlogB_nn])
            _ = (Fintype.card Ω : ℝ) * Real.log (B + 1) := by simp
        have hM_rest : ((d : ℝ) / 2) * (∑ a : Ω, ∑ b : Ω, p.2 a b * Real.log ‖bk.M z a b‖) ≤
            ((d : ℝ) / 2) * (Fintype.card Ω : ℝ) ^ 2 * Real.log (B + 1) - (M_max + η + 1) := by
          have hsplit : ∑ q : Ω × Ω, p.2 q.1 q.2 * Real.log ‖bk.M z q.1 q.2‖ =
              p.2 a₀ b₀ * Real.log ‖bk.M z a₀ b₀‖ +
                ∑ q ∈ Finset.univ.erase (a₀, b₀), p.2 q.1 q.2 * Real.log ‖bk.M z q.1 q.2‖ :=
            (Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (a₀, b₀))).symm
          have hrest : ∑ q ∈ Finset.univ.erase (a₀, b₀),
                p.2 q.1 q.2 * Real.log ‖bk.M z q.1 q.2‖ ≤
              (Fintype.card Ω : ℝ) ^ 2 * Real.log (B + 1) := by
            calc ∑ q ∈ Finset.univ.erase (a₀, b₀), p.2 q.1 q.2 * Real.log ‖bk.M z q.1 q.2‖
                ≤ ∑ _q ∈ Finset.univ.erase (a₀, b₀), Real.log (B + 1) :=
                  Finset.sum_le_sum fun q _ ↦ by
                    by_cases hM0 : bk.M z q.1 q.2 = 0
                    · simp [hok.2 q.1 q.2 hM0, hlogB_nn]
                    · have hlog : Real.log ‖bk.M z q.1 q.2‖ ≤ Real.log (B + 1) :=
                        Real.log_le_log (norm_pos_iff.mpr hM0) ((hbase hzb).2.2 q.1 q.2)
                      exact (mul_le_mul_of_nonneg_left hlog (hp.2.1.2.2.1 q.1 q.2)).trans
                        (by nlinarith [hQ_le1 q.1 q.2, hlogB_nn])
              _ ≤ ∑ _q : Ω × Ω, Real.log (B + 1) :=
                  Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _)
                    fun _ _ _ ↦ hlogB_nn
              _ = (Fintype.card Ω : ℝ) ^ 2 * Real.log (B + 1) := by simp [sq]
          rw [← Fintype.sum_prod_type', hsplit, mul_add]
          linarith [mul_le_mul_of_nonneg_left hrest (by positivity : (0 : ℝ) ≤ (d : ℝ) / 2)]
        unfold complexProfileModRate profileEntropicRate
        dsimp only [M_max] at hM_rest ⊢
        linarith
  -- Step 4: Finite subcover of compact `K`.
  by_cases hKne : K.Nonempty
  · choose W r hW_open hpW hr_pos hr_le hW_bd using fun x : K ↦ hlocal x.1 x.2
    obtain ⟨s, hs⟩ := hK_comp.elim_finite_subcover W hW_open fun p hp ↦
      Set.mem_iUnion.mpr ⟨⟨p, hp⟩, hpW ⟨p, hp⟩⟩
    have hs_ne : s.Nonempty := by
      rcases hKne with ⟨p, hp⟩
      obtain ⟨x, hx, _⟩ := Set.mem_iUnion₂.mp (hs hp)
      exact ⟨x, hx⟩
    let r₀ : ℝ := s.inf' hs_ne r
    have hr₀_pos : 0 < r₀ := (Finset.lt_inf'_iff hs_ne).mpr fun x _ ↦ hr_pos x
    have hr₀_le_base : r₀ ≤ r_base :=
      (Finset.inf'_le r hs_ne.choose_spec).trans (hr_le hs_ne.choose)
    refine ⟨r₀, hr₀_pos, η, hη_pos,
      fun z hz ↦ (hbase (lt_of_lt_of_le (Metric.mem_ball.mp hz) hr₀_le_base)).1,
      fun z hz ρ Q hmarg hnotU ↦ ?_⟩
    obtain ⟨x, hx, hpWx⟩ := Set.mem_iUnion₂.mp (hs (show (ρ, Q) ∈ K from ⟨hmarg, hnotU⟩))
    exact hW_bd x z (Metric.ball_subset_ball (Finset.inf'_le r hx) hz) (ρ, Q) ⟨hpWx, hmarg, hnotU⟩
  · refine ⟨r_base, hr_base, η, hη_pos, fun z hz ↦ (hbase (Metric.mem_ball.mp hz)).1,
      fun _ _ ρ Q hmarg hnotU ↦ False.elim (hKne ⟨(ρ, Q), hmarg, hnotU⟩)⟩

/-- Restricted first moment summing only over spin assignments whose empirical vertex density lies
in `U ⊆ (Fin m → ℝ)`. -/
@[expose] noncomputable def cmFirstMomentOnSet (d n m : ℕ) (bk : BetheKernel (Fin m))
    (U : Set (Fin m → ℝ)) (z : ℂ) : ℂ :=
  open scoped Classical in
  let _ := instMeasurableSpaceRegPairing d n
  ∫ g, (∑ σ ∈ Finset.univ.filter (fun σ : Fin n → Fin m ↦
      profileVertexDensity n m (vertexSpinCount σ) ∈ U),
    normConfigWeightPairing bk g z σ) ∂cmMeasure d n

theorem norm_cmFirstMoment_sub_onSet_le (d n m : ℕ) (bk : BetheKernel (Fin m))
    (U : Set (Fin m → ℝ)) (z : ℂ) :
    open scoped Classical in
    ‖cmFirstMoment d n bk z - cmFirstMomentOnSet d n m bk U z‖ ≤
      ∑ p ∈ (feasibleProfilesFinset n d m).filter (fun p ↦ profileVertexDensity n m p.1 ∉ U),
        expectedProfileAbsContrib d n m bk z p.1 p.2 := by
  classical
  let _ := instMeasurableSpaceRegPairing d n
  let _ := instDiscreteMeasurableSpaceRegPairing d n
  have hsub : cmFirstMoment d n bk z - cmFirstMomentOnSet d n m bk U z =
      ∑ p ∈ (feasibleProfilesFinset n d m).filter (fun p ↦ profileVertexDensity n m p.1 ∉ U),
        expectedProfileContrib d n m bk z p.1 p.2 := by
    have hon : cmFirstMomentOnSet d n m bk U z =
        ∑ p ∈ (feasibleProfilesFinset n d m).filter (fun p ↦ profileVertexDensity n m p.1 ∈ U),
          expectedProfileContrib d n m bk z p.1 p.2 := by
      unfold cmFirstMomentOnSet expectedProfileContrib
      rw [cmMeasure, SimpleGraph.configPairingMeasure_def, Finset.integral_uniformOn_finset]
      simp_rw [Finset.integral_uniformOn_finset, ← Finset.smul_sum]
      congr 1
      symm
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun g hg ↦ ?_
      have hgP := SimpleGraph.mem_pairingFinset.mp hg
      symm
      rw [← Finset.sum_fiberwise_of_maps_to
        (s := Finset.univ.filter fun σ : Fin n → Fin m ↦
          profileVertexDensity n m (vertexSpinCount σ) ∈ U)
        (t := (feasibleProfilesFinset n d m).filter fun p ↦ profileVertexDensity n m p.1 ∈ U)
        (g := fun σ : Fin n → Fin m ↦ spinProfile σ g)
        (fun σ hσ ↦ Finset.mem_filter.mpr ⟨spinProfile_mem_feasibleProfilesFinset σ hgP,
          (Finset.mem_filter.mp hσ).2⟩)]
      refine Finset.sum_congr rfl fun p hp ↦ Finset.sum_congr ?_ fun _ _ ↦ rfl
      ext σ; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      have hpU : profileVertexDensity n m p.1 ∈ U := (Finset.mem_filter.mp hp).2
      exact ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨by rw [← (Prod.mk.inj h).1] at hpU; exact hpU, h⟩⟩
    rw [cmFirstMoment_eq_sum_feasibleProfiles, hon,
      ← Finset.sum_filter_add_sum_filter_not (feasibleProfilesFinset n d m)
        (fun p ↦ profileVertexDensity n m p.1 ∈ U)]
    ring
  rw [hsub]
  exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun p _ ↦
    norm_expectedProfileContrib_le_abs d n m bk z p.1 p.2)

/-- **Complex outer-box exponential cutoff (Appendix D.3, Proof of Lemma 5.5(1))**:
for `d ≥ 3` and any open neighborhood `U` of `π(t)` under Proposition 5.3(2) at `t`, there exist
`r₀ > 0`, `η > 0`, and `C > 0` such that uniformly for all `n ≥ 1` with `Even (d * n)` and all
`z ∈ Metric.ball (t : ℂ) r₀`, the sum of expected absolute profile weights with `ρ ∉ U` (and hence
`‖cmFirstMoment d n bk z - cmFirstMomentOnSet d n m bk U z‖`) is at most
`(n + 1) ^ C * exp(-η * n)`, which converges to `0` as `n → ∞`. -/
theorem complex_outer_box_cutoff {d m : ℕ} (hd : 3 ≤ d)
    {bk : BetheKernel (Fin m)} {t : ℝ} {π₀ : Fin m → ℝ} {P₀ : Fin m → Fin m → ℝ}
    (hP_eq : ∀ a b : Fin m, bk.P (t : ℂ) a b = (P₀ a b : ℂ))
    (hP_nn : ∀ a b : Fin m, 0 ≤ P₀ a b) (hπ_pos : ∀ a : Fin m, 0 < π₀ a)
    (hπ_sum : ∑ a : Fin m, π₀ a = 1) (hrow : ∀ a : Fin m, ∑ b : Fin m, P₀ a b = π₀ a)
    (hP_cont : ∀ a b : Fin m, ContinuousAt (fun z ↦ bk.P z a b) (t : ℂ))
    (hquad : ∀ ρ : Fin m → ℝ, (∀ a, 0 ≤ ρ a) → ∑ a : Fin m, ρ a = 1 →
      ∑ a : Fin m, ∑ b : Fin m, ρ a * (P₀ a b / (π₀ a * π₀ b)) * ρ b ≤ 1)
    {U : Set (Fin m → ℝ)} (hU_open : IsOpen U) (hπ_mem : π₀ ∈ U) :
    open scoped Classical in
    ∃ r₀ > (0 : ℝ), ∃ η > (0 : ℝ), ∃ C > (0 : ℝ),
      (∀ z ∈ Metric.ball (t : ℂ) r₀, ∀ a : Fin m, bk.π z a ≠ 0) ∧
      (∀ n ≥ 1, Even (d * n) → ∀ z ∈ Metric.ball (t : ℂ) r₀,
        (∑ p ∈ (feasibleProfilesFinset n d m).filter (fun p ↦ profileVertexDensity n m p.1 ∉ U),
          expectedProfileAbsContrib d n m bk z p.1 p.2) ≤
          ((n : ℝ) + 1) ^ C * Real.exp (-η * (n : ℝ))) ∧
      (∀ n ≥ 1, Even (d * n) → ∀ z ∈ Metric.ball (t : ℂ) r₀,
        ‖cmFirstMoment d n bk z - cmFirstMomentOnSet d n m bk U z‖ ≤
          ((n : ℝ) + 1) ^ C * Real.exp (-η * (n : ℝ))) ∧
      Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1) ^ C * Real.exp (-η * (n : ℝ))) atTop (𝓝 0) := by
  classical
  obtain ⟨r₀, hr₀, η, hη, hπ_ne, hgap⟩ := complexProfileModRate_uniform_neg_gap hd hP_eq hP_nn
    hπ_pos hπ_sum hrow hP_cont hquad hU_open hπ_mem
  let C₁ : ℝ := ((m : ℝ) + 1) + 2 * (m : ℝ) * Real.log (d : ℝ) + 4 * ((m : ℝ) + 1)
  let C : ℝ := C₁ + ((m + m * m : ℕ) : ℝ) + 2 * ((m * m : ℕ) : ℝ) * Real.log (d : ℝ)
  have hlog_d_nn : 0 ≤ Real.log (d : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ d))
  have hC_pos : 0 < C := by
    have hC1_pos : 0 < C₁ := by dsimp only [C₁]; positivity
    dsimp only [C]; positivity
  have hbound : ∀ n ≥ 1, Even (d * n) → ∀ z ∈ Metric.ball (t : ℂ) r₀,
      (∑ p ∈ (feasibleProfilesFinset n d m).filter (fun p ↦ profileVertexDensity n m p.1 ∉ U),
        expectedProfileAbsContrib d n m bk z p.1 p.2) ≤
        ((n : ℝ) + 1) ^ C * Real.exp (-η * (n : ℝ)) := by
    intro n hn hS z hz
    have hterm : ∀ p ∈ (feasibleProfilesFinset n d m).filter
          (fun p ↦ profileVertexDensity n m p.1 ∉ U),
        expectedProfileAbsContrib d n m bk z p.1 p.2 ≤
          Real.exp (-η * (n : ℝ) + C₁ * Real.log ((n : ℝ) + 1)) := fun p hp ↦ by
      rcases Finset.mem_filter.mp hp with ⟨hpF, hpU⟩
      have hfeas := mem_feasibleProfilesFinset.mp hpF
      have hmarg := isEdgeMarginal_of_isFeasibleProfile (by omega) hn hfeas
      have hst := expectedProfileAbsContrib_le_exp (by omega) hn hS bk z hfeas
      by_cases hbot : complexProfileModRateEReal d bk z
          (profileVertexDensity n m p.1) (profileEdgeDensity n d m p.2) = ⊥
      · rw [(hst.1 hbot).1]; exact (Real.exp_pos _).le
      · have hle_E := hgap z hz _ _ hmarg hpU
        have hok : (∀ a : Fin m, bk.π z a = 0 → profileVertexDensity n m p.1 a = 0) ∧
            (∀ a b : Fin m, bk.M z a b = 0 → profileEdgeDensity n d m p.2 a b = 0) := by
          by_contra hnot
          exact hbot (by rw [complexProfileModRateEReal, ite_eq_right hnot])
        rw [complexProfileModRateEReal, ite_eq_left hok, EReal.coe_le_coe_iff] at hle_E
        exact (hst.2 hbot).trans (Real.exp_le_exp.mpr (by
          have hn_nn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
          nlinarith))
    have hlog_n1 : (1 / 2 : ℝ) ≤ Real.log ((n : ℝ) + 1) := by
      have h2le : (2 : ℝ) ≤ (n : ℝ) + 1 := by
        have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
        linarith
      exact half_le_log_two.trans (Real.log_le_log (by norm_num) h2le)
    have hd_pow : (d : ℝ) ^ (m * m) ≤ Real.exp (2 * ((m * m : ℕ) : ℝ) * Real.log (d : ℝ) *
        Real.log ((n : ℝ) + 1)) := by
      have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
      have hprod_nn : 0 ≤ ((m * m : ℕ) : ℝ) * Real.log (d : ℝ) :=
        mul_nonneg (Nat.cast_nonneg _) hlog_d_nn
      rw [← Real.exp_log (pow_pos hd_pos (m * m)), Real.log_pow]
      exact Real.exp_le_exp.mpr (by nlinarith)
    have hcard_le : (#((feasibleProfilesFinset n d m).filter
          (fun p ↦ profileVertexDensity n m p.1 ∉ U)) : ℝ) ≤
        (d : ℝ) ^ (m * m) * ((n : ℝ) + 1) ^ (m + m * m) :=
      (Nat.cast_le.mpr (Finset.card_filter_le _ _)).trans
        (card_feasibleProfilesFinset_le n d m (by omega))
    calc ∑ p ∈ (feasibleProfilesFinset n d m).filter (fun p ↦ profileVertexDensity n m p.1 ∉ U),
          expectedProfileAbsContrib d n m bk z p.1 p.2
        ≤ ∑ _p ∈ (feasibleProfilesFinset n d m).filter (fun p ↦ profileVertexDensity n m p.1 ∉ U),
            Real.exp (-η * (n : ℝ) + C₁ * Real.log ((n : ℝ) + 1)) := Finset.sum_le_sum hterm
      _ = (#((feasibleProfilesFinset n d m).filter
            (fun p ↦ profileVertexDensity n m p.1 ∉ U)) : ℝ) *
            Real.exp (-η * (n : ℝ) + C₁ * Real.log ((n : ℝ) + 1)) := by
            rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ((d : ℝ) ^ (m * m) * ((n : ℝ) + 1) ^ (m + m * m)) *
            Real.exp (-η * (n : ℝ) + C₁ * Real.log ((n : ℝ) + 1)) :=
            mul_le_mul_of_nonneg_right hcard_le (Real.exp_pos _).le
      _ ≤ (Real.exp (2 * ((m * m : ℕ) : ℝ) * Real.log (d : ℝ) * Real.log ((n : ℝ) + 1)) *
            Real.exp (((m + m * m : ℕ) : ℝ) * Real.log ((n : ℝ) + 1))) *
            Real.exp (-η * (n : ℝ) + C₁ * Real.log ((n : ℝ) + 1)) := by
            have hpow_eq : ((n : ℝ) + 1) ^ (m + m * m) =
                Real.exp (((m + m * m : ℕ) : ℝ) * Real.log ((n : ℝ) + 1)) := by
              rw [← Real.exp_log (pow_pos (by positivity : (0 : ℝ) < (n : ℝ) + 1) _), Real.log_pow]
            rw [hpow_eq]; gcongr
      _ = ((n : ℝ) + 1) ^ C * Real.exp (-η * (n : ℝ)) := by
            rw [← Real.exp_add, ← Real.exp_add, Real.rpow_def_of_pos (by positivity),
              ← Real.exp_add]
            congr 1; dsimp only [C]; ring
  have htend : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1) ^ C * Real.exp (-η * (n : ℝ))) atTop (𝓝 0) := by
    have h1 : Tendsto (fun x : ℝ ↦ x ^ C * Real.exp (-η * x)) atTop (𝓝 0) := by
      have h0 := tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero C η hη
      simpa only [neg_mul] using h0
    have hshift : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1) ^ C * Real.exp (-η * ((n : ℝ) + 1)))
        atTop (𝓝 0) :=
      h1.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    have hscaled := hshift.const_mul (Real.exp η)
    rw [mul_zero] at hscaled
    refine hscaled.congr fun n ↦ ?_
    rw [mul_left_comm, ← Real.exp_add]
    congr 2; ring
  exact ⟨r₀, hr₀, η, hη, C, hC_pos, hπ_ne, hbound,
    fun n hn hS z hz ↦ (norm_cmFirstMoment_sub_onSet_le d n m bk U z).trans (hbound n hn hS z hz),
    htend⟩

/-- Explicit outer-box exponential cutoff for the antiferromagnetic Potts / proper coloring model
(`d ≥ 3`, `q ≥ 2`, `β ∈ [0, 1]`). -/
theorem potts_outer_box_cutoff {d q : ℕ} (hd : 3 ≤ d) (hq : 2 ≤ q) {β : ℝ}
    (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1)
    {U : Set (Fin q → ℝ)} (hU_open : IsOpen U) (hπ_mem : (fun _ : Fin q ↦ 1 / (q : ℝ)) ∈ U) :
    open scoped Classical in
    ∃ r₀ > (0 : ℝ), ∃ η > (0 : ℝ), ∃ C > (0 : ℝ),
      (∀ z ∈ Metric.ball (β : ℂ) r₀, ∀ a : Fin q, (pottsKernel d q).π z a ≠ 0) ∧
      (∀ n ≥ 1, Even (d * n) → ∀ z ∈ Metric.ball (β : ℂ) r₀,
        ‖cmFirstMoment d n (pottsKernel d q) z -
            cmFirstMomentOnSet d n q (pottsKernel d q) U z‖ ≤
          ((n : ℝ) + 1) ^ C * Real.exp (-η * (n : ℝ))) ∧
      Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1) ^ C * Real.exp (-η * (n : ℝ))) atTop (𝓝 0) := by
  classical
  have hqR : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  have hden_pos : (0 : ℝ) < (q : ℝ) - 1 + β := by linarith
  have hdenC : (q : ℂ) - 1 + (β : ℂ) ≠ 0 := by exact_mod_cast hden_pos.ne'
  have hq0 : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hcont_den : ContinuousAt (fun z : ℂ ↦ (q : ℂ) - 1 + z) (β : ℂ) := by fun_prop
  let π₀ : Fin q → ℝ := fun _ ↦ 1 / (q : ℝ)
  let P₀ : Matrix (Fin q) (Fin q) ℝ := Matrix.of fun a b ↦
    (if a = b then β else 1) / ((q : ℝ) * ((q : ℝ) - 1 + β))
  have hP_eq : ∀ a b : Fin q, (pottsKernel d q).P (β : ℂ) a b = (P₀ a b : ℂ) := fun a b ↦ by
    simp only [pottsKernel, P₀, Matrix.of_apply]; split_ifs <;> push_cast <;> rfl
  have hP_nn : ∀ a b : Fin q, 0 ≤ P₀ a b := fun a b ↦ by
    simp only [P₀, Matrix.of_apply]; split_ifs <;> positivity
  have hπ_pos : ∀ a : Fin q, 0 < π₀ a := fun _ ↦ by dsimp only [π₀]; positivity
  have hπ_sum : ∑ a : Fin q, π₀ a = 1 := by
    simp [π₀, Finset.sum_const, nsmul_eq_mul, mul_inv_cancel₀ (by linarith : (q : ℝ) ≠ 0)]
  have hP_symm : P₀.IsSymm := by ext a b; simp [P₀, eq_comm]
  have hrow : ∀ a : Fin q, ∑ b : Fin q, P₀ a b = π₀ a := fun a ↦ by
    have hsum : (∑ b : Fin q, if a = b then β else (1 : ℝ)) = (q : ℝ) - 1 + β := by
      rw [show (∑ b : Fin q, if a = b then β else (1 : ℝ)) =
          (∑ b : Fin q, if b = a then β - 1 else 0) + ∑ _b : Fin q, (1 : ℝ) by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun b _ ↦ by by_cases h : a = b <;> simp [h, eq_comm]]
      simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Finset.sum_const,
        Finset.card_fin, nsmul_eq_mul, mul_one]; ring
    simp only [P₀, Matrix.of_apply, π₀, ← Finset.sum_div, hsum]
    field_simp [(by linarith : (q : ℝ) ≠ 0), hden_pos.ne']
  obtain ⟨r₀, hr₀, η, hη, C, hC, hπ_ne, _, hcut, htend⟩ :=
    complex_outer_box_cutoff (bk := pottsKernel d q) hd (t := β) (π₀ := π₀) (P₀ := P₀)
      hP_eq hP_nn hπ_pos hπ_sum hrow
      (fun a b ↦ by
        simp only [pottsKernel]
        by_cases h : a = b
        · simp only [h, ↓reduceIte]
          exact continuousAt_id.div (continuousAt_const.mul hcont_den) (mul_ne_zero hq0 hdenC)
        · simp only [h, ↓reduceIte]
          exact continuousAt_const.div (continuousAt_const.mul hcont_den) (mul_ne_zero hq0 hdenC))
      (fun ρ _ hρ1 ↦ quadForm_M_le_one_of_nonpos_eigenvalues hP_eq hπ_pos hπ_sum hP_symm hrow
        (fun _ hκ ↦ potts_nonconstant_eigenvalue_nonpos d hq hβ0 hβ1 hκ) hρ1)
      hU_open hπ_mem
  exact ⟨r₀, hr₀, η, hη, C, hC, hπ_ne, hcut, htend⟩

/-- Reindexed hardcore Bethe kernel on `Fin 2` (`0 ↦ false`, `1 ↦ true`), for direct profile
enumeration via `PairingCombinatorics`. -/
@[expose] noncomputable def hardcoreKernelFin2 (d : ℕ) : BetheKernel (Fin 2) where
  P α a b := (hardcoreKernel d).P α (decide (a = 1)) (decide (b = 1))
  P_symm α a b := (hardcoreKernel d).P_symm α (decide (a = 1)) (decide (b = 1))
  φ := (hardcoreKernel d).φ

/-- Explicit outer-box exponential cutoff for the hardcore model on `Fin 2`
(`d ≥ 3`, `α ∈ (0, 1/2)`). -/
theorem hardcore_outer_box_cutoff {d : ℕ} (hd : 3 ≤ d) {α : ℝ} (hα : 0 < α) (hα2 : α < 1 / 2)
    {U : Set (Fin 2 → ℝ)} (hU_open : IsOpen U)
    (hπ_mem : (fun a : Fin 2 ↦ if a = 1 then α else 1 - α) ∈ U) :
    open scoped Classical in
    ∃ r₀ > (0 : ℝ), ∃ η > (0 : ℝ), ∃ C > (0 : ℝ),
      (∀ z ∈ Metric.ball (α : ℂ) r₀, ∀ a : Fin 2, (hardcoreKernelFin2 d).π z a ≠ 0) ∧
      (∀ n ≥ 1, Even (d * n) → ∀ z ∈ Metric.ball (α : ℂ) r₀,
        ‖cmFirstMoment d n (hardcoreKernelFin2 d) z -
            cmFirstMomentOnSet d n 2 (hardcoreKernelFin2 d) U z‖ ≤
          ((n : ℝ) + 1) ^ C * Real.exp (-η * (n : ℝ))) ∧
      Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1) ^ C * Real.exp (-η * (n : ℝ))) atTop (𝓝 0) := by
  classical
  let π₀ : Fin 2 → ℝ := fun a ↦ if a = 1 then α else 1 - α
  let P₀ : Fin 2 → Fin 2 → ℝ := fun a b ↦
    if a = 1 then (if b = 1 then 0 else α) else (if b = 1 then α else 1 - 2 * α)
  have hP_eq : ∀ a b : Fin 2, (hardcoreKernelFin2 d).P (α : ℂ) a b = (P₀ a b : ℂ) := fun a b ↦ by
    fin_cases a <;> fin_cases b <;> simp [hardcoreKernelFin2, hardcoreKernel, P₀]
  have hP_nn : ∀ a b : Fin 2, 0 ≤ P₀ a b := fun a b ↦ by
    fin_cases a <;> fin_cases b <;> simp [P₀] <;> linarith
  have hπ_pos : ∀ a : Fin 2, 0 < π₀ a := fun a ↦ by
    fin_cases a <;> simp [π₀] <;> linarith
  have hπ_sum : ∑ a : Fin 2, π₀ a = 1 := by simp [Fin.sum_univ_two, π₀]
  have hrow : ∀ a : Fin 2, ∑ b : Fin 2, P₀ a b = π₀ a := fun a ↦ by
    fin_cases a <;> simp [Fin.sum_univ_two, P₀, π₀]; ring
  have hquad : ∀ ρ : Fin 2 → ℝ, (∀ a, 0 ≤ ρ a) → ∑ a : Fin 2, ρ a = 1 →
      ∑ a : Fin 2, ∑ b : Fin 2, ρ a * (P₀ a b / (π₀ a * π₀ b)) * ρ b ≤ 1 := by
    intro ρ _ hρ1
    rw [Fin.sum_univ_two] at hρ1 ⊢
    have h01 : (0 : Fin 2) ≠ 1 := by decide
    simp only [Fin.sum_univ_two, P₀, π₀, h01, ↓reduceIte, zero_div, mul_zero, zero_mul, add_zero]
    have h1α : (1 : ℝ) - α ≠ 0 := by linarith
    have hα0 : α ≠ 0 := hα.ne'
    have hρ0 : ρ 0 = 1 - ρ 1 := by linarith
    rw [hρ0]
    have hid : (1 - ρ 1) * ((1 - 2 * α) / ((1 - α) * (1 - α))) * (1 - ρ 1) +
        (1 - ρ 1) * (α / ((1 - α) * α)) * ρ 1 +
        ρ 1 * (α / (α * (1 - α))) * (1 - ρ 1) =
        1 - (ρ 1 - α) ^ 2 / (1 - α) ^ 2 := by
      field_simp [h1α, hα0]; ring
    rw [hid]
    have hsq : 0 ≤ (ρ 1 - α) ^ 2 / (1 - α) ^ 2 := by positivity
    linarith
  obtain ⟨r₀, hr₀, η, hη, C, hC, hπ_ne, _, hcut, htend⟩ :=
    complex_outer_box_cutoff (bk := hardcoreKernelFin2 d) hd (t := α) (π₀ := π₀) (P₀ := P₀)
      hP_eq hP_nn hπ_pos hπ_sum hrow
      (fun a b ↦ by
        fin_cases a <;> fin_cases b
        · change ContinuousAt (fun z : ℂ ↦ 1 - 2 * z) (α : ℂ); fun_prop
        · change ContinuousAt (fun z : ℂ ↦ z) (α : ℂ); fun_prop
        · change ContinuousAt (fun z : ℂ ↦ z) (α : ℂ); fun_prop
        · change ContinuousAt (fun _ : ℂ ↦ (0 : ℂ)) (α : ℂ); fun_prop)
      hquad hU_open hπ_mem
  exact ⟨r₀, hr₀, η, hη, C, hC, hπ_ne, hcut, htend⟩

end ComplexOuterBoxCutoff

end Papers.arxiv_2610_40510
