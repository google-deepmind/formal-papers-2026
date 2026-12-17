module

/-
Source paper: Zejia Chen, Chunyang Wang, and Xinyuan Zhang,
"Zero-freeness for Random Regular Graphs up to the Replica Symmetry Breaking Threshold",
arXiv:2610.40510v2 (2026), Appendix D.2 (Lemma D.3, `lem:local-moments`).
-/

public import Papers.arxiv_2610_40510.MomentBoundsFourier
public import Papers.arxiv_2610_40510.PairingCombinatorics

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import TauCeti.Analysis.SpecialFunctions.Gamma.Stirling.Basic
import TauCeti.Probability.Distributions.Uniform.Finite

/-!
# Local Moment Asymptotics (Appendix D.2, Lemma D.3)

This module proves **Lemma D.3** (`lem:local-moments`) of Zejia Chen, Chunyang Wang, and
Xinyuan Zhang, *Zero-freeness for Random Regular Graphs up to the Replica Symmetry Breaking
Threshold* (arXiv:2610.40510v2), combining:
- `lem_gradient` (Lemma D.1) and `det_V_mul_det_H_eq` from `MomentBoundsRate` /
  `MomentBoundsRateCore`;
- `fourier_saddle_uniform_limit`, `norm_saddleCharFn_eq_one_iff`, and
  `differentiableOn_cube_integral` from `MomentBoundsFourier`;
- `polynomial_representation_fixed_density` and `iterated_cauchy_coeff_formula` from
  `PairingCombinatorics`;
- `complex_discrete_laplace` from `ComplexLaplace`;
- the holomorphic Stirling estimate `TauCeti.norm_logGamma_sub_stirling_le`.

## Main declarations

* `symmNormInteraction`: symmetrized normalized interaction kernel
  `M_{ij}(P) = ½ (P_{ij} + P_{ji}) / (π_i π_j)`, agreeing with `P_{ij} / (π_i π_j)` on symmetric
  matrices `P`.
* `mem_boxVertexCounts_iff`, `sum_fixedDensityWeight_boxVertexCounts_eq`: membership
  characterization for `boxVertexCounts` and configuration-model box-sum identity.
* `lem_local_moments`: **Lemma D.3** (`lem:local-moments`), establishing both the uniform
  fixed-density asymptotics (Eq. `eq:asym-W-rho`) and the locally uniform box-sum convergence to
  `det(I - (d - 1) R_ζ)^{-1/2}` (Eq. `eq:asym-W-sum`).
-/

public section

noncomputable section

open Complex Filter Matrix MeasureTheory Metric Set Topology
open scoped BigOperators Finset Matrix

namespace Papers.arxiv_2610_40510

/-! ### 1. Symmetrized Normalized Kernel and Box Sum Identities -/

section BoxIdentities

/-- Normalized interaction kernel `M_{ij}(P) = ½ (P_{ij} + P_{ji}) / (π_i π_j)`, unconditionally
symmetric for every `(k + 1) × (k + 1)` complex matrix `P` and equal to `P_{ij} / (π_i π_j)`
whenever `P` is symmetric. -/
@[expose] noncomputable def symmNormInteraction {k : ℕ}
    (P : Matrix (Fin (k + 1)) (Fin (k + 1)) ℂ) (i j : Fin (k + 1)) : ℂ :=
  (P i j + P j i) / (2 * vertexMarginal P i * vertexMarginal P j)

/-- Symmetry of `symmNormInteraction P`. -/
lemma symmNormInteraction_symm {k : ℕ} (P : Matrix (Fin (k + 1)) (Fin (k + 1)) ℂ)
    (i j : Fin (k + 1)) : symmNormInteraction P i j = symmNormInteraction P j i := by
  simp only [symmNormInteraction]; ring

/-- For symmetric `P`, `symmNormInteraction P i j = P i j / (π_i π_j)`. -/
lemma symmNormInteraction_eq_of_isSymm {k : ℕ} {P : Matrix (Fin (k + 1)) (Fin (k + 1)) ℂ}
    (hP : P.IsSymm) (i j : Fin (k + 1)) :
    symmNormInteraction P i j = P i j / (vertexMarginal P i * vertexMarginal P j) := by
  simp only [symmNormInteraction, ← hP.apply j i]; ring

/-- Membership characterization for `boxVertexCounts a b n`. -/
lemma mem_boxVertexCounts_iff {k n : ℕ} {a b : Fin k → ℝ} {v : Fin (k + 1) → ℕ} :
    v ∈ boxVertexCounts a b n ↔
      (∑ i : Fin (k + 1), v i = n) ∧
        (fun i : Fin k ↦ (v i.castSucc : ℝ) / (n : ℝ)) ∈ openBox a b := by
  classical
  simp only [boxVertexCounts, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range,
    and_iff_right_iff_imp]
  intro ⟨hsum, _⟩ i
  have hle : v i ≤ n :=
    (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)).trans_eq hsum
  omega

/-- Rewriting the sum of `fixedDensityWeight` over `boxVertexCounts a b n` as a single
configuration-model expectation restricted to spin assignments whose empirical head coordinates
fall in `openBox a b`. -/
theorem sum_fixedDensityWeight_boxVertexCounts_eq {k : ℕ} (n d : ℕ)
    [MeasurableSpace (Equiv.Perm (SimpleGraph.HalfEdge (fun _ : Fin n ↦ d)))]
    [MeasurableSingletonClass (Equiv.Perm (SimpleGraph.HalfEdge (fun _ : Fin n ↦ d)))]
    (a b : Fin k → ℝ) (π : Fin (k + 1) → ℂ)
    (M : Fin (k + 1) → Fin (k + 1) → ℂ) (hM : ∀ i j, M i j = M j i) :
    letI : DecidablePred (fun σ : Fin n → Fin (k + 1) ↦
      (fun i : Fin k ↦ (vertexSpinCount σ i.castSucc : ℝ) / (n : ℝ)) ∈ openBox a b) :=
      Classical.decPred _
    ∑ v ∈ boxVertexCounts a b n, fixedDensityWeight n d v π M hM =
      ∫ ℳ,
        ∑ σ ∈ Finset.univ.filter (fun σ : Fin n → Fin (k + 1) ↦
          (fun i : Fin k ↦ (vertexSpinCount σ i.castSucc : ℝ) / (n : ℝ)) ∈ openBox a b),
          (∏ u : Fin n, π (σ u)) * pairingEdgeWeight (fun h ↦ σ h.1) M hM ℳ
        ∂(SimpleGraph.configPairingMeasure (fun _ : Fin n ↦ d)) := by
  classical
  simp only [fixedDensityWeight, SimpleGraph.configPairingMeasure_def,
    Finset.integral_uniformOn_finset, ← Finset.smul_sum]
  congr 1
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun ℳ _ ↦ ?_
  symm
  rw [← Finset.sum_fiberwise_of_maps_to (g := vertexSpinCount) (t := boxVertexCounts a b n)]
  · refine Finset.sum_congr rfl fun v hv ↦ Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext σ; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun ⟨_, hσ⟩ ↦ hσ, fun hσ ↦ ⟨hσ ▸ (mem_boxVertexCounts_iff.mp hv).2, hσ⟩⟩
  · intro σ hσ
    rw [mem_boxVertexCounts_iff]
    have hsum : ∑ i : Fin (k + 1), vertexSpinCount σ i = n := by
      have h1 := Finset.card_eq_sum_card_fiberwise (f := σ) (s := Finset.univ) (t := Finset.univ)
        (fun _ _ ↦ Finset.mem_univ _)
      simpa [vertexSpinCount] using h1.symm
    exact ⟨hsum, (Finset.mem_filter.mp hσ).2⟩

/-- When `openBox a b` lies inside `{x | ∀ j, 0 < simplexLift x j}`, `v ↦ (v_i / n)_{i < k}`
bijects `boxVertexCounts a b n` onto `latticePoints a b n` (`n ≥ 1`), with positive entries. -/
private lemma boxVertexCounts_bij_latticePoints {k n : ℕ} (hn : 1 ≤ n)
    {a b : Fin k → ℝ} (hbox_pos : ∀ x ∈ openBox a b, ∀ j : Fin (k + 1), 0 < simplexLift x j) :
    Set.BijOn (fun v : Fin (k + 1) → ℕ ↦ fun i : Fin k ↦ (v i.castSucc : ℝ) / (n : ℝ))
      (boxVertexCounts a b n : Set (Fin (k + 1) → ℕ))
      (latticePoints a b n : Set (Fin k → ℝ)) ∧
    ∀ v ∈ boxVertexCounts a b n, (∑ j : Fin (k + 1), v j = n) ∧ ∀ j : Fin (k + 1), 1 ≤ v j := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hn0 : n ≠ 0 := by omega
  have hpos_v : ∀ v ∈ boxVertexCounts a b n,
      (∑ j : Fin (k + 1), v j = n) ∧ ∀ j : Fin (k + 1), 1 ≤ v j := fun v hv ↦ by
    obtain ⟨hv_sum, hv_box⟩ := mem_boxVertexCounts_iff.mp hv
    refine ⟨hv_sum, fun j ↦ ?_⟩
    set x : Fin k → ℝ := fun i ↦ (v i.castSucc : ℝ) / (n : ℝ)
    refine Fin.lastCases ?_ (fun i ↦ ?_) j
    · have hxj : 0 < simplexLift x (Fin.last k) := hbox_pos x hv_box (Fin.last k)
      have hsum_r : ∑ i : Fin k, (v i.castSucc : ℝ) + (v (Fin.last k) : ℝ) = (n : ℝ) := by
        simpa [Fin.sum_univ_castSucc] using congrArg (Nat.cast (R := ℝ)) hv_sum
      have hlast : simplexLift x (Fin.last k) = (v (Fin.last k) : ℝ) / (n : ℝ) := by
        simp only [simplexLift, Fin.snoc_last, x, ← Finset.sum_div]
        field_simp [hn_pos.ne']; linarith
      rw [hlast] at hxj
      exact Nat.succ_le_of_lt (Nat.cast_pos.mp ((div_pos_iff_of_pos_right hn_pos).mp hxj))
    · have hxj : 0 < (v i.castSucc : ℝ) / (n : ℝ) := by
        simpa [simplexLift, x] using hbox_pos x hv_box i.castSucc
      exact Nat.succ_le_of_lt (Nat.cast_pos.mp ((div_pos_iff_of_pos_right hn_pos).mp hxj))
  refine ⟨⟨fun v hv ↦ ?_, fun v₁ hv₁ v₂ hv₂ hEq ↦ ?_, fun x hx ↦ ?_⟩, hpos_v⟩
  · rw [Finset.mem_coe, mem_latticePoints_iff hn0]
    exact ⟨(mem_boxVertexCounts_iff.mp hv).2, fun i ↦ (v i.castSucc : ℤ), fun i ↦ by simp⟩
  · have hsum₁ := (hpos_v v₁ hv₁).1; have hsum₂ := (hpos_v v₂ hv₂).1
    have hhead : ∀ i : Fin k, v₁ i.castSucc = v₂ i.castSucc := fun i ↦ by
      exact_mod_cast (div_left_inj₀ hn_pos.ne').mp (congrFun hEq i)
    funext j; refine Fin.lastCases ?_ hhead j
    rw [Fin.sum_univ_castSucc] at hsum₁ hsum₂
    have := Finset.sum_congr rfl fun i (_ : i ∈ Finset.univ) ↦ hhead i; omega
  · rw [Finset.mem_coe, mem_latticePoints_iff hn0] at hx; rcases hx with ⟨hx_box, m, hm⟩
    have hm_pos : ∀ i : Fin k, 0 < m i := fun i ↦ by
      have h1 : 0 < (m i : ℝ) / (n : ℝ) := by
        simpa [simplexLift, hm i] using hbox_pos x hx_box i.castSucc
      exact Int.cast_pos.mp ((div_pos_iff_of_pos_right hn_pos).mp h1)
    have hsum_lt : ∑ i : Fin k, (m i).toNat < n := by
      have h1 : 0 < 1 - ∑ i : Fin k, (m i : ℝ) / (n : ℝ) := by
        simpa [simplexLift, hm] using hbox_pos x hx_box (Fin.last k)
      have h2 : ∑ i : Fin k, (m i : ℝ) < (n : ℝ) := by
        rw [← Finset.sum_div, sub_pos, div_lt_one hn_pos] at h1; exact h1
      have hcast : ((∑ i : Fin k, (m i).toNat : ℕ) : ℝ) = ∑ i : Fin k, (m i : ℝ) := by
        rw [Nat.cast_sum]
        exact Finset.sum_congr rfl fun i _ ↦ by
          exact_mod_cast Int.toNat_of_nonneg (hm_pos i).le
      exact Nat.cast_lt.mp (hcast.symm ▸ h2)
    let v : Fin (k + 1) → ℕ :=
      Fin.snoc (fun i : Fin k ↦ (m i).toNat) (n - ∑ i : Fin k, (m i).toNat)
    have hv_sum : ∑ j : Fin (k + 1), v j = n := by
      rw [Fin.sum_univ_castSucc]; simp only [v, Fin.snoc_castSucc, Fin.snoc_last]; omega
    have hv_eq : (fun i : Fin k ↦ (v i.castSucc : ℝ) / (n : ℝ)) = x := funext fun i ↦ by
      have htoR : ((m i).toNat : ℝ) = (m i : ℝ) := by
        exact_mod_cast Int.toNat_of_nonneg (hm_pos i).le
      simp only [v, Fin.snoc_castSucc, htoR, hm i]
    exact ⟨v, Finset.mem_coe.mpr (mem_boxVertexCounts_iff.mpr ⟨hv_sum, hv_eq.symm ▸ hx_box⟩), hv_eq⟩

end BoxIdentities

/-! ### 2. Holomorphic Gamma–Stirling Remainder -/

section GammaStirling

/-- Functional equation `logGamma (z + 1) = logGamma z + log z` on the open right half-plane
`{z : ℂ | 0 < z.re}`. -/
private lemma logGamma_add_one {z : ℂ} (hz : 0 < z.re) :
    TauCeti.logGamma (z + 1) = TauCeti.logGamma z + Complex.log z := by
  let H : Set ℂ := {w : ℂ | 0 < w.re}
  let g : ℂ → ℂ := fun w ↦ TauCeti.logGamma (w + 1) - TauCeti.logGamma w - Complex.log w
  have hH_open : IsOpen H := isOpen_lt continuous_const Complex.continuous_re
  have hH_pre : IsPreconnected H := (convex_halfSpace_re_gt 0).isPreconnected
  have hg_diff : DifferentiableOn ℂ g H := fun w hw ↦ by
    have hw_re : 0 < w.re := hw
    have hw1 : 0 < (w + 1).re := by simp; linarith
    have hd1 : DifferentiableAt ℂ (fun u ↦ TauCeti.logGamma (u + 1)) w :=
      (TauCeti.differentiableOn_logGamma.differentiableAt
        (Complex.isOpen_slitPlane.mem_nhds (Or.inl hw1))).comp w
        (differentiableAt_id.add (differentiableAt_const 1))
    have hd2 : DifferentiableAt ℂ TauCeti.logGamma w :=
      TauCeti.differentiableOn_logGamma.differentiableAt
        (Complex.isOpen_slitPlane.mem_nhds (Or.inl hw_re))
    exact ((hd1.sub hd2).sub (Complex.differentiableAt_log (Or.inl hw_re))).differentiableWithinAt
  have hexp_one : ∀ w ∈ H, Complex.exp (g w) = 1 := fun w hw ↦ by
    have hw_re : 0 < w.re := hw
    have hw1 : 0 < (w + 1).re := by simp; linarith
    have hw_ne : w ≠ 0 := fun h0 ↦ by rw [h0, Complex.zero_re] at hw_re; exact lt_irrefl 0 hw_re
    have hG_ne : Complex.Gamma w ≠ 0 := Complex.Gamma_ne_zero_of_re_pos hw_re
    simp only [g, Complex.exp_sub, TauCeti.exp_logGamma (Or.inl hw1),
      TauCeti.exp_logGamma (Or.inl hw_re), Complex.exp_log hw_ne, Complex.Gamma_add_one w hw_ne]
    field_simp [hw_ne, hG_ne]
  have hderiv_zero : ∀ w ∈ H, deriv g w = 0 := fun w hw ↦ by
    have h1 : HasDerivAt (fun u ↦ Complex.exp (g u)) (Complex.exp (g w) * deriv g w) w :=
      (hg_diff.differentiableAt (hH_open.mem_nhds hw)).hasDerivAt.cexp
    have h2 : HasDerivAt (fun u ↦ Complex.exp (g u)) 0 w :=
      (hasDerivAt_const w (1 : ℂ)).congr_of_eventuallyEq
        (Filter.mem_of_superset (hH_open.mem_nhds hw) fun u hu ↦ hexp_one u hu)
    exact (mul_eq_zero.mp (h1.unique h2)).resolve_left (Complex.exp_ne_zero _)
  have hconst := hH_open.is_const_of_deriv_eq_zero hH_pre hg_diff hderiv_zero hz
    (show (1 : ℂ) ∈ H by simp [H])
  have hg1 : g 1 = 0 := by simp [g, show (1 : ℂ) + 1 = 2 by norm_num]
  exact sub_eq_zero.mp (by
    rw [show TauCeti.logGamma (z + 1) - (TauCeti.logGamma z + Complex.log z) = g z by
      simp only [g]; ring, hconst, hg1])

/-- Holomorphic Stirling remainder `logGamma (w + 1) - ((w + 1/2) log w - w + ½ log(2π))`. -/
private noncomputable def stirlingErr (w : ℂ) : ℂ :=
  TauCeti.logGamma (w + 1) -
    ((w + 1 / 2) * Complex.log w - w + ((Real.log (2 * Real.pi) / 2 : ℝ) : ℂ))

/-- Holomorphy of `stirlingErr` on `{w : ℂ | 0 < w.re}`. -/
private lemma differentiableAt_stirlingErr {w : ℂ} (hw : 0 < w.re) :
    DifferentiableAt ℂ stirlingErr w := by
  have hw1 : (w + 1) ∈ Complex.slitPlane := Or.inl (by simp; linarith)
  have h1 : DifferentiableAt ℂ (fun u ↦ TauCeti.logGamma (u + 1)) w :=
    (TauCeti.differentiableOn_logGamma.differentiableAt
      (Complex.isOpen_slitPlane.mem_nhds hw1)).comp w
      (differentiableAt_id.add (differentiableAt_const 1))
  have h2 : DifferentiableAt ℂ (fun u ↦ (u + 1 / 2) * Complex.log u - u +
      ((Real.log (2 * Real.pi) / 2 : ℝ) : ℂ)) w :=
    (((differentiableAt_id.add (differentiableAt_const _)).mul
      (Complex.differentiableAt_log (Or.inl hw))).sub differentiableAt_id).add
      (differentiableAt_const _)
  exact h1.sub h2

/-- Explicit `2 / Re w` uniform bound on `‖stirlingErr w‖` on `{w : ℂ | 0 < w.re}`. -/
private lemma norm_stirlingErr_le {w : ℂ} (hw : 0 < w.re) : ‖stirlingErr w‖ ≤ 2 / w.re := by
  have hw0 : w ≠ 0 := fun h0 ↦ by rw [h0, Complex.zero_re] at hw; exact lt_irrefl 0 hw
  have hrew : stirlingErr w = TauCeti.logGamma w -
      ((w - 1 / 2) * Complex.log w - w + ((Real.log (2 * Real.pi) / 2 : ℝ) : ℂ)) := by
    simp only [stirlingErr, logGamma_add_one hw]; ring
  rw [hrew]
  have harg : |w.arg| ≤ Real.pi - Real.pi / 2 := by
    rw [show Real.pi - Real.pi / 2 = Real.pi / 2 by ring]
    exact Complex.abs_arg_le_pi_div_two_iff.mpr hw.le
  have hst := TauCeti.norm_logGamma_sub_stirling_le (s := w) (δ := Real.pi / 2)
    (by positivity) (by linarith [Real.pi_pos]) harg hw0
  simp only [Real.cos_pi_div_two, sub_zero, one_pow, one_mul] at hst
  exact hst.trans (div_le_div_of_nonneg_left zero_le_two hw (Complex.re_le_norm w))

/-- Exact factorial identity `m! = exp (stirlingErr m) * exp ((m + 1/2) log m - m + ½ log(2π))`
for `m ≥ 1`. -/
private lemma factorial_eq_exp_stirlingErr {m : ℕ} (hm : 1 ≤ m) :
    (Nat.factorial m : ℂ) = Complex.exp (stirlingErr (m : ℂ)) *
      Complex.exp (((m : ℂ) + 1 / 2) * Complex.log (m : ℂ) - (m : ℂ) +
        ((Real.log (2 * Real.pi) / 2 : ℝ) : ℂ)) := by
  rw [← Complex.exp_add]
  have hsum : stirlingErr (m : ℂ) +
      (((m : ℂ) + 1 / 2) * Complex.log (m : ℂ) - (m : ℂ) +
        ((Real.log (2 * Real.pi) / 2 : ℝ) : ℂ)) = TauCeti.logGamma ((m : ℂ) + 1) := by
    simp only [stirlingErr]; ring
  have hm_re : 0 < ((m : ℂ) + 1).re := by
    simp only [Complex.add_re, Complex.natCast_re, Complex.one_re]; positivity
  rw [hsum, TauCeti.exp_logGamma (Or.inl hm_re), Complex.Gamma_nat_eq_factorial]

/-- Exact factorial ratio identity separating the holomorphic Stirling factor from the leading
asymptotic exponent and `d^{k/2}` factor. -/
private lemma factorial_ratio_eq_stirling {k n d : ℕ} (hn : 1 ≤ n) (hd : 2 ≤ d)
    (v : Fin (k + 1) → ℕ) (hv_sum : ∑ a, v a = n) (hv_pos : ∀ a, 1 ≤ v a) :
    let x : Fin k → ℝ := fun i ↦ (v i.castSucc : ℝ) / (n : ℝ)
    ((Nat.factorial n : ℂ) / (Nat.factorial (d * n) : ℂ)) *
        (∏ a : Fin (k + 1), ((Nat.factorial (d * v a) : ℂ) / (Nat.factorial (v a) : ℂ))) =
      Complex.exp (stirlingErr (n : ℂ) - stirlingErr ((d * n : ℕ) : ℂ) +
        ∑ a : Fin (k + 1),
          (stirlingErr (((d * n : ℕ) : ℂ) * simplexLift (ofRealVec x) a) -
            stirlingErr ((n : ℂ) * simplexLift (ofRealVec x) a))) *
      (((d : ℝ) ^ ((k : ℝ) / 2) : ℝ) : ℂ) *
      ∏ a : Fin (k + 1), ((((v a : ℝ) / (n : ℝ) : ℝ) : ℂ)) ^ ((d - 1) * v a) := by
  intro x
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hn_ne_C : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
  have hdn : 1 ≤ d * n := Nat.mul_pos (by omega) hn
  have hlift : ∀ a : Fin (k + 1), (n : ℂ) * simplexLift (ofRealVec x) a = (v a : ℂ) := fun a ↦ by
    refine Fin.lastCases ?_ (fun i ↦ by
      simp only [simplexLift, Fin.snoc_castSucc, ofRealVec, x, Complex.ofReal_div,
        Complex.ofReal_natCast, mul_div_cancel₀ _ hn_ne_C]) a
    have hsum_c : ∑ i : Fin k, (v i.castSucc : ℂ) + (v (Fin.last k) : ℂ) = (n : ℂ) := by
      simpa [Fin.sum_univ_castSucc] using congrArg (Nat.cast (R := ℂ)) hv_sum
    simp only [simplexLift, Fin.snoc_last, ofRealVec, x]
    rw [mul_sub, mul_one, Finset.mul_sum, Finset.sum_congr rfl fun i _ ↦ by
      rw [Complex.ofReal_div, Complex.ofReal_natCast, Complex.ofReal_natCast,
        mul_div_cancel₀ _ hn_ne_C]]
    linear_combination -hsum_c
  have hlift_d : ∀ a : Fin (k + 1),
      ((d * n : ℕ) : ℂ) * simplexLift (ofRealVec x) a = ((d * v a : ℕ) : ℂ) := fun a ↦ by
    rw [Nat.cast_mul, mul_assoc, hlift a, Nat.cast_mul]
  let S_log : ℕ → ℂ := fun m ↦
    ((m : ℂ) + 1 / 2) * Complex.log (m : ℂ) - (m : ℂ) + ((Real.log (2 * Real.pi) / 2 : ℝ) : ℂ)
  have hfac : ∀ {m : ℕ}, 1 ≤ m →
      (Nat.factorial m : ℂ) = Complex.exp (stirlingErr (m : ℂ)) * Complex.exp (S_log m) :=
    fun hm ↦ factorial_eq_exp_stirlingErr hm
  have hLHS : ((Nat.factorial n : ℂ) / (Nat.factorial (d * n) : ℂ)) *
        (∏ a : Fin (k + 1), ((Nat.factorial (d * v a) : ℂ) / (Nat.factorial (v a) : ℂ))) =
      Complex.exp (stirlingErr (n : ℂ) - stirlingErr ((d * n : ℕ) : ℂ) +
        ∑ a : Fin (k + 1), (stirlingErr ((d * v a : ℕ) : ℂ) - stirlingErr (v a : ℂ))) *
      Complex.exp (S_log n - S_log (d * n) +
        ∑ a : Fin (k + 1), (S_log (d * v a) - S_log (v a))) := by
    rw [hfac hn, hfac hdn,
      show ∏ a : Fin (k + 1), ((Nat.factorial (d * v a) : ℂ) / (Nat.factorial (v a) : ℂ)) =
          Complex.exp (∑ a, (stirlingErr ((d * v a : ℕ) : ℂ) - stirlingErr (v a : ℂ))) *
          Complex.exp (∑ a, (S_log (d * v a) - S_log (v a))) by
        rw [Complex.exp_sum, Complex.exp_sum, ← Finset.prod_mul_distrib]
        exact Finset.prod_congr rfl fun a _ ↦ by
          rw [hfac (Nat.mul_pos (by omega) (hv_pos a)), hfac (hv_pos a),
            Complex.exp_sub, Complex.exp_sub]; ring]
    conv_rhs => rw [Complex.exp_add, Complex.exp_sub, Complex.exp_add, Complex.exp_sub]
    ring
  rw [hLHS]; simp_rw [hlift, hlift_d]; rw [mul_assoc]; congr 1
  have hlog_mul : ∀ {m : ℕ}, 1 ≤ m →
      Complex.log ((d * m : ℕ) : ℂ) = ((Real.log d : ℝ) : ℂ) + ((Real.log m : ℝ) : ℂ) :=
    fun {m} hm ↦ by
      have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
      rw [show ((d * m : ℕ) : ℂ) = (((d : ℝ) * (m : ℝ) : ℝ) : ℂ) by push_cast; rfl,
        ← Complex.ofReal_log (by positivity), Real.log_mul hd_pos.ne' hm_pos.ne',
        Complex.ofReal_add]
  have hlog_nat : ∀ {m : ℕ}, 1 ≤ m → Complex.log (m : ℂ) = ((Real.log m : ℝ) : ℂ) := fun {m} _ ↦ by
    rw [show (m : ℂ) = ((m : ℝ) : ℂ) by simp, ← Complex.ofReal_log (Nat.cast_nonneg m)]
  have hS_main : S_log n - S_log (d * n) + ∑ a : Fin (k + 1), (S_log (d * v a) - S_log (v a)) =
      (((k : ℝ) / 2 * Real.log (d : ℝ) : ℝ) : ℂ) +
      ∑ a : Fin (k + 1),
        (((d : ℂ) - 1) * (v a : ℂ)) * (((Real.log ((v a : ℝ) / (n : ℝ)) : ℝ) : ℂ)) := by
    have hsum_v : ∑ a : Fin (k + 1), (v a : ℂ) = (n : ℂ) := by exact_mod_cast hv_sum
    have hdn_diff : S_log n - S_log (d * n) =
        -(((d : ℂ) - 1) * (n : ℂ)) * ((Real.log (n : ℝ) : ℝ) : ℂ) -
        ((d : ℂ) * (n : ℂ) + 1 / 2) * ((Real.log (d : ℝ) : ℝ) : ℂ) + ((d : ℂ) - 1) * (n : ℂ) := by
      dsimp only [S_log]; rw [hlog_mul hn, hlog_nat hn, Nat.cast_mul]; ring
    have hsum_S : ∑ a : Fin (k + 1), (S_log (d * v a) - S_log (v a)) =
        (∑ a : Fin (k + 1), (((d : ℂ) - 1) * (v a : ℂ)) * ((Real.log (v a : ℝ) : ℝ) : ℂ)) +
        ((d : ℂ) * (n : ℂ) + ((k : ℂ) + 1) / 2) * ((Real.log (d : ℝ) : ℝ) : ℂ) -
        ((d : ℂ) - 1) * (n : ℂ) := by
      rw [Finset.sum_congr rfl fun a _ ↦ show S_log (d * v a) - S_log (v a) =
            (((d : ℂ) - 1) * (v a : ℂ)) * ((Real.log (v a : ℝ) : ℝ) : ℂ) +
            ((d : ℂ) * (v a : ℂ) + 1 / 2) * ((Real.log (d : ℝ) : ℝ) : ℂ) -
            ((d : ℂ) - 1) * (v a : ℂ) by
          dsimp only [S_log]; rw [hlog_mul (hv_pos a), hlog_nat (hv_pos a), Nat.cast_mul]; ring,
        Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.sum_mul, Finset.sum_add_distrib,
        ← Finset.mul_sum, ← Finset.mul_sum, hsum_v]
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      push_cast; ring
    have hlog_div : ∑ a : Fin (k + 1),
        (((d : ℂ) - 1) * (v a : ℂ)) * (((Real.log ((v a : ℝ) / (n : ℝ)) : ℝ) : ℂ)) =
        (∑ a : Fin (k + 1), (((d : ℂ) - 1) * (v a : ℂ)) * ((Real.log (v a : ℝ) : ℝ) : ℂ)) -
        (((d : ℂ) - 1) * (n : ℂ)) * ((Real.log (n : ℝ) : ℝ) : ℂ) := by
      have h1 : ∀ a : Fin (k + 1), (((Real.log ((v a : ℝ) / (n : ℝ)) : ℝ) : ℂ)) =
          ((Real.log (v a : ℝ) : ℝ) : ℂ) - ((Real.log (n : ℝ) : ℝ) : ℂ) := fun a ↦ by
        rw [Real.log_div (Nat.cast_ne_zero.mpr (by have := hv_pos a; omega)) hn_pos.ne',
          Complex.ofReal_sub]
      simp_rw [h1, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.mul_sum, hsum_v]
    rw [hdn_diff, hsum_S, hlog_div]; push_cast; ring
  rw [hS_main, Complex.exp_add, Complex.exp_sum]; congr 1
  · rw [← Complex.ofReal_exp, mul_comm ((k : ℝ) / 2), ← Real.rpow_def_of_pos hd_pos]
  · refine Finset.prod_congr rfl fun a _ ↦ ?_
    have hv_div_pos : (0 : ℝ) < (v a : ℝ) / (n : ℝ) :=
      div_pos (Nat.cast_pos.mpr (hv_pos a)) hn_pos
    rw [show (((d : ℂ) - 1) * (v a : ℂ)) * (((Real.log ((v a : ℝ) / (n : ℝ)) : ℝ) : ℂ)) =
          (((d - 1) * v a : ℕ) : ℂ) * Complex.log (((v a : ℝ) / (n : ℝ) : ℝ) : ℂ) by
        rw [← Complex.ofReal_log hv_div_pos.le, Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ d),
          Nat.cast_one],
      Complex.exp_nat_mul, Complex.exp_log (Complex.ofReal_ne_zero.mpr hv_div_pos.ne')]

end GammaStirling

/-! ### 3. Polynomial Evaluation and Exact Cauchy Representation -/

section CauchyRepresentation

/-- Algebra homomorphism evaluating the last variable `X (Fin.last k)` at `1`. -/
private noncomputable def evalLastOne {k : ℕ} :
    MvPolynomial (Fin (k + 1)) ℂ →ₐ[ℂ] MvPolynomial (Fin k) ℂ :=
  MvPolynomial.aeval (Fin.lastCases (1 : MvPolynomial (Fin k) ℂ) MvPolynomial.X)

private lemma isHomogeneous_quadraticFormPoly {m : ℕ} (P : Fin m → Fin m → ℂ) :
    (quadraticFormPoly P).IsHomogeneous 2 := by
  unfold quadraticFormPoly
  refine MvPolynomial.IsHomogeneous.sum _ _ _ fun i _ ↦
    MvPolynomial.IsHomogeneous.sum _ _ _ fun j _ ↦ ?_
  have h1 : (MvPolynomial.C (P i j) * MvPolynomial.X i).IsHomogeneous 1 :=
    (MvPolynomial.isHomogeneous_X ℂ i).C_mul (P i j)
  simpa using h1.mul (MvPolynomial.isHomogeneous_X ℂ j)

/-- For a homogeneous polynomial `F` of degree `S` in `k + 1` variables and any multi-index `α` with
`∑ a, α a = S`, setting the last variable to `1` preserves the coefficient `[X^α] F`. -/
private lemma coeff_evalLastOne_of_isHomogeneous {k S : ℕ}
    {F : MvPolynomial (Fin (k + 1)) ℂ} (hF : F.IsHomogeneous S)
    (α : Fin (k + 1) → ℕ) (hα : ∑ a, α a = S) :
    (evalLastOne F).coeff (Finsupp.equivFunOnFinite.symm fun i : Fin k ↦ α i.castSucc) =
      F.coeff (Finsupp.equivFunOnFinite.symm α) := by
  let drop : (Fin (k + 1) →₀ ℕ) → (Fin k →₀ ℕ) :=
    fun d ↦ Finsupp.equivFunOnFinite.symm fun i : Fin k ↦ d i.castSucc
  have heval_mon : ∀ (d : Fin (k + 1) →₀ ℕ) (c : ℂ),
      evalLastOne (MvPolynomial.monomial d c) = MvPolynomial.monomial (drop d) c := fun d c ↦ by
    rw [MvPolynomial.monomial_eq, map_mul, evalLastOne, MvPolynomial.aeval_C,
      MvPolynomial.algebraMap_eq, Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _),
      map_prod, Fin.prod_univ_castSucc]
    simp only [map_pow, MvPolynomial.aeval_X, Fin.lastCases_last, one_pow, mul_one,
      Fin.lastCases_castSucc]
    rw [MvPolynomial.monomial_eq, Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _)]
    congr 1
  let α₀ : Fin (k + 1) →₀ ℕ := Finsupp.equivFunOnFinite.symm α
  let α' : Fin k →₀ ℕ := Finsupp.equivFunOnFinite.symm fun i : Fin k ↦ α i.castSucc
  change (evalLastOne F).coeff α' = F.coeff α₀
  conv_lhs => rw [F.as_sum]
  rw [map_sum, MvPolynomial.coeff_sum]
  have hterm : ∀ d ∈ F.support,
      (evalLastOne (MvPolynomial.monomial d (F.coeff d))).coeff α' =
        if d = α₀ then F.coeff d else 0 := fun d hd ↦ by
    rw [heval_mon, MvPolynomial.coeff_monomial]
    have hdeg_eq : d.degree = ∑ a : Fin (k + 1), d a := by
      simp only [Finsupp.degree_apply]
      exact Finset.sum_subset (Finset.subset_univ _) fun a _ ha ↦ Finsupp.notMem_support_iff.mp ha
    have hdeg : ∑ a : Fin (k + 1), d a = S := by
      have hne : F.coeff d ≠ 0 := MvPolynomial.mem_support_iff.mp hd
      by_contra hne_deg
      exact hne (hF.coeff_eq_zero (by rw [hdeg_eq]; exact hne_deg))
    have hiff : drop d = α' ↔ d = α₀ := by
      constructor
      · intro h; ext a; refine Fin.lastCases ?_ (fun i ↦ ?_) a
        · have hhead : ∀ i : Fin k, d i.castSucc = α i.castSucc := fun i ↦ by
            simpa [drop, α'] using DFunLike.congr_fun h i
          rw [Fin.sum_univ_castSucc] at hdeg hα
          have hs : ∑ i : Fin k, d i.castSucc = ∑ i : Fin k, α i.castSucc :=
            Finset.sum_congr rfl fun i _ ↦ hhead i
          change d (Fin.last k) = α (Fin.last k); omega
        · simpa [drop, α', α₀] using DFunLike.congr_fun h i
      · rintro rfl; ext i; simp [drop, α', α₀]
    simp [hiff]
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
  by_cases hmem : α₀ ∈ F.support
  · simp [hmem]
  · simp [hmem, MvPolynomial.notMem_support_iff.mp hmem]

/-- Evaluation of `evalLastOne (quadraticFormPoly P)` at `u_i = exp (s'_i + i θ_i)` equals
`saddleL P s' * saddleCharFn (saddleQ P s') θ`. -/
private lemma eval_evalLastOne_quadraticFormPoly {k : ℕ}
    (P : Matrix (Fin (k + 1)) (Fin (k + 1)) ℂ) (s' : Fin k → ℂ)
    (hL : saddleL P s' ≠ 0) (θ : Fin k → ℝ) :
    MvPolynomial.eval
        (fun i : Fin k ↦ Complex.exp (s' i) * Complex.exp (Complex.I * (θ i : ℂ)))
        (evalLastOne (quadraticFormPoly P)) =
      saddleL P s' * saddleCharFn (saddleQ P s') θ := by
  let u : Fin k → ℂ := fun i ↦ Complex.exp (s' i) * Complex.exp (Complex.I * (θ i : ℂ))
  change MvPolynomial.eval u (evalLastOne (quadraticFormPoly P)) = _
  have hX : ∀ a : Fin (k + 1),
      MvPolynomial.eval u (evalLastOne (MvPolynomial.X a)) =
        Complex.exp (zeroExtend s' a) * Complex.exp (Complex.I * ((zeroExtend θ a : ℝ) : ℂ)) :=
    fun a ↦ Fin.lastCases (by simp [evalLastOne, zeroExtend])
      (fun i ↦ by simp [evalLastOne, zeroExtend, u]) a
  have hC : ∀ c : ℂ, MvPolynomial.eval u (evalLastOne (MvPolynomial.C c)) = c := fun c ↦ by
    simp [evalLastOne]
  simp only [quadraticFormPoly, map_sum, map_mul, hC, hX, saddleCharFn, saddleQ, Matrix.of_apply,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
  generalize P a b = p
  conv_rhs => rw [← mul_assoc, mul_div_cancel₀ _ hL]
  rw [Complex.exp_add, Complex.ofReal_add, mul_add, Complex.exp_add]
  ring

/-- Exact representation of `fixedDensityWeight` at integer vertex counts `v` (with `Even (d * n)`,
`1 ≤ n`, `∀ a, 1 ≤ v a`) as `((2π n)^{k/2})⁻¹ * g_raw * exp (n f(x, ζ))`. -/
private lemma fixedDensityWeight_eq_stirling_fourier {k n d : ℕ}
    [MeasurableSpace (Equiv.Perm (SimpleGraph.HalfEdge (fun _ : Fin n ↦ d)))]
    [MeasurableSingletonClass (Equiv.Perm (SimpleGraph.HalfEdge (fun _ : Fin n ↦ d)))]
    (hd : 2 ≤ d) (hn : 1 ≤ n) (hS : Even (d * n))
    (P : Matrix (Fin (k + 1)) (Fin (k + 1)) ℂ) (hP_symm : P.IsSymm)
    (hπ_ne : ∀ a : Fin (k + 1), vertexMarginal P a ≠ 0)
    (s' : Fin k → ℂ) (hL : saddleL P s' ≠ 0)
    (v : Fin (k + 1) → ℕ) (hv_sum : ∑ a, v a = n) (hv_pos : ∀ a, 1 ≤ v a) :
    let x : Fin k → ℝ := fun i ↦ (v i.castSucc : ℝ) / (n : ℝ)
    let w : Fin k → ℂ := ofRealVec x
    let m : ℕ := d * n / 2
    let cube : Set (Fin k → ℝ) := Set.pi Set.univ fun _ : Fin k ↦ Set.Icc (-Real.pi) Real.pi
    let gammaFac : ℂ := Complex.exp (stirlingErr (n : ℂ) - stirlingErr ((d * n : ℕ) : ℂ) +
      ∑ a : Fin (k + 1),
        (stirlingErr (((d * n : ℕ) : ℂ) * simplexLift w a) -
          stirlingErr ((n : ℂ) * simplexLift w a)))
    let fourierFac : ℂ := ((((2 * (m : ℝ)) / (2 * Real.pi)) ^ ((k : ℝ) / 2) : ℝ) : ℂ) *
      ∫ θ in cube, (saddleCharFn (saddleQ P s') θ) ^ m *
        Complex.exp (-Complex.I * ((2 * m : ℕ) : ℂ) * ∑ i : Fin k, w i * (θ i : ℂ))
    let fVal : ℂ := ((d : ℂ) - 1) * ∑ a : Fin (k + 1),
        simplexLift w a * Complex.log (simplexLift w a / vertexMarginal P a) -
      (d : ℂ) * (∑ a : Fin (k + 1), simplexLift w a * zeroExtend s' a) +
      ((d : ℂ) / 2) * Complex.log (saddleL P s')
    fixedDensityWeight n d v (vertexMarginal P) (symmNormInteraction P)
        (symmNormInteraction_symm P) =
      (((2 * Real.pi * (n : ℝ)) ^ ((k : ℝ) / 2) : ℝ) : ℂ)⁻¹ * (gammaFac * fourierFac) *
        Complex.exp ((n : ℂ) * fVal) := by
  intro x w m cube gammaFac fourierFac fVal
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hn_ne_C : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
  have h2m : 2 * m = d * n := by obtain ⟨t, ht⟩ := hS; omega
  have hS_i_sum : ∑ a : Fin (k + 1), d * v a = 2 * m := by rw [← Finset.mul_sum, hv_sum, h2m]
  have hM_eq : symmNormInteraction P =
      fun i j ↦ P i j / (vertexMarginal P i * vertexMarginal P j) :=
    funext fun i ↦ funext fun j ↦ symmNormInteraction_eq_of_isSymm hP_symm i j
  have hfdw_eq : fixedDensityWeight n d v (vertexMarginal P) (symmNormInteraction P)
      (symmNormInteraction_symm P) =
      fixedDensityWeight n d v (vertexMarginal P)
        (fun i j ↦ P i j / (vertexMarginal P i * vertexMarginal P j))
        (fun i j ↦ by simp [hP_symm.apply j i, mul_comm]) := by
    simp only [fixedDensityWeight, pairingEdgeWeight, hM_eq]
  rw [hfdw_eq, polynomial_representation_fixed_density hS v hv_sum (vertexMarginal P) hπ_ne
    (fun i j ↦ P i j) (fun i j ↦ hP_symm.apply j i)]
  have hhom : ((quadraticFormPoly (fun i j ↦ P i j)) ^ m).IsHomogeneous (2 * m) := by
    simpa [mul_comm] using (isHomogeneous_quadraticFormPoly (fun i j ↦ P i j)).pow m
  rw [← coeff_evalLastOne_of_isHomogeneous hhom (fun a ↦ d * v a) hS_i_sum,
    iterated_cauchy_coeff_formula _ _ (fun i ↦ Complex.exp (s' i)) (fun _ ↦ Complex.exp_ne_zero _)]
  have hint_eq : (∫ θ in cube,
      MvPolynomial.eval (fun i : Fin k ↦ Complex.exp (s' i) * Complex.exp (Complex.I * (θ i : ℂ)))
        (evalLastOne ((quadraticFormPoly (fun i j ↦ P i j)) ^ m)) *
      Complex.exp (-Complex.I * ∑ i : Fin k, ((d * v i.castSucc : ℕ) : ℂ) * (θ i : ℂ))) =
      (saddleL P s') ^ m * ∫ θ in cube, (saddleCharFn (saddleQ P s') θ) ^ m *
        Complex.exp (-Complex.I * ((2 * m : ℕ) : ℂ) * ∑ i : Fin k, w i * (θ i : ℂ)) := by
    rw [← MeasureTheory.integral_const_mul]
    refine MeasureTheory.setIntegral_congr_fun
      (isCompact_univ_pi fun _ ↦ isCompact_Icc).measurableSet fun θ _ ↦ ?_
    have heval_pow : MvPolynomial.eval
        (fun i : Fin k ↦ Complex.exp (s' i) * Complex.exp (Complex.I * (θ i : ℂ)))
        (evalLastOne ((quadraticFormPoly (fun i j ↦ P i j)) ^ m)) =
        (saddleL P s') ^ m * (saddleCharFn (saddleQ P s') θ) ^ m := by
      rw [map_pow, map_pow, eval_evalLastOne_quadraticFormPoly P s' hL θ, mul_pow]
    have hlin_θ : ∑ i : Fin k, ((d * v i.castSucc : ℕ) : ℂ) * (θ i : ℂ) =
        ((2 * m : ℕ) : ℂ) * ∑ i : Fin k, w i * (θ i : ℂ) := by
      rw [h2m, Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [w, ofRealVec, x, Complex.ofReal_div, Complex.ofReal_natCast, Nat.cast_mul]
      field_simp [hn_ne_C]
    rw [heval_pow, hlin_θ]; ring
  change ((Nat.factorial n : ℂ) / (Nat.factorial (d * n) : ℂ)) * _ * _ *
      ((∏ i, Complex.exp (s' i) ^ (d * v i.castSucc))⁻¹ * (2 * Real.pi : ℂ) ^ (-(k : ℤ)) *
        ∫ θ in cube, _) = _
  rw [hint_eq, factorial_ratio_eq_stirling hn hd v hv_sum hv_pos]
  have hlift_v : ∀ a : Fin (k + 1), simplexLift w a = (((v a : ℝ) / (n : ℝ) : ℝ) : ℂ) := fun a ↦ by
    refine Fin.lastCases ?_ (fun i ↦ by simp [simplexLift, w, ofRealVec, x]) a
    have hsum_r : ∑ i : Fin k, (v i.castSucc : ℝ) + (v (Fin.last k) : ℝ) = (n : ℝ) := by
      have h1 := congrArg (Nat.cast (R := ℝ)) hv_sum
      rw [Fin.sum_univ_castSucc, Nat.cast_add, Nat.cast_sum] at h1; exact h1
    simp only [simplexLift, Fin.snoc_last, w, ofRealVec, x]
    have hsub : (1 : ℝ) - ∑ i : Fin k, (v i.castSucc : ℝ) / (n : ℝ) =
        (v (Fin.last k) : ℝ) / (n : ℝ) := by
      rw [← Finset.sum_div]; field_simp [hn_pos.ne']; linarith
    rw [← hsub]; push_cast; rfl
  have hexp1 : (∏ a : Fin (k + 1), ((((v a : ℝ) / (n : ℝ) : ℝ) : ℂ)) ^ ((d - 1) * v a)) *
      (∏ a : Fin (k + 1), (vertexMarginal P a) ^ (-(((d * v a : ℕ) : ℤ) - (v a : ℤ)))) =
      Complex.exp ((n : ℂ) * (((d : ℂ) - 1) * ∑ a : Fin (k + 1),
        simplexLift w a * Complex.log (simplexLift w a / vertexMarginal P a))) := by
    rw [Finset.mul_sum, Finset.mul_sum, Complex.exp_sum, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun a _ ↦ ?_
    have hv_ne : (((v a : ℝ) / (n : ℝ) : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (div_ne_zero (Nat.cast_ne_zero.mpr (by have := hv_pos a; omega))
        hn_pos.ne')
    have hdiv_ne : simplexLift w a / vertexMarginal P a ≠ 0 := by
      rw [hlift_v a]; exact div_ne_zero hv_ne (hπ_ne a)
    have harg : (n : ℂ) * (((d : ℂ) - 1) *
        (simplexLift w a * Complex.log (simplexLift w a / vertexMarginal P a))) =
        (((d - 1) * v a : ℕ) : ℂ) * Complex.log (simplexLift w a / vertexMarginal P a) := by
      rw [hlift_v a, Complex.ofReal_div, Complex.ofReal_natCast, Complex.ofReal_natCast,
        Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ d), Nat.cast_one]
      field_simp [hn_ne_C]
    rw [harg, Complex.exp_nat_mul, Complex.exp_log hdiv_ne, hlift_v a, div_pow]
    conv_rhs => rw [div_eq_mul_inv, ← zpow_natCast (vertexMarginal P a), ← _root_.zpow_neg]
    congr 2
    have h1 : 1 ≤ d := by omega
    zify [h1]; ring
  have hexp2 : (∏ i : Fin k, Complex.exp (s' i) ^ (d * v i.castSucc))⁻¹ =
      Complex.exp (-((n : ℂ) * ((d : ℂ) * ∑ a : Fin (k + 1),
        simplexLift w a * zeroExtend s' a))) := by
    rw [Complex.exp_neg, Fin.sum_univ_castSucc]
    simp only [zeroExtend, Fin.snoc_last, mul_zero, add_zero, Fin.snoc_castSucc,
      Finset.mul_sum, Complex.exp_sum]
    congr 1; refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [← Complex.exp_nat_mul]; congr 1
    rw [hlift_v i.castSucc, Complex.ofReal_div, Complex.ofReal_natCast, Complex.ofReal_natCast,
      Nat.cast_mul]
    field_simp [hn_ne_C]
  have hexp3 : (saddleL P s') ^ m =
      Complex.exp ((n : ℂ) * (((d : ℂ) / 2) * Complex.log (saddleL P s'))) := by
    have harg : (n : ℂ) * (((d : ℂ) / 2) * Complex.log (saddleL P s')) =
        (m : ℂ) * Complex.log (saddleL P s') := by
      have hm_c : (2 : ℂ) * (m : ℂ) = (d : ℂ) * (n : ℂ) := by exact_mod_cast h2m
      linear_combination -(1 / 2 : ℂ) * Complex.log (saddleL P s') * hm_c
    rw [harg, Complex.exp_nat_mul, Complex.exp_log hL]
  have hexp_all : Complex.exp ((n : ℂ) * fVal) =
      Complex.exp ((n : ℂ) * (((d : ℂ) - 1) * ∑ a : Fin (k + 1),
        simplexLift w a * Complex.log (simplexLift w a / vertexMarginal P a))) *
      Complex.exp (-((n : ℂ) * ((d : ℂ) * ∑ a : Fin (k + 1),
        simplexLift w a * zeroExtend s' a))) *
      Complex.exp ((n : ℂ) * (((d : ℂ) / 2) * Complex.log (saddleL P s'))) := by
    rw [← Complex.exp_add, ← Complex.exp_add]; congr 1; simp only [fVal]; ring
  have hscalar : (((d : ℝ) ^ ((k : ℝ) / 2) : ℝ) : ℂ) * (2 * Real.pi : ℂ) ^ (-(k : ℤ)) =
      (((2 * Real.pi * (n : ℝ)) ^ ((k : ℝ) / 2) : ℝ) : ℂ)⁻¹ *
        ((((2 * (m : ℝ)) / (2 * Real.pi)) ^ ((k : ℝ) / 2) : ℝ) : ℂ) := by
    rw [_root_.zpow_neg, zpow_natCast, show (2 * Real.pi : ℂ) ^ k = (((2 * Real.pi) ^ k : ℝ) : ℂ) by
        push_cast; rfl, ← Complex.ofReal_inv, ← Complex.ofReal_mul, ← Complex.ofReal_inv,
      ← Complex.ofReal_mul]
    congr 1
    have h2m_r : 2 * (m : ℝ) = (d : ℝ) * (n : ℝ) := by exact_mod_cast h2m
    have hpi : 0 < 2 * Real.pi := by positivity
    rw [h2m_r, Real.mul_rpow hpi.le hn_pos.le, Real.div_rpow (by positivity) hpi.le,
      Real.mul_rpow hd_pos.le hn_pos.le, mul_inv,
      show ((2 * Real.pi) ^ ((k : ℝ) / 2))⁻¹ * ((n : ℝ) ^ ((k : ℝ) / 2))⁻¹ *
        ((d : ℝ) ^ ((k : ℝ) / 2) * (n : ℝ) ^ ((k : ℝ) / 2) / (2 * Real.pi) ^ ((k : ℝ) / 2)) =
        (d : ℝ) ^ ((k : ℝ) / 2) *
          (((n : ℝ) ^ ((k : ℝ) / 2))⁻¹ * (n : ℝ) ^ ((k : ℝ) / 2)) *
          ((2 * Real.pi) ^ ((k : ℝ) / 2) * (2 * Real.pi) ^ ((k : ℝ) / 2))⁻¹ by ring,
      inv_mul_cancel₀ (Real.rpow_pos_of_pos hn_pos _).ne', mul_one,
      ← Real.rpow_add hpi, add_halves, Real.rpow_natCast]
  rw [hexp_all, ← hexp1, ← hexp2, ← hexp3]
  dsimp only [fourierFac]
  change gammaFac * _ * _ * _ * _ = _
  calc _ = gammaFac *
        ((((d : ℝ) ^ ((k : ℝ) / 2) : ℝ) : ℂ) * (2 * Real.pi : ℂ) ^ (-(k : ℤ))) *
        ((∫ θ in cube, (saddleCharFn (saddleQ P s') θ) ^ m *
            Complex.exp (-Complex.I * ((2 * m : ℕ) : ℂ) * ∑ i : Fin k, w i * (θ i : ℂ))) *
          ((∏ a, ((((v a : ℝ) / (n : ℝ) : ℝ) : ℂ)) ^ ((d - 1) * v a)) *
            (∏ a, (vertexMarginal P a) ^ (-(((d * v a : ℕ) : ℤ) - (v a : ℤ)))) *
            (∏ i, Complex.exp (s' i) ^ (d * v i.castSucc))⁻¹ * (saddleL P s') ^ m)) := by ring
    _ = _ := by rw [hscalar]; ring

end CauchyRepresentation

/-! ### 4. Holomorphy and Uniform Convergence of the Prefactor `g_n` -/

section PrefactorHolomorphy

/-- Mean-value bound `‖exp z - 1‖ ≤ exp (max z.re 0) * ‖z‖`. -/
private lemma norm_exp_sub_one_le (z : ℂ) :
    ‖Complex.exp z - 1‖ ≤ Real.exp (max z.re 0) * ‖z‖ := by
  have h := Convex.norm_image_sub_le_of_norm_deriv_le (f := Complex.exp) (s := segment ℝ 0 z)
    (C := Real.exp (max z.re 0)) (fun u _ ↦ Complex.differentiableAt_exp)
    (fun u hu ↦ by
      rcases hu with ⟨a, b, ha, hb, hab, rfl⟩
      rw [Complex.deriv_exp, Complex.norm_exp]
      refine Real.exp_le_exp.mpr ?_
      simp only [Complex.real_smul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        mul_zero, zero_add]
      nlinarith [le_max_left z.re 0, le_max_right z.re 0])
    (convex_segment 0 z) (left_mem_segment ℝ 0 z) (right_mem_segment ℝ 0 z)
  simpa only [Complex.exp_zero, sub_zero] using h

private lemma continuous_zeroExtend_coord {k : ℕ} (a : Fin (k + 1)) :
    Continuous (fun θ : Fin k → ℝ ↦ zeroExtend θ a) :=
  Fin.lastCases (by simpa [zeroExtend] using continuous_const)
    (fun i ↦ by simpa [zeroExtend] using continuous_apply i) a

private lemma continuous_simplexLift_coord {k : ℕ} (a : Fin (k + 1)) :
    Continuous (fun w : Fin k → ℂ ↦ simplexLift w a) :=
  Fin.lastCases
    (by
      have hs : Continuous fun w : Fin k → ℂ ↦ ∑ i : Fin k, w i :=
        continuousOn_univ.mp (continuousOn_sum fun i _ ↦ (continuous_apply i).continuousOn)
      simpa [simplexLift] using continuous_const.fun_sub hs)
    (fun i ↦ by simpa [simplexLift] using continuous_apply i) a

/-- Holomorphy of the Fourier saddle-point integral
`(w, ζ) ↦ ∫_{[-π, π]^k} χ_{Q(w, ζ)}(θ)^m exp(-i (2m) wᵀ θ) dθ` on an open set `W`. -/
private lemma differentiableOn_fourier_integral {k k_par : ℕ} (m : ℕ)
    {W : Set ((Fin k → ℂ) × (Fin k_par → ℂ))} (hW : IsOpen W)
    {Q : (Fin k → ℂ) × (Fin k_par → ℂ) → Matrix (Fin (k + 1)) (Fin (k + 1)) ℂ}
    (hQ_an : ∀ a b, AnalyticOnNhd ℂ (fun q ↦ Q q a b) W) :
    let cube : Set (Fin k → ℝ) := Set.pi Set.univ fun _ : Fin k ↦ Set.Icc (-Real.pi) Real.pi
    DifferentiableOn ℂ
      (fun q : (Fin k → ℂ) × (Fin k_par → ℂ) ↦
        ∫ θ in cube, (saddleCharFn (Q q) θ) ^ m *
          Complex.exp (-Complex.I * ((2 * m : ℕ) : ℂ) * ∑ i : Fin k, q.1 i * (θ i : ℂ)))
      W := by
  intro cube
  let E := (Fin k → ℂ) × (Fin k_par → ℂ)
  let phase : Fin (k + 1) → Fin (k + 1) → (Fin k → ℝ) → ℂ := fun a b θ ↦
    Complex.exp (Complex.I * ((zeroExtend θ a + zeroExtend θ b : ℝ) : ℂ))
  have hphase_cont : ∀ a b, Continuous (phase a b) := fun a b ↦
    Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp
      ((continuous_zeroExtend_coord a).fun_add (continuous_zeroExtend_coord b))))
  let Em : E → (Fin k → ℝ) → ℂ := fun q θ ↦
    Complex.exp (-Complex.I * ((2 * m : ℕ) : ℂ) * ∑ i : Fin k, q.1 i * (θ i : ℂ))
  let L_lin : (Fin k → ℝ) → (E →L[ℂ] ℂ) := fun θ ↦
    (-Complex.I * ((2 * m : ℕ) : ℂ)) •
      ∑ i : Fin k, ((θ i : ℂ)) • ((ContinuousLinearMap.proj i).comp (ContinuousLinearMap.fst ℂ _ _))
  let χ' : E → (Fin k → ℝ) → (E →L[ℂ] ℂ) := fun q θ ↦
    ∑ a : Fin (k + 1), ∑ b : Fin (k + 1), phase a b θ • fderiv ℂ (fun p ↦ Q p a b) q
  let F : E → (Fin k → ℝ) → ℂ := fun q θ ↦ (saddleCharFn (Q q) θ) ^ m * Em q θ
  let F' : E → (Fin k → ℝ) → (E →L[ℂ] ℂ) := fun q θ ↦
    ((m : ℂ) * (saddleCharFn (Q q) θ) ^ (m - 1) * Em q θ) • χ' q θ +
      ((saddleCharFn (Q q) θ) ^ m * Em q θ) • L_lin θ
  have hfst : Set.MapsTo (fun p : E × (Fin k → ℝ) ↦ p.1) (W ×ˢ Set.univ) W := fun _ hp ↦ hp.1
  have hχ_cont : ContinuousOn (fun p : E × (Fin k → ℝ) ↦ saddleCharFn (Q p.1) p.2)
      (W ×ˢ Set.univ) :=
    continuousOn_sum fun a _ ↦ continuousOn_sum fun b _ ↦
      ((hQ_an a b).continuousOn.comp continuousOn_fst hfst).mul
        ((hphase_cont a b).comp_continuousOn continuousOn_snd)
  have hEm_cont : ContinuousOn (Function.uncurry Em) (W ×ˢ Set.univ) := by
    have hsum : ContinuousOn (fun p : E × (Fin k → ℝ) ↦ ∑ i : Fin k, p.1.1 i * (p.2 i : ℂ))
        (W ×ˢ Set.univ) :=
      continuousOn_sum fun i _ ↦
        (((continuous_apply i).comp (continuous_fst.comp continuous_fst)).continuousOn).mul
          ((Complex.continuous_ofReal.comp ((continuous_apply i).comp continuous_snd)).continuousOn)
    exact Complex.continuous_exp.comp_continuousOn (continuousOn_const.mul hsum)
  have hχ'_cont : ContinuousOn (Function.uncurry χ') (W ×ˢ Set.univ) :=
    continuousOn_sum fun a _ ↦ continuousOn_sum fun b _ ↦ by
      have hfd : ContinuousOn (fderiv ℂ fun p : E ↦ Q p a b) W :=
        fun q hq ↦ (hQ_an a b q hq).fderiv.continuousAt.continuousWithinAt
      exact ((hphase_cont a b).comp_continuousOn continuousOn_snd).smul
        (hfd.comp continuousOn_fst hfst)
  have hL_cont : Continuous L_lin := by
    have hterm : ∀ i : Fin k, Continuous (fun θ : Fin k → ℝ ↦
        ((θ i : ℂ)) • ((ContinuousLinearMap.proj i).comp
          (ContinuousLinearMap.fst ℂ (Fin k → ℂ) (Fin k_par → ℂ)))) := fun i ↦ by fun_prop
    exact (continuousOn_univ.mp
      (continuousOn_sum fun i _ ↦ (hterm i).continuousOn)).const_smul
      (-Complex.I * ((2 * m : ℕ) : ℂ))
  refine differentiableOn_cube_integral hW (F := F) (F' := F')
    ((hχ_cont.pow m).mul hEm_cont) ?_ ?_
  · exact ((((continuousOn_const.mul (hχ_cont.pow (m - 1))).mul hEm_cont).smul hχ'_cont).fun_add
      (((hχ_cont.pow m).mul hEm_cont).smul (hL_cont.comp_continuousOn continuousOn_snd)))
  · intro q hq θ
    have hχ_d : HasFDerivAt (fun p : E ↦ saddleCharFn (Q p) θ) (χ' q θ) q :=
      HasFDerivAt.fun_sum (u := Finset.univ) fun a _ ↦
        HasFDerivAt.fun_sum (u := Finset.univ) fun b _ ↦ by
          simpa [phase, Complex.ofReal_add, mul_comm] using
            ((hQ_an a b q hq).differentiableAt.hasFDerivAt.mul_const (phase a b θ))
    have hpow_d : HasFDerivAt (fun p : E ↦ (saddleCharFn (Q p) θ) ^ m)
        (((m : ℂ) * (saddleCharFn (Q q) θ) ^ (m - 1)) • χ' q θ) q := by
      simpa [smul_eq_mul, mul_comm] using hχ_d.pow m
    have hEm_d : HasFDerivAt (fun p : E ↦ Em p θ) (Em q θ • L_lin θ) q := by
      let proj1 : Fin k → (E →L[ℂ] ℂ) := fun i ↦
        (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin k ↦ ℂ) i).comp
          (ContinuousLinearMap.fst ℂ (Fin k → ℂ) (Fin k_par → ℂ))
      have hs : HasFDerivAt (fun p : E ↦ ∑ i : Fin k, p.1 i * (θ i : ℂ))
          (∑ i : Fin k, ((θ i : ℂ)) • proj1 i) q :=
        HasFDerivAt.fun_sum fun i _ ↦ by
          have h1 : HasFDerivAt (fun p : E ↦ p.1 i) (proj1 i) q := (proj1 i).hasFDerivAt
          exact (h1.mul_const (θ i : ℂ)).congr_fderiv
            (ContinuousLinearMap.ext fun v ↦ by simp)
      have hsc : HasFDerivAt (fun p : E ↦ -Complex.I * ((2 * m : ℕ) : ℂ) *
          ∑ i : Fin k, p.1 i * (θ i : ℂ)) (L_lin θ) q := by
        simpa [L_lin, proj1, smul_eq_mul] using hs.const_mul (-Complex.I * ((2 * m : ℕ) : ℂ))
      exact hsc.cexp
    exact (hpow_d.mul hEm_d).congr_fderiv
      (ContinuousLinearMap.ext fun v ↦ by simp [F', smul_eq_mul]; ring)

/-- Uniform convergence of the Gamma–Stirling ratio factor to `1` on a set `D₁` where every
coordinate of `simplexLift w` has real part at least `r_min > 0`. -/
private lemma tendstoUniformlyOn_gammaFactor {k d : ℕ} (hd : 2 ≤ d)
    {D₁ : Set (Fin k → ℂ)} {r_min : ℝ} (hr : 0 < r_min)
    (hD₁_re : ∀ w ∈ D₁, ∀ a : Fin (k + 1), r_min ≤ (simplexLift w a).re) :
    TendstoUniformlyOn
      (fun (n : ℕ) (w : Fin k → ℂ) ↦
        Complex.exp (stirlingErr (n : ℂ) - stirlingErr ((d * n : ℕ) : ℂ) +
          ∑ a : Fin (k + 1),
            (stirlingErr (((d * n : ℕ) : ℂ) * simplexLift w a) -
              stirlingErr ((n : ℂ) * simplexLift w a))))
      (fun _ ↦ (1 : ℂ)) atTop D₁ := by
  let C : ℝ := 4 + 4 * ((k : ℝ) + 1) / r_min
  have hC_pos : 0 < C := by positivity
  have harg_bd : ∀ n : ℕ, 1 ≤ n → ∀ w ∈ D₁,
      ‖stirlingErr (n : ℂ) - stirlingErr ((d * n : ℕ) : ℂ) +
        ∑ a : Fin (k + 1), (stirlingErr (((d * n : ℕ) : ℂ) * simplexLift w a) -
          stirlingErr ((n : ℂ) * simplexLift w a))‖ ≤ C / (n : ℝ) := fun n hn w hw ↦ by
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
    have hdn_le : (n : ℝ) ≤ ((d * n : ℕ) : ℝ) := by
      rw [Nat.cast_mul]; nlinarith [show (2 : ℝ) ≤ d by exact_mod_cast hd]
    have h1 : ‖stirlingErr (n : ℂ)‖ ≤ 2 / (n : ℝ) := by
      simpa using norm_stirlingErr_le (w := (n : ℂ)) (by simpa using hn_pos)
    have h2' : ‖stirlingErr ((d * n : ℕ) : ℂ)‖ ≤ 2 / ((d * n : ℕ) : ℝ) := by
      simpa [Complex.natCast_re] using norm_stirlingErr_le (w := ((d * n : ℕ) : ℂ))
        (by rw [Complex.natCast_re, Nat.cast_mul]; positivity)
    have h2 : ‖stirlingErr ((d * n : ℕ) : ℂ)‖ ≤ 2 / (n : ℝ) :=
      h2'.trans (div_le_div_of_nonneg_left zero_le_two hn_pos hdn_le)
    have h3 : ∀ a : Fin (k + 1), ‖stirlingErr (((d * n : ℕ) : ℂ) * simplexLift w a) -
        stirlingErr ((n : ℂ) * simplexLift w a)‖ ≤ 4 / (r_min * (n : ℝ)) := fun a ↦ by
      have hra : r_min ≤ (simplexLift w a).re := hD₁_re w hw a
      have hre1 : (n : ℝ) * r_min ≤ ((n : ℂ) * simplexLift w a).re := by
        simp only [Complex.mul_re, Complex.natCast_re, Complex.natCast_im, zero_mul, sub_zero]
        exact mul_le_mul_of_nonneg_left hra hn_pos.le
      have hre2 : (n : ℝ) * r_min ≤ (((d * n : ℕ) : ℂ) * simplexLift w a).re := by
        simp only [Complex.mul_re, Complex.natCast_re, Complex.natCast_im, zero_mul, sub_zero]
        exact (mul_le_mul_of_nonneg_left hra hn_pos.le).trans
          (mul_le_mul_of_nonneg_right hdn_le (hr.le.trans hra))
      have ha1 := (norm_stirlingErr_le (lt_of_lt_of_le (by positivity) hre1)).trans
        (div_le_div_of_nonneg_left zero_le_two (by positivity) hre1)
      have ha2 := (norm_stirlingErr_le (lt_of_lt_of_le (by positivity) hre2)).trans
        (div_le_div_of_nonneg_left zero_le_two (by positivity) hre2)
      calc ‖_‖ ≤ 2 / ((n : ℝ) * r_min) + 2 / ((n : ℝ) * r_min) :=
            (norm_sub_le _ _).trans (add_le_add ha2 ha1)
        _ = 4 / (r_min * (n : ℝ)) := by ring
    calc ‖_‖ ≤ 2 / (n : ℝ) + 2 / (n : ℝ) + ∑ _a : Fin (k + 1), 4 / (r_min * (n : ℝ)) :=
          ((norm_add_le _ _).trans (add_le_add (norm_sub_le _ _) (norm_sum_le _ _))).trans
            (add_le_add (add_le_add h1 h2) (Finset.sum_le_sum fun a _ ↦ h3 a))
      _ = C / (n : ℝ) := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, C]
          push_cast; field_simp [hn_pos.ne', hr.ne']; ring
  rw [Metric.tendstoUniformlyOn_iff]; intro ε hε
  have hlim : Tendsto (fun n : ℕ ↦ Real.exp (C / (n : ℝ)) * (C / (n : ℝ))) atTop (𝓝 0) := by
    have h0 : Tendsto (fun n : ℕ ↦ C / (n : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    simpa [Real.exp_zero, mul_zero] using (Real.continuous_exp.tendsto 0 |>.comp h0).mul h0
  filter_upwards [Filter.eventually_ge_atTop 1,
    hlim.eventually (Metric.ball_mem_nhds 0 hε)] with n hn hlt w hw
  rw [dist_comm, dist_eq_norm]
  set z : ℂ := stirlingErr (n : ℂ) - stirlingErr ((d * n : ℕ) : ℂ) +
    ∑ a : Fin (k + 1), (stirlingErr (((d * n : ℕ) : ℂ) * simplexLift w a) -
      stirlingErr ((n : ℂ) * simplexLift w a))
  have hz_le : ‖z‖ ≤ C / (n : ℝ) := harg_bd n hn w hw
  rw [dist_zero_right, Real.norm_of_nonneg (by positivity)] at hlt
  exact ((norm_exp_sub_one_le z).trans (mul_le_mul (Real.exp_le_exp.mpr
    (max_le ((Complex.re_le_norm z).trans hz_le) (by positivity))) hz_le (norm_nonneg _)
    (Real.exp_pos _).le)).trans_lt hlt

end PrefactorHolomorphy

/-! ### 5. Lemma D.3 (`lem:local-moments`) -/

section LocalMomentsAsymp

/-- Analyticity of every entry `(w, ζ) ↦ saddleQ (P ζ) (s' w ζ) a b` on `D ×ˢ U`. -/
private lemma analyticOnNhd_saddleQ {k k_par : ℕ}
    {U₀ : Set (Fin k_par → ℂ)} {D : Set (Fin k → ℂ)} {U : Set (Fin k_par → ℂ)}
    (hU_sub : U ⊆ U₀)
    {P : (Fin k_par → ℂ) → Matrix (Fin (k + 1)) (Fin (k + 1)) ℂ}
    (hP_an : ∀ a b, AnalyticOnNhd ℂ (fun ζ ↦ P ζ a b) U₀)
    {s' : (Fin k → ℂ) → (Fin k_par → ℂ) → Fin k → ℂ}
    (hs'_an : AnalyticOnNhd ℂ (Function.uncurry s') (D ×ˢ U))
    (hL_ne : ∀ w ∈ D, ∀ ζ ∈ U, saddleL (P ζ) (s' w ζ) ≠ 0) (a b : Fin (k + 1)) :
    AnalyticOnNhd ℂ (fun q : (Fin k → ℂ) × (Fin k_par → ℂ) ↦
      saddleQ (P q.2) (s' q.1 q.2) a b) (D ×ˢ U) := by
  have hze : ∀ c : Fin (k + 1), AnalyticOnNhd ℂ
      (fun q : (Fin k → ℂ) × (Fin k_par → ℂ) ↦ zeroExtend (s' q.1 q.2) c) (D ×ˢ U) := fun c ↦
    Fin.lastCases (fun _ _ ↦ by simpa [zeroExtend] using analyticAt_const)
      (fun i q hq ↦ by
        simpa [zeroExtend, Function.uncurry] using (analyticAt_pi_iff.mp (hs'_an q hq)) i) c
  have hP_comp : ∀ c e, AnalyticOnNhd ℂ
      (fun q : (Fin k → ℂ) × (Fin k_par → ℂ) ↦ P q.2 c e) (D ×ˢ U) := fun c e q hq ↦
    (hP_an c e q.2 (hU_sub hq.2)).comp analyticAt_snd
  have hL_an : AnalyticOnNhd ℂ
      (fun q : (Fin k → ℂ) × (Fin k_par → ℂ) ↦ saddleL (P q.2) (s' q.1 q.2)) (D ×ˢ U) :=
    fun q hq ↦ Finset.analyticAt_fun_sum Finset.univ fun c _ ↦
      Finset.analyticAt_fun_sum Finset.univ fun e _ ↦
        (hP_comp c e q hq).mul (analyticAt_cexp.comp ((hze c q hq).add (hze e q hq)))
  intro q hq
  exact ((hP_comp a b q hq).mul (analyticAt_cexp.comp ((hze a q hq).add (hze b q hq)))).div
    (hL_an q hq) (hL_ne q.1 hq.1 q.2 hq.2)

/-- Uniform convergence of `a_n * b_n → b` when `a_n → 1`, `b_n → b`, and `b` is bounded. -/
private lemma tendstoUniformlyOn_mul_one {α : Type*} {S : Set α}
    {a b : ℕ → α → ℂ} {blim : α → ℂ}
    (ha : TendstoUniformlyOn a (fun _ ↦ (1 : ℂ)) atTop S)
    (hb : TendstoUniformlyOn b blim atTop S)
    {M : ℝ} (hM : 0 ≤ M) (hbd : ∀ x ∈ S, ‖blim x‖ ≤ M) :
    TendstoUniformlyOn (fun n x ↦ a n x * b n x) blim atTop S := by
  rw [Metric.tendstoUniformlyOn_iff] at ha hb ⊢; intro ε hε
  set δ : ℝ := min 1 (ε / (2 * (M + 1))); have hδ : 0 < δ := lt_min one_pos (by positivity)
  filter_upwards [ha δ hδ, hb δ hδ] with n hna hnb x hx
  rw [dist_comm, dist_eq_norm,
    show a n x * b n x - blim x = a n x * (b n x - blim x) + (a n x - 1) * blim x by ring]
  have ha_lt : ‖a n x - 1‖ < δ := by simpa [dist_comm, dist_eq_norm] using hna x hx
  have hb_lt : ‖b n x - blim x‖ < δ := by simpa [dist_comm, dist_eq_norm] using hnb x hx
  have ha_le : ‖a n x‖ ≤ 2 := by
    have h1 : ‖a n x‖ ≤ ‖a n x - 1‖ + ‖(1 : ℂ)‖ := by simpa using norm_add_le (a n x - 1) 1
    simp only [norm_one] at h1; linarith [min_le_left 1 (ε / (2 * (M + 1)))]
  have hδ_eps : δ * (2 + M) ≤ ε := by
    have h2 : δ * (2 * (M + 1)) ≤ ε := (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
    nlinarith [hδ]
  have ht1 : ‖a n x * (b n x - blim x)‖ < 2 * δ := by
    rw [norm_mul]
    exact (mul_le_mul_of_nonneg_right ha_le (norm_nonneg _)).trans_lt
      (mul_lt_mul_of_pos_left hb_lt zero_lt_two)
  have ht2 : ‖(a n x - 1) * blim x‖ ≤ δ * M := by
    rw [norm_mul]; exact mul_le_mul ha_lt.le (hbd x hx) (norm_nonneg _) hδ.le
  exact ((norm_add_le _ _).trans_lt (add_lt_add_of_lt_of_le ht1 ht2)).trans_le (by linarith)

/-- Real-to-complex compatibility of the constrained saddle Hessian `Jᵀ H J`. -/
private lemma saddleHessian_map_ofReal {k d : ℕ} (hd : 2 ≤ d)
    {π₀ : Fin (k + 1) → ℝ} {P₀ : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ}
    (hspec : LocalSpectrumCond d π₀ P₀) :
    (simplexJacobian k ℂ)ᵀ *
        saddleHessianMat d (ofRealVec π₀) (P₀.map ((↑) : ℝ → ℂ)) * simplexJacobian k ℂ =
      ((simplexJacobian k ℝ)ᵀ * saddleHessianMat d π₀ P₀ * simplexJacobian k ℝ).map
        ((↑) : ℝ → ℂ) := by
  let φ : ℝ →+* ℂ := algebraMap ℝ ℂ
  have hmap_inv : ∀ {A : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ}, IsUnit A.det →
      (A.map φ)⁻¹ = A⁻¹.map φ := fun {A} hA ↦
    Matrix.inv_eq_right_inv (by
      rw [← Matrix.map_mul, Matrix.mul_nonsing_inv _ hA,
        Matrix.map_one φ (map_zero φ) (map_one φ)])
  have hAP_inv : (Matrix.diagonal (ofRealVec π₀) + P₀.map ((↑) : ℝ → ℂ))⁻¹ =
      ((Matrix.diagonal π₀ + P₀)⁻¹).map φ := by
    rw [show Matrix.diagonal (ofRealVec π₀) + P₀.map ((↑) : ℝ → ℂ) =
        (Matrix.diagonal π₀ + P₀).map φ by
      ext i j; by_cases hij : i = j <;> simp [ofRealVec, φ, hij]]
    exact hmap_inv (isUnit_iff_ne_zero.mpr (diag_add_P_posDef hd hspec).det_pos.ne')
  have hA_inv : (Matrix.diagonal (ofRealVec π₀))⁻¹ = ((Matrix.diagonal π₀)⁻¹).map φ := by
    rw [show Matrix.diagonal (ofRealVec π₀) = (Matrix.diagonal π₀).map φ by
      ext i j; by_cases hij : i = j <;> simp [ofRealVec, φ, hij]]
    exact hmap_inv (isUnit_iff_ne_zero.mpr (by
      rw [Matrix.det_diagonal]; exact Finset.prod_ne_zero_iff.mpr fun a _ ↦ (hspec.1 a).ne'))
  have hJ : simplexJacobian k ℂ = (simplexJacobian k ℝ).map φ := by
    ext i j; refine Fin.lastCases ?_ (fun r ↦ ?_) i
    · simp [simplexJacobian, tangentLift, φ]
    · by_cases hrj : r = j <;> simp [simplexJacobian, tangentLift, Pi.single_apply, φ, hrj]
  have hH : saddleHessianMat d (ofRealVec π₀) (P₀.map ((↑) : ℝ → ℂ)) =
      (saddleHessianMat d π₀ P₀).map φ := by
    simp only [saddleHessianMat, hAP_inv, hA_inv]
    ext i j; simp [Matrix.smul_apply, Matrix.sub_apply, φ]
  rw [hJ, hH, ← Matrix.transpose_map, ← Matrix.map_mul, ← Matrix.map_mul]
  ext i j; simp [φ]

/-- At zero multiplier `s' = 0` and unit total mass `∑ P = 1`, `saddleQ P 0 = P`. -/
private lemma saddleQ_zero {k : ℕ} {P : Matrix (Fin (k + 1)) (Fin (k + 1)) ℂ}
    (hsum : ∑ a : Fin (k + 1), ∑ b : Fin (k + 1), P a b = 1) :
    saddleQ P 0 = P := by
  have hze0 : ∀ a : Fin (k + 1), zeroExtend (0 : Fin k → ℂ) a = 0 := fun a ↦
    Fin.lastCases (by simp [zeroExtend]) (fun i ↦ by simp [zeroExtend]) a
  have hL0 : saddleL P 0 = 1 := by simp [saddleL, hze0, hsum]
  ext a b; simp [saddleQ, hze0, hL0]

/-- Holomorphy of `q ↦ det (leadingMinor (saddleVMat (simplexLift q.1) (Q q)))`. -/
private lemma differentiableOn_det_leadingMinor {k k_par : ℕ}
    {W : Set ((Fin k → ℂ) × (Fin k_par → ℂ))}
    {Q : (Fin k → ℂ) × (Fin k_par → ℂ) → Matrix (Fin (k + 1)) (Fin (k + 1)) ℂ}
    (hQ : ∀ a b, DifferentiableOn ℂ (fun q ↦ Q q a b) W) :
    DifferentiableOn ℂ (fun q ↦ (leadingMinor (saddleVMat (simplexLift q.1) (Q q))).det) W := by
  have hcoord : ∀ r : Fin k, DifferentiableOn ℂ
      (fun q : (Fin k → ℂ) × (Fin k_par → ℂ) ↦ q.1 r) W := fun r ↦
    ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin k ↦ ℂ) r).comp
      (ContinuousLinearMap.fst ℂ (Fin k → ℂ) (Fin k_par → ℂ))).differentiableOn
  have hV : ∀ i j : Fin k, DifferentiableOn ℂ
      (fun q ↦ leadingMinor (saddleVMat (simplexLift q.1) (Q q)) i j) W := fun i j ↦ by
    have hEq : (fun q ↦ leadingMinor (saddleVMat (simplexLift q.1) (Q q)) i j) = fun q ↦
        (if i = j then q.1 i else 0) + Q q i.castSucc j.castSucc - 2 * q.1 i * q.1 j := by
      funext q; simp only [leadingMinor, saddleVMat, Matrix.submatrix_apply, Matrix.sub_apply,
        Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.vecMulVec_apply,
        Matrix.diagonal_apply, Fin.castSucc_inj, simplexLift, Fin.snoc_castSucc]; ring
    rw [hEq]
    by_cases hij : i = j
    · subst hij
      simpa only [↓reduceIte] using ((hcoord i).fun_add (hQ _ _)).fun_sub
        (((differentiableOn_const 2).fun_mul (hcoord i)).fun_mul (hcoord i))
    · simpa only [hij, ↓reduceIte, zero_add] using (hQ _ _).fun_sub
        (((differentiableOn_const 2).fun_mul (hcoord i)).fun_mul (hcoord j))
  have hprod : ∀ (s : Finset (Fin k)) (g : Fin k → (Fin k → ℂ) × (Fin k_par → ℂ) → ℂ),
      (∀ i ∈ s, DifferentiableOn ℂ (g i) W) → DifferentiableOn ℂ (fun q ↦ ∏ i ∈ s, g i q) W := by
    intro s; induction s using Finset.induction_on with
    | empty => intro _ _; simp
    | insert a t ha ih =>
      intro g hg
      rw [show (fun q ↦ ∏ i ∈ insert a t, g i q) = fun q ↦ g a q * ∏ i ∈ t, g i q from
        funext fun q ↦ Finset.prod_insert ha]
      exact (hg a (Finset.mem_insert_self a t)).fun_mul
        (ih g fun i hi ↦ hg i (Finset.mem_insert_of_mem hi))
  rw [show (fun q ↦ (leadingMinor (saddleVMat (simplexLift q.1) (Q q))).det) = fun q ↦
      ∑ σ : Equiv.Perm (Fin k), (Equiv.Perm.sign σ : ℂ) *
        ∏ i : Fin k, leadingMinor (saddleVMat (simplexLift q.1) (Q q)) (σ i) i from
      funext fun q ↦ by simp [Matrix.det_apply, Units.smul_def, zsmul_eq_mul]]
  exact DifferentiableOn.fun_sum fun σ _ ↦
    (differentiableOn_const _).fun_mul (hprod Finset.univ _ fun i _ ↦ hV (σ i) i)

/-- Holomorphy of the Stirling-ratio factor in `(w, ζ)` on `D₁ ×ˢ U₁`. -/
private lemma differentiableOn_gammaFac {k k_par d n : ℕ} (hd : 2 ≤ d) (hn : 1 ≤ n)
    {D₁ : Set (Fin k → ℂ)} {U₁ : Set (Fin k_par → ℂ)} {r_min : ℝ} (hr : 0 < r_min)
    (hD₁_re : ∀ w ∈ D₁, ∀ a : Fin (k + 1), r_min ≤ (simplexLift w a).re) :
    DifferentiableOn ℂ (fun q : (Fin k → ℂ) × (Fin k_par → ℂ) ↦
      Complex.exp (stirlingErr (n : ℂ) - stirlingErr ((d * n : ℕ) : ℂ) +
        ∑ a : Fin (k + 1), (stirlingErr (((d * n : ℕ) : ℂ) * simplexLift q.1 a) -
          stirlingErr ((n : ℂ) * simplexLift q.1 a)))) (D₁ ×ˢ U₁) := fun q hq ↦ by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hcoord : ∀ i : Fin k, DifferentiableAt ℂ
      (fun p : (Fin k → ℂ) × (Fin k_par → ℂ) ↦ p.1 i) q := fun i ↦
    ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin k ↦ ℂ) i).comp
      (ContinuousLinearMap.fst ℂ (Fin k → ℂ) (Fin k_par → ℂ))).differentiableAt
  have hlift : ∀ a : Fin (k + 1),
      DifferentiableAt ℂ (fun p : (Fin k → ℂ) × (Fin k_par → ℂ) ↦ simplexLift p.1 a) q := fun a ↦
    Fin.lastCases
      (by
        have hs : DifferentiableAt ℂ (fun p : (Fin k → ℂ) × (Fin k_par → ℂ) ↦ ∑ i : Fin k, p.1 i)
            q := DifferentiableAt.fun_sum fun i _ ↦ hcoord i
        simpa [simplexLift] using (differentiableAt_const (1 : ℂ)).sub hs)
      (fun i ↦ by simpa [simplexLift] using hcoord i) a
  have hsum : DifferentiableAt ℂ (fun p : (Fin k → ℂ) × (Fin k_par → ℂ) ↦
      ∑ a : Fin (k + 1), (stirlingErr (((d * n : ℕ) : ℂ) * simplexLift p.1 a) -
        stirlingErr ((n : ℂ) * simplexLift p.1 a))) q :=
    DifferentiableAt.fun_sum fun a _ ↦ by
      have hra : 0 < (simplexLift q.1 a).re := hr.trans_le (hD₁_re q.1 hq.1 a)
      have hre1 : 0 < ((n : ℂ) * simplexLift q.1 a).re := by
        simp only [Complex.mul_re, Complex.natCast_re, Complex.natCast_im, zero_mul, sub_zero]
        exact mul_pos hn_pos hra
      have hre2 : 0 < (((d * n : ℕ) : ℂ) * simplexLift q.1 a).re := by
        simp only [Complex.mul_re, Complex.natCast_re, Complex.natCast_im, zero_mul, sub_zero]
        exact mul_pos (Nat.cast_pos.mpr (Nat.mul_pos (by omega) hn)) hra
      exact ((differentiableAt_stirlingErr hre2).comp q
        ((differentiableAt_const _).mul (hlift a))).sub
        ((differentiableAt_stirlingErr hre1).comp q ((differentiableAt_const _).mul (hlift a)))
  exact (((differentiableAt_const _).add hsum).cexp).differentiableWithinAt

/-- **Lemma D.3 (`lem:local-moments`, Local moment asymptotics)**:
Under `LocalSpectrumCond d π₀ P₀` with `0 ≤ P₀`, for every sufficiently small open density box
`B = openBox a b` containing `x₀ = headCoords π₀`, there exist an open complex neighborhood `U_B`
of `t₀`, a holomorphic branch `sqrtDetV` of `√(det V'(ρ, ζ))`, and a holomorphic branch `sqrtDetR`
of `√(det (I - (d - 1) R_ζ))` (both positive at the real base point) such that along even `d * n`:
1. (**Eq. `eq:asym-W-rho`**) `((2π n)^{k/2}) exp(-n f(x, ζ)) W_n(v, ζ) → (sqrtDetV(x, ζ))⁻¹`
   uniformly over integer density points `v ∈ boxVertexCounts a b n` and locally uniformly in
   `ζ ∈ U_B`;
2. (**Eq. `eq:asym-W-sum`**) `∑_{v ∈ boxVertexCounts a b n} W_n(v, ζ) → (sqrtDetR ζ)⁻¹` locally
   uniformly for `ζ ∈ U_B`. -/
theorem lem_local_moments {k k_par d : ℕ} (hd : 2 ≤ d)
    [∀ n, MeasurableSpace (Equiv.Perm (SimpleGraph.HalfEdge (fun _ : Fin n ↦ d)))]
    [∀ n, MeasurableSingletonClass (Equiv.Perm (SimpleGraph.HalfEdge (fun _ : Fin n ↦ d)))]
    {U₀ : Set (Fin k_par → ℂ)} (hU₀ : IsOpen U₀)
    {t₀ : Fin k_par → ℝ} (ht₀ : ofRealVec t₀ ∈ U₀)
    {P : (Fin k_par → ℂ) → Matrix (Fin (k + 1)) (Fin (k + 1)) ℂ}
    (hP_an : ∀ a b, AnalyticOnNhd ℂ (fun ζ ↦ P ζ a b) U₀)
    (hP_symm : ∀ ζ ∈ U₀, (P ζ).IsSymm)
    (hP_sum : ∀ ζ ∈ U₀, ∑ a : Fin (k + 1), ∑ b : Fin (k + 1), P ζ a b = 1)
    (hP_t₀_real : ∀ a b, (P (ofRealVec t₀) a b).im = 0)
    (hP_t₀_nn : ∀ a b, 0 ≤ (P (ofRealVec t₀) a b).re)
    (hspec : LocalSpectrumCond d
      (fun a ↦ (vertexMarginal (P (ofRealVec t₀)) a).re)
      (Matrix.of fun a b ↦ (P (ofRealVec t₀) a b).re)) :
    let π₀ : Fin (k + 1) → ℝ := fun a ↦ (vertexMarginal (P (ofRealVec t₀)) a).re
    let P₀ : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ :=
      Matrix.of fun a b ↦ (P (ofRealVec t₀) a b).re
    let x₀ : Fin k → ℝ := headCoords π₀
    ∃ (δ₀ : ℝ) (D₁ : Set (Fin k → ℂ)) (U₁ : Set (Fin k_par → ℂ))
      (s' : (Fin k → ℂ) → (Fin k_par → ℂ) → Fin k → ℂ)
      (sqrtDetV : (Fin k → ℂ) → (Fin k_par → ℂ) → ℂ),
      0 < δ₀ ∧ IsOpen D₁ ∧ ofRealVec x₀ ∈ D₁ ∧ IsOpen U₁ ∧ ofRealVec t₀ ∈ U₁ ∧ U₁ ⊆ U₀ ∧
      (∀ x ∈ Metric.ball x₀ δ₀, ofRealVec x ∈ D₁) ∧
      (∀ ζ ∈ U₁, ∀ a : Fin (k + 1), vertexMarginal (P ζ) a ≠ 0) ∧
      DifferentiableOn ℂ (Function.uncurry (saddleRateFn d P s')) (D₁ ×ˢ U₁) ∧
      DifferentiableOn ℂ (Function.uncurry sqrtDetV) (D₁ ×ˢ U₁) ∧
      (∀ w ∈ D₁, ∀ ζ ∈ U₁, sqrtDetV w ζ ≠ 0 ∧
        sqrtDetV w ζ ^ 2 =
          (leadingMinor (saddleVMat (simplexLift w) (saddleQ (P ζ) (s' w ζ)))).det) ∧
      sqrtDetV (ofRealVec x₀) (ofRealVec t₀) =
        (Real.sqrt (leadingMinor (saddleVMat π₀ P₀)).det : ℂ) ∧
      ∀ a b : Fin k → ℝ, x₀ ∈ openBox a b → openBox a b ⊆ Metric.ball x₀ δ₀ →
        ∃ (U_B : Set (Fin k_par → ℂ)) (sqrtDetR : (Fin k_par → ℂ) → ℂ),
          IsOpen U_B ∧ ofRealVec t₀ ∈ U_B ∧ U_B ⊆ U₁ ∧
          DifferentiableOn ℂ sqrtDetR U_B ∧
          (∀ ζ ∈ U_B, sqrtDetR ζ ≠ 0) ∧
          (∀ ζ ∈ U_B, sqrtDetR ζ ^ 2 =
            (1 - ((d : ℂ) - 1) • centeredKernel (vertexMarginal (P ζ)) (P ζ)).det) ∧
          sqrtDetR (ofRealVec t₀) =
            (Real.sqrt (1 - ((d : ℝ) - 1) • centeredKernel π₀ P₀).det : ℂ) ∧
          (∀ K ⊆ U_B, IsCompact K → ∀ ε > 0,
            ∀ᶠ n : ℕ in atTop ⊓ Filter.principal {n | Even (d * n)},
              ∀ ζ ∈ K, ∀ v ∈ boxVertexCounts a b n,
                let x : Fin k → ℝ := fun i ↦ (v i.castSucc : ℝ) / (n : ℝ)
                ‖(((2 * Real.pi * (n : ℝ)) ^ ((k : ℝ) / 2) : ℝ) : ℂ) *
                    Complex.exp (-(n : ℂ) * saddleRateFn d P s' (ofRealVec x) ζ) *
                    fixedDensityWeight n d v (vertexMarginal (P ζ))
                      (symmNormInteraction (P ζ)) (symmNormInteraction_symm (P ζ)) -
                  (sqrtDetV (ofRealVec x) ζ)⁻¹‖ < ε) ∧
          TendstoLocallyUniformlyOn
            (fun (n : ℕ) ζ ↦ ∑ v ∈ boxVertexCounts a b n,
              fixedDensityWeight n d v (vertexMarginal (P ζ))
                (symmNormInteraction (P ζ)) (symmNormInteraction_symm (P ζ)))
            (fun ζ ↦ (sqrtDetR ζ)⁻¹)
            (atTop ⊓ Filter.principal {n | Even (d * n)}) U_B := by
  by_cases hk : k = 0
  · subst hk; intro π₀ P₀ x₀
    have hP1 : ∀ ζ ∈ U₀, P ζ 0 0 = 1 := fun ζ hζ ↦ by simpa using hP_sum ζ hζ
    have hπ1 : ∀ ζ ∈ U₀, ∀ a : Fin 1, vertexMarginal (P ζ) a = 1 := fun ζ hζ a ↦ by
      fin_cases a; simp [vertexMarginal, hP1 ζ hζ]
    have hR0 : ∀ ζ ∈ U₀, centeredKernel (vertexMarginal (P ζ)) (P ζ) = 0 := fun ζ hζ ↦ by
      ext a b; fin_cases a; fin_cases b; simp [centeredKernel, hP1 ζ hζ, hπ1 ζ hζ]
    have hR0_real : centeredKernel π₀ P₀ = 0 := by
      ext a b; fin_cases a; fin_cases b
      simp [centeredKernel, P₀, π₀, hP1 (ofRealVec t₀) ht₀, hπ1 (ofRealVec t₀) ht₀]
    have hrate0 : ∀ w : Fin 0 → ℂ, ∀ ζ ∈ U₀, saddleRateFn d P (fun _ _ ↦ 0) w ζ = 0 :=
      fun w ζ hζ ↦ by
        have h0 : simplexLift w (0 : Fin 1) = 1 := by
          change simplexLift w (Fin.last 0) = 1
          simp only [simplexLift]; rw [Fin.snoc_last (α := fun _ ↦ ℂ)]; simp
        have hze : ∀ s : Fin 0 → ℂ, zeroExtend s (0 : Fin 1) = 0 := fun s ↦ by
          change zeroExtend s (Fin.last 0) = 0
          simp only [zeroExtend]; exact Fin.snoc_last (α := fun _ ↦ ℂ) 0 s
        simp [saddleRateFn, h0, hze, hπ1 ζ hζ, saddleL, hP1 ζ hζ]
    have hfdw1 : ∀ n (hS : Even (d * n)) ζ, ζ ∈ U₀ → ∀ v : Fin 1 → ℕ, (∑ i, v i = n) →
        fixedDensityWeight n d v (vertexMarginal (P ζ)) (symmNormInteraction (P ζ))
          (symmNormInteraction_symm (P ζ)) = 1 := fun n hS ζ hζ v hv ↦ by
      have hM : symmNormInteraction (P ζ) = fun i j ↦ P ζ i j /
          (vertexMarginal (P ζ) i * vertexMarginal (P ζ) j) :=
        funext fun i ↦ funext fun j ↦ symmNormInteraction_eq_of_isSymm (hP_symm ζ hζ) i j
      rw [show fixedDensityWeight n d v (vertexMarginal (P ζ)) (symmNormInteraction (P ζ))
            (symmNormInteraction_symm (P ζ)) = fixedDensityWeight n d v (vertexMarginal (P ζ))
            (fun i j ↦ P ζ i j / (vertexMarginal (P ζ) i * vertexMarginal (P ζ) j))
            (fun i j ↦ by simp [(hP_symm ζ hζ).apply j i, mul_comm]) by
          simp only [fixedDensityWeight, pairingEdgeWeight, hM],
        polynomial_representation_fixed_density hS v hv (vertexMarginal (P ζ))
          (fun a ↦ by rw [hπ1 ζ hζ a]; exact one_ne_zero)
          (fun i j ↦ P ζ i j) (fun i j ↦ (hP_symm ζ hζ).apply j i)]
      have hv0 : v 0 = n := by simpa using hv
      have h2m : 2 * (d * n / 2) = d * n := by obtain ⟨t, ht⟩ := hS; omega
      have hcoeff : ((quadraticFormPoly (fun i j ↦ P ζ i j)) ^ (d * n / 2)).coeff
          (Finsupp.equivFunOnFinite.symm fun i ↦ d * v i) = 1 := by
        rw [show quadraticFormPoly (fun i j ↦ P ζ i j) = MvPolynomial.X (0 : Fin 1) ^ 2 by
            simp [quadraticFormPoly, hP1 ζ hζ, sq], ← pow_mul, h2m,
          show (Finsupp.equivFunOnFinite.symm fun i : Fin 1 ↦ d * v i) =
            Finsupp.single 0 (d * n) from Finsupp.ext fun i ↦ by fin_cases i; simp [hv0],
          MvPolynomial.X_pow_eq_monomial, MvPolynomial.coeff_monomial]; simp
      simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.prod_singleton, hπ1 ζ hζ,
        _root_.one_zpow, mul_one, hcoeff, hv0]
      field_simp [Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)]
    refine ⟨1, Set.univ, U₀, fun _ _ ↦ 0, fun _ _ ↦ 1, one_pos, isOpen_univ, trivial, hU₀, ht₀,
      subset_rfl, fun _ _ ↦ trivial, fun ζ hζ a ↦ by rw [hπ1 ζ hζ a]; exact one_ne_zero,
      (differentiableOn_const (0 : ℂ)).congr fun q hq ↦ hrate0 q.1 q.2 hq.2,
      differentiableOn_const 1, fun _ _ _ _ ↦ ⟨one_ne_zero, by simp [Matrix.det_isEmpty]⟩,
      by simp [Matrix.det_isEmpty], fun a b _ _ ↦ ⟨U₀, fun _ ↦ 1, hU₀, ht₀, subset_rfl,
        differentiableOn_const 1, fun _ _ ↦ one_ne_zero,
        fun ζ hζ ↦ by simp [hR0 ζ hζ], by simp [hR0_real], ?_, ?_⟩⟩
    · intro K hKU _ ε hε; rw [Filter.eventually_inf_principal]
      filter_upwards with n hS ζ hζ v hv; intro x
      rw [hrate0 (ofRealVec x) ζ (hKU hζ),
        hfdw1 n hS ζ (hKU hζ) v (mem_boxVertexCounts_iff.mp hv).1]
      simpa using hε
    · rw [tendstoLocallyUniformlyOn_iff_forall_isCompact hU₀]
      intro K hKU _; rw [Metric.tendstoUniformlyOn_iff]; intro ε hε
      rw [Filter.eventually_inf_principal]; filter_upwards with n hS ζ hζ
      rw [show boxVertexCounts a b n = {fun _ ↦ n} by
          ext v; rw [mem_boxVertexCounts_iff, Finset.mem_singleton]
          exact ⟨fun ⟨hsum, _⟩ ↦ funext fun i ↦ by fin_cases i; simpa using hsum,
            fun hv ↦ hv ▸ ⟨by simp, fun i _ ↦ i.elim0⟩⟩,
        Finset.sum_singleton, hfdw1 n hS ζ (hKU hζ) _ (by simp)]
      simpa using hε
  have hk_pos : 1 ≤ k := Nat.pos_of_ne_zero hk
  intro π₀ P₀ x₀
  set w₀ : Fin k → ℂ := ofRealVec x₀
  set z₀ : Fin k_par → ℂ := ofRealVec t₀
  let p : (Fin k_par → ℂ) → Fin k → ℂ := fun ζ ↦ headCoords (vertexMarginal (P ζ))
  obtain ⟨D, U, s', hD_open, hw₀D, hU_open, hz₀U, hU_U₀, hp_maps, hp_t₀, hs'_an, hf_an, hstat,
    hpos, hreal, _, hhess, hH_posDef⟩ :=
    lem_gradient hd hU₀ ht₀ hP_an hP_symm hP_sum hP_t₀_real hspec
  let f := saddleRateFn d P s'
  let Q : (Fin k → ℂ) × (Fin k_par → ℂ) → Matrix (Fin (k + 1)) (Fin (k + 1)) ℂ :=
    fun q ↦ saddleQ (P q.2) (s' q.1 q.2)
  let V' : (Fin k → ℂ) × (Fin k_par → ℂ) → Matrix (Fin k) (Fin k) ℂ :=
    fun q ↦ leadingMinor (saddleVMat (simplexLift q.1) (Q q))
  have hL_ne : ∀ w ∈ D, ∀ ζ ∈ U, saddleL (P ζ) (s' w ζ) ≠ 0 := fun w hw ζ hζ h0 ↦ by
    have := (hpos w hw ζ hζ).1; simp [h0] at this
  have hπ_ne : ∀ ζ ∈ U, ∀ a : Fin (k + 1), vertexMarginal (P ζ) a ≠ 0 := fun ζ hζ a h0 ↦ by
    have := (hpos w₀ hw₀D ζ hζ).2.1 a; simp [h0] at this
  have hQ_an : ∀ a b, AnalyticOnNhd ℂ (fun q ↦ Q q a b) (D ×ˢ U) :=
    analyticOnNhd_saddleQ hU_U₀ hP_an hs'_an hL_ne
  have hQ_symm : ∀ q ∈ D ×ˢ U, (Q q).IsSymm := fun q hq ↦ by
    ext a b; simp [Q, saddleQ, (hP_symm q.2 (hU_U₀ hq.2)).apply a b, add_comm]
  have hP₀_eq : P z₀ = P₀.map ((↑) : ℝ → ℂ) := by
    ext a b; exact Complex.ext rfl (hP_t₀_real a b)
  have hπ₀_eq : vertexMarginal (P z₀) = ofRealVec π₀ := funext fun a ↦
    Complex.ext rfl (by simp [vertexMarginal, hP_t₀_real, ofRealVec, π₀])
  have hp_z₀ : p z₀ = w₀ := hp_t₀
  have hlift_w₀ : simplexLift w₀ = ofRealVec π₀ := by
    rw [← hp_z₀, ← hπ₀_eq]
    exact simplexLift_headCoords (by simpa [vertexMarginal] using hP_sum z₀ ht₀)
  have hQ₀_eq : Q (w₀, z₀) = P₀.map ((↑) : ℝ → ℂ) := by
    have hs₀ : s' w₀ z₀ = 0 := by rw [← hp_z₀]; exact (hstat z₀ hz₀U).1
    rw [show Q (w₀, z₀) = saddleQ (P z₀) 0 from by simp only [Q, hs₀],
      saddleQ_zero (hP_sum z₀ ht₀), hP₀_eq]
  have hV₀_eq : V' (w₀, z₀) = (leadingMinor (saddleVMat π₀ P₀)).map ((↑) : ℝ → ℂ) := by
    simp only [V', hlift_w₀, hQ₀_eq]; ext i j
    by_cases hij : i = j <;>
      simp [leadingMinor, saddleVMat, ofRealVec, Matrix.vecMulVec_apply, hij]
  have hV₀_posDef : ((V' (w₀, z₀)).map Complex.re).PosDef := by
    rw [hV₀_eq]
    simpa [Matrix.map_map, Function.comp_def] using leadingMinor_V_posDef hd hspec
  obtain ⟨W₁, hW₁_open, hwz_W₁, hW₁_sub, hV'_posDef, hglim_cont, hf_unif⟩ :=
    fourier_saddle_uniform_limit hk_pos (hD_open.prod hU_open) ⟨hw₀D, hz₀U⟩
      (x := Prod.fst) (Q := Q) continuousOn_fst (fun a b ↦ (hQ_an a b).continuousOn)
      hQ_symm (fun q hq ↦ (hpos q.1 hq.1 q.2 hq.2).2.2)
      (fun i ↦ by simp [w₀, ofRealVec])
      (fun a b ↦ by rw [hQ₀_eq]; simp)
      (fun a b ↦ by rw [hQ₀_eq]; simpa [P₀] using hP_t₀_nn a b)
      (fun θ hθ h1 ↦ by
        rw [hQ₀_eq] at h1
        exact (norm_saddleCharFn_eq_one_iff hd hP_t₀_nn hspec hθ).mp h1)
      hV₀_posDef
  -- Choose precompact open product `D₁ ×ˢ U₁ ⊆ W₁` with `Re(simplexLift w) ≥ r_min`
  let r_min : ℝ := (Finset.univ.inf' Finset.univ_nonempty π₀) / 2
  have hr_min : 0 < r_min := half_pos ((Finset.lt_inf'_iff _).mpr fun a _ ↦ hspec.1 a)
  have hsimplex_nhds : {w : Fin k → ℂ | ∀ a : Fin (k + 1), r_min < (simplexLift w a).re} ∈ 𝓝 w₀ :=
    Filter.eventually_all.mpr fun a ↦ by
      refine (Complex.continuous_re.comp (continuous_simplexLift_coord a)).continuousAt.eventually
        (isOpen_Ioi.mem_nhds ?_)
      have h1 : (simplexLift w₀ a).re = π₀ a := by rw [hlift_w₀]; simp [ofRealVec]
      have h2 : 2 * r_min ≤ π₀ a := by
        dsimp only [r_min]; linarith [Finset.inf'_le π₀ (Finset.mem_univ a)]
      change r_min < (simplexLift w₀ a).re; linarith
  obtain ⟨rW, hrW, hball_W₁⟩ := Metric.isOpen_iff.mp hW₁_open (w₀, z₀) hwz_W₁
  obtain ⟨rS, hrS, hball_S⟩ := Metric.mem_nhds_iff.mp hsimplex_nhds
  set rD : ℝ := min (rW / 2) (rS / 2); have hrD : 0 < rD := lt_min (by positivity) (by positivity)
  have hp_an : AnalyticOnNhd ℂ p U := fun ζ hζ ↦ analyticAt_pi_iff.mpr fun i ↦
    Finset.analyticAt_fun_sum Finset.univ fun b _ ↦ hP_an i.castSucc b ζ (hU_U₀ hζ)
  obtain ⟨rP, hrP, hball_P⟩ := Metric.continuousAt_iff.mp (hp_an z₀ hz₀U).continuousAt rD hrD
  set rU : ℝ := min (rW / 2) (rP / 2); have hrU : 0 < rU := lt_min (by positivity) (by positivity)
  let D₁ : Set (Fin k → ℂ) := Metric.ball w₀ rD
  let U₁ : Set (Fin k_par → ℂ) := Metric.ball z₀ rU
  have hcb_sub_W₁ : Metric.closedBall w₀ rD ×ˢ Metric.closedBall z₀ rU ⊆ W₁ := fun q hq ↦
    hball_W₁ (Metric.mem_ball.mpr <| by
      rw [Prod.dist_eq]
      exact max_lt ((Metric.mem_closedBall.mp hq.1).trans_lt
          (lt_of_le_of_lt (min_le_left _ _) (by linarith)))
        ((Metric.mem_closedBall.mp hq.2).trans_lt
          (lt_of_le_of_lt (min_le_left _ _) (by linarith))))
  have hDU₁_W₁ : D₁ ×ˢ U₁ ⊆ W₁ :=
    (Set.prod_mono Metric.ball_subset_closedBall Metric.ball_subset_closedBall).trans hcb_sub_W₁
  have hDU₁_DU : D₁ ×ˢ U₁ ⊆ D ×ˢ U := hDU₁_W₁.trans hW₁_sub
  have hD₁_D : D₁ ⊆ D := fun w hw ↦
    (hDU₁_DU (show (w, z₀) ∈ D₁ ×ˢ U₁ from ⟨hw, Metric.mem_ball_self hrU⟩)).1
  have hU₁_U : U₁ ⊆ U := fun ζ hζ ↦
    (hDU₁_DU (show (w₀, ζ) ∈ D₁ ×ˢ U₁ from ⟨Metric.mem_ball_self hrD, hζ⟩)).2
  have hD₁_re : ∀ w ∈ D₁, ∀ a : Fin (k + 1), r_min ≤ (simplexLift w a).re := fun w hw a ↦
    (hball_S (Metric.ball_subset_ball ((min_le_right _ _).trans (by linarith)) hw) a).le
  have hp_maps₁ : Set.MapsTo p U₁ D₁ := fun ζ hζ ↦ by
    rw [Metric.mem_ball, ← hp_z₀]
    exact hball_P ((Metric.mem_ball.mp hζ).trans_le ((min_le_right _ _).trans (by linarith)))
  -- Define `g_lim`, `sqrtDetV`, `g_raw`, and `g_seq`
  let cube : Set (Fin k → ℝ) := Set.pi Set.univ fun _ : Fin k ↦ Set.Icc (-Real.pi) Real.pi
  let g_lim : (Fin k → ℂ) → (Fin k_par → ℂ) → ℂ := fun w ζ ↦
    (((2 * Real.pi) ^ ((k : ℝ) / 2) : ℝ) : ℂ)⁻¹ *
      ∫ u : Fin k → ℝ, Complex.exp (-(1 / 2 : ℂ) * complexQuadForm (V' (w, ζ)) u)
  let sqrtDetV : (Fin k → ℂ) → (Fin k_par → ℂ) → ℂ := fun w ζ ↦ (g_lim w ζ)⁻¹
  have hV'_symm : ∀ q ∈ D₁ ×ˢ U₁, (V' q).IsSymm := fun q hq ↦ by
    ext i j
    simp only [Matrix.transpose_apply, V', leadingMinor, saddleVMat, Matrix.submatrix_apply,
      Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.vecMulVec_apply,
      Matrix.diagonal_apply, Fin.castSucc_inj, eq_comm]
    rw [(hQ_symm q (hDU₁_DU hq)).apply j.castSucc i.castSucc, mul_comm (simplexLift q.1 _)]
    by_cases hij : i = j <;> simp [hij]
  have hglim_ne : ∀ q ∈ D₁ ×ˢ U₁, g_lim q.1 q.2 ≠ 0 := fun q hq ↦
    mul_ne_zero (inv_ne_zero (Complex.ofReal_ne_zero.mpr (by positivity)))
      (complex_gaussian_integral_ne_zero (hV'_symm q hq) (hV'_posDef q (hDU₁_W₁ hq)))
  have hsqrtV_sq : ∀ q ∈ D₁ ×ˢ U₁, sqrtDetV q.1 q.2 ^ 2 = (V' q).det := fun q hq ↦ by
    have hpi : (2 * (Real.pi : ℂ)) ^ k ≠ 0 :=
      pow_ne_zero _ (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
    have hdet_ne : (V' q).det ≠ 0 :=
      det_ne_zero_of_re_posDef (hV'_symm q hq) (hV'_posDef q (hDU₁_W₁ hq))
    have hpi2 : ((((2 * Real.pi) ^ ((k : ℝ) / 2) : ℝ) : ℂ)) ^ 2 = (2 * (Real.pi : ℂ)) ^ k := by
      rw [← Complex.ofReal_pow, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
        show ((k : ℝ) / 2) * ((2 : ℕ) : ℝ) = (k : ℝ) by push_cast; ring, Real.rpow_natCast]
      push_cast; rfl
    simp only [sqrtDetV, g_lim, inv_pow, mul_pow,
      complex_gaussian_integral_sq (hV'_symm q hq) (hV'_posDef q (hDU₁_W₁ hq)), hpi2]
    field_simp [hpi, hdet_ne]
  have hdetV_diff : DifferentiableOn ℂ (fun q ↦ (V' q).det) (D₁ ×ˢ U₁) :=
    differentiableOn_det_leadingMinor fun a b ↦ (hQ_an a b).differentiableOn.mono hDU₁_DU
  have hsqrtV_diff : DifferentiableOn ℂ (Function.uncurry sqrtDetV) (D₁ ×ˢ U₁) :=
    differentiableOn_of_sq_eq (Metric.isOpen_ball.prod Metric.isOpen_ball)
      ((hglim_cont.mono hDU₁_W₁).inv₀ hglim_ne) (fun q hq ↦ inv_ne_zero (hglim_ne q hq))
      hsqrtV_sq hdetV_diff
  have hglim_diff : DifferentiableOn ℂ (Function.uncurry g_lim) (D₁ ×ˢ U₁) :=
    (hsqrtV_diff.inv fun q hq ↦ inv_ne_zero (hglim_ne q hq)).congr fun q _ ↦ by
      simp [Function.uncurry, sqrtDetV]
  have hsqrtV_base : sqrtDetV w₀ z₀ = (Real.sqrt (leadingMinor (saddleVMat π₀ P₀)).det : ℂ) := by
    simp only [sqrtDetV, g_lim, hV₀_eq]
    rw [complex_gaussian_integral_ofReal (leadingMinor_V_posDef hd hspec),
      ← Complex.ofReal_inv, ← Complex.ofReal_mul, ← Complex.ofReal_inv]; congr 1
    field_simp [(by positivity : (2 * Real.pi) ^ ((k : ℝ) / 2) ≠ 0)]; rfl
  let gammaFac : ℕ → (Fin k → ℂ) → ℂ := fun n w ↦
    Complex.exp (stirlingErr (n : ℂ) - stirlingErr ((d * n : ℕ) : ℂ) +
      ∑ a : Fin (k + 1),
        (stirlingErr (((d * n : ℕ) : ℂ) * simplexLift w a) -
          stirlingErr ((n : ℂ) * simplexLift w a)))
  let fourierFac : ℕ → (Fin k → ℂ) → (Fin k_par → ℂ) → ℂ := fun n w ζ ↦
    ((((2 * ((d * n / 2 : ℕ) : ℝ)) / (2 * Real.pi)) ^ ((k : ℝ) / 2) : ℝ) : ℂ) *
      ∫ θ in cube, (saddleCharFn (Q (w, ζ)) θ) ^ (d * n / 2) *
        Complex.exp (-Complex.I * ((2 * (d * n / 2) : ℕ) : ℂ) * ∑ i : Fin k, w i * (θ i : ℂ))
  let g_raw : ℕ → (Fin k → ℂ) → (Fin k_par → ℂ) → ℂ := fun n w ζ ↦
    gammaFac n w * fourierFac n w ζ
  let g_seq : ℕ → (Fin k → ℂ) → (Fin k_par → ℂ) → ℂ := fun n w ζ ↦
    if Even (d * n) ∧ 1 ≤ n then g_raw n w ζ else g_lim w ζ
  have hgseq_diff : ∀ n, DifferentiableOn ℂ (Function.uncurry (g_seq n)) (D₁ ×ˢ U₁) := fun n ↦ by
    by_cases hcond : Even (d * n) ∧ 1 ≤ n
    · rw [show Function.uncurry (g_seq n) = fun q ↦ gammaFac n q.1 * fourierFac n q.1 q.2 from
        funext fun q ↦ by simp [Function.uncurry, g_seq, g_raw, hcond]]
      exact (differentiableOn_gammaFac hd hcond.2 hr_min hD₁_re).fun_mul
        ((differentiableOn_const _).fun_mul
          (differentiableOn_fourier_integral (d * n / 2)
            (Metric.isOpen_ball.prod Metric.isOpen_ball)
            fun a b ↦ (hQ_an a b).mono hDU₁_DU))
    · rw [show Function.uncurry (g_seq n) = Function.uncurry g_lim from
        funext fun q ↦ by simp [Function.uncurry, g_seq, hcond]]
      exact hglim_diff
  have hgraw_unif : TendstoUniformlyOn (fun n ↦ Function.uncurry (g_raw n))
      (Function.uncurry g_lim) atTop (D₁ ×ˢ U₁) := by
    have hgamma_unif : TendstoUniformlyOn
        (fun (n : ℕ) (q : (Fin k → ℂ) × (Fin k_par → ℂ)) ↦ gammaFac n q.1)
        (fun _ ↦ (1 : ℂ)) atTop (D₁ ×ˢ U₁) := by
      rw [Metric.tendstoUniformlyOn_iff]; intro ε hε
      filter_upwards [Metric.tendstoUniformlyOn_iff.mp
        (tendstoUniformlyOn_gammaFactor hd hr_min hD₁_re) ε hε] with n hn q hq
      exact hn q.1 hq.1
    have hdn_top : Tendsto (fun n : ℕ ↦ d * n / 2) atTop atTop :=
      Filter.tendsto_atTop_mono (fun n ↦ show n ≤ d * n / 2 by
        have : 2 * n ≤ d * n := Nat.mul_le_mul_right n hd; omega) tendsto_id
    have hfour_unif : TendstoUniformlyOn (fun n ↦ Function.uncurry (fourierFac n))
        (Function.uncurry g_lim) atTop (D₁ ×ˢ U₁) := by
      rw [Metric.tendstoUniformlyOn_iff]; intro ε hε
      filter_upwards [hdn_top.eventually
        (Metric.tendstoUniformlyOn_iff.mp (hf_unif.mono hDU₁_W₁) ε hε)] with n hn q hq
      exact hn q hq
    have hcb_cpt : IsCompact (Metric.closedBall w₀ rD ×ˢ Metric.closedBall z₀ rU) :=
      (isCompact_closedBall w₀ rD).prod (isCompact_closedBall z₀ rU)
    obtain ⟨M_g, hMg⟩ := hcb_cpt.exists_bound_of_continuousOn (hglim_cont.mono hcb_sub_W₁)
    exact tendstoUniformlyOn_mul_one hgamma_unif hfour_unif (le_max_right M_g 0) fun q hq ↦
      (hMg q ⟨Metric.ball_subset_closedBall hq.1, Metric.ball_subset_closedBall hq.2⟩).trans
        (le_max_left M_g 0)
  have hgseq_unif : TendstoUniformlyOn (fun n ↦ Function.uncurry (g_seq n))
      (Function.uncurry g_lim) atTop (D₁ ×ˢ U₁) := by
    rw [Metric.tendstoUniformlyOn_iff] at hgraw_unif ⊢; intro ε hε
    filter_upwards [hgraw_unif ε hε] with n hn q hq
    by_cases hcond : Even (d * n) ∧ 1 ≤ n
    · simpa [Function.uncurry, g_seq, hcond] using hn q hq
    · simpa [Function.uncurry, g_seq, hcond] using hε
  have hnorm_ofReal : ∀ x : Fin k → ℝ, ‖ofRealVec x - w₀‖ = ‖x - x₀‖ := fun x ↦ by
    simp only [Pi.norm_def]
    exact congrArg _ (Finset.sup_congr rfl fun i _ ↦ by
      rw [← NNReal.coe_inj, coe_nnNorm, coe_nnNorm]
      simp [w₀, ofRealVec, ← Complex.ofReal_sub, Complex.norm_real])
  obtain ⟨δ_lap, hδ_lap, hlap⟩ := complex_discrete_laplace
    (Metric.isOpen_ball : IsOpen D₁) (Metric.isOpen_ball : IsOpen U₁)
    (Metric.mem_ball_self hrD) (Metric.mem_ball_self hrU)
    (hf_an.differentiableOn.mono hDU₁_DU) hgseq_diff hgseq_unif.tendstoLocallyUniformlyOn
    (hp_an.differentiableOn.mono hU₁_U) hp_maps₁ hp_t₀
    (fun ζ hζ ↦ (hstat ζ (hU₁_U hζ)).2.1) (fun ζ hζ ↦ (hstat ζ (hU₁_U hζ)).2.2)
    (by
      filter_upwards [Metric.ball_mem_nhds x₀ hrD] with x hx
      have hxD₁ : ofRealVec x ∈ D₁ := by
        rw [Metric.mem_ball, dist_eq_norm] at hx ⊢; rwa [hnorm_ofReal]
      exact (hreal x t₀ (hD₁_D hxD₁) (hU₁_U (Metric.mem_ball_self hrU)) hP_t₀_real).2)
    hH_posDef
  set δ₀ : ℝ := min δ_lap rD; have hδ₀ : 0 < δ₀ := lt_min hδ_lap hrD
  have hofReal_D₁ : ∀ x ∈ Metric.ball x₀ δ₀, ofRealVec x ∈ D₁ := fun x hx ↦ by
    rw [Metric.mem_ball, dist_eq_norm] at hx ⊢
    rw [hnorm_ofReal]; exact hx.trans_le (min_le_right _ _)
  refine ⟨δ₀, D₁, U₁, s', sqrtDetV, hδ₀, Metric.isOpen_ball, Metric.mem_ball_self hrD,
    Metric.isOpen_ball, Metric.mem_ball_self hrU, hU₁_U.trans hU_U₀, hofReal_D₁,
    fun ζ hζ ↦ hπ_ne ζ (hU₁_U hζ), hf_an.differentiableOn.mono hDU₁_DU, hsqrtV_diff,
    fun w hw ζ hζ ↦ ⟨inv_ne_zero (hglim_ne (w, ζ) ⟨hw, hζ⟩), hsqrtV_sq (w, ζ) ⟨hw, hζ⟩⟩,
    hsqrtV_base, ?_⟩
  intro a b hx₀_box hbox_sub
  obtain ⟨U_B, sqrtDetH, hUB_open, hz₀_UB, hUB_U₁, hsqrtH_diff, hsqrtH_ne, hsqrtH_sq, hsqrtH_base,
    hlap_lim⟩ := hlap a b hx₀_box (hbox_sub.trans (Metric.ball_subset_ball (min_le_left _ _)))
  let sqrtDetR : (Fin k_par → ℂ) → ℂ := fun ζ ↦ sqrtDetV (p ζ) ζ * sqrtDetH ζ
  have hsqrtR_diff : DifferentiableOn ℂ sqrtDetR U_B :=
    (hsqrtV_diff.comp ((hp_an.differentiableOn.mono (hUB_U₁.trans hU₁_U)).prodMk
      differentiableOn_id) fun ζ hζ ↦ ⟨hp_maps₁ (hUB_U₁ hζ), hUB_U₁ hζ⟩).fun_mul hsqrtH_diff
  have hsqrtR_ne : ∀ ζ ∈ U_B, sqrtDetR ζ ≠ 0 := fun ζ hζ ↦
    mul_ne_zero (inv_ne_zero (hglim_ne (p ζ, ζ) ⟨hp_maps₁ (hUB_U₁ hζ), hUB_U₁ hζ⟩))
      (hsqrtH_ne ζ hζ)
  have hsqrtR_sq : ∀ ζ ∈ U_B, sqrtDetR ζ ^ 2 =
      (1 - ((d : ℂ) - 1) • centeredKernel (vertexMarginal (P ζ)) (P ζ)).det := fun ζ hζ ↦ by
    have hζU : ζ ∈ U := hU₁_U (hUB_U₁ hζ); have hζU₀ : ζ ∈ U₀ := hU_U₀ hζU
    have hlift_p : simplexLift (p ζ) = vertexMarginal (P ζ) :=
      simplexLift_headCoords (by simpa [vertexMarginal] using hP_sum ζ hζU₀)
    have hQ_p : Q (p ζ, ζ) = P ζ := by
      rw [show Q (p ζ, ζ) = saddleQ (P ζ) 0 from congrArg (saddleQ (P ζ)) (hstat ζ hζU).1,
        saddleQ_zero (hP_sum ζ hζU₀)]
    rw [show sqrtDetR ζ ^ 2 = sqrtDetV (p ζ) ζ ^ 2 * sqrtDetH ζ ^ 2 by simp only [sqrtDetR]; ring,
      hsqrtV_sq (p ζ, ζ) ⟨hp_maps₁ (hUB_U₁ hζ), hUB_U₁ hζ⟩, hsqrtH_sq ζ hζ,
      show V' (p ζ, ζ) = leadingMinor (saddleVMat (vertexMarginal (P ζ)) (P ζ)) by
        simp [V', hlift_p, hQ_p], (hhess ζ hζU).2]
    exact det_V_mul_det_H_eq (hπ_ne ζ hζU) (by simpa [vertexMarginal] using hP_sum ζ hζU₀)
      (hP_symm ζ hζU₀) (fun _ ↦ rfl) (hhess ζ hζU).1
  have hsqrtR_base : sqrtDetR z₀ =
      (Real.sqrt (1 - ((d : ℝ) - 1) • centeredKernel π₀ P₀).det : ℂ) := by
    have hH₀_eq : (-complexHessian (fun u ↦ f u z₀) w₀).map Complex.re =
        (simplexJacobian k ℝ)ᵀ * saddleHessianMat d π₀ P₀ * simplexJacobian k ℝ := by
      have h1 : -complexHessian (fun u ↦ f u z₀) (p z₀) =
          (simplexJacobian k ℂ)ᵀ * saddleHessianMat d (vertexMarginal (P z₀)) (P z₀) *
            simplexJacobian k ℂ := (hhess z₀ hz₀U).2
      rw [hp_z₀, hπ₀_eq, hP₀_eq, saddleHessian_map_ofReal hd hspec] at h1
      rw [h1]; ext i j; simp; rfl
    change sqrtDetV (p z₀) z₀ * sqrtDetH (ofRealVec t₀) = _
    rw [hp_z₀, hsqrtV_base, hsqrtH_base, show (-complexHessian (fun u ↦ saddleRateFn d P s' u
        (ofRealVec t₀)) (ofRealVec x₀)).map Complex.re = _ from hH₀_eq,
      ← Complex.ofReal_mul, ← Real.sqrt_mul (leadingMinor_V_posDef hd hspec).det_pos.le]
    congr 2
    exact det_V_mul_det_H_eq (fun a ↦ (hspec.1 a).ne') hspec.2.1 hspec.2.2.1 hspec.2.2.2.1
      (isUnit_iff_ne_zero.mpr (diag_add_P_posDef hd hspec).det_pos.ne')
  have hbox_pos : ∀ x ∈ openBox a b, ∀ j : Fin (k + 1), 0 < simplexLift x j := fun x hx j ↦ by
    have h1 := hD₁_re (ofRealVec x) (hofReal_D₁ x (hbox_sub hx)) j
    have h2 : (simplexLift (ofRealVec x) j).re = simplexLift x j :=
      Fin.lastCases (by simp [simplexLift, ofRealVec, Complex.re_sum])
        (fun i ↦ by simp [simplexLift, ofRealVec]) j
    linarith
  have hmatch_v : ∀ n ≥ 1, Even (d * n) → ∀ ζ ∈ U_B, ∀ v ∈ boxVertexCounts a b n,
      let x : Fin k → ℝ := fun i ↦ (v i.castSucc : ℝ) / (n : ℝ)
      fixedDensityWeight n d v (vertexMarginal (P ζ)) (symmNormInteraction (P ζ))
        (symmNormInteraction_symm (P ζ)) =
      (((2 * Real.pi * (n : ℝ)) ^ ((k : ℝ) / 2) : ℝ) : ℂ)⁻¹ *
        g_raw n (ofRealVec x) ζ * Complex.exp ((n : ℂ) * f (ofRealVec x) ζ) :=
    fun n hn hS ζ hζ v hv ↦ by
      have hv_props := (boxVertexCounts_bij_latticePoints hn hbox_pos).2 v hv
      have hx_D₁ : ofRealVec (fun i : Fin k ↦ (v i.castSucc : ℝ) / (n : ℝ)) ∈ D₁ :=
        hofReal_D₁ _ (hbox_sub (mem_boxVertexCounts_iff.mp hv).2)
      have hζU : ζ ∈ U := hU₁_U (hUB_U₁ hζ)
      simpa only [g_raw, gammaFac, fourierFac, f, saddleRateFn, mul_assoc] using
        fixedDensityWeight_eq_stirling_fourier hd hn hS (P ζ) (hP_symm ζ (hU_U₀ hζU))
          (hπ_ne ζ hζU) (s' (ofRealVec fun i : Fin k ↦ (v i.castSucc : ℝ) / (n : ℝ)) ζ)
          (hL_ne _ (hD₁_D hx_D₁) ζ hζU) v hv_props.1 hv_props.2
  refine ⟨U_B, sqrtDetR, hUB_open, hz₀_UB, hUB_U₁, hsqrtR_diff, hsqrtR_ne, hsqrtR_sq, hsqrtR_base,
    ?_, ?_⟩
  · intro K hKU _ ε hε; rw [Filter.eventually_inf_principal]
    filter_upwards [Filter.eventually_ge_atTop 1,
      Metric.tendstoUniformlyOn_iff.mp hgraw_unif ε hε] with n hn hgu hS ζ hζ v hv
    intro x
    have hx_D₁ : ofRealVec x ∈ D₁ := hofReal_D₁ x (hbox_sub (mem_boxVertexCounts_iff.mp hv).2)
    have hpi_ne : (((2 * Real.pi * (n : ℝ)) ^ ((k : ℝ) / 2) : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.rpow_pos_of_pos (by positivity) _).ne'
    have hm : fixedDensityWeight n d v (vertexMarginal (P ζ)) (symmNormInteraction (P ζ))
        (symmNormInteraction_symm (P ζ)) =
        (((2 * Real.pi * (n : ℝ)) ^ ((k : ℝ) / 2) : ℝ) : ℂ)⁻¹ *
          g_raw n (ofRealVec x) ζ * Complex.exp ((n : ℂ) * f (ofRealVec x) ζ) :=
      hmatch_v n hn hS ζ (hKU hζ) v hv
    change ‖(((2 * Real.pi * (n : ℝ)) ^ ((k : ℝ) / 2) : ℝ) : ℂ) *
        Complex.exp (-(n : ℂ) * f (ofRealVec x) ζ) * _ - (sqrtDetV (ofRealVec x) ζ)⁻¹‖ < ε
    rw [hm,
      show (((2 * Real.pi * (n : ℝ)) ^ ((k : ℝ) / 2) : ℝ) : ℂ) *
          Complex.exp (-(n : ℂ) * f (ofRealVec x) ζ) *
          ((((2 * Real.pi * (n : ℝ)) ^ ((k : ℝ) / 2) : ℝ) : ℂ)⁻¹ *
            g_raw n (ofRealVec x) ζ * Complex.exp ((n : ℂ) * f (ofRealVec x) ζ)) =
          g_raw n (ofRealVec x) ζ by
        have hexp_c : Complex.exp (-(n : ℂ) * f (ofRealVec x) ζ) *
            Complex.exp ((n : ℂ) * f (ofRealVec x) ζ) = 1 := by
          rw [← Complex.exp_add, show -(n : ℂ) * _ + (n : ℂ) * _ = 0 by ring, Complex.exp_zero]
        linear_combination (g_raw n (ofRealVec x) ζ *
            Complex.exp (-(n : ℂ) * f (ofRealVec x) ζ) *
            Complex.exp ((n : ℂ) * f (ofRealVec x) ζ)) * mul_inv_cancel₀ hpi_ne +
          g_raw n (ofRealVec x) ζ * hexp_c]
    dsimp only [sqrtDetV]; rw [inv_inv]
    have h1 : dist (g_lim (ofRealVec x) ζ) (g_raw n (ofRealVec x) ζ) < ε :=
      hgu (ofRealVec x, ζ) ⟨hx_D₁, hUB_U₁ (hKU hζ)⟩
    rw [dist_comm, dist_eq_norm] at h1; exact h1
  · have hlim_eq : ∀ ζ ∈ U_B, g_lim (p ζ) ζ / sqrtDetH ζ = (sqrtDetR ζ)⁻¹ := fun ζ _ ↦ by
      simp [sqrtDetR, sqrtDetV, div_eq_mul_inv]; ring
    rw [tendstoLocallyUniformlyOn_iff_forall_isCompact hUB_open] at hlap_lim ⊢
    intro K hKU hK; rw [Metric.tendstoUniformlyOn_iff]; intro ε hε
    rw [Filter.eventually_inf_principal]
    filter_upwards [Filter.eventually_ge_atTop 1,
      Metric.tendstoUniformlyOn_iff.mp (hlap_lim K hKU hK) ε hε] with n hn hlu hS ζ hζ
    have hsum_eq : (∑ v ∈ boxVertexCounts a b n,
        fixedDensityWeight n d v (vertexMarginal (P ζ)) (symmNormInteraction (P ζ))
          (symmNormInteraction_symm (P ζ))) =
      (((2 * Real.pi * (n : ℝ)) ^ ((k : ℝ) / 2) : ℝ) : ℂ)⁻¹ *
        ∑ x ∈ latticePoints a b n,
          g_seq n (ofRealVec x) ζ * Complex.exp ((n : ℂ) * f (ofRealVec x) ζ) := by
      rw [Finset.mul_sum]
      have hbij := (boxVertexCounts_bij_latticePoints hn hbox_pos).1
      refine Finset.sum_nbij (fun v ↦ fun i : Fin k ↦ (v i.castSucc : ℝ) / (n : ℝ))
        (fun v hv ↦ hbij.mapsTo hv) hbij.injOn (fun x hx ↦ hbij.surjOn hx) fun v hv ↦ ?_
      rw [hmatch_v n hn hS ζ (hKU hζ) v hv]; simp [g_seq, hS, hn, mul_assoc]
    rw [hsum_eq, ← hlim_eq ζ (hKU hζ)]; exact hlu ζ hζ

end LocalMomentsAsymp

end Papers.arxiv_2610_40510
