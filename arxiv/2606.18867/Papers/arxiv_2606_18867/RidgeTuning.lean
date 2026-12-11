/-
Copyright (c) 2026 Jivat Neet Kaur, Pratik Patil, Divya Shanmugam, Emma Pierson,
Michael I. Jordan, Nika Haghtalab, Meena Jagadeesan, Ahmed Alaa, Serena Wang.
All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jivat Neet Kaur, Pratik Patil, Divya Shanmugam, Emma Pierson, Michael I. Jordan,
  Nika Haghtalab, Meena Jagadeesan, Ahmed Alaa, Serena Wang
-/
module

public import Papers.arxiv_2606_18867.Oracle
import Papers.arxiv_2606_18867.RidgePath
public import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Topology.Instances.Matrix
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# Additional properties of ridge tuning (Propositions B.6 and B.7)

Fix a support `S`. Along the support-restricted ridge path
`θ^OR_S(λ) = (Σ_SS + λ I)⁻¹ Σ_SS θ^LS_S` the strategic MSE is, up to constants independent of
`λ`, `R_S(λ) = G(λ) + Q(λ)` with

* `G(λ) = (θ^OR_S(λ) − θ^LS_S)ᵀ Σ_SS (θ^OR_S(λ) − θ^LS_S)` (`Gpath`),
* `Q(λ) = (θ^OR_S(λ)ᵀ H⁻¹_SS θ^OR_S(λ))²` (`Qpath`),

and scaling `H⁻¹_SS ↦ τ H⁻¹_SS` gives `R_{S,τ}(λ) = G(λ) + τ² Q(λ)` (`Rpath`).

* **Proposition B.6**: a small amount of ridge strictly improves on least squares when
  `θ^LS_Sᵀ H⁻¹_SS Σ_SS⁻¹ θ^LS_S > 0`. The proof is elementary: `Φ(λ) − Φ(0) = λ f(λ)` with `f`
  continuous on `[0, ∞)` and `f(0) = −4 (θ^LS_Sᵀ H⁻¹_SS θ^LS_S)(θ^LS_Sᵀ H⁻¹_SS Σ_SS⁻¹ θ^LS_S)`.
* **Proposition B.7**: a strict interior minimiser `λ*(τ)` of `R_{S,τ}` increases with `τ`.
  We show that `G` and `Q` are `C²` on `(0, ∞)` (the entries of the resolvent
  `(Σ_SS + λ I)⁻¹` have derivative `−(Σ_SS + λ I)⁻²`), compute
  `G'(λ) = 2 λ θ^OR_S(λ)ᵀ (Σ_SS + λ I)⁻¹ θ^OR_S(λ)`, and replace the implicit function theorem by
  a mean-value argument, which uses the continuity of `λ*` (an additional hypothesis, see the
  docstring of `propB7_lambda_increasing`).
-/

public section

noncomputable section

namespace Papers.arxiv_2606_18867

open Matrix Set Filter Topology

namespace StratData

variable {ι : Type*} [Fintype ι] [DecidableEq ι] (D : StratData ι)

private theorem resolvent_isUnit (S : Finset ι) {lam : ℝ} (hlam : 0 ≤ lam) :
    IsUnit (bSS D.Sig S + lam • (1 : Matrix S S ℝ)).det :=
  (D.bSS_Sig_add_posDef S hlam).isUnit.map Matrix.detMonoidHom

/-- The resolvent identity. -/
private theorem resolvent_sub (S : Finset ι) {lam μ : ℝ} (hlam : 0 ≤ lam) (hμ : 0 ≤ μ) :
    (bSS D.Sig S + μ • (1 : Matrix S S ℝ))⁻¹ - (bSS D.Sig S + lam • (1 : Matrix S S ℝ))⁻¹ =
      (lam - μ) • ((bSS D.Sig S + μ • (1 : Matrix S S ℝ))⁻¹ *
        (bSS D.Sig S + lam • (1 : Matrix S S ℝ))⁻¹) := by
  set Bl := bSS D.Sig S + lam • (1 : Matrix S S ℝ)
  set Bm := bSS D.Sig S + μ • (1 : Matrix S S ℝ)
  have hl := D.resolvent_isUnit S hlam
  have hm := D.resolvent_isUnit S hμ
  have hBB : Bl - Bm = (lam - μ) • (1 : Matrix S S ℝ) := by
    simp only [Bl, Bm, sub_smul]; abel
  calc Bm⁻¹ - Bl⁻¹ = Bm⁻¹ * Bl * Bl⁻¹ - Bm⁻¹ * Bm * Bl⁻¹ := by
        rw [Matrix.mul_assoc, mul_nonsing_inv _ hl, Matrix.mul_one, nonsing_inv_mul _ hm,
          Matrix.one_mul]
    _ = Bm⁻¹ * (Bl - Bm) * Bl⁻¹ := by rw [Matrix.mul_sub, Matrix.sub_mul]
    _ = _ := by rw [hBB, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul]

private theorem hasDerivAt_resolvent_entry (S : Finset ι) {lam : ℝ} (hlam : 0 < lam) (i j : S) :
    HasDerivAt (fun μ : ℝ => (bSS D.Sig S + μ • (1 : Matrix S S ℝ))⁻¹ i j)
      (-((bSS D.Sig S + lam • (1 : Matrix S S ℝ))⁻¹ *
        (bSS D.Sig S + lam • (1 : Matrix S S ℝ))⁻¹) i j) lam := by
  rw [hasDerivAt_iff_tendsto_slope]
  have hc : ContinuousAt (fun μ : ℝ => -((bSS D.Sig S + μ • (1 : Matrix S S ℝ))⁻¹ *
      (bSS D.Sig S + lam • (1 : Matrix S S ℝ))⁻¹) i j) lam := by
    have h := D.continuousAt_resolvent S hlam.le
    have hcont : Continuous (fun M : Matrix S S ℝ =>
        -(M * (bSS D.Sig S + lam • (1 : Matrix S S ℝ))⁻¹) i j) := by
      exact ((continuous_id.matrix_mul continuous_const).matrix_elem i j).neg
    exact hcont.continuousAt.comp h
  refine (hc.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_
  have hpos : ∀ᶠ μ in 𝓝[≠] lam, 0 < μ :=
    (lt_mem_nhds hlam).filter_mono nhdsWithin_le_nhds
  filter_upwards [hpos, self_mem_nhdsWithin] with μ hμ hne
  have hne' : μ - lam ≠ 0 := sub_ne_zero.2 hne
  have h := congrFun (congrFun (D.resolvent_sub S hlam.le hμ.le) i) j
  simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul] at h
  rw [slope_def_field, h]
  field_simp
  ring

private theorem contDiffOn_resolvent_entry (S : Finset ι) (n : ℕ) (i j : S) :
    ContDiffOn ℝ n (fun μ : ℝ => (bSS D.Sig S + μ • (1 : Matrix S S ℝ))⁻¹ i j) (Ioi 0) := by
  induction n generalizing i j with
  | zero =>
    refine contDiffOn_zero.2 fun μ hμ => ?_
    exact (((continuous_apply j).comp (continuous_apply i)).continuousAt.comp
      (D.continuousAt_resolvent S (le_of_lt hμ))).continuousWithinAt
  | succ n ih =>
    rw [Nat.cast_succ, contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioi]
    refine ⟨fun μ hμ => (D.hasDerivAt_resolvent_entry S hμ i j).differentiableAt
      |>.differentiableWithinAt, fun h => absurd h (by simp), ?_⟩
    have hcd : ContDiffOn ℝ n (fun μ : ℝ => -∑ k, (bSS D.Sig S + μ • (1 : Matrix S S ℝ))⁻¹ i k *
        (bSS D.Sig S + μ • (1 : Matrix S S ℝ))⁻¹ k j) (Ioi 0) :=
      (ContDiffOn.sum fun k _ => (ih i k).mul (ih k j)).neg
    refine hcd.congr fun μ hμ => ?_
    rw [(D.hasDerivAt_resolvent_entry S hμ i j).deriv]
    simp [Matrix.mul_apply]

private theorem contDiffOn_thetaORSS (S : Finset ι) (n : ℕ) :
    ContDiffOn ℝ n (D.thetaORSS S) (Ioi 0) := by
  refine contDiffOn_pi.2 fun i => ?_
  have : (fun μ => D.thetaORSS S μ i) = fun μ =>
      ∑ k, (bSS D.Sig S + μ • (1 : Matrix S S ℝ))⁻¹ i k * D.SigSy S k := by
    funext μ; rw [thetaORSS_def]; rfl
  rw [this]
  exact ContDiffOn.sum fun k _ => (D.contDiffOn_resolvent_entry S n i k).mul contDiffOn_const

private theorem contDiff_qf {n : Type*} [Fintype n] (B : Matrix n n ℝ) :
    ContDiff ℝ ⊤ (fun v : n → ℝ => qf B v) := by
  simp only [qf_def, dotProduct, mulVec]
  fun_prop

/-- `G(λ) = (θ^OR_S(λ) − θ^LS_S)ᵀ Σ_SS (θ^OR_S(λ) − θ^LS_S)`. -/
def Gpath (S : Finset ι) (lam : ℝ) : ℝ := qf (bSS D.Sig S) (D.thetaORSS S lam - D.thetaLSS S)

theorem Gpath_def (S : Finset ι) (lam : ℝ) :
    D.Gpath S lam = qf (bSS D.Sig S) (D.thetaORSS S lam - D.thetaLSS S) := (rfl)

/-- `Q(λ) = (θ^OR_S(λ)ᵀ H⁻¹_SS θ^OR_S(λ))²`. -/
def Qpath (S : Finset ι) (lam : ℝ) : ℝ := (qf (bSS D.K S) (D.thetaORSS S lam)) ^ 2

theorem Qpath_def (S : Finset ι) (lam : ℝ) :
    D.Qpath S lam = (qf (bSS D.K S) (D.thetaORSS S lam)) ^ 2 := (rfl)

/-- `R_{S,τ}(λ) = G(λ) + τ² Q(λ)`. -/
def Rpath (S : Finset ι) (τ lam : ℝ) : ℝ := D.Gpath S lam + τ ^ 2 * D.Qpath S lam

theorem Rpath_def (S : Finset ι) (τ lam : ℝ) :
    D.Rpath S τ lam = D.Gpath S lam + τ ^ 2 * D.Qpath S lam := (rfl)

private theorem contDiffOn_Gpath (S : Finset ι) : ContDiffOn ℝ 2 (D.Gpath S) (Ioi 0) := by
  have : D.Gpath S = (fun v => qf (bSS D.Sig S) (v - D.thetaLSS S)) ∘ D.thetaORSS S := by
    funext μ; rfl
  rw [this]
  exact ((contDiff_qf _).comp (contDiff_id.sub contDiff_const)).of_le le_top
    |>.comp_contDiffOn (D.contDiffOn_thetaORSS S 2)

private theorem contDiffOn_Qpath (S : Finset ι) : ContDiffOn ℝ 2 (D.Qpath S) (Ioi 0) := by
  have : D.Qpath S = (fun v => (qf (bSS D.K S) v) ^ 2) ∘ D.thetaORSS S := by
    funext μ; rfl
  rw [this]
  exact ((contDiff_qf _).pow 2).of_le le_top |>.comp_contDiffOn (D.contDiffOn_thetaORSS S 2)

private theorem hasDerivAt_qf {n : Type*} [Fintype n] {B : Matrix n n ℝ} (hB : B.IsSymm)
    {v : ℝ → n → ℝ} {v' : n → ℝ} {x : ℝ} (hv : HasDerivAt v v' x) :
    HasDerivAt (fun μ => qf B (v μ)) (2 * (v x ⬝ᵥ (B *ᵥ v'))) x := by
  have hvi : ∀ i, HasDerivAt (fun μ => v μ i) (v' i) x := hasDerivAt_pi.1 hv
  have h : HasDerivAt (fun μ => ∑ i, v μ i * ∑ j, B i j * v μ j)
      (∑ i, (v' i * ∑ j, B i j * v x j + v x i * ∑ j, B i j * v' j)) x :=
    HasDerivAt.fun_sum fun i _ => (hvi i).mul
      (HasDerivAt.fun_sum fun j _ => (hvi j).const_mul _)
  have e1 : (fun μ => qf B (v μ)) = fun μ => ∑ i, v μ i * ∑ j, B i j * v μ j := by
    funext μ; rw [qf_def]; rfl
  have e2 : (∑ i, (v' i * ∑ j, B i j * v x j + v x i * ∑ j, B i j * v' j)) =
      v' ⬝ᵥ (B *ᵥ v x) + v x ⬝ᵥ (B *ᵥ v') := by
    rw [Finset.sum_add_distrib]; rfl
  rw [e1]
  convert h using 1
  rw [e2, dotProduct_mulVec_comm hB v' (v x)]
  ring

private theorem hasDerivAt_thetaORSS (S : Finset ι) {lam : ℝ} (hlam : 0 < lam) :
    HasDerivAt (D.thetaORSS S)
      (-((bSS D.Sig S + lam • (1 : Matrix S S ℝ))⁻¹ *ᵥ D.thetaORSS S lam)) lam := by
  refine hasDerivAt_pi.2 fun i => ?_
  have e : (fun μ => D.thetaORSS S μ i) = fun μ =>
      ∑ k, (bSS D.Sig S + μ • (1 : Matrix S S ℝ))⁻¹ i k * D.SigSy S k := by
    funext μ; rw [thetaORSS_def]; rfl
  rw [e]
  convert HasDerivAt.fun_sum (u := Finset.univ) fun k _ =>
    (D.hasDerivAt_resolvent_entry S hlam i k).mul_const (D.SigSy S k) using 1
  rw [thetaORSS_def, mulVec_mulVec]
  simp [mulVec, dotProduct, Finset.sum_neg_distrib]

/-- `G'(λ) = 2 λ θ^OR_S(λ)ᵀ (Σ_SS + λ I)⁻¹ θ^OR_S(λ)`. -/
private theorem hasDerivAt_Gpath (S : Finset ι) {lam : ℝ} (hlam : 0 < lam) :
    HasDerivAt (D.Gpath S)
      (2 * lam * qf (bSS D.Sig S + lam • (1 : Matrix S S ℝ))⁻¹ (D.thetaORSS S lam)) lam := by
  have h := hasDerivAt_qf (bSS_isSymm D.Sig_isSymm S)
    ((D.hasDerivAt_thetaORSS S hlam).sub_const (D.thetaLSS S))
  have e : D.Gpath S = fun μ => qf (bSS D.Sig S) (D.thetaORSS S μ - D.thetaLSS S) := rfl
  rw [e]
  convert h using 1
  rw [dotProduct_mulVec_comm (bSS_isSymm D.Sig_isSymm S), D.thetaORSS_sub_thetaLSS S hlam.le,
    qf_def]
  simp only [neg_dotProduct, dotProduct_neg, dotProduct_smul, smul_eq_mul]
  rw [dotProduct_comm]
  ring

/-- Mean value form on an unordered interval: `f b − f a = f'(ξ) (b − a)` for some
`ξ ∈ [a, b]` (either order). -/
private theorem exists_mem_uIcc_sub_eq_mul {f f' : ℝ → ℝ} {a b : ℝ}
    (hf : ∀ x ∈ uIcc a b, HasDerivAt f (f' x) x) :
    ∃ ξ ∈ uIcc a b, f b - f a = f' ξ * (b - a) := by
  rcases lt_trichotomy a b with hab | rfl | hba
  · have hc : ContinuousOn f (Icc a b) := fun x hx =>
      (hf x (Icc_subset_uIcc hx)).continuousAt.continuousWithinAt
    obtain ⟨ξ, hξ, h⟩ := exists_hasDerivAt_eq_slope f f' hab hc
      (fun x hx => hf x (Icc_subset_uIcc (Ioo_subset_Icc_self hx)))
    refine ⟨ξ, Icc_subset_uIcc (Ioo_subset_Icc_self hξ), ?_⟩
    rw [h, div_mul_cancel₀ _ (sub_ne_zero.2 hab.ne')]
  · exact ⟨a, left_mem_uIcc, by ring⟩
  · have hc : ContinuousOn f (Icc b a) := fun x hx =>
      (hf x (Icc_subset_uIcc' hx)).continuousAt.continuousWithinAt
    obtain ⟨ξ, hξ, h⟩ := exists_hasDerivAt_eq_slope f f' hba hc
      (fun x hx => hf x (Icc_subset_uIcc' (Ioo_subset_Icc_self hx)))
    refine ⟨ξ, Icc_subset_uIcc' (Ioo_subset_Icc_self hξ), ?_⟩
    rw [h, ← neg_sub a b, mul_neg, div_mul_cancel₀ _ (sub_ne_zero.2 hba.ne')]
    ring

/-- The algebraic slope identity behind `hasDerivAt_implicit`: if `λ*` satisfies the first-order
condition `g'(λ*(s)) + s² q'(λ*(s)) = 0` at `s = τ` and `s = x`, and the mean value theorem for
`μ ↦ g'(μ) + x² q'(μ)` between `λ*(τ)` and `λ*(x)` gives the slope `c ≠ 0`, then
`(λ*(x) − λ*(τ))/(x − τ) = −(x + τ) q'(λ*(τ))/c`. -/
private theorem slope_eq_of_foc {lamStar g' q' : ℝ → ℝ} {τ x c : ℝ} (hxτ : x ≠ τ) (hc : c ≠ 0)
    (hfx : g' (lamStar x) + x ^ 2 * q' (lamStar x) = 0)
    (hfτ : g' (lamStar τ) + τ ^ 2 * q' (lamStar τ) = 0)
    (hmvt : (g' (lamStar x) + x ^ 2 * q' (lamStar x)) -
        (g' (lamStar τ) + x ^ 2 * q' (lamStar τ)) = c * (lamStar x - lamStar τ)) :
    slope lamStar τ x = -((x + τ) * q' (lamStar τ)) / c := by
  rw [slope_def_field, div_eq_div_iff (sub_ne_zero.2 hxτ) hc]
  linear_combination -hmvt + hfx - hfτ

private theorem hasDerivAt_implicit {g q : ℝ → ℝ} (hg : ContDiffOn ℝ 2 g (Ioi 0))
    (hq : ContDiffOn ℝ 2 q (Ioi 0)) {I : Set ℝ} (hI : IsOpen I) {lamStar : ℝ → ℝ}
    (hcont : ContinuousOn lamStar I) (hpos : ∀ τ ∈ I, 0 < lamStar τ)
    (hfoc : ∀ τ ∈ I, deriv g (lamStar τ) + τ ^ 2 * deriv q (lamStar τ) = 0) {τ : ℝ}
    (hτ : τ ∈ I)
    (hsoc : 0 < deriv (deriv g) (lamStar τ) + τ ^ 2 * deriv (deriv q) (lamStar τ)) :
    HasDerivAt lamStar (-((τ + τ) * deriv q (lamStar τ)) /
      (deriv (deriv g) (lamStar τ) + τ ^ 2 * deriv (deriv q) (lamStar τ))) τ := by
  have hU : IsOpen (Ioi (0 : ℝ)) := isOpen_Ioi
  have hg1 : ContDiffOn ℝ 1 (deriv g) (Ioi 0) := hg.deriv_of_isOpen hU (by norm_num)
  have hq1 : ContDiffOn ℝ 1 (deriv q) (Ioi 0) := hq.deriv_of_isOpen hU (by norm_num)
  have hg2 : ContinuousOn (deriv (deriv g)) (Ioi 0) :=
    (hg1.deriv_of_isOpen hU (m := 0) (by norm_num)).continuousOn
  have hq2 : ContinuousOn (deriv (deriv q)) (Ioi 0) :=
    (hq1.deriv_of_isOpen hU (m := 0) (by norm_num)).continuousOn
  have hdg : ∀ μ ∈ Ioi (0 : ℝ), HasDerivAt (deriv g) (deriv (deriv g) μ) μ := fun μ hμ =>
    ((hg1.differentiableOn one_ne_zero) μ hμ).differentiableAt (hU.mem_nhds hμ) |>.hasDerivAt
  have hdq : ∀ μ ∈ Ioi (0 : ℝ), HasDerivAt (deriv q) (deriv (deriv q) μ) μ := fun μ hμ =>
    ((hq1.differentiableOn one_ne_zero) μ hμ).differentiableAt (hU.mem_nhds hμ) |>.hasDerivAt
  set l := lamStar τ with hl
  have hl0 : 0 < l := hpos τ hτ
  set F₂ : ℝ × ℝ → ℝ := fun p => deriv (deriv g) p.2 + p.1 ^ 2 * deriv (deriv q) p.2
  have hF₂ : ContinuousAt F₂ (τ, l) := by
    have h1 : ContinuousAt (fun p : ℝ × ℝ => deriv (deriv g) p.2) (τ, l) :=
      ContinuousAt.comp (g := deriv (deriv g)) (f := Prod.snd) (x := (τ, l))
        (hg2.continuousAt (hU.mem_nhds hl0)) continuousAt_snd
    have h2 : ContinuousAt (fun p : ℝ × ℝ => deriv (deriv q) p.2) (τ, l) :=
      ContinuousAt.comp (g := deriv (deriv q)) (f := Prod.snd) (x := (τ, l))
        (hq2.continuousAt (hU.mem_nhds hl0)) continuousAt_snd
    exact h1.add ((continuousAt_fst.pow 2).mul h2)
  set H : ℝ × ℝ → ℝ := fun p => -((p.1 + τ) * deriv q l) / F₂ p
  have hH : ContinuousAt H (τ, l) :=
    ((continuousAt_fst.add continuousAt_const).mul continuousAt_const).neg.div hF₂ hsoc.ne'
  -- the claimed derivative is `H (τ, l)` by definition of `H` (a `set` abbreviation)
  change HasDerivAt lamStar (H (τ, l)) τ
  rw [hasDerivAt_iff_tendsto_slope, Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  have hev : ∀ᶠ p in 𝓝 (τ, l), 0 < F₂ p ∧ dist (H p) (H (τ, l)) < ε :=
    (hF₂.eventually (lt_mem_nhds hsoc)).and (hH.eventually (Metric.ball_mem_nhds _ hε))
  obtain ⟨δ₁, hδ₁, h₁⟩ := Metric.eventually_nhds_iff.mp hev
  obtain ⟨δ₂, hδ₂, h₂⟩ :=
    Metric.continuousAt_iff.mp (hcont.continuousAt (hI.mem_nhds hτ)) δ₁ hδ₁
  obtain ⟨δ₃, hδ₃, h₃⟩ := Metric.isOpen_iff.mp hI τ hτ
  refine ⟨min δ₁ (min δ₂ δ₃), lt_min hδ₁ (lt_min hδ₂ hδ₃), fun x hx hxd => ?_⟩
  have hxτ : x ≠ τ := hx
  have hxI : x ∈ I := h₃ (lt_of_lt_of_le hxd ((min_le_right _ _).trans (min_le_right _ _)))
  have hxd1 : dist x τ < δ₁ := lt_of_lt_of_le hxd (min_le_left _ _)
  have hb := h₂ (lt_of_lt_of_le hxd ((min_le_right _ _).trans (min_le_left _ _)))
  set b := lamStar x
  have hb0 : 0 < b := hpos x hxI
  -- mean value theorem for `μ ↦ g'(μ) + x² q'(μ)` between `l` and `b`
  obtain ⟨ξ, hξ, hmvt⟩ := exists_mem_uIcc_sub_eq_mul
    (f := fun μ => deriv g μ + x ^ 2 * deriv q μ)
    (f' := fun μ => deriv (deriv g) μ + x ^ 2 * deriv (deriv q) μ) (a := l) (b := b)
    (fun μ hμ => by
      have hμ0 : 0 < μ := lt_of_lt_of_le (lt_min hl0 hb0) hμ.1
      exact (hdg μ hμ0).add ((hdq μ hμ0).const_mul _))
  have hfb := hfoc x hxI
  have hfl := hfoc τ hτ
  have hξl : dist (x, ξ) (τ, l) < δ₁ := by
    rw [Prod.dist_eq, max_lt_iff]
    refine ⟨hxd1, lt_of_le_of_lt ?_ hb⟩
    rw [Real.dist_eq, Real.dist_eq]
    exact abs_sub_left_of_mem_uIcc hξ
  obtain ⟨hpos₂, hdist⟩ := h₁ hξl
  have hslope : slope lamStar τ x = H (x, ξ) :=
    slope_eq_of_foc (g' := deriv g) (q' := deriv q) hxτ hpos₂.ne' hfb hfl hmvt
  rw [hslope]
  exact hdist

/-- `Φ(S, λ) = σ² + L_pred(S) + G(λ) + Q(λ)`: the paper's `R_S(λ) = G(λ) + Q(λ)` differs from
`MSE_strat(θ^OR(S, λ))` only by constants independent of `λ`. -/
theorem Phi_eq_Gpath_add_Qpath (S : Finset ι) (lam : ℝ) :
    D.Phi S lam = D.sigmaSq + D.Lpred S + D.Gpath S lam + D.Qpath S lam := by
  rw [Phi_def, thetaORS_def, mse0_extend, gammaObj_def, Gpath_def, Qpath_def]
  ring

/-- The bracket `f(μ)` in the proof of Proposition B.6, with `Φ(S, μ) − Φ(S, 0) = μ f(μ)`
(`ridgeBracket_spec`). -/
private def ridgeBracket (S : Finset ι) (μ : ℝ) : ℝ :=
  μ * (((bSS D.Sig S)⁻¹ *ᵥ D.thetaORSS S μ) ⬝ᵥ D.thetaORSS S μ) -
    (qf (bSS D.K S) (D.thetaORSS S μ) + qf (bSS D.K S) (D.thetaLSS S)) *
      (2 * (D.thetaORSS S μ ⬝ᵥ (bSS D.K S *ᵥ ((bSS D.Sig S)⁻¹ *ᵥ D.thetaORSS S μ))) +
        μ * qf (bSS D.K S) ((bSS D.Sig S)⁻¹ *ᵥ D.thetaORSS S μ))

/-- `Φ(S, μ) − Φ(S, 0) = μ f(μ)` along the ridge path. -/
private theorem ridgeBracket_spec (S : Finset ι) {μ : ℝ} (hμ : 0 ≤ μ) :
    D.Phi S μ - D.Phi S 0 = μ * D.ridgeBracket S μ := by
  have hθ0 : D.thetaORSS S 0 = D.thetaLSS S :=
    (D.eq_thetaORSS_of_normal S le_rfl (by simp)).symm
  set A := bSS D.Sig S
  set K := bSS D.K S
  set t := D.thetaLSS S
  have hAu := D.bSS_Sig_det_isUnit S
  set θ := D.thetaORSS S μ
  set w := A⁻¹ *ᵥ θ
  have hdiff : θ - t = -(μ • w) := by
    have h1 := congrArg (fun v => A⁻¹ *ᵥ v) (D.thetaORSS_sub_thetaLSS S hμ)
    rw [mulVec_mulVec, nonsing_inv_mul _ hAu, one_mulVec, mulVec_neg, mulVec_smul] at h1
    exact h1
  have ht' : t = θ + μ • w := by
    rw [eq_comm, ← sub_eq_zero, show θ + μ • w - t = (θ - t) + μ • w by abel, hdiff,
      neg_add_cancel]
  have hAw : A *ᵥ w = θ := by
    simp only [w]; rw [mulVec_mulVec, mul_nonsing_inv _ hAu, one_mulVec]
  have hG : qf A (θ - t) = μ ^ 2 * (w ⬝ᵥ θ) := by
    rw [hdiff, qf_neg, qf_smul, qf_def, hAw]
  have hq : qf K t = qf K θ + 2 * μ * (θ ⬝ᵥ (K *ᵥ w)) + μ ^ 2 * qf K w := by
    conv_lhs => rw [ht']
    exact qf_add_smul (bSS_isSymm D.K_isSymm S) θ w μ
  rw [D.Phi_eq_Gpath_add_Qpath, D.Phi_eq_Gpath_add_Qpath, Gpath_def, Gpath_def, Qpath_def,
    Qpath_def, hθ0, sub_self, qf_zero_right]
  -- fold the unfolded path functions back into the `set` names `A`, `K`, `t`, `θ`
  change D.sigmaSq + D.Lpred S + qf A (θ - t) + (qf K θ) ^ 2 -
    (D.sigmaSq + D.Lpred S + 0 + (qf K t) ^ 2) = μ * D.ridgeBracket S μ
  rw [hG, ridgeBracket]
  -- fold `A⁻¹ *ᵥ θ` into `w`
  change _ = μ * (μ * (w ⬝ᵥ θ) - (qf K θ + qf K t) * (2 * (θ ⬝ᵥ (K *ᵥ w)) + μ * qf K w))
  linear_combination (-(qf K θ + qf K t)) * hq

/-- The bracket `f` is continuous at `0`. -/
private theorem continuousAt_ridgeBracket (S : Finset ι) : ContinuousAt (D.ridgeBracket S) 0 := by
  have hΨ : Continuous (fun p : ℝ × (S → ℝ) => p.1 * (((bSS D.Sig S)⁻¹ *ᵥ p.2) ⬝ᵥ p.2) -
      (qf (bSS D.K S) p.2 + qf (bSS D.K S) (D.thetaLSS S)) *
        (2 * (p.2 ⬝ᵥ (bSS D.K S *ᵥ ((bSS D.Sig S)⁻¹ *ᵥ p.2))) +
          p.1 * qf (bSS D.K S) ((bSS D.Sig S)⁻¹ *ᵥ p.2))) := by
    simp only [qf_def]
    fun_prop
  exact hΨ.continuousAt.comp (f := fun μ => (μ, D.thetaORSS S μ))
    (continuousAt_id.prodMk (D.continuousAt_thetaORSS S le_rfl))

/-- **Proposition B.6** (infinitesimal ridge improves strategic MSE). If
`θ^LS_Sᵀ H⁻¹_SS Σ_SS⁻¹ θ^LS_S > 0`, then there is `λ₀ > 0` such that
`MSE_strat(θ^OR(S, λ)) < MSE_strat(θ^OR(S, 0))` for all `λ ∈ (0, λ₀)`. -/
theorem propB6_infinitesimal_ridge (S : Finset ι)
    (h : 0 < D.thetaLSS S ⬝ᵥ (bSS D.K S *ᵥ ((bSS D.Sig S)⁻¹ *ᵥ D.thetaLSS S))) :
    ∃ lam0 : ℝ, 0 < lam0 ∧ ∀ lam ∈ Set.Ioo 0 lam0, D.Phi S lam < D.Phi S 0 := by
  have hθ0 : D.thetaORSS S 0 = D.thetaLSS S :=
    (D.eq_thetaORSS_of_normal S le_rfl (by simp)).symm
  have ht : D.thetaLSS S ≠ 0 := by
    rintro ht; rw [ht, mulVec_zero, mulVec_zero, dotProduct_zero] at h; exact lt_irrefl _ h
  have hq0 : 0 < qf (bSS D.K S) (D.thetaLSS S) := qf_pos (bSS_posDef D.K_posDef S) ht
  -- `f(0) = −4 (θ^LSᵀ K θ^LS) (θ^LSᵀ K Σ_SS⁻¹ θ^LS) < 0`
  have hf0 : D.ridgeBracket S 0 < 0 := by
    have : D.ridgeBracket S 0 = -(4 * qf (bSS D.K S) (D.thetaLSS S) *
        (D.thetaLSS S ⬝ᵥ (bSS D.K S *ᵥ ((bSS D.Sig S)⁻¹ *ᵥ D.thetaLSS S)))) := by
      rw [ridgeBracket, hθ0]; ring
    rw [this]
    have := mul_pos hq0 h
    linarith
  obtain ⟨ε, hε, hεf⟩ := Metric.eventually_nhds_iff.mp
    ((D.continuousAt_ridgeBracket S).eventually (gt_mem_nhds hf0))
  refine ⟨ε, hε, fun μ hμ => ?_⟩
  have hμf : D.ridgeBracket S μ < 0 :=
    hεf (by rw [Real.dist_eq, sub_zero, abs_of_pos hμ.1]; exact hμ.2)
  have := D.ridgeBracket_spec S hμ.1.le
  nlinarith [hμ.1]

private theorem differentiableAt_Gpath (S : Finset ι) {μ : ℝ} (hμ : 0 < μ) :
    DifferentiableAt ℝ (D.Gpath S) μ :=
  ((D.contDiffOn_Gpath S).differentiableOn two_ne_zero μ hμ).differentiableAt
    (isOpen_Ioi.mem_nhds hμ)

private theorem differentiableAt_Qpath (S : Finset ι) {μ : ℝ} (hμ : 0 < μ) :
    DifferentiableAt ℝ (D.Qpath S) μ :=
  ((D.contDiffOn_Qpath S).differentiableOn two_ne_zero μ hμ).differentiableAt
    (isOpen_Ioi.mem_nhds hμ)

private theorem deriv_Rpath (S : Finset ι) (τ : ℝ) {μ : ℝ} (hμ : 0 < μ) :
    deriv (D.Rpath S τ) μ = deriv (D.Gpath S) μ + τ ^ 2 * deriv (D.Qpath S) μ := by
  have e : D.Rpath S τ = fun μ => D.Gpath S μ + τ ^ 2 * D.Qpath S μ := rfl
  rw [e, deriv_fun_add (D.differentiableAt_Gpath S hμ)
    ((D.differentiableAt_Qpath S hμ).const_mul _),
    deriv_const_mul _ (D.differentiableAt_Qpath S hμ)]

private theorem deriv_deriv_Rpath (S : Finset ι) (τ : ℝ) {μ : ℝ} (hμ : 0 < μ) :
    deriv (deriv (D.Rpath S τ)) μ =
      deriv (deriv (D.Gpath S)) μ + τ ^ 2 * deriv (deriv (D.Qpath S)) μ := by
  have heq : deriv (D.Rpath S τ) =ᶠ[𝓝 μ]
      fun ν => deriv (D.Gpath S) ν + τ ^ 2 * deriv (D.Qpath S) ν :=
    Filter.eventually_of_mem (isOpen_Ioi.mem_nhds (Set.mem_Ioi.mpr hμ)) fun ν hν =>
      D.deriv_Rpath S τ (Set.mem_Ioi.mp hν)
  have hG : DifferentiableAt ℝ (deriv (D.Gpath S)) μ :=
    (((D.contDiffOn_Gpath S).deriv_of_isOpen isOpen_Ioi (m := 1) (by norm_num)).differentiableOn
      one_ne_zero μ hμ).differentiableAt (isOpen_Ioi.mem_nhds hμ)
  have hQ : DifferentiableAt ℝ (deriv (D.Qpath S)) μ :=
    (((D.contDiffOn_Qpath S).deriv_of_isOpen isOpen_Ioi (m := 1) (by norm_num)).differentiableOn
      one_ne_zero μ hμ).differentiableAt (isOpen_Ioi.mem_nhds hμ)
  rw [heq.deriv_eq, deriv_fun_add hG (hQ.const_mul _), deriv_const_mul _ hQ]

/-- **Proposition B.7** (scaling inverse-cost intensity increases the locally optimal ridge
level). Scaling `H⁻¹_SS ↦ τ H⁻¹_SS` turns the path risk into `R_{S,τ}(λ) = G(λ) + τ² Q(λ)`.
Suppose that for every `τ` in an open set `I ⊆ (0, ∞)`, `R_{S,τ}` has a minimiser
`λ*(τ) ∈ (0, ∞)` over `[0, ∞)` which is strict in the sense `R'_{S,τ}(λ*(τ)) = 0`,
`R''_{S,τ}(λ*(τ)) > 0`. Then `λ*` is differentiable on `I` with `dλ*/dτ > 0`.

The hypothesis `ContinuousOn lamStar I` is an additional hypothesis, see README Formalization
Notes: without continuity a measurable selection of minimisers can jump when two global
minimisers exchange. The global minimality hypothesis `_hmin` (the paper's "finite interior
minimiser") is part of the paper's statement but is not needed by the proof. -/
theorem propB7_lambda_increasing (S : Finset ι) (I : Set ℝ) (hI : IsOpen I)
    (hIpos : I ⊆ Set.Ioi 0) (lamStar : ℝ → ℝ) (hpos : ∀ τ ∈ I, 0 < lamStar τ)
    (_hmin : ∀ τ ∈ I, IsMinOn (D.Rpath S τ) (Set.Ici 0) (lamStar τ))
    (hfoc : ∀ τ ∈ I, deriv (D.Rpath S τ) (lamStar τ) = 0)
    (hsoc : ∀ τ ∈ I, 0 < deriv (deriv (D.Rpath S τ)) (lamStar τ))
    (hcont : ContinuousOn lamStar I) :
    ∀ τ ∈ I, ∃ L, 0 < L ∧ HasDerivAt lamStar L τ := by
  intro τ hτ
  have hτ0 : 0 < τ := hIpos hτ
  have hl0 := hpos τ hτ
  have hfoc' : ∀ τ ∈ I, deriv (D.Gpath S) (lamStar τ) +
      τ ^ 2 * deriv (D.Qpath S) (lamStar τ) = 0 := fun τ hτ => by
    rw [← D.deriv_Rpath S τ (hpos τ hτ)]; exact hfoc τ hτ
  have hsoc' := hsoc τ hτ
  rw [D.deriv_deriv_Rpath S τ hl0] at hsoc'
  refine ⟨_, ?_, hasDerivAt_implicit (D.contDiffOn_Gpath S) (D.contDiffOn_Qpath S) hI hcont
    hpos hfoc' hτ hsoc'⟩
  -- the ridge path does not vanish at `λ*(τ)`
  have hθ : D.thetaORSS S (lamStar τ) ≠ 0 := by
    intro h0
    have hc : D.SigSy S = 0 := by
      have h := D.bSS_Sig_add_mulVec_thetaORSS S hl0.le
      rw [bSS_Sig_mulVec_thetaLSS, h0, mulVec_zero] at h
      exact h.symm
    have hconst : D.Rpath S τ = fun _ => D.Rpath S τ 0 := by
      funext μ
      simp only [Rpath_def, Gpath_def, Qpath_def, thetaORSS_def, hc, mulVec_zero]
    have := hsoc τ hτ
    rw [hconst] at this
    simp at this
  -- `G'(λ*) > 0`, hence `Q'(λ*) < 0` by the first-order condition
  have hG' : 0 < deriv (D.Gpath S) (lamStar τ) := by
    rw [(D.hasDerivAt_Gpath S hl0).deriv]
    have := qf_pos (D.bSS_Sig_add_posDef S hl0.le).inv hθ
    positivity
  have hQ' : deriv (D.Qpath S) (lamStar τ) < 0 := by
    have := hfoc' τ hτ
    nlinarith [pow_pos hτ0 2]
  apply div_pos _ hsoc'
  nlinarith

end StratData

end Papers.arxiv_2606_18867
