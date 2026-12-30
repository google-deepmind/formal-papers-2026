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

public import Papers.quantum_learning_and_measurement.BandClosure
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
public import Mathlib.Analysis.InnerProductSpace.Calculus

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-! A reference-trajectory energy estimate. Absolutely continuous paths,
bounded slopes and almost-everywhere equations suffice. The generator is
K - z G. For the physical convention K = -iH and z = ix. -/
noncomputable section
open Complex Real Filter Set Metric Topology Asymptotics
namespace QuantumLearning.Band
open MeasureTheory
open scoped InnerProductSpace

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
/-- The underlying real inner product obtained by taking the real part. -/
local instance realSpace : InnerProductSpace ℝ V := InnerProductSpace.rclikeToReal ℂ V

omit [InnerProductSpace ℂ V] in
lemma ac_norm_sq {u : ℝ → V} {a b : ℝ} (h : AbsolutelyContinuousOnInterval u a b) :
    AbsolutelyContinuousOnInterval (fun t => ‖u t‖^2) a b := by
  have hm := lipschitzWith_one_norm.comp_absolutelyContinuousOnInterval h
  exact (show (fun t => ‖u t‖^2) = (Norm.norm ∘ u) * (Norm.norm ∘ u) by
    ext t
    simp [sq]) ▸ (hm.mul hm)

lemma ac_bound {u v : ℝ → ℝ} {a b : ℝ}
    (h : AbsolutelyContinuousOnInterval u a b) (hab : a ≤ b)
    (hv : IntervalIntegrable v volume a b)
    (hle : ∀ᵐ t ∂volume.restrict (Icc a b), deriv u t ≤ v t) :
    u b - u a ≤ ∫ t in a..b, v t := by
  rw [← h.integral_deriv_eq_sub]
  exact intervalIntegral.integral_mono_ae_restrict hab h.intervalIntegrable_deriv hv hle

lemma real_inner_bound (v w : V) : ⟪v,w⟫_ℝ ≤ ‖v‖*‖w‖ :=
  (le_abs_self _).trans (norm_inner_le_norm (𝕜 := ℝ) v w)

/-- Fields of `Dynamics` for the companion construction: `T`, `T0`, `K`, `G`, `A`, `M`, `M0`,
`coeff`. -/
structure Dynamics (V : Type*) [NormedAddCommGroup V] [InnerProductSpace ℂ V] where
  /-- `Dynamics.T` has type `ℝ`. -/
  T : ℝ
  /-- `Dynamics.T0` has type `0 ≤ T`. -/
  T0 : 0 ≤ T
  /-- `Dynamics.K` has type `ℝ → V →L[ℂ] V`. -/
  K : ℝ → V →L[ℂ] V
  /-- `Dynamics.G` has type `ℝ → V →L[ℂ] V`. -/
  G : ℝ → V →L[ℂ] V
  /-- `Dynamics.A` has type `ℝ → V →L[ℂ] V`. -/
  A : ℝ → V →L[ℂ] V
  /-- `Dynamics.M` has type `ℝ`. -/
  M : ℝ
  /-- `Dynamics.M0` has type `0 ≤ M`. -/
  M0 : 0 ≤ M
  /-- `Dynamics.coeff` in the companion construction. -/
  coeff : ∀ᵐ t ∂volume.restrict (Icc 0 T), (‖G t‖ ≤ M) ∧
    (∀ v, (⟪v,K t v⟫_ℂ).re = 0) ∧ (∀ v, ⟪v,G t v⟫_ℂ = ↑(‖A t v‖^2 : ℝ))

namespace Dynamics

variable (D : Dynamics V)

/-- Physical frequency x corresponds to z = i x. -/
def gen (z : ℂ) (t : ℝ) := D.K t - z • D.G t

lemma gen_apply (z : ℂ) (t : ℝ) (v : V) :
    D.gen z t v = D.K t v - z • D.G t v := rfl

lemma gen_sub (z w : ℂ) (t : ℝ) (v : V) :
    D.gen w t v - D.gen z t v = (z-w) • D.G t v := by
  rw [gen_apply,gen_apply,sub_smul]
  abel

lemma dissipative :
    ∀ᵐ t ∂volume.restrict (Icc 0 D.T), ∀ z : ℂ, ∀ v : V,
    ⟪v,D.gen z t v⟫_ℝ = -z.re * ‖D.A t v‖^2 := by
  filter_upwards [D.coeff] with t hc z v
  rw [real_inner_eq_re_inner ℂ,gen_apply,inner_sub_right,inner_smul_right,
    hc.2.2 v,RCLike.re_to_complex,sub_re,hc.2.1,mul_re,ofReal_re,ofReal_im]
  simp

/-- A family of solutions with a common initial unit vector.
No regularity in the complex parameter is assumed. -/
structure Solution (ψ : ℂ → ℝ → V) (u : V) : Prop where
  /-- `Solution.unit` has type `‖u‖ = 1`. -/
  unit : ‖u‖ = 1
  /-- `Solution.start` has type `∀ z : ℂ, 0 ≤ z.re → ψ z 0 = u`. -/
  start : ∀ z : ℂ, 0 ≤ z.re → ψ z 0 = u
  /-- `Solution.ac` has type `∀ z : ℂ, 0 ≤ z.re → AbsolutelyContinuousOnInterval (ψ z) 0 D.T`.
  -/
  ac : ∀ z : ℂ, 0 ≤ z.re → AbsolutelyContinuousOnInterval (ψ z) 0 D.T
  /-- `Solution.ode` in the companion construction. -/
  ode : ∀ z : ℂ, 0 ≤ z.re → ∀ᵐ t ∂volume.restrict (Icc 0 D.T),
    HasDerivAt (ψ z) (D.gen z t (ψ z t)) t

/-- The omitted driving vector K e - e' equals A† w in weak form,
with G = A† A. The phase -i is absorbed into w. -/
structure Reference (e w : ℝ → V) (u : V) : Prop where
  /-- `Reference.start` has type `e 0 = u`. -/
  start : e 0 = u
  /-- `Reference.unit` has type `∀ t ∈ Icc 0 D.T, ‖e t‖ = 1`. -/
  unit : ∀ t ∈ Icc 0 D.T, ‖e t‖ = 1
  /-- `Reference.ac` has type `AbsolutelyContinuousOnInterval e 0 D.T`. -/
  ac : AbsolutelyContinuousOnInterval e 0 D.T
  /-- `Reference.cost` has type `IntervalIntegrable (fun t => ‖w t‖^2) volume 0 D.T`. -/
  cost : IntervalIntegrable (fun t => ‖w t‖^2) volume 0 D.T
  /-- `Reference.data` in the companion construction. -/
  data : ∀ᵐ t ∂volume.restrict (Icc 0 D.T), D.G t (e t) = 0 ∧ D.A t (e t) = 0 ∧
    ∃ v : V, HasDerivAt e v t ∧ ∀ h : V, ⟪h,D.K t (e t) - v⟫_ℂ = ⟪D.A t h,w t⟫_ℂ

/-- `cost` is given by `∫ t in (0:ℝ)..D.T, ‖w t‖^2`. -/
def cost (w : ℝ → V) := ∫ t in (0:ℝ)..D.T, ‖w t‖^2

variable {D} {ψ : ℂ → ℝ → V} {u : V} {e w : ℝ → V}

lemma ac_subinterval {t : ℝ} (ht : t ∈ Icc 0 D.T) {γ : ℝ → V}
    (hc : AbsolutelyContinuousOnInterval γ 0 D.T) :
    AbsolutelyContinuousOnInterval γ 0 t := by
  apply hc.mono
  rw [uIcc_of_le ht.1,uIcc_of_le D.T0]
  exact Icc_subset_Icc_right ht.2

lemma Solution.norm_eq (S : D.Solution ψ u) {z : ℂ} (hz : 0 ≤ z.re) :
    ∀ᵐ t ∂volume.restrict (Icc 0 D.T),
      deriv (fun s => ‖ψ z s‖^2) t = 2 * (-z.re * ‖D.A t (ψ z t)‖^2) := by
  filter_upwards [S.ode z hz,D.dissipative] with t ht hh
  rw [ht.norm_sq.deriv,hh]

theorem Solution.contract (S : D.Solution ψ u) {z : ℂ} (hz : 0 ≤ z.re)
    {t : ℝ} (ht : t ∈ Icc 0 D.T) : ‖ψ z t‖ ≤ 1 := by
  have hb := ac_bound (ac_norm_sq (ac_subinterval ht (S.ac z hz))) ht.1
    (intervalIntegrable_const (c := 0)) (by
      filter_upwards [(S.norm_eq hz).filter_mono (ae_mono
        (Measure.restrict_mono_set _ (Icc_subset_Icc_right ht.2)))] with s he
      rw [he,neg_mul, mul_neg]
      exact neg_nonpos.mpr (by positivity))
  rw [S.start z hz,S.unit,intervalIntegral.integral_const,smul_zero] at hb
  nlinarith

theorem Solution.edge_norm (S : D.Solution ψ u) (x : ℝ) : ‖ψ (edge x) D.T‖ = 1 := by
  have hz := (edge_re x).ge
  have hi := (ac_norm_sq (S.ac _ hz)).integral_deriv_eq_sub
  have eq : (∫ t in (0:ℝ)..D.T, deriv (fun s => ‖ψ (edge x) s‖^2) t) =
      ∫ _t in (0:ℝ)..D.T, (0:ℝ) := by
    apply intervalIntegral.integral_congr_ae
    filter_upwards [ae_restrict_iff' measurableSet_Icc |>.mp (S.norm_eq hz)] with s hs hst
    rw [uIoc_of_le D.T0] at hst
    rw [hs (Ioc_subset_Icc_self hst),edge_re]
    simp
  rw [eq,intervalIntegral.integral_const,smul_zero,S.start _ hz,S.unit] at hi
  nlinarith [norm_nonneg (ψ (edge x) D.T)]

lemma Reference.deviation (F : D.Reference e w u) (S : D.Solution ψ u)
    {y : ℝ} (hy : 0 < y) :
    ∀ᵐ t ∂volume.restrict (Icc 0 D.T),
      deriv (fun s => ‖(ψ ↑y - e) s‖^2) t =
        2 * ( -y * ‖D.A t (ψ ↑y t)‖^2 + ⟪D.A t (ψ ↑y t),w t⟫_ℝ) := by
  filter_upwards [S.ode ↑y hy.le,F.data,D.dissipative] with t ht hf hd
  obtain ⟨hG,hA,v,hv,hf⟩ := hf
  have he : D.gen ↑y t (ψ ↑y t) - v =
      D.gen ↑y t ((ψ ↑y - e) t) + (D.K t (e t) - v) := by
    rw [Pi.sub_apply,map_sub,gen_apply _ _ _ (e t),hG,smul_zero]
    abel
  have ha : D.A t ((ψ ↑y - e) t) = D.A t (ψ ↑y t) := by
    rw [Pi.sub_apply,map_sub,hA,sub_zero]
  rw [(ht.sub hv).norm_sq.deriv,he,inner_add_right,hd,ofReal_re,
    real_inner_eq_re_inner ℂ _ (D.K t (e t) - v),hf,ha,real_inner_eq_re_inner ℂ]

lemma square_complete (a b : V) (y : ℝ) :
    2*y*⟪a,b⟫_ℝ - y^2*‖a‖^2 ≤ ‖b‖^2 := by
  have h := sq_nonneg ‖y • a - b‖
  rw [norm_sub_sq (𝕜 := ℝ),real_inner_smul_left,norm_smul,mul_pow,Real.norm_eq_abs,
    sq_abs,RCLike.re_to_real] at h
  linarith

/-- A finite-y inequality avoiding both a spectral gap and a passage
to the leading term of the strongly damped solution. -/
theorem Reference.potential (F : D.Reference e w u) (S : D.Solution ψ u)
    {y : ℝ} (hy : 0 < y) :
    y * ‖ψ ↑y D.T - e D.T‖^2 + (y/2)*(1-‖ψ ↑y D.T‖^2) ≤ D.cost w := by
  let J (t : ℝ) := y * ‖(ψ ↑y - e) t‖^2 - (y/2) * ‖ψ ↑y t‖^2
  have hz : 0 ≤ (↑y : ℂ).re := hy.le
  have hac : AbsolutelyContinuousOnInterval J 0 D.T :=
    ((ac_norm_sq ((S.ac ↑y hz).sub F.ac)).const_mul y).sub
      ((ac_norm_sq (S.ac ↑y hz)).const_mul (y/2))
  have hle : ∀ᵐ t ∂volume.restrict (Icc 0 D.T), deriv J t ≤ ‖w t‖^2 := by
    filter_upwards [F.deviation S hy,S.norm_eq hz,S.ode ↑y hz,F.data] with t h1 h2 hu he
    obtain ⟨_,_,v,hv,_⟩ := he
    have h3 := (((hu.sub hv).norm_sq.const_mul y).sub (hu.norm_sq.const_mul (y/2))).deriv
    change deriv J t = _ at h3
    rw [← (hu.sub hv).norm_sq.deriv,← hu.norm_sq.deriv,h1,h2,ofReal_re] at h3
    rw [h3]
    linarith only [square_complete (D.A t (ψ ↑y t)) (w t) y]
  have hi := ac_bound hac D.T0 F.cost hle
  change J D.T - J 0 ≤ D.cost w at hi
  simp only [J,Pi.sub_apply,S.start ↑y hz,F.start,sub_self,norm_zero,S.unit] at hi
  linarith only [hi]

theorem Reference.budget (F : D.Reference e w u) (S : D.Solution ψ u)
    {y : ℝ} (hy : 0 < y) :
    y * (1 - (⟪e D.T,ψ ↑y D.T⟫_ℂ).re) + (y/2)*‖ψ ↑y D.T - e D.T‖^2 ≤ D.cost w := by
  have hh := F.potential S hy
  have he := norm_sub_sq (𝕜 := ℂ) (ψ ↑y D.T) (e D.T)
  rw [inner_re_symm,RCLike.re_to_complex,F.unit D.T ⟨D.T0,le_rfl⟩] at he
  linarith only [hh,congrArg (fun a => y*a) he]

theorem Reference.radial (F : D.Reference e w u) (S : D.Solution ψ u) :
    Tendsto (fun y : ℝ => ψ ↑y D.T) atTop (𝓝 (e D.T)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [eventually_gt_atTop (0:ℝ),eventually_gt_atTop (D.cost w / ε^2)] with y hy hv
  have hψ := S.contract (z := ↑y) hy.le (t := D.T) ⟨D.T0,le_rfl⟩
  have h0 : 0 ≤ (y/2)*(1-‖ψ ↑y D.T‖^2) :=
    mul_nonneg (by positivity) (by nlinarith [norm_nonneg (ψ ↑y D.T)])
  have hu := F.potential S hy
  have hl := (div_lt_iff₀ (sq_pos_of_pos hε)).mp hv
  rw [dist_eq_norm]
  exact (sq_lt_sq₀ (norm_nonneg _) hε.le).mp
    (lt_of_mul_lt_mul_left (by linarith only [h0,hu,hl]) hy.le)

end Dynamics
end QuantumLearning.Band
end

end Papers.quantum_learning_and_measurement
