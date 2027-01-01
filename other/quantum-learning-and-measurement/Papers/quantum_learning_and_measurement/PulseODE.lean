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

public import Papers.quantum_learning_and_measurement.PulseSech
public import Papers.quantum_learning_and_measurement.BandFlow
public import Mathlib.Analysis.ODE.ExistUnique

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Finite-time propagators

Linear time-dependent equations with continuous bounded coefficients
have solutions over any compact interval. We obtain this from the local
Picard–Lindelöf theorem by subdivision. The paths can be joined at
switching times. For skew generators their mutual distance is conserved.
-/

noncomputable section
namespace QuantumLearning.Pulse
open Filter Topology Set MeasureTheory Metric
open scoped NNReal InnerProductSpace

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
/-- The underlying real inner product obtained by taking the real part. -/
local instance realSpace : InnerProductSpace ℝ V := InnerProductSpace.rclikeToReal ℂ V

/-- The ODE holds almost everywhere, allowing jumps in the coefficient. -/
structure PathOn (A : ℝ → V →L[ℂ] V) (a b : ℝ) (f : ℝ → V) : Prop where
  /-- `PathOn.lip` has type `∃ K : ℝ≥0, LipschitzOnWith K f (Icc a b)`. -/
  lip : ∃ K : ℝ≥0, LipschitzOnWith K f (Icc a b)
  /-- `PathOn.ode` has type `∀ᵐ t : ℝ, t ∈ Icc a b → HasDerivAt f (A t (f t)) t`. -/
  ode : ∀ᵐ t : ℝ, t ∈ Icc a b → HasDerivAt f (A t (f t)) t

/-- `joinAt` is given by `if t ≤ c then f t else g t`. -/
def joinAt {Y : Type*} (c : ℝ) (f g : ℝ → Y) (t : ℝ) : Y := if t ≤ c then f t else g t

lemma joinAt_left {Y : Type*} {c t : ℝ} (f g : ℝ → Y) (h : t ≤ c) :
    joinAt c f g t = f t := ite_eq_left h

lemma joinAt_right {Y : Type*} {c t : ℝ} {f g : ℝ → Y} (he : f c = g c) (h : c ≤ t) :
    joinAt c f g t = g t := by
  rcases h.eq_or_lt with rfl | h
  · rw [joinAt_left _ _ le_rfl, he]
  · exact ite_eq_right h.not_ge

lemma joinAt_lip {Y : Type*} [MetricSpace Y] {a b c : ℝ} (hab : a ≤ b) (hbc : b ≤ c)
    {f g : ℝ → Y} {K : ℝ≥0} (hf : LipschitzOnWith K f (Icc a b))
    (hg : LipschitzOnWith K g (Icc b c)) (he : f b = g b) :
    LipschitzOnWith K (joinAt b f g) (Icc a c) := by
  have h {s t : ℝ} (hs : s ∈ Icc a c) (ht : t ∈ Icc a c) (hst : s ≤ t) :
      dist (joinAt b f g s) (joinAt b f g t) ≤ (K : ℝ) * dist s t := by
    rcases le_total t b with htb | hbt
    · rw [joinAt_left _ _ (hst.trans htb), joinAt_left _ _ htb]
      exact hf.dist_le_mul s ⟨hs.1, hst.trans htb⟩ t ⟨ht.1, htb⟩
    rcases le_total b s with hbs | hsb
    · rw [joinAt_right he hbs, joinAt_right he hbt]
      exact hg.dist_le_mul s ⟨hbs, hs.2⟩ t ⟨hbt, ht.2⟩
    rw [joinAt_left _ _ hsb, joinAt_right he hbt]
    have h1 := hf.dist_le_mul s ⟨hs.1, hsb⟩ b ⟨hab, le_rfl⟩
    have h2 := hg.dist_le_mul b ⟨le_rfl, hbc⟩ t ⟨hbt, ht.2⟩
    rw [he] at h1
    refine (dist_triangle _ (g b) _).trans ((add_le_add h1 h2).trans ?_)
    rw [← mul_add, Real.dist_eq, Real.dist_eq, Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hsb),
      abs_of_nonpos (sub_nonpos.mpr hbt), abs_of_nonpos (sub_nonpos.mpr hst)]
    exact le_of_eq (by ring)
  apply LipschitzOnWith.of_dist_le_mul
  intro s hs t ht
  rcases le_total s t with hst | hts
  · exact h hs ht hst
  · rw [dist_comm, dist_comm s t]
    exact h ht hs hts

lemma ae_ne_point (b : ℝ) : ∀ᵐ x : ℝ, x ≠ b := by rw [ae_iff]; simp

namespace PathOn
variable {A B : ℝ → V →L[ℂ] V} {a b c : ℝ} {f g : ℝ → V}

lemma ac (h : PathOn A a b f) (hab : a ≤ b) : AbsolutelyContinuousOnInterval f a b := by
  obtain ⟨K, hl⟩ := h.lip
  rw [← uIcc_of_le hab] at hl
  exact hl.absolutelyContinuousOnInterval

lemma join (hf : PathOn A a b f) (hg : PathOn B b c g) (hab : a ≤ b) (hbc : b ≤ c)
    (he : f b = g b) : PathOn (joinAt b A B) a c (joinAt b f g) := by
  obtain ⟨K, hk⟩ := hf.lip
  obtain ⟨L, hl⟩ := hg.lip
  refine ⟨⟨max K L, joinAt_lip hab hbc (hk.weaken (le_max_left _ _))
    (hl.weaken (le_max_right _ _)) he⟩, ?_⟩
  filter_upwards [hf.ode, hg.ode, ae_ne_point b] with t ht ht' hn h
  rcases lt_or_gt_of_ne hn with htb | hbt
  · rw [joinAt_left _ _ htb.le, joinAt_left _ _ htb.le]
    refine (ht ⟨h.1, htb.le⟩).congr_of_eventuallyEq ?_
    filter_upwards [Iio_mem_nhds htb] with s hs using joinAt_left _ _ (le_of_lt hs)
  · rw [joinAt_right he hbt.le, show joinAt b A B t = B t from ite_eq_right hbt.not_ge]
    refine (ht' ⟨hbt.le, h.2⟩).congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds hbt] with s hs using joinAt_right he (le_of_lt hs)

lemma sub (hf : PathOn A a b f) (hg : PathOn A a b g) :
    PathOn A a b (fun t => f t - g t) := by
  obtain ⟨K, hk⟩ := hf.lip
  obtain ⟨L, hl⟩ := hg.lip
  refine ⟨⟨_, hk.sub hl⟩, ?_⟩
  filter_upwards [hf.ode, hg.ode] with t ht ht' h
  rw [map_sub]
  exact (ht h).sub (ht' h)

/-- A continuous coefficient and a classical solution give a Lipschitz
path on a compact time interval. -/
lemma of_derivWithin (hA : Continuous A)
    (h : ∀ t ∈ Icc a b, HasDerivWithinAt f (A t (f t)) (Icc a b) t) : PathOn A a b f := by
  have hc : ContinuousOn f (Icc a b) := HasDerivWithinAt.continuousOn h
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn (hA.continuousOn.clm_apply hc)
  refine ⟨⟨C.toNNReal, (convex_Icc a b).lipschitzOnWith_of_nnNorm_hasDerivWithin_le h ?_⟩, ?_⟩
  · intro t ht
    exact NNReal.coe_le_coe.mp ((hC t ht).trans (Real.le_coe_toNNReal C))
  · filter_upwards [ae_ne_point a, ae_ne_point b] with t ha hb ht
    exact (h t ht).hasDerivAt (Icc_mem_nhds (lt_of_le_of_ne ht.1 ha.symm) (lt_of_le_of_ne ht.2 hb))

lemma of_deriv (hA : Continuous A)
    (h : ∀ t, HasDerivAt f (A t (f t)) t) : PathOn A a b f :=
  of_derivWithin hA (fun t _ => (h t).hasDerivWithinAt)

lemma norm_eq (hf : PathOn A a b f) (hab : a ≤ b) (hA : ∀ t v, (⟪v, A t v⟫_ℂ).re = 0) :
    ‖f b‖ = ‖f a‖ := by
  have hi := (Band.ac_norm_sq (hf.ac hab)).integral_deriv_eq_sub
  have hz : (∫ t in a..b, deriv (fun s => ‖f s‖ ^ 2) t) = ∫ _t in a..b, (0 : ℝ) := by
    apply intervalIntegral.integral_congr_ae
    filter_upwards [hf.ode] with t ht h
    rw [uIoc_of_le hab] at h
    rw [(ht ⟨h.1.le, h.2⟩).norm_sq.deriv, real_inner_eq_re_inner ℂ, RCLike.re_to_complex,
      hA, mul_zero]
  rw [intervalIntegral.integral_zero, hi] at hz
  nlinarith [norm_nonneg (f a), norm_nonneg (f b)]

lemma distance_eq (hf : PathOn A a b f) (hg : PathOn A a b g) (hab : a ≤ b)
    (hA : ∀ t v, (⟪v, A t v⟫_ℂ).re = 0) : ‖f b - g b‖ = ‖f a - g a‖ :=
  (hf.sub hg).norm_eq hab hA

end PathOn

section Existence
variable [CompleteSpace V] {A : ℝ → V →L[ℂ] V} {a b : ℝ} {K : ℝ≥0}

lemma linear_path_short (hA : Continuous A) (hab : a ≤ b)
    (hK : ∀ t ∈ Icc a b, ‖A t‖₊ ≤ K) (hshort : 2 * (K : ℝ) * (b - a) ≤ 1) (v : V) :
    ∃ f, f a = v ∧ PathOn A a b f := by
  let t₀ : Icc a b := ⟨a, le_rfl, hab⟩
  have h : IsPicardLindelof (fun t x => A t x) t₀ v ‖v‖₊ 0 (K * (‖v‖₊ + ‖v‖₊)) K := by
    constructor
    · exact fun t ht => ((A t).lipschitzWith.weaken (hK t ht)).lipschitzOnWith
    · exact fun x _ => (hA.clm_apply continuous_const).continuousOn
    · intro t ht x hx
      rw [NNReal.coe_mul, NNReal.coe_add, coe_nnNorm]
      exact ((A t).le_opNorm x).trans
        (mul_le_mul (NNReal.coe_le_coe.mpr (hK t ht)) (norm_le_of_mem_closedBall hx)
          (norm_nonneg x) K.coe_nonneg)
    · change _ * max (b - a) (a - a) ≤ _
      rw [sub_self, max_eq_left (sub_nonneg.mpr hab), NNReal.coe_mul, NNReal.coe_add,
        coe_nnNorm, NNReal.coe_zero, sub_zero]
      linarith only [mul_le_mul_of_nonneg_right hshort (norm_nonneg v)]
  obtain ⟨f, hf, hd⟩ := h.exists_eq_forall_mem_Icc_hasDerivWithinAt₀
  exact ⟨f, hf, PathOn.of_derivWithin hA hd⟩

lemma linear_path_dyadic (hA : Continuous A) (hab : a ≤ b)
    (hK : ∀ t ∈ Icc a b, ‖A t‖₊ ≤ K) (n : ℕ)
    (hlen : 2 * (K : ℝ) * (b - a) ≤ 2 ^ n) (v : V) :
    ∃ f, f a = v ∧ PathOn A a b f := by
  induction n generalizing a b v with
  | zero =>
    rw [pow_zero] at hlen
    exact linear_path_short hA hab hK hlen v
  | succ n ih =>
    let c := (a + b) / 2
    have hac : a ≤ c := by unfold c; linarith
    have hcb : c ≤ b := by unfold c; linarith
    rw [pow_succ] at hlen
    obtain ⟨f, hf, hdf⟩ := ih hac (fun t ht => hK t ⟨ht.1, ht.2.trans hcb⟩)
      (by unfold c; linarith only [hlen]) v
    obtain ⟨g, hg, hdg⟩ := ih hcb (fun t ht => hK t ⟨hac.trans ht.1, ht.2⟩)
      (by unfold c; linarith only [hlen]) (f c)
    have hj := hdf.join hdg hac hcb hg.symm
    have he : joinAt c A A = A := by funext t; simp [joinAt]
    rw [he] at hj
    exact ⟨_, (joinAt_left f g hac).trans hf, hj⟩

/-- Existence for every finite interval and every complex linear, continuous
generator, without a small-time condition. -/
theorem linear_path_exists (hA : Continuous A) (hab : a ≤ b) (v : V) :
    ∃ f, f a = v ∧ PathOn A a b f := by
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hA.continuousOn (s := Icc a b))
  have hK : ∀ t ∈ Icc a b, ‖A t‖₊ ≤ C.toNNReal :=
    fun t ht => NNReal.coe_le_coe.mp ((hC t ht).trans (Real.le_coe_toNNReal C))
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (2 * (C.toNNReal : ℝ) * (b - a))
    (by norm_num : (1 : ℝ) < 2)
  exact linear_path_dyadic hA hab hK n hn.le v

end Existence
end QuantumLearning.Pulse


end

end Papers.quantum_learning_and_measurement
