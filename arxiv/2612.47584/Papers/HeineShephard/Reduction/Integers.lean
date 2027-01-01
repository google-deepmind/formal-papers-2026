/-
Copyright 2026 Caius Folkerts.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Caius Folkerts, The Heine–Shephard problem.
   Zenodo v2, 25 December 2026. https://doi.org/10.5281/zenodo.25635213
   CC BY 4.0, without warranties. https://creativecommons.org/licenses/by/4.0/
   Adapted from the author's Lean project at caiusdfolkerts/research,
   4b455f80df437627864bbf3b44ccd44e03a92de8. See README.md for changes and credit.
-/

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.HeineShephard.Reduction.BoundaryStep
public import Papers.HeineShephard.Reduction.EdgeEnergy
public import Papers.HeineShephard.Semialgebraicity.Field
public import Papers.HeineShephard.VolumePolynomial.PlanarApproximation

namespace Papers.HeineShephard

/-! Rounding all the slopes with a common uniform shift preserves
both energies in expectation. -/

@[expose] public section Rounding
noncomputable section
open Finset MeasureTheory intervalIntegral

namespace Arithmetic.Shear

/-- Integrability on the unit interval with the specified mean value. -/
structure Mean (f : ℝ → ℝ) (x : ℝ) : Prop where
  integrable : IntervalIntegrable f volume 0 1
  value : (∫ r in (0:ℝ)..1, f r) = x

namespace Mean
variable {f g : ℝ → ℝ} {x y : ℝ}

theorem add (hf : Mean f x) (hg : Mean g y) :
    Mean (fun r => f r + g r) (x+y) :=
  ⟨hf.integrable.add hg.integrable,by rw [integral_add hf.integrable hg.integrable,hf.value,
    hg.value]⟩

theorem sub (hf : Mean f x) (hg : Mean g y) :
    Mean (fun r => f r - g r) (x-y) :=
  ⟨hf.integrable.sub hg.integrable,by rw [integral_sub hf.integrable hg.integrable,hf.value,
    hg.value]⟩

theorem scale (hf : Mean f x) (c : ℝ) :
    Mean (fun r => c * f r) (c*x) :=
  ⟨hf.integrable.const_mul c, by rw [intervalIntegral.integral_const_mul,hf.value]⟩

theorem congr (hf : Mean f x) (he : ∀ r, f r = g r) (hx : x = y) :
    Mean g y := by rwa [← funext he,← hx]

theorem sum {ι : Type} [Fintype ι] {f : ι → ℝ → ℝ} {x : ι → ℝ}
    (h : ∀ i, Mean (f i) (x i)) :
    Mean (fun r => ∑ i, f i r) (∑ i, x i) := by
  have hi := fun i (_ : i ∈ (univ : Finset ι)) => (h i).integrable
  refine ⟨?_, ?_⟩
  · convert IntervalIntegrable.sum univ hi using 1
    ext r
    exact (Finset.sum_apply r _ _).symm
  · rw [intervalIntegral.integral_finsetSum hi]
    exact sum_congr rfl fun i _ => (h i).value

theorem lower (hf : Mean f x) (h : ∀ r, y ≤ f r) : y ≤ x := by
  have hi : IntervalIntegrable (fun _ => y) volume (0:ℝ) 1 := intervalIntegrable_const
  have hh := intervalIntegral.integral_mono zero_le_one hi hf.integrable h
  simpa [hf.value] using hh

end Mean

/-- Integer obtained by shifting x by r and rounding down. -/
def rounded (x r : ℝ) : ℝ := ⌊x+r⌋

theorem rounded_mono (r : ℝ) : Monotone (fun x => rounded x r) := by
  intro x y h
  exact Int.cast_le.mpr (Int.floor_mono (add_le_add_left h _))

theorem rounded_succ (x r : ℝ) : rounded (x+1) r = rounded x r + 1 := by
  unfold rounded
  rw [add_right_comm,Int.floor_add_one,Int.cast_add,Int.cast_one]

theorem rounded_mean (x : ℝ) : Mean (rounded x) x := by
  have hm : Monotone (rounded x) := by
    intro a b h
    exact Int.cast_le.mpr (Int.floor_mono (add_le_add_right h _))
  have hi (a b : ℝ) : IntervalIntegrable (rounded x) volume a b := hm.intervalIntegrable
  let t := (⌊x⌋:ℝ) + 1 - x
  have hx := Int.floor_le x
  have hx' := Int.lt_floor_add_one x
  have h₁ : (∫ r in (0:ℝ)..t, rounded x r) = (∫ _ in (0:ℝ)..t, (⌊x⌋:ℝ)) := by
    apply integral_congr_Ioo_of_le (by unfold t; linarith)
    intro r hr
    rcases hr with ⟨hl, hu⟩
    unfold t at hu
    exact congrArg Int.cast (Int.floor_eq_iff.mpr ⟨by linarith,by linarith⟩)
  have h₂ : (∫ r in t..1, rounded x r) = (∫ _ in t..1, ((⌊x⌋+1:ℤ):ℝ)) := by
    apply integral_congr_Ioo_of_le (by unfold t; linarith)
    intro r hr
    rcases hr with ⟨hl,hu⟩
    unfold t at hl
    apply congrArg (Int.cast (R := ℝ))
    rw [Int.floor_eq_iff,Int.cast_add,Int.cast_one]
    constructor <;> linarith
  refine ⟨hi 0 1,?_⟩
  rw [← integral_add_adjacent_intervals (hi 0 t) (hi t 1),h₁,h₂,
    intervalIntegral.integral_const,intervalIntegral.integral_const,smul_eq_mul,
    smul_eq_mul,Int.cast_add,Int.cast_one]
  unfold t
  ring

theorem rounded_dist (x y : ℝ) :
    Mean (fun r => |rounded x r - rounded y r|) |x-y| := by
  rcases le_total x y with h|h
  · refine ((rounded_mean y).sub (rounded_mean x)).congr (fun r => ?_) ?_
    · rw [abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr (rounded_mono r h))]
    · rw [abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr h)]
  · refine ((rounded_mean x).sub (rounded_mean y)).congr (fun r => ?_) ?_
    · rw [abs_of_nonneg (sub_nonneg.mpr (rounded_mono r h))]
    · rw [abs_of_nonneg (sub_nonneg.mpr h)]

theorem rounded_tent (x y : ℝ) :
    Mean (fun r => tent (rounded x r - rounded y r)) (tent (x-y)) := by
  refine ((((rounded_dist (x+1) y).add (rounded_dist x (y+1))).scale (1/2)).sub
    (rounded_dist x y)).congr (fun r => ?_) ?_
  · rw [rounded_succ,rounded_succ,tent_eq,add_sub_right_comm,sub_add_eq_sub_sub]
    ring
  · rw [tent_eq,add_sub_right_comm,sub_add_eq_sub_sub]
    ring

variable {ι : Type} [Fintype ι]

theorem Optimal.law_bound {n : ℕ} {l : ℝ} {u : Vertices} (ho : Optimal n l u)
    {w : ι → ℝ} (hw : Law w) (t : ι → ℝ) :
    2 * score n l u ≤ collision w t + l * energy w t := by
  have hc := Mean.sum fun i => Mean.sum fun j => (rounded_tent (t i) (t j)).scale (w i * w j)
  have he := Mean.sum fun i => Mean.sum fun j => (rounded_dist (t i) (t j)).scale (w i * w j)
  exact (hc.add (he.scale l)).lower fun r =>
    ho.integer_bound hw (fun i => ⌊t i + r⌋)

end Arithmetic.Shear

end
end Rounding

/-! The finite-law lower bound extends to every unit-height planar
convex body, including those of area zero. -/

@[expose] public section GlobalBound
noncomputable section
open VolumePolynomials MeasureTheory Filter
open VolumePolynomials.PlanarEdges VolumePolynomials.PlanarCorner
open VolumePolynomials.PolytopeGeometry VolumePolynomials.PlanarInteraction
open scoped Topology

namespace Arithmetic.Shear

/-- Mixed term minus area with a linear area penalty of weight l. -/
def cost (l : ℝ) (K : K2) : ℝ := mixed K - Arithmetic.area K + l * Arithmetic.area K

variable {n : ℕ} {l : ℝ} {u : Vertices} {K : K2}

theorem Optimal.polygon_bound (ho : Optimal n l u) (hl : 0 < l)
    (hp : IsFiniteHull (K : Set P2)) (hh : ht K = 1) (ha : 0 < Arithmetic.area K) :
    score n l u ≤ cost l K := by
  obtain ⟨m,e,h⟩ := exists_representation K hp ha
  have hh' : height K = 1 := (ht_volume _).trans hh
  obtain ⟨hu,hd⟩ := edge_laws h hh'
  obtain ⟨h₁,h₂⟩ := edges_formula h hh'
  have hf : 0 ≤ ∑ i, flat (e i) := Finset.sum_nonneg (fun _ _ => flat_nonneg _)
  unfold cost
  linarith only [h₂,congrArg (l * ·) h₁,mul_nonneg hl.le hf,
    ho.law_bound hu (slope ∘ e),ho.law_bound hd (slope ∘ e)]

theorem area_continuous : Continuous Arithmetic.area := continuous_convexBody_realMeasure volume

theorem mixed_continuous : Continuous mixed :=
  Continuous.comp' (f := fun K : K2 => (K,mapBody R K))
    (g := fun p : K2 × K2 => PlanarMixedForm.mixedArea volume p.1 p.2)
    continuous_mixedArea_pair (continuous_id.prodMk (continuous_mapBody R))

theorem cost_continuous (l : ℝ) : Continuous (cost l) :=
  (mixed_continuous.sub area_continuous).add (continuous_const.mul area_continuous)

theorem Optimal.positive_bound (ho : Optimal n l u) (hl : 0 < l)
    (hh : ht K = 1) (ha : 0 < Arithmetic.area K) : score n l u ≤ cost l K := by
  by_contra! hc
  have ha' : ∀ᶠ P in 𝓝 K, 0 < Arithmetic.area P :=
    area_continuous.continuousAt.eventually (Ioi_mem_nhds ha)
  have hc' : ∀ᶠ P in 𝓝 K, cost l P < score n l u :=
    (cost_continuous l).continuousAt.eventually (Iio_mem_nhds hc)
  obtain ⟨ε,hε,hsub⟩ := Metric.mem_nhds_iff.mp (ha'.and hc')
  obtain ⟨P,hP,-,-,he,hd⟩ := exists_inscribed_polygon_preserving_axes K hε
  have hht : ht P = 1 := (ht_volume _).symm.trans (he.trans ((ht_volume _).trans hh))
  exact (ho.polygon_bound hl hP hht (hsub hd).1).not_gt (hsub hd).2

theorem polar_horizontal (K : K2) : polar K (bar (1,0)) = ht K := by
  rw [polar_bar,ht]
  congr 1
  apply ContinuousLinearMap.ext
  intro x
  simp

theorem widen {x : ℝ} (hx : 0 < x) (hh : ht K = 1) :
    ht (K + x • bar (1,0)) = 1 ∧ Arithmetic.area (K + x • bar (1,0)) = Arithmetic.area K + x ∧
      mixed (K + x • bar (1,0)) = mixed K + x := by
  have hs : ht (shear K) = 1 := by simp [shear,R,ht_tilt,hh]
  have hr : shear (K + x • bar (1,0)) = shear K + x • bar (1,0) := by
    simp [shear,mapBody_add,mapBody_smul,bar_map]
  refine ⟨?_,?_,?_⟩
  · rw [ht,breadth_add,breadth_smul _ _ hx.le,breadth_bar,yAxis_apply]
    simpa [ht] using hh
  · rw [area_plus,area_scale _ hx.le,area_bar,polar_smul_right _ _ hx.le,polar_horizontal,hh]
    ring
  · have h := polar_eq (K + x • bar (1,0))
    rw [hr,polar_add_left,polar_add_right,polar_add_right,
      polar_eq,polar_smul_right _ _ hx.le,polar_horizontal,hh,
      polar_self,area_scale _ hx.le,area_bar,
      polar_comm (x • bar (1,0)),polar_smul_right _ _ hx.le,polar_horizontal,hs] at h
    linarith

theorem Optimal.body_bound (ho : Optimal n l u) (hl : 0 < l) (hh : ht K = 1) :
    score n l u ≤ cost l K := by
  by_contra! h
  let x := (score n l u - cost l K) / l / 2
  have hx : 0 < x := half_pos (div_pos (sub_pos.mpr h) hl)
  obtain ⟨hht,ha,hm⟩ := widen hx hh
  have hp := ho.positive_bound hl hht (by rw [ha]; linarith [area_nonneg K])
  have he : l * x = (score n l u - cost l K) / 2 := by
    unfold x
    field_simp
  unfold cost at hp he h
  rw [ha,hm] at hp
  linarith

/-- Infimum of the penalized cost over all planar bodies of unit height. -/
def g (l : ℝ) : ℝ := sInf (cost l '' {K | ht K = 1})

theorem Optimal.value (ho : Optimal n l u) (hl : 0 < l) :
    g l = score n l u := by
  obtain ⟨K,hk,ha,hm⟩ := ho.toPath.zonogon
  have he : cost l K = score n l u := by rw [cost,score,ha,hm]; ring
  apply IsLeast.csInf_eq
  exact ⟨⟨K,hk,he⟩,by rintro _ ⟨P,hP,rfl⟩; exact ho.body_bound hl hP⟩

end Arithmetic.Shear

end
end GlobalBound

/-! The exact optimizer and the two equal-price paths at a transition. -/

@[expose] public section Profile
noncomputable section
open Real

namespace Arithmetic.Shear

/-- Sinusoidal path profile normalized at the two endpoints. -/
def profile (n : ℕ) (θ : ℝ) (j : ℕ) : ℝ :=
  1/2 + sin (((j : ℝ) - n/2) * θ) / (2 * sin (n * θ / 2))

variable {n : ℕ} {θ : ℝ}

theorem angle_bound (hn : 0 < n) (ht : θ ≤ angle n) : (n : ℝ)*θ ≤ π := by
  rw [mul_comm]
  exact (le_div_iff₀ (by positivity)).mp ht

theorem profile_denom (hn : 0 < n) (ht : 0 < θ) (hu : θ ≤ angle n) :
    0 < 2 * sin (n * θ / 2) := by
  have h := sin_pos_of_pos_of_lt_pi
    (show 0 < (n : ℝ)*θ/2 by positivity) (by linarith [angle_bound hn hu,pi_pos])
  exact mul_pos (by norm_num) h

theorem profile_strict (hn : 0 < n) (ht : 0 < θ) (hu : θ ≤ angle n) :
    ∀ j < n, 0 < step (profile n θ) j := by
  have hm (j : ℕ) (hj : j ≤ n) :
      ((j : ℝ) - n/2) * θ ∈ Set.Icc (-(π/2)) (π/2) := by
    have hj' : (j:ℝ) ≤ n := by exact_mod_cast hj
    have h := mul_le_mul_of_nonneg_right hj' ht.le
    have h' := angle_bound hn hu
    constructor
    · linarith [show 0 ≤ (j:ℝ) * θ by positivity]
    · linarith
  intro j hj
  rw [step, sub_pos]
  apply add_lt_add_right
  apply div_lt_div_of_pos_right _ (profile_denom hn ht hu)
  apply strictMonoOn_sin (hm j hj.le) (hm (j+1) hj)
  apply mul_lt_mul_of_pos_right _ ht
  simp

theorem profile_path (hn : 0 < n) (ht : 0 < θ) (hu : θ ≤ angle n) :
    Path n (profile n θ) := by
  have hx := (profile_denom hn ht hu).ne'
  have hp : sin (n * θ / 2) ≠ 0 := right_ne_zero_of_mul hx
  refine ⟨?_, ?_, fun j hj => (profile_strict hn ht hu j hj).le⟩
  · rw [profile,Nat.cast_zero,show (0-(n:ℝ)/2)*θ = -(n*θ/2) by ring,sin_neg]
    field_simp
    ring
  · rw [profile,show ((n:ℝ)-n/2)*θ = n*θ/2 by ring]
    field_simp
    ring

theorem profile_stationary : Stationary n (rate θ) (profile n θ) := by
  intro j _
  simp only [step,profile,Nat.cast_add,Nat.cast_one]
  have h := sine_step (((j:ℝ)+1-n/2)*θ) θ
  rw [show ((j:ℝ)+1-n/2)*θ-θ=(j-n/2)*θ by ring,
      show ((j:ℝ)+1-n/2)*θ+θ=(j+1+1-n/2)*θ by ring] at h
  linear_combination (2 * sin (n*θ/2))⁻¹ * h

theorem profile_continuous (hn : 0 < n) (ht : 0 < θ) (hu : θ ≤ angle n) (j : ℕ) :
    ContinuousAt (fun x => profile n x j) θ := by
  unfold profile
  exact continuousAt_const.add (ContinuousAt.div (by fun_prop) (by fun_prop)
    (profile_denom hn ht hu).ne')

theorem profile_area_continuous (hn : 0 < n) (ht : 0 < θ) (hu : θ ≤ angle n) :
    ContinuousAt (fun x => massArea n (profile n x)) θ := by
  unfold massArea ContinuousAt
  apply tendsto_finsetSum
  intro j _
  exact (profile_continuous hn ht hu j).mul
    (continuousAt_const.sub (profile_continuous hn ht hu j))

theorem profile_optimal (hn : 2 ≤ n) (ht : angle (n + 1) ≤ θ) (hu : θ ≤ angle n) :
    Optimal n (rate θ) (profile n θ) := by
  have hn' : 0 < n := by omega
  have hp := (angle_pos (Nat.succ_pos n)).trans_le ht
  have hm : θ ∈ Set.Icc 0 π := ⟨hp.le,hu.trans (angle_mem hn').2⟩
  exact profile_stationary.optimal (profile_path hn' hp hu) hn
    (rate_strict.monotoneOn (angle_mem (Nat.succ_pos n)) hm ht)
    (rate_strict.monotoneOn hm (angle_mem hn') hu)

theorem profile_cut (hn : 0 < n) (j : ℕ) :
    profile n (angle n) j = (1 - cos (j * angle n)) / 2 := by
  rw [profile,show ((j:ℝ)-n/2)*angle n = j*angle n - (n:ℝ)*angle n/2 by ring,
      angle_mul hn,sin_sub,sin_pi_div_two,cos_pi_div_two]
  ring

theorem cut_value (hn : 2 ≤ n) :
    score n (cut n) (profile n (angle n)) = n * cut n / 4 := by
  obtain _|m := n
  · omega
  have h : 0 < m+1 := Nat.succ_pos m
  unfold cut
  rw [profile_stationary.value (profile_path h (angle_pos h) le_rfl)]
  simp only [step,profile_cut h,Nat.cast_add,Nat.cast_one,Nat.cast_zero,zero_mul,
    cos_zero]
  have hm : ((m:ℝ)+1) * angle (m+1) = π := by
    simpa using angle_mul h
  rw [hm, cos_pi,show (m:ℝ)*angle (m+1) = π - angle (m+1) by linarith,cos_pi_sub]
  unfold rate
  ring_nf

theorem two_optimal (hn : 2 ≤ n) :
    ∃ x, Optimal n (cut n) x ∧
      massArea n x ≠ massArea n (profile n (angle n)) := by
  have hn' : 0 < n := by omega
  have ho := profile_optimal hn (angle_lt hn' (Nat.lt_succ_self n)).le le_rfl
  obtain ⟨x,hx,he,ha⟩ := area_not_unique ho.toPath hn
    (profile_strict hn' (angle_pos hn') le_rfl) (sine_mode hn) profile_stationary
  exact ⟨x,ho.of_same_score hx he,ha⟩

end Arithmetic.Shear

end
end Profile

/-! The geometric minimum is attained in the part of the affine
section where calibration is valid. A change of optimal area detects
the phase transitions without introducing trigonometric parameters
in the first-order definition. -/

@[expose] public section Attainment
noncomputable section
open VolumePolynomials Filter
open scoped Topology

namespace Arithmetic.Shear

/-- Realizable lifted coefficients with the first parameter strictly above one half. -/
def eligible (m k : ℕ) (A V : ℝ) : Prop :=
  1/2 < A ∧ lifted m k A V ∈ VolumeLocus (4+m) (3+k)

/-- Eligible parameters minimizing the penalized affine objective over the slice. -/
def attains (m k : ℕ) (l A V : ℝ) : Prop :=
  eligible m k A V ∧ ∀ B W, eligible m k B W → V - A + l*A ≤ W - B + l*B

/-- Transition value recovered from two equal-cost minimizers with distinct areas. -/
def detected (m k : ℕ) (x : ℝ) : Prop :=
  ∃ l A V B W : ℝ, 0 < l ∧ l < 1/4 ∧ attains m k l A V ∧
    attains m k l B W ∧ A ≠ B ∧ l*x = 4*(V - A + l*A)

variable {m k n : ℕ} {l A B V W θ : ℝ} {u : Vertices}

theorem Optimal.attain (ho : Optimal n l u) (hl : 0 < l) (hl' : l < 1 / 4)
    (m k : ℕ) :
    ∃ V, attains m k l (massArea n u) V ∧
      V - massArea n u + l*massArea n u = score n l u := by
  obtain ⟨K,hh,ha,hm⟩ := ho.toPath.zonogon
  have hv : mixed K - massArea n u + l*massArea n u = score n l u := by
    rw [hm,score]
    ring
  refine ⟨mixed K,⟨⟨ho.large hl',(lifted_iff m k (ho.large hl')).mpr
    ⟨K,hh,ha,rfl⟩⟩,?_⟩,hv⟩
  intro B W h
  obtain ⟨P,hp,rfl,rfl⟩ := (lifted_iff m k h.1).mp h.2
  exact hv.trans_le (ho.body_bound hl hp)

theorem attained_value (h : attains m k l A V) (ho : Optimal n l u)
    (hl : 0 < l) (hl' : l < 1 / 4) :
    V - A + l*A = score n l u := by
  obtain ⟨W,hw,he⟩ := ho.attain hl hl' m k
  exact le_antisymm ((h.2 _ _ hw.1).trans_eq he) (he.symm.trans_le (hw.2 _ _ h.1))

theorem attained_area_antitone {l' : ℝ} (h : attains m k l A V)
    (h' : attains m k l' B W) (hlt : l < l') : B ≤ A := by
  by_contra! ha
  linarith [h.2 _ _ h'.1,h'.2 _ _ h.1,mul_pos (sub_pos.mpr hlt) (sub_pos.mpr ha)]

theorem phase_pos (hn : 0 < n) (h₁ : angle (n + 1) ≤ θ) (h₂ : θ ≤ angle n) :
    0 < rate θ := by
  have ht := (angle_pos (Nat.succ_pos n)).trans_le h₁
  simpa using rate_strict ⟨le_rfl,Real.pi_pos.le⟩ ⟨ht.le,h₂.trans (angle_mem hn).2⟩ ht

theorem unique_open (hn : 2 ≤ n) (h₁ : angle (n + 1) < θ) (h₂ : θ < angle n)
    (hl : rate θ < 1 / 4) (h : attains m k (rate θ) A V) :
    massArea n (profile n θ) = A := by
  have hn' : 0 < n := by omega
  have ht := (angle_pos (Nat.succ_pos n)).trans h₁
  have hc := profile_area_continuous hn' ht h₂.le
  have hm : θ ∈ Set.Icc 0 Real.pi := ⟨ht.le,h₂.le.trans (angle_mem hn').2⟩
  have hnbr : ∀ᶠ a in 𝓝 θ, angle (n+1) < a ∧ a < angle n ∧ rate a < 1/4 :=
    (eventually_gt_nhds h₁).and ((eventually_lt_nhds h₂).and
      (rate_continuous.continuousAt.eventually (Iio_mem_nhds hl)))
  apply le_antisymm
  · apply le_of_tendsto (hc.tendsto.mono_left nhdsWithin_le_nhds :
        Tendsto _ (𝓝[>] θ) _)
    filter_upwards [hnbr.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with a ha ha'
    obtain ⟨W,hw,-⟩ := (profile_optimal hn ha.1.le ha.2.1.le).attain
      (phase_pos hn' ha.1.le ha.2.1.le) ha.2.2 m k
    exact attained_area_antitone h hw (rate_strict hm
      ⟨ht.le.trans (le_of_lt ha'),ha.2.1.le.trans (angle_mem hn').2⟩ ha')
  · apply ge_of_tendsto (hc.tendsto.mono_left nhdsWithin_le_nhds :
        Tendsto _ (𝓝[<] θ) _)
    filter_upwards [hnbr.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with a ha ha'
    obtain ⟨W,hw,-⟩ := (profile_optimal hn ha.1.le ha.2.1.le).attain
      (phase_pos hn' ha.1.le ha.2.1.le) ha.2.2 m k
    exact attained_area_antitone hw h (rate_strict
      ⟨((angle_pos (Nat.succ_pos n)).trans ha.1).le,ha.2.1.le.trans (angle_mem hn').2⟩ hm ha')

end Arithmetic.Shear

end
end Attainment

/-! The image of the transitions is exactly the natural numbers
from five onward. Its difference set is the integer lattice. -/

@[expose] public section Detection
noncomputable section

namespace Arithmetic.Shear

theorem detected_iff (m k : ℕ) (x : ℝ) :
    detected m k x ↔ ∃ n : ℕ, 5 ≤ n ∧ x = n := by
  constructor
  · rintro ⟨l,A,V,B,W,hl,hl',ha,hb,hne,hx⟩
    obtain ⟨n,hn,θ,ht,hu,rfl⟩ := find_phase hl hl'
    have hn' : 2 ≤ n := by omega
    rcases hu.eq_or_lt with rfl|hu
    · have ho := profile_optimal hn' ht.le le_rfl
      have h := attained_value ha ho hl hl'
      change _ = score n (cut n) _ at h
      rw [cut_value hn'] at h
      refine ⟨n,small_cut_index (by omega) hl',?_⟩
      apply mul_left_cancel₀ hl.ne'
      unfold cut at h
      linarith
    · exact (hne ((unique_open hn' ht hu hl' ha).symm.trans
        (unique_open hn' ht hu hl' hb))).elim
  · rintro ⟨n,hn,rfl⟩
    have hn' : 2 ≤ n := by omega
    have hpos : 0 < n := by omega
    have hl := cut_pos hpos
    have hl' := cut_small hn
    have ho := profile_optimal hn' (angle_lt hpos (Nat.lt_succ_self n)).le le_rfl
    obtain ⟨u,hu,hne⟩ := two_optimal hn'
    obtain ⟨V,hv,he⟩ := ho.attain hl hl' m k
    obtain ⟨W,hw,-⟩ := hu.attain hl hl' m k
    refine ⟨cut n,_,V,_,W,hl,hl',hv,hw,hne.symm,?_⟩
    change _ = score n (cut n) _ at he
    rw [cut_value hn'] at he
    change _ = 4 * (V - _ + rate (angle n) * _)
    rw [he]
    ring

theorem integers_iff (m k : ℕ) (x : ℝ) :
    x ∈ Set.range ((↑) : ℤ → ℝ) ↔ ∃ a b : ℝ, detected m k a ∧ detected m k b ∧ x = a-b := by
  simp only [detected_iff]
  constructor
  · rintro ⟨z,rfl⟩
    let a := 5 + z.toNat
    let b := 5 + (-z).toNat
    refine ⟨a,b,⟨a,by unfold a; omega,rfl⟩,⟨b,by unfold b;omega,rfl⟩,?_⟩
    have h : z = (a:ℤ) - b := by unfold a b; omega
    exact_mod_cast h
  · rintro ⟨a,b,⟨i,-,rfl⟩,⟨j,-,rfl⟩,rfl⟩
    exact ⟨(i:ℤ)-j,by push_cast; rfl⟩

end Arithmetic.Shear

end
end Detection

/-! The shear section is a definable map of coefficient arrays.
All constants in its formation are rational. -/

@[expose] public section SectionDef
noncomputable section
open VolumePolynomials FirstOrder

namespace Arithmetic.Shear

variable {L : Language} [L.Structure ℝ] {A : Set ℝ} [FieldDefs L A]
  {ι : Type} {a v : (ι → ℝ) → ℝ}

theorem def_sum {κ : Type} {f : κ → (ι → ℝ) → ℝ}
    (s : Finset κ) (h : ∀ i, A.DefinableFun L (f i)) :
    A.DefinableFun L (fun x => ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact Set.DefinableFun.zero
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact Set.DefinableFun.add (h i) ih

theorem def_two : A.DefinableFun L (fun _ : ι → ℝ => (2 : ℝ)) := by
  simpa using (Set.DefinableFun.nat (ι := ι) (A := A) (L := L) 2)

theorem def_four : A.DefinableFun L (fun _ : ι → ℝ => (4 : ℝ)) := by
  simpa using (Set.DefinableFun.nat (ι := ι) (A := A) (L := L) 4)

theorem def_six : A.DefinableFun L (fun _ : ι → ℝ => (6 : ℝ)) := by
  simpa using (Set.DefinableFun.nat (ι := ι) (A := A) (L := L) 6)

theorem def_table (ha : A.DefinableFun L a) (hv : A.DefinableFun L v)
    (i j k : Label Unit Unit) :
    A.DefinableFun L (fun x => (diagram (a x) (v x)).table i j k) := by
  cases i <;> cases j <;> cases k <;>
    simp only [diagram, Diagram.table, mul_one, one_mul, sub_self, abs_zero, zero_mul] <;>
    first | exact Set.DefinableFun.zero | exact Set.DefinableFun.one |
      exact Set.DefinableFun.mul def_two ha | exact Set.DefinableFun.mul def_two hv

theorem def_cubic (ha : A.DefinableFun L a) (hv : A.DefinableFun L v)
    (α : MultiIndex 4 3) : A.DefinableFun L (fun x => H (a x) (v x) α) := by
  unfold H cubic
  apply def_sum
  intro p
  by_cases h : counts p = α
  · simp only [h,ite_true]
    exact Set.DefinableFun.div (def_table ha hv _ _ _) def_six
  · simp only [ite_eq_right h]
    exact Set.DefinableFun.zero

theorem def_lifted (ha : A.DefinableFun L a) (hv : A.DefinableFun L v)
    (m k : ℕ) : A.DefinableMap L (fun x => lifted m k (a x) (v x)) := by
  intro β
  unfold lifted pad
  apply def_sum
  intro α
  by_cases h : Finsupp.mapDomain (Fin.castAdd m) (exponent α) = exponent β
  · simp only [h,ite_true]
    unfold shifted
    apply def_sum
    intro γ
    by_cases h' : shift 3 k γ = α
    · simp only [h',ite_true]
      exact def_cubic ha hv _
    · simp only [ite_eq_right h']
      exact Set.DefinableFun.zero
  · simp only [ite_eq_right h]
    exact Set.DefinableFun.zero

variable {m k : ℕ}

theorem def_eligible (h : A.Definable L (VolumeLocus (4 + m) (3 + k)))
    (ha : A.DefinableFun L a) (hv : A.DefinableFun L v) :
    A.Definable L {x | eligible m k (a x) (v x)} :=
  (Set.DefinableFun.lt (Set.DefinableFun.div Set.DefinableFun.one def_two) ha).inter
    (h.preimage_map (def_lifted ha hv m k))

end Arithmetic.Shear

end
end SectionDef

/-! # Corollary 6.2

An actual first-order definition of the integer lattice, over the same
parameter set as the volume locus. In particular the definition can be
made without parameters. -/

@[expose] public section Integers
noncomputable section
open VolumePolynomials FirstOrder

namespace Arithmetic

variable {L : Language} [L.Structure ℝ] {A : Set ℝ} [FieldDefs L A]
  {ι : Type} {l a v : (ι → ℝ) → ℝ} {m k : ℕ}

namespace Shear

omit [FieldDefs L A] in
theorem def_and {P Q : (ι → ℝ) → Prop}
    (hp : A.Definable L {x | P x}) (hq : A.Definable L {x | Q x}) :
    A.Definable L {x | P x ∧ Q x} := hp.inter hq

theorem def_attains (h : A.Definable L (VolumeLocus (4 + m) (3 + k)))
    (hl : A.DefinableFun L l) (ha : A.DefinableFun L a) (hv : A.DefinableFun L v) :
    A.Definable L {x | attains m k (l x) (a x) (v x)} := by
  unfold attains
  apply def_and (def_eligible h ha hv)
  apply Set.Definable.forall_real
  apply Set.Definable.forall_real
  apply Set.Definable.imp (def_eligible h (Set.DefinableFun.proj L) (Set.DefinableFun.proj L))
  have hl' := Set.DefinableFun.reindex hl (some ∘ some)
  have ha' := Set.DefinableFun.reindex ha (some ∘ some)
  have hv' := Set.DefinableFun.reindex hv (some ∘ some)
  exact Set.DefinableFun.le
    (Set.DefinableFun.add (Set.DefinableFun.sub hv' ha') (Set.DefinableFun.mul hl' ha'))
    (Set.DefinableFun.add
      (Set.DefinableFun.sub (Set.DefinableFun.proj L) (Set.DefinableFun.proj L))
      (Set.DefinableFun.mul hl' (Set.DefinableFun.proj L)))

theorem def_detected (h : A.Definable L (VolumeLocus (4 + m) (3 + k)))
    (ha : A.DefinableFun L a) : A.Definable L {x | detected m k (a x)} := by
  unfold detected
  apply Set.Definable.exists_real
  apply Set.Definable.exists_real
  apply Set.Definable.exists_real
  apply Set.Definable.exists_real
  apply Set.Definable.exists_real
  apply def_and (Set.DefinableFun.lt Set.DefinableFun.zero (Set.DefinableFun.proj L))
  apply def_and (Set.DefinableFun.lt (Set.DefinableFun.proj L)
    (Set.DefinableFun.div Set.DefinableFun.one def_four))
  apply def_and (def_attains h (Set.DefinableFun.proj L)
    (Set.DefinableFun.proj L) (Set.DefinableFun.proj L))
  apply def_and (def_attains h (Set.DefinableFun.proj L)
    (Set.DefinableFun.proj L) (Set.DefinableFun.proj L))
  apply def_and
  · exact ((Set.DefinableFun.proj L).ofPred_eq (Set.DefinableFun.proj L)).compl
  · have hx := Set.DefinableFun.reindex ha (some ∘ some ∘ some ∘ some ∘ some)
    exact (Set.DefinableFun.mul (Set.DefinableFun.proj L) hx).ofPred_eq
      (Set.DefinableFun.mul def_four (Set.DefinableFun.add
        (Set.DefinableFun.sub (Set.DefinableFun.proj L) (Set.DefinableFun.proj L))
        (Set.DefinableFun.mul (Set.DefinableFun.proj L) (Set.DefinableFun.proj L))))

end Shear

/-- Corollary 6.2. The parameter set A may be empty. -/
theorem defines_integers {n d : ℕ} (hn : 4 ≤ n) (hd : 3 ≤ d)
    (h : A.Definable L (VolumeLocus n d)) :
    A.Definable₁ L (Set.range ((↑) : ℤ → ℝ)) := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le hn
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hd
  unfold Set.Definable₁
  simp only [Shear.integers_iff m k]
  apply Set.Definable.exists_real
  apply Set.Definable.exists_real
  apply Shear.def_and (Shear.def_detected h (Set.DefinableFun.proj L))
  apply Shear.def_and (Shear.def_detected h (Set.DefinableFun.proj L))
  exact (Set.DefinableFun.proj L).ofPred_eq
    (Set.DefinableFun.sub (Set.DefinableFun.proj L) (Set.DefinableFun.proj L))

end Arithmetic

end
end Integers

end Papers.HeineShephard
