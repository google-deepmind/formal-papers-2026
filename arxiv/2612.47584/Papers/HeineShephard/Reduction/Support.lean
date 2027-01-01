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

public import Mathlib.Analysis.Calculus.TangentCone.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
public import Papers.HeineShephard.Reduction.Integers

namespace Papers.HeineShephard

/-! # The piecewise formula for the minimum

The phase formula is proved for the geometric infimum over all
height-one bodies, including the two adjoining transition values. -/

@[expose] public section Phases
noncomputable section
open Real _root_.Set

namespace Arithmetic.Shear

/-- Angle with cosine equal to one minus the price parameter. -/
def argument (l : ℝ) := arccos (1-l)

/-- Closed formula for the discrete objective on the n-step sinusoidal profile. -/
def phase (n : ℕ) (l : ℝ) :=
  ((n:ℝ) * l + sin (argument l) * cot (n * argument l / 2)) / 4

variable {n : ℕ} {l θ : ℝ} {u : Vertices}

theorem cut_two : cut 2 = 1 := by norm_num [cut,rate,angle]

theorem argument_cut (hn : 0 < n) : argument (cut n) = angle n := by
  rw [argument,cut,rate,sub_sub_cancel,arccos_cos (angle_mem hn).1 (angle_mem hn).2]

theorem argument_mem (l : ℝ) : argument l ∈ Icc 0 π :=
  ⟨arccos_nonneg _,arccos_le_pi _⟩

theorem rate_argument (h₁ : 0 ≤ l) (h₂ : l ≤ 2) : rate (argument l) = l := by
  rw [argument,rate,cos_arccos (by linarith) (by linarith)]
  ring

theorem phase_arguments (hn : 2 ≤ n) (h₁ : cut (n + 1) ≤ l) (h₂ : l ≤ cut n) :
    angle (n+1) ≤ argument l ∧ argument l ≤ angle n ∧ rate (argument l) = l := by
  have hl := (cut_pos (Nat.succ_pos n)).le.trans h₁
  have hu := h₂.trans (cut_le (by norm_num) hn)
  rw [cut_two] at hu
  have he := rate_argument hl (by linarith)
  refine ⟨?_,?_,he⟩
  · apply (rate_strict.le_iff_le (angle_mem (Nat.succ_pos n)) (argument_mem l)).mp
    rw [he];exact h₁
  · apply (rate_strict.le_iff_le (argument_mem l) (angle_mem (by omega : 0 < n))).mp
    rw [he];exact h₂

theorem phase_optimal (hn : 2 ≤ n) (h₁ : cut (n + 1) ≤ l) (h₂ : l ≤ cut n) :
    Optimal n l (profile n (argument l)) := by
  obtain ⟨ha,hb,he⟩ := phase_arguments hn h₁ h₂
  simpa only [he] using profile_optimal hn ha hb

theorem profile_weights (n : ℕ) (θ : ℝ) (j : ℕ) :
    step (profile n θ) j =
      sin (θ / 2) / sin (n*θ/2) * cos (((j:ℝ)+1-((n:ℝ)+1)/2)*θ) := by
  simp only [step,profile,Nat.cast_add,Nat.cast_one,add_sub_add_left_eq_sub,← sub_div,
    sin_sub_sin]
  rw [show (((j:ℝ)+1-n/2)*θ-(j-n/2)*θ)/2 = θ/2 by ring,
    show (((j:ℝ)+1-n/2)*θ+(j-n/2)*θ)/2 = (j+1-((n:ℝ)+1)/2)*θ by ring]
  ring

theorem profile_score (hn : 0 < n) (ht : 0 < θ) (hu : θ ≤ angle n) :
    score n (rate θ) (profile n θ) =
      ((n:ℝ) * rate θ + sin θ * cot (n*θ/2))/4 := by
  obtain _|m := n
  · omega
  have hp := profile_path hn ht hu
  have hs : sin (((m:ℝ)+1)*θ/2) ≠ 0 := by
    simpa only [Nat.cast_add,Nat.cast_one] using
      (right_ne_zero_of_mul (profile_denom hn ht hu).ne')
  rw [profile_stationary.value hp,step,step,hp.start,hp.finish]
  simp only [profile,Nat.cast_add,Nat.cast_one,zero_add,rate,cot_eq_cos_div_sin]
  rw [show (1-((m:ℝ)+1)/2)*θ = θ-(m+1)*θ/2 by ring,
    show ((m:ℝ)-(m+1)/2)*θ = -(θ-(m+1)*θ/2) by ring,sin_neg,sin_sub]
  field_simp
  ring

/-- Value of the minimum, including equality at both ends of the phase. -/
theorem g_phase (hn : 2 ≤ n) (h₁ : cut (n + 1) ≤ l) (h₂ : l ≤ cut n) :
    g l = phase n l := by
  have hl := (cut_pos (Nat.succ_pos n)).trans_le h₁
  obtain ⟨ha,hb,he⟩ := phase_arguments hn h₁ h₂
  have ht := (angle_pos (Nat.succ_pos n)).trans_le ha
  have hs := profile_score (by omega : 0 < n) ht hb
  rw [he] at hs
  exact ((phase_optimal hn h₁ h₂).value hl).trans hs

theorem g_cut (hn : 2 ≤ n) : g (cut n) = n * cut n / 4 := by
  have hp : 0 < n := by omega
  exact ((profile_optimal hn (angle_lt hp (Nat.lt_succ_self n)).le le_rfl).value
    (cut_pos hp)).trans (cut_value hn)

theorem Path.one_score (hu : Path 1 u) (l : ℝ) : score 1 l u = 1/2 := by
  norm_num [score,kinetic,massArea,step,hu.start,hu.finish]

theorem singleton_optimal (hu : Path 1 u) (hl : 1 ≤ l) : Optimal 1 l u := by
  refine ⟨hu,?_⟩
  intro m v hv
  induction m generalizing v with
  | zero => exact (lt_irrefl _ hv.pos).elim
  | succ m ih =>
    by_cases hm : m = 0
    · subst m
      rw [hu.one_score,hv.one_score]
    have hn : 2 ≤ m+1 := by omega
    have hc := cut_le (by norm_num) hn
    rw [cut_two] at hc
    obtain ⟨w,hw,he⟩ := shorten_by_mode hv hn (sine_mode hn) (hc.trans hl) (by linarith)
    exact (ih w hw).trans he

theorem g_large (hl : 1 ≤ l) : g l = 1/2 := by
  have hu := profile_path (show 0 < 1 by decide) (angle_pos (by decide : 0 < 1)) le_rfl
  exact ((singleton_optimal hu hl).value (by linarith)).trans (hu.one_score _)

end Arithmetic.Shear

end
end Phases

/-! Differentiating the explicit formula for the minimum on one
phase. Both derivative limits at a transition follow from the same
calculation. -/

@[expose] public section PhaseDerivative
noncomputable section
open Real _root_.Set Filter
open scoped Topology

namespace Arithmetic.Shear

variable {n : ℕ} {l θ : ℝ}

theorem argument_derivative (h₁ : 0 < l) (h₂ : l < 2) :
    HasDerivAt argument (1 / sin (argument l)) l := by
  have hd := (hasDerivAt_arccos (show 1-l ≠ -1 by linarith)
    (by linarith : 1-l ≠ 1)).comp l ((hasDerivAt_id' l).const_sub 1)
  change HasDerivAt argument (_ * _) l at hd
  rw [argument,sin_arccos]
  simpa only [neg_mul_neg,mul_one] using hd

theorem cot_derivative (h : sin θ ≠ 0) :
    HasDerivAt cot (-1 / sin θ ^ 2) θ := by
  have hd := (hasDerivAt_cos θ).div (hasDerivAt_sin θ) h
  rw [show cot = (fun x => cos x / sin x) from funext cot_eq_cos_div_sin]
  convert hd using 1
  congr 1
  linarith [sin_sq_add_cos_sq θ]

/-- Slope expression for the n-step objective in the angle parametrization. -/
def phaseSlope (n : ℕ) (θ : ℝ) :=
  ((n:ℝ) + cos θ / sin θ * (cos (n*θ/2) / sin (n*θ/2)) -
    n / (2 * sin (n*θ/2)^2)) / 4

theorem phase_derivative (h₁ : 0 < l) (h₂ : l < 2)
    (hn : sin (n * argument l / 2) ≠ 0) :
    HasDerivAt (phase n) (phaseSlope n (argument l)) l := by
  have hp := argument_derivative h₁ h₂
  have hs : sin (argument l) ≠ 0 := by
    have hx : 0 < argument l := arccos_pos.mpr (by linarith)
    have hy : argument l < π := arccos_lt_pi.mpr (by linarith)
    exact (sin_pos_of_pos_of_lt_pi hx hy).ne'
  have hc := (cot_derivative hn).comp l ((hp.const_mul (n:ℝ)).div_const 2)
  have ht := (((hasDerivAt_id' l).const_mul (n:ℝ)).add (hp.sin.mul hc)).div_const 4
  change HasDerivAt (phase n) _ l at ht
  convert ht using 1
  simp only [phaseSlope,Function.comp_apply,cot_eq_cos_div_sin]
  field_simp
  ring

theorem phase_derivative_closed (hn : 2 ≤ n) (h₁ : cut (n + 1) ≤ l) (h₂ : l ≤ cut n) :
    HasDerivAt (phase n) (phaseSlope n (argument l)) l := by
  have hl := (cut_pos (Nat.succ_pos n)).trans_le h₁
  have hu := h₂.trans (cut_le (by norm_num) hn)
  rw [cut_two] at hu
  obtain ⟨ha,hb,-⟩ := phase_arguments hn h₁ h₂
  have ht := (angle_pos (Nat.succ_pos n)).trans_le ha
  exact phase_derivative hl (by linarith)
    (right_ne_zero_of_mul (profile_denom (by omega) ht hb).ne')

theorem phase_derivative_left (hn : 2 ≤ n) :
    HasDerivAt (phase n) ((n:ℝ)/8) (cut n) := by
  have hn' : 0 < n := by omega
  have hu := phase_derivative_closed hn (cut_le hn' (Nat.le_succ n)) le_rfl
  rw [argument_cut hn',phaseSlope,angle_mul hn',sin_pi_div_two,cos_pi_div_two] at hu
  convert hu using 1
  ring

theorem phase_derivative_right (hn : 2 ≤ n) :
    HasDerivAt (phase n)
      (((n:ℝ)+1)*(1-cut (n+1)) / (4*(2-cut (n+1)))) (cut (n+1)) := by
  have hp : 0 < n+1 := Nat.succ_pos n
  let t := angle (n+1)
  have hd := phase_derivative_closed hn le_rfl (cut_le (by omega) (Nat.le_succ n))
  rw [argument_cut hp] at hd
  have he : (n:ℝ)*t/2 = π/2-t/2 := by
    have h := angle_mul hp
    rw [Nat.cast_add,Nat.cast_one] at h
    unfold t
    linarith
  have ht : 0 < t := angle_pos hp
  have hu : t < π := by
    have h := angle_lt (by norm_num : 0 < 1) (show 1 < n+1 by omega)
    simpa [t,angle] using h
  have h₁ := (sin_pos_of_pos_of_lt_pi (show 0 < t/2 by positivity) (by linarith)).ne'
  have h₂ := (cos_pos_of_mem_Ioo (show t/2 ∈ Ioo (-(π/2)) (π/2)
    from ⟨by linarith,by linarith⟩)).ne'
  have hc : cos t = 2 * cos (t/2)^2 - 1 := by
    simpa only [show 2 * (t / 2) = t by ring] using cos_two_mul (t/2)
  have hs : sin t = 2 * sin (t/2) * cos (t/2) := by
    simpa only [show 2 * (t / 2) = t by ring] using sin_two_mul (t/2)
  convert hd using 1
  unfold cut rate phaseSlope
  change ((n:ℝ)+1)*(1-(1-cos t))/(4*(2-(1-cos t))) =
    ((n:ℝ) + cos t / sin t * (cos (n*t/2)/sin (n*t/2)) - n/(2*sin (n*t/2)^2))/4
  rw [he,cos_pi_div_two_sub,sin_pi_div_two_sub,hc,hs,
    show 2-(1-(2*cos (t/2)^2-1)) = 2*cos (t/2)^2 by ring]
  field_simp
  ring

end Arithmetic.Shear

end
end PhaseDerivative

/-! # The nondifferentiability set of the geometric minimum

The two one-sided derivatives at each cut agree with the expressions
in §6. Off the cuts the phase formula gives differentiability. -/

@[expose] public section Transitions
noncomputable section
open Real _root_.Set Filter
open scoped Topology

namespace Arithmetic.Shear

variable {n : ℕ} {l : ℝ}

theorem g_derivative_left (hn : 2 ≤ n) :
    HasDerivWithinAt g ((n:ℝ)/8) (Iic (cut n)) (cut n) := by
  have hlt := cut_lt (by omega : 0 < n) (Nat.lt_succ_self n)
  apply (phase_derivative_left hn).hasDerivWithinAt.congr_of_eventuallyEq_of_mem _ self_mem_Iic
  filter_upwards [(lt_mem_nhds hlt).filter_mono nhdsWithin_le_nhds,
    self_mem_nhdsWithin] with t ht hu
  exact g_phase hn ht.le hu

theorem g_derivative_right (hn : 2 ≤ n) :
    HasDerivWithinAt g ((n:ℝ)*(1-cut n)/(4*(2-cut n))) (Ici (cut n)) (cut n) := by
  rcases hn.eq_or_lt with rfl|hn
  · rw [cut_two]
    norm_num
    apply (hasDerivAt_const (1:ℝ) (1/2:ℝ)).hasDerivWithinAt.congr_of_eventuallyEq_of_mem _
      self_mem_Ici
    filter_upwards [self_mem_nhdsWithin] with t ht using g_large ht
  obtain _|m := n
  · omega
  have hp := phase_derivative_right (by omega : 2 ≤ m)
  have hlt := cut_lt (by omega : 0 < m) (Nat.lt_succ_self m)
  rw [Nat.cast_add,Nat.cast_one]
  apply hp.hasDerivWithinAt.congr_of_eventuallyEq_of_mem _ self_mem_Ici
  filter_upwards [(gt_mem_nhds hlt).filter_mono nhdsWithin_le_nhds,
    self_mem_nhdsWithin] with t ht hu
  exact g_phase (by omega : 2 ≤ m) hu ht.le

theorem g_corner (hn : 2 ≤ n) : ¬ DifferentiableAt ℝ g (cut n) := by
  intro hh
  have hp : 0 < n := by omega
  have hu : cut n ≤ 1 := (cut_le (by norm_num) hn).trans_eq cut_two
  have he : (n:ℝ)/8 = (n:ℝ)*(1-cut n)/(4*(2-cut n)) := by
    exact ((uniqueDiffWithinAt_Iic _).eq_deriv _
      (g_derivative_left hn) hh.hasDerivAt.hasDerivWithinAt).trans
      ((uniqueDiffWithinAt_Ici _).eq_deriv _
        hh.hasDerivAt.hasDerivWithinAt (g_derivative_right hn))
  rw [eq_div_iff (by linarith : 4*(2-cut n) ≠ 0)] at he
  linarith only [he,mul_pos (Nat.cast_pos.mpr hp : (0:ℝ)<n) (cut_pos hp)]

theorem g_open_derivative (hn : 2 ≤ n) (h₁ : cut (n + 1) < l) (h₂ : l < cut n) :
    HasDerivAt g (phaseSlope n (argument l)) l := by
  apply (phase_derivative_closed hn h₁.le h₂.le).congr_of_eventuallyEq
  filter_upwards [Ioo_mem_nhds h₁ h₂] with t ht using g_phase hn ht.1.le ht.2.le

theorem select_phase (hl : 0 < l) (hu : l ≤ 1) :
    ∃ n : ℕ, 2 ≤ n ∧ cut (n+1) < l ∧ l ≤ cut n := by
  rcases lt_or_ge (cut 3) l with h|h
  · exact ⟨2,le_rfl,h,hu.trans_eq cut_two.symm⟩
  rcases lt_or_ge (cut 4) l with h'|h'
  · exact ⟨3,by decide,h',h⟩
  rcases lt_or_ge (cut 5) l with h''|h''
  · exact ⟨4,by decide,h'',h'⟩
  obtain ⟨m,hm,θ,ht,hv,rfl⟩ := find_phase hl (h''.trans_lt cut_five)
  have ha : θ ∈ Icc 0 π := ⟨(angle_pos (Nat.succ_pos m)).le.trans ht.le,
    hv.trans (angle_mem (by omega)).2⟩
  exact ⟨m,by omega,rate_strict (angle_mem (Nat.succ_pos m)) ha ht,
    rate_strict.monotoneOn ha (angle_mem (by omega)) hv⟩

theorem nondifferentiable_iff (hl : 0 < l) :
    ¬ DifferentiableAt ℝ g l ↔ ∃ n : ℕ, 2 ≤ n ∧ l = cut n := by
  constructor
  · intro hc
    rcases le_or_gt l 1 with hu|hu
    · obtain ⟨m,hm,h₁,h₂⟩ := select_phase hl hu
      rcases h₂.eq_or_lt with he|he
      · exact ⟨m,hm,he⟩
      · exact False.elim (hc (g_open_derivative hm h₁ he).differentiableAt)
    · apply False.elim
      apply hc
      apply (hasDerivAt_const l (1/2:ℝ)).congr_of_eventuallyEq _ |>.differentiableAt
      filter_upwards [lt_mem_nhds hu] with t ht using g_large ht.le
  · rintro ⟨m,hm,rfl⟩
    exact g_corner hm

theorem corners_image :
    (fun l => 4 * g l / l) '' {l | 0 < l ∧ l < 1/4 ∧ ¬ DifferentiableAt ℝ g l} =
      {x : ℝ | ∃ n : ℕ, 5 ≤ n ∧ x = n} := by
  have hc (m : ℕ) (hm : 2 ≤ m) : 4 * g (cut m) / cut m = m := by
    rw [g_cut hm,div_eq_iff (cut_pos (by omega : 0 < m)).ne']
    ring
  ext x
  constructor
  · rintro ⟨t,⟨ht,hu,hd⟩,rfl⟩
    obtain ⟨m,hm,rfl⟩ := (nondifferentiable_iff ht).mp hd
    exact ⟨m,small_cut_index (by omega) hu,hc _ hm⟩
  · rintro ⟨m,hm,rfl⟩
    exact ⟨cut m,⟨cut_pos (by omega),cut_small hm,g_corner (by omega)⟩,hc _ (by omega)⟩

end Arithmetic.Shear

end
end Transitions

/-! The height-one geometric problem has an actual minimum at each
positive price. We identify the minimizing part of the cubic section
and bound the area of every minimizer on the relevant interval. -/

@[expose] public section Value
noncomputable section
open _root_.Set

namespace Arithmetic.Shear

variable {m k n : ℕ} {l A V : ℝ} {u : Vertices} {K : K2}

theorem exists_optimal (hl : 0 < l) : ∃ n u, Optimal n l u := by
  rcases le_total l 1 with hu|hu
  · obtain ⟨n,hn,h₁,h₂⟩ := select_phase hl hu
    exact ⟨_,_,phase_optimal hn h₁.le h₂⟩
  · have hp := profile_path (show 0 < 1 by decide) (angle_pos (by decide : 0 < 1)) le_rfl
    exact ⟨_,_,singleton_optimal hp hu⟩

theorem g_minimum (hl : 0 < l) :
    IsLeast (cost l '' {K | ht K = 1}) (g l) := by
  obtain ⟨n,u,ho⟩ := exists_optimal hl
  obtain ⟨P,hp,ha,hv⟩ := ho.toPath.zonogon
  rw [ho.value hl]
  refine ⟨⟨P,hp,?_⟩,?_⟩
  · rw [cost,ha,hv,score]
    ring
  · rintro _ ⟨Q,hq,rfl⟩
    exact ho.body_bound hl hq

theorem g_le_cost (hl : 0 < l) (hh : ht K = 1) : g l ≤ cost l K :=
  (g_minimum hl).2 (mem_image_of_mem _ hh)

theorem g_concave : ConcaveOn ℝ (Ioi 0) g := by
  refine ⟨convex_Ioi _,?_⟩
  intro x hx y hy a b ha hb he
  have hp : 0 < a*x+b*y := (convex_Ioi (𝕜 := ℝ) 0) hx hy ha hb he
  obtain ⟨P,hP,heq⟩ := (g_minimum hp).1
  have hu := mul_le_mul_of_nonneg_left (g_le_cost (mem_Ioi.mp hx) hP) ha
  have hv := mul_le_mul_of_nonneg_left (g_le_cost (mem_Ioi.mp hy) hP) hb
  simp only [smul_eq_mul,← heq]
  unfold cost at *
  linarith only [hu,hv,congrArg (fun t => t*(mixed P - Arithmetic.area P)) he]

theorem all_minimizer_areas (hl : 0 < l) (hu : l < 1 / 4) (hh : ht K = 1)
    (he : cost l K = g l) : 19/36 ≤ Arithmetic.area K := by
  have h₁ := g_le_cost (by norm_num : (0:ℝ)<1/4) hh
  rw [baseline_optimal.value (by norm_num)] at h₁
  obtain ⟨n,u,ho⟩ := exists_optimal hl
  have h₂ := ho.lower 4 baseline baseline_path
  rw [← ho.value hl,← he] at h₂
  rw [score,baseline_area,cost] at h₁
  rw [score,baseline_area,cost] at h₂
  by_contra! h
  linarith [mul_pos (sub_pos.mpr hu) (sub_pos.mpr h)]

theorem g_attained (hl : 0 < l) (hu : l < 1 / 4) (m k : ℕ) :
    ∃ A V, attains m k l A V ∧ V - A + l*A = g l := by
  obtain ⟨n,u,ho⟩ := exists_optimal hl
  obtain ⟨V,hv,he⟩ := ho.attain hl hu m k
  exact ⟨_,V,hv,he.trans (ho.value hl).symm⟩

theorem attains_g (hl : 0 < l) (hu : l < 1 / 4) (h : attains m k l A V) :
    V - A + l*A = g l := by
  obtain ⟨n,u,ho⟩ := exists_optimal hl
  exact (attained_value h ho hl hu).trans (ho.value hl).symm

theorem g_section (hl : 0 < l) (hu : l < 1 / 4) (m k : ℕ) :
    IsLeast {t : ℝ | ∃ A V, eligible m k A V ∧ t = V - A + l*A} (g l) := by
  obtain ⟨A,V,hv,he⟩ := g_attained hl hu m k
  refine ⟨⟨A,V,hv.1,he.symm⟩,?_⟩
  rintro _ ⟨B,W,hw,rfl⟩
  exact he.symm.trans_le (hv.2 _ _ hw)

theorem nondifferentiable_optima (hl : 0 < l) (hu : l < 1 / 4) (m k : ℕ) :
    ¬ DifferentiableAt ℝ g l ↔
      ∃ A V B W, attains m k l A V ∧ attains m k l B W ∧ A ≠ B := by
  constructor
  · intro hc
    obtain ⟨n,hn,rfl⟩ := (nondifferentiable_iff hl).mp hc
    have ho := profile_optimal hn (angle_lt (by omega : 0 < n) (Nat.lt_succ_self n)).le le_rfl
    obtain ⟨x,hx,hne⟩ := two_optimal hn
    obtain ⟨V,hv,-⟩ := ho.attain hl hu m k
    obtain ⟨W,hw,-⟩ := hx.attain hl hu m k
    exact ⟨_,V,_,W,hv,hw,hne.symm⟩
  · rintro ⟨A,V,B,W,ha,hb,hne⟩
    obtain ⟨n,hn,θ,ht,hv,rfl⟩ := find_phase hl hu
    have hn' : 2 ≤ n := by omega
    rcases hv.eq_or_lt with rfl|hv
    · exact g_corner hn'
    exact False.elim (hne ((unique_open hn' ht hv hu ha).symm.trans (unique_open hn' ht hv hu hb)))

end Arithmetic.Shear

end
end Value

/-! # Support and uniqueness in the open phases

For every optimal finite distribution the nonzero weights occupy
exactly N consecutive sites in the open N-th phase. The proof keeps
track of arbitrary zero padding on either side. -/

@[expose] public section Support
noncomputable section
open Real Finset

namespace Arithmetic.Shear

variable {n m k : ℕ} {l : ℝ} {u v : Vertices}

/-- Strict coercivity below the transition excludes other minimizers
on a fixed interval. -/
theorem Stationary.unique (hu : Stationary n l u) (hp : Path n u)
    (hn : 2 ≤ n) (hl : l < cut n) (hv : Path n v) (he : score n l v ≤ score n l u) :
    ∀ j ≤ n, v j = u j := by
  let w : Vertices := fun j => v j - u j
  have hw : EndsZero n w := by simp [EndsZero,w,hp.start,hp.finish,hv.start,hv.finish]
  have ha : vary u w 1 = v := by funext i; simp [vary,w]
  rw [← ha,score_vary,hu.first hw,mul_zero,add_zero,one_pow,one_mul,
    add_le_iff_nonpos_right,quad] at he
  have hz : normSq n w ≤ 0 := by
    by_contra! hw'
    linarith [(sine_mode hn).picone hw,mul_lt_mul_of_pos_right hl hw']
  intro j hj
  rcases hj.eq_or_lt with h|h
  · rw [h,hp.finish,hv.finish]
  by_contra hv'
  have hw' : w j ≠ 0 := sub_ne_zero.mpr hv'
  exact hz.not_gt (sum_pos' (fun _ _ => sq_nonneg _)
    ⟨j,mem_range.mpr h,sq_pos_of_ne_zero hw'⟩)

theorem Optimal.price_le_cut (hu : Optimal n l u) (hn : 2 ≤ n)
    (hp : ∀ j < n, 0 < step u j) : l ≤ cut n := by
  have hs := sine_mode hn
  by_contra! hl
  have hq : quad n l (sineMode n) < 0 := by
    rw [hs.quad_eq]
    exact mul_neg_of_neg_of_pos (sub_neg.mpr hl) (hs.norm_pos hn)
  obtain ⟨v,hv,hd,hv',hf⟩ : ∃ v, EndsZero n v ∧ (∃ j < n, step v j < 0) ∧
      quad n l v < 0 ∧ firstVariation n l u v ≤ 0 := by
    rcases le_total (firstVariation n l u (sineMode n)) 0 with h|h
    · exact ⟨_,hs.1,hs.falls hn,hq,h⟩
    exact ⟨_,hs.1.neg,hs.rises hn,by simpa using hq,by simpa using h⟩
  obtain ⟨t,ht,hp',-⟩ := hit_boundary hu.toPath hp hv hd
  have h := hu.lower _ _ hp'
  rw [score_vary] at h
  linarith [mul_nonpos_of_nonneg_of_nonpos ht.le hf,mul_neg_of_pos_of_neg (sq_pos_of_pos ht) hv']

theorem Optimal.no_gaps (hu : Optimal (m + 1) l u) (hl : 0 < l)
    (hk : k ≤ m) (hz : step u k = 0) : u k = 0 ∨ u k = 1 := by
  let f (j : ℕ) := (step u j)^2/2 + l*(u j*(1-u j))
  have he : score m l (skipAt u k) = ∑ i ∈ range m, skipAt f k i := by
    rw [score_sum]
    apply sum_congr rfl
    intro i _
    rw [step_skip hz]
    simp only [skipAt,f]
    split <;> rfl
  have hb := hu.lower m _ (hu.toPath.skip hk hz)
  rw [he,score_sum,sum_skip f hk,add_le_iff_nonpos_right] at hb
  have hu' := hu.bounds (show k ≤ m + 1 by omega)
  by_contra! hn
  have hf : 0 < f k := by
    simp only [f,hz,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,zero_div,zero_add]
    exact mul_pos hl (mul_pos (hu'.1.lt_of_ne hn.1.symm) (sub_pos.mpr (hu'.2.lt_of_ne hn.2)))
  exact hb.not_gt hf

theorem Path.pad_right (hu : Path m u) (hm : m < n) (l : ℝ) :
    ∃ v, Path n v ∧ score n l v = score m l u ∧ step v (n-1) = 0 := by
  obtain _|n := n
  · omega
  obtain ⟨w,hw,he⟩ := hu.extend (show m ≤ n by omega) l
  let v : Vertices := fun j => if j ≤ n then w j else 1
  have hv (j : ℕ) (hj : j ≤ n) : v j = w j := ite_eq_left hj
  have hstep (j : ℕ) (hj : j < n) : step v j = step w j := by
    rw [step,hv _ hj,hv _ hj.le,step]
  have hz : step v n = 0 := by simp [step,v,hw.finish]
  refine ⟨v,⟨(hv _ (Nat.zero_le n)).trans hw.start,by simp [v],?_⟩,?_,hz⟩
  · intro j hj
    rcases lt_or_eq_of_le (Nat.le_of_lt_succ hj) with h|h
    · rw [hstep _ h]
      exact hw.inc _ h
    · rw [h,hz]
  rw [← he,score_sum,score_sum,sum_range_succ,hz,hv _ le_rfl,hw.finish]
  norm_num
  apply sum_congr rfl
  intro j hj
  rw [hstep _ (mem_range.mp hj),hv _ (mem_range.mp hj).le]

theorem Optimal.open_support (hu : Optimal m l u)
    (hn : 2 ≤ n) (h₁ : cut (n + 1) < l) (h₂ : l < cut n) :
    ∃ a : ℕ, a+n ≤ m ∧ ∀ j ≤ n, u (a+j) = profile n (argument l) j := by
  obtain ⟨ha,hb,he⟩ := phase_arguments hn h₁.le h₂.le
  have ht := (angle_pos (Nat.succ_pos n)).trans_le ha
  have hn' : 0 < n := by omega
  have hp := profile_path hn' ht hb
  have hs : Stationary n l (profile n (argument l)) := by
    simpa only [he] using (profile_stationary (n := n) (θ := argument l))
  have hl := (cut_pos (Nat.succ_pos n)).trans h₁
  induction m generalizing u with
  | zero => exact (lt_irrefl _ hu.toPath.pos).elim
  | succ m ih =>
    rcases lt_trichotomy (m+1) n with h|h|h
    · obtain ⟨v,hv,hv',hz⟩ := hu.toPath.pad_right h l
      have he' := hs.unique hp hn h₂ hv (hv'.trans_le (hu.lower _ _ hp))
      have hs' := profile_strict hn' ht hb (n-1) (by omega)
      rw [step,← he' _ (by omega),← he' _ (by omega)] at hs'
      exact (hs'.ne hz.symm).elim
    · subst n
      exact ⟨0,by omega,fun j hj => by
        rw [Nat.zero_add]
        exact hs.unique hp hn h₂ hu.toPath (hu.lower _ _ hp) j hj⟩
    have hlong : cut (m+1) < l := (cut_le (Nat.succ_pos n) h).trans_lt h₁
    obtain ⟨k,hk,hz⟩ : ∃ k ≤ m, step u k = 0 := by
      by_contra! hg
      exact hlong.not_ge (hu.price_le_cut (by omega)
        (fun j hj => (hu.inc _ hj).lt_of_ne (hg j (by omega)).symm))
    have hv := hu.toPath.skip hk hz
    have ho := hu.of_same_score hv
      (le_antisymm (hu.toPath.shorten hk hz hl.le) (hu.lower _ _ hv))
    obtain ⟨a,hma,hja⟩ := ih ho
    rcases hu.no_gaps hl hk hz with hk₀|hk₁
    · refine ⟨a+1,by omega,?_⟩
      intro j hj
      rw [← hja j hj,show a+1+j = a+j+1 by omega,skipAt]
      split
      · rename_i h'
        apply le_antisymm
        · exact (hu.monotone h' (by omega)).trans
            (hk₀.le.trans (hu.bounds (by omega)).1)
        exact hu.monotone (by omega) (by omega)
      rfl
    refine ⟨a,by omega,?_⟩
    intro j hj
    rw [← hja j hj,skipAt]
    split
    · rfl
    rename_i h'
    apply le_antisymm (hu.monotone (by omega) (by omega))
    exact (hu.bounds (by omega)).2.trans (hk₁.ge.trans (hu.monotone (by omega) (by omega)))

theorem Path.padded_score (hu : Path m u) (hv : Path n v) (hk : k + n ≤ m)
    (he : ∀ j ≤ n, u (k + j) = v j) (l : ℝ) : score m l u = score n l v := by
  let f (j : ℕ) := (step u j)^2/2 + l*(u j*(1-u j))
  have hz (j : ℕ) (hj : j ≤ k) : u j = 0 := by
    apply le_antisymm _ (hu.bounds (by omega)).1
    exact (hu.monotone hj (by omega)).trans_eq (by simpa [hv.start] using he 0 (Nat.zero_le _))
  have ho (j : ℕ) (hj : k+n ≤ j) (hj' : j ≤ m) : u j = 1 := by
    apply le_antisymm (hu.bounds hj').2
    exact (hv.finish.symm.trans (he n le_rfl).symm).trans_le (hu.monotone hj hj')
  have h₁ : ∑ j ∈ range k, f j = 0 := by
    apply sum_eq_zero
    intro j hj
    have hj' := mem_range.mp hj
    simp [f,step,hz _ hj',hz _ hj'.le]
  have h₂ : ∑ j ∈ range m, f j = ∑ j ∈ range (k+n), f j := by
    symm
    apply sum_subset (range_mono hk)
    intro j hj hj'
    simp only [mem_range,not_lt] at hj hj'
    simp [f,step,ho _ hj' hj.le,ho (j+1) (by omega) hj]
  rw [score_sum,score_sum,h₂,sum_range_add,h₁,zero_add]
  apply sum_congr rfl
  intro j hj
  have hj' := mem_range.mp hj
  simp only [f,step,Nat.add_assoc,he _ hj',he _ hj'.le]

theorem open_optimal_iff (hu : Path m u)
    (hn : 2 ≤ n) (h₁ : cut (n + 1) < l) (h₂ : l < cut n) :
    Optimal m l u ↔ ∃ a : ℕ, a+n ≤ m ∧ ∀ j ≤ n, u (a+j) = profile n (argument l) j := by
  refine ⟨fun h => h.open_support hn h₁ h₂,?_⟩
  rintro ⟨a,ha,h⟩
  have ho := phase_optimal hn h₁.le h₂.le
  exact ho.of_same_score hu (hu.padded_score ho.toPath ha h l)

/-- The trigonometric formula for the weights of every minimizing
finite distribution, with arbitrary integer translation. -/
theorem Optimal.open_weights (hu : Optimal m l u)
    (hn : 2 ≤ n) (h₁ : cut (n + 1) < l) (h₂ : l < cut n) :
    ∃ a : ℕ, a+n ≤ m ∧
      (∀ i < m, 0 < step u i ↔ a ≤ i ∧ i < a+n) ∧
      ∀ j < n, step u (a+j) =
        sin (argument l / 2) / sin (n*argument l/2) *
          cos (((j:ℝ)+1-((n:ℝ)+1)/2)*argument l) := by
  obtain ⟨a,ha,h⟩ := hu.open_support hn h₁ h₂
  obtain ⟨hl,hb,-⟩ := phase_arguments hn h₁.le h₂.le
  have ht := (angle_pos (Nat.succ_pos n)).trans_le hl
  have hn' : 0 < n := by omega
  have hp := profile_path hn' ht hb
  have he (j : ℕ) (hj : j < n) : step u (a+j) = step (profile n (argument l)) j := by
    rw [step,step,Nat.add_assoc,h _ hj,h _ hj.le]
  refine ⟨a,ha,?_,fun j hj => (he j hj).trans (profile_weights _ _ _)⟩
  intro i hi
  constructor
  · intro hpos
    have hz : u a = 0 := by simpa [hp.start] using h 0 (Nat.zero_le n)
    have ho := (h n le_rfl).trans hp.finish
    rw [step,sub_pos] at hpos
    constructor
    · by_contra! hh
      linarith [hu.monotone hh (show a ≤ m by omega),(hu.bounds hi.le).1]
    by_contra! hh
    linarith [hu.monotone hh hi.le,(hu.bounds hi).2]
  rintro ⟨hi₀,hi₁⟩
  rw [← Nat.add_sub_of_le hi₀,he _ (by omega)]
  exact profile_strict hn' ht hb _ (by omega)

/-- The exterior comparison for the last weight, including the
one-site case. -/
theorem exterior_iff {θ : ℝ} (hn : 0 < n) (ht : 0 < θ) (hu : θ ≤ angle n) :
    step (profile n θ) (n-1) ≤ rate θ ↔ cut (n+1) ≤ rate θ := by
  have hc := hu.trans (angle_mem hn).2
  have hs : 0 < sin (n*θ/2) := pos_of_mul_pos_right (profile_denom hn ht hu) (by norm_num)
  have hs' := sin_pos_of_pos_of_lt_pi (half_pos ht) (show θ/2 < π by linarith [pi_pos])
  have he : step (profile n θ) (n-1) - rate θ =
      sin (θ/2) / sin (n*θ/2) * cos (((n:ℝ)+1)*θ/2) := by
    rw [profile_weights,Nat.cast_sub hn,Nat.cast_one,
      show ((n:ℝ)-1+1-((n:ℝ)+1)/2)*θ = n*θ/2-θ/2 by ring,
      show ((n:ℝ)+1)*θ/2 = n*θ/2+θ/2 by ring,cos_sub,cos_add]
    have ht' : rate θ = 2 * sin (θ/2)^2 := by
      rw [rate,sin_sq_eq_half_sub,show 2*(θ/2) = θ by ring]
      ring
    rw [ht',div_mul_eq_mul_div,div_mul_eq_mul_div,sub_eq_iff_eq_add]
    apply (mul_right_cancel₀ hs.ne')
    rw [add_mul,div_mul_cancel₀ _ hs.ne',div_mul_cancel₀ _ hs.ne']
    ring
  have hm : ((n:ℝ)+1)*θ/2 ∈ Set.Icc 0 π := by
    constructor
    · positivity
    linarith [angle_bound hn hu]
  have hm' : π/2 ∈ Set.Icc 0 π := ⟨by positivity, by linarith [pi_pos]⟩
  have he' (x : ℝ) : sin (θ/2) / sin (n*θ/2) * x ≤ 0 ↔ x ≤ 0 := by
    have h' := div_pos hs' hs
    exact ⟨fun h => le_of_not_gt (fun hx => h.not_gt (mul_pos h' hx)),
      fun h => mul_nonpos_of_nonneg_of_nonpos h'.le h⟩
  rw [← sub_nonpos,he,he',
    ← cos_pi_div_two,strictAntiOn_cos.le_iff_ge hm hm',cut,
    rate_strict.le_iff_le (angle_mem (Nat.succ_pos n)) ⟨ht.le,hc⟩,
    angle,Nat.cast_succ,div_le_iff₀ (by positivity),div_le_iff₀ (by positivity)]
  constructor <;> intro h <;> linarith

end Arithmetic.Shear

end
end Support

end Papers.HeineShephard
