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

public import Mathlib.Order.Interval.Finset.Nat
public import Papers.HeineShephard.Reduction.BoundaryStep
public import Papers.HeineShephard.Reduction.ShiftFrame
public import Papers.HeineShephard.VolumePolynomial.CornerAreaIdentity

namespace Papers.HeineShephard

/-! The distinguished parameter values and their first Dirichlet
eigenvectors. -/

@[expose] public section Cuts
noncomputable section

open Real
namespace Arithmetic.Shear

/-- Spectral parameter one minus the cosine of the angle. -/
def rate (θ : ℝ) : ℝ := 1 - cos θ

/-- Fundamental angle π/n for an n-step path. -/
def angle (n : ℕ) : ℝ := π / n

/-- Threshold one minus the cosine of the fundamental angle. -/
def cut (n : ℕ) : ℝ := rate (angle n)

theorem rate_strict : StrictMonoOn rate (Set.Icc 0 π) := by
  intro x hx y hy h
  exact sub_lt_sub_left (strictAntiOn_cos hx hy h) _

@[simp] theorem rate_zero : rate 0 = 0 := by simp [rate]

theorem rate_continuous : Continuous rate := continuous_const.sub continuous_cos

variable {n m : ℕ}

theorem angle_pos (hn : 0 < n) : 0 < angle n := div_pos pi_pos (by positivity)

theorem angle_mem (hn : 0 < n) : angle n ∈ Set.Icc 0 π := by
  refine ⟨(angle_pos hn).le,?_⟩
  exact div_le_self pi_pos.le (by exact_mod_cast hn)

theorem angle_lt (hn : 0 < n) (hnm : n < m) : angle m < angle n := by
  apply div_lt_div_of_pos_left pi_pos (by positivity)
  exact_mod_cast hnm

theorem angle_mul (hn : 0 < n) : (n : ℝ) * angle n = π := by
  unfold angle
  field_simp

theorem cut_pos (hn : 0 < n) : 0 < cut n := by
  have h := rate_strict ⟨le_rfl,pi_pos.le⟩ (angle_mem hn) (angle_pos hn)
  rwa [rate_zero] at h

theorem cut_lt (hn : 0 < n) (hnm : n < m) : cut m < cut n :=
  rate_strict (angle_mem (by omega)) (angle_mem hn) (angle_lt hn hnm)

theorem cut_le (hn : 0 < n) (hnm : n ≤ m) : cut m ≤ cut n := by
  rcases lt_or_eq_of_le hnm with h|h
  · exact (cut_lt hn h).le
  · rw [h]

theorem cut_four : 1/4 < cut 4 := by
  norm_num only [cut,rate,angle,Nat.cast_ofNat,cos_pi_div_four]
  nlinarith [sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)]

theorem cut_five : cut 5 < 1/4 := by
  norm_num only [cut,rate,angle,Nat.cast_ofNat,cos_pi_div_five]
  nlinarith [sq_sqrt (show (0:ℝ) ≤ 5 by norm_num), sqrt_nonneg (5:ℝ)]

theorem cut_small (hn : 5 ≤ n) : cut n < 1/4 :=
  lt_of_le_of_lt (cut_le (by norm_num) hn) cut_five

theorem small_cut_index (hn : 0 < n) (h : cut n < 1 / 4) : 5 ≤ n := by
  by_contra! h'
  exact (cut_le hn (show n ≤ 4 by omega)).not_gt (h.trans cut_four)

theorem find_phase {l : ℝ} (hl : 0 < l) (hl' : l < 1 / 4) :
    ∃ n : ℕ, 4 ≤ n ∧ ∃ θ : ℝ, angle (n+1) < θ ∧ θ ≤ angle n ∧ rate θ = l := by
  let θ := arccos (1-l)
  have ht : 0 < θ := arccos_pos.mpr (by linarith)
  have he : rate θ = l := by
    rw [rate, show cos θ = 1-l from cos_arccos (by linarith) (by linarith)]
    ring
  have ht' : θ < angle 4 := by
    apply (rate_strict.lt_iff_lt ⟨ht.le, arccos_le_pi _⟩ (angle_mem (by norm_num))).mp
    rw [he]
    exact hl'.trans cut_four
  let n := ⌊π/θ⌋₊
  have hn : 4 ≤ n := by
    apply Nat.le_floor
    rw [le_div_iff₀ ht]
    unfold angle at ht'
    norm_num at ht' ⊢
    linarith
  refine ⟨n,hn,θ,?_,?_,he⟩
  · have h := (div_lt_iff₀ ht).mp (show π/θ < (n:ℝ)+1 from Nat.lt_floor_add_one _)
    rw [angle,div_lt_iff₀ (by positivity),Nat.cast_add,Nat.cast_one]
    linarith
  · have h := (le_div_iff₀ ht).mp (Nat.floor_le (div_pos pi_pos ht).le)
    rw [angle,le_div_iff₀ (by positivity)]
    unfold n
    linarith

/-- Discrete sine profile at the fundamental angle. -/
def sineMode (n : ℕ) (j : ℕ) : ℝ := sin (j * angle n)

theorem sine_step (x θ : ℝ) :
    (sin x - sin (x-θ)) - (sin (x+θ) - sin x) = 2 * rate θ * sin x := by
  rw [rate, sin_sub, sin_add]
  ring

theorem sine_mode (hn : 2 ≤ n) : Mode n (cut n) (sineMode n) := by
  have hn' : 0 < n := by omega
  refine ⟨⟨by simp [sineMode], by rw [sineMode, angle_mul hn', sin_pi]⟩, ?_, ?_⟩
  · intro j hj hj'
    apply sin_pos_of_pos_of_lt_pi (mul_pos (by positivity) (angle_pos hn'))
    rw [← angle_mul hn']
    exact mul_lt_mul_of_pos_right (by exact_mod_cast hj') (angle_pos hn')
  · intro j _
    simp only [step,sineMode,cut,Nat.cast_add,Nat.cast_one]
    convert sine_step (((j:ℝ)+1)*angle n) (angle n) using 1
    ring_nf

end Arithmetic.Shear

end
end Cuts

/-! Minimization over paths of arbitrary finite length and a uniform
lower bound on the area in the interval used for the shear section. -/

@[expose] public section Optimum
noncomputable section
open Finset

namespace Arithmetic.Shear

/-- Path attaining the minimum score among paths of every finite length. -/
structure Optimal (n : ℕ) (l : ℝ) (u : Vertices) : Prop extends Path n u where
  lower : ∀ (m : ℕ) (x : Vertices), Path m x → score n l u ≤ score m l x

variable {n : ℕ} {u : Vertices} {l : ℝ}

theorem Stationary.optimal (hu : Stationary n l u) (hp : Path n u)
    (hn : 2 ≤ n) (hlo : cut (n + 1) ≤ l) (hhi : l ≤ cut n) : Optimal n l u := by
  have hl := (cut_pos (Nat.succ_pos n)).le.trans hlo
  refine ⟨hp,?_⟩
  intro m x hx
  induction m generalizing x with
  | zero => exact (lt_irrefl _ hx.pos).elim
  | succ m ih =>
    rcases le_or_gt (m+1) n with h|h
    · obtain ⟨y,hy,he⟩ := hx.extend h l
      rw [← he]
      exact hu.minimum hp (sine_mode hn) hhi hy
    · have hm : 2 ≤ m+1 := by omega
      have hc : cut (m+1) ≤ l := (cut_le (Nat.succ_pos n) h).trans hlo
      obtain ⟨y,hy,he⟩ := shorten_by_mode hx hm (sine_mode hm) hc hl
      exact (ih _ hy).trans he

/-- Four-step comparison path through 0, 1/6, 1/2, 5/6 and 1. -/
def baseline : Vertices
  | 0 => 0
  | 1 => 1/6
  | 2 => 1/2
  | 3 => 5/6
  | _ => 1

theorem baseline_path : Path 4 baseline := by
  refine ⟨rfl,rfl,?_⟩
  intro j hj
  have h : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by omega
  rcases h with rfl|rfl|rfl|rfl <;> norm_num [step,baseline]

theorem baseline_stationary : Stationary 4 (1/4) baseline := by
  intro j hj
  have h : j = 0 ∨ j = 1 ∨ j = 2 := by omega
  rcases h with rfl|rfl|rfl <;> norm_num [step,baseline]

theorem baseline_optimal : Optimal 4 (1/4) baseline :=
  baseline_stationary.optimal baseline_path (by norm_num) cut_five.le cut_four.le

theorem baseline_area : massArea 4 baseline = 19/36 := by
  norm_num [massArea,sum_range_succ,baseline]

theorem Optimal.area (h : Optimal n l u) (hl : l < 1 / 4) : 19/36 ≤ massArea n u := by
  have h₁ := h.lower 4 baseline baseline_path
  have h₂ := baseline_optimal.lower n u h.toPath
  simp only [score,baseline_area] at h₁ h₂
  by_contra! h'
  linarith [mul_pos (sub_pos.mpr hl) (sub_pos.mpr h')]

theorem Optimal.large (h : Optimal n l u) (hl : l < 1 / 4) : 1/2 < massArea n u := by
  linarith [h.area hl]

theorem Optimal.of_same_score (h : Optimal n l u)
    {m : ℕ} {v : Vertices} (hv : Path m v) (he : score m l v = score n l u) :
    Optimal m l v :=
  ⟨hv,fun k x hx => he.trans_le (h.lower k x hx)⟩

end Arithmetic.Shear

end
end Optimum

/-! The two energies of a finite law. For integer locations, they
are exactly the path area and the sum of squares of its increments. -/

@[expose] public section Law
noncomputable section
open Finset

namespace Arithmetic.Shear

/-- Piecewise linear tent function of height one supported on [−1,1]. -/
def tent (x : ℝ) := max (1 - |x|) 0

theorem tent_eq (x : ℝ) : tent x = (|x+1| + |x-1|)/2 - |x| := by
  simp only [tent, abs_eq_max_neg]
  grind

variable {ι : Type} [Fintype ι]

/-- Weighted sum of absolute spacings between two lists of positions. -/
def spacing (w t u : ι → ℝ) := ∑ i, ∑ j, w i * w j * |t i - u j|

/-- Self-spacing energy of the weighted positions. -/
def energy (w t : ι → ℝ) := spacing w t t

/-- Weighted overlap measured by the tent kernel of the pairwise differences. -/
def collision (w t : ι → ℝ) := ∑ i, ∑ j, w i * w j * tent (t i - t j)

/-- Nonnegative weights summing to one. -/
def Law (w : ι → ℝ) : Prop := (∀ i, 0 ≤ w i) ∧ ∑ i, w i = 1

/-- Total weight strictly below the indicated threshold. -/
def cumulative (w : ι → ℝ) (t : ι → ℕ) : Vertices :=
  fun k => ∑ i, if t i < k then w i else 0

theorem cumulative_step (w : ι → ℝ) (t : ι → ℕ) (k : ℕ) :
    step (cumulative w t) k = ∑ i, if t i = k then w i else 0 := by
  rw [step,cumulative,cumulative,← sum_sub_distrib]
  apply sum_congr rfl
  intro i _
  split_ifs <;> first | omega | ring

variable {w : ι → ℝ} {n : ℕ} {t : ι → ℕ}

theorem Law.complement (hw : Law w) (t : ι → ℕ) (k : ℕ) :
    1 - cumulative w t k = ∑ i, if k ≤ t i then w i else 0 := by
  rw [← hw.2,cumulative,← sum_sub_distrib]
  apply sum_congr rfl
  intro i _
  split_ifs <;> first | omega | ring

theorem Law.path (hw : Law w) (ht : ∀ i, t i < n) : Path n (cumulative w t) := by
  refine ⟨by simp [cumulative],by simp [cumulative,ht,hw.2],?_⟩
  intro k _
  rw [cumulative_step]
  exact sum_nonneg fun i _ => by split <;> simp [hw.1 i]

theorem tent_nat (i j : ℕ) :
    tent ((i:ℝ) - j) = if i = j then 1 else 0 := by
  rcases lt_trichotomy i j with h|h|h
  · have h' : (i:ℝ) + 1 ≤ j := by exact_mod_cast h
    rw [ite_eq_right h.ne, tent, abs_of_nonpos (by linarith),max_eq_right (by linarith)]
  · simp [h,tent]
  · have h' : (j:ℝ) + 1 ≤ i := by exact_mod_cast h
    rw [ite_eq_right h.ne', tent, abs_of_nonneg (by linarith),max_eq_right (by linarith)]

theorem crossing_count (i j : ℕ) (hj : j < n) :
    (∑ k ∈ range n, if i < k ∧ k ≤ j then (1:ℝ) else 0) = ↑(j-i) := by
  rw [sum_boole]
  have h : (range n).filter (fun k => i < k ∧ k ≤ j) = Ioc i j := by
    ext k
    simp only [mem_filter,mem_range,mem_Ioc]
    omega
  rw [h,Nat.card_Ioc]

theorem distance_cuts (i j : ℕ) (hi : i < n) (hj : j < n) :
    |(i:ℝ)-j| = ∑ k ∈ range n,
       ((if i < k ∧ k ≤ j then (1:ℝ) else 0) + (if j < k ∧ k ≤ i then 1 else 0)) := by
  rw [sum_add_distrib,crossing_count i j hj,crossing_count j i hi]
  rcases le_total i j with h|h
  · rw [Nat.sub_eq_zero_of_le h,Nat.cast_zero,Nat.cast_sub h,
      abs_of_nonpos (sub_nonpos.mpr (by exact_mod_cast h))]
    ring
  · rw [Nat.sub_eq_zero_of_le h,Nat.cast_zero,Nat.cast_sub h,
      abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast h))]
    ring

theorem permute (f : ι → ι → ℕ → ℝ) :
    (∑ i, ∑ j, ∑ k ∈ range n, f i j k) = ∑ k ∈ range n, ∑ i, ∑ j, f i j k := by
  simp_rw [show ∀ i, (∑ j, ∑ k ∈ range n, f i j k) =
      ∑ k ∈ range n, ∑ j, f i j k from fun _ => sum_comm]
  exact sum_comm

theorem collision_nat (w : ι → ℝ) (ht : ∀ i, t i < n) :
    collision w (fun i => (t i:ℝ)) = kinetic n (cumulative w t) := by
  have h (i j : ι) : tent ((t i:ℝ) - t j) =
      ∑ k ∈ range n, if t i = k ∧ t j = k then (1:ℝ) else 0 := by
    rw [tent_nat]
    simp [ite_and,ht,eq_comm]
  unfold collision kinetic
  simp_rw [h,mul_sum]
  rw [permute]
  apply sum_congr rfl
  intro k _
  rw [cumulative_step,sq,sum_mul]
  apply sum_congr rfl
  intro i _
  rw [mul_sum]
  apply sum_congr rfl
  intro j _
  split_ifs <;> simp_all

theorem energy_nat (hw : Law w) (ht : ∀ i, t i < n) :
    energy w (fun i => (t i:ℝ)) = 2 * massArea n (cumulative w t) := by
  unfold energy spacing massArea
  simp_rw [fun i j => distance_cuts (t i) (t j) (ht i) (ht j),mul_sum]
  rw [permute]
  apply sum_congr rfl
  intro k _
  rw [two_mul,hw.complement,cumulative]
  conv_rhs => rhs; rw [mul_comm]
  simp only [sum_mul,mul_sum,← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  by_cases hi : t i < k <;> by_cases hj : t j < k <;>
    simp [hi,hj,mul_comm,show (k ≤ t i) = (¬ t i < k) by simp,
      show (k ≤ t j) = (¬ t j < k) by simp]

theorem Optimal.integer_bound {m : ℕ} {l : ℝ} {u : Vertices} (ho : Optimal m l u)
    (hw : Law w) (s : ι → ℤ) :
    2 * score m l u ≤ collision w (fun i => s i) + l * energy w (fun i => s i) := by
  let b : ℤ := ∑ i, |s i|
  have hb (i : ι) : 0 ≤ s i + b := by
    have h : |s i| ≤ b := single_le_sum (f := fun j => |s j|)
      (fun j _ => abs_nonneg _) (mem_univ i)
    linarith [neg_le_abs (s i)]
  let t : ι → ℕ := fun i => (s i + b).toNat
  let n : ℕ := (∑ i, t i) + 1
  have ht (i : ι) : t i < n :=
    Nat.lt_succ_of_le (single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ i))
  have hs (i j : ι) : (s i:ℝ) - s j = (t i:ℝ) - t j := by
    have he (i : ι) : (t i : ℝ) = (s i:ℝ) + (b:ℝ) := by
      exact_mod_cast Int.toNat_of_nonneg (hb i)
    rw [he,he]
    ring
  unfold collision energy spacing
  simp_rw [hs]
  change _ ≤ collision w (fun i => (t i:ℝ)) + l * energy w (fun i => (t i:ℝ))
  rw [collision_nat w ht, energy_nat hw ht]
  have h := ho.lower _ _ (hw.path ht)
  unfold score at h ⊢
  linarith

end Arithmetic.Shear

end
end Law

/-! A path is realized by a centrally symmetric polygon whose generators
are the increments of the path at consecutive integer slopes. -/

@[expose] public section Zonogon
noncomputable section
open Finset VolumePolynomials

namespace Arithmetic.Shear

variable {ι : Type} [Fintype ι]

theorem spacing_symm (w t u : ι → ℝ) : spacing w t u = spacing w u t := by
  unfold spacing
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  rw [mul_comm (w j), abs_sub_comm]

theorem spacing_shift (w t : ι → ℝ) :
    spacing w t (fun j => t j + 1) = energy w t + collision w t := by
  suffices h : spacing w (fun j => t j + 1) t + spacing w t (fun j => t j + 1) =
      2 * (energy w t + collision w t) by
    rw [spacing_symm] at h
    linarith
  simp only [energy,spacing,collision,← sum_add_distrib, mul_sum]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  rw [tent_eq,add_sub_right_comm,sub_add_eq_sub_sub]
  ring

/-- Zonogon generated by weighted centred segments in the slope directions. -/
def zonogon (w t : ι → ℝ) : K2 :=
  ∑ i, w i • bar (t i,1)

theorem shear_zonogon (w t : ι → ℝ) :
    shear (zonogon w t) = zonogon w (fun i => t i + 1) := by
  change mapBodyHom R (∑ i, w i • bar (t i,1)) = _
  rw [map_sum]
  apply sum_congr rfl
  intro i _
  change mapBody R _ = _
  rw [mapBody_smul,bar_map,R_apply]

variable {w : ι → ℝ}

theorem Law.ht_zonogon (hw : Law w) (t : ι → ℝ) : ht (zonogon w t) = 1 := by
  unfold ht zonogon
  rw [breadth_sum]
  refine Eq.trans ?_ hw.2
  apply sum_congr rfl
  intro i _
  rw [breadth_smul _ _ (hw.1 i),breadth_bar,yAxis_apply,abs_one,mul_one]

theorem Law.polar_zonogon (hw : Law w) (t u : ι → ℝ) :
    polar (zonogon w t) (zonogon w u) = spacing w t u := by
  unfold zonogon spacing
  rw [polar_sum_left]
  apply sum_congr rfl
  intro i _
  rw [polar_sum_right]
  apply sum_congr rfl
  intro j _
  rw [polar_smul_left _ _ (hw.1 i),polar_smul_right _ _ (hw.1 j),polar_bars]
  simp [mul_assoc]

theorem Law.area_zonogon (hw : Law w) (t : ι → ℝ) :
    2 * area (zonogon w t) = energy w t := by
  rw [← polar_self,hw.polar_zonogon]
  rfl

theorem Law.mixed_zonogon (hw : Law w) (t : ι → ℝ) :
    2 * mixed (zonogon w t) = energy w t + collision w t := by
  rw [← polar_eq,shear_zonogon,hw.polar_zonogon,spacing_shift]

variable {n : ℕ} {u : Vertices}

/-- Successive path increments used as weights. -/
def weights (n : ℕ) (u : Vertices) : Fin n → ℝ := fun i => step u i

theorem Path.law (hu : Path n u) : Law (weights n u) := by
  refine ⟨fun i => hu.inc _ i.isLt,?_⟩
  unfold weights
  rw [Fin.sum_univ_eq_sum_range (step u),hu.sum_steps]

theorem weights_step (u : Vertices) {k : ℕ} (hk : k < n) :
    step (cumulative (weights n u) Fin.val) k = step u k := by
  rw [cumulative_step,sum_eq_single (⟨k,hk⟩ : Fin n)]
  · simp [weights]
  · intro i _ hi
    exact ite_eq_right (fun h => hi (Fin.ext h))
  · simp

theorem Path.cumulative_eq (hu : Path n u) {k : ℕ} (hk : k ≤ n) :
    cumulative (weights n u) Fin.val k = u k := by
  induction k with
  | zero => simp [cumulative,hu.start]
  | succ k ih =>
    have h := weights_step u hk
    unfold step at h
    linarith [ih (by omega)]

theorem Path.zonogon_values (hu : Path n u) :
    let K := zonogon (weights n u) (fun i => (i.val : ℝ))
    ht K = 1 ∧ area K = massArea n u ∧ mixed K = massArea n u + kinetic n u / 2 := by
  let t := fun i : Fin n => (i.val:ℝ)
  have he : energy (weights n u) t = 2 * massArea n u := by
    rw [energy_nat hu.law (fun i => i.isLt)]
    unfold massArea
    congr 1
    apply sum_congr rfl
    intro k hk
    rw [hu.cumulative_eq (mem_range.mp hk).le]
  have hc : collision (weights n u) t = kinetic n u := by
    rw [collision_nat (weights n u) (fun i => i.isLt)]
    apply sum_congr rfl
    intro k hk
    rw [weights_step u (mem_range.mp hk)]
  exact ⟨hu.law.ht_zonogon t,by linarith [hu.law.area_zonogon t],
    by linarith [hu.law.mixed_zonogon t]⟩

theorem Path.zonogon (hu : Path n u) :
    ∃ K : K2, ht K = 1 ∧ area K = massArea n u ∧
      mixed K = massArea n u + kinetic n u/2 := by
  exact ⟨_, hu.zonogon_values⟩

end Arithmetic.Shear

end
end Zonogon

/-! Decomposition of the finite corner kernel into the contributions
of the upward and downward chains. Horizontal edges are kept separate. -/

@[expose] public section EdgePair
noncomputable section
open VolumePolynomials VolumePolynomials.PlanarEdges

namespace Arithmetic.Shear

/-- Positive part of the vertical edge displacement. -/
def up (e : P2) := max e.2 0
/-- Magnitude of the negative part of the vertical edge displacement. -/
def dn (e : P2) := max (-e.2) 0
/-- Horizontal length contributed by a horizontal edge, zero for other edges. -/
def flat (e : P2) := if e.2 = 0 then |e.1| else 0
/-- Horizontal displacement divided by the signed vertical displacement. -/
def slope (e : P2) := e.1 / e.2

/-- Every nonhorizontal edge under consideration has the indicated slope. -/
def Aligned (e : P2) (s : ℝ) := e.2 ≠ 0 → e.1 = s * e.2

variable {e f : P2} {s t : ℝ}

theorem aligned_slope (e : P2) : Aligned e (slope e) := by
  intro he
  exact (div_mul_cancel₀ _ he).symm

theorem Aligned.shear (h : Aligned e s) : Aligned (R e) (s+1) := by
  rw [R_apply]
  intro he
  change e.1 + e.2 = (s+1)*e.2
  rw [h he]
  ring

theorem up_R (e : P2) : up (R e) = up e := by simp [up]

theorem dn_R (e : P2) : dn (R e) = dn e := by simp [dn]

theorem flat_R (e : P2) : flat (R e) = flat e := by
  simp only [flat,R_apply]
  split <;> simp_all

theorem flat_nonneg (e : P2) : 0 ≤ flat e := by
  unfold flat
  split <;> simp

theorem up_add_dn (e : P2) : up e + dn e = |e.2| := by
  simp only [up,dn,abs_eq_max_neg]
  grind

theorem up_mul_dn (e f : P2) :
    up e * up f + dn e * dn f = max (e.2*f.2) 0 := by
  unfold up dn
  rcases le_total 0 e.2 with h|h <;> rcases le_total 0 f.2 with k|k
  · rw [max_eq_left h,max_eq_left k,max_eq_right (neg_nonpos.mpr h),
      zero_mul,add_zero,max_eq_left (mul_nonneg h k)]
  · rw [max_eq_right k,mul_zero,max_eq_right (neg_nonpos.mpr h),
      zero_mul,zero_add,max_eq_right (mul_nonpos_of_nonneg_of_nonpos h k)]
  · rw [max_eq_right h,zero_mul,max_eq_right (neg_nonpos.mpr k),
      mul_zero,zero_add,max_eq_right (mul_nonpos_of_nonpos_of_nonneg h k)]
  · rw [max_eq_right h,zero_mul,zero_add,max_eq_left (neg_nonneg.mpr h),
      max_eq_left (neg_nonneg.mpr k),neg_mul_neg,max_eq_left (mul_nonneg_of_nonpos_of_nonpos h k)]

theorem Aligned.width (h : Aligned e s) :
    |e.1| = flat e + up e * |s| + dn e * |s| := by
  rw [add_assoc,← add_mul,up_add_dn,flat]
  by_cases he : e.2 = 0
  · simp [he]
  rw [ite_eq_right he,zero_add,h he,abs_mul,mul_comm]

theorem overlap (s t : ℝ) :
    2 * (if 0 < s*t then min |s| |t| else 0) = |s| + |t| - |s-t| := by
  simp only [mul_pos_iff,abs_eq_max_neg]
  grind

theorem pair_split (he : Aligned e s) (hf : Aligned f t) :
    2 * pairKernel e f =
      (up e * up f + dn e * dn f) * (|s| + |t| - |s-t|) := by
  rw [pairKernel_eq_min,up_mul_dn]
  by_cases h : 0 < e.2*f.2
  · have hs := he (left_ne_zero_of_mul h.ne')
    have ht := hf (right_ne_zero_of_mul h.ne')
    rw [max_eq_left h.le, hs,ht,abs_mul,abs_mul,
      show s*e.2*(t*f.2) = s*t*(e.2*f.2) by ring]
    simp only [
      mul_pos_iff_of_pos_right h,and_iff_left h,← overlap]
    have hd : e.2*f.2 = |e.2| * |f.2| := by rw [← abs_mul,abs_of_pos h]
    rw [hd]
    split
    · rw [show |s| * |e.2| * |f.2| = |e.2| * |f.2| * |s| by ring,
        show |e.2| * (|t| * |f.2|) = |e.2| * |f.2| * |t| by ring,
        ← mul_min_of_nonneg _ _ (mul_nonneg (abs_nonneg _) (abs_nonneg _))]
      ring
    · ring
  · simp [h,max_eq_right (le_of_not_gt h)]

end Arithmetic.Shear

end
end EdgePair

/-! Exact finite-slope integral formulas for pairs of polygons. -/

@[expose] public section EdgeEnergy
noncomputable section
open Finset VolumePolynomials VolumePolynomials.PlanarEdges VolumePolynomials.PlanarCorner

namespace Arithmetic.Shear

variable {ι : Type} [Fintype ι]

/-- Weighted sum of absolute positions. -/
def moment (w t : ι → ℝ) := ∑ i, w i * |t i|

theorem Law.sum_overlap {w q : ι → ℝ} (hw : Law w) (hq : Law q) (t s : ι → ℝ) :
    (∑ i, ∑ j, w i * q j * (|t i| + |s j| - |t i - s j|)) =
      moment w t + moment q s - ∑ i, ∑ j, w i * q j * |t i - s j| := by
  simp only [mul_sub,mul_add,sum_sub_distrib,sum_add_distrib]
  congr 2
  · unfold moment
    apply sum_congr rfl
    intro i _
    rw [← sum_mul,← mul_sum,hq.2,mul_one]
  · unfold moment
    rw [sum_comm]
    apply sum_congr rfl
    intro j _
    rw [← sum_mul,← sum_mul,hw.2,one_mul]

variable {e f : ι → P2} {t s : ι → ℝ} {K L : K2}

theorem edge_laws (h : Represents K e) (hh : height K = 1) :
    Law (up ∘ e) ∧ Law (dn ∘ e) :=
  ⟨⟨fun _ => le_max_right _ _,h.signed_variation.2.1.trans hh⟩,
    ⟨fun _ => le_max_right _ _,h.signed_variation.2.2.2.trans hh⟩⟩

theorem edge_width (h : Represents K e) (he : ∀ i, Aligned (e i) (t i)) :
    2 * width K = (∑ i, flat (e i)) + moment (up ∘ e) t + moment (dn ∘ e) t := by
  rw [← h.total_variation.1]
  simp only [fun i => (he i).width,sum_add_distrib,moment,Function.comp_apply]

theorem edge_polar (h : Represents K e) (k : Represents L f)
    (hh : height K = 1) (hk : height L = 1)
    (he : ∀ i, Aligned (e i) (t i)) (hf : ∀ i, Aligned (f i) (s i))
    (hp : up ∘ f = up ∘ e) (hq : dn ∘ f = dn ∘ e) :
    2 * polar K L = (∑ i, flat (e i)) + (∑ i, flat (f i)) +
      spacing (up ∘ e) t s + spacing (dn ∘ e) t s := by
  have hw := edge_width h he
  have hv := edge_width k hf
  rw [hp,hq] at hv
  obtain ⟨hu,hd⟩ := edge_laws h hh
  have hc : 2 * cornerPairing e f =
      (moment (up ∘ e) t + moment (up ∘ e) s - spacing (up ∘ e) t s) +
      (moment (dn ∘ e) t + moment (dn ∘ e) s - spacing (dn ∘ e) t s) := by
    unfold spacing cornerPairing
    rw [← hu.sum_overlap hu,← hd.sum_overlap hd]
    simp only [mul_sum,← sum_add_distrib]
    apply sum_congr rfl
    intro i _
    apply sum_congr rfl
    intro j _
    rw [pair_split (he i) (hf j), add_mul]
    simp only [Function.comp_apply,show up (f j) = up (e j) from congrFun hp j,
      show dn (f j) = dn (e j) from congrFun hq j]
  rw [polar,h.mixedArea_identity k,hh,hk]
  linarith

theorem represents_shear (h : Represents K e) :
    Represents (shear K) (R ∘ e) := by
  intro A
  let U := tilt (-1) 1
  have hinv : mapBody R (mapBody U A) = A := by
    rw [mapBody_comp]
    simp only [U,R,tilt_comp,mul_one,neg_add_cancel,tilt_id]
    exact ConvexBody.ext (by simp)
  have hp := polar_tilt (mapBody U A) K 1 1
  change polar (mapBody R _) (shear K) = _ at hp
  rw [hinv,abs_one,one_mul] at hp
  change polar A (shear K) = 2 * PlanarMixedForm.mixedArea _ (mapBody U A) K at hp
  rw [h] at hp
  change polar A (shear K) = _
  rw [hp]
  apply sum_congr rfl
  intro i _
  rw [support_mapBody]
  congr 1
  apply ContinuousLinearMap.ext
  intro x
  simp [U]
  ring

theorem edges_formula (h : Represents K e) (hh : height K = 1) :
    4 * area K = 2 * (∑ i, flat (e i)) +
      energy (up ∘ e) (slope ∘ e) + energy (dn ∘ e) (slope ∘ e) ∧
    4 * (mixed K - area K) =
      collision (up ∘ e) (slope ∘ e) + collision (dn ∘ e) (slope ∘ e) := by
  have he : ∀ i, Aligned (e i) ((slope ∘ e) i) := fun _ => aligned_slope _
  have hs : height (shear K) = 1 := by
    rw [height,ht_volume,shear,R,ht_tilt,abs_one,one_mul,← ht_volume]
    exact hh
  have ha := edge_polar h h hh hh he he rfl rfl
  have hm := edge_polar h (represents_shear h) hh hs he
    (fun i => (he i).shear) (funext (fun _ => up_R _)) (funext (fun _ => dn_R _))
  rw [polar_self] at ha
  rw [polar_eq,spacing_shift,spacing_shift] at hm
  simp only [Function.comp_apply,flat_R] at hm
  unfold energy at *
  constructor <;> linarith

end Arithmetic.Shear

end
end EdgeEnergy

end Papers.HeineShephard
