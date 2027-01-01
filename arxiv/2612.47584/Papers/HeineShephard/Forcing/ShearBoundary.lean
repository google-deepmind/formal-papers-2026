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

public import Mathlib.Analysis.Calculus.LocalExtr.Basic
public import Papers.HeineShephard.Sections.Horizontal

/-!
# The boundary in Figure 4

Here `V` is the mixed area, so the vertical coordinate in the manuscript is
`D = V - A`. At each transition the optimal path with an extra terminal
zero drop and the symmetric optimal path have the same energy. Their affine
interpolants give the entire straight portion of the boundary. The adjacent
open phases give strictly increasing areas as the price decreases.
-/

@[expose] public section
noncomputable section

namespace Papers.HeineShephard.Arithmetic.Shear

open Real Finset Filter _root_.Set VolumePolynomials
open scoped Topology

variable {m n k : ℕ} {u v : Vertices} {l A V : ℝ}

/-- The symmetric profile at the transition starts the arc at area `n/8`. -/
theorem profile_corner_area (hn : 2 ≤ n) :
    massArea n (profile n (angle n)) = n / 8 := by
  have hp : 0 < n := by omega
  have hs : 0 < sin (angle n) := sin_pos_of_pos_of_lt_pi (angle_pos hp)
    ((angle_lt (by decide : 0 < 1) (show 1 < n from hn)).trans_eq (by simp [angle]))
  let f (j : ℕ) := sin (2 * (j * angle n) - angle n)
  have he (j : ℕ) :
      8 * sin (angle n) * (profile n (angle n) j * (1 - profile n (angle n) j)) =
        sin (angle n) - (f (j + 1) - f j) / 2 := by
    rw [profile_cut hp]
    dsimp only [f]
    rw [Nat.cast_add, Nat.cast_one, show 2 * (((j : ℝ) + 1) * angle n) - angle n =
      2 * (j * angle n) + angle n by ring, sin_add, sin_sub, cos_two_mul]
    ring
  apply mul_left_cancel₀ (show 8 * sin (angle n) ≠ 0 by positivity)
  rw [massArea, mul_sum]
  simp_rw [he]
  rw [sum_sub_distrib, ← sum_div, sum_range_sub f, sum_const, card_range, nsmul_eq_mul]
  have hfn : f n = f 0 := by
    dsimp only [f]
    rw [angle_mul hp, sin_two_pi_sub]
    simp
  rw [hfn]
  ring

private theorem area_antitone {p q : ℝ} (hu : Optimal n p u) (hv : Optimal m q v)
    (hpq : p < q) : massArea m v ≤ massArea n u := by
  have h := hu.lower m v hv.toPath
  have h' := hv.lower n u hu.toPath
  rw [score, score] at h h'
  by_contra! hlt
  linarith [mul_pos (sub_pos.mpr hpq) (sub_pos.mpr hlt)]

/-- On one arc the area increases strictly as the angle decreases. -/
theorem profile_area_strict (hn : 3 ≤ n) :
    StrictAntiOn (fun θ => massArea n (profile n θ)) (Icc (angle (n + 1)) (angle n)) := by
  intro x hx y hy hxy
  have hp : 0 < n := by omega
  have hn' : 2 ≤ n := by omega
  have ht := angle_pos (Nat.succ_pos n)
  have hx' : x ∈ Icc 0 π := ⟨ht.le.trans hx.1, hx.2.trans (angle_mem hp).2⟩
  have hy' : y ∈ Icc 0 π := ⟨ht.le.trans hy.1, hy.2.trans (angle_mem hp).2⟩
  have hr := rate_strict hx' hy' hxy
  have ho := profile_optimal hn' hx.1 hx.2
  have ho' := profile_optimal hn' hy.1 hy.2
  refine lt_of_le_of_ne (area_antitone ho ho' hr) ?_
  intro he
  have hl : rate x < cut n :=
    rate_strict hx' (angle_mem hp) (hxy.trans_le hy.2)
  have hs : score n (rate x) (profile n y) ≤ score n (rate x) (profile n x) := by
    have hh := ho'.lower n _ ho.toPath
    simp only [score, he] at hh ⊢
    linarith
  have hu := profile_stationary.unique ho.toPath hn' hl ho'.toPath hs
  have h₁ := profile_stationary (n := n) (θ := x) 0 (by omega)
  have h₂ := profile_stationary (n := n) (θ := y) 0 (by omega)
  simp only [step, zero_add, one_add_one_eq_two, hu 0 (by omega), hu 1 (by omega),
    hu 2 (by omega), ho.start] at h₁ h₂
  have hz : 2 * profile n x 1 - 1 = 0 :=
    (mul_eq_zero.mp (show (rate y - rate x) * (2 * profile n x 1 - 1) = 0
      by linarith)).resolve_left (sub_pos.mpr hr).ne'
  rw [hz, mul_zero] at h₁
  have hh := profile_strict hp (ht.trans_le hx.1) hx.2 2 (by omega)
  rw [step] at hh
  linarith [(ho.toPath.bounds (show 2 + 1 ≤ n by omega)).2]

private theorem optimal_area_le (hn : 2 ≤ n) (hu : Optimal m (cut n) u) :
    massArea m u ≤ (n : ℝ) / 8 := by
  have hp : 0 < n := by omega
  have hlt := angle_lt hp (Nat.lt_succ_self n)
  rw [← profile_corner_area hn]
  have ht : Tendsto (fun x => massArea n (profile n x)) (𝓝[<] angle n)
      (𝓝 (massArea n (profile n (angle n)))) :=
    (profile_area_continuous hp (angle_pos hp) le_rfl).tendsto.mono_left nhdsWithin_le_nhds
  apply ge_of_tendsto ht
  filter_upwards [(lt_mem_nhds hlt).filter_mono nhdsWithin_le_nhds,
    self_mem_nhdsWithin] with x hx hx'
  have hx' : x < angle n := hx'
  exact area_antitone (profile_optimal hn hx.le hx'.le) hu
    (rate_strict ⟨((angle_pos (Nat.succ_pos n)).trans hx).le,
      hx'.le.trans (angle_mem hp).2⟩ (angle_mem hp) hx')

private theorem interpolation (hu : Optimal n l u) (hv : Optimal n l v)
    (hs : Stationary n l u) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    Optimal n l (vary u (v - u) t) := by
  have hz : EndsZero n (v - u) := by simp [EndsZero, hu.start, hv.start, hu.finish, hv.finish]
  have hp : Path n (vary u (v - u) t) := by
    apply hu.toPath.vary hz
    intro j hj
    rw [show step (v - u) j = step v j - step u j by simp [step]; ring]
    nlinarith [mul_nonneg (sub_nonneg.mpr ht.2) (hu.inc j hj), mul_nonneg ht.1 (hv.inc j hj)]
  have he : score n l v = score n l u :=
    le_antisymm (hv.lower n _ hu.toPath) (hu.lower n _ hv.toPath)
  have hq : quad n l (v - u) = 0 := by
    have h := score_vary n l u (v - u) 1
    rw [show vary u (v - u) 1 = v by funext j; simp [vary], hs.first hz] at h
    linarith
  apply hu.of_same_score hp
  rw [score_vary, hs.first hz, hq]
  ring

private theorem append_last (hu : Optimal n l u) :
    ∃ v, Optimal (n + 1) l v ∧ massArea (n + 1) v = massArea n u ∧ v n = 1 := by
  let v : Vertices := fun j => if j ≤ n then u j else 1
  have he (j : ℕ) (hj : j ≤ n) : v j = u j := ite_eq_left hj
  have hs (j : ℕ) (hj : j < n) : step v j = step u j := by
    rw [step, he _ hj, he _ hj.le, step]
  have hz : step v n = 0 := by simp [step, v, hu.finish]
  have hp : Path (n + 1) v := by
    refine ⟨(he _ (Nat.zero_le n)).trans hu.start, by simp [v], ?_⟩
    intro j hj
    rcases (Nat.le_of_lt_succ hj).eq_or_lt with rfl | hj
    · rw [hz]
    rw [hs _ hj]
    exact hu.inc j hj
  have ha : massArea (n + 1) v = massArea n u := by
    rw [massArea, massArea, sum_range_succ, he _ le_rfl, hu.finish, sub_self, mul_zero, add_zero]
    exact sum_congr rfl fun j hj => by rw [he j (mem_range.mp hj).le]
  have hk : kinetic (n + 1) v = kinetic n u := by
    rw [kinetic, kinetic, sum_range_succ, hz, zero_pow (by decide : 2 ≠ 0), add_zero]
    exact sum_congr rfl fun j hj => by rw [hs j (mem_range.mp hj)]
  refine ⟨v, ⟨hp, ?_⟩, ha, (he n le_rfl).trans hu.finish⟩
  intro m w hw
  simpa only [score, ha, hk] using hu.lower m w hw

/-- At the next cut the straight portion begins at the limiting area of the
preceding arc and ends at the next symmetric profile. -/
theorem cut_segment (hn : 3 ≤ n) :
    let a := massArea n (profile n (angle (n + 1)))
    let b := ((n + 1 : ℕ) : ℝ) / 8
    a < b ∧ ∀ x ∈ Icc a b, ∃ u, Optimal (n + 1) (cut (n + 1)) u ∧
      massArea (n + 1) u = x := by
  have hp : 0 < n + 1 := Nat.succ_pos n
  have hn' : 2 ≤ n + 1 := by omega
  let u := profile (n + 1) (angle (n + 1))
  have hu : Optimal (n + 1) (cut (n + 1)) u :=
    profile_optimal hn' (angle_lt hp (Nat.lt_succ_self _)).le le_rfl
  obtain ⟨v, hv, hav, hvn⟩ := append_last (profile_optimal (n := n)
    (by omega) le_rfl (angle_lt (by omega : 0 < n) (Nat.lt_succ_self n)).le)
  have hau : massArea (n + 1) u = ((n + 1 : ℕ) : ℝ) / 8 := profile_corner_area hn'
  let a (t : ℝ) := massArea (n + 1) (vary u (v - u) t)
  have ha (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : Optimal (n + 1) (cut (n + 1))
      (vary u (v - u) t) := interpolation hu hv profile_stationary ht
  have ha₀ : a 0 = ((n + 1 : ℕ) : ℝ) / 8 := by simp [a, massArea_vary, hau]
  have ha₁ : a 1 = massArea n (profile n (angle (n + 1))) := by
    unfold a
    rwa [show vary u (v - u) 1 = v by funext j; simp [vary]]
  refine ⟨?_, ?_⟩
  · have hpos : 0 < step u n := profile_strict hp (angle_pos hp) le_rfl n (Nat.lt_succ_self n)
    rw [step, hu.finish] at hpos
    have hd : 0 < normSq (n + 1) (v - u) := by
      exact sum_pos' (fun _ _ => sq_nonneg _) ⟨n, Finset.mem_range.mpr (Nat.lt_succ_self n),
        sq_pos_of_ne_zero (show (v - u) n ≠ 0 by simpa [hvn] using hpos.ne')⟩
    have hmid := optimal_area_le hn' (ha (1 / 2) (by constructor <;> norm_num))
    unfold a at ha₁
    rw [massArea_vary] at hmid ha₁
    linarith
  · intro x hx
    have hc : Continuous a := by
      simp only [a, massArea_vary]
      fun_prop
    obtain ⟨t, ht, he⟩ := intermediate_value_Icc' (zero_le_one' ℝ) hc.continuousOn
      (show x ∈ Icc (a 1) (a 0) by rw [ha₀, ha₁]; exact hx)
    exact ⟨_, ha t ht, he⟩

/-- The arcs and straight portions together give a polygonal minimizer at
every admissible area. Its supporting price is strictly below the fourth cut. -/
theorem boundary_path (hA : 1 / 2 < A) :
    ∃ l, 0 < l ∧ l < cut 4 ∧ ∃ n u, Optimal n l u ∧ massArea n u = A := by
  let n := ⌊8 * A⌋₊
  have hn : 4 ≤ n := Nat.le_floor (by norm_num; linarith)
  have hn' : 2 ≤ n := by omega
  have hp : 0 < n := by omega
  have hlo : (n : ℝ) / 8 ≤ A := by
    have h : (n : ℝ) ≤ 8 * A := Nat.floor_le (by linarith)
    linarith
  have hhi : A ≤ ((n + 1 : ℕ) : ℝ) / 8 := by
    rw [Nat.cast_add, Nat.cast_one]
    have h : 8 * A < (n : ℝ) + 1 := Nat.lt_floor_add_one _
    linarith
  rcases le_total A (massArea n (profile n (angle (n + 1)))) with hl | hl
  · have hc : ContinuousOn (fun x => massArea n (profile n x))
        (Icc (angle (n + 1)) (angle n)) :=
      fun x hx => (profile_area_continuous hp
        ((angle_pos (Nat.succ_pos n)).trans_le hx.1) hx.2).continuousWithinAt
    obtain ⟨θ, hθ, he⟩ := intermediate_value_Icc' (angle_lt hp (Nat.lt_succ_self n)).le hc
      (show A ∈ Icc (massArea n (profile n (angle n)))
        (massArea n (profile n (angle (n + 1)))) by rw [profile_corner_area hn']; exact ⟨hlo, hl⟩)
    have ho := profile_optimal hn' hθ.1 hθ.2
    refine ⟨rate θ, phase_pos hp hθ.1 hθ.2, ?_, n, _, ho, he⟩
    have hu : rate θ ≤ cut n := rate_strict.monotoneOn
      ⟨((angle_pos (Nat.succ_pos n)).trans_le hθ.1).le, hθ.2.trans (angle_mem hp).2⟩
      (angle_mem hp) hθ.2
    refine lt_of_le_of_ne (hu.trans (cut_le (by decide) hn)) ?_
    intro h
    rw [h] at ho
    have ha := optimal_area_le (by decide : 2 ≤ 4) ho
    change massArea n (profile n θ) = A at he
    rw [he] at ha
    norm_num at ha
    linarith
  · obtain ⟨u, hu, he⟩ := (cut_segment (show 3 ≤ n by omega)).2 A ⟨hl, hhi⟩
    exact ⟨_, cut_pos (Nat.succ_pos n), cut_lt (by decide) (by omega : 4 < n + 1),
      _, u, hu, he⟩

private theorem contact_of_path (hu : Optimal n l u) (hl : 0 < l)
    (hA : 1 / 2 < massArea n u) (m k : ℕ) :
    attains m k l (massArea n u) (massArea n u + kinetic n u / 2) := by
  refine ⟨⟨hA, (lifted_iff m k hA).mpr hu.toPath.zonogon⟩, ?_⟩
  intro B W hB
  obtain ⟨K, hh, rfl, rfl⟩ := (lifted_iff m k hB.1).mp hB.2
  have hh' := hu.body_bound hl hh
  rw [score, cost] at hh'
  linarith

private theorem price_lt (h : attains m k l A V) : l < cut 4 := by
  by_contra! hle
  have hA := h.1.1
  let B := (A + 1 / 2) / 2
  have hB : 1 / 2 < B := by unfold B; linarith
  obtain ⟨p, hp, hp', n, u, hu, he⟩ := boundary_path hB
  have hb := contact_of_path hu hp (he.symm ▸ hB) m k
  have hh := attained_area_antitone hb h (hp'.trans_le hle)
  rw [he] at hh
  unfold B at hh
  linarith

private theorem contact_value (hl : 0 < l) (h : attains m k l A V) :
    V - A + l * A = g l := by
  have h₄ := price_lt h
  obtain ⟨n, hn, h₁, h₂⟩ := select_phase hl
    (h₄.le.trans ((cut_le (by decide : 0 < 2) (by decide : 2 ≤ 4)).trans_eq cut_two))
  have hn' : 4 ≤ n := by
    by_contra! hlt
    exact h₄.not_ge ((cut_le (Nat.succ_pos n) (show n + 1 ≤ 4 by omega)).trans h₁.le)
  obtain ⟨ha, hb, he⟩ := phase_arguments hn h₁.le h₂
  have ho := phase_optimal hn h₁.le h₂
  have harea : 1 / 2 < massArea n (profile n (argument l)) := by
    rcases hn'.eq_or_lt with rfl | hn'
    · have hlt : argument l < angle 4 := by
        apply (rate_strict.lt_iff_lt (argument_mem l) (angle_mem (by decide : 0 < 4))).mp
        rw [he]
        exact h₄
      have hh := profile_area_strict (by decide : 3 ≤ 4) ⟨ha, hb⟩ ⟨ha.trans hb, le_rfl⟩ hlt
      dsimp only at hh
      rw [profile_corner_area (by decide : 2 ≤ 4)] at hh
      norm_num at hh
      exact hh
    · have hlow : 1 / 2 < (n : ℝ) / 8 := by
        have hcast : (4 : ℝ) < n := by exact_mod_cast hn'
        linarith
      rw [← profile_corner_area hn] at hlow
      exact hlow.trans_le ((profile_area_strict (show 3 ≤ n by omega)).antitoneOn
        ⟨ha, hb⟩ ⟨ha.trans hb, le_rfl⟩ hb)
  have hc := contact_of_path ho hl harea m k
  rw [ho.value hl, score]
  have hleft := h.2 _ _ hc.1
  have hright := hc.2 _ _ h.1
  linarith

private theorem area_of_contact (hl : 0 < l) (h : attains m k l A V)
    {r : ℝ} (hd : HasDerivAt g r l) : A = r := by
  have hmin : IsLocalMin (fun p => V - A + p * A - g p) l := by
    obtain ⟨K, hh, ha, hv⟩ := (lifted_iff m k h.1.1).mp h.1.2
    filter_upwards [Ioi_mem_nhds hl] with p hp
    have hg := g_le_cost (mem_Ioi.mp hp) hh
    rw [cost, ha, hv] at hg
    rw [contact_value hl h, sub_self]
    exact sub_nonneg.mpr hg
  have hder := hmin.hasDerivAt_eq_zero
    ((((hasDerivAt_id' l).mul_const A).const_add (V - A)).sub hd)
  simpa using sub_eq_zero.mp hder

/-- All negative-slope supporting lines with two distinct points of contact,
including an unrestricted positive price. The abscissa in Figure 4 is `4A`. -/
theorem supporting_lines (m k : ℕ) {x : ℝ} (hl : 0 < l) :
    (∃ A V B W, attains m k l A V ∧ attains m k l B W ∧ A ≠ B ∧
        l * x = 4 * (V - A + l * A)) ↔
      ∃ n : ℕ, 5 ≤ n ∧ l = cut n ∧ x = n := by
  constructor
  · rintro ⟨A, V, B, W, ha, hb, hne, he⟩
    have hu := price_lt ha
    obtain ⟨n, hn, h₁, h₂⟩ := select_phase hl
      (hu.le.trans ((cut_le (by decide : 0 < 2) (by decide : 2 ≤ 4)).trans_eq cut_two))
    rcases h₂.eq_or_lt with rfl | ht
    · have hn' : 5 ≤ n := by
        by_contra! h
        exact hu.not_ge (cut_le (by omega : 0 < n) (show n ≤ 4 by omega))
      refine ⟨n, hn', rfl, ?_⟩
      rw [contact_value hl ha, g_cut hn] at he
      apply mul_left_cancel₀ hl.ne'
      linarith
    have hd := g_open_derivative hn h₁ ht
    exact (hne ((area_of_contact hl ha hd).trans (area_of_contact hl hb hd).symm)).elim
  · rintro ⟨n, hn, rfl, rfl⟩
    have hn' : 2 ≤ n := by omega
    obtain ⟨x, hx, hne⟩ := two_optimal hn'
    have ho := profile_optimal hn' (angle_lt (by omega : 0 < n) (Nat.lt_succ_self n)).le le_rfl
    have ha := contact_of_path hx hl (hx.large (cut_small hn)) m k
    have hb := contact_of_path ho hl (ho.large (cut_small hn)) m k
    refine ⟨_, _, _, _, ha, hb, hne, ?_⟩
    rw [contact_value hl ha, g_cut hn']
    ring

open MeasureTheory PolytopeGeometry

private theorem tent_integral_le (μ : Measure ℝ) [IsProbabilityMeasure μ] : Sections.T μ ≤ 1 := by
  unfold Sections.T
  calc
    _ ≤ ∫ _ : ℝ × ℝ, (1 : ℝ) ∂μ.prod μ := by
      refine integral_mono_of_nonneg (ae_of_all _ fun _ => le_max_right _ _)
        (integrable_const _) (ae_of_all _ fun z => ?_)
      exact max_le (sub_le_self _ (abs_nonneg _)) zero_le_one
    _ = 1 := by simp

/-- The upper edge in the shear section. -/
theorem deficit_le_half {K : K2} (hh : ht K = 1) : mixed K - Arithmetic.area K ≤ 1 / 2 := by
  let := Sections.left_probability hh
  let := Sections.right_probability hh
  rw [Sections.mixed_formula (by rw [hh]; norm_num)]
  linarith [tent_integral_le (Sections.leftLaw K), tent_integral_le (Sections.rightLaw K)]

private theorem finite_bar (v : P2) : IsFiniteHull (bar v : Set P2) := by
  rw [bar_as_segment, translate_segmentBody]
  exact ⟨{_, _}, Set.finite_singleton _ |>.insert _, (convexHull_pair _ _).symm⟩

private theorem finite_zonogon {ι : Type} [Fintype ι] (w t : ι → ℝ) :
    IsFiniteHull (zonogon w t : Set P2) := by
  rw [zonogon, coe_sum_body]
  exact IsFiniteHull.sum _ _ (fun i _ => (finite_bar (t i, 1)).smul (w i))

private theorem energy_mul {ι : Type} [Fintype ι] (w t : ι → ℝ) {r : ℝ} (hr : 0 ≤ r) :
    energy w (fun i => r * t i) = r * energy w t := by
  simp only [energy, spacing, ← mul_sub, abs_mul, abs_of_nonneg hr, mul_sum]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

/-- Compress a minimizing polygon horizontally and restore the missing area
by a horizontal segment. The collision term varies continuously. -/
theorem Path.fill {D : ℝ} (hu : Path n u) (ha : 0 < massArea n u)
    (hd : kinetic n u / 2 ≤ D) (hd' : D ≤ 1 / 2) :
    ∃ K : K2, IsFiniteHull (K : Set P2) ∧ ht K = 1 ∧ Arithmetic.area K = massArea n u ∧
      mixed K = massArea n u + D := by
  let w := weights n u
  let t (i : Fin n) := (i.val : ℝ)
  let f (r : ℝ) := collision w (fun i => r * t i) / 2
  have hc : Continuous f := by unfold f collision tent; fun_prop
  have hw : Law w := hu.law
  have hf₀ : f 0 = 1 / 2 := by
    simp [f, collision, tent, ← mul_sum, hw.2]
  have hf₁ : f 1 = kinetic n u / 2 := by
    obtain ⟨_, ha', hm⟩ := hu.zonogon_values
    have h₁ := hw.area_zonogon t
    have h₂ := hw.mixed_zonogon t
    simp only [f, one_mul]
    change Arithmetic.area (Shear.zonogon w t) = _ at ha'
    change mixed (Shear.zonogon w t) = _ at hm
    linarith
  obtain ⟨r, hr, he⟩ := intermediate_value_Icc' (zero_le_one' ℝ) hc.continuousOn
    (show D ∈ Icc (f 1) (f 0) by rw [hf₀, hf₁]; exact ⟨hd, hd'⟩)
  let s (i : Fin n) := r * t i
  have h₀ : energy w t = 2 * massArea n u :=
    (hw.area_zonogon t).symm.trans (congrArg (2 * ·) hu.zonogon_values.2.1)
  have h₁ := hw.area_zonogon s
  have h₂ := hw.mixed_zonogon s
  have h₃ : energy w s = r * energy w t := energy_mul _ _ hr.1
  have h₄ : collision w s / 2 = D := he
  rw [h₃, h₀] at h₁ h₂
  rcases hr.2.eq_or_lt with rfl | hr'
  · exact ⟨_, finite_zonogon w s, hw.ht_zonogon s, by linarith, by linarith⟩
  have hx := mul_pos (sub_pos.mpr hr') ha
  obtain ⟨hh, hav, hmv⟩ := widen hx (hw.ht_zonogon s)
  refine ⟨_, (finite_zonogon w s).add ((finite_bar (1, 0)).smul _), hh, ?_, ?_⟩ <;> linarith

/-- At each admissible abscissa the section is precisely a closed interval,
and a polygon realizes every point in it. -/
theorem polygon_interval (m k : ℕ) (hA : 1 / 2 < A) :
    ∃ b : ℝ, (∀ D : ℝ, lifted m k A (A + D) ∈ VolumeLocus (4 + m) (3 + k) ↔
      D ∈ Icc b (1 / 2)) ∧ ∀ D ∈ Icc b (1 / 2), ∃ K : K2,
      IsFiniteHull (K : Set P2) ∧ ht K = 1 ∧ Arithmetic.area K = A ∧ mixed K = A + D := by
  obtain ⟨l, hl, _, n, u, hu, he⟩ := boundary_path hA
  subst A
  have hf (D : ℝ) (hd : D ∈ Icc (kinetic n u / 2) (1 / 2)) :=
    hu.toPath.fill (by linarith) hd.1 hd.2
  refine ⟨kinetic n u / 2, fun D => ?_, hf⟩
  rw [lifted_iff m k hA]
  constructor
  · rintro ⟨K, hh, ha, hm⟩
    have h := hu.body_bound hl hh
    rw [cost, score, hm, ha] at h
    exact ⟨by linarith, by linarith [deficit_le_half hh]⟩
  · intro hd
    obtain ⟨K, _, hK⟩ := hf D hd
    exact ⟨K, hK⟩

end Papers.HeineShephard.Arithmetic.Shear
end
