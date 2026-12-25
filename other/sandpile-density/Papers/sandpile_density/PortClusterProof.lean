module

/-
Copyright (c) 2026 Samuil Petkov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuil Petkov
-/

/- Source paper attribution (adapted work):
Samuil Petkov, "Explicit Density Bounds for a Single-Source Sandpile on the Infinite
Percolation Cluster", Hexagon 2612.02621v1 (2026),
https://hexagonmath.org/2612.02621v1, CC BY 4.0.
Adapted from https://github.com/SamPetkov/sandpile-density/tree/13010f88ea0f0efa326730246503d5b718a3c29c
-/

public import Papers.sandpile_density.PortClusterExit

/-!
# From one plane to all orientations

A square uses an unordered pair of coordinate axes. A ladder also specifies
which of the two axes is long. For a decorated square, each assignment of
leaf positions is counted once for each possible root.
-/

namespace Papers.sandpile_density

@[expose] public section

namespace Sandpile.Density.Shell

open Finset Filter Topology MeasureTheory

noncomputable section

/-- Ordered pairs, with the long axis first. -/
def ladderAxes (d : ℕ) : Finset (Fin d × Fin d) :=
  (univ : Finset (Fin d)).offDiag

/-- Coordinate planes indexed by increasing pairs. -/
def squareAxes (d : ℕ) : Finset (Fin d × Fin d) :=
  (ladderAxes d).filter fun u => u.1 < u.2

variable {d : ℕ}

@[simp] theorem mem_ladderAxes (u : Fin d × Fin d) :
    u ∈ ladderAxes d ↔ u.1 ≠ u.2 := by
  simp [ladderAxes]

@[simp] theorem mem_squareAxes (u : Fin d × Fin d) :
    u ∈ squareAxes d ↔ u.1 < u.2 := by
  rw [squareAxes, mem_filter, mem_ladderAxes]
  exact ⟨And.right, fun h => ⟨h.ne, h⟩⟩

theorem card_ladderAxes (d : ℕ) : (ladderAxes d).card = d * (d - 1) := by
  simp [ladderAxes, Nat.mul_sub]

theorem card_squareAxes (d : ℕ) : (squareAxes d).card = d.choose 2 := by
  let R := (ladderAxes d).filter (fun u => ¬ u.1 < u.2)
  have hr (u : Fin d × Fin d) : u ∈ R ↔ u.2 < u.1 := by
    simp only [R, mem_filter, mem_ladderAxes]
    exact ⟨fun h => lt_of_le_of_ne (le_of_not_gt h.2) h.1.symm,
      fun h => ⟨h.ne.symm, not_lt_of_ge h.le⟩⟩
  have he : (squareAxes d).card = R.card := by
    refine Finset.card_bij (fun u _ => u.swap) (fun u hu => (hr _).mpr ?_) ?_ ?_
    · exact (mem_squareAxes u).mp hu
    · exact fun _ _ _ _ h => congrArg Prod.swap h
    · intro u hu
      exact ⟨u.swap, (mem_squareAxes _).mpr ((hr u).mp hu), rfl⟩
  have ht : (squareAxes d).card + R.card = (ladderAxes d).card :=
    Finset.card_filter_add_card_filter_not (s := ladderAxes d) (fun u => u.1 < u.2)
  rw [card_ladderAxes] at ht
  rw [Nat.choose_two_right]
  omega

/-- Sum of bare-square root probabilities per lattice site before conditioning. -/
def bareIntensity (d : ℕ) (p : unitInterval) : ℝ :=
  ∑ u ∈ squareAxes d, bareSum p u.1 u.2

/-- Sum of square-with-leaf root probabilities per lattice site before conditioning. -/
def leafIntensity (d : ℕ) (p : unitInterval) : ℝ :=
  ∑ u ∈ squareAxes d, ∑ j : Fin (2 * d - 2), leafSum p u.1 u.2 j

/-- Sum of corner-root ladder probabilities per lattice site before conditioning. -/
def cornerIntensity (d : ℕ) (p : unitInterval) : ℝ :=
  ∑ u ∈ ladderAxes d, cornerSum p u.1 u.2

/-- Sum of interior-root ladder probabilities per lattice site before conditioning. -/
def interiorIntensity (d : ℕ) (p : unitInterval) : ℝ :=
  ∑ u ∈ ladderAxes d, interiorSum p u.1 u.2

private theorem sum_square {t : ℝ} {f : Fin d → Fin d → ℝ}
    (h : ∀ a b, a ≠ b → t ≤ f a b) :
    (d.choose 2 : ℝ) * t ≤ ∑ u ∈ squareAxes d, f u.1 u.2 := by
  calc
    _ = ∑ _u ∈ squareAxes d, t := by rw [sum_const, nsmul_eq_mul, card_squareAxes]
    _ ≤ _ := sum_le_sum fun u hu => h _ _ ((mem_squareAxes u).mp hu).ne

private theorem sum_leaf {t : ℝ} {f : Fin d → Fin d → Fin (2 * d - 2) → ℝ}
    (h : ∀ a b, a ≠ b → ∀ j, t ≤ f a b j) :
    (d.choose 2 : ℝ) * ((2 * d - 2 : ℕ) * t) ≤
      ∑ u ∈ squareAxes d, ∑ j : Fin (2 * d - 2), f u.1 u.2 j := by
  refine sum_square (f := fun a b => ∑ j, f a b j) fun a b hab => ?_
  calc
    _ = ∑ _j : Fin (2 * d - 2), t := by simp
    _ ≤ _ := sum_le_sum fun j _ => h a b hab j

private theorem sum_ladder (hd : 2 ≤ d) {t : ℝ} {f : Fin d → Fin d → ℝ}
    (h : ∀ a b, a ≠ b → t ≤ f a b) :
    (d : ℝ) * (d - 1) * t ≤ ∑ u ∈ ladderAxes d, f u.1 u.2 := by
  calc
    _ = ∑ _u ∈ ladderAxes d, t := by
      rw [sum_const, nsmul_eq_mul, card_ladderAxes, Nat.cast_mul,
        Nat.cast_sub (by omega : 1 ≤ d), Nat.cast_one]
    _ ≤ _ := sum_le_sum fun u hu => h _ _ ((mem_ladderAxes u).mp hu)

theorem cornerIntensity_nonneg (d : ℕ) (p : unitInterval) : 0 ≤ cornerIntensity d p :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => measureReal_nonneg

theorem interiorIntensity_nonneg (d : ℕ) (p : unitInterval) : 0 ≤ interiorIntensity d p :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => measureReal_nonneg

/-- The seven unconditioned intensity estimates. The factor 1-p in
the third inequality compensates for the missing corner closure. -/
theorem orientation_bounds (hd : 2 ≤ d) (p : unitInterval) (hp : 0 < (p : ℝ))
    (hp' : (p : ℝ) < 1) :
    escape p (0 : Vertex d) ∅ * (g d 4 p * A d p) ≤ bareIntensity d p ∧
    escape p (0 : Vertex d) ∅ * (g d 4 p * B d p) ≤ leafIntensity d p ∧
    escape p (0 : Vertex d) ∅ * (g d 8 p * C d p) ≤
      (1 - (p : ℝ)) * cornerIntensity d p + interiorIntensity d p ∧
    escape p (0 : Vertex d) ∅ * (4 * beta d p / p * A d p) ≤ bareIntensity d p ∧
    escape p (0 : Vertex d) ∅ * (4 * beta d p / p * B d p) ≤ leafIntensity d p ∧
    escape p (0 : Vertex d) ∅ * (4 * beta d p * C d p / (1 - (p : ℝ))) ≤ cornerIntensity d p ∧
    escape p (0 : Vertex d) ∅ * (4 * beta d p * C d p) ≤ interiorIntensity d p := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have h := sum_square (f := bareSum p) (fun _ _ hab => bare_exit hd p hp hp' hab)
    exact le_trans (le_of_eq (by unfold A; ring)) h
  · have h := sum_leaf (f := leafSum p) (fun _ _ hab => leaf_exit hd p hp hp' hab)
    exact le_trans (le_of_eq (by unfold B; ring)) h
  · have h := sum_ladder hd (f := fun a b => (1 - (p : ℝ)) * cornerSum p a b + interiorSum p a b)
      (fun _ _ hab => ladder_exit hd p hp hp' hab)
    rw [sum_add_distrib, ← mul_sum] at h
    exact le_trans (le_of_eq (by unfold C; ring)) h
  · have h := sum_square (f := bareSum p) (fun _ _ hab => bare_root hd p hp hp' hab)
    exact le_trans (le_of_eq (by unfold A; ring)) h
  · have h := sum_leaf (f := leafSum p) (fun _ _ hab => leaf_root hd p hp hp' hab)
    exact le_trans (le_of_eq (by unfold B; ring)) h
  · have h := sum_ladder hd (f := cornerSum p) (fun _ _ hab => corner_root hd p hp hp' hab)
    exact le_trans (le_of_eq (by unfold C; ring)) h
  · have h := sum_ladder hd (f := interiorSum p) (fun _ _ hab => interior_root hd p hp hp' hab)
    exact le_trans (le_of_eq (by unfold C; ring)) h

/-- Condition the orientation sums on percolation and apply the sharp
bounds to the two inequalities supplied by the window argument. -/
theorem sharp_of_intensities (hd : 2 ≤ d) (p : unitInterval)
    (hp : 0 < (p : ℝ)) (hp' : (p : ℝ) < 1)
    (hθ : 0 < escape p (0 : Vertex d) ∅) {m density : ℝ}
    (low : m + leafIntensity d p / escape p (0 : Vertex d) ∅ +
      (2 * cornerIntensity d p + interiorIntensity d p) / escape p (0 : Vertex d) ∅ ≤ density)
    (high : density ≤ 2 * m - 1 - bareIntensity d p / escape p (0 : Vertex d) ∅ -
      (cornerIntensity d p + 2 * interiorIntensity d p) / escape p (0 : Vertex d) ∅) :
    m + g d 4 p * B d p + g d 8 p * C d p ≤ lower d p m ∧
    lower d p m ≤ density ∧ density ≤ upper d p m ∧
    upper d p m ≤ 2 * m - 1 - g d 4 p * A d p -
      min 2 (1 - (p : ℝ))⁻¹ * g d 8 p * C d p := by
  obtain ⟨ha, hl, hci, ha', hl', hc, hi⟩ := orientation_bounds hd p hp hp'
  have normalize {x y : ℝ} (h : escape p (0 : Vertex d) ∅ * x ≤ y) :
      x ≤ y / escape p (0 : Vertex d) ∅ :=
    (le_div_iff₀ hθ).mpr ((mul_comm _ _).trans_le h)
  refine sharp hd hp hp' (div_nonneg (cornerIntensity_nonneg d p) hθ.le)
    (div_nonneg (interiorIntensity_nonneg d p) hθ.le)
    (normalize ha) (normalize hl) ?_ (normalize ha') (normalize hl')
    (normalize hc) (normalize hi) ?_ ?_
  · rw [← mul_div_assoc, ← add_div]
    exact normalize hci
  · rw [← mul_div_assoc, ← add_div]
    exact low
  · rw [← mul_div_assoc, ← add_div]
    exact high

/-- The window conclusion once the spatial limits and eventual coverage
are known. The attachment rates in the hypotheses are fixed Bernoulli
probabilities, counted in ambient units. -/
theorem sharp_of_bulk {X I : Type} [DecidableEq X] (hd : 2 ≤ d) (p : unitInterval)
    (hp : 0 < (p : ℝ)) (hp' : (p : ℝ) < 1)
    (hθ : 0 < escape p (0 : Vertex d) ∅)
    (W : ℕ → Window X I) (v : ℕ → ℝ) {m ρ : ℝ}
    (hv : ∀ᶠ n in atTop, 0 < v n)
    (hh : Tendsto (fun n => (W n).mean (v n) (W n).h) atTop (𝓝 ρ))
    (hk : Tendsto (fun n => (W n).mean (v n) (W n).k) atTop
      (𝓝 (escape p (0 : Vertex d) ∅ * (2 * m - 1))))
    (hb : Tendsto (fun n => (W n).mean (v n) (W n).b) atTop
      (𝓝 (escape p (0 : Vertex d) ∅ * m)))
    (ha : Tendsto (fun n => (W n).rate (v n) (W n).bare) atTop (𝓝 (bareIntensity d p)))
    (hl : Tendsto (fun n => (W n).rate (v n) (W n).leaf) atTop (𝓝 (leafIntensity d p)))
    (hc : Tendsto (fun n => (W n).rate (v n) (W n).cornerRoot) atTop (𝓝 (cornerIntensity d p)))
    (hi : Tendsto (fun n => (W n).rate (v n) (W n).interiorRoot) atTop
      (𝓝 (interiorIntensity d p)))
    (hf : ∀ᶠ n in atTop, (W n).full = true) :
    m + g d 4 p * B d p + g d 8 p * C d p ≤ lower d p m ∧
    lower d p m ≤ ρ / escape p (0 : Vertex d) ∅ ∧
    ρ / escape p (0 : Vertex d) ∅ ≤ upper d p m ∧
    upper d p m ≤ 2 * m - 1 - g d 4 p * A d p -
      min 2 (1 - (p : ℝ))⁻¹ * g d 8 p * C d p := by
  obtain ⟨hu, hl'⟩ := bulk W v hθ hv hh hk hb ha hl hc hi
  exact sharp_of_intensities hd p hp hp' hθ (hl' hf) hu

/-- The upper estimate uses only stability, so no hypothesis on toppling
coverage is needed. -/
theorem upper_of_intensities (hd : 2 ≤ d) (p : unitInterval)
    (hp : 0 < (p : ℝ)) (hp' : (p : ℝ) < 1)
    (hθ : 0 < escape p (0 : Vertex d) ∅) {m density : ℝ}
    (high : density ≤ 2 * m - 1 - bareIntensity d p / escape p (0 : Vertex d) ∅ -
      (cornerIntensity d p + 2 * interiorIntensity d p) / escape p (0 : Vertex d) ∅) :
    density ≤ upper d p m := by
  obtain ⟨ha, _, hci, ha', _, hc, hi⟩ := orientation_bounds hd p hp hp'
  have hb : alpha d p * A d p ≤ bareIntensity d p / escape p (0 : Vertex d) ∅ := by
    exact better ((le_div_iff₀ hθ).mpr ((mul_comm _ _).trans_le ha))
      ((le_div_iff₀ hθ).mpr ((mul_comm _ _).trans_le ha'))
  have hq := sub_pos.mpr hp'
  have hw : min 2 (1 - (p : ℝ))⁻¹ * g d 8 p * C d p ≤
      (cornerIntensity d p + 2 * interiorIntensity d p) / escape p (0 : Vertex d) ∅ := by
    let w := min 2 (1 - (p : ℝ))⁻¹
    have hw0 : 0 ≤ w := le_min (by norm_num) (inv_nonneg.mpr hq.le)
    have hw1 : w * (1 - (p : ℝ)) ≤ 1 :=
      (mul_le_mul_of_nonneg_right (min_le_right _ _) hq.le).trans_eq
        (inv_mul_cancel₀ hq.ne')
    have hw2 : w ≤ 2 := min_le_left _ _
    apply (le_div_iff₀ hθ).mpr
    change w * _ * _ * _ ≤ _
    linarith only [mul_le_mul_of_nonneg_left hci hw0,
      mul_le_mul_of_nonneg_right hw1 (cornerIntensity_nonneg d p),
      mul_le_mul_of_nonneg_right hw2 (interiorIntensity_nonneg d p)]
  have hr : 4 * (2 + 1 / (1 - (p : ℝ))) * beta d p * C d p ≤
      (cornerIntensity d p + 2 * interiorIntensity d p) / escape p (0 : Vertex d) ∅ := by
    apply (le_div_iff₀ hθ).mpr
    rw [div_eq_mul_inv] at hc ⊢
    linarith only [hc, hi]
  exact high.trans (sub_le_sub (sub_le_sub le_rfl hb) (better hw hr))

/-- A stable sequence of windows has the upper bound even if parts of
the windows never topple. -/
theorem upper_of_bulk {X I : Type} [DecidableEq X] (hd : 2 ≤ d) (p : unitInterval)
    (hp : 0 < (p : ℝ)) (hp' : (p : ℝ) < 1)
    (hθ : 0 < escape p (0 : Vertex d) ∅)
    (W : ℕ → Window X I) (v : ℕ → ℝ) {m ρ : ℝ}
    (hv : ∀ᶠ n in atTop, 0 < v n)
    (hh : Tendsto (fun n => (W n).mean (v n) (W n).h) atTop (𝓝 ρ))
    (hk : Tendsto (fun n => (W n).mean (v n) (W n).k) atTop
      (𝓝 (escape p (0 : Vertex d) ∅ * (2 * m - 1))))
    (ha : Tendsto (fun n => (W n).rate (v n) (W n).bare) atTop (𝓝 (bareIntensity d p)))
    (hc : Tendsto (fun n => (W n).rate (v n) (W n).cornerRoot) atTop (𝓝 (cornerIntensity d p)))
    (hi : Tendsto (fun n => (W n).rate (v n) (W n).interiorRoot) atTop
      (𝓝 (interiorIntensity d p))) :
    ρ / escape p (0 : Vertex d) ∅ ≤ upper d p m := by
  apply upper_of_intensities hd p hp hp' hθ
  have hu := le_of_tendsto_of_tendsto (((hh.add ha).add hc).add (hi.const_mul 2)) hk
    (hv.mono fun n hn => ((W n).normalized hn).1)
  rw [← sub_add_eq_sub_sub, ← add_div, le_sub_iff_add_le, ← add_div, div_le_iff₀ hθ]
  linarith only [hu]

private theorem escape_le_one (p : unitInterval) (r : Vertex d) (S : Set (Vertex d)) :
    escape p r S ≤ 1 := by
  unfold escape
  exact (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ

private theorem sum_at_most {α : Type} {s : Finset α} {f : α → ℝ} {c : ℝ}
    (h : ∀ a ∈ s, f a ≤ c) : ∑ a ∈ s, f a ≤ (s.card : ℝ) * c := by
  rw [← nsmul_eq_mul, ← sum_const]
  exact sum_le_sum h

private theorem four_at_most {s : Finset (Vertex d)} {f : Vertex d → ℝ} {c : ℝ}
    (hcard : s.card = 4) (h : ∀ r ∈ s, f r ≤ c) : ∑ r ∈ s, f r ≤ 4 * c := by
  simpa only [hcard, Nat.cast_ofNat] using sum_at_most h

private theorem bareSum_le (p : unitInterval) {a b : Fin d} (hab : a ≠ b) :
    bareSum p a b ≤ 4 * ((p : ℝ)^4 * (1 - (p : ℝ))^(6*d-6)) := by
  have hp := p.property.1
  have hq := sub_nonneg.mpr p.property.2
  unfold bareSum
  refine four_at_most (sq_card hab) fun r hr => ?_
  rw [bare_probability p hab hr]
  exact mul_le_of_le_one_right (by positivity) (escape_le_one _ _ _)

private theorem leafSum_le (p : unitInterval) {a b : Fin d} (hab : a ≠ b)
    (j : Fin (2 * d - 2)) :
    leafSum p a b j ≤ 4 * ((p : ℝ)^5 * (1 - (p : ℝ))^(8*d-8)) := by
  have hp := p.property.1
  have hq := sub_nonneg.mpr p.property.2
  unfold leafSum
  refine four_at_most (sq_card hab) fun r hr => ?_
  rw [leaf_probability p hab j hr]
  exact mul_le_of_le_one_right (by positivity) (escape_le_one _ _ _)

private theorem cornerSum_le (p : unitInterval) {a b : Fin d} (hab : a ≠ b) :
    cornerSum p a b ≤ 4 * ((p : ℝ)^10 * (1 - (p : ℝ))^(14*d-18)) := by
  have hp := p.property.1
  have hq := sub_nonneg.mpr p.property.2
  unfold cornerSum
  refine four_at_most (lad_corner_card hab) fun r hr => ?_
  obtain ⟨hr, hc⟩ := Finset.mem_filter.mp hr
  rw [ladder_probability p hab hr, ite_eq_left hc]
  exact mul_le_of_le_one_right (by positivity) (escape_le_one _ _ _)

private theorem interiorSum_le (p : unitInterval) {a b : Fin d} (hab : a ≠ b) :
    interiorSum p a b ≤ 4 * ((p : ℝ)^10 * (1 - (p : ℝ))^(14*d-17)) := by
  have hp := p.property.1
  have hq := sub_nonneg.mpr p.property.2
  unfold interiorSum
  refine four_at_most (lad_interior_card hab) fun r hr => ?_
  obtain ⟨hr, hc⟩ := Finset.mem_filter.mp hr
  rw [ladder_probability p hab hr, ite_eq_right hc]
  exact mul_le_of_le_one_right (by positivity) (escape_le_one _ _ _)

/-- Upper estimates from the prescribed bonds alone. No extra escape
bond is prescribed for the leaf, and a corner saves one closure. -/
theorem orientation_upper (hd : 2 ≤ d) (p : unitInterval) (hp : 0 < (p : ℝ))
    (hp' : (p : ℝ) < 1) :
    bareIntensity d p ≤ 4 * A d p ∧
    leafIntensity d p ≤ 4 / (p : ℝ) * B d p ∧
    cornerIntensity d p ≤ 4 * (C d p / (1 - (p : ℝ))) ∧
    interiorIntensity d p ≤ 4 * C d p := by
  have hc : ((ladderAxes d).card : ℝ) = (d : ℝ) * (d - 1) := by
    rw [card_ladderAxes, Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ d), Nat.cast_one]
  refine ⟨?_, ?_, ?_, ?_⟩
  · have h := sum_at_most (s := squareAxes d) (f := fun u => bareSum p u.1 u.2)
      (fun u hu => bareSum_le p ((mem_squareAxes u).mp hu).ne)
    refine h.trans_eq ?_
    rw [card_squareAxes, A]
    ring
  · have h := sum_at_most (s := squareAxes d)
      (f := fun u => ∑ j : Fin (2 * d - 2), leafSum p u.1 u.2 j)
      (fun u hu => sum_at_most (s := univ) (f := leafSum p u.1 u.2)
        (fun j _ => leafSum_le p ((mem_squareAxes u).mp hu).ne j))
    refine h.trans_eq ?_
    rw [card_squareAxes, card_univ, Fintype.card_fin, B]
    field_simp [hp.ne']
  · have h := sum_at_most (s := ladderAxes d) (f := fun u => cornerSum p u.1 u.2)
      (fun u hu => cornerSum_le p ((mem_ladderAxes u).mp hu))
    refine h.trans_eq ?_
    rw [hc, C, show 14*d-17 = (14*d-18)+1 by omega, pow_succ]
    field_simp [(sub_pos.mpr hp').ne']
    ring
  · have h := sum_at_most (s := ladderAxes d) (f := fun u => interiorSum p u.1 u.2)
      (fun u hu => interiorSum_le p ((mem_ladderAxes u).mp hu))
    refine h.trans_eq ?_
    rw [hc, C]
    ring

end

end Sandpile.Density.Shell

end

end Papers.sandpile_density
