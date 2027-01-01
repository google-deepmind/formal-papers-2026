/-
Copyright (c) 2026 Samuil Petkov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuil Petkov
-/
module

/- Source paper attribution (adapted work):
Samuil Petkov, Five Squarings for an Extremal Odd Polynomial (30 December 2026).
Manuscript at paper/main.pdf and original Lean proofs in lean/ at
https://github.com/SamPetkov/five-squarings/tree/b007e0d46c197516ddde971f2c13095fcb154434
Manuscript licensed under CC BY 4.0, https://creativecommons.org/licenses/by/4.0/
Proofs adapted from the author's Apache-2.0 companion. Changes include
imports, module boundaries, namespace, helper visibility and numerical formatting.
-/

public import Papers.other_five_squarings.Paper46Contraction

namespace Papers.other_five_squarings

@[expose] public section

namespace BoxContractionLine

/-- Transport a directional derivative identity at `t = 0` for arbitrary basepoints in `s`
to arbitrary parameter values `t` along any affine line `u ↦ x + u • v`. -/
theorem hasDerivAt_line_of_at_zero {n : ℕ}
    {s : Set (Fin n → ℝ)}
    {G : (Fin n → ℝ) → (Fin n → ℝ)}
    {DG : (Fin n → ℝ) → Fin n → Fin n → ℝ}
    (hzero : ∀ (z v : Fin n → ℝ) (i : Fin n), z ∈ s →
      HasDerivAt (fun u : ℝ => G (z + u • v) i) (∑ j : Fin n, DG z i j * v j) 0) :
    ∀ (x v : Fin n → ℝ) (t : ℝ) (i : Fin n), x + t • v ∈ s →
      HasDerivAt (fun u : ℝ => G (x + u • v) i)
        (∑ j : Fin n, DG (x + t • v) i j * v j) t := by
  intro x v t i hxt
  have h0 : HasDerivAt (fun w : ℝ => G ((x + t • v) + w • v) i)
      (∑ j : Fin n, DG (x + t • v) i j * v j) (t - t) := by
    rw [sub_self]
    exact hzero (x + t • v) v i hxt
  have hshift : HasDerivAt (fun u : ℝ => u - t) 1 t := by
    have h : HasDerivAt (fun u : ℝ => u - t) ((1 : ℝ) - 0) t :=
      (hasDerivAt_id t).sub (hasDerivAt_const t t)
    rw [sub_zero] at h
    exact h
  have hcomp : HasDerivAt (fun u : ℝ => G ((x + t • v) + (u - t) • v) i)
      ((∑ j : Fin n, DG (x + t • v) i j * v j) * 1) t :=
    HasDerivAt.comp (x := t) (h := fun u : ℝ => u - t) h0 hshift
  rw [mul_one] at hcomp
  have hfun : (fun u : ℝ => G ((x + t • v) + (u - t) • v) i) =
      fun u : ℝ => G (x + u • v) i := by
    ext u
    have hvec : (x + t • v) + (u - t) • v = x + u • v := by
      ext j
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      ring
    rw [hvec]
  rw [hfun] at hcomp
  exact hcomp

/-- Coordinatewise mean-value identity on a convex set from scalar directional derivatives
along affine lines. -/
theorem exists_coord_mean_value_of_lineDeriv {n : ℕ}
    {s : Set (Fin n → ℝ)} (hs : Convex ℝ s)
    {G : (Fin n → ℝ) → (Fin n → ℝ)}
    {DG : (Fin n → ℝ) → Fin n → Fin n → ℝ}
    (hderiv : ∀ (x v : Fin n → ℝ) (t : ℝ) (i : Fin n), x + t • v ∈ s →
      HasDerivAt (fun u : ℝ => G (x + u • v) i)
        (∑ j : Fin n, DG (x + t • v) i j * v j) t)
    {x y : Fin n → ℝ} (hx : x ∈ s) (hy : y ∈ s) (i : Fin n) :
    ∃ ξ ∈ s, G y i - G x i = ∑ j : Fin n, DG ξ i j * (y j - x j) := by
  let v : Fin n → ℝ := y - x
  have hseg : ∀ t ∈ Set.Icc (0 : ℝ) 1, x + t • v ∈ s := by
    intro t ht
    have hcomb : x + t • v = (1 - t) • x + t • y := by
      ext j
      simp only [v, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
      ring
    rw [hcomb]
    exact hs hx hy (sub_nonneg.2 ht.2) ht.1 (sub_add_cancel (1 : ℝ) t)
  let g : ℝ → ℝ := fun u => G (x + u • v) i
  have hg_at : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      HasDerivAt g (∑ j : Fin n, DG (x + t • v) i j * v j) t :=
    fun t ht => hderiv x v t i (hseg t ht)
  have hg_cont : ContinuousOn g (Set.Icc (0 : ℝ) 1) := fun t ht => by
    have hw : HasDerivWithinAt g (∑ j : Fin n, DG (x + t • v) i j * v j) (Set.Icc (0 : ℝ) 1) t :=
      (hg_at t ht).hasDerivWithinAt
    exact hw.continuousWithinAt
  have hg_diff : DifferentiableOn ℝ g (Set.Ioo (0 : ℝ) 1) :=
    fun t ht => (hg_at t ⟨le_of_lt ht.1, le_of_lt ht.2⟩).differentiableAt.differentiableWithinAt
  obtain ⟨c, hc, hslope⟩ := exists_deriv_eq_slope (f := g) zero_lt_one hg_cont hg_diff
  have hc_Icc : c ∈ Set.Icc (0 : ℝ) 1 := ⟨le_of_lt hc.1, le_of_lt hc.2⟩
  refine ⟨x + c • v, hseg c hc_Icc, ?_⟩
  have hdc : deriv g c = ∑ j : Fin n, DG (x + c • v) i j * v j := (hg_at c hc_Icc).deriv
  have hg0 : g 0 = G x i := by
    dsimp only [g]
    have hx0 : x + (0 : ℝ) • v = x := by
      ext j
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      ring
    rw [hx0]
  have hg1 : g 1 = G y i := by
    dsimp only [g]
    have hx1 : x + (1 : ℝ) • v = y := by
      ext j
      simp only [v, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
      ring
    rw [hx1]
  rw [hdc, hg1, hg0, sub_zero, div_one] at hslope
  exact hslope.symm

/-- Lipschitz estimate in the max norm on a convex set from scalar directional derivatives
along affine lines and a uniform row-sum bound. -/
theorem lipschitz_of_lineDeriv_rowSum_le {n : ℕ}
    {s : Set (Fin n → ℝ)} (hs : Convex ℝ s)
    {G : (Fin n → ℝ) → (Fin n → ℝ)}
    {DG : (Fin n → ℝ) → Fin n → Fin n → ℝ}
    {q : ℝ} (hq : 0 ≤ q)
    (hderiv : ∀ (x v : Fin n → ℝ) (t : ℝ) (i : Fin n), x + t • v ∈ s →
      HasDerivAt (fun u : ℝ => G (x + u • v) i)
        (∑ j : Fin n, DG (x + t • v) i j * v j) t)
    (hrow : ∀ z ∈ s, ∀ i : Fin n, ∑ j : Fin n, |DG z i j| ≤ q) :
    ∀ x ∈ s, ∀ y ∈ s, ‖G x - G y‖ ≤ q * ‖x - y‖ := by
  intro x hx y hy
  refine (pi_norm_le_iff_of_nonneg (mul_nonneg hq (norm_nonneg (x - y)))).2 fun i => ?_
  rw [Pi.sub_apply, Real.norm_eq_abs]
  obtain ⟨ξ, hξ, hval⟩ := exists_coord_mean_value_of_lineDeriv hs hderiv hy hx i
  rw [hval]
  have hnorm : ‖fun _ : Fin n => ∑ j : Fin n, DG ξ i j * (x - y) j‖ ≤ q * ‖x - y‖ :=
    BoxContraction.norm_mulVec_le_of_rowSum_le (M := fun _ => DG ξ i) hq
      (fun _ => hrow ξ hξ i) (x - y)
  have hi := (pi_norm_le_iff_of_nonneg (mul_nonneg hq (norm_nonneg (x - y)))).1 hnorm i
  rw [Real.norm_eq_abs] at hi
  exact hi

/-- Lipschitz estimate in the max norm on a convex set from directional derivatives at `t = 0`
for arbitrary basepoints in `s` and a uniform row-sum bound. -/
theorem lipschitz_of_lineDerivAtZero_rowSum_le {n : ℕ}
    {s : Set (Fin n → ℝ)} (hs : Convex ℝ s)
    {G : (Fin n → ℝ) → (Fin n → ℝ)}
    {DG : (Fin n → ℝ) → Fin n → Fin n → ℝ}
    {q : ℝ} (hq : 0 ≤ q)
    (hzero : ∀ (z v : Fin n → ℝ) (i : Fin n), z ∈ s →
      HasDerivAt (fun u : ℝ => G (z + u • v) i) (∑ j : Fin n, DG z i j * v j) 0)
    (hrow : ∀ z ∈ s, ∀ i : Fin n, ∑ j : Fin n, |DG z i j| ≤ q) :
    ∀ x ∈ s, ∀ y ∈ s, ‖G x - G y‖ ≤ q * ‖x - y‖ :=
  lipschitz_of_lineDeriv_rowSum_le hs hq (hasDerivAt_line_of_at_zero hzero) hrow

/-- `Metric.closedBall z₀ r` in `Fin n → ℝ` is convex. -/
theorem convex_closedBall {n : ℕ} (z₀ : Fin n → ℝ) (r : ℝ) :
    Convex ℝ (Metric.closedBall z₀ r) := by
  intro x hx y hy a b ha hb hab
  have hx_norm : ‖x - z₀‖ ≤ r := by
    simpa only [Metric.mem_closedBall, dist_eq_norm] using hx
  have hr : 0 ≤ r := le_trans (norm_nonneg (x - z₀)) hx_norm
  refine (BoxContraction.mem_closedBall_iff_bounds hr).2 fun i => ?_
  have hxi := (BoxContraction.mem_closedBall_iff_bounds hr).1 hx i
  have hyi := (BoxContraction.mem_closedBall_iff_bounds hr).1 hy i
  have hlo1 : a * (z₀ i - r) ≤ a * x i := mul_le_mul_of_nonneg_left hxi.1 ha
  have hlo2 : b * (z₀ i - r) ≤ b * y i := mul_le_mul_of_nonneg_left hyi.1 hb
  have hhi1 : a * x i ≤ a * (z₀ i + r) := mul_le_mul_of_nonneg_left hxi.2 ha
  have hhi2 : b * y i ≤ b * (z₀ i + r) := mul_le_mul_of_nonneg_left hyi.2 hb
  have hsum_lo : a * (z₀ i - r) + b * (z₀ i - r) = z₀ i - r := by
    rw [← add_mul, hab, one_mul]
  have hsum_hi : a * (z₀ i + r) + b * (z₀ i + r) = z₀ i + r := by
    rw [← add_mul, hab, one_mul]
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  constructor <;> linarith

/-- `Metric.closedBall z₀ r` in `Fin n → ℝ` is compact for `0 ≤ r`. -/
theorem isCompact_closedBall :
    ∀ (n : ℕ) (z₀ : Fin n → ℝ) {r : ℝ}, 0 ≤ r → IsCompact (Metric.closedBall z₀ r)
  | 0, z₀, r, hr => by
    have hEq : Metric.closedBall z₀ r = {z₀} := by
      ext z
      rw [Set.mem_singleton_iff]
      constructor
      · intro _
        ext i
        exact Fin.elim0 i
      · rintro rfl
        rw [Metric.mem_closedBall, dist_self]
        exact hr
    rw [hEq]
    exact isCompact_singleton
  | n + 1, z₀, r, hr => by
    let tail : (Fin (n + 1) → ℝ) → (Fin n → ℝ) :=
      fun v j => v ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩
    let cons : ℝ × (Fin n → ℝ) → (Fin (n + 1) → ℝ) := fun p i =>
      match i with
      | ⟨0, _⟩ => p.1
      | ⟨k + 1, hk⟩ => p.2 ⟨k, Nat.lt_of_succ_lt_succ hk⟩
    let S : Set (ℝ × (Fin n → ℝ)) :=
      Set.prod
        (Set.Icc (z₀ ⟨0, Nat.zero_lt_succ n⟩ - r) (z₀ ⟨0, Nat.zero_lt_succ n⟩ + r))
        (Metric.closedBall (tail z₀) r)
    have hIcc : IsCompact
        (Set.Icc (z₀ ⟨0, Nat.zero_lt_succ n⟩ - r) (z₀ ⟨0, Nat.zero_lt_succ n⟩ + r)) :=
      isCompact_Icc
    have hS : IsCompact S := hIcc.prod (isCompact_closedBall n (tail z₀) hr)
    have hcont : Continuous cons := by
      refine continuous_pi fun i => ?_
      cases i with
      | mk val hk =>
        cases val with
        | zero => exact continuous_fst
        | succ k =>
          have hpi : Continuous (fun f : Fin n → ℝ => f ⟨k, Nat.lt_of_succ_lt_succ hk⟩) :=
            continuous_apply (A := fun _ : Fin n => ℝ) (⟨k, Nat.lt_of_succ_lt_succ hk⟩ : Fin n)
          exact hpi.comp continuous_snd
    have hEq : cons '' S = Metric.closedBall z₀ r := by
      ext z
      constructor
      · rintro ⟨⟨a, v⟩, hmem, rfl⟩
        dsimp only [S] at hmem
        obtain ⟨ha, hv⟩ := hmem
        refine (BoxContraction.mem_closedBall_iff_bounds hr).2 fun i => ?_
        cases i with
        | mk val hk =>
          cases val with
          | zero => exact ha
          | succ k =>
            exact (BoxContraction.mem_closedBall_iff_bounds hr).1 hv
              ⟨k, Nat.lt_of_succ_lt_succ hk⟩
      · intro hz
        refine ⟨(z ⟨0, Nat.zero_lt_succ n⟩, tail z), ?_, ?_⟩
        · dsimp only [S]
          refine ⟨?_, ?_⟩
          · exact (BoxContraction.mem_closedBall_iff_bounds hr).1 hz ⟨0, Nat.zero_lt_succ n⟩
          · refine (BoxContraction.mem_closedBall_iff_bounds hr).2 fun j => ?_
            exact (BoxContraction.mem_closedBall_iff_bounds hr).1 hz
              ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩
        · ext i
          cases i with
          | mk val hk =>
            cases val with
            | zero => rfl
            | succ k => rfl
    rw [← hEq]
    exact hS.image hcont

/-- Existence and uniqueness of a fixed point of `G` in `Metric.closedBall z₀ r` from a
Lipschitz contraction bound on the ball. -/
theorem existsUnique_fixedPoint_closedBall_of_lipschitz {n : ℕ}
    {G : (Fin n → ℝ) → (Fin n → ℝ)} {z₀ : Fin n → ℝ} {r η q : ℝ}
    (hr : 0 ≤ r) (hq0 : 0 ≤ q) (hq1 : q < 1)
    (hstep : η + q * r ≤ r)
    (hcenter : ‖G z₀ - z₀‖ ≤ η)
    (hlip : ∀ x ∈ Metric.closedBall z₀ r, ∀ y ∈ Metric.closedBall z₀ r,
      ‖G x - G y‖ ≤ q * ‖x - y‖) :
    ∃! z : Fin n → ℝ, z ∈ Metric.closedBall z₀ r ∧ G z = z := by
  have hz₀ : z₀ ∈ Metric.closedBall z₀ r := by
    rw [Metric.mem_closedBall, dist_self]
    exact hr
  have hmaps : ∀ x ∈ Metric.closedBall z₀ r, G x ∈ Metric.closedBall z₀ r := by
    intro x hx
    have hx_norm : ‖x - z₀‖ ≤ r := by
      simpa only [Metric.mem_closedBall, dist_eq_norm] using hx
    rw [Metric.mem_closedBall, dist_eq_norm]
    have h1 : ‖G x - z₀‖ ≤ ‖G x - G z₀‖ + ‖G z₀ - z₀‖ := by
      calc
        ‖G x - z₀‖ = ‖(G x - G z₀) + (G z₀ - z₀)‖ := by rw [sub_add_sub_cancel]
        _ ≤ ‖G x - G z₀‖ + ‖G z₀ - z₀‖ := norm_add_le _ _
    have h2 : ‖G x - G z₀‖ ≤ q * ‖x - z₀‖ := hlip x hx z₀ hz₀
    have h3 : q * ‖x - z₀‖ ≤ q * r := mul_le_mul_of_nonneg_left hx_norm hq0
    linarith
  have hcont : ContinuousOn (fun x : Fin n → ℝ => ‖G x - x‖) (Metric.closedBall z₀ r) := by
    refine Metric.continuousOn_iff.2 fun b hb ε hε => ?_
    have hq1_pos : 0 < q + 1 := by linarith
    refine ⟨ε / (q + 1), div_pos hε hq1_pos, fun a ha hab => ?_⟩
    rw [dist_eq_norm, Real.norm_eq_abs]
    rw [dist_eq_norm] at hab
    have hlip_ab : ‖G a - G b‖ ≤ q * ‖a - b‖ := hlip a ha b hb
    have hlip_ba : ‖G b - G a‖ ≤ q * ‖a - b‖ := by
      rw [norm_sub_rev]
      exact hlip_ab
    have h1 : ‖G a - a‖ ≤ ‖G b - b‖ + (q + 1) * ‖a - b‖ := by
      have hdecomp : G a - a = (G a - G b) + (G b - b) + (b - a) := by
        ext i
        simp only [Pi.sub_apply, Pi.add_apply]
        ring
      have htri1 : ‖G a - a‖ ≤ ‖(G a - G b) + (G b - b)‖ + ‖b - a‖ := by
        rw [hdecomp]
        exact norm_add_le _ _
      have htri2 : ‖(G a - G b) + (G b - b)‖ ≤ ‖G a - G b‖ + ‖G b - b‖ :=
        norm_add_le _ _
      have hba : ‖b - a‖ = ‖a - b‖ := norm_sub_rev b a
      have hexp : (q + 1) * ‖a - b‖ = q * ‖a - b‖ + ‖a - b‖ := by ring
      linarith
    have h2 : ‖G b - b‖ ≤ ‖G a - a‖ + (q + 1) * ‖a - b‖ := by
      have hdecomp : G b - b = (G b - G a) + (G a - a) + (a - b) := by
        ext i
        simp only [Pi.sub_apply, Pi.add_apply]
        ring
      have htri1 : ‖G b - b‖ ≤ ‖(G b - G a) + (G a - a)‖ + ‖a - b‖ := by
        rw [hdecomp]
        exact norm_add_le _ _
      have htri2 : ‖(G b - G a) + (G a - a)‖ ≤ ‖G b - G a‖ + ‖G a - a‖ :=
        norm_add_le _ _
      have hexp : (q + 1) * ‖a - b‖ = q * ‖a - b‖ + ‖a - b‖ := by ring
      linarith
    have habs : |‖G a - a‖ - ‖G b - b‖| ≤ (q + 1) * ‖a - b‖ :=
      abs_le.2 ⟨by linarith, by linarith⟩
    have hmul : ‖a - b‖ * (q + 1) < (ε / (q + 1)) * (q + 1) :=
      mul_lt_mul_of_pos_right hab hq1_pos
    rw [div_mul_eq_mul_div, mul_div_assoc, div_self (ne_of_gt hq1_pos), mul_one] at hmul
    have hcomm : (q + 1) * ‖a - b‖ = ‖a - b‖ * (q + 1) := by ring
    linarith
  obtain ⟨z, hz_mem, hz_min⟩ :=
    (isCompact_closedBall n z₀ hr).exists_isMinOn ⟨z₀, hz₀⟩ hcont
  have hmin_Gz : ‖G z - z‖ ≤ ‖G (G z) - G z‖ := hz_min (hmaps z hz_mem)
  have hlip_Gz : ‖G (G z) - G z‖ ≤ q * ‖G z - z‖ :=
    hlip (G z) (hmaps z hz_mem) z hz_mem
  have hz_fix : G z = z := by
    have h2 : (1 - q) * ‖G z - z‖ ≤ 0 := by
      have : (1 - q) * ‖G z - z‖ = ‖G z - z‖ - q * ‖G z - z‖ := by ring
      linarith
    have h3 : ‖G z - z‖ ≤ 0 := by
      by_contra hpos
      have hlt : 0 < (1 - q) * ‖G z - z‖ := mul_pos (by linarith) (by linarith)
      linarith
    exact sub_eq_zero.1 (norm_eq_zero.1 (le_antisymm h3 (norm_nonneg _)))
  refine ⟨z, ⟨hz_mem, hz_fix⟩, ?_⟩
  rintro w ⟨hw_mem, hw_fix⟩
  have h1 : ‖w - z‖ ≤ q * ‖w - z‖ := by
    calc
      ‖w - z‖ = ‖G w - G z‖ := by rw [hw_fix, hz_fix]
      _ ≤ q * ‖w - z‖ := hlip w hw_mem z hz_mem
  have h2 : (1 - q) * ‖w - z‖ ≤ 0 := by
    have : (1 - q) * ‖w - z‖ = ‖w - z‖ - q * ‖w - z‖ := by ring
    linarith
  have h3 : ‖w - z‖ ≤ 0 := by
    by_contra hpos
    have hlt : 0 < (1 - q) * ‖w - z‖ := mul_pos (by linarith) (by linarith)
    linarith
  exact sub_eq_zero.1 (norm_eq_zero.1 (le_antisymm h3 (norm_nonneg _)))

/-- Existence and uniqueness of a fixed point of `G` in `Metric.closedBall z₀ r` from
pointwise center enclosure, directional derivatives along affine lines, and a uniform
row-sum bound. -/
theorem existsUnique_fixedPoint_closedBall_of_lineDeriv {n : ℕ}
    {G : (Fin n → ℝ) → (Fin n → ℝ)}
    {DG : (Fin n → ℝ) → Fin n → Fin n → ℝ}
    {z₀ : Fin n → ℝ} {r η q : ℝ}
    (hr : 0 ≤ r) (hη : 0 ≤ η) (hq0 : 0 ≤ q) (hq1 : q < 1)
    (hstep : η + q * r ≤ r)
    (hcenter : ∀ i : Fin n, |G z₀ i - z₀ i| ≤ η)
    (hderiv : ∀ (x v : Fin n → ℝ) (t : ℝ) (i : Fin n),
      x + t • v ∈ Metric.closedBall z₀ r →
      HasDerivAt (fun s : ℝ => G (x + s • v) i)
        (∑ j : Fin n, DG (x + t • v) i j * v j) t)
    (hrow : ∀ z ∈ Metric.closedBall z₀ r, ∀ i : Fin n, ∑ j : Fin n, |DG z i j| ≤ q) :
    ∃! z : Fin n → ℝ, z ∈ Metric.closedBall z₀ r ∧ G z = z := by
  have hcenter_norm : ‖G z₀ - z₀‖ ≤ η := by
    refine (pi_norm_le_iff_of_nonneg hη).2 fun i => ?_
    rw [Pi.sub_apply, Real.norm_eq_abs]
    exact hcenter i
  have hlip := lipschitz_of_lineDeriv_rowSum_le (convex_closedBall z₀ r) hq0 hderiv hrow
  exact existsUnique_fixedPoint_closedBall_of_lipschitz hr hq0 hq1 hstep hcenter_norm hlip

/-- Interval-enclosure version of `existsUnique_fixedPoint_closedBall_of_lineDeriv`. -/
theorem existsUnique_fixedPoint_closedBall_of_lineDeriv_intervalEnclosure {n : ℕ}
    {G : (Fin n → ℝ) → (Fin n → ℝ)}
    {DG : (Fin n → ℝ) → Fin n → Fin n → ℝ}
    {z₀ gLo gHi : Fin n → ℝ}
    {dLo dHi : Fin n → Fin n → ℝ}
    {r η q : ℝ}
    (hr : 0 ≤ r) (hη : 0 ≤ η) (hq0 : 0 ≤ q) (hq1 : q < 1)
    (hstep : η + q * r ≤ r)
    (hg_enc : ∀ i : Fin n, gLo i ≤ G z₀ i ∧ G z₀ i ≤ gHi i)
    (hg_bound : ∀ i : Fin n, z₀ i - η ≤ gLo i ∧ gHi i ≤ z₀ i + η)
    (hderiv : ∀ (x v : Fin n → ℝ) (t : ℝ) (i : Fin n),
      x + t • v ∈ Metric.closedBall z₀ r →
      HasDerivAt (fun s : ℝ => G (x + s • v) i)
        (∑ j : Fin n, DG (x + t • v) i j * v j) t)
    (hd_enc : ∀ z ∈ Metric.closedBall z₀ r, ∀ i j : Fin n,
      dLo i j ≤ DG z i j ∧ DG z i j ≤ dHi i j)
    (hd_row : ∀ i : Fin n, ∑ j : Fin n, max |dLo i j| |dHi i j| ≤ q) :
    ∃! z : Fin n → ℝ, z ∈ Metric.closedBall z₀ r ∧ G z = z := by
  have hcenter : ∀ i : Fin n, |G z₀ i - z₀ i| ≤ η := by
    intro i
    have h1 := hg_enc i
    have h2 := hg_bound i
    exact abs_le.2 ⟨by linarith, by linarith⟩
  have hrow : ∀ z ∈ Metric.closedBall z₀ r, ∀ i : Fin n, ∑ j : Fin n, |DG z i j| ≤ q := by
    intro z hz i
    calc
      ∑ j : Fin n, |DG z i j|
          ≤ ∑ j : Fin n, max |dLo i j| |dHi i j| := by
            refine Finset.sum_le_sum fun j _ => ?_
            have hij := hd_enc z hz i j
            exact BoxContraction.abs_le_max_abs_of_mem_Icc hij.1 hij.2
      _ ≤ q := hd_row i
  exact existsUnique_fixedPoint_closedBall_of_lineDeriv hr hη hq0 hq1 hstep hcenter hderiv hrow

/-- A posteriori sharpened radius bound `‖z - z₀‖ ≤ η / (1 - q)` for any fixed point of `G`
in `Metric.closedBall z₀ r` under directional derivative hypotheses. -/
theorem fixedPoint_norm_sub_center_le_of_lineDeriv {n : ℕ}
    {G : (Fin n → ℝ) → (Fin n → ℝ)}
    {DG : (Fin n → ℝ) → Fin n → Fin n → ℝ}
    {z₀ z : Fin n → ℝ} {r η q : ℝ}
    (hr : 0 ≤ r) (hη : 0 ≤ η) (hq0 : 0 ≤ q) (hq1 : q < 1)
    (hcenter : ∀ i : Fin n, |G z₀ i - z₀ i| ≤ η)
    (hderiv : ∀ (x v : Fin n → ℝ) (t : ℝ) (i : Fin n),
      x + t • v ∈ Metric.closedBall z₀ r →
      HasDerivAt (fun s : ℝ => G (x + s • v) i)
        (∑ j : Fin n, DG (x + t • v) i j * v j) t)
    (hrow : ∀ x ∈ Metric.closedBall z₀ r, ∀ i : Fin n, ∑ j : Fin n, |DG x i j| ≤ q)
    (hz_mem : z ∈ Metric.closedBall z₀ r) (hz_fix : G z = z) :
    ‖z - z₀‖ ≤ η / (1 - q) := by
  have hz₀ : z₀ ∈ Metric.closedBall z₀ r := by
    rw [Metric.mem_closedBall, dist_self]
    exact hr
  have hlip := lipschitz_of_lineDeriv_rowSum_le (convex_closedBall z₀ r) hq0 hderiv hrow
  have hG0 : ‖G z₀ - z₀‖ ≤ η := by
    refine (pi_norm_le_iff_of_nonneg hη).2 fun i => ?_
    rw [Pi.sub_apply, Real.norm_eq_abs]
    exact hcenter i
  have htri : ‖z - z₀‖ ≤ ‖G z - G z₀‖ + ‖G z₀ - z₀‖ := by
    calc
      ‖z - z₀‖ = ‖(G z - G z₀) + (G z₀ - z₀)‖ := by rw [hz_fix, sub_add_sub_cancel]
      _ ≤ ‖G z - G z₀‖ + ‖G z₀ - z₀‖ := norm_add_le _ _
  have hq_bound : ‖G z - G z₀‖ ≤ q * ‖z - z₀‖ := hlip z hz_mem z₀ hz₀
  have h1q : 0 < 1 - q := by linarith
  have hmul : ‖z - z₀‖ * (1 - q) ≤ (η / (1 - q)) * (1 - q) := by
    rw [div_mul_eq_mul_div, mul_div_assoc, div_self (ne_of_gt h1q), mul_one]
    have hexp : ‖z - z₀‖ * (1 - q) = ‖z - z₀‖ - q * ‖z - z₀‖ := by ring
    linarith
  exact le_of_mul_le_mul_right hmul h1q

/-- Scalar derivative of a finite sum of real functions. -/
theorem hasDerivAt_finset_sum {ι : Type*} (s : Finset ι)
    {f : ι → ℝ → ℝ} {f' : ι → ℝ} {t : ℝ}
    (hf : ∀ j ∈ s, HasDerivAt (f j) (f' j) t) :
    HasDerivAt (fun u : ℝ => ∑ j ∈ s, f j u) (∑ j ∈ s, f' j) t := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa only [Finset.sum_empty] using hasDerivAt_const t (0 : ℝ)
  | @insert a s ha ih =>
    have hfun : (fun u : ℝ => ∑ j ∈ insert a s, f j u) =
        fun u : ℝ => f a u + ∑ j ∈ s, f j u := by
      ext u
      exact Finset.sum_insert ha
    rw [hfun, Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun j hj => hf j (Finset.mem_insert_of_mem hj))

/-- Directional derivative along an affine line for `BoxContraction.precondMap R F`. -/
theorem hasDerivAt_precondMap_line {n : ℕ}
    {R : Fin n → Fin n → ℝ}
    {F : (Fin n → ℝ) → (Fin n → ℝ)}
    {JF : (Fin n → ℝ) → Fin n → Fin n → ℝ}
    {x v : Fin n → ℝ} {t : ℝ}
    (hF : ∀ j : Fin n,
      HasDerivAt (fun s : ℝ => F (x + s • v) j)
        (∑ k : Fin n, JF (x + t • v) j k * v k) t)
    (i : Fin n) :
    HasDerivAt (fun s : ℝ => BoxContraction.precondMap R F (x + s • v) i)
      (∑ j : Fin n, BoxContraction.defectMatrix R (JF (x + t • v)) i j * v j) t := by
  have hid : HasDerivAt (fun s : ℝ => (x + s • v) i) (v i) t := by
    have h1 : HasDerivAt (fun _ : ℝ => x i) (0 : ℝ) t := hasDerivAt_const t (x i)
    have h2 : HasDerivAt (fun s : ℝ => s • v i) ((1 : ℝ) • v i) t :=
      (hasDerivAt_id t).smul_const (v i)
    have h3 : HasDerivAt (fun s : ℝ => x i + s • v i) ((0 : ℝ) + (1 : ℝ) • v i) t :=
      h1.add h2
    rw [zero_add, one_smul] at h3
    have hfun : (fun s : ℝ => x i + s • v i) = fun s : ℝ => (x + s • v) i := by
      ext s
      simp only [Pi.add_apply, Pi.smul_apply]
    rw [hfun] at h3
    exact h3
  have hterm : ∀ j : Fin n,
      HasDerivAt (fun s : ℝ => R i j * F (x + s • v) j)
        (R i j * ∑ k : Fin n, JF (x + t • v) j k * v k) t :=
    fun j => (hF j).const_mul (R i j)
  have hsum : HasDerivAt (fun s : ℝ => ∑ j : Fin n, R i j * F (x + s • v) j)
      (∑ j : Fin n, R i j * ∑ k : Fin n, JF (x + t • v) j k * v k) t :=
    hasDerivAt_finset_sum Finset.univ fun j _ => hterm j
  have hsub : HasDerivAt (fun s : ℝ => BoxContraction.precondMap R F (x + s • v) i)
      (v i - ∑ k : Fin n, R i k * (∑ j : Fin n, JF (x + t • v) k j * v j)) t :=
    hid.sub hsum
  have hval :
      v i - ∑ k : Fin n, R i k * (∑ j : Fin n, JF (x + t • v) k j * v j) =
        ∑ j : Fin n, BoxContraction.defectMatrix R (JF (x + t • v)) i j * v j := by
    dsimp only [BoxContraction.defectMatrix]
    have hdiag : ∑ j : Fin n, (if i = j then (1 : ℝ) else 0) * v j = v i := by
      have hcongr : ∑ j : Fin n, (if i = j then (1 : ℝ) else 0) * v j =
          ∑ j : Fin n, if i = j then v j else 0 := by
        refine Finset.sum_congr rfl fun j _ => ?_
        by_cases h : i = j <;> simp [h]
      rw [hcongr, Finset.sum_ite_eq, ite_eq_left (Finset.mem_univ i)]
    have hdouble :
        ∑ k : Fin n, R i k * (∑ j : Fin n, JF (x + t • v) k j * v j) =
          ∑ j : Fin n, (∑ k : Fin n, R i k * JF (x + t • v) k j) * v j := by
      calc
        ∑ k : Fin n, R i k * (∑ j : Fin n, JF (x + t • v) k j * v j)
            = ∑ k : Fin n, ∑ j : Fin n, R i k * (JF (x + t • v) k j * v j) := by
              refine Finset.sum_congr rfl fun k _ => by rw [Finset.mul_sum]
        _ = ∑ j : Fin n, ∑ k : Fin n, R i k * (JF (x + t • v) k j * v j) :=
              Finset.sum_comm
        _ = ∑ j : Fin n, (∑ k : Fin n, R i k * JF (x + t • v) k j) * v j := by
              refine Finset.sum_congr rfl fun j _ => ?_
              rw [Finset.sum_mul]
              refine Finset.sum_congr rfl fun k _ => by ring
    calc
      v i - ∑ k : Fin n, R i k * (∑ j : Fin n, JF (x + t • v) k j * v j)
          = (∑ j : Fin n, (if i = j then (1 : ℝ) else 0) * v j) -
              ∑ j : Fin n, (∑ k : Fin n, R i k * JF (x + t • v) k j) * v j := by
            rw [hdiag, hdouble]
      _ = ∑ j : Fin n, ((if i = j then (1 : ℝ) else 0) * v j -
            (∑ k : Fin n, R i k * JF (x + t • v) k j) * v j) := by
            rw [Finset.sum_sub_distrib]
      _ = ∑ j : Fin n, ((if i = j then (1 : ℝ) else 0) -
            ∑ k : Fin n, R i k * JF (x + t • v) k j) * v j := by
            refine Finset.sum_congr rfl fun j _ => by ring
  rw [hval] at hsub
  exact hsub

/-- Existence and uniqueness of a zero of `F` in `Metric.closedBall z₀ r` via the preconditioned
map `z ↦ z - R * F(z)` using scalar directional derivatives along every affine line.
Invertibility of `R` is deduced from the defect row-sum bound `q < 1`. -/
theorem existsUnique_zero_closedBall_preconditioned_of_lineDeriv {n : ℕ}
    {F : (Fin n → ℝ) → (Fin n → ℝ)}
    {JF : (Fin n → ℝ) → Fin n → Fin n → ℝ}
    {R : Fin n → Fin n → ℝ}
    {z₀ : Fin n → ℝ} {r η q : ℝ}
    (hr : 0 ≤ r) (hη : 0 ≤ η) (hq0 : 0 ≤ q) (hq1 : q < 1)
    (hstep : η + q * r ≤ r)
    (hres : ∀ i : Fin n, |∑ j : Fin n, R i j * F z₀ j| ≤ η)
    (hFderiv : ∀ (x v : Fin n → ℝ) (t : ℝ) (i : Fin n),
      x + t • v ∈ Metric.closedBall z₀ r →
      HasDerivAt (fun s : ℝ => F (x + s • v) i)
        (∑ j : Fin n, JF (x + t • v) i j * v j) t)
    (hrow : ∀ z ∈ Metric.closedBall z₀ r, ∀ i : Fin n,
      ∑ j : Fin n, |BoxContraction.defectMatrix R (JF z) i j| ≤ q) :
    ∃! z : Fin n → ℝ, z ∈ Metric.closedBall z₀ r ∧ F z = 0 := by
  have hcenter : ∀ i : Fin n, |BoxContraction.precondMap R F z₀ i - z₀ i| ≤ η := by
    intro i
    have hsub : BoxContraction.precondMap R F z₀ i - z₀ i =
        -(∑ j : Fin n, R i j * F z₀ j) := by
      dsimp only [BoxContraction.precondMap]
      ring
    rw [hsub, abs_neg]
    exact hres i
  have hGderiv : ∀ (x v : Fin n → ℝ) (t : ℝ) (i : Fin n),
      x + t • v ∈ Metric.closedBall z₀ r →
      HasDerivAt (fun s : ℝ => BoxContraction.precondMap R F (x + s • v) i)
        (∑ j : Fin n, BoxContraction.defectMatrix R (JF (x + t • v)) i j * v j) t :=
    fun x v t i hxt =>
      hasDerivAt_precondMap_line (fun j => hFderiv x v t j hxt) i
  obtain ⟨z, ⟨hz_mem, hz_fix⟩, hz_uniq⟩ :=
    existsUnique_fixedPoint_closedBall_of_lineDeriv hr hη hq0 hq1 hstep hcenter hGderiv hrow
  have hz₀ : z₀ ∈ Metric.closedBall z₀ r := by
    rw [Metric.mem_closedBall, dist_self]
    exact hr
  have hRFz : ∀ i : Fin n, ∑ j : Fin n, R i j * F z j = 0 := by
    intro i
    have hi := congrFun hz_fix i
    dsimp only [BoxContraction.precondMap] at hi
    linarith
  have hFz : F z = 0 :=
    BoxContraction.mulVec_injective_of_defect_rowSum_lt_one hq0 hq1 (hrow z₀ hz₀) (F z) hRFz
  refine ⟨z, ⟨hz_mem, hFz⟩, ?_⟩
  rintro w ⟨hw_mem, hw0⟩
  have hw_fix : BoxContraction.precondMap R F w = w := by
    ext i
    dsimp only [BoxContraction.precondMap]
    simp [hw0]
  exact hz_uniq w ⟨hw_mem, hw_fix⟩

/-- Variant of `existsUnique_zero_closedBall_preconditioned_of_lineDeriv` assuming directional
derivative identities at `t = 0` for arbitrary basepoints in `Metric.closedBall z₀ r`. -/
theorem existsUnique_zero_closedBall_preconditioned_of_lineDerivAtZero {n : ℕ}
    {F : (Fin n → ℝ) → (Fin n → ℝ)}
    {JF : (Fin n → ℝ) → Fin n → Fin n → ℝ}
    {R : Fin n → Fin n → ℝ}
    {z₀ : Fin n → ℝ} {r η q : ℝ}
    (hr : 0 ≤ r) (hη : 0 ≤ η) (hq0 : 0 ≤ q) (hq1 : q < 1)
    (hstep : η + q * r ≤ r)
    (hres : ∀ i : Fin n, |∑ j : Fin n, R i j * F z₀ j| ≤ η)
    (hFzero : ∀ (z v : Fin n → ℝ) (i : Fin n), z ∈ Metric.closedBall z₀ r →
      HasDerivAt (fun s : ℝ => F (z + s • v) i) (∑ j : Fin n, JF z i j * v j) 0)
    (hrow : ∀ z ∈ Metric.closedBall z₀ r, ∀ i : Fin n,
      ∑ j : Fin n, |BoxContraction.defectMatrix R (JF z) i j| ≤ q) :
    ∃! z : Fin n → ℝ, z ∈ Metric.closedBall z₀ r ∧ F z = 0 :=
  existsUnique_zero_closedBall_preconditioned_of_lineDeriv hr hη hq0 hq1 hstep hres
    (hasDerivAt_line_of_at_zero hFzero) hrow

/-- Concrete interval-enclosure version of
`existsUnique_zero_closedBall_preconditioned_of_lineDeriv`. -/
theorem existsUnique_zero_closedBall_preconditioned_of_lineDeriv_intervalEnclosure {n : ℕ}
    {F : (Fin n → ℝ) → (Fin n → ℝ)}
    {JF : (Fin n → ℝ) → Fin n → Fin n → ℝ}
    {R : Fin n → Fin n → ℝ}
    {z₀ resLo resHi : Fin n → ℝ}
    {defLo defHi : Fin n → Fin n → ℝ}
    {r η q : ℝ}
    (hr : 0 ≤ r) (hη : 0 ≤ η) (hq0 : 0 ≤ q) (hq1 : q < 1)
    (hstep : η + q * r ≤ r)
    (hres_enc : ∀ i : Fin n,
      resLo i ≤ (∑ j : Fin n, R i j * F z₀ j) ∧ (∑ j : Fin n, R i j * F z₀ j) ≤ resHi i)
    (hres_bound : ∀ i : Fin n, max |resLo i| |resHi i| ≤ η)
    (hFderiv : ∀ (x v : Fin n → ℝ) (t : ℝ) (i : Fin n),
      x + t • v ∈ Metric.closedBall z₀ r →
      HasDerivAt (fun s : ℝ => F (x + s • v) i)
        (∑ j : Fin n, JF (x + t • v) i j * v j) t)
    (hdef_enc : ∀ z ∈ Metric.closedBall z₀ r, ∀ i j : Fin n,
      defLo i j ≤ BoxContraction.defectMatrix R (JF z) i j ∧
        BoxContraction.defectMatrix R (JF z) i j ≤ defHi i j)
    (hdef_row : ∀ i : Fin n, ∑ j : Fin n, max |defLo i j| |defHi i j| ≤ q) :
    ∃! z : Fin n → ℝ, z ∈ Metric.closedBall z₀ r ∧ F z = 0 := by
  have hres : ∀ i : Fin n, |∑ j : Fin n, R i j * F z₀ j| ≤ η := by
    intro i
    have h1 := hres_enc i
    exact le_trans (BoxContraction.abs_le_max_abs_of_mem_Icc h1.1 h1.2) (hres_bound i)
  have hrow : ∀ z ∈ Metric.closedBall z₀ r, ∀ i : Fin n,
      ∑ j : Fin n, |BoxContraction.defectMatrix R (JF z) i j| ≤ q := by
    intro z hz i
    calc
      ∑ j : Fin n, |BoxContraction.defectMatrix R (JF z) i j|
          ≤ ∑ j : Fin n, max |defLo i j| |defHi i j| := by
            refine Finset.sum_le_sum fun j _ => ?_
            have hij := hdef_enc z hz i j
            exact BoxContraction.abs_le_max_abs_of_mem_Icc hij.1 hij.2
      _ ≤ q := hdef_row i
  exact existsUnique_zero_closedBall_preconditioned_of_lineDeriv
    hr hη hq0 hq1 hstep hres hFderiv hrow

/-- A posteriori sharpened radius bound `‖z - z₀‖ ≤ η / (1 - q)` for any root of `F` in
`Metric.closedBall z₀ r` under directional derivative hypotheses. -/
theorem zero_norm_sub_center_le_preconditioned_of_lineDeriv {n : ℕ}
    {F : (Fin n → ℝ) → (Fin n → ℝ)}
    {JF : (Fin n → ℝ) → Fin n → Fin n → ℝ}
    {R : Fin n → Fin n → ℝ}
    {z₀ z : Fin n → ℝ} {r η q : ℝ}
    (hr : 0 ≤ r) (hη : 0 ≤ η) (hq0 : 0 ≤ q) (hq1 : q < 1)
    (hres : ∀ i : Fin n, |∑ j : Fin n, R i j * F z₀ j| ≤ η)
    (hFderiv : ∀ (x v : Fin n → ℝ) (t : ℝ) (i : Fin n),
      x + t • v ∈ Metric.closedBall z₀ r →
      HasDerivAt (fun s : ℝ => F (x + s • v) i)
        (∑ j : Fin n, JF (x + t • v) i j * v j) t)
    (hrow : ∀ x ∈ Metric.closedBall z₀ r, ∀ i : Fin n,
      ∑ j : Fin n, |BoxContraction.defectMatrix R (JF x) i j| ≤ q)
    (hz_mem : z ∈ Metric.closedBall z₀ r) (hz0 : F z = 0) :
    ‖z - z₀‖ ≤ η / (1 - q) := by
  have hcenter : ∀ i : Fin n, |BoxContraction.precondMap R F z₀ i - z₀ i| ≤ η := by
    intro i
    have hsub : BoxContraction.precondMap R F z₀ i - z₀ i =
        -(∑ j : Fin n, R i j * F z₀ j) := by
      dsimp only [BoxContraction.precondMap]
      ring
    rw [hsub, abs_neg]
    exact hres i
  have hGderiv : ∀ (x v : Fin n → ℝ) (t : ℝ) (i : Fin n),
      x + t • v ∈ Metric.closedBall z₀ r →
      HasDerivAt (fun s : ℝ => BoxContraction.precondMap R F (x + s • v) i)
        (∑ j : Fin n, BoxContraction.defectMatrix R (JF (x + t • v)) i j * v j) t :=
    fun x v t i hxt =>
      hasDerivAt_precondMap_line (fun j => hFderiv x v t j hxt) i
  have hz_fix : BoxContraction.precondMap R F z = z := by
    ext i
    dsimp only [BoxContraction.precondMap]
    simp [hz0]
  exact fixedPoint_norm_sub_center_le_of_lineDeriv
    hr hη hq0 hq1 hcenter hGderiv hrow hz_mem hz_fix

end BoxContractionLine

end

end Papers.other_five_squarings
