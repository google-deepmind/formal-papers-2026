module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qi Lü and Yu Wang, "From Continuous to
   Fully Discrete Carleman Estimates: A Transfer Principle for Parabolic Schemes",
   arXiv:2610.02983v2, https://arxiv.org/abs/2610.02983v2. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

/-
Copyright (c) 2026 Yu Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yu Wang
-/

public import Papers.arxiv_2610_02983.Spatial.StretchedRefinement
public import Papers.arxiv_2610_02983.Control.PhysicalRefinement
public import Papers.arxiv_2610_02983.Transfer.StretchedBoxHeat

/-! A nonlinear chart and arbitrarily fine admissible grids for the stretched heat estimate. -/

public noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace Papers.arxiv_2610_02983.StretchedCartesian.ChartFamily

/-- The same quadratic coordinate stretches each axis of the unit cube onto `[0,2]`. -/
@[expose] def quadraticChart (d : ℕ) : ChartFamily d where
  coord := fun _ x => x + x ^ 2
  lower := 1
  lower_pos := zero_lt_one
  smooth := fun _ => (contDiff_id.add (contDiff_id.pow 2)).contDiffOn
  lower_bound := by
    intro _ x hx
    have h := ((hasDerivAt_id x).add ((hasDerivAt_id x).pow 2)).deriv
    change 1 ≤ deriv ((id : ℝ → ℝ) + id ^ 2) x
    rw [h]
    simp only [Nat.cast_ofNat, id_eq, Nat.add_one_sub_one, pow_one, mul_one,
        le_add_iff_nonneg_right, Nat.ofNat_pos, mul_nonneg_iff_of_pos_left]
    linarith [hx.1]

/-- Adjacent physical spacings differ by exactly `2 / n²`. -/
theorem quadratic_width_difference {d n : ℕ} (j : Fin d) (k : ℕ) :
    ((quadraticChart d).grid (fun _ => n)).width j ((k : ℤ) + 1) -
      ((quadraticChart d).grid (fun _ => n)).width j k = 2 / (n : ℝ) ^ 2 := by
  rw [← Int.natCast_succ]
  change ((quadraticChart d).grid _).width j ((k + 1 : ℕ) : ℤ) - _ = _
  rw [width_nat, width_nat]
  simp only [step, quadraticChart]
  push_cast
  ring

private def flatWeight (q : ℝ) (hq : 1 ≤ q) : TimeWeight :=
  ⟨fun _ => q, q, fun _ => hq, fun _ => le_rfl⟩

private theorem flatWeight_regular {q β T : ℝ} (hq : 1 ≤ q) (hβ : 0 < β) :
    IntervalQClass (flatWeight q hq).q T β q := by
  have hq0 : 0 ≤ q := zero_le_one.trans hq
  have hd : derivWithin (fun _ : ℝ => q) (Icc 0 T) = 0 := derivWithin_const _ _
  change IntervalQClass (fun _ : ℝ => q) T β q
  refine ⟨hβ, hq, contDiffOn_const, fun _ _ => le_rfl, ?_, ?_, rfl, ?_, ?_⟩
  · intro t _
    simpa only [hd, Pi.zero_apply, abs_zero] using (mul_nonneg hβ.le (sq_nonneg q))
  · intro t _
    simpa only [hd, derivWithin_zero, Pi.zero_apply, abs_zero] using
      (mul_nonneg (sq_nonneg β) (pow_nonneg hq0 3))
  · rw [hd]
    rfl
  · rw [hd, derivWithin_zero]
    rfl

/-- For every positive mesh and time cutoff the genuinely nonuniform quadratic family
admits arbitrarily many cells, a fixed positive period, and the required weight scale. -/
theorem quadratic_heat_grids (d m : ℕ) {T β q κ h0 Δ0 : ℝ} (hT : 0 < T) (hβ : 0 < β)
    (hq : 1 ≤ q) (hκ : 0 < κ) (hh0 : 0 < h0) (hΔ0 : 0 < Δ0) :
    ∃ n : ℕ, m ≤ n ∧ 2 ≤ n ∧
      (∀ j k : Fin (d + 1), ((fun _ => n) j : ℝ) ≤ 1 * (fun _ => n) k) ∧
      (∀ j : Fin (d + 1), ((quadraticChart (d + 1)).grid (fun _ => n)).width j 0 <
        ((quadraticChart (d + 1)).grid (fun _ => n)).width j 1) ∧
      let h := (quadraticChart (d + 1)).meshSize (fun _ => n)
      0 < h ∧ h ≤ h0 ∧ ∃ (g : TimeGrid) (w : TimeWeight), g.period = T ∧ g.steps = n ∧
        g.dt ≤ Δ0 ∧ IntervalQClass w.q g.period β q ∧ w.max = q ∧
          w.max ≤ κ * min (h ^ (-(4 / 5 : ℝ))) (g.dt ^ (-(2 / 5 : ℝ))) := by
  let F := quadraticChart (d + 1)
  let h : ℕ → ℝ := fun n => F.meshSize (fun _ => n + 2)
  let dt : ℕ → ℝ := fun n => T / ((n + 2 : ℕ) : ℝ)
  have hh (n : ℕ) : 0 < h n := F.meshSize_pos (by omega) _ (fun _ => by omega)
  have hdt (n : ℕ) : 0 < dt n := div_pos hT (by positivity)
  have hhlim : Tendsto h atTop (𝓝 0) :=
    F.meshSize_tendsto_zero _ (fun _ => tendsto_add_atTop_nat 2)
  have hdtlim : Tendsto dt atTop (𝓝 0) :=
    (tendsto_const_div_atTop_nhds_zero_nat T).comp (tendsto_add_atTop_nat 2)
  have hs := Physical.physicalMeshScale_tendsto_atTop hκ h dt hh hdt hhlim hdtlim
  obtain ⟨n, hmn, hnh, hnt, hns⟩ := ((eventually_ge_atTop m).and
    ((hhlim.eventually (gt_mem_nhds hh0)).and
      ((hdtlim.eventually (gt_mem_nhds hΔ0)).and (hs.eventually_ge_atTop q)))).exists
  refine ⟨n + 2, by omega, by omega, fun _ _ => by simp, ?_, hh n, hnh.le, ?_⟩
  · intro j
    have hx := quadratic_width_difference (n := n + 2) j 0
    simp only [Nat.cast_zero, zero_add] at hx
    exact sub_pos.mp (hx.trans_gt (by positivity))
  · let g : TimeGrid := ⟨n + 2, by omega, dt n, hdt n⟩
    refine ⟨g, flatWeight q hq, ?_, rfl, hnt.le, flatWeight_regular hq hβ, rfl, hns⟩
    change ((n + 2 : ℕ) : ℝ) * (T / ((n + 2 : ℕ) : ℝ)) = T
    field_simp

/-- On the physical box `(0,2)ᵈ`, the two heat estimates hold along genuine nonlinear
meshes of arbitrary fineness, with observation in the strictly interior box `(1/4,7/4)ᵈ`. -/
theorem quadratic_box_heat_estimates (d : ℕ) {T : ℝ} (hT : 0 < T) :
    let F := quadraticChart (d + 1)
    let W := openCoordinateBox (d := d + 1) (fun _ => 1 / 2) (fun _ => 3 / 2)
    let ω := openCoordinateBox (d := d + 1) (fun _ => 1 / 4) (fun _ => 7 / 4)
    ∃ (c : SpatialCoordinates (d + 1)) (l C : ℝ), c ∈ W ∧ 0 < C ∧ ∃ hl : 1 ≤ l,
      let ρ := interiorSpatialProfile (volume.restrict F.physicalBox) c (zero_le_one.trans hl)
      ∀ m : ℕ, ∃ n : ℕ, m ≤ n ∧ ∃ hn : 2 ≤ n,
        let N := fun _ : Fin (d + 1) => n
        let G := F.grid N
        let e := F.grid_domain N (fun _ => by dsimp [N]; omega)
        ∃ (g : TimeGrid) (w : TimeWeight), g.steps = n ∧ g.period = T ∧
          (∀ j, G.width j 0 < G.width j 1) ∧
          let p := G.heatGeometryOn (openCoordinateBox_isOpen _ _) ρ w W ω
            (openCoordinateBox_isOpen _ _).measurableSet
          (∀ (s : Orientation) (f z : g.Sequence G.HilbertState),
            s.difference g z + g.map G.hilbertOperator z = f →
            p.nodeEnergy g (G.hilbertReconstructionOn e) z ≤
              C * (p.loadSq g f + p.observationSq g (G.hilbertObserve ω) z)) ∧
          ∀ (s : Orientation) (z : g.Sequence G.HilbertState),
            p.nodeEnergy g (G.hilbertReconstructionOn e) z ≤ C *
              (g.weightedSq (p.node g p.state) (s.difference g z + g.map G.hilbertOperator z) +
                p.observationSq g (G.hilbertObserve ω) z) := by
  intro F W ω
  have hWS : W ⊆ F.physicalBox := by
    intro x hx j
    have hj := hx j
    change 1 / 2 < x j ∧ x j < 3 / 2 at hj
    change 0 + 0 ^ 2 < x j ∧ x j < 1 + 1 ^ 2
    constructor <;> linarith
  have hinc : closure W ⊆ ω := by
    dsimp only [W]
    rw [closure_openCoordinateBox _ _ (fun _ => by norm_num)]
    intro x hx j
    have hj := hx j
    change 1 / 2 ≤ x j ∧ x j ≤ 3 / 2 at hj
    change 1 / 4 < x j ∧ x j < 7 / 4
    constructor <;> linarith
  obtain ⟨c, l, β, q, κ, h0, Δ0, C, hc, hl, hβ, _, hq, hκ, hh0, _, hΔ0, _, hC, _, H⟩ :=
    F.physical_box_heat_estimates zero_lt_one (openCoordinateBox_isOpen _ _)
      (openCoordinateBox_nonempty _ _ (fun _ => by norm_num)) hWS
      (openCoordinateBox_isOpen _ _) hinc
  refine ⟨c, l, C, hc, hC, hl, ?_⟩
  dsimp only
  intro m
  obtain ⟨n, hmn, hn, hratio, hwidth, _, hh, g, w, hperiod, hsteps, hdt, hclass, _, hscale⟩ :=
    quadratic_heat_grids d m hT hβ hq hκ hh0 hΔ0
  exact ⟨n, hmn, hn, g, w, hsteps, hperiod, hwidth,
    H (fun _ => n) (fun _ => by omega) hratio hh g w hclass hdt hscale⟩

end Papers.arxiv_2610_02983.StretchedCartesian.ChartFamily
