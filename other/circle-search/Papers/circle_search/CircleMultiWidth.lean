module

/-
Copyright (c) 2026 Samuil Petkov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuil Petkov
-/

/- Source paper attribution (adapted work):
Samuil Petkov, "Why Thirds Cost More Than Quarters in Search on a Circle",
Hexagon 2612.05288v1 (2026), https://hexagonmath.org/2612.05288v1, CC BY 4.0.
Adapted from https://github.com/SamPetkov/circle-search/tree/c328901d24a212e05a3e06dbf5cebd93ecfb167e
-/

public import Papers.circle_search.CircleMultiWidth1

/-!
# CircleMultiWidth

Part of the Lean 4 formalization of `other/circle-search` (Hexagon `2612.05288v1`).
-/

namespace Papers.circle_search

@[expose] public section

open Finset
open CircleSearch
open CircleMultiRound

namespace CircleMultiWidth

/-! ## Multi-Width Polygon Search & Asymptotic Law with `q = Q` -/

/-- Allowed tests when arcs of any scaled width `s * L` (`s ∈ steps`) are permitted on
`Fin (Q * L)`. -/
def MultiArcAllowed (Q L : ℕ) (steps : List ℕ) (f : Fin (Q * L) → Bool) : Prop :=
  ∃ s ∈ steps, ∃ u : Fin (Q * L), f = inArc (Q * L) (s * L) u

/-- Optimal `r`-round worst-case cost for the multi-width polygon problem. -/
noncomputable def multiPolyCost (r Q L : ℕ) (steps : List ℕ) : ℕ :=
  open Classical in
  if h : ∃ C : ℕ, ∃ S : Strategy (Q * L) (MultiArcAllowed Q L steps) r C, Separates S then
    Nat.find h
  else
    0

private lemma multiPolyCost_le {r Q L C : ℕ} {steps : List ℕ}
    (S : Strategy (Q * L) (MultiArcAllowed Q L steps) r C) (hS : Separates S) :
    multiPolyCost r Q L steps ≤ C := by
  classical
  have hex : ∃ C' : ℕ, ∃ S' : Strategy (Q * L) (MultiArcAllowed Q L steps) r C', Separates S' :=
    ⟨C, S, hS⟩
  unfold multiPolyCost
  rw [dite_eq_left hex]
  exact Nat.find_min' hex ⟨S, hS⟩

private lemma multiPolyCost_spec_of_exists {r Q L : ℕ} {steps : List ℕ}
    (hex : ∃ C : ℕ, ∃ S : Strategy (Q * L) (MultiArcAllowed Q L steps) r C, Separates S) :
    ∃ S : Strategy (Q * L) (MultiArcAllowed Q L steps) r (multiPolyCost r Q L steps),
      Separates S := by
  classical
  unfold multiPolyCost
  rw [dite_eq_left hex]
  exact Nat.find_spec hex

/-- Per-query projected support bound when each query `j` has width `w j` with `Q * w j = p_j * N`
    (zero displacement `E = 0` for every query simultaneously). -/
lemma projHits_support_zero_disp {N b Q h : ℕ} {u w : ℕ → ℕ}
    (hmult : ∀ j < b, ∃ pj : ℕ, Q * w j = pj * N) :
    ∀ j < b, ((Finset.range N).filter (fun r => 0 < projHits N Q h u w r j)).card ≤ Q * h := by
  intro j hj
  rcases hmult j hj with ⟨pj, hpj⟩
  have hsub : (Finset.range N).filter (fun r => 0 < projHits N Q h u w r j) ⊆
      (Finset.range (Q * h)).image (fun t => (Q * u j + t) % N) := by
    intro r hr
    rw [Finset.mem_filter] at hr
    have hpos : 0 < projHits N Q h u w r j := hr.2
    unfold projHits at hpos
    rw [Finset.mem_image]
    by_cases h0 : ∃ s : Fin (Q * h), (Q * u j + s.val) % N = r
    · rcases h0 with ⟨s, hs⟩
      exact ⟨s.val, Finset.mem_range.mpr s.isLt, hs⟩
    · have h1 : ∃ s : Fin (Q * h), (Q * (u j + w j) + s.val) % N = r := by
        by_contra h1'
        simp [h0, h1'] at hpos
      rcases h1 with ⟨s, hs⟩
      refine ⟨s.val, Finset.mem_range.mpr s.isLt, ?_⟩
      rw [← hs]
      have heq : Q * (u j + w j) + s.val = (Q * u j + s.val) + pj * N := by
        rw [Nat.mul_add, hpj]
        ring
      rw [heq, Nat.add_mul_mod_self_right]
  calc
    ((Finset.range N).filter (fun r => 0 < projHits N Q h u w r j)).card
        ≤ ((Finset.range (Q * h)).image (fun t => (Q * u j + t) % N)).card :=
          Finset.card_le_card hsub
    _ ≤ (Finset.range (Q * h)).card := Finset.card_image_le
    _ = Q * h := Finset.card_range _

/-- Multi-width lower bound via `PairedCover.projection` applied to all allowed widths at once. -/
theorem multi_width_lb {Q L sMin sMax r C : ℕ} {steps : List ℕ}
    (hQ : 0 < Q) (hL : 0 < L) (hsMin : 0 < sMin) (hs : sMin ≤ sMax) (h2s : 2 * sMax ≤ Q)
    (hbounds : ∀ s ∈ steps, sMin ≤ s ∧ s ≤ sMax)
    (S : Strategy (Q * L) (MultiArcAllowed Q L steps) r C) (hS : Separates S) :
    ∃ b s : ℕ, 1 ≤ b ∧ b + s = C ∧
      (capF (r - 1) s ≤ sMin * L → capF (r - 1) s ≤ (Q - sMax) * L →
        Q * capF (r - 1) s ≤ Q * L →
        (Q * L) * ((Q + 1) / 2) ≤ b * (Q * capF (r - 1) s)) := by
  set N := Q * L
  set wMin := sMin * L
  set wMax := sMax * L
  have hw0 : 0 < wMin := Nat.mul_pos hsMin hL
  have hw : wMin ≤ wMax := Nat.mul_le_mul_right L hs
  have h2w : 2 * wMax ≤ N := by
    have := Nat.mul_le_mul_right L h2s
    dsimp only [wMax, N]
    linarith
  have hwN : wMax < N := by omega
  have hN2 : 2 ≤ N := by omega
  have hN : 0 < N := by omega
  rcases extract_first_nonempty hN2 S hS with ⟨r', b, hr', hb1, hbC, qs, hvalid, next, hdist⟩
  let s : ℕ := C - b
  have hbs : b + s = C := by dsimp only [s]; omega
  have hchoose : ∀ i : Fin b, ∃ us : Fin N × ℕ,
      us.2 ∈ steps ∧ qs i = inArc N (us.2 * L) us.1 := by
    intro i
    rcases hvalid i with ⟨si, hsi, ui, heq⟩
    exact ⟨(ui, si), hsi, heq⟩
  let u : ℕ → ℕ := fun j =>
    if hj : j < b then (Classical.choose (hchoose ⟨j, hj⟩)).1.val else 0
  let stepJ : ℕ → ℕ := fun j =>
    if hj : j < b then (Classical.choose (hchoose ⟨j, hj⟩)).2 else sMin
  let w : ℕ → ℕ := fun j => stepJ j * L
  have hfam : BoundedArcFamily N wMin wMax (MultiArcAllowed Q L steps) := by
    intro f ⟨si, hsi, ui, hf⟩
    have hb := hbounds si hsi
    exact ⟨ui, si * L, Nat.mul_le_mul_right L hb.1, Nat.mul_le_mul_right L hb.2, hf⟩
  refine ⟨b, s, hb1, hbs, ?_⟩
  intro hlo hhi hqh
  set h := capF (r - 1) s
  have hN_sub : (Q - sMax) * L = N - wMax := by
    dsimp only [N, wMax]
    rw [Nat.sub_mul]
  have hhi' : h ≤ N - wMax := by rw [← hN_sub]; exact hhi
  -- Derive window coverage directly for `(u, w)` using `run_capacity`.
  have hpos : 1 ≤ h := capF_pos (r - 1) s
  have hcap_le : capF r' s ≤ h := capF_mono_u (by omega)
  have hcov : ∀ y < N, ∃ j < b, ∃ d < h, y = (u j + d) % N ∨ y = (u j + w j + d) % N := by
    intro y hy
    have hhN : h ≤ N := by omega
    let x : Fin N := ⟨(y + (N - h)) % N, Nat.mod_lt _ hN⟩
    have hex_step : ∃ k < h, ∃ i : Fin b,
        qs i (shiftV N hN x k) ≠ qs i (shiftV N hN x (k + 1)) := by
      by_contra hall
      have hconst : ∀ k < h + 1, ∀ i : Fin b, qs i (shiftV N hN x k) = qs i x := by
        intro k hk i
        induction k with
        | zero => rw [shiftV_zero]
        | succ k ihk =>
          have hstep : qs i (shiftV N hN x k) = qs i (shiftV N hN x (k + 1)) := by
            by_contra hne
            exact hall ⟨k, by omega, i, hne⟩
          rw [← hstep]
          exact ihk (by omega)
      have hflip_run : ∀ f, MultiArcAllowed Q L steps f → ∀ k₁ < (h + 1) - 1, ∀ k₂ < (h + 1) - 1,
          f (shiftV N hN x k₁) ≠ f (shiftV N hN x (k₁ + 1)) →
          f (shiftV N hN x k₂) ≠ f (shiftV N hN x (k₂ + 1)) → k₁ = k₂ := by
        intro f hf k₁ hk₁ k₂ hk₂ hf₁ hf₂
        rcases hfam f hf with ⟨uf, wf, hwf1, hwf2, rfl⟩
        exact inArc_flip_at_most_once (L := h + 1) (by omega) (by omega) (by omega) (by omega)
          uf x hk₁ hk₂ hf₁ hf₂
      have hdist_run : ∀ k₁ < h + 1, ∀ k₂ < h + 1, k₁ ≠ k₂ →
          distinguishes (next (fun i => qs i x)) (shiftV N hN x k₁) (shiftV N hN x k₂) := by
        intro k₁ hk₁ k₂ hk₂ hne
        have hveq_ne : shiftV N hN x k₁ ≠ shiftV N hN x k₂ := by
          intro hv
          have hmod : (x.val + k₁) % N = (x.val + k₂) % N := congrArg Fin.val hv
          exact hne (mod_add_cancel (by omega) (by omega) hmod)
        have hsame : ∀ i, qs i (shiftV N hN x k₁) = qs i (shiftV N hN x k₂) :=
          fun i => (hconst k₁ hk₁ i).trans (hconst k₂ hk₂ i).symm
        have hd := hdist _ _ hveq_ne hsame
        have hpat : (fun i => qs i (shiftV N hN x k₁)) = (fun i => qs i x) :=
          funext (fun i => hconst k₁ hk₁ i)
        rw [hpat] at hd
        exact hd
      have hle : h + 1 ≤ capF r' s :=
        run_capacity hN (next (fun i => qs i x)) x (h + 1) (by omega) hflip_run hdist_run
      omega
    rcases hex_step with ⟨k, hk, i, hi⟩
    have hspec := Classical.choose_spec (hchoose i)
    set ui := (Classical.choose (hchoose i)).1
    set si := (Classical.choose (hchoose i)).2
    have hsi_b := hbounds si hspec.1
    have hwi0 : 0 < si * L := Nat.mul_pos (by omega) hL
    have hwiN : si * L < N := by
      have : si * L ≤ wMax := Nat.mul_le_mul_right L hsi_b.2
      omega
    rw [hspec.2] at hi
    have hstep : shiftV N hN (shiftV N hN x k) 1 = shiftV N hN x (k + 1) := shiftV_add hN x k 1
    rw [← hstep] at hi
    have hend := (inArc_flip_iff hwi0 hwiN ui (shiftV N hN x k)).mp hi
    rw [hstep] at hend
    set d := h - 1 - k
    have hd : d < h := by omega
    have hy_eq : ((shiftV N hN x (k + 1)).val + d) % N = y := by
      calc
        ((shiftV N hN x (k + 1)).val + d) % N
            = ((x.val + (k + 1)) % N + d) % N := rfl
        _ = (x.val + (k + 1) + d) % N := Nat.mod_add_mod _ _ _
        _ = ((y + (N - h)) % N + h) % N := by simp only [x]; congr 1; omega
        _ = (y + (N - h) + h) % N := Nat.mod_add_mod _ _ _
        _ = (y + N) % N := by congr 1; omega
        _ = y % N := Nat.add_mod_right y N
        _ = y := Nat.mod_eq_of_lt hy
    refine ⟨i.val, i.isLt, d, hd, ?_⟩
    have hui : u i.val = ui.val := by simp [u, i.isLt, ui]
    have hwi : w i.val = si * L := by simp [w, stepJ, i.isLt, si]
    rw [hui, hwi]
    rcases hend with hstart | hend'
    · left; rw [← hy_eq, hstart]
    · right; rw [← hy_eq, hend', Nat.mod_add_mod]
  -- Apply `PairedCover.projection` directly with `Q` and `E = 0`!
  have hmult : ∀ j < b, ∃ pj : ℕ, Q * w j = pj * N := by
    intro j _
    refine ⟨stepJ j, ?_⟩
    dsimp only [w, N]
    ring
  exact PairedCover.projection N b Q (Q * h) (projHits N Q h u w)
    (projHits_cover hN hQ hqh hcov)
    (fun r _ j _ => projHits_pair N Q h u w r j)
    (projHits_support_zero_disp hmult)

/-- Pair consecutive edges along a Hamiltonian row path into `m = ⌈Q / 2⌉` arcs
    whose endpoints cover all `Q` rows. -/
private lemma multi_width_row_pairing (widths : List (ℕ × ℕ))
    (hQ_ge3 : 3 ≤ denomLcm widths)
    (hvalid : ∀ w ∈ widths, 0 < w.2 ∧ Nat.Coprime w.1 w.2) :
    let Q := denomLcm widths
    let m := (Q + 1) / 2
    ∃ (pairRow pairStep : Fin m → ℕ),
      (∀ i, pairRow i < Q) ∧
      (∀ i, pairStep i ∈ scaledSteps widths) ∧
      (∀ r < Q, ∃ i : Fin m, r = pairRow i ∨ r = (pairRow i + pairStep i) % Q) := by
  intro Q m
  have hQ3 : 3 ≤ Q := hQ_ge3
  rcases exists_hamiltonian_row_path widths hvalid with ⟨path, hpath_lt, hpath_surj, hpath_step⟩
  have hpair_edge : ∀ i : Fin m, ∃ rs : ℕ × ℕ,
      rs.1 < Q ∧ rs.2 ∈ scaledSteps widths ∧
      (∀ r : ℕ, (r = path ⟨min (2 * i.val) (Q - 2), by omega⟩ ∨
                 r = path ⟨min (2 * i.val) (Q - 2) + 1, by omega⟩) →
        r = rs.1 ∨ r = (rs.1 + rs.2) % Q) := by
    intro i
    set a_idx := min (2 * i.val) (Q - 2)
    have ha_lt : a_idx + 1 < Q := by omega
    rcases hpath_step a_idx ha_lt with ⟨s_e, hs_e_mem, hs_e_dir⟩
    rcases hs_e_dir with hfwd | hbwd
    · refine ⟨(path ⟨a_idx, by omega⟩, s_e), hpath_lt _, hs_e_mem, ?_⟩
      intro r hr
      rcases hr with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr hfwd.symm
    · refine ⟨(path ⟨a_idx + 1, ha_lt⟩, s_e), hpath_lt _, hs_e_mem, ?_⟩
      intro r hr
      rcases hr with rfl | rfl
      · exact Or.inr hbwd.symm
      · exact Or.inl rfl
  let pairRow : Fin m → ℕ := fun i => (Classical.choose (hpair_edge i)).1
  let pairStep : Fin m → ℕ := fun i => (Classical.choose (hpair_edge i)).2
  have hpair_spec : ∀ i : Fin m,
      pairRow i < Q ∧ pairStep i ∈ scaledSteps widths ∧
      (∀ r : ℕ, (r = path ⟨min (2 * i.val) (Q - 2), by omega⟩ ∨
                 r = path ⟨min (2 * i.val) (Q - 2) + 1, by omega⟩) →
        r = pairRow i ∨ r = (pairRow i + pairStep i) % Q) :=
    fun i => Classical.choose_spec (hpair_edge i)
  refine ⟨pairRow, pairStep, fun i => (hpair_spec i).1, fun i => (hpair_spec i).2.1, ?_⟩
  intro r hr
  rcases hpath_surj r hr with ⟨idx, rfl⟩
  have hidx_lt : idx.val < Q := idx.isLt
  by_cases hlast : idx.val = Q - 1
  · refine ⟨⟨m - 1, by dsimp only [m]; omega⟩, ?_⟩
    apply (hpair_spec ⟨m - 1, by dsimp only [m]; omega⟩).2.2
    right
    congr 1
    apply Fin.ext
    dsimp only [m]
    omega
  · refine ⟨⟨idx.val / 2, by dsimp only [m]; omega⟩, ?_⟩
    apply (hpair_spec ⟨idx.val / 2, by dsimp only [m]; omega⟩).2.2
    have hmin : min (2 * (idx.val / 2)) (Q - 2) = 2 * (idx.val / 2) := by omega
    by_cases hpar : idx.val % 2 = 0
    · left
      congr 1
      apply Fin.ext
      dsimp only
      rw [hmin]
      omega
    · right
      congr 1
      apply Fin.ext
      dsimp only
      rw [hmin]
      omega

private lemma multi_width_gap_of_endpoints {Q L k b_up : ℕ}
    (hQ : 0 < Q) (hL : 0 < L) (hkpos : 0 < k)
    (u₁ : Fin b_up → Fin (Q * L)) (w₁ : Fin b_up → ℕ)
    (hall_end : ∀ {c r₀ : ℕ}, c < k → r₀ < Q →
      ∃ idx : Fin b_up,
        (u₁ idx).val = r₀ * L + polyCol L k c ∨
        ((u₁ idx).val + w₁ idx) % (Q * L) = r₀ * L + polyCol L k c) :
    ∀ x : Fin (Q * L), ∃ idx : Fin b_up, ∃ d : ℕ, 1 ≤ d ∧ d ≤ (L + k - 1) / k ∧
      ((shiftV (Q * L) (Nat.mul_pos hQ hL) x d).val = (u₁ idx).val ∨
       (shiftV (Q * L) (Nat.mul_pos hQ hL) x d).val = ((u₁ idx).val + w₁ idx) % (Q * L)) := by
  have hN : 0 < Q * L := Nat.mul_pos hQ hL
  intro x
  set r₀ := x.val / L
  set y := x.val % L
  have hy : y < L := Nat.mod_lt _ hL
  have hxy : r₀ * L + y = x.val := by
    have hdiv := Nat.div_add_mod x.val L
    dsimp only [r₀, y]; rw [Nat.mul_comm]; exact hdiv
  have hr₀ : r₀ < Q := by
    by_contra hge
    have hle : Q ≤ r₀ := by dsimp only [r₀] at hge ⊢; omega
    have hcontr : Q * L ≤ x.val := by
      calc Q * L ≤ r₀ * L := Nat.mul_le_mul_right L hle
        _ ≤ r₀ * L + y := Nat.le_add_right _ _
        _ = x.val := hxy
    exact Nat.not_le_of_lt x.isLt hcontr
  by_cases hex : ∃ c : Fin k, y < polyCol L k c.val
  · have hex' : ∃ c : ℕ, decide (c < k ∧ y < polyCol L k c) = true := by
      rcases hex with ⟨c, hc⟩; exact ⟨c.val, by simp [c.isLt, hc]⟩
    set c := Nat.find hex'
    have hc_spec : decide (c < k ∧ y < polyCol L k c) = true := Nat.find_spec hex'
    simp only [decide_eq_true_eq] at hc_spec
    have hc_pos : 0 < c := by
      by_contra h0
      have hc0 : c = 0 := by omega
      have hcol0 : polyCol L k 0 = 0 := by simp [polyCol]
      rw [hc0, hcol0] at hc_spec; omega
    have hprev_le : polyCol L k (c - 1) ≤ y := by
      by_contra hgt
      have hmin := Nat.find_min hex' (show c - 1 < c by omega)
      simp only [decide_eq_true_eq, not_and] at hmin
      exact hmin (by omega) (by omega)
    have hstep := polyCol_step (L := L) (k := k) (c := c - 1) hkpos
    have hcs : c - 1 + 1 = c := by omega
    rw [hcs] at hstep
    set d := polyCol L k c - y
    rcases hall_end hc_spec.1 hr₀ with ⟨idx, hidx⟩
    refine ⟨idx, d, by omega, le_trans (by omega) hstep.2, ?_⟩
    have hcol_lt : polyCol L k c < L := polyCol_lt hL hc_spec.1
    have hlt_N : r₀ * L + polyCol L k c < Q * L := by
      have h1 : (r₀ + 1) * L ≤ Q * L := Nat.mul_le_mul_right L hr₀
      have h2 : (r₀ + 1) * L = r₀ * L + L := by ring
      omega
    have hshift : (shiftV (Q * L) hN x d).val = r₀ * L + polyCol L k c := by
      change (x.val + d) % (Q * L) = r₀ * L + polyCol L k c
      have heq : x.val + d = r₀ * L + polyCol L k c := by omega
      rw [heq, Nat.mod_eq_of_lt hlt_N]
    rw [hshift]
    rcases hidx with h0 | h1
    · exact Or.inl h0.symm
    · exact Or.inr h1.symm
  · have hy_ge : polyCol L k (k - 1) ≤ y := by
      by_contra hgt; exact hex ⟨⟨k - 1, by omega⟩, show y < polyCol L k (k - 1) by omega⟩
    have hwrap := polyCol_wrap (L := L) (k := k) hkpos
    set d := L - y
    set r' := (r₀ + 1) % Q
    have hr' : r' < Q := Nat.mod_lt _ hQ
    rcases hall_end hkpos hr' with ⟨idx, hidx⟩
    refine ⟨idx, d, by omega, le_trans (by omega) hwrap, ?_⟩
    have hcol0 : polyCol L k 0 = 0 := by simp [polyCol]
    have hshift : (shiftV (Q * L) hN x d).val = r' * L + polyCol L k 0 := by
      change (x.val + d) % (Q * L) = r' * L + polyCol L k 0
      rw [hcol0, Nat.add_zero]
      have heq : x.val + d = (r₀ + 1) * L := by
        calc x.val + d = r₀ * L + y + (L - y) := by rw [← hxy]
          _ = r₀ * L + L := by omega
          _ = (r₀ + 1) * L := by ring
      rw [heq]
      by_cases hr1 : r₀ + 1 < Q
      · have hr'eq : r' = r₀ + 1 := Nat.mod_eq_of_lt hr1
        rw [hr'eq]
        exact Nat.mod_eq_of_lt (Nat.mul_lt_mul_of_pos_right hr1 hL)
      · have hr1Q : r₀ + 1 = Q := by omega
        have hr'eq : r' = 0 := by simp [r', hr1Q]
        rw [hr1Q, hr'eq, Nat.zero_mul, Nat.mod_self]
    rw [hshift]
    rcases hidx with h0 | h1
    · exact Or.inl h0.symm
    · exact Or.inr h1.symm

/-- Explicit `r`-round multi-width separating strategy from a row pairing of size `⌈Q / 2⌉`
    and `Q / sMin + 1` covering arcs of shortest width `sMin * L`. -/
private lemma multi_width_upper_strategy {Q L sMin sMax k r K : ℕ} {steps : List ℕ}
    (hQ : 0 < Q) (hL : 0 < L) (hsMin_pos : 0 < sMin) (hsMin_mem : sMin ∈ steps)
    (hs_all : ∀ s ∈ steps, sMin ≤ s ∧ s ≤ sMax)
    (hsMin_le_sMax : sMin ≤ sMax) (h2sMax : 2 * sMax ≤ Q)
    (hkpos : 0 < k) (hr : 2 ≤ r)
    (hM1 : 1 ≤ (L + k - 1) / k) (hM_le_L : (L + k - 1) / k ≤ L)
    (hM_pow : (L + k - 1) / k ≤ (K + 1) ^ (r - 1))
    (pairRow pairStep : Fin ((Q + 1) / 2) → ℕ)
    (hpair_row : ∀ i, pairRow i < Q)
    (hpair_step : ∀ i, pairStep i ∈ steps)
    (hrow_hit : ∀ r₀ < Q, ∃ i, r₀ = pairRow i ∨ r₀ = (pairRow i + pairStep i) % Q) :
    ∃ S : Strategy (Q * L) (MultiArcAllowed Q L steps) r
            (((Q + 1) / 2) * k + (Q / sMin + 1) + (r - 1) * K),
      Separates S := by
  set N := Q * L
  have hN : 0 < N := Nat.mul_pos hQ hL
  let m := (Q + 1) / 2
  have hm : 1 ≤ m := by dsimp only [m]; omega
  set cCov := Q / sMin + 1
  set b_up := m * k + cCov
  set u := r - 1
  have hru : u + 1 = r := by omega
  set wMin := sMin * L
  set wMax := sMax * L
  have hw0 : 0 < wMin := Nat.mul_pos hsMin_pos hL
  have hw : wMin ≤ wMax := Nat.mul_le_mul_right L hsMin_le_sMax
  have h2w : 2 * wMax ≤ N := by
    calc 2 * wMax = (2 * sMax) * L := by dsimp only [wMax]; ring
      _ ≤ Q * L := Nat.mul_le_mul_right L h2sMax
  have hwN : wMax < N := by omega
  set M := (L + k - 1) / k
  have hMwMin : M ≤ wMin := le_trans hM_le_L (Nat.le_mul_of_pos_left L hsMin_pos)
  have hwMaxM : wMax + M ≤ N := by
    calc wMax + M ≤ sMax * L + L := Nat.add_le_add (le_refl (sMax * L)) hM_le_L
      _ = (sMax + 1) * L := by ring
      _ ≤ Q * L := Nat.mul_le_mul_right L (by omega)
  let u₁ : Fin b_up → Fin N := fun idx =>
    if hlt : idx.val < m * k then
      let c := idx.val / m
      let i : Fin m := ⟨idx.val % m, Nat.mod_lt _ hm⟩
      have hc : c < k := by
        by_contra hge
        have hle : k ≤ idx.val / m := by dsimp only [c] at hge; omega
        have hcontr : m * k ≤ idx.val := by
          calc m * k ≤ m * (idx.val / m) := Nat.mul_le_mul_left m hle
            _ ≤ m * (idx.val / m) + idx.val % m := Nat.le_add_right _ _
            _ = idx.val := Nat.div_add_mod idx.val m
        exact Nat.not_le_of_lt hlt hcontr
      ⟨pairRow i * L + polyCol L k c, by
        have hcol : polyCol L k c < L := polyCol_lt hL hc
        have h1 : (pairRow i + 1) * L ≤ Q * L := Nat.mul_le_mul_right L (hpair_row i)
        have h2 : (pairRow i + 1) * L = pairRow i * L + L := by ring
        dsimp only [N]; omega⟩
    else
      ⟨((idx.val - m * k) * wMin) % N, Nat.mod_lt _ hN⟩
  let w₁ : Fin b_up → ℕ := fun idx =>
    if _hlt : idx.val < m * k then pairStep ⟨idx.val % m, Nat.mod_lt _ hm⟩ * L else wMin
  have hw₁_bounds : ∀ idx, wMin ≤ w₁ idx ∧ w₁ idx ≤ wMax := by
    intro idx; dsimp only [w₁]; split_ifs with hlt
    · have hb := hs_all _ (hpair_step ⟨idx.val % m, Nat.mod_lt _ hm⟩)
      exact ⟨Nat.mul_le_mul_right L hb.1, Nat.mul_le_mul_right L hb.2⟩
    · exact ⟨le_refl _, hw⟩
  have hvalid₁ : ∀ idx, MultiArcAllowed Q L steps (inArc N (w₁ idx) (u₁ idx)) := by
    intro idx; dsimp only [w₁]; split_ifs with hlt
    · exact ⟨pairStep ⟨idx.val % m, Nat.mod_lt _ hm⟩, hpair_step _, u₁ idx, rfl⟩
    · exact ⟨sMin, hsMin_mem, u₁ idx, rfl⟩
  have hcov₁ : ∀ x : Fin N, ∃ idx : Fin b_up, w₁ idx ≤ wMin ∧ inArc N (w₁ idx) (u₁ idx) x = true :=
    by
    intro x
    set t := x.val / wMin
    have ht_lt : t < cCov := by
      have hdiv := Nat.div_add_mod x.val wMin
      have hQdiv := Nat.div_add_mod Q sMin
      have hQmod : Q % sMin < sMin := Nat.mod_lt _ hsMin_pos
      have hN_lt : N < cCov * wMin := by
        have h1 : Q < cCov * sMin := by
          dsimp only [cCov]
          have : (Q / sMin + 1) * sMin = sMin * (Q / sMin) + sMin := by ring
          omega
        dsimp only [N, wMin]
        calc Q * L < (cCov * sMin) * L := Nat.mul_lt_mul_of_pos_right h1 hL
          _ = cCov * (sMin * L) := by ring
      by_contra hge
      have hcontr : cCov * wMin ≤ x.val := by
        calc cCov * wMin = wMin * cCov := Nat.mul_comm cCov wMin
          _ ≤ wMin * t := Nat.mul_le_mul_left wMin (by dsimp only [t] at hge ⊢; omega)
          _ ≤ wMin * t + x.val % wMin := Nat.le_add_right _ _
          _ = x.val := hdiv
      exact Nat.not_le_of_lt (Nat.lt_trans x.isLt hN_lt) hcontr
    let idx : Fin b_up :=
      ⟨m * k + t, (show ∀ a b c : ℕ, b < c → a + b < a + c by intros; omega) (m * k) t cCov ht_lt⟩
    have hnot_lt : ¬ (idx.val < m * k) := fun h => Nat.not_le_of_lt h (Nat.le_add_right (m * k) t)
    refine ⟨idx, ?_, ?_⟩
    · simp only [w₁, dite_eq_right hnot_lt]; exact le_refl _
    · simp only [w₁, u₁, dite_eq_right hnot_lt]
      have ht_sub : idx.val - m * k = t :=
        (show ∀ a b : ℕ, a + b - a = b by intros; omega) (m * k) t
      rw [ht_sub]
      have htw_le : t * wMin ≤ x.val := by
        calc t * wMin = wMin * (x.val / wMin) := Nat.mul_comm _ _
          _ ≤ wMin * (x.val / wMin) + x.val % wMin := Nat.le_add_right _ _
          _ = x.val := Nat.div_add_mod x.val wMin
      have htw_lt : t * wMin < N := Nat.lt_of_le_of_lt htw_le x.isLt
      have hdiff_lt : x.val - t * wMin < wMin := by
        have hdiv : t * wMin + x.val % wMin = x.val := by
          rw [Nat.mul_comm]; exact Nat.div_add_mod x.val wMin
        have hmod : x.val % wMin < wMin := Nat.mod_lt _ hw0
        have hsub : x.val - t * wMin = x.val % wMin :=
          (show ∀ a b c : ℕ, a + b = c → c - a = b by intros; omega) _ _ _ hdiv
        rwa [hsub]
      have hdiff_ltN : x.val - t * wMin < N :=
        lt_of_lt_of_le hdiff_lt (le_trans hw (le_of_lt hwN))
      have hmod_eq : (x.val + N - t * wMin) % N = x.val - t * wMin := by
        have heq : x.val + N - t * wMin = (x.val - t * wMin) + N :=
          (show ∀ a b c : ℕ, b ≤ a → a + c - b = (a - b) + c by intros; omega)
            x.val (t * wMin) N htw_le
        rw [heq, Nat.add_mod_right, Nat.mod_eq_of_lt hdiff_ltN]
      unfold inArc
      change decide ((x.val + N - (t * wMin % N)) % N < wMin) = true
      rw [Nat.mod_eq_of_lt htw_lt, hmod_eq]; simp [hdiff_lt]
  have hall_end : ∀ {c r₀ : ℕ}, c < k → r₀ < Q →
      ∃ idx : Fin b_up,
        (u₁ idx).val = r₀ * L + polyCol L k c ∨
        ((u₁ idx).val + w₁ idx) % N = r₀ * L + polyCol L k c := by
    intro c r₀ hc hr₀
    rcases hrow_hit r₀ hr₀ with ⟨i, hi_case⟩
    have hidx_lt : c * m + i.val < m * k := by
      have h1 : (c + 1) * m ≤ k * m := Nat.mul_le_mul_right m hc
      have h2 : (c + 1) * m = c * m + m := by ring
      have h3 : k * m = m * k := Nat.mul_comm k m
      have hi := i.isLt; omega
    let idx : Fin b_up :=
      ⟨c * m + i.val, Nat.lt_of_lt_of_le hidx_lt (Nat.le_add_right (m * k) cCov)⟩
    have hdiv_eq : (c * m + i.val) / m = c := by
      rw [Nat.mul_comm c m, Nat.mul_add_div hm,
        Nat.div_eq_of_lt i.isLt, Nat.add_zero]
    have hmod_eq : (c * m + i.val) % m = i.val := by
      have hdiv := Nat.div_add_mod (c * m + i.val) m
      rw [hdiv_eq, Nat.mul_comm m c] at hdiv
      exact (show ∀ a b d : ℕ, a + b = a + d → b = d by intros; omega) _ _ _ hdiv
    have hi_eq : (⟨(c * m + i.val) % m, Nat.mod_lt _ hm⟩ : Fin m) = i := Fin.ext hmod_eq
    have hu_eq : (u₁ idx).val = pairRow i * L + polyCol L k c := by
      dsimp only [u₁, idx]; rw [dite_eq_left hidx_lt]; dsimp only; rw [hdiv_eq, hi_eq]
    have hw_eq : w₁ idx = pairStep i * L := by
      dsimp only [w₁, idx]; rw [dite_eq_left hidx_lt, hi_eq]
    refine ⟨idx, ?_⟩
    rw [hu_eq, hw_eq]
    rcases hi_case with hstart | hend
    · left; rw [hstart]
    · right
      set col := polyCol L k c
      have hcol_lt : col < L := polyCol_lt hL hc
      have hdivQ := Nat.div_add_mod (pairRow i + pairStep i) Q
      have heq : pairRow i * L + col + pairStep i * L =
          (((pairRow i + pairStep i) % Q) * L + col) + ((pairRow i + pairStep i) / Q) * N := by
        dsimp only [N]
        calc pairRow i * L + col + pairStep i * L
            = (pairRow i + pairStep i) * L + col := by ring
          _ = (Q * ((pairRow i + pairStep i) / Q) + (pairRow i + pairStep i) % Q) * L + col := by
                rw [hdivQ]
          _ = (((pairRow i + pairStep i) % Q) * L + col) +
                ((pairRow i + pairStep i) / Q) * (Q * L) := by ring
      have hlt_N : r₀ * L + col < N := by
        have h1 : (r₀ + 1) * L ≤ Q * L := Nat.mul_le_mul_right L hr₀
        have h2 : (r₀ + 1) * L = r₀ * L + L := by ring
        dsimp only [N]; omega
      rw [heq, Nat.add_mul_mod_self_right, ← hend, Nat.mod_eq_of_lt hlt_N]
  have hgap₁ := multi_width_gap_of_endpoints hQ hL hkpos u₁ w₁ hall_end
  have hcut : HasCutTests N wMin wMax (MultiArcAllowed Q L steps) := fun c =>
    ⟨inArc N wMin c, ⟨sMin, hsMin_mem, c, rfl⟩, c, wMin, le_refl _, hw, rfl, Or.inl rfl⟩
  have hS_up_ex := exists_multiRound_of_cover_and_gap
    (N := N) (wMin := wMin) (wMax := wMax) (covMax := wMin)
    (b := b_up) (u := u) (k := K) (G := M) (Allowed := MultiArcAllowed Q L steps)
    hw0 hw hwN (Nat.sub_le wMin 1) (by omega) hM1 hMwMin hwMaxM hM_pow
    hcut u₁ w₁ hw₁_bounds hvalid₁ hcov₁ hgap₁
  rwa [hru] at hS_up_ex

private lemma list_exists_min_nat : ∀ l : List ℕ, l ≠ [] → ∃ a ∈ l, ∀ x ∈ l, a ≤ x
  | [], h => False.elim (h rfl)
  | [a], _ => ⟨a, List.mem_cons_self, fun x hx => by
      rcases List.mem_cons.mp hx with rfl | h'
      · exact le_refl _
      · exact nomatch h'⟩
  | a :: b :: t, _ => by
      rcases list_exists_min_nat (b :: t) (List.cons_ne_nil b t) with ⟨c, hc_mem, hc_min⟩
      rcases le_total a c with hac | hca
      · refine ⟨a, List.mem_cons_self, fun x hx => ?_⟩
        rcases List.mem_cons.mp hx with rfl | hx'
        · exact le_refl _
        · exact le_trans hac (hc_min x hx')
      · refine ⟨c, List.mem_cons_of_mem a hc_mem, fun x hx => ?_⟩
        rcases List.mem_cons.mp hx with rfl | hx'
        · exact hca
        · exact hc_min x hx'

private lemma multi_width_asymptotic_ub {Q L sMin sMax r : ℕ} {steps : List ℕ}
    (hQ : 0 < Q) (hL : 0 < L) (hr : 2 ≤ r) (hsMin_pos : 0 < sMin) (hsMin_mem : sMin ∈ steps)
    (hs_all : ∀ s ∈ steps, sMin ≤ s ∧ s ≤ sMax)
    (hsMin_le_sMax : sMin ≤ sMax) (h2sMax : 2 * sMax ≤ Q)
    (pairRow pairStep : Fin ((Q + 1) / 2) → ℕ)
    (hpair_row : ∀ i, pairRow i < Q) (hpair_step : ∀ i, pairStep i ∈ steps)
    (hrow_hit : ∀ r₀ < Q, ∃ i, r₀ = pairRow i ∨ r₀ = (pairRow i + pairStep i) % Q)
    {X : ℝ} (hX_nn : 0 ≤ X) (hX_pow : X ^ r = (((Q + 1) / 2 : ℕ) : ℝ) * (L : ℝ))
    (hX_ge_1 : (1 : ℝ) ≤ X) (hX_ge_2m : 2 * (((Q + 1) / 2 : ℕ) : ℝ) ≤ X) :
    (∃ S_opt : Strategy (Q * L) (MultiArcAllowed Q L steps) r (multiPolyCost r Q L steps),
      Separates S_opt) ∧
    (multiPolyCost r Q L steps : ℝ) ≤
      (r : ℝ) * X + ((((Q + 1) / 2 : ℕ) : ℝ) + ((Q / sMin + 1 : ℕ) : ℝ) + (r : ℝ)) := by
  let m := (Q + 1) / 2
  set cCov := Q / sMin + 1
  set u := r - 1
  have hu : 1 ≤ u := by omega
  have hru : u + 1 = r := by omega
  have hmpos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (show 0 < m by dsimp only [m]; omega)
  set k : ℕ := Nat.ceil (X / (m : ℝ))
  have hk_ge_real : X / (m : ℝ) ≤ (k : ℝ) := Nat.le_ceil _
  have hk_lt_real : (k : ℝ) < X / (m : ℝ) + 1 :=
    Nat.ceil_lt_add_one (div_nonneg hX_nn (le_of_lt hmpos))
  have hmk_ge : X ≤ (m : ℝ) * (k : ℝ) := by
    have hmul := mul_le_mul_of_nonneg_left hk_ge_real (le_of_lt hmpos)
    have heq : (m : ℝ) * (X / (m : ℝ)) = X := by field_simp [ne_of_gt hmpos]
    rwa [heq] at hmul
  have hmk_lt : (m : ℝ) * (k : ℝ) < X + (m : ℝ) := by
    have hmul := mul_lt_mul_of_pos_left hk_lt_real hmpos
    have hEq : (m : ℝ) * (X / (m : ℝ) + 1) = X + (m : ℝ) := by field_simp [ne_of_gt hmpos]
    rwa [hEq] at hmul
  have hkpos : 0 < k := by
    have h1 : (1 : ℝ) ≤ (k : ℝ) :=
      le_of_mul_le_mul_left (by linarith only [hX_ge_2m, hmk_ge, hmpos]) hmpos
    exact_mod_cast h1
  set M := (L + k - 1) / k
  have hM1 : 1 ≤ M := by
    apply Nat.pos_of_ne_zero
    intro hM0
    have hdiv := Nat.div_add_mod (L + k - 1) k
    have hmod : (L + k - 1) % k < k := Nat.mod_lt _ hkpos
    dsimp only [M] at hM0
    rw [hM0, Nat.mul_zero, Nat.zero_add] at hdiv
    rw [hdiv] at hmod; omega
  have hM_le_real : (M : ℝ) ≤ X ^ u + 1 := by
    have hdiv := Nat.div_add_mod (L + k - 1) k
    have hM_mul : (k : ℝ) * (M : ℝ) ≤ (L : ℝ) + (k : ℝ) := by
      have hle1 : k * M ≤ L + k - 1 := by
        calc k * M ≤ k * M + (L + k - 1) % k := Nat.le_add_right _ _
          _ = L + k - 1 := hdiv
      exact_mod_cast le_trans hle1 (Nat.sub_le (L + k) 1)
    have hkposR : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hkpos
    have hL_le : (L : ℝ) ≤ (k : ℝ) * X ^ u := by
      have hmL : (m : ℝ) * (L : ℝ) = X * X ^ u := by rw [← hX_pow, ← hru, pow_succ']
      have hle_m : (m : ℝ) * (L : ℝ) ≤ (m : ℝ) * ((k : ℝ) * X ^ u) := by
        calc (m : ℝ) * (L : ℝ) = X * X ^ u := hmL
          _ ≤ ((m : ℝ) * (k : ℝ)) * X ^ u := mul_le_mul_of_nonneg_right hmk_ge (pow_nonneg hX_nn u)
          _ = (m : ℝ) * ((k : ℝ) * X ^ u) := by ring
      exact le_of_mul_le_mul_left hle_m hmpos
    exact le_of_mul_le_mul_left (by rw [mul_add, mul_one]; linarith only [hM_mul, hL_le]) hkposR
  have hM_le_L : M ≤ L := by
    have hM_R : (M : ℝ) ≤ (L : ℝ) := by
      have hX_pow_u : (m : ℝ) * (L : ℝ) = X * X ^ u := by rw [← hX_pow, ← hru, pow_succ']
      have hX_u_ge1 : (1 : ℝ) ≤ X ^ u := by
        simpa using pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1) hX_ge_1 u
      have h1 : (M : ℝ) ≤ 2 * X ^ u := by linarith only [hM_le_real, hX_u_ge1]
      have h2 : (m : ℝ) * (2 * X ^ u) ≤ X * X ^ u := by
        rw [show (m : ℝ) * (2 * X ^ u) = (2 * (m : ℝ)) * X ^ u by ring]
        exact mul_le_mul_of_nonneg_right hX_ge_2m (pow_nonneg hX_nn u)
      have h3 : (m : ℝ) * (M : ℝ) ≤ (m : ℝ) * (L : ℝ) := by
        calc (m : ℝ) * (M : ℝ) ≤ (m : ℝ) * (2 * X ^ u) :=
              mul_le_mul_of_nonneg_left h1 (le_of_lt hmpos)
          _ ≤ X * X ^ u := h2
          _ = (m : ℝ) * (L : ℝ) := hX_pow_u.symm
      exact le_of_mul_le_mul_left h3 hmpos
    exact_mod_cast hM_R
  set K : ℕ := Nat.ceil (X + 1) - 1
  have hceil_pos : 1 ≤ Nat.ceil (X + 1) := by
    have h1 := Nat.le_ceil (X + 1)
    exact_mod_cast (show (1 : ℝ) ≤ (Nat.ceil (X + 1) : ℝ) by linarith only [h1, hX_ge_1])
  have hK1_eq : K + 1 = Nat.ceil (X + 1) := by dsimp only [K]; omega
  have hK1_ge : X + 1 ≤ ((K + 1 : ℕ) : ℝ) := by rw [hK1_eq]; exact Nat.le_ceil _
  have hK_lt : (K : ℝ) < X + 1 := by
    have hceil_lt : (Nat.ceil (X + 1) : ℝ) < (X + 1) + 1 :=
      Nat.ceil_lt_add_one (by linarith only [hX_nn])
    have : ((K : ℕ) : ℝ) + 1 = (Nat.ceil (X + 1) : ℝ) := by exact_mod_cast hK1_eq
    linarith only [hceil_lt, this]
  have hMK : M ≤ (K + 1) ^ u := by
    have hR : (M : ℝ) ≤ ((K + 1 : ℕ) : ℝ) ^ u := by
      calc (M : ℝ) ≤ X ^ u + 1 := hM_le_real
        _ ≤ (X + 1) ^ u := pow_add_one_le_add_one_pow hX_nn hu
        _ ≤ ((K + 1 : ℕ) : ℝ) ^ u := pow_le_pow_left₀ (by linarith only [hX_nn]) hK1_ge u
    exact_mod_cast hR
  rcases multi_width_upper_strategy hQ hL hsMin_pos hsMin_mem hs_all hsMin_le_sMax h2sMax
      hkpos hr hM1 hM_le_L hMK pairRow pairStep hpair_row hpair_step hrow_hit with
    ⟨S_up, hS_up⟩
  refine ⟨multiPolyCost_spec_of_exists ⟨m * k + cCov + u * K, S_up, hS_up⟩, ?_⟩
  have hR : (multiPolyCost r Q L steps : ℝ) ≤ (m : ℝ) * (k : ℝ) + (cCov : ℝ) + (u : ℝ) * (K : ℝ) :=
    by exact_mod_cast multiPolyCost_le S_up hS_up
  have huR : (u : ℝ) + 1 = (r : ℝ) := by exact_mod_cast hru
  have huK : (u : ℝ) * (K : ℝ) ≤ (u : ℝ) * (X + 1) :=
    mul_le_mul_of_nonneg_left (le_of_lt hK_lt) (Nat.cast_nonneg u)
  have hsum : X + (m : ℝ) + (cCov : ℝ) + (u : ℝ) * (X + 1) =
      ((u : ℝ) + 1) * X + ((m : ℝ) + (cCov : ℝ) + (u : ℝ)) := by ring
  rw [huR] at hsum
  linarith only [hR, hmk_lt, huK, hsum, huR]

private lemma multi_width_asymptotic_lb {Q L sMin sMax r : ℕ} {steps : List ℕ}
    (hQ : 0 < Q) (hL : 0 < L) (hr : 2 ≤ r) (hsMin_pos : 0 < sMin)
    (hsMin_le_sMax : sMin ≤ sMax) (h2sMax : 2 * sMax ≤ Q)
    (hs_all : ∀ s ∈ steps, sMin ≤ s ∧ s ≤ sMax)
    (hcost_spec : ∃ S_opt : Strategy (Q * L) (MultiArcAllowed Q L steps) r
      (multiPolyCost r Q L steps), Separates S_opt)
    {A X : ℝ} (hAN_eq : A * ((Q * L : ℕ) : ℝ) = ((((Q + 1) / 2 * L : ℕ) : ℝ)))
    (hAN_nn : 0 ≤ A * ((Q * L : ℕ) : ℝ)) (hX_def : X = (A * ((Q * L : ℕ) : ℝ)) ^ (1 / (r : ℝ)))
    (hX_nn : 0 ≤ X) (hX_pow : X ^ r = (((Q + 1) / 2 : ℕ) : ℝ) * (L : ℝ))
    (hX_ge_big : 2 * (((Q + 1) / 2 : ℕ) : ℝ) + 3 * ((Q / sMin + 1 : ℕ) : ℝ) + 3 * (r : ℝ) + 3 ≤ X)
    (hX_ge_lb : (((Q + 1) / 2 : ℕ) : ℝ) * (2 * (r : ℝ)) ^ (r - 1) ≤ X)
    (hcost_ub : (multiPolyCost r Q L steps : ℝ) ≤
      (r : ℝ) * X + ((((Q + 1) / 2 : ℕ) : ℝ) + ((Q / sMin + 1 : ℕ) : ℝ) + (r : ℝ))) :
    (r : ℝ) * X - ((r - 1 : ℕ) : ℝ) ≤ (multiPolyCost r Q L steps : ℝ) := by
  set m := (Q + 1) / 2
  set cCov := Q / sMin + 1
  set u := r - 1
  have hu : 1 ≤ u := by omega
  have hru : u + 1 = r := by omega
  have hmpos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (show 0 < m by dsimp only [m]; omega)
  set N := Q * L
  rcases hcost_spec with ⟨S_opt, hS_opt⟩
  rcases multi_width_lb hQ hL hsMin_pos hsMin_le_sMax h2sMax hs_all S_opt hS_opt with
    ⟨b, s, _, hbs, hlb⟩
  have hcap_le_L : capF u s ≤ L := by
    have hcap_pow : (u : ℝ) ^ u * (capF u s : ℝ) ≤ ((u + s : ℕ) : ℝ) ^ u := by
      exact_mod_cast capF_pow_le hu s
    have hus_le : ((u + s : ℕ) : ℝ) ≤ (2 * (r : ℝ)) * X := by
      have hs_le : (s : ℝ) ≤ (multiPolyCost r Q L steps : ℝ) := by
        exact_mod_cast (show s ≤ multiPolyCost r Q L steps by omega)
      have huR : (u : ℝ) ≤ (r : ℝ) := by exact_mod_cast (show u ≤ r by omega)
      have hr1 : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast (show 1 ≤ r by omega)
      have hX_le_rX : X ≤ (r : ℝ) * X := by
        calc X = 1 * X := (one_mul X).symm
          _ ≤ (r : ℝ) * X := mul_le_mul_of_nonneg_right hr1 hX_nn
      have h2rX : (2 * (r : ℝ)) * X = (r : ℝ) * X + (r : ℝ) * X := by ring
      have hm_nn : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
      have hc_nn : (0 : ℝ) ≤ (cCov : ℝ) := Nat.cast_nonneg cCov
      have hr_nn : (0 : ℝ) ≤ (r : ℝ) := Nat.cast_nonneg r
      push_cast
      linarith only [hs_le, hcost_ub, huR, hX_ge_big, hm_nn, hc_nn, hr_nn, hX_le_rX, h2rX]
    have hpow1 : ((u + s : ℕ) : ℝ) ^ u ≤ ((2 * (r : ℝ)) * X) ^ u :=
      pow_le_pow_left₀ (Nat.cast_nonneg _) hus_le u
    have h2r_le : ((2 * (r : ℝ)) * X) ^ u ≤ (L : ℝ) := by
      rw [mul_pow]
      have hX_pow_u : (m : ℝ) * (L : ℝ) = X * X ^ u := by rw [← hX_pow, ← hru, pow_succ']
      have hmul := mul_le_mul_of_nonneg_right hX_ge_lb (pow_nonneg hX_nn u)
      have hle_m : (m : ℝ) * ((2 * (r : ℝ)) ^ u * X ^ u) ≤ (m : ℝ) * (L : ℝ) := by
        rw [← mul_assoc]; exact hmul.trans_eq hX_pow_u.symm
      exact le_of_mul_le_mul_left hle_m hmpos
    have hu_pow_ge1 : (1 : ℝ) ≤ (u : ℝ) ^ u := by
      have h1 : (1 : ℝ) ≤ (u : ℝ) := by exact_mod_cast hu
      simpa using pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1) h1 u
    have hcap_R : (capF u s : ℝ) ≤ (L : ℝ) := by
      calc (capF u s : ℝ) = 1 * (capF u s : ℝ) := (one_mul _).symm
        _ ≤ (u : ℝ) ^ u * (capF u s : ℝ) :=
          mul_le_mul_of_nonneg_right hu_pow_ge1 (Nat.cast_nonneg _)
        _ ≤ ((u + s : ℕ) : ℝ) ^ u := hcap_pow
        _ ≤ ((2 * (r : ℝ)) * X) ^ u := hpow1
        _ ≤ (L : ℝ) := h2r_le
    exact_mod_cast hcap_R
  have hcap_sMin : capF u s ≤ sMin * L := le_trans hcap_le_L (Nat.le_mul_of_pos_left L hsMin_pos)
  have hcap_Qmax : capF u s ≤ (Q - sMax) * L :=
    le_trans hcap_le_L (Nat.le_mul_of_pos_left L (by omega))
  have hproj := hlb hcap_sMin hcap_Qmax (Nat.mul_le_mul_left Q hcap_le_L)
  have hAN_le : A * (N : ℝ) ≤ (b : ℝ) * (capF u s : ℝ) := by
    have hR : (N : ℝ) * (m : ℝ) ≤ (b : ℝ) * ((Q : ℝ) * (capF u s : ℝ)) := by exact_mod_cast hproj
    have hQpos : (0 : ℝ) < (Q : ℝ) := by exact_mod_cast hQ
    have hQAN : (Q : ℝ) * (A * (N : ℝ)) = (N : ℝ) * (m : ℝ) := by
      rw [hAN_eq]; dsimp only [N]; push_cast; ring
    have hle_Q : (Q : ℝ) * (A * (N : ℝ)) ≤ (Q : ℝ) * ((b : ℝ) * (capF u s : ℝ)) := by
      rw [hQAN]; linarith only [hR, show (b : ℝ) * ((Q : ℝ) * (capF u s : ℝ)) =
        (Q : ℝ) * ((b : ℝ) * (capF u s : ℝ)) by ring]
    exact le_of_mul_le_mul_left hle_Q hQpos
  have hcost_lb := r_round_am_gm_real hr hAN_nn hAN_le
  have hbs_R : (b + s : ℝ) = (multiPolyCost r Q L steps : ℝ) := by exact_mod_cast hbs
  rw [hbs_R, ← hX_def] at hcost_lb
  exact hcost_lb

/-- Main theorem of the "Several allowed arc lengths" section:
    for any nonempty list of reduced rational widths `p_j / q_j ∈ (0, 1/2)` with `Q = lcm q_j`,
    `m = ⌈Q / 2⌉`, `A = m / Q`, and fixed `r ≥ 2`,
    `multiPolyCost r Q L (scaledSteps widths) = r * (A * (Q * L))^(1/r) + O_{Q, r}(1)`. -/
theorem multi_width_asymptotic {r : ℕ} (hr : 2 ≤ r) (widths : List (ℕ × ℕ))
    (hne : widths ≠ [])
    (hvalid : ∀ w ∈ widths, 0 < w.1 ∧ 2 * w.1 < w.2 ∧ Nat.Coprime w.1 w.2) :
    let Q := denomLcm widths
    let m := (Q + 1) / 2
    let A : ℝ := (m : ℝ) / (Q : ℝ)
    ∃ C : ℝ, ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L →
      |(multiPolyCost r Q L (scaledSteps widths) : ℝ) -
        (r : ℝ) * (A * ((Q * L : ℕ) : ℝ)) ^ (1 / (r : ℝ))| ≤ C := by
  intro Q m A
  have hQ : 0 < Q := denomLcm_pos widths (fun w hw => by have := hvalid w hw; omega)
  have hsteps_ne : scaledSteps widths ≠ [] := fun h0 => hne (List.map_eq_nil_iff.mp h0)
  rcases list_exists_min_nat (scaledSteps widths) hsteps_ne with ⟨sMin, hsMin_mem, hsMin_le⟩
  have hsteps_bounds : ∀ s ∈ scaledSteps widths, 0 < s ∧ 2 * s < Q := by
    intro s hs
    rcases List.mem_map.mp hs with ⟨w, hw_mem, rfl⟩
    have hv := hvalid w hw_mem
    have hmul : w.2 * (Q / w.2) = Q := Nat.mul_div_cancel' (dvd_denomLcm widths w hw_mem)
    have hqdiv_pos : 0 < Q / w.2 :=
      Nat.pos_of_ne_zero (fun h0 => by rw [h0, Nat.mul_zero] at hmul; omega)
    refine ⟨Nat.mul_pos hv.1 hqdiv_pos, ?_⟩
    calc 2 * (w.1 * (Q / w.2)) = (2 * w.1) * (Q / w.2) := by ring
      _ < w.2 * (Q / w.2) := Nat.mul_lt_mul_of_pos_right hv.2.1 hqdiv_pos
      _ = Q := hmul
  have hsMin_pos : 0 < sMin := (hsteps_bounds sMin hsMin_mem).1
  have hQ_ge3 : 3 ≤ Q := by have := hsteps_bounds sMin hsMin_mem; omega
  set sMax := Q / 2
  have hs_all : ∀ s ∈ scaledSteps widths, sMin ≤ s ∧ s ≤ sMax := fun s hs =>
    ⟨hsMin_le s hs, by have := hsteps_bounds s hs; dsimp only [sMax]; omega⟩
  have hsMin_le_sMax : sMin ≤ sMax := (hs_all sMin hsMin_mem).2
  have h2sMax : 2 * sMax ≤ Q := by dsimp only [sMax]; omega
  rcases multi_width_row_pairing widths hQ_ge3
      (fun w hw => ⟨by have := hvalid w hw; omega, (hvalid w hw).2.2⟩) with
    ⟨pairRow, pairStep, hpair_row, hpair_step, hrow_hit⟩
  set u := r - 1
  have hm : 1 ≤ m := by dsimp only [m]; omega
  set cCov : ℕ := Q / sMin + 1
  set C_const : ℝ := (m : ℝ) + (cCov : ℝ) + (r : ℝ) + 1
  set X₀ : ℕ := max (max (2 * m + 3 * cCov + 3 * r + 3) (m * (2 * r) ^ u + 1)) (2 * m * Q)
  refine ⟨C_const, X₀ ^ r + 1, ?_⟩
  intro L hL0
  have hL : 0 < L := le_trans (Nat.add_le_add (Nat.zero_le (X₀ ^ r)) (le_refl 1)) hL0
  set N := Q * L
  have hAN_eq : A * (N : ℝ) = ((m * L : ℕ) : ℝ) := by
    dsimp only [A, N]
    have hQ0 : (Q : ℝ) ≠ 0 := by exact_mod_cast (show Q ≠ 0 by omega)
    push_cast; field_simp [hQ0]
  set X : ℝ := (A * (N : ℝ)) ^ (1 / (r : ℝ))
  have hAN_nn : 0 ≤ A * (N : ℝ) := by rw [hAN_eq]; exact Nat.cast_nonneg _
  have hX_nn : 0 ≤ X := Real.rpow_nonneg hAN_nn _
  have hrpos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (show 0 < r by omega)
  have hX_pow : X ^ r = (m : ℝ) * (L : ℝ) := by
    dsimp only [X]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hAN_nn, one_div_mul_cancel (ne_of_gt hrpos),
        Real.rpow_one, hAN_eq]
    push_cast; ring
  have hX_ge : (X₀ : ℝ) ≤ X := by
    apply le_of_pow_le_pow_left₀ (by omega : r ≠ 0) hX_nn
    rw [hX_pow]
    have hL_ge : ((X₀ ^ r : ℕ) : ℝ) ≤ (L : ℝ) := by
      exact_mod_cast (le_trans (Nat.le_add_right (X₀ ^ r) 1) hL0)
    have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    push_cast at hL_ge
    calc (X₀ : ℝ) ^ r ≤ (L : ℝ) := hL_ge
      _ = 1 * (L : ℝ) := (one_mul _).symm
      _ ≤ (m : ℝ) * (L : ℝ) := mul_le_mul_of_nonneg_right hm1 (Nat.cast_nonneg L)
  have hX_ge_big : (2 * (m : ℝ) + 3 * (cCov : ℝ) + 3 * (r : ℝ) + 3) ≤ X := by
    have h1 : 2 * m + 3 * cCov + 3 * r + 3 ≤ X₀ := le_trans (le_max_left _ _) (le_max_left _ _)
    have h1R : ((2 * m + 3 * cCov + 3 * r + 3 : ℕ) : ℝ) ≤ (X₀ : ℝ) := by exact_mod_cast h1
    push_cast at h1R; exact le_trans h1R hX_ge
  have hX_ge_1 : (1 : ℝ) ≤ X := by
    have hm_nn : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
    have hc_nn : (0 : ℝ) ≤ (cCov : ℝ) := Nat.cast_nonneg cCov
    have hr_nn : (0 : ℝ) ≤ (r : ℝ) := Nat.cast_nonneg r
    linarith only [hX_ge_big, hm_nn, hc_nn, hr_nn]
  have hX_ge_2m : 2 * (m : ℝ) ≤ X := by
    have hc_nn : (0 : ℝ) ≤ (cCov : ℝ) := Nat.cast_nonneg cCov
    have hr_nn : (0 : ℝ) ≤ (r : ℝ) := Nat.cast_nonneg r
    linarith only [hX_ge_big, hc_nn, hr_nn]
  have hX_ge_lb : ((m : ℝ) * (2 * (r : ℝ)) ^ u) ≤ X := by
    have h1 : m * (2 * r) ^ u ≤ X₀ := by
      have h_a := le_max_right (2 * m + 3 * cCov + 3 * r + 3) (m * (2 * r) ^ u + 1)
      have h_b :=
        le_max_left (max (2 * m + 3 * cCov + 3 * r + 3) (m * (2 * r) ^ u + 1)) (2 * m * Q)
      exact le_trans (Nat.le_add_right _ 1) (le_trans h_a h_b)
    have h1R : ((m * (2 * r) ^ u : ℕ) : ℝ) ≤ (X₀ : ℝ) := by exact_mod_cast h1
    push_cast at h1R; exact le_trans h1R hX_ge
  rcases multi_width_asymptotic_ub hQ hL hr hsMin_pos hsMin_mem hs_all hsMin_le_sMax h2sMax
      pairRow pairStep hpair_row hpair_step hrow_hit hX_nn hX_pow hX_ge_1 hX_ge_2m with
    ⟨hcost_spec, hcost_ub⟩
  have hcost_lb := multi_width_asymptotic_lb hQ hL hr hsMin_pos hsMin_le_sMax h2sMax hs_all
    hcost_spec hAN_eq hAN_nn rfl hX_nn hX_pow hX_ge_big hX_ge_lb hcost_ub
  have huR_le : ((r - 1 : ℕ) : ℝ) ≤ C_const := by
    dsimp only [C_const]
    have hr1 : ((r - 1 : ℕ) : ℝ) ≤ (r : ℝ) := by exact_mod_cast (show r - 1 ≤ r by omega)
    have hm0 : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
    have hc0 : (0 : ℝ) ≤ (cCov : ℝ) := Nat.cast_nonneg cCov
    linarith only [hr1, hm0, hc0]
  change |(multiPolyCost r Q L (scaledSteps widths) : ℝ) - (r : ℝ) * X| ≤ C_const
  rw [abs_le]
  constructor
  · linarith only [hcost_lb, huR_le]
  · dsimp only [C_const]; linarith only [hcost_ub]

/-- Concrete corollary from the manuscript: allowing both thirds (`1/3`) and fifths (`1/5`)
    gives `Q = 15` and leading constant `A = 8 / 15` (strictly smaller than `3 / 5` and `2 / 3`). -/
theorem thirds_and_fifths_asymptotic {r : ℕ} (hr : 2 ≤ r) :
    ∃ C : ℝ, ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L →
      |(multiPolyCost r 15 L [5, 3] : ℝ) -
        (r : ℝ) * (((8 : ℝ) / 15) * ((15 * L : ℕ) : ℝ)) ^ (1 / (r : ℝ))| ≤ C := by
  have h := multi_width_asymptotic hr [(1, 3), (1, 5)] (by decide) (by
    intro w hw
    rcases List.mem_cons.mp hw with rfl | hw'
    · exact ⟨by omega, by omega, by decide⟩
    · rcases List.mem_cons.mp hw' with rfl | hw''
      · exact ⟨by omega, by omega, by decide⟩
      · exact nomatch hw'')
  have hQ : denomLcm [(1, 3), (1, 5)] = 15 := by decide
  have hS : scaledSteps [(1, 3), (1, 5)] = [5, 3] := by decide
  have hm : (15 + 1) / 2 = 8 := rfl
  dsimp only at h
  rw [hQ, hS, hm] at h
  simpa using h

end CircleMultiWidth


end

end Papers.circle_search
