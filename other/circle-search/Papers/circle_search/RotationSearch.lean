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

public import Papers.circle_search.RotationSearch1

/-!
# RotationSearch

Part of the Lean 4 formalization of `other/circle-search` (Hexagon `2612.05288v1`).
-/

namespace Papers.circle_search

@[expose] public section

open Finset
open CircleSearch
open CircleMultiRound

namespace RotationSearch

/-! ## Equivalence Between `RotStrategy` and Rank-Space `Strategy` -/

/-- Allowed rank-space cyclic-arc tests for the rotation word problem `(N, α)`. -/
def RotRankAllowed (N : ℕ) (α : ℝ) (f : Fin N → Bool) : Prop :=
  ∃ i : Fin (N - 1), f = inArc N (rotTestWidth N α i) (phaseRankFin N α ⟨i.val + 1, by omega⟩)

lemma rotRankAllowed_bounded {N : ℕ} {α : ℝ} (hirr : Irrational α)
    (hα0 : 0 < α) (hα1 : α < 1 / 2) :
    BoundedArcFamily N (Nat.floor ((N : ℝ) * α)) (Nat.floor ((N : ℝ) * α) + 1)
      (RotRankAllowed N α) := by
  intro f ⟨i, hf⟩
  have hb := rotTestWidth_bounds hirr hα0 hα1 i
  exact ⟨phaseRankFin N α ⟨i.val + 1, by omega⟩, rotTestWidth N α i, hb.1, hb.2, hf⟩

/-- Every rank `c : Fin N` is either a start (for `c ≠ 0`) or an end (`c = 0`, via test `i = 0`)
    of an allowed rotation-word test. -/
lemma rotRankAllowed_hasCutTests {N : ℕ} (hN2 : 2 ≤ N) {α : ℝ} (hirr : Irrational α)
    (hα0 : 0 < α) (hα1 : α < 1 / 2) :
    HasCutTests N (Nat.floor ((N : ℝ) * α)) (Nat.floor ((N : ℝ) * α) + 1)
      (RotRankAllowed N α) := by
  intro c
  by_cases hc0 : c.val = 0
  · -- Rank `0` is the END of test `i = 0`, since `phaseRank N α 0 = 0`.
    let i0 : Fin (N - 1) := ⟨0, by omega⟩
    let u0 : Fin N := phaseRankFin N α ⟨1, by omega⟩
    let w0 : ℕ := rotTestWidth N α i0
    have hb := rotTestWidth_bounds hirr hα0 hα1 i0
    refine ⟨inArc N w0 u0, ⟨i0, rfl⟩, u0, w0, hb.1, hb.2, rfl, Or.inr ?_⟩
    have hv0 : phaseRank N α ⟨0, by omega⟩ = 0 := phaseRank_zero (by omega) α
    have hu0_lt : u0.val < N := u0.isLt
    change (u0.val + (phaseRank N α ⟨0, by omega⟩ + N - u0.val) % N) % N = c.val
    rw [hv0, Nat.zero_add, Nat.add_mod_mod]
    have heq : u0.val + (N - u0.val) = N := by omega
    rw [heq, Nat.mod_self, hc0]
  · -- Non-zero rank `c` is the START of the test with `i + 1 = rankToIdx c`.
    set j := rankToIdx N α hirr c
    have hj_ne0 : j.val ≠ 0 := by
      intro hj0
      have : phaseRankFin N α j = phaseRankFin N α ⟨0, by omega⟩ := by
        congr 1; exact Fin.ext hj0
      rw [phaseRankFin_rankToIdx] at this
      have := congrArg Fin.val this
      have hz := phaseRank_zero (by omega : 0 < N) α
      dsimp only [phaseRankFin] at this
      omega
    let i : Fin (N - 1) := ⟨j.val - 1, by have := j.isLt; omega⟩
    have hj_eq : (⟨i.val + 1, by omega⟩ : Fin N) = j := Fin.ext (by dsimp only [i]; omega)
    have hu_eq : phaseRankFin N α ⟨i.val + 1, by omega⟩ = c := by
      rw [hj_eq, phaseRankFin_rankToIdx]
    have hb := rotTestWidth_bounds hirr hα0 hα1 i
    refine ⟨inArc N (rotTestWidth N α i) (phaseRankFin N α ⟨i.val + 1, by omega⟩),
      ⟨i, rfl⟩, phaseRankFin N α ⟨i.val + 1, by omega⟩, rotTestWidth N α i,
      hb.1, hb.2, rfl, Or.inl hu_eq⟩

/-- Convert any `RotStrategy` to a rank-space `Strategy`. -/
noncomputable def rotStrategyToRank {N : ℕ} (α : ℝ) :
    ∀ {r s : ℕ}, RotStrategy N r s → Strategy N (RotRankAllowed N α) r s
  | _, _, .done r s => Strategy.done r s
  | _, _, .ask k hk sites next =>
      Strategy.ask k hk
        (fun j => inArc N (rotTestWidth N α (sites j))
          (phaseRankFin N α ⟨(sites j).val + 1, by omega⟩))
        (fun j => ⟨sites j, rfl⟩)
        (fun pat => rotStrategyToRank α (next pat))

lemma rotStrategyToRank_separates {N : ℕ} {α : ℝ} (hirr : Irrational α)
    (hα0 : 0 < α) (hα1 : α < 1 / 2) :
    ∀ {r s : ℕ} (S : RotStrategy N r s), RotSeparates N α S →
      Separates (rotStrategyToRank α S) := by
  have hdist : ∀ {r s : ℕ} (S : RotStrategy N r s) (r₁ r₂ : Fin N),
      rotDistinguishes α S
        (phasePt α (rankToIdx N α hirr r₁).val)
        (phasePt α (rankToIdx N α hirr r₂).val) →
      distinguishes (rotStrategyToRank α S) r₁ r₂ := by
    intro r s S
    induction S with
    | done _ _ => intro _ _ h; simp [rotDistinguishes] at h
    | ask k hk sites next ih =>
      intro r₁ r₂ hd
      rcases hd with ⟨j, hj⟩ | ⟨hsame, hnext⟩
      · left
        refine ⟨j, ?_⟩
        simpa [rotBit_eq_inArc_rank hirr hα0 hα1] using hj
      · right
        have hsame' : ∀ j, inArc N (rotTestWidth N α (sites j))
            (phaseRankFin N α ⟨(sites j).val + 1, by omega⟩) r₁ =
            inArc N (rotTestWidth N α (sites j))
            (phaseRankFin N α ⟨(sites j).val + 1, by omega⟩) r₂ := by
          intro j
          simpa [rotBit_eq_inArc_rank hirr hα0 hα1] using hsame j
        refine ⟨hsame', ?_⟩
        have hpat : (fun j => inArc N (rotTestWidth N α (sites j))
            (phaseRankFin N α ⟨(sites j).val + 1, by omega⟩) r₁) =
            (fun j => rotBit α (phasePt α (rankToIdx N α hirr r₁).val) (sites j).val) := by
          funext j
          exact (rotBit_eq_inArc_rank hirr hα0 hα1 (sites j) r₁).symm
        rw [hpat]
        exact ih _ r₁ r₂ hnext
  intro r s S hS r₁ r₂ hne
  apply hdist S r₁ r₂
  have hj_ne : rankToIdx N α hirr r₁ ≠ rankToIdx N α hirr r₂ := by
    intro h
    apply hne
    have := congrArg (phaseRankFin N α) h
    rwa [phaseRankFin_rankToIdx, phaseRankFin_rankToIdx] at this
  exact hS _ _ (phasePt_nonneg α _) (phasePt_lt_one α _)
    (phasePt_nonneg α _) (phasePt_lt_one α _)
    (rotWord_ne_of_ne_idx hirr hα0 hα1 hj_ne)

/-- Convert any rank-space `Strategy` back to an actual `RotStrategy` on `[0, 1)`. -/
noncomputable def rankStrategyToRot {N : ℕ} (α : ℝ) :
    ∀ {r s : ℕ}, Strategy N (RotRankAllowed N α) r s → RotStrategy N r s
  | _, _, .done r s => RotStrategy.done r s
  | _, _, .ask k hk _ hvalid next =>
      RotStrategy.ask k hk
        (fun j => Classical.choose (hvalid j))
        (fun pat => rankStrategyToRot α (next pat))

lemma rankStrategyToRot_separates {N : ℕ} (hN : 0 < N) {α : ℝ} (hirr : Irrational α)
    (hα0 : 0 < α) (hα1 : α < 1 / 2) :
    ∀ {r s : ℕ} (S : Strategy N (RotRankAllowed N α) r s), Separates S →
      RotSeparates N α (rankStrategyToRot α S) := by
  have hdist : ∀ {r s : ℕ} (S : Strategy N (RotRankAllowed N α) r s) (r₁ r₂ : Fin N) (x y : ℝ),
      (∀ i : Fin (N -
        1), rotBit α x i.val = rotBit α (phasePt α (rankToIdx N α hirr r₁).val) i.val) →
      (∀ i : Fin (N -
        1), rotBit α y i.val = rotBit α (phasePt α (rankToIdx N α hirr r₂).val) i.val) →
      distinguishes S r₁ r₂ →
      rotDistinguishes α (rankStrategyToRot α S) x y := by
    intro r s S
    induction S with
    | done _ _ => intro _ _ _ _ _ _ h; simp [distinguishes] at h
    | ask k hk qs hvalid next ih =>
      intro r₁ r₂ x y hx hy hd
      have hq_eq : ∀ j : Fin k, ∀ (z : ℝ) (rz : Fin N),
          (∀ i : Fin (N -
            1), rotBit α z i.val = rotBit α (phasePt α (rankToIdx N α hirr rz).val) i.val) →
          rotBit α z (Classical.choose (hvalid j)).val = qs j rz := by
        intro j z rz hz
        rw [hz (Classical.choose (hvalid j)), rotBit_eq_inArc_rank hirr hα0 hα1,
            ← Classical.choose_spec (hvalid j)]
      rcases hd with ⟨j, hj⟩ | ⟨hsame, hnext⟩
      · left
        refine ⟨j, ?_⟩
        rw [hq_eq j x r₁ hx, hq_eq j y r₂ hy]
        exact hj
      · right
        have hsame' : ∀ j, rotBit α x (Classical.choose (hvalid j)).val =
            rotBit α y (Classical.choose (hvalid j)).val := by
          intro j
          rw [hq_eq j x r₁ hx, hq_eq j y r₂ hy]
          exact hsame j
        refine ⟨hsame', ?_⟩
        have hpat : (fun j => rotBit α x (Classical.choose (hvalid j)).val) =
            (fun j => qs j r₁) := funext (fun j => hq_eq j x r₁ hx)
        rw [hpat]
        exact ih _ r₁ r₂ x y hx hy hnext
  intro r s S hS x y hx0 hx1 hy0 hy1 hne_word
  rcases exists_cell_equiv hN hirr hα0 hα1 hx0 hx1 with ⟨j₁, hj₁⟩
  rcases exists_cell_equiv hN hirr hα0 hα1 hy0 hy1 with ⟨j₂, hj₂⟩
  set r₁ := phaseRankFin N α j₁
  set r₂ := phaseRankFin N α j₂
  have hr_ne : r₁ ≠ r₂ := by
    intro heq
    have hj_eq : j₁ = j₂ := (phaseRankFin_bijective hirr).1 heq
    apply hne_word
    funext i
    change rotBit α x i.val = rotBit α y i.val
    rw [hj₁ i, hj₂ i, hj_eq]
  have hx' : ∀ i : Fin (N - 1),
      rotBit α x i.val = rotBit α (phasePt α (rankToIdx N α hirr r₁).val) i.val := by
    intro i; rw [rankToIdx_phaseRankFin]; exact hj₁ i
  have hy' : ∀ i : Fin (N - 1),
      rotBit α y i.val = rotBit α (phasePt α (rankToIdx N α hirr r₂).val) i.val := by
    intro i; rw [rankToIdx_phaseRankFin]; exact hj₂ i
  exact hdist S r₁ r₂ x y hx' hy' (hS r₁ r₂ hr_ne)

/-! ## Universal `r`-Round Lower Bound (Equation `(lb)`) -/

/-- Equation `(lb)` for rotation words: from any optimal `r`-round strategy for `(N, α)`,
    extracts `b ≥ 1, s` with `b + s = D_r(N, α)` such that whenever `h = capF (r - 1) s`
    satisfies `h ≤ a` and `h ≤ N - (a + 1)`, BOTH `N ≤ 2 * b * h` AND (for any `p, q`
    with `q * h ≤ N`) `N * ⌈q/2⌉ ≤ b * (q * h + E)` via `PairedCover.projection`, where
    `E = ⌈q * N * |α - p/q|⌉ + q`. -/
theorem rotCost_lower_bound {N r q p : ℕ} {α : ℝ}
    (hN2 : 2 ≤ N) (hr : 1 ≤ r) (hq : 0 < q) (hirr : Irrational α)
    (hα0 : 0 < α) (hα1 : α < 1 / 2)
    (ha_pos : 1 ≤ Nat.floor ((N : ℝ) * α)) :
    let a := Nat.floor ((N : ℝ) * α)
    let E := Nat.ceil ((q : ℝ) * (N : ℝ) * |α - (p : ℝ) / (q : ℝ)|) + q
    ∃ b s : ℕ, 1 ≤ b ∧ b + s = rotCost r N α ∧
      (capF (r - 1) s ≤ a → capF (r - 1) s ≤ N - (a + 1) →
        N ≤ 2 * b * capF (r - 1) s ∧
        (q * capF (r - 1) s ≤ N → N * ((q + 1) / 2) ≤ b * (q * capF (r - 1) s + E))) := by
  intro a E
  have h2a1 : 2 * a + 1 ≤ N := by
    have hNposR : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
    have hfl : (a : ℝ) ≤ (N : ℝ) * α := Nat.floor_le (mul_nonneg (Nat.cast_nonneg N) (le_of_lt hα0))
    have hlt : (2 * (a : ℝ)) < (N : ℝ) := by nlinarith
    have hltN : 2 * a < N := by exact_mod_cast hlt
    omega
  rcases rotCost_spec hr α (N := N) with ⟨S_rot, hS_rot⟩
  let S_rank := rotStrategyToRank α S_rot
  have hS_rank : Separates S_rank := rotStrategyToRank_separates hirr hα0 hα1 S_rot hS_rot
  have hE_fam : ∀ w, a ≤ w → w ≤ a + 1 → p * N ≤ q * w + E ∧ q * w ≤ p * N + E := by
    intro w hw1 hw2
    have hNα_nn : 0 ≤ (N : ℝ) * α := mul_nonneg (Nat.cast_nonneg N) (le_of_lt hα0)
    have hfl1 := Nat.floor_le hNα_nn
    have hfl2 := Nat.lt_floor_add_one ((N : ℝ) * α)
    have hw_dist : |(w : ℝ) - (N : ℝ) * α| ≤ 1 := by
      have h1 : (a : ℝ) ≤ (w : ℝ) := by exact_mod_cast hw1
      have h2 : (w : ℝ) ≤ (a : ℝ) + 1 := by exact_mod_cast hw2
      rw [abs_le]; constructor <;> linarith
    have hq0 : (q : ℝ) ≠ 0 := by exact_mod_cast (show q ≠ 0 by omega)
    have hqpos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
    have hsplit : (q : ℝ) * (w : ℝ) - (p : ℝ) * (N : ℝ) =
        (q : ℝ) * ((w : ℝ) - (N : ℝ) * α) + (q : ℝ) * (N : ℝ) * (α - (p : ℝ) / (q : ℝ)) := by
      field_simp [hq0]; ring
    have habs : |(q : ℝ) * (w : ℝ) - (p : ℝ) * (N : ℝ)| ≤ (E : ℝ) := by
      rw [hsplit]
      have htri := abs_add_le ((q : ℝ) * ((w : ℝ) - (N : ℝ) * α))
        ((q : ℝ) * (N : ℝ) * (α - (p : ℝ) / (q : ℝ)))
      have h1 : |(q : ℝ) * ((w : ℝ) - (N : ℝ) * α)| ≤ (q : ℝ) := by
        rw [abs_mul, abs_of_pos hqpos]
        have := mul_le_mul_of_nonneg_left hw_dist (le_of_lt hqpos)
        linarith
      have h2 : |(q : ℝ) * (N : ℝ) * (α - (p : ℝ) / (q : ℝ))| =
          (q : ℝ) * (N : ℝ) * |α - (p : ℝ) / (q : ℝ)| := by
        rw [abs_mul, abs_of_nonneg (mul_nonneg (le_of_lt hqpos) (Nat.cast_nonneg N))]
      have hceil : (q : ℝ) * (N : ℝ) * |α - (p : ℝ) / (q : ℝ)| ≤
          (Nat.ceil ((q : ℝ) * (N : ℝ) * |α - (p : ℝ) / (q : ℝ)|) : ℝ) := Nat.le_ceil _
      have hER : (E : ℝ) = (Nat.ceil ((q : ℝ) * (N : ℝ) * |α - (p : ℝ) / (q : ℝ)|) : ℝ) +
        (q : ℝ) := by
        dsimp only [E]; push_cast; ring
      linarith
    rw [abs_le] at habs
    have h1R : ((p * N : ℕ) : ℝ) ≤ ((q * w + E : ℕ) : ℝ) := by push_cast; linarith
    have h2R : ((q * w : ℕ) : ℝ) ≤ ((p * N + E : ℕ) : ℝ) := by push_cast; linarith
    exact ⟨by exact_mod_cast h1R, by exact_mod_cast h2R⟩
  exact multi_round_lb_from_strategy (wMin := a) (wMax := a + 1) (q := q) (p := p) (E := E)
    (by omega) (by omega) (by omega) hq (rotRankAllowed_bounded hirr hα0 hα1) hE_fam S_rank hS_rank

/-! ## Grid Upper Bound (Equation `(grid)`) -/

private lemma rotGrid_u_approx {N b : ℕ} (hb1 : 1 ≤ b) (j₀ : Fin b) :
    (j₀.val : ℝ) * ((N : ℝ) / (b : ℝ)) < ((1 + j₀.val * N / b : ℕ) : ℝ) ∧
    ((1 + j₀.val * N / b : ℕ) : ℝ) ≤ (j₀.val : ℝ) * ((N : ℝ) / (b : ℝ)) + 1 := by
  have hbposR : (0 : ℝ) < (b : ℝ) := by exact_mod_cast (show 0 < b by omega)
  have hdiv := Nat.div_add_mod (j₀.val * N) b
  have hmod : (j₀.val * N) % b < b := Nat.mod_lt _ (by omega)
  have hdivR : (b : ℝ) * ((j₀.val * N / b : ℕ) : ℝ) + (((j₀.val * N) % b : ℕ) : ℝ) =
      (j₀.val : ℝ) * (N : ℝ) := by exact_mod_cast hdiv
  have hmodR : (((j₀.val * N) % b : ℕ) : ℝ) < (b : ℝ) := by exact_mod_cast hmod
  have hmod_nn : (0 : ℝ) ≤ (((j₀.val * N) % b : ℕ) : ℝ) := Nat.cast_nonneg _
  have huR : ((1 + j₀.val * N / b : ℕ) : ℝ) = 1 + ((j₀.val * N / b : ℕ) : ℝ) := by push_cast; ring
  have hmul1 : (b : ℝ) * ((j₀.val : ℝ) * ((N : ℝ) / (b : ℝ))) = (j₀.val : ℝ) * (N : ℝ) := by
    field_simp [ne_of_gt hbposR]
  constructor
  · have : (b : ℝ) * ((j₀.val : ℝ) * ((N : ℝ) / (b : ℝ))) <
        (b : ℝ) * ((1 + j₀.val * N / b : ℕ) : ℝ) := by rw [hmul1, huR]; linarith
    exact lt_of_mul_lt_mul_left this (le_of_lt hbposR)
  · have : (b : ℝ) * ((1 + j₀.val * N / b : ℕ) : ℝ) ≤
        (b : ℝ) * ((j₀.val : ℝ) * ((N : ℝ) / (b : ℝ)) + 1) := by
      rw [mul_add, mul_one, hmul1, huR]; linarith
    exact le_of_mul_le_mul_left this hbposR

private lemma rotGrid_cover {N b a : ℕ} (hb1 : 1 ≤ b) (hbN : b < N)
    (hcov_step : (N + b - 1) / b ≤ a)
    (u₁ : Fin b → Fin N) (hu₁ : ∀ j : Fin b, (u₁ j).val = 1 + j.val * N / b)
    (w₁ : Fin b → ℕ) (hw₁_bounds : ∀ j : Fin b, a ≤ w₁ j ∧ w₁ j ≤ a + 1) :
    ∀ x : Fin N, ∃ j : Fin b, w₁ j ≤ a + 1 ∧ inArc N (w₁ j) (u₁ j) x = true := by
  intro x
  by_cases hx0 : x.val = 0
  · let j : Fin b := ⟨b - 1, by omega⟩
    refine ⟨j, (hw₁_bounds j).2, ?_⟩
    have hwrap := polyCol_wrap (L := N) (k := b) (by omega)
    unfold polyCol at hwrap
    have hu_eq : (u₁ j).val = 1 + (b - 1) * N / b := hu₁ j
    have hu_pos : 1 ≤ (u₁ j).val := by rw [hu_eq]; exact Nat.le_add_right 1 _
    have hu_lt : (u₁ j).val < N := (u₁ j).isLt
    have hdist : (x.val + N - (u₁ j).val) % N = N - (u₁ j).val := by
      rw [hx0, Nat.zero_add, Nat.mod_eq_of_lt (by omega)]
    have hdist_lt : N - (u₁ j).val < w₁ j := by
      have hwj := (hw₁_bounds j).1
      have hwrap' : N - (b - 1) * N / b ≤ (N + b - 1) / b := hwrap
      omega
    unfold inArc; rw [hdist]; simp [hdist_lt]
  · set y := x.val - 1
    have hfind : ∃ j : Fin b, polyCol N b j.val ≤ y ∧ y - polyCol N b j.val < (N + b - 1) / b := by
      by_cases hlast : polyCol N b (b - 1) ≤ y
      · refine ⟨⟨b - 1, by omega⟩, hlast, ?_⟩
        have hwrap := polyCol_wrap (L := N) (k := b) (by omega)
        have : y < N := by have := x.isLt; omega
        dsimp only; omega
      · have hex : ∃ c : ℕ, decide (c < b ∧ y < polyCol N b c) = true :=
          ⟨b - 1, by simp [show b - 1 < b by omega, show y < polyCol N b (b - 1) by omega]⟩
        set c := Nat.find hex
        have hc_spec : decide (c < b ∧ y < polyCol N b c) = true := Nat.find_spec hex
        simp only [decide_eq_true_eq] at hc_spec
        have hc_pos : 0 < c := by
          by_contra h0
          have hc0 : c = 0 := by omega
          have : polyCol N b 0 = 0 := by simp [polyCol]
          rw [hc0, this] at hc_spec; omega
        have hprev : polyCol N b (c - 1) ≤ y := by
          by_contra hgt
          have hmin := Nat.find_min hex (show c - 1 < c by omega)
          simp only [decide_eq_true_eq, not_and] at hmin
          exact hmin (by omega) (by omega)
        have hstep := polyCol_step (L := N) (k := b) (c := c - 1) (by omega)
        have hcs : c - 1 + 1 = c := by omega
        rw [hcs] at hstep
        exact ⟨⟨c - 1, by omega⟩, hprev, by dsimp only; omega⟩
    rcases hfind with ⟨j, hjle, hjdist⟩
    refine ⟨j, (hw₁_bounds j).2, ?_⟩
    have hu_eq : (u₁ j).val = 1 + j.val * N / b := hu₁ j
    have hu_le : (u₁ j).val ≤ x.val := by dsimp only [polyCol, y] at hjle ⊢; omega
    have hdiff_lt : x.val - (u₁ j).val < w₁ j := by
      have := (hw₁_bounds j).1; dsimp only [polyCol, y] at hjdist ⊢; omega
    have hdist : (x.val + N - (u₁ j).val) % N = x.val - (u₁ j).val := by
      have heq : x.val + N - (u₁ j).val = (x.val - (u₁ j).val) + N := by omega
      rw [heq, Nat.add_mod_right, Nat.mod_eq_of_lt (by have := x.isLt; omega)]
    unfold inArc; rw [hdist]; simp [hdiff_lt]

private lemma rotGrid_gap {N b : ℕ} {α : ℝ} (hN : 0 < N) (hb1 : 1 ≤ b)
    (hirr : Irrational α) (hα0 : 0 < α) (hα1 : α < 1 / 2)
    (u₁ : Fin b → Fin N) (hu₁ : ∀ j : Fin b, (u₁ j).val = 1 + j.val * N / b)
    (site : Fin b → Fin (N - 1)) :
    let w₁ : Fin b → ℕ := fun j => rotTestWidth N α (site j)
    let G : ℕ := Nat.floor (((N : ℝ) / (b : ℝ)) *
      max (Int.fract ((b : ℝ) * α)) (1 - Int.fract ((b : ℝ) * α))) + 4
    ∀ x : Fin N, ∃ j : Fin b, ∃ d : ℕ, 1 ≤ d ∧ d ≤ G ∧
      ((shiftV N hN x d).val = (u₁ j).val ∨
       (shiftV N hN x d).val = ((u₁ j).val + w₁ j) % N) := by
  intro w₁ G x
  set f : ℝ := Int.fract ((b : ℝ) * α)
  set M_ideal : ℝ := ((N : ℝ) / (b : ℝ)) * max f (1 - f)
  have hbposR : (0 : ℝ) < (b : ℝ) := by exact_mod_cast (show 0 < b by omega)
  have hNposR : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  set stepR : ℝ := (N : ℝ) / (b : ℝ)
  have hstepR : 0 < stepR := div_pos hNposR hbposR
  set y₀ : ℝ := (x.val : ℝ) + 1
  set kZ : ℤ := ⌊y₀ / stepR⌋
  set rem : ℝ := Int.fract (y₀ / stepR)
  have hy₀_eq : y₀ = ((kZ : ℝ) + rem) * stepR := by
    have h1 : y₀ / stepR = (kZ : ℝ) + rem := by dsimp only [kZ, rem]; unfold Int.fract; ring
    have h2 := congrArg (· * stepR) h1
    have h3 : y₀ / stepR * stepR = y₀ := by field_simp [ne_of_gt hstepR]
    linarith
  have hmod_b : ∀ idxZ : ℤ, ∃ (mZ : ℤ) (j₀ : Fin b), idxZ = mZ * (b : ℤ) + (j₀.val : ℤ) := by
    intro idxZ
    have hbZ : (0 : ℤ) < (b : ℤ) := by exact_mod_cast (show 0 < b by omega)
    have hnn : 0 ≤ idxZ % (b : ℤ) := Int.emod_nonneg idxZ (ne_of_gt hbZ)
    have hlt : idxZ % (b : ℤ) < (b : ℤ) := Int.emod_lt_of_pos idxZ hbZ
    set jv : ℕ := (idxZ % (b : ℤ)).toNat
    have hjvZ : (jv : ℤ) = idxZ % (b : ℤ) := Int.toNat_of_nonneg hnn
    refine ⟨idxZ / (b : ℤ), ⟨jv, by omega⟩, ?_⟩
    have hdiv := Int.mul_ediv_add_emod idxZ (b : ℤ)
    rw [hjvZ]; linarith
  have hmod_N_int : ∀ (mZ : ℤ) (e : ℕ) (d : ℕ),
      ((x.val + d : ℕ) : ℤ) = mZ * (N : ℤ) + (e : ℤ) → (x.val + d) % N = e % N := by
    intro mZ e d heq
    have h1 : (((x.val + d) % N : ℕ) : ℤ) = ((e % N : ℕ) : ℤ) := by
      have h1Z : (N : ℤ) * (((x.val + d) / N : ℕ) : ℤ) + (((x.val + d) % N : ℕ) : ℤ) =
          ((x.val + d : ℕ) : ℤ) := by exact_mod_cast Nat.div_add_mod (x.val + d) N
      have h2Z : (N : ℤ) * ((e / N : ℕ) : ℤ) + ((e % N : ℕ) : ℤ) = (e : ℤ) := by
        exact_mod_cast Nat.div_add_mod e N
      set D : ℤ := (((x.val + d) / N : ℕ) : ℤ) - mZ - ((e / N : ℕ) : ℤ)
      have hdiff : ((e % N : ℕ) : ℤ) - (((x.val + d) % N : ℕ) : ℤ) = (N : ℤ) * D := by
        dsimp only [D]; linarith
      have hlt1 : (((x.val + d) % N : ℕ) : ℤ) < (N : ℤ) := by exact_mod_cast Nat.mod_lt _ hN
      have hlt2 : ((e % N : ℕ) : ℤ) < (N : ℤ) := by exact_mod_cast Nat.mod_lt _ hN
      have hnn1 : (0 : ℤ) ≤ (((x.val + d) % N : ℕ) : ℤ) := by omega
      have hnn2 : (0 : ℤ) ≤ ((e % N : ℕ) : ℤ) := by omega
      have hNZ : (0 : ℤ) < (N : ℤ) := by exact_mod_cast hN
      have hD0 : D = 0 := by
        by_contra hne
        rcases lt_or_gt_of_ne hne with hneg | hpos
        · have : D ≤ -1 := by omega
          nlinarith
        · have : 1 ≤ D := by omega
          nlinarith
      rw [hD0, mul_zero] at hdiff; linarith
    exact_mod_cast h1
  by_cases hrem : rem < f
  · set idxZ : ℤ := kZ - ⌊(b : ℝ) * α⌋
    rcases hmod_b idxZ with ⟨mZ, j₀, hidx_eq⟩
    set qR : ℝ := ((kZ : ℝ) + f) * stepR
    have hqR_lo : y₀ < qR := by
      dsimp only [qR]; rw [hy₀_eq]; exact mul_lt_mul_of_pos_right (by linarith) hstepR
    have hqR_hi : qR ≤ y₀ + M_ideal := by
      dsimp only [qR, M_ideal]; rw [hy₀_eq]
      have hrem_nn : 0 ≤ rem := Int.fract_nonneg _
      have hmax : f ≤ max f (1 - f) := le_max_left _ _
      have h1 : ((kZ : ℝ) + f) * stepR ≤ ((kZ : ℝ) + rem + max f (1 - f)) * stepR :=
        mul_le_mul_of_nonneg_right (by linarith) (le_of_lt hstepR)
      dsimp only [stepR] at h1 ⊢; linarith
    have hqR_decomp : qR = (mZ : ℝ) * (N : ℝ) + (j₀.val : ℝ) * stepR + (N : ℝ) * α := by
      have hf_def : f = (b : ℝ) * α - (⌊(b : ℝ) * α⌋ : ℝ) := rfl
      have hkZ_eq : (kZ : ℝ) - (⌊(b : ℝ) * α⌋ : ℝ) = (mZ : ℝ) * (b : ℝ) + (j₀.val : ℝ) := by
        have : (idxZ : ℝ) = (mZ : ℝ) * (b : ℝ) + (j₀.val : ℝ) := by exact_mod_cast hidx_eq
        dsimp only [idxZ] at this; push_cast at this; linarith
      dsimp only [qR, stepR]; rw [hf_def]
      have h1 : (kZ : ℝ) + ((b : ℝ) * α - (⌊(b : ℝ) * α⌋ : ℝ)) =
          (mZ : ℝ) * (b : ℝ) + (j₀.val : ℝ) + (b : ℝ) * α := by linarith
      rw [h1]; field_simp [ne_of_gt hbposR]
    set EZ : ℤ := mZ * (N : ℤ) + ((u₁ j₀).val : ℤ) + (w₁ j₀ : ℤ)
    have hu_approx : (j₀.val : ℝ) * stepR < ((u₁ j₀).val : ℝ) ∧
        ((u₁ j₀).val : ℝ) ≤ (j₀.val : ℝ) * stepR + 1 := by
      rw [hu₁ j₀]; exact rotGrid_u_approx hb1 j₀
    have hw_approx := rotTestWidth_dist_real hirr hα0 hα1 (site j₀)
    rw [abs_lt] at hw_approx
    have hEZR : (EZ : ℝ) = (mZ : ℝ) * (N : ℝ) + ((u₁ j₀).val : ℝ) + (w₁ j₀ : ℝ) := by
      dsimp only [EZ]; push_cast; ring
    have hEZ_lo : (x.val : ℝ) < (EZ : ℝ) := by dsimp only [w₁] at hEZR ⊢; linarith
    have hEZ_hi : (EZ : ℝ) < (x.val : ℝ) + (G : ℝ) := by
      have hfl := Nat.lt_floor_add_one M_ideal
      have hGR : (G : ℝ) = (Nat.floor M_ideal : ℝ) + 4 := by
        dsimp only [G, M_ideal, f]; push_cast; ring
      dsimp only [w₁] at hEZR ⊢; linarith
    have hEZ_loZ : (x.val : ℤ) < EZ := by exact_mod_cast hEZ_lo
    have hEZ_hiZ : EZ < (x.val : ℤ) + (G : ℤ) := by exact_mod_cast hEZ_hi
    set d : ℕ := (EZ - (x.val : ℤ)).toNat
    have hd_eqZ : (d : ℤ) = EZ - (x.val : ℤ) := Int.toNat_of_nonneg (by omega)
    refine ⟨j₀, d, by omega, by omega, Or.inr ?_⟩
    change (x.val + d) % N = ((u₁ j₀).val + w₁ j₀) % N
    apply hmod_N_int mZ ((u₁ j₀).val + w₁ j₀) d
    dsimp only [EZ] at hd_eqZ; push_cast; linarith
  · set idxZ : ℤ := kZ + 1
    rcases hmod_b idxZ with ⟨mZ, j₀, hidx_eq⟩
    set pR : ℝ := ((kZ : ℝ) + 1) * stepR
    have hpR_lo : y₀ < pR := by
      dsimp only [pR]; rw [hy₀_eq]
      have hrem1 : rem < 1 := Int.fract_lt_one _
      exact mul_lt_mul_of_pos_right (by linarith) hstepR
    have hpR_hi : pR ≤ y₀ + M_ideal := by
      dsimp only [pR, M_ideal]; rw [hy₀_eq]
      have hmax : 1 - f ≤ max f (1 - f) := le_max_right _ _
      have h1 : ((kZ : ℝ) + 1) * stepR ≤ ((kZ : ℝ) + rem + max f (1 - f)) * stepR :=
        mul_le_mul_of_nonneg_right (by linarith) (le_of_lt hstepR)
      dsimp only [stepR] at h1 ⊢; linarith
    have hpR_decomp : pR = (mZ : ℝ) * (N : ℝ) + (j₀.val : ℝ) * stepR := by
      have hk1 : (kZ : ℝ) + 1 = (mZ : ℝ) * (b : ℝ) + (j₀.val : ℝ) := by
        have : (idxZ : ℝ) = (mZ : ℝ) * (b : ℝ) + (j₀.val : ℝ) := by exact_mod_cast hidx_eq
        dsimp only [idxZ] at this; push_cast at this; linarith
      dsimp only [pR, stepR]; rw [hk1]; field_simp [ne_of_gt hbposR]
    set SZ : ℤ := mZ * (N : ℤ) + ((u₁ j₀).val : ℤ)
    have hu_approx : (j₀.val : ℝ) * stepR < ((u₁ j₀).val : ℝ) ∧
        ((u₁ j₀).val : ℝ) ≤ (j₀.val : ℝ) * stepR + 1 := by
      rw [hu₁ j₀]; exact rotGrid_u_approx hb1 j₀
    have hSZR : (SZ : ℝ) = (mZ : ℝ) * (N : ℝ) + ((u₁ j₀).val : ℝ) := by
      dsimp only [SZ]; push_cast; ring
    have hSZ_lo : (x.val : ℝ) < (SZ : ℝ) := by linarith
    have hSZ_hi : (SZ : ℝ) < (x.val : ℝ) + (G : ℝ) := by
      have hfl := Nat.lt_floor_add_one M_ideal
      have hGR : (G : ℝ) = (Nat.floor M_ideal : ℝ) + 4 := by
        dsimp only [G, M_ideal, f]; push_cast; ring
      linarith
    have hSZ_loZ : (x.val : ℤ) < SZ := by exact_mod_cast hSZ_lo
    have hSZ_hiZ : SZ < (x.val : ℤ) + (G : ℤ) := by exact_mod_cast hSZ_hi
    set d : ℕ := (SZ - (x.val : ℤ)).toNat
    have hd_eqZ : (d : ℤ) = SZ - (x.val : ℤ) := Int.toNat_of_nonneg (by omega)
    refine ⟨j₀, d, by omega, by omega, Or.inl ?_⟩
    change (x.val + d) % N = (u₁ j₀).val
    rw [← Nat.mod_eq_of_lt (u₁ j₀).isLt]
    apply hmod_N_int mZ (u₁ j₀).val d
    dsimp only [SZ] at hd_eqZ; push_cast; linarith

/-- **Equation `(grid)`** and resulting `r`-round upper bound on `D_r(N, α)`:
    taking `b` first starts at ranks `1 + ⌊j * N / b⌋` (`0 ≤ j < b`), every gap has size at most
    `G = ⌊(N / b) * max({b * α}, 1 - {b * α})⌋ + 4`, yielding
    `D_r(N, α) ≤ b + (r - 1) * K` whenever coverage and `G ≤ (K + 1)^(r - 1)` hold. -/
theorem rotCost_grid_upper {N r b K : ℕ} {α : ℝ}
    (hN2 : 2 ≤ N) (hr : 2 ≤ r) (hb1 : 1 ≤ b) (hbN : b < N)
    (hirr : Irrational α) (hα0 : 0 < α) (hα1 : α < 1 / 2)
    (ha_pos : 1 ≤ Nat.floor ((N : ℝ) * α))
    (hcov_step : (N + b - 1) / b ≤ Nat.floor ((N : ℝ) * α))
    (hG_le_a : Nat.floor (((N : ℝ) / (b : ℝ)) *
        max (Int.fract ((b : ℝ) * α)) (1 - Int.fract ((b : ℝ) * α))) + 4 ≤
        Nat.floor ((N : ℝ) * α))
    (hG_pow : Nat.floor (((N : ℝ) / (b : ℝ)) *
        max (Int.fract ((b : ℝ) * α)) (1 - Int.fract ((b : ℝ) * α))) + 4 ≤ (K + 1) ^ (r - 1)) :
    rotCost r N α ≤ b + (r - 1) * K := by
  have hN : 0 < N := by omega
  set a := Nat.floor ((N : ℝ) * α)
  have h2a1 : 2 * a + 1 ≤ N := by
    have hNposR : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
    have hfl : (a : ℝ) ≤ (N : ℝ) * α := Nat.floor_le (mul_nonneg (Nat.cast_nonneg N) (le_of_lt hα0))
    have hlt : (2 * (a : ℝ)) < (N : ℝ) := by nlinarith
    have hltN : 2 * a < N := by exact_mod_cast hlt
    omega
  set f : ℝ := Int.fract ((b : ℝ) * α)
  set M_ideal : ℝ := ((N : ℝ) / (b : ℝ)) * max f (1 - f)
  set G : ℕ := Nat.floor M_ideal + 4
  have hu_bounds : ∀ j : Fin b, 1 ≤ 1 + j.val * N / b ∧ 1 + j.val * N / b < N := by
    intro j
    refine ⟨Nat.le_add_right 1 _, ?_⟩
    have hj : j.val + 1 ≤ b := j.isLt
    have h1 : j.val * N + N ≤ b * N := by
      calc j.val * N + N = (j.val + 1) * N := by ring
        _ ≤ b * N := Nat.mul_le_mul_right N hj
    have hdiv := Nat.div_add_mod (j.val * N) b
    by_contra hge
    have : b * (N - 1) ≤ b * (j.val * N / b) := Nat.mul_le_mul_left b (by omega)
    have hsub : b * (N - 1) + b = b * N := by
      have : (N - 1) + 1 = N := by omega
      calc b * (N - 1) + b = b * ((N - 1) + 1) := by ring
        _ = b * N := by rw [this]
    omega
  let u₁ : Fin b → Fin N := fun j => ⟨1 + j.val * N / b, (hu_bounds j).2⟩
  have hsite_ex : ∀ j : Fin b, ∃ i : Fin (N - 1),
      phaseRankFin N α ⟨i.val + 1, by omega⟩ = u₁ j := by
    intro j
    set idx := rankToIdx N α hirr (u₁ j)
    have hne0 : idx.val ≠ 0 := by
      intro h0
      have : phaseRankFin N α idx = phaseRankFin N α ⟨0, hN⟩ := by congr 1; exact Fin.ext h0
      rw [phaseRankFin_rankToIdx] at this
      have hv := congrArg Fin.val this
      have hz := phaseRank_zero hN α
      have hu1 := (hu_bounds j).1
      dsimp only [phaseRankFin, u₁] at hv; omega
    refine ⟨⟨idx.val - 1, by have := idx.isLt; omega⟩, ?_⟩
    have heq : (⟨idx.val - 1 + 1, by have := idx.isLt; omega⟩ : Fin N) = idx :=
      Fin.ext (by dsimp only; omega)
    rw [heq, phaseRankFin_rankToIdx]
  let site : Fin b → Fin (N - 1) := fun j => Classical.choose (hsite_ex j)
  have hsite_spec : ∀ j : Fin b, phaseRankFin N α ⟨(site j).val + 1, by omega⟩ = u₁ j :=
    fun j => Classical.choose_spec (hsite_ex j)
  let w₁ : Fin b → ℕ := fun j => rotTestWidth N α (site j)
  have hw₁_bounds : ∀ j : Fin b, a ≤ w₁ j ∧ w₁ j ≤ a + 1 :=
    fun j => rotTestWidth_bounds hirr hα0 hα1 (site j)
  have hvalid₁ : ∀ j : Fin b, RotRankAllowed N α (inArc N (w₁ j) (u₁ j)) := fun j =>
    ⟨site j, by rw [hsite_spec j]⟩
  have hcov := rotGrid_cover hb1 hbN hcov_step u₁ (fun _ => rfl) w₁ hw₁_bounds
  have hgap := rotGrid_gap hN hb1 hirr hα0 hα1 u₁ (fun _ => rfl) site
  set u := r - 1
  have hru : u + 1 = r := by omega
  have hS_rank := exists_multiRound_of_cover_and_gap
    (N := N) (wMin := a) (wMax := a + 1) (covMax := a + 1)
    (b := b) (u := u) (k := K) (G := G) (Allowed := RotRankAllowed N α)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by dsimp only [G]; omega)
    hG_le_a (by omega) hG_pow (rotRankAllowed_hasCutTests hN2 hirr hα0 hα1)
    u₁ w₁ hw₁_bounds hvalid₁ hcov hgap
  rw [hru] at hS_rank
  rcases hS_rank with ⟨S_rank, hS_rank_sep⟩
  exact rotCost_le (rankStrategyToRot α S_rank)
    (rankStrategyToRot_separates hN hirr hα0 hα1 S_rank hS_rank_sep)

/-! ## Dirichlet Pigeonhole Uniform Density Lemma (for Equation `(irr)`) -/

private lemma fract_half_dense_of_small_step {α δ ε η : ℝ} {step : ℕ} {z₀ : ℤ}
    (hδ_le_ε : δ ≤ ε) (hδ_le_4 : δ ≤ 1 / 4) (hη_pos : 0 < η) (hη_lt : η < δ)
    (hstep_rel : (step : ℝ) * α = η + (z₀ : ℝ) ∨ (step : ℝ) * α = -η + (z₀ : ℝ)) :
    ∃ L_ε : ℕ, ∀ M : ℕ, ∃ b : ℕ, M ≤ b ∧ b ≤ M + L_ε ∧ |Int.fract ((b : ℝ) * α) - 1 / 2| < ε := by
  set T_max : ℕ := Nat.ceil (1 / η) + 1
  refine ⟨T_max * step, ?_⟩
  intro M
  set x₀ : ℝ := Int.fract ((M : ℝ) * α)
  have hx₀0 : 0 ≤ x₀ := Int.fract_nonneg _
  have hx₀1 : x₀ < 1 := Int.fract_lt_one _
  rcases hstep_rel with hfwd | hbwd
  · set target : ℝ := if x₀ ≤ 1 / 2 then 1 / 2 else 3 / 2
    have hgap_nn : 0 ≤ target - x₀ := by dsimp only [target]; split_ifs <;> linarith
    have hgap_le1 : target - x₀ ≤ 1 := by dsimp only [target]; split_ifs <;> linarith
    set t : ℕ := Nat.floor ((target - x₀) / η)
    have ht_le : t ≤ T_max := by
      have h1 : (t : ℝ) ≤ (target - x₀) / η := Nat.floor_le (div_nonneg hgap_nn (le_of_lt hη_pos))
      have h2 : (target - x₀) / η ≤ 1 / η := div_le_div_of_nonneg_right hgap_le1 (le_of_lt hη_pos)
      have h3 : 1 / η ≤ (Nat.ceil (1 / η) : ℝ) := Nat.le_ceil _
      exact_mod_cast (show (t : ℝ) ≤ (T_max : ℝ) by dsimp only [T_max]; push_cast; linarith)
    refine ⟨M + t * step, by omega, by nlinarith, ?_⟩
    have hfract_eq : Int.fract (((M + t * step : ℕ) : ℝ) * α) = Int.fract (x₀ + (t : ℝ) * η) := by
      set z : ℤ := ⌊(M : ℝ) * α⌋ + (t : ℤ) * z₀
      have hdiff : ((M + t * step : ℕ) : ℝ) * α = (x₀ + (t : ℝ) * η) + (z : ℝ) := by
        have hM : (M : ℝ) * α = x₀ + (⌊(M : ℝ) * α⌋ : ℝ) := by
          dsimp only [x₀]; unfold Int.fract; ring
        dsimp only [z]; push_cast; rw [add_mul, mul_assoc, hfwd]; nth_rw 1 [hM]; ring
      rw [hdiff, Int.fract_add_intCast]
    rw [hfract_eq]
    have ht1 : (t : ℝ) * η ≤ target - x₀ := by
      have h1 := mul_le_mul_of_nonneg_right
        (Nat.floor_le (div_nonneg hgap_nn (le_of_lt hη_pos))) (le_of_lt hη_pos)
      have heq : (target - x₀) / η * η = target - x₀ := by field_simp [ne_of_gt hη_pos]
      dsimp only [t]; linarith
    have ht2 : target - x₀ < (t : ℝ) * η + η := by
      have h1 := mul_lt_mul_of_pos_right (Nat.lt_floor_add_one ((target - x₀) / η)) hη_pos
      have heq : (target - x₀) / η * η = target - x₀ := by field_simp [ne_of_gt hη_pos]
      dsimp only [t]; linarith
    by_cases hhalf : x₀ ≤ 1 / 2
    · have htgt : target = 1 / 2 := ite_eq_left hhalf
      rw [htgt] at ht1 ht2
      have hfr : Int.fract (x₀ + (t : ℝ) * η) = x₀ + (t : ℝ) * η :=
        Int.fract_eq_self.mpr ⟨by linarith, by linarith⟩
      rw [hfr, abs_lt]
      constructor <;> linarith
    · have htgt : target = 3 / 2 := ite_eq_right hhalf
      rw [htgt] at ht1 ht2
      have hfr : Int.fract (x₀ + (t : ℝ) * η) = (x₀ + (t : ℝ) * η) - 1 := by
        have hsub : x₀ + (t : ℝ) * η = ((x₀ + (t : ℝ) * η) - 1) + ((1 : ℤ) : ℝ) := by
          push_cast; ring
        conv_lhs => rw [hsub]
        rw [Int.fract_add_intCast]
        exact Int.fract_eq_self.mpr ⟨by linarith, by linarith⟩
      rw [hfr, abs_lt]; constructor <;> linarith
  · set target : ℝ := if 1 / 2 ≤ x₀ then 1 / 2 else -1 / 2
    have hgap_nn : 0 ≤ x₀ - target := by dsimp only [target]; split_ifs <;> linarith
    have hgap_le1 : x₀ - target ≤ 1 := by dsimp only [target]; split_ifs <;> linarith
    set t : ℕ := Nat.floor ((x₀ - target) / η)
    have ht_le : t ≤ T_max := by
      have h1 : (t : ℝ) ≤ (x₀ - target) / η := Nat.floor_le (div_nonneg hgap_nn (le_of_lt hη_pos))
      have h2 : (x₀ - target) / η ≤ 1 / η := div_le_div_of_nonneg_right hgap_le1 (le_of_lt hη_pos)
      have h3 : 1 / η ≤ (Nat.ceil (1 / η) : ℝ) := Nat.le_ceil _
      exact_mod_cast (show (t : ℝ) ≤ (T_max : ℝ) by dsimp only [T_max]; push_cast; linarith)
    refine ⟨M + t * step, by omega, by nlinarith, ?_⟩
    have hfract_eq : Int.fract (((M + t * step : ℕ) : ℝ) * α) = Int.fract (x₀ - (t : ℝ) * η) := by
      set z : ℤ := ⌊(M : ℝ) * α⌋ + (t : ℤ) * z₀
      have hdiff : ((M + t * step : ℕ) : ℝ) * α = (x₀ - (t : ℝ) * η) + (z : ℝ) := by
        have hM : (M : ℝ) * α = x₀ + (⌊(M : ℝ) * α⌋ : ℝ) := by
          dsimp only [x₀]; unfold Int.fract; ring
        dsimp only [z]; push_cast; rw [add_mul, mul_assoc, hbwd]; nth_rw 1 [hM]; ring
      rw [hdiff, Int.fract_add_intCast]
    rw [hfract_eq]
    have ht1 : (t : ℝ) * η ≤ x₀ - target := by
      have h1 := mul_le_mul_of_nonneg_right
        (Nat.floor_le (div_nonneg hgap_nn (le_of_lt hη_pos))) (le_of_lt hη_pos)
      have heq : (x₀ - target) / η * η = x₀ - target := by field_simp [ne_of_gt hη_pos]
      dsimp only [t]; linarith
    have ht2 : x₀ - target < (t : ℝ) * η + η := by
      have h1 := mul_lt_mul_of_pos_right (Nat.lt_floor_add_one ((x₀ - target) / η)) hη_pos
      have heq : (x₀ - target) / η * η = x₀ - target := by field_simp [ne_of_gt hη_pos]
      dsimp only [t]; linarith
    by_cases hhalf : 1 / 2 ≤ x₀
    · have htgt : target = 1 / 2 := ite_eq_left hhalf
      rw [htgt] at ht1 ht2
      have hfr : Int.fract (x₀ - (t : ℝ) * η) = x₀ - (t : ℝ) * η :=
        Int.fract_eq_self.mpr ⟨by linarith, by linarith⟩
      rw [hfr, abs_lt]
      constructor <;> linarith
    · have htgt : target = -1 / 2 := ite_eq_right hhalf
      rw [htgt] at ht1 ht2
      have hfr : Int.fract (x₀ - (t : ℝ) * η) = (x₀ - (t : ℝ) * η) + 1 := by
        have hsub : x₀ - (t : ℝ) * η = ((x₀ - (t : ℝ) * η) + 1) + ((-1 : ℤ) : ℝ) := by
          push_cast; ring
        conv_lhs => rw [hsub]
        rw [Int.fract_add_intCast]
        exact Int.fract_eq_self.mpr ⟨by linarith, by linarith⟩
      rw [hfr, abs_lt]; constructor <;> linarith

/-- For any irrational `α` and any tolerance `ε > 0`, there exists a uniform window length `L_ε`
    such that every interval `[M, M + L_ε]` contains an integer `b` with
    `|Int.fract (b * α) - 1 / 2| < ε`. -/
theorem irrational_fract_half_dense {α : ℝ} (hirr : Irrational α) {ε : ℝ} (hε : 0 < ε) :
    ∃ L_ε : ℕ, ∀ M : ℕ, ∃ b : ℕ, M ≤ b ∧ b ≤ M + L_ε ∧ |Int.fract ((b : ℝ) * α) - 1 / 2| < ε := by
  set δ : ℝ := min ε (1 / 4)
  have hδ : 0 < δ := lt_min hε (by norm_num)
  have hδ_le_ε : δ ≤ ε := min_le_left _ _
  have hδ_le_4 : δ ≤ 1 / 4 := min_le_right _ _
  set K : ℕ := Nat.ceil (1 / δ) + 1
  have hKpos : 0 < K := by dsimp only [K]; omega
  have hKR_pos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hKpos
  have h1K_lt : 1 / (K : ℝ) < δ := by
    have h1 : 1 / δ < (K : ℝ) := by
      have hceil := Nat.le_ceil (1 / δ)
      dsimp only [K]; push_cast; linarith
    have hmul : (K : ℝ) * (1 / (K : ℝ)) < (K : ℝ) * δ := by
      have h1' : (1 : ℝ) < (K : ℝ) * δ := by
        have := mul_lt_mul_of_pos_right h1 hδ
        have heq : 1 / δ * δ = 1 := by field_simp [ne_of_gt hδ]
        linarith
      have heq2 : (K : ℝ) * (1 / (K : ℝ)) = 1 := by field_simp [ne_of_gt hKR_pos]
      linarith
    exact lt_of_mul_lt_mul_left hmul (le_of_lt hKR_pos)
  let bin : Fin (K + 1) → Fin K := fun j =>
    ⟨Nat.floor ((K : ℝ) * Int.fract ((j.val : ℝ) * α)), by
      have hlt : (K : ℝ) * Int.fract ((j.val : ℝ) * α) < (K : ℝ) := by
        have h1 := Int.fract_lt_one ((j.val : ℝ) * α); nlinarith
      have hnn : 0 ≤ (K : ℝ) * Int.fract ((j.val : ℝ) * α) :=
        mul_nonneg (le_of_lt hKR_pos) (Int.fract_nonneg _)
      exact_mod_cast lt_of_le_of_lt (Nat.floor_le hnn) hlt⟩
  have hnot_inj : ¬ Function.Injective bin := by
    intro hinj
    have hcard := Finset.card_image_of_injective (Finset.univ : Finset (Fin (K + 1))) hinj
    have hle : (Finset.univ.image bin).card ≤ (Finset.univ : Finset (Fin K)).card :=
      Finset.card_le_card (Finset.subset_univ _)
    simp at hcard hle; omega
  have hex_pair : ∃ j₁ j₂ : Fin (K + 1), j₁.val < j₂.val ∧ bin j₁ = bin j₂ := by
    by_contra hall
    apply hnot_inj
    intro a b hab
    by_contra hne
    rcases lt_or_gt_of_ne (fun h => hne (Fin.ext h)) with hlt | hgt
    · exact hall ⟨a, b, hlt, hab⟩
    · exact hall ⟨b, a, hgt, hab.symm⟩
  rcases hex_pair with ⟨j₁, j₂, hj12, hbin_eq⟩
  set step : ℕ := j₂.val - j₁.val
  have hstep_pos : 0 < step := by omega
  set f₁ : ℝ := Int.fract ((j₁.val : ℝ) * α)
  set f₂ : ℝ := Int.fract ((j₂.val : ℝ) * α)
  have hf_diff_lt : |f₂ - f₁| < δ := by
    have hfl_eq : Nat.floor ((K : ℝ) * f₁) = Nat.floor ((K : ℝ) * f₂) := congrArg Fin.val hbin_eq
    have h1a := Nat.floor_le (mul_nonneg (le_of_lt hKR_pos) (Int.fract_nonneg ((j₁.val : ℝ) * α)))
    have h1b := Nat.lt_floor_add_one ((K : ℝ) * f₁)
    have h2a := Nat.floor_le (mul_nonneg (le_of_lt hKR_pos) (Int.fract_nonneg ((j₂.val : ℝ) * α)))
    have h2b := Nat.lt_floor_add_one ((K : ℝ) * f₂)
    rw [hfl_eq] at h1a h1b
    have hK_diff : (K : ℝ) * |f₂ - f₁| < 1 := by
      rw [← abs_of_pos hKR_pos, ← abs_mul, abs_lt]
      dsimp only [f₁, f₂] at h1a h1b h2a h2b ⊢
      constructor <;> linarith
    have hlt1 : |f₂ - f₁| < 1 / (K : ℝ) := by
      have : (K : ℝ) * |f₂ - f₁| < (K : ℝ) * (1 / (K : ℝ)) := by
        have heq : (K : ℝ) * (1 / (K : ℝ)) = 1 := by field_simp [ne_of_gt hKR_pos]
        linarith
      exact lt_of_mul_lt_mul_left this (le_of_lt hKR_pos)
    linarith
  have hf_ne : f₁ ≠ f₂ := by
    intro heq
    dsimp only [f₁, f₂] at heq; unfold Int.fract at heq
    have hcast : (step : ℝ) = (j₂.val : ℝ) - (j₁.val : ℝ) := Nat.cast_sub (le_of_lt hj12)
    have hmul : (step : ℝ) * α = ((⌊(j₂.val : ℝ) * α⌋ - ⌊(j₁.val : ℝ) * α⌋ : ℤ) : ℝ) := by
      rw [hcast, sub_mul]; push_cast; linarith
    exact irrational_mul_nat_ne_int hirr hstep_pos _ hmul
  have hstep_rel : (step : ℝ) * α =
      (f₂ - f₁) + ((⌊(j₂.val : ℝ) * α⌋ - ⌊(j₁.val : ℝ) * α⌋ : ℤ) : ℝ) := by
    have hcast : (step : ℝ) = (j₂.val : ℝ) - (j₁.val : ℝ) := Nat.cast_sub (le_of_lt hj12)
    dsimp only [f₁, f₂]; unfold Int.fract; rw [hcast]; push_cast; ring
  rcases lt_or_gt_of_ne hf_ne with hfwd | hbwd
  · exact fract_half_dense_of_small_step hδ_le_ε hδ_le_4 (by linarith : 0 < f₂ - f₁)
      (by rwa [abs_of_pos (by linarith)] at hf_diff_lt) (Or.inl hstep_rel)
  · exact fract_half_dense_of_small_step hδ_le_ε hδ_le_4 (by linarith : 0 < f₁ - f₂)
      (by have : |f₂ - f₁| = f₁ - f₂ := by rw [abs_of_neg (by linarith)]; ring
          linarith) (Or.inr (by linarith))

end RotationSearch


end

end Papers.circle_search
