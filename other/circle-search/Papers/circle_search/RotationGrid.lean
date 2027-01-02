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

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Tactic.FieldSimp
public import Papers.circle_search.RotationRanks
public import Papers.circle_search.BatchCapacity
public import Papers.circle_search.RotationCost

/-!
# RotationGrid

Part of the Lean 4 formalization of `other/circle-search` (Hexagon `2612.05288v1`).
-/

namespace Papers.circle_search

@[expose] public section

/-!
# Interleaved Grid Construction and Gap Bound (Equation (10))

Formalizes the manuscript's interleaved first-round grid of starts `1 + ⌊j N / b⌋` (`0 ≤ j < b`):
1. Exact coverage condition `(N + b - 1) / b ≤ ⌊Nα⌋₊` (`gridBatch_covers`).
2. Equation (10): Unconditional interleaved gap bound
   `EndpointsCoverWithin (batchEndpoints ...) (⌊(N / b) * max({bα}, 1 - {bα})⌋₊ + 4)`
   with `(gridGapNat N b α : ℝ) ≤ (N / b) * max({bα}, 1 - {bα}) + 4`.
3. Finite upper bounds on `D_r(N, α)` (`rotationCost_le_grid` and `rotationCost_le_grid_rpow`).
-/

namespace RotationGrid

open RotationRanks BatchCapacity RotationCost

/-! ## Section 1: Elementary Arithmetic Helpers -/

private lemma nat_mod_eq_of_int_sub_mul {a b N : ℕ} (hN : 0 < N) {K : ℤ}
    (h : (a : ℤ) = (b : ℤ) + K * (N : ℤ)) : a % N = b % N := by
  have ha : N * (a / N) + a % N = a := Nat.div_add_mod a N
  have hb : N * (b / N) + b % N = b := Nat.div_add_mod b N
  have ha_lt : a % N < N := Nat.mod_lt a hN
  have hb_lt : b % N < N := Nat.mod_lt b hN
  have hdiff : ((a % N : ℕ) : ℤ) - ((b % N : ℕ) : ℤ) =
      (N : ℤ) * (((b / N : ℕ) : ℤ) + K - ((a / N : ℕ) : ℤ)) := by
    have haZ : (N : ℤ) * ((a / N : ℕ) : ℤ) + ((a % N : ℕ) : ℤ) = (a : ℤ) := by exact_mod_cast ha
    have hbZ : (N : ℤ) * ((b / N : ℕ) : ℤ) + ((b % N : ℕ) : ℤ) = (b : ℤ) := by exact_mod_cast hb
    linarith
  set M : ℤ := ((b / N : ℕ) : ℤ) + K - ((a / N : ℕ) : ℤ)
  have hNpos : (0 : ℤ) < (N : ℤ) := by omega
  have hM0 : M = 0 := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hneg | hpos
    · have : (N : ℤ) * M ≤ -(N : ℤ) := by nlinarith
      omega
    · have : (N : ℤ) ≤ (N : ℤ) * M := by nlinarith
      omega
  rw [hM0, mul_zero] at hdiff
  omega

private lemma exists_int_mul_add_nat (k : ℤ) {b : ℕ} (hb : 1 ≤ b) :
    ∃ (q : ℤ) (j : ℕ), j < b ∧ k = (b : ℤ) * q + (j : ℤ) := by
  have hbpos : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr hb
  let q : ℤ := ⌊(k : ℝ) / (b : ℝ)⌋
  have hlo : (q : ℝ) ≤ (k : ℝ) / (b : ℝ) := Int.floor_le _
  have hhi : (k : ℝ) / (b : ℝ) < (q : ℝ) + 1 := Int.lt_floor_add_one _
  have hloR : (b : ℝ) * (q : ℝ) ≤ (k : ℝ) := by
    have := mul_le_mul_of_nonneg_left hlo (le_of_lt hbpos)
    rwa [mul_div_cancel₀ _ (ne_of_gt hbpos)] at this
  have hhiR : (k : ℝ) < (b : ℝ) * ((q : ℝ) + 1) := by
    have := mul_lt_mul_of_pos_left hhi hbpos
    rwa [mul_div_cancel₀ _ (ne_of_gt hbpos)] at this
  have hloZ : (b : ℤ) * q ≤ k := by exact_mod_cast hloR
  have hhiZ : k < (b : ℤ) * (q + 1) := by exact_mod_cast hhiR
  have hhiZ' : k < (b : ℤ) * q + (b : ℤ) := by linarith
  refine ⟨q, (k - (b : ℤ) * q).toNat, ?_, ?_⟩
  · omega
  · omega

private lemma nat_div_real_bounds (a : ℕ) {b : ℕ} (hb : 1 ≤ b) :
    ((a / b : ℕ) : ℝ) ≤ (a : ℝ) / (b : ℝ) ∧ (a : ℝ) / (b : ℝ) < ((a / b : ℕ) : ℝ) + 1 := by
  have hdm : b * (a / b) + a % b = a := Nat.div_add_mod a b
  have hrem : a % b < b := Nat.mod_lt a (by omega)
  have hdmR : (b : ℝ) * ((a / b : ℕ) : ℝ) + ((a % b : ℕ) : ℝ) = (a : ℝ) := by exact_mod_cast hdm
  have hrem0 : (0 : ℝ) ≤ ((a % b : ℕ) : ℝ) := Nat.cast_nonneg _
  have hremR : ((a % b : ℕ) : ℝ) < (b : ℝ) := Nat.cast_lt.mpr hrem
  have hbpos : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr hb
  constructor
  · rw [le_div_iff₀ hbpos]; nlinarith
  · rw [div_lt_iff₀ hbpos]; nlinarith

lemma gridStartVal_lt {N b j : ℕ} (_hb : 1 ≤ b) (hbN : b < N) (hj : j < b) :
    1 + (j * N) / b < N := by
  have hdm : b * ((j * N) / b) + (j * N) % b = j * N := Nat.div_add_mod (j * N) b
  have hle : b * ((j * N) / b) ≤ j * N := by omega
  have hmul : (j + 1) * N ≤ b * N := Nat.mul_le_mul_right N hj
  have hstrict : b * ((j * N) / b + 1) < b * N := by nlinarith
  have hlt : (j * N) / b + 1 < N := by
    by_contra hge
    have : b * N ≤ b * ((j * N) / b + 1) := Nat.mul_le_mul_left b (by omega)
    omega
  omega

private lemma nat_sub_le_of_lt_add_one {a k l : ℕ} (h : a < k + l + 1) : a - k ≤ l := by
  omega

private lemma nat_sub_le_of_le {a m k : ℕ} (h : a ≤ k) : a - m ≤ k := by
  omega

private lemma nat_sub_le_comm {a m k : ℕ} (h : a - k ≤ m) : a - m ≤ k := by
  omega

private lemma nat_sub_one_add_lt {r h N c : ℕ}
    (h1 : 1 + h ≤ r) (h2 : r < N) (h3 : N - h ≤ c) : r - (1 + h) < c := by
  omega

private lemma grid_step_le {N b j : ℕ} (hb : 1 ≤ b) :
    ((j + 1) * N) / b - (j * N) / b ≤ (N + b - 1) / b := by
  set q := (j * N) / b
  set rem := (j * N) % b
  set c := (N + b - 1) / b
  have hdm : b * q + rem = j * N := Nat.div_add_mod (j * N) b
  have hrem : rem < b := Nat.mod_lt (j * N) (by omega)
  have hcdm : b * c + (N + b - 1) % b = N + b - 1 := Nat.div_add_mod (N + b - 1) b
  have hcrem : (N + b - 1) % b < b := Nat.mod_lt (N + b - 1) (by omega)
  have hNle : N ≤ b * c := by omega
  have hlt : (j + 1) * N < b * (q + c + 1) := by nlinarith
  have hdiv : ((j + 1) * N) / b < q + c + 1 := by
    have hdm2 := Nat.div_add_mod ((j + 1) * N) b
    by_contra hge
    have : b * (q + c + 1) ≤ b * (((j + 1) * N) / b) := Nat.mul_le_mul_left b (by omega)
    omega
  exact nat_sub_le_of_lt_add_one hdiv

private lemma grid_wrap_le {N b : ℕ} (hb : 1 ≤ b) :
    N - ((b - 1) * N) / b ≤ (N + b - 1) / b := by
  set c := (N + b - 1) / b
  have hcdm : b * c + (N + b - 1) % b = N + b - 1 := Nat.div_add_mod (N + b - 1) b
  have hcrem : (N + b - 1) % b < b := Nat.mod_lt (N + b - 1) (by omega)
  have hNle : N ≤ b * c := by omega
  by_cases hcN : N ≤ c
  · exact nat_sub_le_of_le hcN
  · have hdm2 : b * (((b - 1) * N) / b) + ((b - 1) * N) % b = (b - 1) * N :=
      Nat.div_add_mod ((b - 1) * N) b
    have hrem2 : ((b - 1) * N) % b < b := Nat.mod_lt ((b - 1) * N) (by omega)
    have hb1 : (b - 1) * N + N = b * N := by
      calc (b - 1) * N + N = (b - 1 + 1) * N := by ring
        _ = b * N := by rw [Nat.sub_add_cancel hb]
    have hmul : b * (N - c) ≤ (b - 1) * N := by
      have h1 : b * (N - c) + b * c = b * N := by
        rw [← Nat.mul_add, Nat.sub_add_cancel (by omega)]
      omega
    have hge : N - c ≤ ((b - 1) * N) / b := by
      by_contra hlt
      have : b * (((b - 1) * N) / b + 1) ≤ b * (N - c) := Nat.mul_le_mul_left b (by omega)
      rw [Nat.mul_add, Nat.mul_one] at this
      omega
    exact nat_sub_le_comm hge

/-! ## Section 2: Interleaved Grid Starts and Coverage -/

/-- The `j`-th grid start rank `1 + ⌊j N / b⌋` on `Fin N`. -/
def gridStartRank {N b : ℕ} (hb : 1 ≤ b) (hbN : b < N) (j : Fin b) : Fin N :=
  ⟨1 + (j.val * N) / b, gridStartVal_lt hb hbN j.isLt⟩

/-- First-round batch of `b` rotation tests whose start ranks are `1 + ⌊j N / b⌋`. -/
noncomputable def gridBatch {N b : ℕ} (hb : 1 ≤ b) (hbN : b < N)
    {α : ℝ} (hα : Irrational α) : Fin b → Fin (N - 1) :=
  fun j => Classical.choose
    (testStartRank_surj_nonzero (by omega : 0 < N) hα (gridStartRank hb hbN j)
      (fun h => by
        have hv : 1 + (j.val * N) / b = 0 := by
          simpa [gridStartRank] using congrArg Fin.val h
        rw [Nat.add_comm] at hv
        exact Nat.succ_ne_zero _ hv))

lemma testStartRank_gridBatch {N b : ℕ} (hb : 1 ≤ b) (hbN : b < N)
    {α : ℝ} (hα : Irrational α) (j : Fin b) :
    testStartRank N α (gridBatch hb hbN hα j) = gridStartRank hb hbN j :=
  Classical.choose_spec
    (testStartRank_surj_nonzero (by omega : 0 < N) hα (gridStartRank hb hbN j)
      (fun h => by
        have hv : 1 + (j.val * N) / b = 0 := by
          simpa [gridStartRank] using congrArg Fin.val h
        rw [Nat.add_comm] at hv
        exact Nat.succ_ne_zero _ hv))

/-- Coverage lemma: whenever `(N + b - 1) / b ≤ ⌊Nα⌋₊`, the grid batch covers every rank. -/
theorem gridBatch_covers {N b : ℕ} (hb : 1 ≤ b) (hbN : b < N) {α : ℝ}
    (hα0 : 0 < α) (hαhalf : α < 1 / 2) (hα : Irrational α)
    (hcov : (N + b - 1) / b ≤ ⌊(N : ℝ) * α⌋₊) :
    ∀ r : Fin N, ∃ j : Fin b,
      inCyclicRankArc (testStartRank N α (gridBatch hb hbN hα j))
        (testEndRank N α (gridBatch hb hbN hα j)) r := by
  have hNpos : 0 < N := by omega
  have hsep : ∀ j : Fin b, (N + b - 1) / b ≤
      cyclicRankDist (testStartRank N α (gridBatch hb hbN hα j))
        (testEndRank N α (gridBatch hb hbN hα j)) := by
    intro j
    exact le_trans hcov (natFloor_le_testCellCount_and_compl hNpos hα0 hαhalf hα _).2.2.1
  intro r
  by_cases hr0 : r.val = 0
  · let j : Fin b := ⟨b - 1, by omega⟩
    refine ⟨j, (inCyclicRankArc_iff_exists_offset _ _ r).mpr ?_⟩
    rw [testStartRank_gridBatch]
    let k := N - (gridStartRank hb hbN j).val
    have hk_lt : k < (N + b - 1) / b := by
      have hw := grid_wrap_le (N := N) hb
      have hltN : (gridStartRank hb hbN j).val < N := (gridStartRank hb hbN j).isLt
      dsimp only [k, gridStartRank, j] at *
      omega
    refine ⟨k, lt_of_lt_of_le hk_lt ?_, ?_⟩
    · rw [← testStartRank_gridBatch hb hbN hα j]; exact hsep j
    · have hltN : (gridStartRank hb hbN j).val < N := (gridStartRank hb hbN j).isLt
      have hsum : (gridStartRank hb hbN j).val + k = N := by dsimp only [k]; omega
      rw [hsum, Nat.mod_self, hr0]
  · let S : Finset (Fin b) :=
      Finset.univ.filter (fun j : Fin b => (gridStartRank hb hbN j).val ≤ r.val)
    have h0S : (⟨0, by omega⟩ : Fin b) ∈ S := by
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      change 1 + (0 * N) / b ≤ r.val
      simp only [Nat.zero_mul, Nat.zero_div, Nat.add_zero]
      omega
    have hSne : S.Nonempty := ⟨⟨0, by omega⟩, h0S⟩
    let j : Fin b := S.max' hSne
    have hjle : (gridStartRank hb hbN j).val ≤ r.val :=
      (Finset.mem_filter.mp (Finset.max'_mem S hSne)).2
    refine ⟨j, (inCyclicRankArc_iff_exists_offset _ _ r).mpr ?_⟩
    rw [testStartRank_gridBatch]
    let k := r.val - (gridStartRank hb hbN j).val
    have hk_lt : k < (N + b - 1) / b := by
      by_cases hlast : j.val + 1 < b
      · let j' : Fin b := ⟨j.val + 1, hlast⟩
        have hj'not : j' ∉ S := by
          intro hmem
          have hle := Finset.le_max' S j' hmem
          rw [Fin.le_def] at hle
          change j.val + 1 ≤ j.val at hle
          omega
        have hr_lt : r.val < (gridStartRank hb hbN j').val := by
          by_contra hge
          exact hj'not (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩)
        have hstep := grid_step_le (N := N) (j := j.val) hb
        dsimp only [k, gridStartRank, j'] at *
        omega
      · have hjval : j.val = b - 1 := by omega
        have hjle' : 1 + ((b - 1) * N) / b ≤ r.val := by
          have htmp : 1 + (j.val * N) / b ≤ r.val := hjle
          rwa [hjval] at htmp
        have hw := grid_wrap_le (N := N) hb
        have hrlt : r.val < N := r.isLt
        change r.val - (1 + (j.val * N) / b) < (N + b - 1) / b
        rw [hjval]
        exact nat_sub_one_add_lt hjle' hrlt hw
    refine ⟨k, lt_of_lt_of_le hk_lt ?_, ?_⟩
    · rw [← testStartRank_gridBatch hb hbN hα j]; exact hsep j
    · have hsum : (gridStartRank hb hbN j).val + k = r.val := by dsimp only [k]; omega
      rw [hsum, Nat.mod_eq_of_lt r.isLt]

/-! ## Section 3: Interleaved Grid Gap Bound — Equation (10) -/

/-- The manuscript's Eq. (10) interleaved-grid gap bound `(N / b) * max({bα}, 1 - {bα}) + 4`. -/
noncomputable def gridGapReal (N b : ℕ) (α : ℝ) : ℝ :=
  ((N : ℝ) / (b : ℝ)) * max (Int.fract ((b : ℝ) * α)) (1 - Int.fract ((b : ℝ) * α)) + 4

/-- Integer gap bound `⌊(N / b) * max({bα}, 1 - {bα})⌋₊ + 4`. -/
noncomputable def gridGapNat (N b : ℕ) (α : ℝ) : ℕ :=
  ⌊((N : ℝ) / (b : ℝ)) * max (Int.fract ((b : ℝ) * α)) (1 - Int.fract ((b : ℝ) * α))⌋₊ + 4

theorem gridGapNat_cast_le (N b : ℕ) (α : ℝ) :
    (gridGapNat N b α : ℝ) ≤ gridGapReal N b α := by
  unfold gridGapNat gridGapReal
  have hθ0 : (0 : ℝ) ≤ Int.fract ((b : ℝ) * α) := by
    change 0 ≤ (b : ℝ) * α - (⌊(b : ℝ) * α⌋ : ℝ)
    linarith [Int.floor_le ((b : ℝ) * α)]
  have hG0 : (0 : ℝ) ≤ max (Int.fract ((b : ℝ) * α)) (1 - Int.fract ((b : ℝ) * α)) :=
    le_trans hθ0 (le_max_left _ _)
  have hnonneg : (0 : ℝ) ≤ ((N : ℝ) / (b : ℝ)) *
      max (Int.fract ((b : ℝ) * α)) (1 - Int.fract ((b : ℝ) * α)) :=
    mul_nonneg (div_nonneg (Nat.cast_nonneg N) (Nat.cast_nonneg b)) hG0
  push_cast
  linarith [Nat.floor_le hnonneg]

/-- Equation (10): Every rank lies within forward cyclic distance `< gridGapNat N b α`
(bounded above by `(N / b) * max({bα}, 1 - {bα}) + 4`) of an endpoint of `gridBatch`. -/
theorem gridBatch_endpointsCoverWithin {N b : ℕ} (hb : 1 ≤ b) (hbN : b < N) {α : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hα : Irrational α) :
    EndpointsCoverWithin (batchEndpoints N α (gridBatch hb hbN hα)) (gridGapNat N b α) := by
  have hNpos : 0 < N := by omega
  have hbpos : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr hb
  have hNposR : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hNpos
  set θ : ℝ := Int.fract ((b : ℝ) * α)
  set G : ℝ := max θ (1 - θ)
  set step : ℝ := (N : ℝ) / (b : ℝ)
  have hstep_pos : 0 < step := div_pos hNposR hbpos
  have hθ_def : θ = (b : ℝ) * α - (⌊(b : ℝ) * α⌋ : ℝ) := rfl
  have hθ0 : 0 ≤ θ := by linarith [Int.floor_le ((b : ℝ) * α)]
  have hθ1 : θ < 1 := by linarith [Int.lt_floor_add_one ((b : ℝ) * α)]
  have hG_ge_θ : θ ≤ G := le_max_left _ _
  have hG_ge_sub : 1 - θ ≤ G := le_max_right _ _
  intro x
  set Z : ℝ := (x.val : ℝ) - 2
  set z : ℝ := Z / step
  set k : ℤ := ⌊z⌋
  have hk_le : (k : ℝ) ≤ z := Int.floor_le z
  have hz_lt : z < (k : ℝ) + 1 := Int.lt_floor_add_one z
  have hz_mul : z * step = Z := div_mul_cancel₀ Z (ne_of_gt hstep_pos)
  rcases lt_or_ge z ((k : ℝ) + θ) with hlt | hge
  · -- Case 1: Ideal start point `p = k * step` lies in `(Z - step * G, Z]`.
    rcases exists_int_mul_add_nat k hb with ⟨q, j, hj, hk_eq⟩
    let jFin : Fin b := ⟨j, hj⟩
    let ep : Fin N := testStartRank N α (gridBatch hb hbN hα jFin)
    have hep_mem : ep ∈ batchEndpoints N α (gridBatch hb hbN hα) :=
      Finset.mem_union_left _ (Finset.mem_image.mpr ⟨jFin, Finset.mem_univ _, rfl⟩)
    have hep_val : ep.val = 1 + (j * N) / b := by
      dsimp only [ep]
      rw [testStartRank_gridBatch]
      rfl
    set p : ℝ := (k : ℝ) * step
    have hp_eq : p = (q : ℝ) * (N : ℝ) + ((j * N : ℕ) : ℝ) / (b : ℝ) := by
      have hkR : (k : ℝ) = (b : ℝ) * (q : ℝ) + (j : ℝ) := by exact_mod_cast hk_eq
      dsimp only [p, step]
      rw [hkR]
      push_cast
      field_simp [ne_of_gt hbpos]
    have hp_le : p ≤ Z := by nlinarith
    have hp_gt : Z - step * G < p := by nlinarith
    set A : ℤ := q * (N : ℤ) + (ep.val : ℤ)
    have hdiv := nat_div_real_bounds (j * N) hb
    have hA_diff : (0 : ℝ) < (A : ℝ) - p ∧ (A : ℝ) - p ≤ 1 := by
      have hAR : (A : ℝ) = (q : ℝ) * (N : ℝ) + 1 + (((j * N) / b : ℕ) : ℝ) := by
        have h1 : (A : ℝ) = (q : ℝ) * (N : ℝ) + (ep.val : ℝ) := by
          dsimp only [A]
          generalize ep.val = t
          push_cast
          ring
        rw [h1, hep_val, Nat.cast_add, Nat.cast_one]
        ring
      rw [hAR, hp_eq]
      constructor <;> linarith
    have hA_le_x : A ≤ (x.val : ℤ) := by
      have : (A : ℝ) ≤ (x.val : ℝ) := by linarith
      exact_mod_cast this
    set u : ℕ := ((x.val : ℤ) - A).toNat
    have huZ : (u : ℤ) = (x.val : ℤ) - A := by omega
    have huR : (u : ℝ) = (x.val : ℝ) - (A : ℝ) := by exact_mod_cast huZ
    have hu_lt : u < gridGapNat N b α := by
      have hfl : step * G < (⌊step * G⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one (step * G)
      have hltR : (u : ℝ) < (gridGapNat N b α : ℝ) := by
        unfold gridGapNat
        push_cast
        linarith
      exact Nat.cast_lt.mp hltR
    refine ⟨ep, hep_mem, u, hu_lt, ?_⟩
    have hmod := nat_mod_eq_of_int_sub_mul hNpos (a := x.val) (b := ep.val + u) (K := q) (by
      push_cast
      dsimp only [A] at huZ
      linarith)
    rwa [Nat.mod_eq_of_lt x.isLt] at hmod
  -- Case 2: Ideal end point `p = (k + θ) * step = (k - ⌊bα⌋) * step + Nα` lies in `(Z - step * G,
  -- Z]`.
  · set m : ℤ := ⌊(b : ℝ) * α⌋
    set k' : ℤ := k - m
    rcases exists_int_mul_add_nat k' hb with ⟨q, j, hj, hk'_eq⟩
    let jFin : Fin b := ⟨j, hj⟩
    let i : Fin (N - 1) := gridBatch hb hbN hα jFin
    let ep : Fin N := testEndRank N α i
    have hep_mem : ep ∈ batchEndpoints N α (gridBatch hb hbN hα) :=
      Finset.mem_union_right _ (Finset.mem_image.mpr ⟨jFin, Finset.mem_univ _, rfl⟩)
    set d : ℕ := testCellCount N α hα i
    have hs_val : (testStartRank N α i).val = 1 + (j * N) / b := by
      dsimp only [i]
      rw [testStartRank_gridBatch]
      rfl
    have he_mod : ep.val = (1 + (j * N) / b + d) % N := by
      dsimp only [ep, d]
      rw [testEndRank_val_eq_add_testCellCount_mod N hα0 hα1 hα i, hs_val]
    set p : ℝ := ((k : ℝ) + θ) * step
    have hp_eq : p = (q : ℝ) * (N : ℝ) + ((j * N : ℕ) : ℝ) / (b : ℝ) + (N : ℝ) * α := by
      have hk'R : (k' : ℝ) = (b : ℝ) * (q : ℝ) + (j : ℝ) := by exact_mod_cast hk'_eq
      have hkm : (k : ℝ) + θ = (k' : ℝ) + (b : ℝ) * α := by
        dsimp only [k', m]
        push_cast
        linarith
      dsimp only [p, step]
      rw [hkm, hk'R]
      push_cast
      field_simp [ne_of_gt hbpos]
    have hp_le : p ≤ Z := by nlinarith
    have hp_gt : Z - step * G < p := by nlinarith
    set A : ℤ := q * (N : ℤ) + ((1 + (j * N) / b + d : ℕ) : ℤ)
    have hdiv := nat_div_real_bounds (j * N) hb
    have hd_diff : (-1 : ℝ) < (d : ℝ) - (N : ℝ) * α ∧ (d : ℝ) - (N : ℝ) * α ≤ 1 := by
      rcases testCellCount_mem_intFloor_pair N hα0 hα1 hα i with h1 | h2
      · have hdR : (d : ℝ) = (⌊(N : ℝ) * α⌋ : ℝ) := by exact_mod_cast h1
        rw [hdR]
        constructor
        · linarith [Int.lt_floor_add_one ((N : ℝ) * α)]
        · linarith [Int.floor_le ((N : ℝ) * α)]
      · have hdR : (d : ℝ) = (⌊(N : ℝ) * α⌋ : ℝ) + 1 := by exact_mod_cast h2
        rw [hdR]
        constructor
        · linarith [Int.lt_floor_add_one ((N : ℝ) * α)]
        · linarith [Int.floor_le ((N : ℝ) * α)]
    have hA_diff : (-1 : ℝ) < (A : ℝ) - p ∧ (A : ℝ) - p ≤ 2 := by
      have hAR : (A : ℝ) = (q : ℝ) * (N : ℝ) + 1 + (((j * N) / b : ℕ) : ℝ) + (d : ℝ) := by
        have h1 : (A : ℝ) = (q : ℝ) * (N : ℝ) + ((1 + (j * N) / b + d : ℕ) : ℝ) := by
          dsimp only [A]
          generalize (1 + (j * N) / b + d : ℕ) = t
          push_cast
          ring
        rw [h1, Nat.cast_add, Nat.cast_add, Nat.cast_one]
        ring
      rw [hAR, hp_eq]
      constructor <;> linarith
    have hA_le_x : A ≤ (x.val : ℤ) := by
      have : (A : ℝ) ≤ (x.val : ℝ) := by linarith
      exact_mod_cast this
    set u : ℕ := ((x.val : ℤ) - A).toNat
    have huZ : (u : ℤ) = (x.val : ℤ) - A := by omega
    have huR : (u : ℝ) = (x.val : ℝ) - (A : ℝ) := by exact_mod_cast huZ
    have hu_lt : u < gridGapNat N b α := by
      have hfl : step * G < (⌊step * G⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one (step * G)
      have hltR : (u : ℝ) < (gridGapNat N b α : ℝ) := by
        unfold gridGapNat
        push_cast
        linarith
      exact Nat.cast_lt.mp hltR
    refine ⟨ep, hep_mem, u, hu_lt, ?_⟩
    have hdm : N * ((1 + (j * N) / b + d) / N) + ep.val = 1 + (j * N) / b + d := by
      rw [he_mod]; exact Nat.div_add_mod _ N
    have hdmZ : (N : ℤ) * (((1 + (j * N) / b + d) / N : ℕ) : ℤ) + (ep.val : ℤ) =
        ((1 + (j * N) / b + d : ℕ) : ℤ) := by exact_mod_cast hdm
    have hmod := nat_mod_eq_of_int_sub_mul hNpos (a := x.val) (b := ep.val + u)
      (K := q + (((1 + (j * N) / b + d) / N : ℕ) : ℤ)) (by
        have hadd : ((ep.val + u : ℕ) : ℤ) = (ep.val : ℤ) + (u : ℤ) := by push_cast; rfl
        rw [hadd, huZ]
        dsimp only [A]
        rw [← hdmZ]
        ring)
    rwa [Nat.mod_eq_of_lt x.isLt] at hmod

/-! ## Section 4: Finite Interleaved-Grid Upper Bounds on `D_r(N, α)` -/

theorem pow_succ_le_capacity (u k : ℕ) :
    (k + 1) ^ u ≤ BatchCapacity.capacity u (u * k) := by
  have h := BatchCapacity.prod_le_capacity (r := u) (d := u * k) (fun _ => k) (by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul])
  simpa [Finset.prod_const, Finset.card_univ, Fintype.card_fin] using h

theorem rotationCost_le_grid {N b u s : ℕ} (hN : 2 ≤ N) (hb : 1 ≤ b) (hbN : b < N) {α : ℝ}
    (hα0 : 0 < α) (hαhalf : α < 1 / 2) (hα : Irrational α)
    (hcov : (N + b - 1) / b ≤ ⌊(N : ℝ) * α⌋₊)
    (hgap : gridGapNat N b α ≤ ⌊(N : ℝ) * α⌋₊ + 1)
    (hcap : gridGapNat N b α ≤ BatchCapacity.capacity u s) :
    rotationCost (u + 1) N α ≤ b + s :=
  rotationCost_le_of_covering_batch hN hα0 hαhalf hα (gridBatch hb hbN hα)
    (gridBatch_covers hb hbN hα0 hαhalf hα hcov)
    (gridBatch_endpointsCoverWithin hb hbN hα0 (by linarith) hα)
    hgap hcap

/-- Finite real-valued upper bound from balanced subdivision of the interleaved grid:
`D_{u+1}(N, α) ≤ b + u * (gridGapReal N b α)^(1 / u)`. -/
theorem rotationCost_le_grid_rpow {N b u : ℕ} (hN : 2 ≤ N) (hu : 1 ≤ u)
    (hb : 1 ≤ b) (hbN : b < N) {α : ℝ}
    (hα0 : 0 < α) (hαhalf : α < 1 / 2) (hα : Irrational α)
    (hcov : (N + b - 1) / b ≤ ⌊(N : ℝ) * α⌋₊)
    (hgap : gridGapNat N b α ≤ ⌊(N : ℝ) * α⌋₊ + 1) :
    (rotationCost (u + 1) N α : ℝ) ≤
      (b : ℝ) + (u : ℝ) * (gridGapReal N b α) ^ (1 / (u : ℝ)) := by
  set L := gridGapNat N b α
  have hL_pos : 1 ≤ L := by unfold L gridGapNat; omega
  have hL_ge1 : (1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL_pos
  have hu_pos : (0 : ℝ) < (u : ℝ) := Nat.cast_pos.mpr hu
  have hu_ne : (u : ℝ) ≠ 0 := ne_of_gt hu_pos
  set x : ℝ := (L : ℝ) ^ (1 / (u : ℝ))
  have hx_ge1 : 1 ≤ x := by
    have :=
      Real.rpow_le_rpow (by norm_num : (0 : ℝ) ≤ 1) hL_ge1 (by positivity : (0 : ℝ) ≤ 1 / (u : ℝ))
    simpa [x] using this
  have hx0 : 0 ≤ x := by linarith
  set c : ℕ := ⌈x⌉₊
  have hc_ge1 : 1 ≤ c := by
    have : (1 : ℝ) ≤ (c : ℝ) := le_trans hx_ge1 (Nat.le_ceil x)
    simpa using this
  set k : ℕ := c - 1
  have hk1 : k + 1 = c := Nat.sub_add_cancel hc_ge1
  have hL_le_pow : L ≤ (k + 1) ^ u := by
    have hpow : (L : ℝ) ≤ ((k + 1 : ℕ) : ℝ) ^ u := by
      have hx_pow : x ^ u = (L : ℝ) := by
        dsimp only [x]
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith),
          one_div_mul_cancel hu_ne, Real.rpow_one]
      rw [← hx_pow, hk1]
      exact pow_le_pow_left₀ hx0 (Nat.le_ceil x) u
    rw [← Nat.cast_pow] at hpow
    exact Nat.cast_le.mp hpow
  have hcost_nat : rotationCost (u + 1) N α ≤ b + u * k :=
    rotationCost_le_grid hN hb hbN hα0 hαhalf hα hcov hgap
      (le_trans hL_le_pow (pow_succ_le_capacity u k))
  have hk_le_x : (k : ℝ) ≤ x := by
    have hceil_lt : (c : ℝ) < x + 1 := Nat.ceil_lt_add_one hx0
    have hkR : (k : ℝ) + 1 = (c : ℝ) := by exact_mod_cast hk1
    linarith
  have hx_le : x ≤ (gridGapReal N b α) ^ (1 / (u : ℝ)) :=
    Real.rpow_le_rpow (by linarith) (gridGapNat_cast_le N b α) (by positivity)
  have hcostR : (rotationCost (u + 1) N α : ℝ) ≤ (b : ℝ) + (u : ℝ) * (k : ℝ) := by
    exact_mod_cast hcost_nat
  calc (rotationCost (u + 1) N α : ℝ)
      ≤ (b : ℝ) + (u : ℝ) * (k : ℝ) := hcostR
    _ ≤ (b : ℝ) + (u : ℝ) * x := by nlinarith
    _ ≤ (b : ℝ) + (u : ℝ) * (gridGapReal N b α) ^ (1 / (u : ℝ)) := by nlinarith

end RotationGrid

end

end Papers.circle_search
