module

/-
Copyright (c) 2026 Ahmed Bou-Rabee, Samuil Petkov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ahmed Bou-Rabee, Samuil Petkov
-/

/- Source paper attribution (adapted work):
Foundational lattice, bond percolation, ergodicity, and Abelian sandpile definitions
and lemmas adapted from Ahmed Bou-Rabee, "The sandpile on the supercritical percolation
cluster" (Apache-2.0),
https://github.com/nitromannitol/Sandpile-Percolation-Ball/tree/bdd562e88db5bf18f57a774aa02834962936cec7,
for the standalone formalization of Samuil Petkov, "Explicit Density Bounds for a
Single-Source Sandpile on the Infinite Percolation Cluster",
Hexagon 2612.02621v1 (2026), https://hexagonmath.org/2612.02621v1, CC BY 4.0.
-/

public import Papers.sandpile_density.Foundations.PercolationLocal
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
public import Mathlib.MeasureTheory.Group.Integral

/-!
# Lattice sums against densities in triadic cubes

Let `V ⊆ ℤ^d` and `θ ∈ ℝ`. Suppose that the density `|V ∩ □_m(3^m k)| / 3^{dm}` of `V` in the
triadic cubes of level `m` tends to `θ` as `m → ∞`, uniformly over the cubes whose center
satisfies `|3^m k|_∞ ≤ K 9^m`, for every `K` (`HasTriadicDensity V θ`). Then for every continuous
compactly supported `φ`, uniformly over centers `|c| ≤ C s`,
`s^{-d} ∑_{x ∈ V} φ((x - c) / s) → θ ∫ φ` as `s → ∞`.

For a scale `s` choose `m` with `9^m ≤ s < 9^{m+1}`, so that the triadic cubes of level `m` have
side `3^m ≤ s^{1/2}`. On each cube, `φ((x - c)/s)` is replaced by its value at the center of the
cube, the number of points of `V` in the cube by `θ 3^{dm}`, and the result by the integral of
`θ φ((y - c)/s)` over the box of volume `3^{dm}` centered at the same point. The total error is
controlled in `abs_finsum_sub_integral_le`.

The same holds for the number of points of `V` in a ball `B(X, r)`, rescaled: the indicator of the
ball is squeezed between two continuous radial functions whose integrals differ by little.
-/

namespace Papers.sandpile_density

@[expose] public section

open MeasureTheory Filter Topology

namespace SandpileBall

variable {d : ℕ}

/-- The point of `ℝ^d` with the same coordinates as a vertex `x`, in the space `Fin d → ℝ` with
the sup norm. -/
def siteVec (x : Site d) : Fin d → ℝ := fun i => (x i : ℝ)

@[simp]
lemma siteVec_apply (x : Site d) (i : Fin d) : siteVec x i = (x i : ℝ) := rfl

lemma toEuclidean_eq_toLp_siteVec (x : Site d) : toEuclidean x = WithLp.toLp 2 (siteVec x) := rfl

/-! ### The tiling of `ℤ^d` by triadic cubes -/

/-- The half side `(3^m - 1)/2` of the triadic cube `□_m`; the side is `3^m = 2h + 1`. -/
def triadicHalf (m : ℕ) : ℤ := ((3 : ℤ) ^ m - 1) / 2

lemma two_mul_triadicHalf_add_one (m : ℕ) : 2 * triadicHalf m + 1 = 3 ^ m := by
  obtain ⟨k, hk⟩ := (by decide : Odd (3 : ℤ)).pow (n := m)
  rw [triadicHalf, hk]
  omega

lemma triadicHalf_nonneg (m : ℕ) : 0 ≤ triadicHalf m := by
  have h := two_mul_triadicHalf_add_one m
  have h3 : (1 : ℤ) ≤ 3 ^ m := one_le_pow₀ (by norm_num)
  omega

/-- The triadic cube `□_m(z)` as a finset. -/
def triadicCubeFinset (m : ℕ) (z : Site d) : Finset (Site d) :=
  Fintype.piFinset fun i => Finset.Icc (z i - triadicHalf m) (z i + triadicHalf m)

lemma mem_triadicCubeFinset {m : ℕ} {z x : Site d} :
    x ∈ triadicCubeFinset m z ↔ x ∈ triadicCube m z := by
  have h := two_mul_triadicHalf_add_one m
  simp only [triadicCubeFinset, Fintype.mem_piFinset, Finset.mem_Icc, triadicCube,
    Set.mem_ofPred_eq]
  refine forall_congr' fun i => ?_
  generalize (3 : ℤ) ^ m = a at h
  rcases abs_cases (x i - z i) with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ <;> rw [h₁] <;> omega

@[simp]
lemma coe_triadicCubeFinset (m : ℕ) (z : Site d) :
    (triadicCubeFinset m z : Set (Site d)) = triadicCube m z :=
  Set.ext fun _ => mem_triadicCubeFinset

lemma card_triadicCubeFinset (m : ℕ) (z : Site d) :
    (triadicCubeFinset m z).card = 3 ^ (d * m) := by
  have h := two_mul_triadicHalf_add_one m
  simp only [triadicCubeFinset, Fintype.card_piFinset, Int.card_Icc]
  have h'' : ∀ i : Fin d, (z i + triadicHalf m + 1 - (z i - triadicHalf m)).toNat = 3 ^ m := by
    intro i
    have : z i + triadicHalf m + 1 - (z i - triadicHalf m) = ((3 ^ m : ℕ) : ℤ) := by
      push_cast
      omega
    rw [this, Int.toNat_natCast]
  simp only [h'', Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← pow_mul, mul_comm m]

/-- The number of points of `V` in `□_m(z)`, as a sum over the cube. -/
lemma ncard_inter_triadicCube_eq_sum (V : Set (Site d)) (m : ℕ) (z : Site d) :
    ((V ∩ triadicCube m z).ncard : ℝ) = ∑ x ∈ triadicCubeFinset m z, V.indicator 1 x := by
  classical
  have hset : V ∩ triadicCube m z = ↑((triadicCubeFinset m z).filter (· ∈ V)) := by
    ext x
    simp [mem_triadicCubeFinset, and_comm]
  rw [hset, Set.ncard_coe_finset, Finset.card_filter, Nat.cast_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  by_cases hx : x ∈ V <;> simp [hx]

/-- Every integer is within `(3^m - 1)/2` of a multiple of `3^m`. -/
lemma exists_abs_sub_three_pow_mul_le (n : ℤ) (m : ℕ) :
    ∃ k : ℤ, |n - 3 ^ m * k| ≤ triadicHalf m := by
  have h := two_mul_triadicHalf_add_one m
  have hpos : (0 : ℤ) < 3 ^ m := by positivity
  refine ⟨(n + triadicHalf m) / 3 ^ m, ?_⟩
  have h₁ := Int.emod_add_mul_ediv (n + triadicHalf m) (3 ^ m)
  have h₂ := Int.emod_nonneg (n + triadicHalf m) hpos.ne'
  have h₃ := Int.emod_lt_of_pos (n + triadicHalf m) hpos
  rw [abs_le]
  constructor <;> linarith

/-- A vertex `x` with `|x|_∞ + 3^m ≤ N 3^m` lies in a triadic cube `□_m(3^m k)` with
`|k|_∞ ≤ N`. -/
lemma exists_mem_triadicCube {m N : ℕ} {x : Site d}
    (hx : ∀ i, |x i| + 3 ^ m ≤ N * 3 ^ m) :
    ∃ k : Site d, (∀ i, |k i| ≤ N) ∧ x ∈ triadicCube m (fun i => 3 ^ m * k i) := by
  choose k hk using fun i => exists_abs_sub_three_pow_mul_le (x i) m
  have h := two_mul_triadicHalf_add_one m
  have hpos : (0 : ℤ) < 3 ^ m := by positivity
  refine ⟨k, fun i => ?_, fun i => ?_⟩
  swap
  · change 2 * |x i - 3 ^ m * k i| < 3 ^ m
    have := hk i
    omega
  have h₁ := abs_sub_abs_le_abs_sub (3 ^ m * k i) (x i)
  rw [abs_sub_comm, abs_mul, abs_of_pos hpos] at h₁
  have h₂ := hk i
  have h₃ := hx i
  have h₄ := triadicHalf_nonneg m
  refine le_of_mul_le_mul_left (a := (3 : ℤ) ^ m) ?_ hpos
  linarith

lemma disjoint_triadicCubeFinset {m : ℕ} {k k' : Site d} (h : k ≠ k') :
    Disjoint (triadicCubeFinset m fun i => 3 ^ m * k i)
      (triadicCubeFinset m fun i => 3 ^ m * k' i) := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 h
  rw [Finset.disjoint_left]
  intro x hx hx'
  rw [mem_triadicCubeFinset] at hx hx'
  have h₁ := hx i
  have h₂ := hx' i
  have hpos : (0 : ℤ) < 3 ^ m := by positivity
  have h₃ := abs_sub_le (3 ^ m * k i) (x i) (3 ^ m * k' i)
  rw [← mul_sub, abs_mul, abs_of_pos hpos, abs_sub_comm (3 ^ m * k i)] at h₃
  have h₄ : (3 : ℤ) ^ m * 1 ≤ 3 ^ m * |k i - k' i| :=
    mul_le_mul_of_nonneg_left (Int.one_le_abs (sub_ne_zero.2 hi)) hpos.le
  linarith

/-! ### The tiling of `ℝ^d` by boxes -/

/-- The box `3^m k + [-3^m/2, 3^m/2)^d` of `ℝ^d`; for `k ∈ ℤ^d` these boxes tile `ℝ^d`. -/
noncomputable def triadicBox (m : ℕ) (k : Site d) : Set (Fin d → ℝ) :=
  Set.univ.pi fun i => Set.Ico ((3 : ℝ) ^ m * k i - 3 ^ m / 2) (3 ^ m * k i + 3 ^ m / 2)

lemma measurableSet_triadicBox (m : ℕ) (k : Site d) : MeasurableSet (triadicBox m k) :=
  MeasurableSet.univ_pi fun _ => measurableSet_Ico

lemma volume_triadicBox (m : ℕ) (k : Site d) :
    volume (triadicBox m k) = ENNReal.ofReal (3 ^ (d * m)) := by
  rw [triadicBox, Real.volume_pi_Ico]
  have h : ∀ i : Fin d, (3 : ℝ) ^ m * k i + 3 ^ m / 2 - (3 ^ m * k i - 3 ^ m / 2) = 3 ^ m :=
    fun i => by ring
  simp only [h, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [← ENNReal.ofReal_pow (by positivity), ← pow_mul, mul_comm m]

lemma measureReal_triadicBox (m : ℕ) (k : Site d) :
    volume.real (triadicBox m k) = 3 ^ (d * m) := by
  rw [measureReal_def, volume_triadicBox, ENNReal.toReal_ofReal (by positivity)]

lemma disjoint_triadicBox {m : ℕ} {k k' : Site d} (h : k ≠ k') :
    Disjoint (triadicBox m k) (triadicBox m k') := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 h
  rw [Set.disjoint_left]
  intro y hy hy'
  have h₁ := hy i (Set.mem_univ i)
  have h₂ := hy' i (Set.mem_univ i)
  simp only [Set.mem_Ico] at h₁ h₂
  have hpos : (0 : ℝ) < 3 ^ m := by positivity
  have h₃ : (3 : ℝ) ^ m * ((k i - k' i : ℤ) : ℝ) < 3 ^ m * 1 := by push_cast; linarith
  have h₄ : (3 : ℝ) ^ m * ((k' i - k i : ℤ) : ℝ) < 3 ^ m * 1 := by push_cast; linarith
  have h₅ : k i - k' i < 1 := by exact_mod_cast lt_of_mul_lt_mul_left h₃ hpos.le
  have h₆ : k' i - k i < 1 := by exact_mod_cast lt_of_mul_lt_mul_left h₄ hpos.le
  omega

lemma mul_floor_le_and_lt {L : ℝ} (hL : 0 < L) (y : ℝ) :
    L * ⌊y / L + 1 / 2⌋ ≤ y + L / 2 ∧ y + L / 2 < L * ⌊y / L + 1 / 2⌋ + L := by
  have h₁ := mul_le_mul_of_nonneg_left (Int.floor_le (y / L + 1 / 2)) hL.le
  have h₂ := mul_lt_mul_of_pos_left (Int.lt_floor_add_one (y / L + 1 / 2)) hL
  have e : L * (y / L + 1 / 2) = y + L / 2 := by field_simp
  rw [e] at h₁ h₂
  rw [mul_add, mul_one] at h₂
  exact ⟨h₁, h₂⟩

/-- A point `y` with `|y|_∞ + 3^m ≤ N 3^m` lies in a box of index `k` with `|k|_∞ ≤ N`. -/
lemma exists_mem_triadicBox {m N : ℕ} {y : Fin d → ℝ} (hy : ∀ i, |y i| + 3 ^ m ≤ N * 3 ^ m) :
    ∃ k : Site d, (∀ i, |k i| ≤ N) ∧ y ∈ triadicBox m k := by
  have hpos : (0 : ℝ) < 3 ^ m := by positivity
  refine ⟨fun i => ⌊y i / 3 ^ m + 1 / 2⌋, fun i => ?_, fun i _ => ?_⟩
  · obtain ⟨h₁, h₂⟩ := mul_floor_le_and_lt hpos (y i)
    have h₅ := hy i
    have h₆ := le_abs_self (y i)
    have h₇ := neg_abs_le (y i)
    rw [abs_le]
    constructor
    · have : (-(N : ℝ)) < ⌊y i / 3 ^ m + 1 / 2⌋ := by
        refine lt_of_mul_lt_mul_left (a := (3 : ℝ) ^ m) ?_ hpos.le
        linarith
      exact_mod_cast this.le
    · have : (⌊y i / 3 ^ m + 1 / 2⌋ : ℝ) ≤ N := by
        refine le_of_mul_le_mul_left ?_ hpos
        linarith
      exact_mod_cast this
  · obtain ⟨h₁, h₂⟩ := mul_floor_le_and_lt hpos (y i)
    simp only [Set.mem_Ico]
    constructor <;> linarith

/-! ### The estimate at one scale -/

/-- The contribution of one cell: the cube `□_m(3^m k)` for the lattice sum, the box of index
`k` for the integral. -/
lemma abs_sum_triadicCube_sub_integral_le (V : Set (Site d)) (θ : ℝ) {G : (Fin d → ℝ) → ℝ}
    (hG : Integrable G) {m : ℕ} {η δ M : ℝ}
    (hosc : ∀ y z, (∀ i, |y i - z i| ≤ 3 ^ m) → |G y - G z| ≤ η)
    (hM : ∀ y, |G y| ≤ M) {k : Site d}
    (hk : |((V ∩ triadicCube m (fun i => 3 ^ m * k i)).ncard : ℝ) / 3 ^ (d * m) - θ| ≤ δ) :
    |∑ x ∈ triadicCubeFinset m (fun i => 3 ^ m * k i), V.indicator (fun x => G (siteVec x)) x -
        θ * ∫ y in triadicBox m k, G y| ≤ 3 ^ (d * m) * (η + M * δ + |θ| * η) := by
  set z : Site d := fun i => 3 ^ m * k i with hz
  set g := G (siteVec z) with hg
  set n : ℝ := ((V ∩ triadicCube m z).ncard : ℝ) with hn
  set P : ℝ := 3 ^ (d * m) with hP
  have hPpos : 0 < P := by positivity
  have hη : 0 ≤ η := by simpa using hosc 0 0 (fun i => by simp)
  have hδ : 0 ≤ δ := (abs_nonneg _).trans hk
  have hgM : |g| ≤ M := hM _
  -- Replace the values on the cube by the value at the center.
  have h₁ : |∑ x ∈ triadicCubeFinset m z, V.indicator (fun x => G (siteVec x)) x - n * g| ≤
      P * η := by
    rw [hn, ncard_inter_triadicCube_eq_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ x ∈ triadicCubeFinset m z, |V.indicator (fun x => G (siteVec x)) x - V.indicator 1 x * g|
        ≤ ∑ _x ∈ triadicCubeFinset m z, η := by
          refine Finset.sum_le_sum fun x hx => ?_
          by_cases hxV : x ∈ V
          · simp only [Set.indicator_of_mem hxV, Pi.one_apply, one_mul]
            refine hosc _ _ fun i => ?_
            rw [mem_triadicCubeFinset] at hx
            have h := hx i
            have h' := two_mul_triadicHalf_add_one m
            have h''' := triadicHalf_nonneg m
            have h'' : |x i - z i| ≤ 3 ^ m := by omega
            simp only [siteVec_apply]
            exact_mod_cast h''
          · simpa [Set.indicator_of_notMem hxV] using hη
      _ = P * η := by
          rw [Finset.sum_const, card_triadicCubeFinset, nsmul_eq_mul, hP]
          push_cast
          ring
  -- Replace the number of points of `V` by `θ 3^{dm}`.
  have h₂ : |n * g - θ * (P * g)| ≤ P * (M * δ) := by
    have e : n * g - θ * (P * g) = P * ((n / P - θ) * g) := by
      field_simp
    rw [e, abs_mul, abs_of_pos hPpos, abs_mul]
    refine mul_le_mul_of_nonneg_left ?_ hPpos.le
    rw [mul_comm M]
    exact mul_le_mul hk hgM (abs_nonneg _) hδ
  -- Replace the value at the center by the integral over the box.
  have h₃ : |θ * (P * g) - θ * ∫ y in triadicBox m k, G y| ≤ |θ| * (P * η) := by
    rw [← mul_sub, abs_mul]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg θ)
    have hvol : volume (triadicBox m k) < ⊤ := by
      rw [volume_triadicBox]
      exact ENNReal.ofReal_lt_top
    have e : P * g - ∫ y in triadicBox m k, G y = ∫ y in triadicBox m k, (g - G y) := by
      have hc : IntegrableOn (fun _ => g) (triadicBox m k) := integrableOn_const hvol.ne
      rw [integral_sub hc hG.integrableOn, setIntegral_const,
        measureReal_triadicBox, smul_eq_mul]
    rw [e, ← Real.norm_eq_abs, mul_comm P]
    convert norm_setIntegral_le_of_norm_le_const hvol (C := η) fun y hy => ?_ using 1
    · rw [measureReal_triadicBox]
    · rw [Real.norm_eq_abs, abs_sub_comm]
      refine hosc _ _ fun i => ?_
      have h := hy i (Set.mem_univ i)
      simp only [Set.mem_Ico] at h
      have hpos : (0 : ℝ) < 3 ^ m := by positivity
      simp only [hz, siteVec_apply, Int.cast_mul, Int.cast_pow, Int.cast_ofNat]
      rw [abs_le]
      constructor <;> linarith
  have := abs_sub_le (∑ x ∈ triadicCubeFinset m z, V.indicator (fun x => G (siteVec x)) x)
    (n * g) (θ * ∫ y in triadicBox m k, G y)
  have := abs_sub_le (n * g) (θ * (P * g)) (θ * ∫ y in triadicBox m k, G y)
  linarith

/-- The indices `k ∈ ℤ^d` with `|k|_∞ ≤ N`. -/
def indexBox (N : ℤ) : Finset (Site d) := Fintype.piFinset fun _ => Finset.Icc (-N) N

lemma mem_indexBox {N : ℤ} {k : Site d} : k ∈ indexBox N ↔ ∀ i, |k i| ≤ N := by
  simp [indexBox, abs_le]

lemma card_indexBox (N : ℕ) : (indexBox (d := d) N).card = (2 * N + 1) ^ d := by
  simp only [indexBox, Fintype.card_piFinset, Int.card_Icc, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin]
  congr 1
  omega

/-- **The estimate at one scale.** Let `G` be integrable on `ℝ^d`, supported in
`{|y|_∞ ≤ (N - 1) 3^m}`, bounded by `M`, with oscillation at most `η` at sup-distance `3^m`.
If the density of `V` in every triadic cube `□_m(3^m k)` with `|k|_∞ ≤ N` is within `δ` of `θ`,
then `∑_{x ∈ V} G(x)` is within `(2N + 1)^d 3^{dm} (η + M δ + |θ| η)` of `θ ∫ G`. -/
theorem abs_finsum_sub_integral_le (V : Set (Site d)) (θ : ℝ) {G : (Fin d → ℝ) → ℝ}
    (hG : Integrable G) {m N : ℕ} {η δ M : ℝ}
    (hsupp : ∀ y, G y ≠ 0 → ∀ i, |y i| + 3 ^ m ≤ N * 3 ^ m)
    (hosc : ∀ y z, (∀ i, |y i - z i| ≤ 3 ^ m) → |G y - G z| ≤ η)
    (hM : ∀ y, |G y| ≤ M)
    (hdens : ∀ k : Site d, (∀ i, |k i| ≤ N) →
      |((V ∩ triadicCube m (fun i => 3 ^ m * k i)).ncard : ℝ) / 3 ^ (d * m) - θ| ≤ δ) :
    |∑ᶠ x ∈ V, G (siteVec x) - θ * ∫ y, G y| ≤
      (2 * N + 1) ^ d * 3 ^ (d * m) * (η + M * δ + |θ| * η) := by
  classical
  have hdisj : ((indexBox N : Finset (Site d)) : Set (Site d)).PairwiseDisjoint
      fun k => triadicCubeFinset m fun i => 3 ^ m * k i :=
    fun _ _ _ _ hkk' => disjoint_triadicCubeFinset hkk'
  have hsum : ∑ᶠ x ∈ V, G (siteVec x) = ∑ k ∈ indexBox N,
      ∑ x ∈ triadicCubeFinset m (fun i => 3 ^ m * k i),
        V.indicator (fun x => G (siteVec x)) x := by
    rw [finsum_mem_def, ← Finset.sum_biUnion hdisj]
    refine finsum_eq_finsetSum_of_support_subset _ fun x hx => ?_
    have hGx : G (siteVec x) ≠ 0 := fun h => hx (by simp [Set.indicator_apply, h])
    obtain ⟨k, hk, hxk⟩ := exists_mem_triadicCube (m := m) (N := N) (x := x) fun i => by
      have := hsupp _ hGx i
      simp only [siteVec_apply] at this
      exact_mod_cast this
    exact Finset.mem_coe.2 (Finset.mem_biUnion.2
      ⟨k, mem_indexBox.2 hk, mem_triadicCubeFinset.2 hxk⟩)
  have hint : ∫ y, G y = ∑ k ∈ indexBox N, ∫ y in triadicBox m k, G y := by
    rw [← integral_biUnion_finset _ (fun k _ => measurableSet_triadicBox m k)
      (fun _ _ _ _ hkk' => disjoint_triadicBox hkk') fun _ _ => hG.integrableOn]
    refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy => ?_).symm
    by_contra hGy
    obtain ⟨k, hk, hyk⟩ := exists_mem_triadicBox (hsupp y hGy)
    exact hy (Set.mem_iUnion₂.2 ⟨k, mem_indexBox.2 hk, hyk⟩)
  rw [hsum, hint, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc _ ≤ ∑ _k ∈ indexBox (d := d) N, (3 : ℝ) ^ (d * m) * (η + M * δ + |θ| * η) :=
        Finset.sum_le_sum fun k hk =>
          abs_sum_triadicCube_sub_integral_le V θ hG hosc hM (hdens k (mem_indexBox.1 hk))
    _ = _ := by
      rw [Finset.sum_const, card_indexBox, nsmul_eq_mul]
      push_cast
      ring

/-! ### Convergence of the rescaled sums -/

/-- The density of `V` in the triadic cubes of level `m` tends to `θ` as `m → ∞`, uniformly over
the cubes `□_m(3^m k)` with `|k|_∞ ≤ K 3^m`, for every `K`. -/
def HasTriadicDensity (V : Set (Site d)) (θ : ℝ) : Prop :=
  ∀ K : ℕ, ∀ η > 0, ∀ᶠ m in atTop, ∀ k : Site d, (∀ i, |k i| ≤ K * 3 ^ m) →
    |((V ∩ triadicCube m (fun i => 3 ^ m * k i)).ncard : ℝ) / 3 ^ (d * m) - θ| ≤ η

/-- For `s ≥ 1` the integer `m = ⌊log_9 s⌋` satisfies `9^m ≤ s < 9^{m+1}`. -/
lemma exists_nine_pow_le_lt {s : ℝ} {m₀ : ℕ} (hs : (9 : ℝ) ^ m₀ ≤ s) :
    ∃ m : ℕ, m₀ ≤ m ∧ (9 : ℝ) ^ m ≤ s ∧ s < 9 ^ (m + 1) := by
  have hs1 : 1 ≤ s := le_trans (one_le_pow₀ (by norm_num)) hs
  have hn : ⌊s⌋₊ ≠ 0 := (Nat.floor_pos.2 hs1).ne'
  refine ⟨Nat.log 9 ⌊s⌋₊, Nat.le_log_of_pow_le (by norm_num) (Nat.le_floor (by exact_mod_cast hs)),
    ?_, ?_⟩
  · calc (9 : ℝ) ^ Nat.log 9 ⌊s⌋₊ = ((9 ^ Nat.log 9 ⌊s⌋₊ : ℕ) : ℝ) := by push_cast; rfl
      _ ≤ ⌊s⌋₊ := by exact_mod_cast Nat.pow_log_le_self 9 hn
      _ ≤ s := Nat.floor_le (by linarith)
  · have h := Nat.lt_pow_succ_log_self (by norm_num : 1 < 9) ⌊s⌋₊
    calc s < ⌊s⌋₊ + 1 := Nat.lt_floor_add_one s
      _ ≤ ((9 ^ (Nat.log 9 ⌊s⌋₊ + 1) : ℕ) : ℝ) := by exact_mod_cast h
      _ = 9 ^ (Nat.log 9 ⌊s⌋₊ + 1) := by push_cast; rfl

/-- The counting factor of the one-scale estimate is at most `(3K)^d s^d` when
`9^m ≤ s` and `K ≥ 1`. -/
lemma card_factor_le {K m : ℕ} {s : ℝ} (hK : (1 : ℝ) ≤ K) (hs : (9 : ℝ) ^ m ≤ s) :
    (2 * ((K * 3 ^ m : ℕ) : ℝ) + 1) ^ d * 3 ^ (d * m) ≤ (3 * K) ^ d * s ^ d := by
  have h3 : (3 : ℝ) ^ m ≤ 9 ^ m := pow_le_pow_left₀ (by norm_num) (by norm_num) m
  have h9 : (3 : ℝ) ^ m * 3 ^ m = 9 ^ m := by rw [← mul_pow]; norm_num
  have hs0 : 0 ≤ s := le_trans (by positivity) hs
  have h₁ : (2 * ((K * 3 ^ m : ℕ) : ℝ) + 1) * 3 ^ m ≤ 3 * K * s := by
    push_cast
    have e : (2 * ((K : ℝ) * 3 ^ m) + 1) * 3 ^ m = 2 * K * (3 ^ m * 3 ^ m) + 3 ^ m := by ring
    rw [e, h9]
    have h₂ : 2 * (K : ℝ) * 9 ^ m ≤ 2 * K * s := mul_le_mul_of_nonneg_left hs (by positivity)
    have h₃ : s ≤ K * s := le_mul_of_one_le_left hs0 hK
    linarith
  rw [mul_comm d m, pow_mul, ← mul_pow, ← mul_pow]
  exact pow_le_pow_left₀ (by positivity) h₁ d

/-- **Convergence of the rescaled sums**, in `Fin d → ℝ` with the sup norm. -/
theorem HasTriadicDensity.eventually_abs_finsum_sub_integral_le_pi {V : Set (Site d)} {θ : ℝ}
    (hV : HasTriadicDensity V θ) {ψ : (Fin d → ℝ) → ℝ} (hψ : Continuous ψ)
    (hψs : HasCompactSupport ψ) (C : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ s : ℝ in atTop, ∀ c : Fin d → ℝ, ‖c‖ ≤ C * s →
      |s ^ (-(d : ℝ)) * ∑ᶠ x ∈ V, ψ (s⁻¹ • (siteVec x - c)) - θ * ∫ y, ψ y| ≤ ε := by
  obtain ⟨M₀, hM₀⟩ := hψ.bounded_above_of_compact_support hψs
  obtain ⟨R₀, hR₀⟩ := hψs.isCompact.isBounded.subset_closedBall 0
  obtain ⟨M, hM0, hM⟩ : ∃ M : ℝ, 0 ≤ M ∧ ∀ y, |ψ y| ≤ M :=
    ⟨max M₀ 0, le_max_right _ _, fun y => (hM₀ y).trans (le_max_left _ _)⟩
  obtain ⟨R, hR0, hR⟩ : ∃ R : ℝ, 0 ≤ R ∧ ∀ y, ψ y ≠ 0 → ‖y‖ ≤ R :=
    ⟨max R₀ 0, le_max_right _ _, fun y hy =>
      (mem_closedBall_zero_iff.1 (hR₀ (subset_tsupport _ hy))).trans (le_max_left _ _)⟩
  obtain ⟨K, hK⟩ : ∃ K : ℕ, 9 * (|C| + R) + 1 ≤ K := ⟨_, Nat.le_ceil _⟩
  have hK1 : (1 : ℝ) ≤ K := by linarith [abs_nonneg C]
  obtain ⟨A, hA, hAdef⟩ : ∃ A : ℝ, 0 < A ∧ A = (3 * K) ^ d * (1 + M + |θ|) :=
    ⟨_, by positivity, rfl⟩
  have hη : 0 < ε / A := div_pos hε hA
  obtain ⟨ρ, hρ, hUC⟩ := Metric.uniformContinuous_iff_le.1
    (hψs.uniformContinuous_of_continuous hψ) _ hη
  have hev := (hV K _ hη).and (((tendsto_pow_atTop_atTop_of_one_lt
    (by norm_num : (1 : ℝ) < 3)).const_mul_atTop hρ).eventually_ge_atTop 1)
  obtain ⟨m₀, hm₀⟩ := eventually_atTop.1 hev
  filter_upwards [eventually_ge_atTop ((9 : ℝ) ^ m₀)] with s hs c hc
  obtain ⟨m, hmm₀, hs₁, hs₂⟩ := exists_nine_pow_le_lt hs
  obtain ⟨hdens, hρm⟩ := hm₀ m hmm₀
  have hspos : 0 < s := lt_of_lt_of_le (by positivity) hs₁
  have h3 : (3 : ℝ) ^ m ≤ 9 ^ m := pow_le_pow_left₀ (by norm_num) (by norm_num) m
  have h9 : (3 : ℝ) ^ m * 3 ^ m = 9 ^ m := by rw [← mul_pow]; norm_num
  have hsmul : ∀ v : Fin d → ℝ, ‖s⁻¹ • v‖ = s⁻¹ * ‖v‖ := fun v => by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hspos)]
  -- The rescaled function and its properties at scale `3^m`.
  let G : (Fin d → ℝ) → ℝ := fun y => ψ (s⁻¹ • (y - c))
  have hG : Integrable G :=
    ((hψ.integrable_of_hasCompactSupport hψs).comp_smul (inv_ne_zero hspos.ne')).comp_sub_right c
  have hsuppG : ∀ y, G y ≠ 0 → ∀ i, |y i| + 3 ^ m ≤ ((K * 3 ^ m : ℕ) : ℝ) * 3 ^ m := by
    intro y hy i
    have h₁ := hR _ hy
    rw [hsmul, inv_mul_le_iff₀ hspos] at h₁
    have h₂ : |y i - c i| ≤ ‖y - c‖ := by
      simpa using norm_le_pi_norm (y - c) i
    have h₃ : |c i| ≤ ‖c‖ := by simpa using norm_le_pi_norm c i
    have h₄ : |y i| ≤ |y i - c i| + |c i| := by
      simpa using abs_add_le (y i - c i) (c i)
    have h₅ : C * s ≤ |C| * s := mul_le_mul_of_nonneg_right (le_abs_self C) hspos.le
    have h₆ : (|C| + R) * s ≤ (|C| + R) * (9 * 9 ^ m) :=
      mul_le_mul_of_nonneg_left (by rw [pow_succ] at hs₂; linarith) (by positivity)
    have h₇ : (9 * (|C| + R) + 1) * 9 ^ m ≤ K * 9 ^ m :=
      mul_le_mul_of_nonneg_right hK (by positivity)
    push_cast
    rw [mul_assoc, h9]
    linarith
  have hoscG : ∀ y z, (∀ i, |y i - z i| ≤ 3 ^ m) → |G y - G z| ≤ ε / A := by
    intro y z hyz
    have h₁ : ‖y - z‖ ≤ 3 ^ m := (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => by
      simpa using hyz i
    have h₂ : (3 : ℝ) ^ m ≤ ρ * s := by
      calc (3 : ℝ) ^ m ≤ ρ * 3 ^ m * 3 ^ m := le_mul_of_one_le_left (by positivity) hρm
        _ = ρ * 9 ^ m := by rw [mul_assoc, h9]
        _ ≤ ρ * s := mul_le_mul_of_nonneg_left hs₁ hρ.le
    have h₃ : dist (s⁻¹ • (y - c)) (s⁻¹ • (z - c)) ≤ ρ := by
      rw [dist_eq_norm, ← smul_sub, sub_sub_sub_cancel_right, hsmul, inv_mul_le_iff₀ hspos]
      linarith
    simpa [Real.dist_eq] using hUC h₃
  have key := abs_finsum_sub_integral_le V θ hG hsuppG hoscG (fun y => hM _) (δ := ε / A)
    fun k hk => hdens k (by exact_mod_cast hk)
  have hIG : ∫ y, G y = s ^ d * ∫ y, ψ y := by
    simp only [G]
    rw [integral_sub_right_eq_self (fun y => ψ (s⁻¹ • y)) c,
      Measure.integral_comp_inv_smul_of_nonneg _ _ hspos.le, Module.finrank_fin_fun, smul_eq_mul]
  rw [hIG] at key
  have hfac := card_factor_le (d := d) hK1 hs₁
  -- The final estimate.
  have hsd : 0 < s ^ d := pow_pos hspos d
  rw [Real.rpow_neg hspos.le, Real.rpow_natCast]
  have e : ∀ X I : ℝ, (s ^ d)⁻¹ * X - θ * I = (s ^ d)⁻¹ * (X - θ * (s ^ d * I)) :=
    fun X I => by field_simp
  rw [e, abs_mul, abs_of_pos (inv_pos.2 hsd)]
  calc (s ^ d)⁻¹ * |∑ᶠ x ∈ V, G (siteVec x) - θ * (s ^ d * ∫ y, ψ y)|
      ≤ (s ^ d)⁻¹ * ((2 * ((K * 3 ^ m : ℕ) : ℝ) + 1) ^ d * 3 ^ (d * m) *
          (ε / A + M * (ε / A) + |θ| * (ε / A))) :=
        mul_le_mul_of_nonneg_left key (inv_nonneg.2 hsd.le)
    _ ≤ (s ^ d)⁻¹ * ((3 * K) ^ d * s ^ d * (ε / A + M * (ε / A) + |θ| * (ε / A))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hfac (by positivity))
          (inv_nonneg.2 hsd.le)
    _ = ε := by
      rw [hAdef] at hA ⊢
      field_simp

/-- **Convergence of the rescaled sums.** If the densities of `V` in triadic cubes converge to
`θ` (`HasTriadicDensity V θ`), then for every continuous compactly supported `φ` on `ℝ^d` and
every `C`, uniformly over the centers `c` with `|c| ≤ C s`,
`s^{-d} ∑_{x ∈ V} φ((x - c) / s) → θ ∫ φ` as `s → ∞`. -/
theorem HasTriadicDensity.eventually_abs_finsum_sub_integral_le {V : Set (Site d)} {θ : ℝ}
    (hV : HasTriadicDensity V θ) {φ : Space d → ℝ} (hφ : Continuous φ)
    (hφs : HasCompactSupport φ) (C : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ s : ℝ in atTop, ∀ c : Space d, ‖c‖ ≤ C * s →
      |s ^ (-(d : ℝ)) * ∑ᶠ x ∈ V, φ (s⁻¹ • (toEuclidean x - c)) - θ * ∫ X, φ X| ≤ ε := by
  let ψ : (Fin d → ℝ) → ℝ := fun y => φ (WithLp.toLp 2 y)
  have hψ : Continuous ψ := hφ.comp (PiLp.continuous_toLp 2 _)
  have hψs : HasCompactSupport ψ :=
    hφs.comp_homeomorph (PiLp.homeomorph 2 fun _ : Fin d => ℝ).symm
  have hint : ∫ y, ψ y = ∫ X, φ X :=
    (PiLp.volume_preserving_toLp (Fin d)).integral_comp
      (MeasurableEquiv.toLp 2 (Fin d → ℝ)).measurableEmbedding φ
  filter_upwards [hV.eventually_abs_finsum_sub_integral_le_pi hψ hψs C hε] with s hs c hc
  have hc' : ‖WithLp.ofLp c‖ ≤ C * s :=
    (pi_norm_le_iff_of_nonneg ((norm_nonneg c).trans hc)).2 fun i =>
      (PiLp.norm_apply_le c i).trans hc
  have e : ∀ x : Site d,
      φ (s⁻¹ • (toEuclidean x - c)) = ψ (s⁻¹ • (siteVec x - WithLp.ofLp c)) := fun x => by
    simp only [ψ, toEuclidean_eq_toLp_siteVec, WithLp.toLp_smul, WithLp.toLp_sub,
      WithLp.toLp_ofLp]
  simp only [e]
  rw [← hint]
  exact hs _ hc'

/-! ### Counting points in balls -/

/-- For `a < b`, the radial function equal to `1` on `closedBall X a`, to `0` outside `ball X b`,
and affine in the distance to `X` in between. -/
noncomputable def radialBump (X : Space d) (a b : ℝ) (Y : Space d) : ℝ :=
  max 0 (min 1 ((b - dist Y X) / (b - a)))

lemma continuous_radialBump (X : Space d) (a b : ℝ) : Continuous (radialBump X a b) := by
  unfold radialBump
  fun_prop

lemma radialBump_nonneg (X : Space d) (a b : ℝ) (Y : Space d) : 0 ≤ radialBump X a b Y :=
  le_max_left _ _

lemma radialBump_le_one (X : Space d) (a b : ℝ) (Y : Space d) : radialBump X a b Y ≤ 1 :=
  max_le zero_le_one (min_le_left _ _)

lemma radialBump_eq_one {X : Space d} {a b : ℝ} (hab : a < b) {Y : Space d}
    (hY : dist Y X ≤ a) : radialBump X a b Y = 1 := by
  have h : 1 ≤ (b - dist Y X) / (b - a) := by
    rw [le_div_iff₀ (sub_pos.2 hab)]
    linarith
  rw [radialBump, min_eq_left h, max_eq_right zero_le_one]

lemma radialBump_eq_zero {X : Space d} {a b : ℝ} (hab : a < b) {Y : Space d}
    (hY : b ≤ dist Y X) : radialBump X a b Y = 0 := by
  have h : (b - dist Y X) / (b - a) ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (by linarith) (sub_pos.2 hab).le
  rw [radialBump, max_eq_left ((min_le_right _ _).trans h)]

lemma hasCompactSupport_radialBump (X : Space d) {a b : ℝ} (hab : a < b) :
    HasCompactSupport (radialBump X a b) :=
  HasCompactSupport.intro (isCompact_closedBall X b) fun _ hY =>
    radialBump_eq_zero hab (not_le.1 hY).le

/-- The volume of a closed ball of `ℝ^d` is `ρ^d` times the volume of the unit ball. -/
lemma measureReal_closedBall (X : Space d) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    volume.real (Metric.closedBall X ρ) = ρ ^ d * volume.real (Metric.ball (0 : Space d) 1) := by
  rw [measureReal_def, Measure.addHaar_closedBall volume X hρ, finrank_euclideanSpace_fin,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity), measureReal_def]

lemma integral_radialBump_le (X : Space d) {a b : ℝ} (hab : a < b) :
    ∫ Y, radialBump X a b Y ≤ volume.real (Metric.closedBall X b) := by
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Metric.closedBall X b)
    fun _ hY => radialBump_eq_zero hab (not_le.1 hY).le]
  refine (le_abs_self _).trans ?_
  rw [← Real.norm_eq_abs, ← one_mul (volume.real _)]
  refine norm_setIntegral_le_of_norm_le_const measure_closedBall_lt_top fun Y _ => ?_
  rw [Real.norm_eq_abs, abs_of_nonneg (radialBump_nonneg X a b Y)]
  exact radialBump_le_one X a b Y

lemma le_integral_radialBump (X : Space d) {a b : ℝ} (hab : a < b) :
    volume.real (Metric.closedBall X a) ≤ ∫ Y, radialBump X a b Y := by
  have hint : Integrable (radialBump X a b) :=
    (continuous_radialBump X a b).integrable_of_hasCompactSupport
      (hasCompactSupport_radialBump X hab)
  calc volume.real (Metric.closedBall X a)
      = ∫ Y in Metric.closedBall X a, radialBump X a b Y := by
        rw [setIntegral_congr_fun Metric.isClosed_closedBall.measurableSet (g := fun _ => (1 : ℝ))
          fun Y hY => radialBump_eq_one hab hY, setIntegral_const, smul_eq_mul, mul_one]
    _ ≤ ∫ Y, radialBump X a b Y :=
        setIntegral_le_integral hint (Eventually.of_forall fun Y => radialBump_nonneg X a b Y)

/-- Only finitely many vertices lie in a bounded region of `ℝ^d`. -/
lemma finite_setOf_norm_toEuclidean_sub_le (c : Space d) (ρ : ℝ) :
    {x : Site d | ‖toEuclidean x - c‖ ≤ ρ}.Finite := by
  refine (finite_latticeCube 0 ⌈‖c‖ + ρ⌉₊).subset fun x hx i => ?_
  have h₁ : |(x i : ℝ)| ≤ ‖toEuclidean x‖ := by
    simpa using PiLp.norm_apply_le (toEuclidean x) i
  have h₂ := norm_le_norm_add_norm_sub' (toEuclidean x) c
  have h₃ := Nat.le_ceil (‖c‖ + ρ)
  have hx' : ‖toEuclidean x - c‖ ≤ ρ := hx
  have h₄ : |(x i : ℝ)| ≤ (⌈‖c‖ + ρ⌉₊ : ℝ) := by linarith
  simp only [Pi.zero_apply, sub_zero]
  exact_mod_cast h₄

/-- A finite sum over `V` as a sum over a finset containing the support. -/
lemma finsum_mem_eq_sum_indicator (V : Set (Site d)) {F : Site d → ℝ} {T : Finset (Site d)}
    (hT : ∀ x, F x ≠ 0 → x ∈ T) : ∑ᶠ x ∈ V, F x = ∑ x ∈ T, V.indicator F x := by
  rw [finsum_mem_def]
  refine finsum_eq_finsetSum_of_support_subset _ fun x hx => hT x fun h => hx ?_
  simp [h]

/-- **Counting points in balls.** If the densities of `V` in triadic cubes converge to `θ ≥ 0`,
then for every ball `B(X, r)` and every `C`, uniformly over the centers `c` with `|c| ≤ C s`,
`s^{-d} |{x ∈ V : (x - c) / s ∈ B(X, r)}| → θ |B(X, r)|` as `s → ∞`. -/
theorem HasTriadicDensity.eventually_abs_ncard_ball_sub_le {V : Set (Site d)} {θ : ℝ}
    (hV : HasTriadicDensity V θ) (hθ : 0 ≤ θ) (X : Space d) {r : ℝ} (hr : 0 < r) (C : ℝ)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ s : ℝ in atTop, ∀ c : Space d, ‖c‖ ≤ C * s →
      |s ^ (-(d : ℝ)) * {x ∈ V | s⁻¹ • (toEuclidean x - c) ∈ Metric.ball X r}.ncard -
        θ * (volume (Metric.ball X r)).toReal| ≤ ε := by
  classical
  -- Choice of the width `τ` of the transition region.
  have hcont : ContinuousAt
      (fun t : ℝ => θ * (t ^ d * volume.real (Metric.ball (0 : Space d) 1))) r := by
    fun_prop
  obtain ⟨δ₀, hδ₀, hδ⟩ := Metric.continuousAt_iff.1 hcont (ε / 4) (by positivity)
  obtain ⟨τ, hτ0, hτr, hτ⟩ : ∃ τ, 0 < τ ∧ τ < r ∧ τ < δ₀ :=
    ⟨min (δ₀ / 2) (r / 2), by positivity, (min_le_right _ _).trans_lt (by linarith),
      (min_le_left _ _).trans_lt (by linarith)⟩
  have hgap : θ * volume.real (Metric.closedBall X (r + τ)) -
      θ * volume.real (Metric.closedBall X (r - τ)) ≤ ε / 2 := by
    rw [measureReal_closedBall X (by linarith), measureReal_closedBall X (by linarith)]
    have h₁ := hδ (x := r + τ) (by rwa [Real.dist_eq, add_sub_cancel_left, abs_of_pos hτ0])
    have h₂ := hδ (x := r - τ) (by
      rwa [Real.dist_eq, sub_sub_cancel_left, abs_neg, abs_of_pos hτ0])
    rw [Real.dist_eq, abs_lt] at h₁ h₂
    linarith
  have hball₁ : volume.real (Metric.closedBall X (r - τ)) ≤ volume.real (Metric.ball X r) :=
    measureReal_mono (Metric.closedBall_subset_ball (by linarith)) measure_ball_lt_top.ne
  have hball₂ : volume.real (Metric.ball X r) ≤ volume.real (Metric.closedBall X (r + τ)) :=
    measureReal_mono (Metric.ball_subset_closedBall.trans
      (Metric.closedBall_subset_closedBall (by linarith))) measure_closedBall_lt_top.ne
  have hI₁ := integral_radialBump_le X (by linarith : r < r + τ)
  have hI₂ := le_integral_radialBump X (by linarith : r - τ < r)
  filter_upwards [hV.eventually_abs_finsum_sub_integral_le (continuous_radialBump X r (r + τ))
      (hasCompactSupport_radialBump X (by linarith)) C (half_pos hε),
    hV.eventually_abs_finsum_sub_integral_le (continuous_radialBump X (r - τ) r)
      (hasCompactSupport_radialBump X (by linarith)) C (half_pos hε),
    eventually_gt_atTop 0] with s hs₁ hs₂ hs0 c hc
  have h₁ := hs₁ c hc
  have h₂ := hs₂ c hc
  -- All the functions of `x` below vanish outside a finite set `T` of vertices.
  set T := (finite_setOf_norm_toEuclidean_sub_le c (s * (‖X‖ + (r + τ)))).toFinset with hTdef
  have hT : ∀ x, dist (s⁻¹ • (toEuclidean x - c)) X ≤ r + τ → x ∈ T := by
    intro x hx
    rw [hTdef, Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
    have h := norm_le_norm_add_norm_sub' (s⁻¹ • (toEuclidean x - c)) X
    rw [← dist_eq_norm, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hs0),
      inv_mul_le_iff₀ hs0] at h
    exact h.trans (mul_le_mul_of_nonneg_left (by linarith) hs0.le)
  have hsum₁ : ∑ᶠ x ∈ V, radialBump X r (r + τ) (s⁻¹ • (toEuclidean x - c)) =
      ∑ x ∈ T, V.indicator (fun x => radialBump X r (r + τ) (s⁻¹ • (toEuclidean x - c))) x :=
    finsum_mem_eq_sum_indicator V fun x hx => hT x (not_lt.1 fun h =>
      hx (radialBump_eq_zero (by linarith) h.le))
  have hsum₂ : ∑ᶠ x ∈ V, radialBump X (r - τ) r (s⁻¹ • (toEuclidean x - c)) =
      ∑ x ∈ T, V.indicator (fun x => radialBump X (r - τ) r (s⁻¹ • (toEuclidean x - c))) x :=
    finsum_mem_eq_sum_indicator V fun x hx => hT x (not_lt.1 fun h =>
      hx (radialBump_eq_zero (by linarith) (by linarith)))
  have hcount : ({x ∈ V | s⁻¹ • (toEuclidean x - c) ∈ Metric.ball X r}.ncard : ℝ) =
      ∑ x ∈ T, if x ∈ V ∧ s⁻¹ • (toEuclidean x - c) ∈ Metric.ball X r then 1 else 0 := by
    have hset : {x ∈ V | s⁻¹ • (toEuclidean x - c) ∈ Metric.ball X r} =
        ↑(T.filter fun x => x ∈ V ∧ s⁻¹ • (toEuclidean x - c) ∈ Metric.ball X r) := by
      ext x
      simp only [Finset.coe_filter, Set.mem_ofPred_eq]
      exact ⟨fun h => ⟨hT x ((Metric.mem_ball.1 h.2).le.trans (by linarith)), h⟩, fun h => h.2⟩
    rw [hset, Set.ncard_coe_finset, Finset.card_filter, Nat.cast_sum]
    push_cast
    rfl
  have hle₁ : ({x ∈ V | s⁻¹ • (toEuclidean x - c) ∈ Metric.ball X r}.ncard : ℝ) ≤
      ∑ᶠ x ∈ V, radialBump X r (r + τ) (s⁻¹ • (toEuclidean x - c)) := by
    rw [hcount, hsum₁]
    refine Finset.sum_le_sum fun x _ => ?_
    split_ifs with h
    · rw [Set.indicator_of_mem h.1, radialBump_eq_one (by linarith) (Metric.mem_ball.1 h.2).le]
    · exact Set.indicator_nonneg (fun _ _ => radialBump_nonneg _ _ _ _) _
  have hle₂ : ∑ᶠ x ∈ V, radialBump X (r - τ) r (s⁻¹ • (toEuclidean x - c)) ≤
      ({x ∈ V | s⁻¹ • (toEuclidean x - c) ∈ Metric.ball X r}.ncard : ℝ) := by
    rw [hcount, hsum₂]
    refine Finset.sum_le_sum fun x _ => ?_
    by_cases hxV : x ∈ V
    · rw [Set.indicator_of_mem hxV]
      split_ifs with h
      · exact radialBump_le_one _ _ _ _
      · exact (radialBump_eq_zero (by linarith)
          (not_lt.1 fun hlt => h ⟨hxV, Metric.mem_ball.2 hlt⟩)).le
    · rw [Set.indicator_of_notMem hxV]
      split_ifs <;> norm_num
  -- The final estimate.
  have hsd : 0 ≤ s ^ (-(d : ℝ)) := (Real.rpow_pos_of_pos hs0 _).le
  have k₁ := mul_le_mul_of_nonneg_left hle₁ hsd
  have k₂ := mul_le_mul_of_nonneg_left hle₂ hsd
  have k₃ := mul_le_mul_of_nonneg_left hI₁ hθ
  have k₄ := mul_le_mul_of_nonneg_left hI₂ hθ
  have k₅ := mul_le_mul_of_nonneg_left hball₁ hθ
  have k₆ := mul_le_mul_of_nonneg_left hball₂ hθ
  rw [← measureReal_def]
  rw [abs_le] at h₁ h₂ ⊢
  constructor <;> linarith [h₁.1, h₁.2, h₂.1, h₂.2]

/-- Closed axis-parallel boxes in `EuclideanSpace ℝ ι` are compact. -/
theorem isCompact_ofLp_preimage_pi_Icc {ι : Type*} (a b : ι → ℝ) :
    IsCompact (WithLp.ofLp ⁻¹' (Set.univ.pi fun j => Set.Icc (a j) (b j)) :
      Set (EuclideanSpace ℝ ι)) := by
  rw [← Set.image_eq_preimage_of_inverse (f := WithLp.toLp 2) (WithLp.ofLp_toLp 2)
    (WithLp.toLp_ofLp 2)]
  exact (isCompact_univ_pi fun j => isCompact_Icc).image (PiLp.continuous_toLp 2 _)

/-- The Lebesgue volume of a product box in `Space d`. -/
theorem volume_ofLp_preimage_pi {s : Fin d → Set ℝ} (hs : ∀ l, MeasurableSet (s l)) :
    volume (WithLp.ofLp ⁻¹' Set.univ.pi s : Set (Space d)) = ∏ l, volume (s l) := by
  rw [(PiLp.volume_preserving_ofLp (Fin d)).measure_preimage
    (MeasurableSet.univ_pi hs).nullMeasurableSet, volume_pi_pi]

lemma finite_setOf_dist_le (y : Site d) (r : ℝ) :
    {x : Site d | dist (toEuclidean x) (toEuclidean y) ≤ r}.Finite := by
  simpa [dist_eq_norm] using finite_setOf_norm_toEuclidean_sub_le (toEuclidean y) r

/-- The ball of radius `R ≥ 0` about a site contains at most `(2R + 3)^d` points of `ℤ^d`. -/
lemma ncard_setOf_dist_le_le (y : Site d) {R : ℝ} (hR : 0 ≤ R) :
    (({x : Site d | dist (toEuclidean x) (toEuclidean y) ≤ R}.ncard : ℕ) : ℝ) ≤
      (2 * R + 3) ^ d := by
  set N := ⌈R⌉₊
  have hsub : {x : Site d | dist (toEuclidean x) (toEuclidean y) ≤ R} ⊆
      (fun k => k + y) '' (indexBox (d := d) (N : ℤ) : Set (Site d)) := by
    intro x hx
    refine ⟨x - y, mem_indexBox.2 fun i => ?_, sub_add_cancel x y⟩
    have h₁ := abs_sub_apply_le_dist x y i
    have h₂ : |((x i - y i : ℤ) : ℝ)| ≤ N := by
      push_cast
      exact (h₁.trans hx.out).trans (Nat.le_ceil R)
    have h₃ : |x i - y i| ≤ (N : ℤ) := by exact_mod_cast h₂
    simpa using h₃
  have hcard : {x : Site d | dist (toEuclidean x) (toEuclidean y) ≤ R}.ncard ≤
      (2 * N + 1) ^ d :=
    calc _ ≤ ((fun k => k + y) '' (indexBox (d := d) (N : ℤ) : Set (Site d))).ncard :=
          Set.ncard_le_ncard hsub (Set.toFinite _)
      _ ≤ (indexBox (d := d) (N : ℤ) : Set (Site d)).ncard := Set.ncard_image_le (Set.toFinite _)
      _ = (2 * N + 1) ^ d := by rw [Set.ncard_coe_finset, card_indexBox]
  have hN' : (N : ℝ) < R + 1 := Nat.ceil_lt_add_one hR
  calc (({x : Site d | dist (toEuclidean x) (toEuclidean y) ≤ R}.ncard : ℕ) : ℝ)
      ≤ (((2 * N + 1) ^ d : ℕ) : ℝ) := by exact_mod_cast hcard
    _ = (2 * (N : ℝ) + 1) ^ d := by push_cast; ring
    _ ≤ (2 * R + 3) ^ d := pow_le_pow_left₀ (by positivity) (by linarith) d

lemma card_le_of_forall_dist_le (x : Site d) {R : ℝ} (hR : 0 ≤ R) {s : Finset (Site d)}
    (hs : ∀ y ∈ s, dist (toEuclidean x) (toEuclidean y) ≤ R) :
    (s.card : ℝ) ≤ (2 * R + 3) ^ d := by
  have hfin : {y : Site d | dist (toEuclidean y) (toEuclidean x) ≤ R}.Finite :=
    finite_setOf_dist_le x R
  have hsub : (s : Set (Site d)) ⊆ {y : Site d | dist (toEuclidean y) (toEuclidean x) ≤ R} :=
    fun y hy => by simpa [dist_comm] using hs y hy
  have h₁ : s.card ≤ {y : Site d | dist (toEuclidean y) (toEuclidean x) ≤ R}.ncard := by
    rw [← Set.ncard_coe_finset]
    exact Set.ncard_le_ncard hsub hfin
  exact (Nat.cast_le.2 h₁).trans (ncard_setOf_dist_le_le x hR)

lemma inv_pow_mul_card_le {L K₀ : ℝ} (hL : 1 ≤ L) (hK₀ : 0 ≤ K₀) (z : Site d)
    {s : Finset (Site d)} (hs : ∀ y ∈ s, dist (toEuclidean y) (toEuclidean z) ≤ K₀ * L) :
    L⁻¹ ^ d * s.card ≤ (2 * K₀ + 3) ^ d := by
  have hL₀ : 0 < L := zero_lt_one.trans_le hL
  have hcard := card_le_of_forall_dist_le z (by positivity : 0 ≤ K₀ * L)
    (s := s) fun y hy => (dist_comm _ _).trans_le (hs y hy)
  calc L⁻¹ ^ d * s.card ≤ L⁻¹ ^ d * (2 * (K₀ * L) + 3) ^ d :=
        mul_le_mul_of_nonneg_left hcard (by positivity)
    _ = (2 * K₀ + 3 * L⁻¹) ^ d := by
        rw [← mul_pow]
        congr 1
        field_simp
    _ ≤ (2 * K₀ + 3) ^ d := by
        refine pow_le_pow_left₀ (by positivity) ?_ d
        have := inv_le_one_of_one_le₀ hL
        linarith

/-- If `|f| ≤ M`, `f` vanishes beyond distance `K₀ L` of `z` with `L ≥ 1`, and `|u₁ - u₂| ≤ δ` on
the support of `f`, then `|L^{-d} ∑ f u₁ - L^{-d} ∑ f u₂| ≤ M (2K₀ + 3)^d δ`. -/
theorem abs_inv_pow_mul_finsum_sub_le {L K₀ M δ : ℝ} (hL : 1 ≤ L) (hK₀ : 0 ≤ K₀) (hδ : 0 ≤ δ)
    {z : Site d} {f u₁ u₂ : Site d → ℝ} (hfM : ∀ y, |f y| ≤ M)
    (hf : ∀ y, f y ≠ 0 → dist (toEuclidean y) (toEuclidean z) ≤ K₀ * L)
    (hu : ∀ y, f y ≠ 0 → |u₁ y - u₂ y| ≤ δ) :
    |L⁻¹ ^ d * ∑ᶠ y, f y * u₁ y - L⁻¹ ^ d * ∑ᶠ y, f y * u₂ y| ≤ M * (2 * K₀ + 3) ^ d * δ := by
  have hL₀ : 0 < L := zero_lt_one.trans_le hL
  have hM : 0 ≤ M := (abs_nonneg _).trans (hfM 0)
  set S := (finite_setOf_dist_le z (K₀ * L)).toFinset
  have hS : ∀ y, f y ≠ 0 → y ∈ S := fun y hy => (Set.Finite.mem_toFinset _).2 (hf y hy)
  have hsupp : ∀ u : Site d → ℝ, Function.support (fun y => f y * u y) ⊆ (S : Set (Site d)) :=
    fun u y hy => hS y (left_ne_zero_of_mul hy)
  rw [finsum_eq_sum_of_support_subset _ (hsupp u₁), finsum_eq_sum_of_support_subset _ (hsupp u₂),
    ← mul_sub, ← Finset.sum_sub_distrib, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < L⁻¹ ^ d)]
  have hterm : ∀ y ∈ S, |f y * u₁ y - f y * u₂ y| ≤ M * δ := by
    intro y _
    by_cases hy : f y = 0
    · simp only [hy, zero_mul, sub_self, abs_zero]
      positivity
    · rw [← mul_sub, abs_mul]
      exact mul_le_mul (hfM y) (hu y hy) (abs_nonneg _) hM
  have hcard := inv_pow_mul_card_le hL hK₀ z (s := S) fun y hy =>
    (finite_setOf_dist_le z (K₀ * L)).mem_toFinset.1 hy
  calc L⁻¹ ^ d * |∑ y ∈ S, (f y * u₁ y - f y * u₂ y)|
      ≤ L⁻¹ ^ d * (S.card * (M * δ)) := by
        refine mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans ?_) (by positivity)
        exact (Finset.sum_le_sum hterm).trans (by simp [Finset.sum_const, nsmul_eq_mul])
    _ = M * (L⁻¹ ^ d * S.card) * δ := by ring
    _ ≤ M * (2 * K₀ + 3) ^ d * δ := by gcongr

end SandpileBall

end

end Papers.sandpile_density
