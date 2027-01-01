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

public import Papers.sandpile_density.Foundations.PercolationErgodicLocal

/-!
# The maximal inequality for cube averages

For a nonnegative integrable `F`, the maximal function `sup_N cubeAverage F N` satisfies the weak
type `(1, 1)` estimate
`t · ℙ_p(sup_N cubeAverage F N > t) ≤ 4^d 𝔼_p[F]`.

The proof transfers a covering lemma on `ℤ^d` to the configuration space.

* **Covering lemma.** Let `E` be a finite set of vertices, and to each `x ∈ E` attach a cube
  `x + [-r x, r x]^d` on which the average of a nonnegative `f` exceeds `t`. Select greedily a
  cube of largest size, discard the cubes meeting it, and repeat. The selected cubes are disjoint
  and every center `x ∈ E` lies in the cube of the same center as a selected one and twice its
  size. Hence `t |E| ≤ 2^d ∑ f` over the union of the cubes.
* **Transference.** Fix `L` and a configuration `ω`. Applying the covering lemma to
  `f y = F (shiftConfig y ω)`, with `E` the set of vertices `x ∈ [-L, L]^d` at which some cube
  average of size at most `L` exceeds `t`, and integrating in `ω` using the invariance of the
  measure, gives `t |Q_L| ℙ_p(max_{N ≤ L} cubeAverage F N > t) ≤ 2^d |Q_{2L}| 𝔼_p[F]`. Since
  `|Q_{2L}| ≤ 2^d |Q_L|`, letting `L → ∞` gives the estimate.

## Main statements

* `card_mul_le_two_pow_mul_sum`: the covering lemma.
* `measure_exists_lt_cubeAverage_le`: the maximal inequality.
-/

namespace Papers.sandpile_density

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology Finset

namespace SandpileBall

variable {d : ℕ}

/-! ### Cubes with arbitrary centers -/

/-- The cube `ℤ^d ∩ (x + [-N, N]^d)`, as a finite set. -/
def siteCubeAt (x : Site d) (N : ℕ) : Finset (Site d) :=
  Fintype.piFinset fun i => Finset.Icc (x i - N) (x i + N)

lemma mem_siteCubeAt {x y : Site d} {N : ℕ} : y ∈ siteCubeAt x N ↔ ∀ i, |y i - x i| ≤ N := by
  simp only [siteCubeAt, Fintype.mem_piFinset, Finset.mem_Icc, abs_le]
  exact forall_congr' fun i => by constructor <;> rintro ⟨h₁, h₂⟩ <;> constructor <;> linarith

lemma self_mem_siteCubeAt (x : Site d) (N : ℕ) : x ∈ siteCubeAt x N :=
  mem_siteCubeAt.2 fun i => by simp

lemma card_siteCubeAt (x : Site d) (N : ℕ) : (siteCubeAt x N).card = (2 * N + 1) ^ d := by
  rw [siteCubeAt, Fintype.card_piFinset]
  have h : ∀ i, (Finset.Icc (x i - N) (x i + N)).card = 2 * N + 1 := fun i => by
    rw [Int.card_Icc]
    omega
  simp only [h, prod_const, card_univ, Fintype.card_fin]

/-- Reindexing the sum over a cube centered at the origin by a translation. -/
lemma sum_siteCube_add {M : Type*} [AddCommMonoid M] (f : Site d → M) (x : Site d) (N : ℕ) :
    ∑ z ∈ siteCube N, f (z + x) = ∑ y ∈ siteCubeAt x N, f y := by
  refine sum_nbij' (· + x) (· - x) (fun z hz => ?_) (fun y hy => ?_) (fun z _ => by simp)
    (fun y _ => by simp) fun z _ => rfl
  · exact mem_siteCubeAt.2 fun i => by simpa using mem_siteCube.1 hz i
  · exact mem_siteCube.2 fun i => by simpa using mem_siteCubeAt.1 hy i

/-! ### The covering lemma on `ℤ^d` -/

/-- **Covering lemma.** Let `f ≥ 0` on `ℤ^d` and `t ≥ 0`. If every vertex `x` of a finite set `E`
is the center of a cube `siteCubeAt x (r x)` on which `f` has average larger than `t`, then
`t |E|` is at most `2^d` times the sum of `f` over the union of these cubes. -/
theorem card_mul_le_two_pow_mul_sum {f : Site d → ℝ} (hf : ∀ y, 0 ≤ f y) {t : ℝ} (ht : 0 ≤ t)
    (r : Site d → ℕ) (E : Finset (Site d))
    (hE : ∀ x ∈ E, t * (2 * r x + 1 : ℝ) ^ d < ∑ y ∈ siteCubeAt x (r x), f y) :
    t * E.card ≤ 2 ^ d * ∑ y ∈ E.biUnion fun x => siteCubeAt x (r x), f y := by
  induction E using Finset.strongInduction with | H E ih => ?_
  rcases E.eq_empty_or_nonempty with rfl | hne
  · simp
  -- a cube of largest size
  obtain ⟨z, hz, hmax⟩ := E.exists_max_image r hne
  set E' := E.filter fun x => Disjoint (siteCubeAt x (r x)) (siteCubeAt z (r z)) with hE'
  have hzE' : z ∉ E' := fun h => by
    have := (mem_filter.1 h).2
    exact Finset.disjoint_left.1 this (self_mem_siteCubeAt z _) (self_mem_siteCubeAt z _)
  have hE'E : E' ⊂ E := ⟨filter_subset _ _, fun h => hzE' (h hz)⟩
  have ih' := ih E' hE'E fun x hx => hE x (mem_filter.1 hx).1
  -- the discarded centers lie in the cube of center `z` and twice the size
  have hrest : E \ E' ⊆ siteCubeAt z (2 * r z) := by
    intro x hx
    obtain ⟨hxE, hxE'⟩ := mem_sdiff.1 hx
    have hndisj : ¬ Disjoint (siteCubeAt x (r x)) (siteCubeAt z (r z)) := fun h =>
      hxE' (mem_filter.2 ⟨hxE, h⟩)
    obtain ⟨w, hwx, hwz⟩ := Finset.not_disjoint_iff.1 hndisj
    have hr : (r x : ℤ) ≤ r z := by exact_mod_cast hmax x hxE
    refine mem_siteCubeAt.2 fun i => ?_
    have h₁ := mem_siteCubeAt.1 hwx i
    have h₂ := mem_siteCubeAt.1 hwz i
    rw [abs_le] at h₁ h₂ ⊢
    push_cast
    constructor <;> linarith
  have hcard : (E.card : ℝ) ≤ E'.card + 2 ^ d * (2 * r z + 1 : ℝ) ^ d := by
    have h₁ : E.card ≤ E'.card + (E \ E').card := by
      have := card_sdiff_add_card_eq_card hE'E.1
      omega
    have h₂ : ((E \ E').card : ℝ) ≤ 2 ^ d * (2 * r z + 1 : ℝ) ^ d := by
      calc ((E \ E').card : ℝ) ≤ (siteCubeAt z (2 * r z)).card := by
            exact_mod_cast card_le_card hrest
        _ = (4 * r z + 1 : ℝ) ^ d := by
            rw [card_siteCubeAt]
            push_cast
            ring
        _ ≤ (2 * (2 * r z + 1) : ℝ) ^ d := by
            gcongr
            linarith
        _ = 2 ^ d * (2 * r z + 1 : ℝ) ^ d := mul_pow _ _ _
    calc (E.card : ℝ) ≤ ((E'.card + (E \ E').card : ℕ) : ℝ) := by exact_mod_cast h₁
      _ ≤ _ := by
        push_cast
        linarith
  have hdisj : Disjoint (E'.biUnion fun x => siteCubeAt x (r x)) (siteCubeAt z (r z)) :=
    (Finset.disjoint_biUnion_left _ _ _).2 fun x hx => (mem_filter.1 hx).2
  have hsub : (E'.biUnion fun x => siteCubeAt x (r x)) ∪ siteCubeAt z (r z) ⊆
      E.biUnion fun x => siteCubeAt x (r x) :=
    union_subset (biUnion_subset_biUnion_of_subset_left _ (filter_subset _ _))
      (subset_biUnion_of_mem (fun x => siteCubeAt x (r x)) hz)
  calc t * E.card ≤ t * (E'.card + 2 ^ d * (2 * r z + 1 : ℝ) ^ d) :=
        mul_le_mul_of_nonneg_left hcard ht
    _ = t * E'.card + 2 ^ d * (t * (2 * r z + 1 : ℝ) ^ d) := by ring
    _ ≤ 2 ^ d * ∑ y ∈ E'.biUnion fun x => siteCubeAt x (r x), f y +
        2 ^ d * ∑ y ∈ siteCubeAt z (r z), f y := by
        gcongr
        exact (hE z hz).le
    _ = 2 ^ d * ∑ y ∈ (E'.biUnion fun x => siteCubeAt x (r x)) ∪ siteCubeAt z (r z), f y := by
        rw [sum_union hdisj, mul_add]
    _ ≤ 2 ^ d * ∑ y ∈ E.biUnion fun x => siteCubeAt x (r x), f y := by
        exact mul_le_mul_of_nonneg_left
          (sum_le_sum_of_subset_of_nonneg hsub fun y _ _ => hf y) (by positivity)

/-! ### Transference to bond percolation -/

lemma integral_comp_shiftConfig (p : unitInterval) (F : Config d → ℝ) (x : Site d) :
    ∫ ω, F (shiftConfig x ω) ∂(percolation d p) = ∫ ω, F ω ∂(percolation d p) := by
  have h := (measurePreserving_shiftConfig p x).integral_comp ?_ F
  · exact h
  · rw [← coe_shiftConfigEquiv]
    exact (shiftConfigEquiv x).measurableEmbedding

lemma integrable_comp_shiftConfig (p : unitInterval) {F : Config d → ℝ}
    (hF : Integrable F (percolation d p)) (x : Site d) :
    Integrable (fun ω => F (shiftConfig x ω)) (percolation d p) :=
  (measurePreserving_shiftConfig p x).integrable_comp_of_integrable hF

lemma measurable_cubeAverage {F : Config d → ℝ} (hF : Measurable F) (N : ℕ) :
    Measurable (cubeAverage F N) :=
  measurable_const.mul (Finset.measurable_sum _ fun x _ => hF.comp (measurable_shiftConfig x))

/-- A pointwise form of the maximal inequality: for every configuration `ω`, `t` times the number
of vertices `x ∈ [-L, L]^d` at which some cube average of size at most `L` of `F` at
`shiftConfig x ω` exceeds `t`, is at most `2^d ∑_{y ∈ [-2L, 2L]^d} F (shiftConfig y ω)`. -/
lemma mul_sum_indicator_le {F : Config d → ℝ} (hF0 : ∀ ω, 0 ≤ F ω) {t : ℝ} (ht : 0 ≤ t)
    (L : ℕ) (ω : Config d) :
    t * ∑ x ∈ siteCube L,
        {ω' | ∃ N ≤ L, t < cubeAverage F N ω'}.indicator 1 (shiftConfig x ω) ≤
      2 ^ d * ∑ y ∈ siteCube (2 * L), F (shiftConfig y ω) := by
  classical
  set B := {ω' | ∃ N ≤ L, t < cubeAverage F N ω'}
  set E := (siteCube (d := d) L).filter fun x => shiftConfig x ω ∈ B
  have hsum : ∑ x ∈ siteCube L, B.indicator (1 : Config d → ℝ) (shiftConfig x ω) =
      (E.card : ℝ) := by
    rw [card_filter]
    push_cast
    refine sum_congr rfl fun x _ => ?_
    by_cases hx : shiftConfig x ω ∈ B <;> simp [hx]
  -- the size of a cube on which the average exceeds `t`
  let r : Site d → ℕ := fun x => if h : shiftConfig x ω ∈ B then h.choose else 0
  have hr : ∀ x ∈ E, r x ≤ L ∧ t < cubeAverage F (r x) (shiftConfig x ω) := by
    intro x hx
    have h : shiftConfig x ω ∈ B := (mem_filter.1 hx).2
    simp only [r, h, ↓reduceDIte]
    exact h.choose_spec
  have hE : ∀ x ∈ E, t * (2 * r x + 1 : ℝ) ^ d <
      ∑ y ∈ siteCubeAt x (r x), F (shiftConfig y ω) := by
    intro x hx
    have h := (hr x hx).2
    have hpos := card_siteCube_pos (d := d) (r x)
    rw [cubeAverage, lt_inv_mul_iff₀ hpos, card_siteCube] at h
    push_cast at h
    rw [← sum_siteCube_add (fun y => F (shiftConfig y ω)), mul_comm t]
    simpa only [shiftConfig_shiftConfig] using h
  have hcover := card_mul_le_two_pow_mul_sum (f := fun y => F (shiftConfig y ω))
    (fun y => hF0 _) ht r E hE
  have hsub : (E.biUnion fun x => siteCubeAt x (r x)) ⊆ siteCube (2 * L) := by
    intro y hy
    obtain ⟨x, hx, hy⟩ := mem_biUnion.1 hy
    have hxL := mem_siteCube.1 (mem_filter.1 hx).1
    have hrL : (r x : ℤ) ≤ L := by exact_mod_cast (hr x hx).1
    refine mem_siteCube.2 fun i => ?_
    have h₁ := mem_siteCubeAt.1 hy i
    have h₂ := hxL i
    rw [abs_le] at h₁ h₂ ⊢
    push_cast
    constructor <;> linarith
  rw [hsum]
  refine hcover.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  exact sum_le_sum_of_subset_of_nonneg hsub fun y _ _ => hF0 _

/-- The maximal inequality for the cube averages of size at most `L`. -/
theorem mul_measureReal_exists_le_lt_cubeAverage_le (p : unitInterval) {F : Config d → ℝ}
    (hF : Measurable F) (hint : Integrable F (percolation d p)) (hF0 : ∀ ω, 0 ≤ F ω) {t : ℝ}
    (ht : 0 ≤ t) (L : ℕ) :
    t * (percolation d p).real {ω | ∃ N ≤ L, t < cubeAverage F N ω} ≤
      4 ^ d * ∫ ω, F ω ∂(percolation d p) := by
  set B := {ω | ∃ N ≤ L, t < cubeAverage F N ω}
  have hB : MeasurableSet B := by
    have : B = ⋃ N ∈ Finset.range (L + 1), {ω | t < cubeAverage F N ω} := by
      ext ω
      simp [B]
    rw [this]
    exact Finset.measurableSet_biUnion _ fun N _ =>
      measurableSet_lt measurable_const (measurable_cubeAverage hF N)
  have hind : ∀ x : Site d,
      Integrable (fun ω => B.indicator 1 (shiftConfig x ω)) (percolation d p) := fun x =>
    integrable_comp_shiftConfig p ((integrable_const (1 : ℝ)).indicator hB) x
  have hint' := integral_mono (((integrable_finsetSum _ fun x _ => hind x)).const_mul t)
    ((integrable_finsetSum _ fun y _ => integrable_comp_shiftConfig p hint y).const_mul (2 ^ d))
    (mul_sum_indicator_le hF0 ht L)
  rw [integral_const_mul, integral_const_mul, integral_finsetSum _ fun x _ => hind x,
    integral_finsetSum _ fun y _ => integrable_comp_shiftConfig p hint y] at hint'
  simp only [integral_comp_shiftConfig p, integral_indicator_one hB, sum_const,
    nsmul_eq_mul] at hint'
  have hQ := card_siteCube_pos (d := d) L
  have hQ2 : ((siteCube (d := d) (2 * L)).card : ℝ) ≤ 2 ^ d * (siteCube (d := d) L).card := by
    rw [card_siteCube, card_siteCube]
    push_cast
    rw [← mul_pow]
    gcongr
    linarith
  have hEF : 0 ≤ ∫ ω, F ω ∂(percolation d p) := integral_nonneg hF0
  have key : ((siteCube (d := d) L).card : ℝ) * (t * (percolation d p).real B) ≤
      ((siteCube (d := d) L).card : ℝ) * (4 ^ d * ∫ ω, F ω ∂(percolation d p)) := by
    calc ((siteCube (d := d) L).card : ℝ) * (t * (percolation d p).real B)
        = t * (((siteCube (d := d) L).card : ℝ) * (percolation d p).real B) := by ring
      _ ≤ 2 ^ d * (((siteCube (d := d) (2 * L)).card : ℝ) * ∫ ω, F ω ∂(percolation d p)) := hint'
      _ ≤ 2 ^ d * ((2 ^ d * (siteCube (d := d) L).card) * ∫ ω, F ω ∂(percolation d p)) := by gcongr
      _ = ((siteCube (d := d) L).card : ℝ) * (4 ^ d * ∫ ω, F ω ∂(percolation d p)) := by
        rw [show (4 : ℝ) ^ d = 2 ^ d * 2 ^ d by rw [← mul_pow]; norm_num]
        ring
  exact le_of_mul_le_mul_left key hQ

/-- **Maximal inequality.** For a nonnegative integrable `F` and `t > 0`,
`ℙ_p(∃ N, cubeAverage F N > t) ≤ 4^d 𝔼_p[F] / t`. -/
theorem measure_exists_lt_cubeAverage_le (p : unitInterval) {F : Config d → ℝ}
    (hF : Measurable F) (hint : Integrable F (percolation d p)) (hF0 : ∀ ω, 0 ≤ F ω) {t : ℝ}
    (ht : 0 < t) :
    percolation d p {ω | ∃ N, t < cubeAverage F N ω} ≤
      ENNReal.ofReal (4 ^ d * (∫ ω, F ω ∂(percolation d p)) / t) := by
  have hunion : {ω | ∃ N, t < cubeAverage F N ω} =
      ⋃ L : ℕ, {ω | ∃ N ≤ L, t < cubeAverage F N ω} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion]
    exact ⟨fun ⟨N, hN⟩ => ⟨N, N, le_rfl, hN⟩, fun ⟨_, N, _, hN⟩ => ⟨N, hN⟩⟩
  have hmono : Monotone fun L : ℕ => {ω | ∃ N ≤ L, t < cubeAverage F N ω} :=
    fun _ _ hLL' _ ⟨N, hN, h⟩ => ⟨N, hN.trans hLL', h⟩
  rw [hunion, hmono.measure_iUnion]
  refine iSup_le fun L => ?_
  rw [← ofReal_measureReal]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [le_div_iff₀ ht, mul_comm]
  exact mul_measureReal_exists_le_lt_cubeAverage_le p hF hint hF0 ht.le L

end SandpileBall

end

end Papers.sandpile_density
