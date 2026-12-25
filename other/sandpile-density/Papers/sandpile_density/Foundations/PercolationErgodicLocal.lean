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
public import Papers.sandpile_density.Foundations.NestedStrongLaw
public import Mathlib.Logic.Function.DependsOn
public import Mathlib.Probability.Independence.InfinitePi

/-!
# Cube averages of local functions of bond percolation

For a function `F` of the configuration, its average over the cube `[-N, N]^d` is
`|Q_N|⁻¹ ∑_{x ∈ Q_N} F (shiftConfig x ω)`. This file proves the ergodic theorem for these cube
averages when `F` is integrable and *local*, that is, depends only on the bonds with lower
endpoint in a fixed cube `[-k, k]^d`.

The proof reduces to the strong law of large numbers. Put `m = 2k + 1` and split `ℤ^d` into the
`m^d` cosets of `m ℤ^d`. Two distinct vertices `x, y` of the same coset differ by at least `m` in
some coordinate, so the translated cubes `x + [-k, k]^d` and `y + [-k, k]^d` are disjoint, and
`F ∘ shiftConfig x`, `F ∘ shiftConfig y` are independent under the product measure. They also
have the law of `F`, by translation invariance. The strong law along the increasing sets
`Q_N ∩ (coset)` (`ae_tendsto_average_of_monotone`) gives the convergence of the average over each
coset, and the cube average is a convex combination of these.

## Main definitions

* `siteCube N`: the cube `ℤ^d ∩ [-N, N]^d`, as a finite set.
* `cubeBonds k`: the bonds whose lower endpoint lies in `siteCube k`.
* `cubeAverage F N ω`: the average of `F (shiftConfig x ω)` over `x ∈ siteCube N`.

## Main statements

* `indepFun_of_dependsOn`: functions of disjoint finite sets of bonds are independent.
* `ae_tendsto_cubeAverage_of_dependsOn`: the ergodic theorem for integrable local functions.
-/

namespace Papers.sandpile_density

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology Finset

namespace SandpileBall

variable {d : ℕ}

/-! ### Cubes centered at the origin and cube averages -/

/-- The cube `ℤ^d ∩ [-N, N]^d`, as a finite set. -/
def siteCube (N : ℕ) : Finset (Site d) := Fintype.piFinset fun _ => Finset.Icc (-(N : ℤ)) N

lemma mem_siteCube {N : ℕ} {x : Site d} : x ∈ siteCube N ↔ ∀ i, |x i| ≤ N := by
  simp only [siteCube, Fintype.mem_piFinset, Finset.mem_Icc, abs_le]

lemma card_siteCube (N : ℕ) : (siteCube (d := d) N).card = (2 * N + 1) ^ d := by
  rw [siteCube, Fintype.card_piFinset, prod_const, card_univ, Fintype.card_fin, Int.card_Icc]
  congr 1
  omega

lemma card_siteCube_pos (N : ℕ) : 0 < ((siteCube (d := d) N).card : ℝ) := by
  rw [card_siteCube]
  positivity

lemma siteCube_mono : Monotone (siteCube (d := d)) := fun _ _ h _ hx =>
  mem_siteCube.2 fun i => (mem_siteCube.1 hx i).trans (by exact_mod_cast h)

/-- The average of `F (shiftConfig x ω)` over the vertices `x` of the cube `siteCube N`. -/
noncomputable def cubeAverage (F : Config d → ℝ) (N : ℕ) (ω : Config d) : ℝ :=
  ((siteCube (d := d) N).card : ℝ)⁻¹ * ∑ x ∈ siteCube N, F (shiftConfig x ω)

lemma shiftConfig_shiftConfig (x y : Site d) (ω : Config d) :
    shiftConfig x (shiftConfig y ω) = shiftConfig (x + y) ω := by
  funext b
  simp only [shiftConfig, add_assoc]

lemma measurable_shiftConfig (v : Site d) : Measurable (shiftConfig v) :=
  measurable_pi_iff.2 fun _ => measurable_pi_apply _

/-! ### Local functions -/

/-- The bonds whose lower endpoint lies in `siteCube k`. -/
def cubeBonds (k : ℕ) : Finset (Bond d) := siteCube k ×ˢ univ

lemma mem_cubeBonds {k : ℕ} {b : Bond d} : b ∈ cubeBonds k ↔ b.1 ∈ siteCube k := by
  simp [cubeBonds]

lemma cubeBonds_mono : Monotone (cubeBonds (d := d)) := fun _ _ h _ hb =>
  mem_cubeBonds.2 (siteCube_mono h (mem_cubeBonds.1 hb))

/-- A function of the states of finitely many bonds is measurable. -/
lemma measurable_of_dependsOn {F : Config d → ℝ} {S : Finset (Bond d)}
    (hF : DependsOn F (S : Set (Bond d))) : Measurable F := fun _ _ =>
  measurableSet_of_local S.finite_toSet fun ω ω' h => by
    rw [Set.mem_preimage, Set.mem_preimage, hF h]

/-- A function of the bonds of `S`, composed with `shiftConfig x`, is a function of the bonds of
`S` translated by `x`. -/
lemma dependsOn_comp_shiftConfig {F : Config d → ℝ} {S : Finset (Bond d)}
    (hF : DependsOn F (S : Set (Bond d))) (x : Site d) :
    DependsOn (fun ω => F (shiftConfig x ω))
      ((S.image fun b : Bond d => (b.1 + x, b.2) : Finset (Bond d)) : Set (Bond d)) :=
  fun _ _ h => hF fun _ hb => h _ (Finset.mem_coe.2 (mem_image_of_mem _ hb))

/-- Under bond percolation, functions of the states of two disjoint finite sets of bonds are
independent. -/
theorem indepFun_of_dependsOn (p : unitInterval) {F G : Config d → ℝ} {S T : Finset (Bond d)}
    (hF : DependsOn F (S : Set (Bond d))) (hG : DependsOn G (T : Set (Bond d)))
    (hST : Disjoint S T) : IndepFun F G (percolation d p) := by
  classical
  have hcoord : iIndepFun (fun (b : Bond d) (ω : Config d) => ω b) (percolation d p) :=
    iIndepFun_infinitePi (P := fun _ : Bond d => bernoulliMeasure true false p)
      (X := fun _ => id) fun _ => measurable_id
  have hind := hcoord.indepFun_finset S T hST fun b => measurable_pi_apply b
  let f : (S → Bool) → ℝ := fun η => F fun b => if hb : b ∈ S then η ⟨b, hb⟩ else false
  let g : (T → Bool) → ℝ := fun η => G fun b => if hb : b ∈ T then η ⟨b, hb⟩ else false
  have hFf : F = f ∘ fun ω (b : S) => ω b := by
    funext ω
    exact hF fun b hb => by simp [Finset.mem_coe.1 hb]
  have hGg : G = g ∘ fun ω (b : T) => ω b := by
    funext ω
    exact hG fun b hb => by simp [Finset.mem_coe.1 hb]
  rw [hFf, hGg]
  exact hind.comp (measurable_of_countable f) (measurable_of_countable g)

/-- Translation invariance: `F ∘ shiftConfig x` has the law of `F`. -/
lemma identDistrib_comp_shiftConfig (p : unitInterval) {F : Config d → ℝ} (hF : Measurable F)
    (x : Site d) :
    IdentDistrib (fun ω => F (shiftConfig x ω)) F (percolation d p) (percolation d p) where
  aemeasurable_fst := (hF.comp (measurable_shiftConfig x)).aemeasurable
  aemeasurable_snd := hF.aemeasurable
  map_eq := by
    change Measure.map (F ∘ shiftConfig x) _ = _
    rw [← Measure.map_map hF (measurable_shiftConfig x),
      (measurePreserving_shiftConfig p x).map_eq]

/-! ### Cosets of `m ℤ^d` -/

/-- The residues modulo `m` of the coordinates of a vertex. -/
def siteResidue (m : ℕ) (x : Site d) : Site d := fun i => x i % m

/-- Translates of `cubeBonds k` by two distinct vertices of the same coset of `(2k + 1) ℤ^d` are
disjoint. -/
lemma disjoint_image_cubeBonds {k : ℕ} {x y : Site d}
    (hxy : siteResidue (2 * k + 1) x = siteResidue (2 * k + 1) y) (hne : x ≠ y) :
    Disjoint ((cubeBonds k).image fun b : Bond d => (b.1 + x, b.2))
      ((cubeBonds k).image fun b : Bond d => (b.1 + y, b.2)) := by
  refine Finset.disjoint_left.2 fun b hb hb' => hne ?_
  obtain ⟨⟨z, i⟩, hz, rfl⟩ := mem_image.1 hb
  obtain ⟨⟨z', i'⟩, hz', heq⟩ := mem_image.1 hb'
  have hzz : z' + y = z + x := (Prod.ext_iff.1 heq).1
  funext j
  have hres : x j ≡ y j [ZMOD (2 * k + 1 : ℕ)] := congrFun hxy j
  have hdvd : ((2 * k + 1 : ℕ) : ℤ) ∣ x j - y j := hres.symm.dvd
  have h1 := mem_siteCube.1 (mem_cubeBonds.1 hz) j
  have h2 := mem_siteCube.1 (mem_cubeBonds.1 hz') j
  have h3 : z' j + y j = z j + x j := congrFun hzz j
  rw [abs_le] at h1 h2
  have habs : |x j - y j| < ((2 * k + 1 : ℕ) : ℤ) := by
    rw [abs_lt]
    push_cast
    constructor <;> linarith
  exact sub_eq_zero.1 (Int.eq_zero_of_abs_lt_dvd hdvd habs)

/-- The residue classes modulo `m`, represented in `[0, m)^d`. -/
def residueClasses (m : ℕ) : Finset (Site d) :=
  Fintype.piFinset fun _ => Finset.Ico (0 : ℤ) m

lemma siteResidue_mem_residueClasses {m : ℕ} (hm : 0 < m) (x : Site d) :
    siteResidue m x ∈ residueClasses m := by
  refine Fintype.mem_piFinset.2 fun i => Finset.mem_Ico.2 ⟨?_, ?_⟩
  · exact Int.emod_nonneg _ (by exact_mod_cast hm.ne')
  · exact Int.emod_lt_of_pos _ (by exact_mod_cast hm)

/-- The vertices of `siteCube N` in the residue class `r`. -/
def cubeCoset (m : ℕ) (r : Site d) (N : ℕ) : Finset (Site d) :=
  {x ∈ siteCube N | siteResidue m x = r}

lemma cubeCoset_mono (m : ℕ) (r : Site d) : Monotone (cubeCoset m r) := fun _ _ h =>
  filter_subset_filter _ (siteCube_mono h)

/-- In positive dimension each residue class meets the cube `siteCube N` in a number of vertices
tending to infinity. -/
lemma tendsto_card_cubeCoset (hd : 0 < d) {m : ℕ} (hm : 0 < m) {r : Site d}
    (hr : r ∈ residueClasses m) :
    Tendsto (fun N => (cubeCoset m r N).card) atTop atTop := by
  have hr' : ∀ i, 0 ≤ r i ∧ r i < m := fun i => Finset.mem_Ico.1 (Fintype.mem_piFinset.1 hr i)
  refine tendsto_atTop.2 fun M => eventually_atTop.2 ⟨m * M, fun N hN => ?_⟩
  let f : ℕ → Site d := fun j i => r i + m * j
  have hmaps : Set.MapsTo f (range M : Finset ℕ) (cubeCoset m r N) := by
    intro j hj
    have hj' : j + 1 ≤ M := mem_range.1 hj
    refine mem_filter.2 ⟨mem_siteCube.2 fun i => ?_, funext fun i => ?_⟩
    · obtain ⟨h0, h1⟩ := hr' i
      have hjM : ((m * j + m : ℕ) : ℤ) ≤ N :=
        Nat.cast_le.2 ((Nat.mul_le_mul_left m hj').trans hN)
      have hmj : (0 : ℤ) ≤ m * j := by positivity
      push_cast at hjM
      rw [abs_le]
      constructor <;> linarith
    · obtain ⟨h0, h1⟩ := hr' i
      change (r i + m * j) % (m : ℤ) = r i
      rw [Int.add_mul_emod_self_left, Int.emod_eq_of_lt h0 h1]
  have hinj : Set.InjOn f (range M : Finset ℕ) := by
    intro j _ j' _ hjj
    have := congrFun hjj ⟨0, hd⟩
    simp only [f, add_right_inj] at this
    exact_mod_cast mul_left_cancel₀ (by exact_mod_cast hm.ne' : (m : ℤ) ≠ 0) this
  simpa using card_le_card_of_injOn f hmaps hinj

lemma sum_cubeCoset (m : ℕ) (hm : 0 < m) (N : ℕ) (f : Site d → ℝ) :
    ∑ r ∈ residueClasses (d := d) m, ∑ x ∈ cubeCoset m r N, f x = ∑ x ∈ siteCube N, f x :=
  sum_fiberwise_of_maps_to (fun x _ => siteResidue_mem_residueClasses hm x) f

lemma card_mul_average {α : Type*} (s : Finset α) (f : α → ℝ) :
    (s.card : ℝ) * ((s.card : ℝ)⁻¹ * ∑ x ∈ s, f x) = ∑ x ∈ s, f x := by
  rcases s.eq_empty_or_nonempty with rfl | hs
  · simp
  · rw [← mul_assoc, mul_inv_cancel₀ (by exact_mod_cast hs.card_pos.ne'), one_mul]

/-! ### The ergodic theorem for local functions -/

/-- The cube averages converge in the trivial dimension `d = 0`, where there is a single
configuration. -/
lemma ae_tendsto_cubeAverage_dim_zero (p : unitInterval) (F : Config 0 → ℝ) :
    ∀ᵐ ω ∂(percolation 0 p), Tendsto (fun N => cubeAverage F N ω) atTop
      (𝓝 (∫ ω, F ω ∂(percolation 0 p))) := by
  refine Eventually.of_forall fun ω => ?_
  have hF : F = fun _ => F ω := funext fun ω' => congrArg F (Subsingleton.elim _ _)
  have hav : ∀ N, cubeAverage F N ω = F ω := by
    intro N
    rw [cubeAverage, hF, sum_const, nsmul_eq_mul, ← mul_assoc,
      inv_mul_cancel₀ (card_siteCube_pos N).ne', one_mul]
  simp only [hav]
  rw [hF, integral_const, probReal_univ, one_smul]
  exact tendsto_const_nhds

/-- **Ergodic theorem for local functions.** If `F` is integrable and only depends on the bonds
with lower endpoint in `siteCube k`, then almost surely the cube averages of `F` converge to
`𝔼[F]`. -/
theorem ae_tendsto_cubeAverage_of_dependsOn (p : unitInterval) {F : Config d → ℝ} {k : ℕ}
    (hF : DependsOn F ((cubeBonds k : Finset (Bond d)) : Set (Bond d)))
    (hint : Integrable F (percolation d p)) :
    ∀ᵐ ω ∂(percolation d p), Tendsto (fun N => cubeAverage F N ω) atTop
      (𝓝 (∫ ω, F ω ∂(percolation d p))) := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · exact ae_tendsto_cubeAverage_dim_zero p F
  set μ := percolation d p
  set m := 2 * k + 1 with hm_def
  have hm : 0 < m := Nat.succ_pos _
  have hFm := measurable_of_dependsOn hF
  -- the strong law on each residue class
  have hcoset : ∀ r ∈ residueClasses (d := d) m, ∀ᵐ ω ∂μ,
      Tendsto (fun N => ((cubeCoset m r N).card : ℝ)⁻¹ *
        ∑ x ∈ cubeCoset m r N, F (shiftConfig x ω)) atTop (𝓝 (∫ ω, F ω ∂μ)) := by
    intro r hr
    refine ae_tendsto_average_of_monotone (cubeCoset_mono m r) (tendsto_card_cubeCoset hd hm hr)
      hint (fun N x hx y hy hxy => ?_) fun N x _ => identDistrib_comp_shiftConfig p hFm x
    refine indepFun_of_dependsOn p (dependsOn_comp_shiftConfig hF x)
      (dependsOn_comp_shiftConfig hF y) (disjoint_image_cubeBonds ?_ hxy)
    rw [(mem_filter.1 hx).2, (mem_filter.1 hy).2]
  filter_upwards [(eventually_all_finset _).2 hcoset] with ω hω
  set E := ∫ ω, F ω ∂μ
  set R := residueClasses (d := d) m
  set avg : Site d → ℕ → ℝ := fun r N => ((cubeCoset m r N).card : ℝ)⁻¹ *
    ∑ x ∈ cubeCoset m r N, F (shiftConfig x ω) with havg
  -- the cube average is a convex combination of the averages over the residue classes
  have hbound : ∀ N, |cubeAverage F N ω - E| ≤ ∑ r ∈ R, |avg r N - E| := by
    intro N
    set Q := ((siteCube (d := d) N).card : ℝ)
    have hQ : 0 < Q := card_siteCube_pos N
    have hcard : Q = ∑ r ∈ R, ((cubeCoset m r N).card : ℝ) := by
      simp only [Q]
      rw [card_eq_sum_card_fiberwise (fun x _ => siteResidue_mem_residueClasses hm x)]
      push_cast
      rfl
    have hdiff : cubeAverage F N ω - E =
        Q⁻¹ * ∑ r ∈ R, ((cubeCoset m r N).card : ℝ) * (avg r N - E) := by
      simp_rw [mul_sub, havg, card_mul_average]
      rw [sum_sub_distrib, sum_cubeCoset m hm N, ← sum_mul, ← hcard, mul_sub, ← mul_assoc,
        inv_mul_cancel₀ hQ.ne', one_mul, cubeAverage]
    rw [hdiff, abs_mul, abs_inv, abs_of_pos hQ]
    calc Q⁻¹ * |∑ r ∈ R, ((cubeCoset m r N).card : ℝ) * (avg r N - E)|
        ≤ Q⁻¹ * ∑ r ∈ R, Q * |avg r N - E| := by
          gcongr
          refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun r _ => ?_)
          rw [abs_mul, Nat.abs_cast]
          gcongr
          exact Nat.cast_le.2 (card_le_card (filter_subset _ _))
      _ = ∑ r ∈ R, |avg r N - E| := by
          rw [← mul_sum, ← mul_assoc, inv_mul_cancel₀ hQ.ne', one_mul]
  have hsum : Tendsto (fun N => ∑ r ∈ R, |avg r N - E|) atTop (𝓝 0) := by
    simpa using tendsto_finsetSum R fun r hr => ((hω r hr).sub_const E).abs
  rw [tendsto_iff_norm_sub_tendsto_zero]
  exact squeeze_zero (fun N => norm_nonneg _) (fun N => hbound N) hsum

end SandpileBall

end

end Papers.sandpile_density
