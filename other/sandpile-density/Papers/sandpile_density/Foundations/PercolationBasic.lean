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

public import Papers.sandpile_density.Foundations.LatticeBasic
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Probability.ProductMeasure
public import Mathlib.Probability.Distributions.Bernoulli
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Bond percolation on `ℤ^d`

A configuration assigns to each bond the value `true` (open) or `false` (closed). Bond
percolation with parameter `p` is the product of Bernoulli measures giving mass `p` to `true`.

## Main definitions

* `Config d`: bond configurations.
* `openGraph ω`: the graph on `ℤ^d` whose edges are the open bonds of `ω`.
* `degree ω x`: the number of open bonds at `x`.
* `laplacian ω h x = ∑_{y ∼ x} (h x - h y)`, the sum over open bonds at `x`. It equals `-Δ h`.
* `cluster ω x`, `infiniteCluster ω`: the open cluster of `x` and the set of sites whose open
  cluster is infinite.
* `percolation d p`: the law of bond percolation.
* `percolationProbability d p = ℙ_p(0 ∈ infiniteCluster)` and `criticalProbability d`.
-/

namespace Papers.sandpile_density

@[expose] public section

open MeasureTheory ProbabilityTheory

namespace SandpileBall

variable {d : ℕ}

/-- A bond configuration on `ℤ^d`; the bond `b` is open when `ω b = true`. -/
abbrev Config (d : ℕ) := Bond d → Bool

/-- Two sites are adjacent in `ω` when they are joined by an open bond. -/
def OpenAdj (ω : Config d) (x y : Site d) : Prop :=
  ∃ i : Fin d, (y = x + unitVec i ∧ ω (x, i) = true) ∨ (x = y + unitVec i ∧ ω (y, i) = true)

lemma OpenAdj.symm {ω : Config d} {x y : Site d} (h : OpenAdj ω x y) : OpenAdj ω y x := by
  obtain ⟨i, hi⟩ := h
  exact ⟨i, hi.symm⟩

lemma OpenAdj.ne {ω : Config d} {x y : Site d} (h : OpenAdj ω x y) : x ≠ y := by
  obtain ⟨i, (⟨rfl, -⟩ | ⟨rfl, -⟩)⟩ := h
  · exact fun h => add_unitVec_ne_self x i h.symm
  · exact add_unitVec_ne_self y i

/-- The graph on `ℤ^d` whose edges are the open bonds. -/
def openGraph (ω : Config d) : SimpleGraph (Site d) where
  Adj := OpenAdj ω
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun _ h => h.ne rfl⟩

/-- `1` if the bond is open and `0` otherwise. -/
def bondIndicator (ω : Config d) (b : Bond d) : ℕ := if ω b then 1 else 0

/-- The number of open bonds at `x`. -/
def degree (ω : Config d) (x : Site d) : ℕ :=
  ∑ i : Fin d, (bondIndicator ω (x, i) + bondIndicator ω (x - unitVec i, i))

/-- Minus the graph Laplacian of the open bonds:
`laplacian ω h x = ∑_{y ∼ x} (h x - h y) = -Δ h(x)`. -/
def laplacian {G : Type*} [AddCommGroup G] (ω : Config d) (h : Site d → G) (x : Site d) : G :=
  ∑ i : Fin d,
    ((if ω (x, i) then h x - h (x + unitVec i) else 0) +
      (if ω (x - unitVec i, i) then h x - h (x - unitVec i) else 0))

/-- The open cluster of `x`: all sites joined to `x` by a path of open bonds. -/
def cluster (ω : Config d) (x : Site d) : Set (Site d) := {y | (openGraph ω).Reachable x y}

/-- The sites whose open cluster is infinite. Almost surely in the supercritical regime there is
exactly one infinite cluster, so this is *the* infinite cluster. -/
def infiniteCluster (ω : Config d) : Set (Site d) := {x | (cluster ω x).Infinite}

/-- Bond percolation with parameter `p` on `ℤ^d`: the bonds are independent and each is open
with probability `p`. -/
noncomputable def percolation (d : ℕ) (p : unitInterval) : Measure (Config d) :=
  Measure.infinitePi (fun _ : Bond d => bernoulliMeasure true false p)

/-- The percolation probability `θ(p) = ℙ_p(0 ∈ infiniteCluster)`. -/
noncomputable def percolationProbability (d : ℕ) (p : unitInterval) : ℝ :=
  (percolation d p).real {ω | (0 : Site d) ∈ infiniteCluster ω}

/-- The critical probability `p_c(d) = sup {p : θ(p) = 0}` of bond percolation on `ℤ^d`. -/
noncomputable def criticalProbability (d : ℕ) : ℝ :=
  sSup {q : ℝ | ∃ hq : q ∈ unitInterval, percolationProbability d ⟨q, hq⟩ = 0}

/-- The lattice cube `ℤ^d ∩ (z + [-N, N]^d)`. -/
def latticeCube (z : Site d) (N : ℕ) : Set (Site d) := {x | ∀ i, |x i - z i| ≤ N}

/-- The open graph restricted to a set of sites. -/
def openGraphIn (ω : Config d) (Q : Set (Site d)) : SimpleGraph (Site d) where
  Adj x y := OpenAdj ω x y ∧ x ∈ Q ∧ y ∈ Q
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.2, h.2.1⟩⟩
  loopless := ⟨fun _ h => h.1.ne rfl⟩

/-- The triadic cube `□_m(z)` of side `3^m` centered at `z`. -/
def triadicCube (m : ℕ) (z : Site d) : Set (Site d) := {x | ∀ i, 2 * |x i - z i| < 3 ^ m}

/-- The length scale `R = n^{1/d}` of the sandpile with `n` grains. -/
noncomputable def scale (d n : ℕ) : ℝ := (n : ℝ) ^ ((1 : ℝ) / d)

/-- The scaled position `X_x = (x - o) / R` of a site, `R = n^{1/d}`. -/
noncomputable def scaledPosition (d : ℕ) (o : Site d) (n : ℕ) (x : Site d) : Space d :=
  (scale d n)⁻¹ • (toEuclidean x - toEuclidean o)

/-- The scale is nonnegative. -/
theorem scale_nonneg (d n : ℕ) : 0 ≤ scale d n :=
  Real.rpow_nonneg (Nat.cast_nonneg n) _

/-- The scale is positive as soon as there is a grain. -/
theorem scale_pos (d : ℕ) {n : ℕ} (hn : 0 < n) : 0 < scale d n :=
  Real.rpow_pos_of_pos (Nat.cast_pos.2 hn) _

/-- `R^d = n` for `R = n^{1/d}`, in dimension `d ≥ 1`. -/
theorem scale_pow (hd : d ≠ 0) (n : ℕ) : scale d n ^ d = n := by
  rw [scale, one_div, Real.rpow_inv_natCast_pow (Nat.cast_nonneg n) hd]

/-- `R^d = n` for `R = n^{1/d}`, with a real exponent, in dimension `d ≥ 1`. -/
theorem scale_rpow (hd : d ≠ 0) (n : ℕ) : scale d n ^ (d : ℝ) = n := by
  rw [Real.rpow_natCast, scale_pow hd]

/-- With no grain the scale vanishes, in dimension `d ≥ 1`. -/
theorem scale_zero (hd : d ≠ 0) : scale d 0 = 0 := by
  have h := scale_pow hd 0
  rw [Nat.cast_zero] at h
  exact (pow_eq_zero_iff hd).1 h

/-- The scale tends to infinity with the number of grains, in dimension `d ≥ 1`. -/
theorem tendsto_scale_atTop (hd : d ≠ 0) :
    Filter.Tendsto (fun n : ℕ => scale d n) Filter.atTop Filter.atTop :=
  (tendsto_rpow_atTop (by positivity : (0 : ℝ) < 1 / d)).comp tendsto_natCast_atTop_atTop

lemma cluster_eq_of_openAdj {ω : Config d} {x y : Site d} (hxy : OpenAdj ω x y) :
    cluster ω y = cluster ω x := by
  have hr : (openGraph ω).Reachable x y := SimpleGraph.Adj.reachable hxy
  ext z
  exact ⟨fun hz => hr.trans hz, fun hz => hr.symm.trans hz⟩

/-- An open neighbor of a vertex of the infinite cluster lies in the infinite cluster. -/
lemma mem_infiniteCluster_of_openAdj {ω : Config d} {x y : Site d}
    (hx : x ∈ infiniteCluster ω) (hxy : OpenAdj ω x y) : y ∈ infiniteCluster ω := by
  change (cluster ω y).Infinite
  rw [cluster_eq_of_openAdj hxy]
  exact hx

lemma abs_unitVec_apply_le (i k : Fin d) : |unitVec i k| ≤ 1 := by
  by_cases h : k = i <;> simp [unitVec, h]

lemma OpenAdj.abs_sub_apply_le {ω : Config d} {x y : Site d} (h : OpenAdj ω x y) (k : Fin d) :
    |y k - x k| ≤ 1 := by
  obtain ⟨i, ⟨rfl, -⟩ | ⟨rfl, -⟩⟩ := h
  · simpa using abs_unitVec_apply_le i k
  · simpa using abs_unitVec_apply_le i k

lemma abs_sub_apply_le_dist (x y : Site d) (k : Fin d) :
    |(x k : ℝ) - y k| ≤ dist (toEuclidean x) (toEuclidean y) := by
  simpa [Real.dist_eq] using PiLp.dist_apply_le (toEuclidean x) (toEuclidean y) k

/-- An open path from a vertex of `Q` to a vertex outside `Q` first exits `Q` through an open bond
`w ∼ w'` with `w ∈ Q`, `w' ∉ Q`, and `w` is joined to the starting point inside `Q`. -/
lemma exists_exit_of_reachable {ω : Config d} {Q : Set (Site d)} {x u : Site d} (hx : x ∈ Q)
    (hu : u ∉ Q) (h : (openGraph ω).Reachable x u) :
    ∃ w ∈ Q, (openGraphIn ω Q).Reachable x w ∧ ∃ w' ∉ Q, OpenAdj ω w w' := by
  obtain ⟨p⟩ := h
  induction p with
  | nil => exact absurd hx hu
  | @cons a b c hab p ih =>
    by_cases hb : b ∈ Q
    · obtain ⟨w, hwQ, hbw, hw'⟩ := ih hb hu
      exact ⟨w, hwQ, (SimpleGraph.Adj.reachable (G := openGraphIn ω Q) ⟨hab, hx, hb⟩).trans hbw,
        hw'⟩
    · exact ⟨a, hx, .refl a, b, hb, hab⟩

/-- Above the critical probability, the percolation probability `θ(p)` is strictly positive. -/
theorem percolationProbability_pos {p : unitInterval} (hpc : criticalProbability d < p) :
    0 < percolationProbability d p := by
  have hnn : 0 ≤ percolationProbability d p := measureReal_nonneg
  refine hnn.lt_of_ne' fun h0 => hpc.not_ge ?_
  exact le_csSup ⟨1, fun _ ⟨hq, _⟩ => hq.2⟩ ⟨p.property, h0⟩

end SandpileBall

end

end Papers.sandpile_density
