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

public import Papers.sandpile_density.PortAttachments
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp

/-!
# From disjoint attachments to bulk density

A window is partitioned into off-root sets and ordinary sites, including
the roots. Its edge charge is the number of later neighbours in the order
of last topplings. The partition and the identification of the charges are
geometric inputs. The local inequalities come from the pinned histories.

The limit argument uses cube averages directly. The spatial limits and
the probabilistic estimates for the two exit constructions are inputs.
-/

namespace Papers.sandpile_density

@[expose] public section

namespace Sandpile.Density

open Filter Topology Finset
open Sandpile.Duality Sandpile.Attachments

/-- Local data in the order mass, capacity, edge charge, and the four
indicator counts. When the whole cube fires, histories witness all final
counts and the root is earlier than the nonroots. -/
inductive Piece (full : Prop) : ℤ → ℤ → ℤ → ℤ → ℤ → ℤ → ℤ → Prop
  | ordinary (h k b : ℤ) (stable : h ≤ k) (later : full → b ≤ h) :
      Piece full h k b 0 0 0 0
  | bare (r : ℕ) (u : Fin 3 → ℕ)
      (stable : Stable square (square.lap (pinned r u)))
      (legal : full → History square r u ∧ ∀ i, 0 < u i) :
      Piece full (total square.sites (square.lap (pinned r u)))
        (total square.sites square.capacity) (internalEdges square) 1 0 0 0
  | leaf (r : ℕ) (u : Fin 4 → ℕ)
      (stable : Stable leafSquare (leafSquare.lap (pinned r u)))
      (legal : full → History leafSquare r u ∧ ∀ i, 0 < u i) :
      Piece full (total leafSquare.sites (leafSquare.lap (pinned r u)))
        (total leafSquare.sites leafSquare.capacity) (internalEdges leafSquare) 0 1 0 0
  | endRoot (r : ℕ) (u : Fin 7 → ℕ)
      (stable : Stable corner (corner.lap (pinned r u)))
      (legal : full → History corner r u ∧ ∀ i, 0 < u i) :
      Piece full (total corner.sites (corner.lap (pinned r u)))
        (total corner.sites corner.capacity) (internalEdges corner) 0 0 1 0
  | midRoot (r : ℕ) (u : Fin 7 → ℕ)
      (stable : Stable interior (interior.lap (pinned r u)))
      (legal : full → History interior r u ∧ ∀ i, 0 < u i) :
      Piece full (total interior.sites (interior.lap (pinned r u)))
        (total interior.sites interior.capacity) (internalEdges interior) 0 0 0 1

/-- The two inequalities for each type of piece. -/
theorem Piece.bounds {full : Prop} {h k b a l c i : ℤ}
    (t : Piece full h k b a l c i) :
    h + a + c + 2 * i ≤ k ∧ (full → b + l + 2 * c + i ≤ h) := by
  cases t with
  | ordinary h k b hs hb =>
    constructor
    · omega
    · intro hf
      have := hb hf
      omega
  | bare r u hs hl =>
    obtain ⟨hu, he⟩ := square_gains r u hs
    constructor
    · omega
    · intro hf
      have hx := (he (hl hf).1 (hl hf).2).2.2
      omega
  | leaf r u hs hl =>
    obtain ⟨hu, he⟩ := leaf_square_gains r u hs
    constructor
    · omega
    · intro hf
      have hx := (he (hl hf).1 (hl hf).2).2.2
      omega
  | endRoot r u hs hl =>
    obtain ⟨hu, he⟩ := corner_gains r u hs
    constructor
    · omega
    · intro hf
      have hx := (he (hl hf).1 (hl hf).2).2.2
      omega
  | midRoot r u hs hl =>
    obtain ⟨hu, he⟩ := interior_gains r u hs
    constructor
    · omega
    · intro hf
      have hx := (he (hl hf).1 (hl hf).2).2.2
      omega

/-- Each index labels either a single ordinary site or one attachment
minus its root. Edges are charged at their earlier endpoint. -/
structure Window (X I : Type) [DecidableEq X] where
  /-- Whether all vertices in the window have toppled. -/
  full : Bool
  /-- Finite index set partitioning the window into ordinary sites and attachments. -/
  labels : Finset I
  /-- Vertex block associated with each label. -/
  sites : I → Finset X
  disjoint : (labels : Set I).PairwiseDisjoint sites
  /-- Final stable grain height function on the window. -/
  h : X → ℤ
  /-- Stable capacity `deg(x) - 1` at each site. -/
  k : X → ℤ
  /-- Earlier-endpoint internal edge charge `b_U(x)` at each site. -/
  b : X → ℤ
  /-- Indicator count of bare square attachments per label. -/
  bare : I → ℤ
  /-- Indicator count of leaf-square attachments per label. -/
  leaf : I → ℤ
  /-- Indicator count of corner-root ladder attachments per label. -/
  cornerRoot : I → ℤ
  /-- Indicator count of interior-root ladder attachments per label. -/
  interiorRoot : I → ℤ
  pieces : ∀ j ∈ labels, Piece (full = true) (∑ x ∈ sites j, h x)
    (∑ x ∈ sites j, k x) (∑ x ∈ sites j, b x)
    (bare j) (leaf j) (cornerRoot j) (interiorRoot j)

variable {X I : Type} [DecidableEq X]

/-- Sum over the actual vertices of the window, each counted once. -/
def Window.amount (W : Window X I) (f : X → ℤ) : ℤ :=
  ∑ x ∈ W.labels.biUnion W.sites, f x

/-- Unnormalized finite upper and lower inequalities. -/
theorem Window.bounds (W : Window X I) :
    W.amount W.h + (∑ j ∈ W.labels, W.bare j) + (∑ j ∈ W.labels, W.cornerRoot j) +
      2 * (∑ j ∈ W.labels, W.interiorRoot j) ≤ W.amount W.k ∧
    (W.full = true → W.amount W.b + (∑ j ∈ W.labels, W.leaf j) +
      2 * (∑ j ∈ W.labels, W.cornerRoot j) + (∑ j ∈ W.labels, W.interiorRoot j) ≤
      W.amount W.h) := by
  unfold amount
  simp only [sum_biUnion W.disjoint, mul_sum, ← sum_add_distrib]
  exact ⟨sum_le_sum fun j hj => (W.pieces j hj).bounds.1,
    fun hf => sum_le_sum fun j hj => (W.pieces j hj).bounds.2 hf⟩

noncomputable section

/-- Normalized sum over vertices. -/
def Window.mean (W : Window X I) (v : ℝ) (f : X → ℤ) : ℝ :=
  (W.amount f : ℝ) / v

/-- Normalized count of whole attachments. -/
def Window.rate (W : Window X I) (v : ℝ) (f : I → ℤ) : ℝ :=
  ((∑ j ∈ W.labels, f j : ℤ) : ℝ) / v

/-- The area or volume scaling need only be positive. -/
theorem Window.normalized (W : Window X I) {v : ℝ} (hv : 0 < v) :
    W.mean v W.h + W.rate v W.bare + W.rate v W.cornerRoot +
      2 * W.rate v W.interiorRoot ≤ W.mean v W.k ∧
    (W.full = true → W.mean v W.b + W.rate v W.leaf + 2 * W.rate v W.cornerRoot +
      W.rate v W.interiorRoot ≤ W.mean v W.h) := by
  unfold mean rate
  simp only [← mul_div_assoc, ← add_div, div_le_div_iff_of_pos_right hv]
  constructor
  · exact_mod_cast W.bounds.1
  · intro hf
    exact_mod_cast W.bounds.2 hf

/-- Cube averages in ambient units, divided by cluster density. The upper
bound holds without toppling coverage. The lower bound here uses eventual
full coverage, as supplied in an interior cube by the ball theorem. -/
theorem bulk (W : ℕ → Window X I) (v : ℕ → ℝ)
    {θ m ρ a l c i : ℝ} (hθ : 0 < θ) (hv : ∀ᶠ n in atTop, 0 < v n)
    (hh : Tendsto (fun n => (W n).mean (v n) (W n).h) atTop (𝓝 ρ))
    (hk : Tendsto (fun n => (W n).mean (v n) (W n).k) atTop (𝓝 (θ * (2 * m - 1))))
    (hb : Tendsto (fun n => (W n).mean (v n) (W n).b) atTop (𝓝 (θ * m)))
    (ha : Tendsto (fun n => (W n).rate (v n) (W n).bare) atTop (𝓝 a))
    (hl : Tendsto (fun n => (W n).rate (v n) (W n).leaf) atTop (𝓝 l))
    (hc : Tendsto (fun n => (W n).rate (v n) (W n).cornerRoot) atTop (𝓝 c))
    (hi : Tendsto (fun n => (W n).rate (v n) (W n).interiorRoot) atTop (𝓝 i)) :
    ρ / θ ≤ 2 * m - 1 - a / θ - (c + 2 * i) / θ ∧
    ((∀ᶠ n in atTop, (W n).full = true) → m + l / θ + (2 * c + i) / θ ≤ ρ / θ) := by
  constructor
  · have hu := le_of_tendsto_of_tendsto (((hh.add ha).add hc).add (hi.const_mul 2)) hk
      (hv.mono fun n hn => ((W n).normalized hn).1)
    rw [← sub_add_eq_sub_sub, ← add_div, le_sub_iff_add_le, ← add_div,
      div_le_iff₀ hθ]
    linarith only [hu]
  · intro hf
    have hd := le_of_tendsto_of_tendsto (((hb.add hl).add (hc.const_mul 2)).add hi) hh
      ((hv.and hf).mono fun n hn => ((W n).normalized hn.1).2 hn.2)
    calc
      _ = (m * θ + l + (2 * c + i)) / θ := by
        simp only [add_div, mul_div_cancel_right₀ _ hθ.ne']
      _ ≤ _ := (div_le_div_iff_of_pos_right hθ).mpr (by linarith only [hd])

/-- Orientation and local bond factor `A` for the bare square attachment. -/
def A (d : ℕ) (p : ℝ) : ℝ := (d.choose 2 : ℝ) * p ^ 4 * (1 - p) ^ (6*d - 6)

/-- Orientation and local bond factor `B` for the square-with-leaf attachment. -/
def B (d : ℕ) (p : ℝ) : ℝ :=
  (d.choose 2 : ℝ) * (2*d - 2 : ℕ) * p ^ 6 * (1 - p) ^ (8*d - 8)

/-- Orientation and local bond factor `C` for the 2×4 ladder attachments. -/
def C (d : ℕ) (p : ℝ) : ℝ := (d : ℝ) * (d - 1) * p ^ 10 * (1 - p) ^ (14*d - 17)

/-- Last-visit exit-to-infinity multiplier `g_n(p) = (1 - (1 - 1 / n) q^{2d})⁻¹`. -/
def g (d n : ℕ) (p : ℝ) : ℝ := (1 - (1 - 1 / (n : ℝ)) * (1 - p) ^ (2*d))⁻¹

/-- Single-root exit factor from the reflected paths. -/
def beta (d : ℕ) (p : ℝ) : ℝ := p ^ (d + 3) / (1 - (1 - p) ^ (2*d))

/-- The two square types have a common improvement factor. -/
def alpha (d : ℕ) (p : ℝ) : ℝ := max (g d 4 p) (4 * beta d p / p)

/-- Refined lower bound `λ_-^*` on the interior grain density per cluster vertex. -/
def lower (d : ℕ) (p m : ℝ) : ℝ :=
  m + alpha d p * B d p +
    max (g d 8 p) (4 * (1 + 2 / (1 - p)) * beta d p) * C d p

/-- Refined upper bound `λ_+^*` on the interior grain density per cluster vertex. -/
def upper (d : ℕ) (p m : ℝ) : ℝ :=
  2 * m - 1 - alpha d p * A d p -
    max (min 2 (1 - p)⁻¹ * g d 8 p) (4 * (2 + 1 / (1 - p)) * beta d p) * C d p

/-- Choose the larger factor by cases. -/
theorem better {a b y z : ℝ} (ha : a * y ≤ z) (hb : b * y ≤ z) :
    max a b * y ≤ z := by
  rcases le_total a b with h | h
  · rwa [max_eq_right h]
  · rwa [max_eq_left h]

/-- Combine the last-visit and individual root estimates. Here the four
frequencies are already divided by the density of the infinite cluster.
The last-visit ladder estimate uses an unweighted sum of exit events,
so the corner frequency is multiplied by the extra closure cost. -/
theorem sharp {d : ℕ} {p m density a l c i : ℝ}
    (hd : 2 ≤ d) (hp : 0 < p) (hp' : p < 1) (hc : 0 ≤ c) (hi : 0 ≤ i)
    (bare : g d 4 p * A d p ≤ a)
    (leaf : g d 4 p * B d p ≤ l)
    (ladder : g d 8 p * C d p ≤ (1 - p) * c + i)
    (bareRoot : 4 * beta d p / p * A d p ≤ a)
    (leafRoot : 4 * beta d p / p * B d p ≤ l)
    (cornerRoot : 4 * beta d p * C d p / (1 - p) ≤ c)
    (interiorRoot : 4 * beta d p * C d p ≤ i)
    (low : m + l + (2 * c + i) ≤ density)
    (high : density ≤ 2 * m - 1 - a - (c + 2 * i)) :
    m + g d 4 p * B d p + g d 8 p * C d p ≤ lower d p m ∧
    lower d p m ≤ density ∧ density ≤ upper d p m ∧
    upper d p m ≤ 2 * m - 1 - g d 4 p * A d p -
      min 2 (1 - p)⁻¹ * g d 8 p * C d p := by
  have hq : 0 < 1 - p := sub_pos.mpr hp'
  have he : g d 8 p * C d p ≤ 2 * c + i := by
    linarith only [ladder, hc, mul_nonneg hp.le hc]
  have hw : min 2 (1 - p)⁻¹ * g d 8 p * C d p ≤ c + 2 * i := by
    let w := min 2 (1 - p)⁻¹
    have hw0 : 0 ≤ w := le_min (by norm_num) (inv_nonneg.mpr hq.le)
    have hw1 : w * (1 - p) ≤ 1 :=
      (mul_le_mul_of_nonneg_right (min_le_right _ _) hq.le).trans_eq
        (inv_mul_cancel₀ hq.ne')
    have hw2 : w ≤ 2 := min_le_left _ _
    change w * _ * _ ≤ _
    linarith only [mul_le_mul_of_nonneg_left ladder hw0,
      mul_le_mul_of_nonneg_right hw1 hc, mul_le_mul_of_nonneg_right hw2 hi]
  have hl : alpha d p * B d p ≤ l := better leaf leafRoot
  have ha : alpha d p * A d p ≤ a := better bare bareRoot
  have hl' : 4 * (1 + 2 / (1 - p)) * beta d p * C d p ≤ 2 * c + i := by
    rw [div_eq_mul_inv] at cornerRoot ⊢
    linarith only [cornerRoot, interiorRoot]
  have hu' : 4 * (2 + 1 / (1 - p)) * beta d p * C d p ≤ c + 2 * i := by
    rw [div_eq_mul_inv] at cornerRoot ⊢
    linarith only [cornerRoot, interiorRoot]
  have hlc := better he hl'
  have huc := better hw hu'
  have hb0 : 0 ≤ B d p := by unfold B; positivity
  have ha0 : 0 ≤ A d p := by unfold A; positivity
  have hc0 : 0 ≤ C d p := by
    have hd' : 1 ≤ (d : ℝ) := by exact_mod_cast (show 1 ≤ d by omega)
    have hd'' := sub_nonneg.mpr hd'
    unfold C
    positivity
  have hα : g d 4 p ≤ alpha d p := le_max_left _ _
  unfold lower upper
  refine ⟨?_, by linarith only [hl, hlc, low], by linarith only [ha, huc, high], ?_⟩
  · exact add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_right hα hb0))
      (mul_le_mul_of_nonneg_right (le_max_left _ _) hc0)
  · exact sub_le_sub (sub_le_sub le_rfl (mul_le_mul_of_nonneg_right hα ha0))
      (mul_le_mul_of_nonneg_right (le_max_left _ _) hc0)

/-- Bulk bounds in an interior cube. Frequencies a, l, c and i are per
cluster vertex. Their ergodic limits are therefore scaled by θ. -/
theorem bulk_sharp (W : ℕ → Window X I) (v : ℕ → ℝ)
    {d : ℕ} {p θ m ρ a l c i : ℝ} (hd : 2 ≤ d) (hp : 0 < p) (hp' : p < 1)
    (hθ : 0 < θ) (hv : ∀ᶠ n in atTop, 0 < v n) (hf : ∀ᶠ n in atTop, (W n).full)
    (hh : Tendsto (fun n => (W n).mean (v n) (W n).h) atTop (𝓝 ρ))
    (hk : Tendsto (fun n => (W n).mean (v n) (W n).k) atTop (𝓝 (θ * (2 * m - 1))))
    (hb : Tendsto (fun n => (W n).mean (v n) (W n).b) atTop (𝓝 (θ * m)))
    (ha : Tendsto (fun n => (W n).rate (v n) (W n).bare) atTop (𝓝 (a * θ)))
    (hl : Tendsto (fun n => (W n).rate (v n) (W n).leaf) atTop (𝓝 (l * θ)))
    (hc : Tendsto (fun n => (W n).rate (v n) (W n).cornerRoot) atTop (𝓝 (c * θ)))
    (hi : Tendsto (fun n => (W n).rate (v n) (W n).interiorRoot) atTop (𝓝 (i * θ)))
    (hc0 : 0 ≤ c) (hi0 : 0 ≤ i)
    (bare : g d 4 p * A d p ≤ a)
    (leaf : g d 4 p * B d p ≤ l)
    (ladder : g d 8 p * C d p ≤ (1 - p) * c + i)
    (bareRoot : 4 * beta d p / p * A d p ≤ a)
    (leafRoot : 4 * beta d p / p * B d p ≤ l)
    (cornerRoot : 4 * beta d p * C d p / (1 - p) ≤ c)
    (interiorRoot : 4 * beta d p * C d p ≤ i) :
    m + g d 4 p * B d p + g d 8 p * C d p ≤ lower d p m ∧
    lower d p m ≤ ρ / θ ∧ ρ / θ ≤ upper d p m ∧
    upper d p m ≤ 2 * m - 1 - g d 4 p * A d p -
      min 2 (1 - p)⁻¹ * g d 8 p * C d p := by
  obtain ⟨hu, he⟩ := bulk W v hθ hv hh hk hb ha hl hc hi
  apply sharp hd hp hp' hc0 hi0 bare leaf ladder bareRoot leafRoot cornerRoot interiorRoot
  · simpa only [← mul_assoc, ← add_mul, mul_div_cancel_right₀ _ hθ.ne'] using he hf
  · simpa only [← mul_assoc, ← add_mul, mul_div_cancel_right₀ _ hθ.ne'] using hu

/-- The probability of isolation vanishes as p increases to one. -/
theorem isolation_limit {d : ℕ} (hd : 2 ≤ d) :
    Tendsto (fun p : ℝ => (1 - p) ^ (2*d)) (𝓝[<] 1) (𝓝 0) := by
  have hp : Tendsto (fun p : ℝ => p) (𝓝[<] 1) (𝓝 1) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have hq : Tendsto (fun p : ℝ => 1 - p) (𝓝[<] 1) (𝓝 (1 - 1)) :=
    tendsto_const_nhds.sub hp
  have hz : 2 * d ≠ 0 := by omega
  simpa only [sub_self, zero_pow hz] using hq.pow (2 * d)

/-- The last-visit improvement tends to one. -/
theorem g_limit {d : ℕ} (hd : 2 ≤ d) (n : ℕ) :
    Tendsto (g d n) (𝓝[<] 1) (𝓝 1) := by
  have hden := (isolation_limit hd).const_mul (1 - 1 / (n : ℝ))
  have ht := (tendsto_const_nhds (x := (1 : ℝ))).sub hden
  have ht' := ht.inv₀ (by simp)
  unfold g
  simpa only [mul_zero, sub_zero, inv_one] using ht'

/-- The individual root improvement tends to one. -/
theorem beta_limit {d : ℕ} (hd : 2 ≤ d) :
    Tendsto (beta d) (𝓝[<] 1) (𝓝 1) := by
  have hp : Tendsto (fun p : ℝ => p) (𝓝[<] 1) (𝓝 1) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have ht := (tendsto_const_nhds (x := (1 : ℝ))).sub (isolation_limit hd)
  unfold beta
  have h := (hp.pow (d + 3)).div ht (by simp)
  rw [one_pow, sub_zero, div_one] at h
  exact h

/-- The common square coefficient approaches four. -/
theorem square_factor_limit {d : ℕ} (hd : 2 ≤ d) :
    Tendsto (alpha d) (𝓝[<] 1) (𝓝 4) := by
  have hp : Tendsto (fun p : ℝ => p) (𝓝[<] 1) (𝓝 1) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have h := (g_limit hd 4).max (((beta_limit hd).const_mul 4).div hp (by norm_num))
  unfold alpha
  norm_num at h
  exact h

/-- Removing the common power of the closure probability leaves a finite
ladder coefficient. The bounded multiplier may be either of the paper's
two last-visit weights. -/
theorem ladder_limit {d : ℕ} (hd : 2 ≤ d) (x y : ℝ) (hy : 0 < y)
    (base : ℝ → ℝ) (hb : ∀ p, base p ≤ 2) :
    Tendsto (fun p : ℝ =>
      max (base p * g d 8 p) (4 * (x + y / (1 - p)) * beta d p) * C d p /
        (1 - p) ^ (14 * d - 18))
      (𝓝[<] 1) (𝓝 (4 * y * ((d : ℝ) * (d - 1)))) := by
  let F (p : ℝ) := 4 * (x * (1 - p) + y) * beta d p
  let D := (d : ℝ) * (d - 1)
  have hp : Tendsto (fun p : ℝ => p) (𝓝[<] 1) (𝓝 1) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have hq : Tendsto (fun p : ℝ => 1 - p) (𝓝[<] 1) (𝓝 (1 - 1)) :=
    tendsto_const_nhds.sub hp
  have hf : Tendsto F (𝓝[<] 1) (𝓝 (4 * y)) := by
    have h := (hq.const_mul x).add (tendsto_const_nhds (x := y))
    simpa only [F, sub_self, mul_zero, zero_add, mul_one] using
      (h.const_mul 4).mul (beta_limit hd)
  have hg := g_limit hd 8
  have H : Tendsto (fun p : ℝ => F p * (D * p ^ 10)) (𝓝[<] 1) (𝓝 (4 * y * D)) := by
    simpa only [one_pow, mul_one] using hf.mul ((hp.pow 10).const_mul D)
  refine H.congr' ?_
  have hdom : ∀ᶠ p in 𝓝[<] (1 : ℝ), 2 * g d 8 p * (1 - p) < F p :=
    ((hg.const_mul 2).mul hq).eventually_lt hf (by linarith only [hy])
  have hgpos : ∀ᶠ p in 𝓝[<] (1 : ℝ), 0 < g d 8 p :=
    (tendsto_const_nhds (x := (0 : ℝ))).eventually_lt hg (by norm_num)
  filter_upwards [self_mem_nhdsWithin, hdom, hgpos] with p hp' hf' hg'
  have h : 0 < 1 - p := sub_pos.mpr hp'
  have he : 4 * (x + y / (1 - p)) * beta d p = F p / (1 - p) := by
    unfold F
    field_simp
  have hmax : base p * g d 8 p ≤ F p / (1 - p) :=
    (le_div_iff₀ h).mpr ((mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (hb p) hg'.le) h.le).trans hf'.le)
  rw [he, max_eq_right hmax]
  unfold C D
  rw [show 14 * d - 17 = 14 * d - 18 + 1 by omega, pow_succ]
  have hn : (1 - p) ^ (14 * d - 18) ≠ 0 := pow_ne_zero _ h.ne'
  field_simp
  ring

/-- Exact leading coefficients of the excess and deficit ladder terms. -/
theorem ladder_coefficients {d : ℕ} (hd : 2 ≤ d) :
    Tendsto (fun p : ℝ => max (g d 8 p) (4 * (1 + 2 / (1 - p)) * beta d p) *
      C d p / (1 - p) ^ (14 * d - 18))
      (𝓝[<] 1) (𝓝 (8 * ((d : ℝ) * (d - 1)))) ∧
    Tendsto (fun p : ℝ => max (min 2 (1 - p)⁻¹ * g d 8 p)
      (4 * (2 + 1 / (1 - p)) * beta d p) * C d p / (1 - p) ^ (14 * d - 18))
      (𝓝[<] 1) (𝓝 (4 * ((d : ℝ) * (d - 1)))) := by
  constructor
  · simpa only [one_mul, show (4 : ℝ) * 2 = 8 by norm_num] using
      ladder_limit hd 1 2 (by norm_num) (fun _ => 1) (fun _ => by norm_num)
  · simpa only [mul_one] using
      ladder_limit hd 2 1 (by norm_num) (fun p => min 2 (1 - p)⁻¹) (fun _ => min_le_left _ _)

/-- The arithmetic-geometric mean inequality for two route probabilities.
The integer upper bound T covers the rounded leaf exponent as well. -/
theorem paired_routes {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1) {u v t : ℕ}
    (lengths : u + v ≤ 2 * t) : 2 * p ^ t ≤ p ^ u + p ^ v := by
  have hm := pow_le_pow_of_le_one hp hp' lengths
  rw [pow_add, two_mul, pow_add] at hm
  have hsum : (2 * p ^ t) ^ 2 ≤ (p ^ u + p ^ v) ^ 2 := by
    nlinarith only [hm, sq_nonneg (p ^ u - p ^ v)]
  exact le_of_sq_le_sq hsum (by positivity)

/-- Average over the possible first exit sites. Here w is the unconditional
mass of each first choice. Reflection gives the corresponding last choice.
The two individual success estimates use only the probabilities of opening
the chosen routes. The exponent is d + 2 for a bare square and d + 3 for
the other shapes. -/
theorem reflected_exit {Y : Type} (S : Finset Y) (w : Y → ℝ)
    (L : Y → ℕ) (refl : Y → Y) {d t : ℕ} (hd : 2 ≤ d) {p θ π : ℝ}
    (hp : 0 < p) (hp' : p < 1)
    (hw : ∀ x ∈ S, 0 ≤ w x)
    (cover : θ ≤ (1 - (1 - p) ^ (2 * d)) * ∑ x ∈ S, w x)
    (lengths : ∀ x ∈ S, L x + L (refl x) ≤ 2 * t)
    (first : (∑ x ∈ S, w x * p ^ L x) ≤ π)
    (last : (∑ x ∈ S, w x * p ^ L (refl x)) ≤ π) :
    θ * (p ^ t / (1 - (1 - p) ^ (2 * d))) ≤ π := by
  have hden : 0 < 1 - (1 - p) ^ (2 * d) :=
    sub_pos.mpr (pow_lt_one₀ (sub_pos.mpr hp').le (by linarith only [hp]) (by omega))
  have hs : (∑ x ∈ S, w x) * (2 * p ^ t) ≤ π + π := by
    apply le_trans _ (add_le_add first last)
    rw [sum_mul, ← sum_add_distrib]
    apply sum_le_sum
    intro x hx
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_left (paired_routes hp.le hp'.le (lengths x hx)) (hw x hx)
  have hW := (div_le_iff₀ hden).mpr (cover.trans_eq (mul_comm _ _))
  calc
    _ = θ / (1 - (1 - p) ^ (2*d)) * p ^ t := by ring
    _ ≤ (∑ x ∈ S, w x) * p ^ t := mul_le_mul_of_nonneg_right hW (pow_nonneg hp.le _)
    _ ≤ π := by linarith only [hs]

end

end Sandpile.Density

end

end Papers.sandpile_density
