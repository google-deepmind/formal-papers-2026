/-
Copyright (c) 2026 Thomas Nagler. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Thomas Nagler
-/
module

public import PaperLib.Analysis.Approximation.ReluNetwork.Basic
public import Mathlib.Analysis.Calculus.ContDiff.FTaylorSeries
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Algebra.Group.ForwardDiff
import Mathlib.Analysis.Calculus.TangentCone.Pi
import Mathlib.Analysis.Calculus.TangentCone.Real

/-!
# Setup and notation (arXiv:2610.22693v1, Section 2)

This file formalizes the objects of Section 2 of *Optimal approximation of smooth functions by
ReLU neural networks*, together with the auxiliary notions used in Sections 3–4:

* `multiIndexPartial` : the multi-index partial derivative `∂^α f` within a set;
* `holderClass` : the Hölder class `𝓗^s_C([a, b])` of Definition 2.1;
* `fnnClass` : the class `𝓕_{d₀,d₁}(N, L, B)` of fully connected ReLU networks of
  Definition 2.2, built on PaperLib's `ReluNetwork.Params` / `ReluNetwork.eval` together with
  an output bias `v_L`;
* `approxRate` : the rate `ε_{N,L} = (N² L² log N)^{-s/D}`;
* `clip`, `fwdDiffIter`, `modulusOfContinuity`, `triflingRegion`, `gridPoint`,
  `multiIndexFactorial`, `monomial`, `IsMedian`;
* a few basic facts used throughout: `length_multiIndexDirs`, `multiIndexPartial_zero`,
  `uniqueDiffOn_unitCube`, `clip_mem`.

Coordinates of `Fin D → ℝ` carry the sup norm, so `‖x - y‖` is `‖x - y‖_∞` as in the paper.
-/

public section

noncomputable section

open ReluNetwork

namespace Papers.arxiv_2610_22693

/-! ### Multi-indices -/

/-- The coordinate directions of a multi-index `α : Fin D → ℕ`, listing coordinate `j`
exactly `α j` times (in increasing order of `j`). -/
@[expose] def multiIndexDirs {D : ℕ} (α : Fin D → ℕ) : List (Fin D) :=
  (List.finRange D).flatMap fun j ↦ List.replicate (α j) j

/-- The order `‖α‖₁ = ∑ⱼ αⱼ` of a multi-index. -/
@[expose] def multiIndexOrder {D : ℕ} (α : Fin D → ℕ) : ℕ :=
  ∑ j, α j

/-- The factorial `α! = ∏ⱼ αⱼ!` of a multi-index. -/
@[expose] def multiIndexFactorial {D : ℕ} (α : Fin D → ℕ) : ℕ :=
  ∏ j, (α j).factorial

/-- The monomial `x^α = ∏ⱼ xⱼ^{αⱼ}`. -/
@[expose] def monomial {D : ℕ} (α : Fin D → ℕ) (x : Fin D → ℝ) : ℝ :=
  ∏ j, x j ^ α j

/-- The multi-index partial derivative `∂^α f(x) = ∂₁^{α₁} ⋯ ∂_D^{α_D} f(x)` taken within the
set `S`: the `‖α‖₁`-th iterated derivative within `S`, evaluated on the standard basis vectors
listed by `multiIndexDirs α`. -/
@[expose] def multiIndexPartial {D : ℕ} (α : Fin D → ℕ) (f : (Fin D → ℝ) → ℝ)
    (S : Set (Fin D → ℝ)) (x : Fin D → ℝ) : ℝ :=
  iteratedFDerivWithin ℝ (multiIndexDirs α).length f S x
    (fun k ↦ Pi.single ((multiIndexDirs α).get k) 1)

/-! ### Hölder classes (Definition 2.1) -/

/-- The Hölder class `𝓗^s_C(S)` of Definition 2.1 on the closed box `S = [a, b] ⊆ ℝ^D`, with
`m = ⌈s⌉ - 1`: functions that are `m` times continuously differentiable on `S`, whose partial
derivatives of order at most `m` are bounded by `C` on `S`, and whose partial derivatives of
order exactly `m` satisfy `|∂^α f(x) - ∂^α f(y)| ≤ C ‖x - y‖_∞^{s - m}` for `x ≠ y` in `S`. -/
@[expose] def holderClass {D : ℕ} (s C : ℝ) (a b : Fin D → ℝ) : Set ((Fin D → ℝ) → ℝ) :=
  {f | ContDiffOn ℝ (⌈s⌉₊ - 1 : ℕ) f (Set.Icc a b) ∧
    (∀ α : Fin D → ℕ, multiIndexOrder α ≤ ⌈s⌉₊ - 1 → ∀ x ∈ Set.Icc a b,
      |multiIndexPartial α f (Set.Icc a b) x| ≤ C) ∧
    (∀ α : Fin D → ℕ, multiIndexOrder α = ⌈s⌉₊ - 1 → ∀ x ∈ Set.Icc a b, ∀ y ∈ Set.Icc a b,
      x ≠ y →
        |multiIndexPartial α f (Set.Icc a b) x - multiIndexPartial α f (Set.Icc a b) y| /
          ‖x - y‖ ^ (s - ((⌈s⌉₊ - 1 : ℕ) : ℝ)) ≤ C)}

section holderClass

variable {D : ℕ} {s C : ℝ} {a b : Fin D → ℝ} {f : (Fin D → ℝ) → ℝ}

/-- A member of `𝓗^s_C([a, b])` is `⌈s⌉ - 1` times continuously differentiable on `[a, b]`. -/
theorem contDiffOn_of_mem_holderClass (hf : f ∈ holderClass s C a b) :
    ContDiffOn ℝ (⌈s⌉₊ - 1 : ℕ) f (Set.Icc a b) :=
  hf.1

/-- The partial derivatives of order at most `⌈s⌉ - 1` of a member of `𝓗^s_C([a, b])` are
bounded by `C` on `[a, b]`. -/
theorem abs_partial_le_of_mem_holderClass (hf : f ∈ holderClass s C a b) (α : Fin D → ℕ)
    (hα : multiIndexOrder α ≤ ⌈s⌉₊ - 1) (x : Fin D → ℝ) (hx : x ∈ Set.Icc a b) :
    |multiIndexPartial α f (Set.Icc a b) x| ≤ C :=
  hf.2.1 α hα x hx

/-- The partial derivatives of order exactly `⌈s⌉ - 1` of a member of `𝓗^s_C([a, b])` are
Hölder continuous with exponent `s - (⌈s⌉ - 1)` and constant `C` on `[a, b]`. -/
theorem holder_of_mem_holderClass (hf : f ∈ holderClass s C a b) (α : Fin D → ℕ)
    (hα : multiIndexOrder α = ⌈s⌉₊ - 1) (x : Fin D → ℝ) (hx : x ∈ Set.Icc a b)
    (y : Fin D → ℝ) (hy : y ∈ Set.Icc a b) (hxy : x ≠ y) :
    |multiIndexPartial α f (Set.Icc a b) x - multiIndexPartial α f (Set.Icc a b) y| /
      ‖x - y‖ ^ (s - ((⌈s⌉₊ - 1 : ℕ) : ℝ)) ≤ C :=
  hf.2.2 α hα x hx y hy hxy

end holderClass

/-- The unit cube `[0, 1]^D`. -/
abbrev unitCube (D : ℕ) : Set (Fin D → ℝ) :=
  Set.Icc 0 1

/-! ### Fully connected ReLU networks (Definition 2.2) -/

/-- The class `𝓕_{d₀,d₁}(N, L, B)` of Definition 2.2: functions
`x ↦ v_L + W_L σ_{v_{L-1}} ⋯ W_1 σ_{v_0} W_0 x` with depth `L`, input width `d₀`, output
width `d₁`, all hidden widths `N₁, …, N_L` at most `N`, and all weight and bias entries bounded
in absolute value by `B`.

The hidden layers are PaperLib's `ReluNetwork.Params` / `ReluNetwork.eval`, whose hidden
activations are `z ↦ relu (z - u)`; this is the paper's `σ_v(z) = σ(z + v)` with `u = -v`, and
the entrywise bound `|·| ≤ B` is invariant under this sign change. The output bias `v_L` is the
extra vector `v`. -/
@[expose] def fnnClass (d₀ d₁ N L : ℕ) (B : ℝ) : Set ((Fin d₀ → ℝ) → Fin d₁ → ℝ) :=
  {f | ∃ (p : Fin (L + 2) → ℕ) (h₀ : p 0 = d₀) (h₁ : p (Fin.last (L + 1)) = d₁)
      (θ : Params L p) (v : Fin d₁ → ℝ),
      (∀ i : Fin (L + 2), i ≠ 0 → i ≠ Fin.last (L + 1) → p i ≤ N) ∧
      IsWeightBounded θ B ∧ (∀ i, |v i| ≤ B) ∧
      f = fun x ↦ castVec h₁ (eval θ (castVec h₀.symm x)) + v}

/-- Scalar functions `g : ℝ → ℝ` realized by a network in `𝓕_{1,1}(N, L, B)`. -/
@[expose] def scalarFnnClass (N L : ℕ) (B : ℝ) : Set (ℝ → ℝ) :=
  {g | ∃ φ ∈ fnnClass 1 1 N L B, ∀ x : ℝ, φ (fun _ ↦ x) 0 = g x}

/-! ### Rates, clipping, differences, and moduli -/

/-- The rate `ε_{N,L} = (N² L² log N)^{-s/D}` of Theorem 3.1. -/
@[expose] def approxRate (s : ℝ) (D N L : ℕ) : ℝ :=
  ((N : ℝ) ^ 2 * (L : ℝ) ^ 2 * Real.log N) ^ (-s / D)

/-- Clipping `clip_{[c,d]}(t) = min {max {t, c}, d}`. -/
@[expose] def clip (c d t : ℝ) : ℝ :=
  min (max t c) d

/-- The iterated forward difference `Δ^r y_i` of a sequence `y : ℕ → ℝ`
(`Δ⁰ y_i = y_i`, `Δ^r y_i = Δ^{r-1} y_{i+1} - Δ^{r-1} y_i`), as in equation (4.1). -/
@[expose] def fwdDiffIter (r : ℕ) (y : ℕ → ℝ) (i : ℕ) : ℝ :=
  (fwdDiff 1)^[r] y i

/-- The modulus of continuity `ω_f(δ) = sup {|f(x) - f(y)| : x, y ∈ [0,1]^D, ‖x - y‖_∞ ≤ δ}`
of `f` on the unit cube (Section 2). -/
@[expose] def modulusOfContinuity {D : ℕ} (f : (Fin D → ℝ) → ℝ) (δ : ℝ) : ℝ :=
  sSup {t | ∃ x ∈ unitCube D, ∃ y ∈ unitCube D, ‖x - y‖ ≤ δ ∧ t = |f x - f y|}

/-- The trifling region
`Ω_{K,δ} = ⋃ⱼ {x ∈ [0,1]^D : xⱼ ∈ ⋃_{k=1}^{K-1} (k/K - δ, k/K)}` of Section 4.6.2. -/
@[expose] def triflingRegion (D K : ℕ) (δ : ℝ) : Set (Fin D → ℝ) :=
  {x | x ∈ unitCube D ∧ ∃ j : Fin D, ∃ k ∈ Finset.Icc 1 (K - 1),
    x j ∈ Set.Ioo ((k : ℝ) / K - δ) ((k : ℝ) / K)}

/-- The grid point `β / K ∈ [0,1]^D` for `β ∈ {0, …, K-1}^D`. -/
@[expose] def gridPoint {D K : ℕ} (β : Fin D → Fin K) : Fin D → ℝ :=
  fun j ↦ ((β j : ℕ) : ℝ) / K

/-- `t` is the median of `y₁, …, y_n`: it is one of the entries, at most `n / 2` entries lie
strictly below it, and at most `n / 2` entries lie strictly above it. For `n = 2m + 1` this
determines the median `y_{(m+1)}` uniquely. -/
@[expose] def IsMedian {n : ℕ} (y : Fin n → ℝ) (t : ℝ) : Prop :=
  (∃ i, y i = t) ∧
    (Finset.univ.filter fun j ↦ y j < t).card ≤ n / 2 ∧
    (Finset.univ.filter fun j ↦ t < y j).card ≤ n / 2

/-! ### Basic facts -/

/-- The length of `multiIndexDirs α` is the order `‖α‖₁` of `α`. -/
theorem length_multiIndexDirs {D : ℕ} (α : Fin D → ℕ) :
    (multiIndexDirs α).length = multiIndexOrder α := by
  simp [multiIndexDirs, multiIndexOrder, List.length_flatMap, Fin.sum_univ_def]

/-- The partial derivative `∂^0 f` of order `0` is `f` itself. -/
theorem multiIndexPartial_zero {D : ℕ} (f : (Fin D → ℝ) → ℝ) (S : Set (Fin D → ℝ))
    (y : Fin D → ℝ) : multiIndexPartial 0 f S y = f y := by
  have h : (multiIndexDirs (0 : Fin D → ℕ)).length = 0 := by simp [multiIndexDirs]
  have key : ∀ (n : ℕ), n = 0 → ∀ v : Fin n → (Fin D → ℝ),
      iteratedFDerivWithin ℝ n f S y v = f y := by
    rintro n rfl v; simp
  exact key _ h _

/-- The unit cube `[0,1]^D` is a set of unique differentiability. -/
theorem uniqueDiffOn_unitCube (D : ℕ) : UniqueDiffOn ℝ (unitCube D) := by
  rw [unitCube, ← Set.pi_univ_Icc]
  exact UniqueDiffOn.pi fun _ _ ↦ uniqueDiffOn_Icc zero_lt_one

/-- Clipping to `[-1, 1]` takes values in `[-1, 1]`. -/
theorem clip_mem (t : ℝ) : clip (-1) 1 t ∈ Set.Icc (-1 : ℝ) 1 := by
  unfold clip
  constructor
  · exact le_min (le_max_right _ _) (by norm_num)
  · exact min_le_right _ _

end Papers.arxiv_2610_22693
