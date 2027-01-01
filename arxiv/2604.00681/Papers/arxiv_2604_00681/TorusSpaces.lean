/-
Copyright (c) 2026 Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rita Ferreira, Diogo A. Gomes, Bashayer H. Majrashi (source paper);
Formal Papers contributors (Lean 4 formalization)
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rita Ferreira, Diogo A. Gomes, Bashayer H.
   Majrashi, "Weak-Strong Uniqueness for Second-Order Mean-Field Games", arXiv:2604.00681 (v2),
   https://arxiv.org/abs/2604.00681. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.Laplacian
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import PaperLib.Analysis.PDE.Biharmonic
public import PaperLib.Analysis.PDE.PeriodicCube
public import PaperLib.Analysis.Sobolev.PeriodicEuclideanBox

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp

/-!
# Periodic Domain, Differential Calculus, and Periodic Sobolev Spaces `W^{1,p}(𝕋^d)`, `W^{2,p}(𝕋^d)`

Canonical representation of the flat $d$-dimensional torus $\mathbb{T}^d$ via $1$-periodic
functions on `EuclideanSpace ℝ (Fin d)` integrated over the centered unit cube
$Q = (-1/2, 1/2)^d$ (`torusMeasure d`), periodic integration by parts, periodic du Bois–Reymond,
weak Sobolev spaces `MemPeriodicW1p` and `MemPeriodicW2p`, and `W^{1,2}(\mathbb{T}^d)` Sobolev
embeddings in every dimension via `TauCeti.W1p`.
-/

public section

noncomputable section

namespace Papers.arxiv_2604_00681

open Filter MeasureTheory Metric Set Topology
open PaperLib.Analysis.PDE
open scoped ContDiff ENNReal Gradient InnerProductSpace Laplacian NNReal Pointwise Real

/-! ### 1. Torus Domain, Measure, and Unit Periodicity -/

section DomainAndMeasure

/-- Ambient Euclidean space `ℝ^d` carrying unit-periodic functions. -/
abbrev Euc (d : ℕ) := EuclideanSpace ℝ (Fin d)

/-- Open unit cube `Q = (-1/2, 1/2)^d ⊂ ℝ^d` representing the torus fundamental domain. -/
@[expose] def unitCube (d : ℕ) : Set (Euc d) :=
  {x : Euc d | ∀ i : Fin d, x i ∈ Set.Ioo (-1 / 2 : ℝ) (1 / 2)}

/-- Lebesgue measure restricted to `Q = (-1/2, 1/2)^d`. -/
@[expose] def torusMeasure (d : ℕ) : Measure (Euc d) :=
  volume.restrict (unitCube d)

theorem torusMeasure_eq (d : ℕ) : torusMeasure d = volume.restrict (unitCube d) := rfl

/-- Integer lattice vector `intVec k` with `i`-th coordinate `k i : ℝ`. -/
@[expose] def intVec {d : ℕ} (k : Fin d → ℤ) : Euc d :=
  (WithLp.equiv 2 (Fin d → ℝ)).symm fun i ↦ (k i : ℝ)

/-- Unit `ℤ^d`-periodicity on `ℝ^d`. -/
@[expose] def IsUnitPeriodic {d : ℕ} {F : Type*} (f : Euc d → F) : Prop :=
  ∀ (x : Euc d) (k : Fin d → ℤ), f (x + intVec k) = f x

/-- `C^n` unit-periodic functions on `ℝ^d`. -/
@[expose] def IsPeriodicContDiff {d : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (n : WithTop ℕ∞) (f : Euc d → F) : Prop :=
  ContDiff ℝ n f ∧ IsUnitPeriodic f

/-- Density domain alternative `𝔼 ∈ {ℝ⁺, ℝ⁺₀}` from Problems 1.1, 1.5, and 5.1. -/
inductive DensityDomain : Type
  | pos
  | nonneg
  deriving DecidableEq

/-- Carrier subset of `ℝ` associated with a `DensityDomain`. -/
@[expose] def DensityDomain.set : DensityDomain → Set ℝ
  | .pos => Set.Ioi 0
  | .nonneg => Set.Ici 0

@[simp]
theorem DensityDomain.mem_pos_iff (s : ℝ) : s ∈ DensityDomain.pos.set ↔ 0 < s := by
  simp [DensityDomain.set]

@[simp]
theorem DensityDomain.mem_nonneg_iff (s : ℝ) : s ∈ DensityDomain.nonneg.set ↔ 0 ≤ s := by
  simp [DensityDomain.set]

theorem DensityDomain.nonneg_of_mem {E : DensityDomain} {s : ℝ} (hs : s ∈ E.set) : 0 ≤ s := by
  cases E
  · simpa [DensityDomain.set] using le_of_lt hs
  · simpa [DensityDomain.set] using hs

@[simp]
theorem intVec_apply {d : ℕ} (k : Fin d → ℤ) (i : Fin d) : intVec k i = (k i : ℝ) := by
  rfl

@[simp]
theorem intVec_zero {d : ℕ} : intVec (0 : Fin d → ℤ) = 0 := by
  ext i; simp

theorem intVec_add {d : ℕ} (k₁ k₂ : Fin d → ℤ) :
    intVec (k₁ + k₂) = intVec k₁ + intVec k₂ := by
  ext i; simp

theorem intVec_neg {d : ℕ} (k : Fin d → ℤ) :
    intVec (-k) = -intVec k := by
  ext i; simp

theorem intVec_single {d : ℕ} (i : Fin d) (m : ℤ) :
    intVec (Pi.single i m) = m • EuclideanSpace.single i (1 : ℝ) := by
  ext j
  by_cases hj : j = i
  · subst hj; simp
  · simp [hj]

theorem intVec_eq_sum {d : ℕ} (k : Fin d → ℤ) :
    intVec k = ∑ i : Fin d, (k i : ℝ) • EuclideanSpace.single i (1 : ℝ) := by
  ext j
  simp [PeriodicBox.coord_sum_smul_single]

theorem mem_unitCube_iff {d : ℕ} {x : Euc d} :
    x ∈ unitCube d ↔ ∀ i : Fin d, x i ∈ Set.Ioo (-1 / 2 : ℝ) (1 / 2) := by
  rfl

theorem isOpen_unitCube (d : ℕ) : IsOpen (unitCube d) := by
  have h : unitCube d = (EuclideanSpace.equiv (Fin d) ℝ) ⁻¹'
      (Set.univ.pi fun _ : Fin d ↦ Set.Ioo (-1 / 2 : ℝ) (1 / 2)) := by
    ext x; simp [unitCube]
  rw [h]
  exact (isOpen_set_pi Set.finite_univ fun _ _ ↦ isOpen_Ioo).preimage
    (EuclideanSpace.equiv (Fin d) ℝ).continuous

theorem measurableSet_unitCube (d : ℕ) : MeasurableSet (unitCube d) :=
  (isOpen_unitCube d).measurableSet

theorem closure_unitCube (d : ℕ) :
    closure (unitCube d) = {x : Euc d | ∀ i : Fin d, x i ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2)} := by
  let e := (EuclideanSpace.equiv (Fin d) ℝ).toHomeomorph
  have h : unitCube d = e ⁻¹'
      (Set.univ.pi fun _ : Fin d ↦ Set.Ioo (-1 / 2 : ℝ) (1 / 2)) := by
    ext x; simp only [unitCube, Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_univ_pi]; rfl
  rw [h, ← e.preimage_closure, closure_pi_set]
  ext x
  simp only [Set.mem_preimage, Set.mem_univ_pi, closure_Ioo (by norm_num : (-1 / 2 : ℝ) ≠ 1 / 2),
    Set.mem_ofPred_eq]
  rfl

theorem isCompact_closure_unitCube (d : ℕ) : IsCompact (closure (unitCube d)) := by
  rw [closure_unitCube]
  let e := (EuclideanSpace.equiv (Fin d) ℝ).toHomeomorph
  have h : {x : Euc d | ∀ i : Fin d, x i ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2)} =
      e ⁻¹' (Set.univ.pi fun _ : Fin d ↦ Set.Icc (-1 / 2 : ℝ) (1 / 2)) := by
    ext x; simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_univ_pi]; rfl
  rw [h]
  exact e.isCompact_preimage.mpr (isCompact_univ_pi fun _ ↦ isCompact_Icc)

theorem volume_unitCube (d : ℕ) : volume (unitCube d) = 1 := by
  have hpre : unitCube d =
      (MeasurableEquiv.toLp 2 (Fin d → ℝ)).symm ⁻¹'
        (Set.univ.pi fun _ : Fin d ↦ Set.Ioo (-1 / 2 : ℝ) (1 / 2)) := by
    ext x
    simp only [unitCube, Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_univ_pi]
    rfl
  rw [hpre, (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin d)).measure_preimage
    (MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioo).nullMeasurableSet,
    volume_pi_pi]
  simp [Real.volume_Ioo]
  norm_num

instance instIsProbabilityMeasureTorusMeasure (d : ℕ) :
    IsProbabilityMeasure (torusMeasure d) where
  measure_univ := by simp [torusMeasure, volume_unitCube]

theorem isUnitPeriodic_iff_isSpatiallyPeriodic {d : ℕ} {F : Type*} (f : Euc d → F) :
    IsUnitPeriodic f ↔ PeriodicBox.IsSpatiallyPeriodic 1 f := by
  constructor
  · intro hf x j
    have h := hf x (Pi.single j 1)
    rw [intVec_single, one_zsmul] at h
    simpa [one_smul] using h
  · intro hf x k
    have hcoord : PDE.IsCoordPeriodic 1 f := fun i y ↦ by
      simpa [one_smul] using hf y i
    have h := hcoord.add_sum_zsmul_single k x
    have hsum : (∑ i : Fin d, k i • EuclideanSpace.single i (1 : ℝ)) = intVec k := by
      ext j
      simp [Finset.sum_apply, zsmul_eq_mul, Pi.single_apply]
    simpa [hsum] using h

theorem isUnitPeriodic_iff_isCoordPeriodic {d : ℕ} {F : Type*} (f : Euc d → F) :
    IsUnitPeriodic f ↔ PDE.IsCoordPeriodic 1 f := by
  rw [isUnitPeriodic_iff_isSpatiallyPeriodic]
  constructor
  · intro h i x; simpa [one_smul] using h x i
  · intro h x i; simpa [one_smul] using h i x

theorem IsUnitPeriodic.const {d : ℕ} {F : Type*} (c : F) :
    IsUnitPeriodic (fun _ : Euc d ↦ c) := fun _ _ ↦ rfl

theorem IsUnitPeriodic.comp {d : ℕ} {F G : Type*} {f : Euc d → F}
    (hf : IsUnitPeriodic f) (g : F → G) : IsUnitPeriodic (fun x ↦ g (f x)) :=
  fun x k ↦ congrArg g (hf x k)

theorem IsUnitPeriodic.comp₂ {d : ℕ} {F G H : Type*} {f : Euc d → F} {g : Euc d → G}
    (hf : IsUnitPeriodic f) (hg : IsUnitPeriodic g) (h : F → G → H) :
    IsUnitPeriodic (fun x ↦ h (f x) (g x)) :=
  fun x k ↦ by dsimp only; rw [hf x k, hg x k]

theorem IsUnitPeriodic.add {d : ℕ} {F : Type*} [Add F] {f g : Euc d → F}
    (hf : IsUnitPeriodic f) (hg : IsUnitPeriodic g) : IsUnitPeriodic (fun x ↦ f x + g x) :=
  hf.comp₂ hg (· + ·)

theorem IsUnitPeriodic.sub {d : ℕ} {F : Type*} [Sub F] {f g : Euc d → F}
    (hf : IsUnitPeriodic f) (hg : IsUnitPeriodic g) : IsUnitPeriodic (fun x ↦ f x - g x) :=
  hf.comp₂ hg (· - ·)

theorem IsUnitPeriodic.neg {d : ℕ} {F : Type*} [Neg F] {f : Euc d → F}
    (hf : IsUnitPeriodic f) : IsUnitPeriodic (fun x ↦ -f x) :=
  hf.comp (-·)

theorem IsUnitPeriodic.smul {d : ℕ} {F : Type*} [SMul ℝ F] {f : Euc d → F}
    (hf : IsUnitPeriodic f) (c : ℝ) : IsUnitPeriodic (fun x ↦ c • f x) :=
  hf.comp (c • ·)

theorem IsUnitPeriodic.mul {d : ℕ} {f g : Euc d → ℝ}
    (hf : IsUnitPeriodic f) (hg : IsUnitPeriodic g) : IsUnitPeriodic (fun x ↦ f x * g x) :=
  hf.comp₂ hg (· * ·)

theorem IsUnitPeriodic.inner {d : ℕ} {f g : Euc d → Euc d}
    (hf : IsUnitPeriodic f) (hg : IsUnitPeriodic g) :
    IsUnitPeriodic (fun x ↦ ⟪f x, g x⟫_ℝ) :=
  hf.comp₂ hg (⟪·, ·⟫_ℝ)

theorem IsPeriodicContDiff.of_le {d : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {m n : WithTop ℕ∞} {f : Euc d → F} (hmn : m ≤ n) (hf : IsPeriodicContDiff n f) :
    IsPeriodicContDiff m f :=
  ⟨hf.1.of_le hmn, hf.2⟩

theorem IsPeriodicContDiff.add {d : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {n : WithTop ℕ∞} {f g : Euc d → F}
    (hf : IsPeriodicContDiff n f) (hg : IsPeriodicContDiff n g) :
    IsPeriodicContDiff n (fun x ↦ f x + g x) :=
  ⟨hf.1.add hg.1, hf.2.add hg.2⟩

theorem IsPeriodicContDiff.sub {d : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {n : WithTop ℕ∞} {f g : Euc d → F}
    (hf : IsPeriodicContDiff n f) (hg : IsPeriodicContDiff n g) :
    IsPeriodicContDiff n (fun x ↦ f x - g x) :=
  ⟨hf.1.sub hg.1, hf.2.sub hg.2⟩

theorem IsPeriodicContDiff.neg {d : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {n : WithTop ℕ∞} {f : Euc d → F} (hf : IsPeriodicContDiff n f) :
    IsPeriodicContDiff n (fun x ↦ -f x) :=
  ⟨hf.1.neg, hf.2.neg⟩

theorem IsPeriodicContDiff.smul {d : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {n : WithTop ℕ∞} {f : Euc d → F} (c : ℝ) (hf : IsPeriodicContDiff n f) :
    IsPeriodicContDiff n (fun x ↦ c • f x) :=
  ⟨hf.1.const_smul c, hf.2.smul c⟩

theorem IsPeriodicContDiff.mul {d : ℕ} {n : WithTop ℕ∞} {f g : Euc d → ℝ}
    (hf : IsPeriodicContDiff n f) (hg : IsPeriodicContDiff n g) :
    IsPeriodicContDiff n (fun x ↦ f x * g x) :=
  ⟨hf.1.mul hg.1, hf.2.mul hg.2⟩

theorem IsPeriodicContDiff.inner {d : ℕ} {n : WithTop ℕ∞} {f g : Euc d → Euc d}
    (hf : IsPeriodicContDiff n f) (hg : IsPeriodicContDiff n g) :
    IsPeriodicContDiff n (fun x ↦ ⟪f x, g x⟫_ℝ) :=
  ⟨hf.1.inner ℝ hg.1, hf.2.inner hg.2⟩

theorem IsPeriodicContDiff.bounded {d : ℕ} {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {n : WithTop ℕ∞} {f : Euc d → F} (hf : IsPeriodicContDiff n f) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : Euc d, ‖f x‖ ≤ C := by
  obtain ⟨C, hC⟩ := (isCompact_closure_unitCube d).exists_bound_of_continuousOn
    hf.1.continuous.continuousOn
  refine ⟨max C 0, le_max_right _ _, fun x ↦ ?_⟩
  let k : Fin d → ℤ := fun i ↦ ⌊x i + 1 / 2⌋
  have hy : x - intVec k ∈ closure (unitCube d) := by
    rw [closure_unitCube]
    intro i
    simp only [PiLp.sub_apply, intVec_apply, Set.mem_Icc]
    have h1 : (⌊x i + 1 / 2⌋ : ℝ) ≤ x i + 1 / 2 := Int.floor_le _
    have h2 : x i + 1 / 2 < (⌊x i + 1 / 2⌋ : ℝ) + 1 := Int.lt_floor_add_one _
    exact ⟨by linarith, by linarith⟩
  have hper : f (x - intVec k) = f x := by
    simpa [sub_add_cancel] using (hf.2 (x - intVec k) k).symm
  rw [← hper]
  exact (hC (x - intVec k) hy).trans (le_max_left _ _)

private lemma sub_ceil_mem_closure_unitCube {d : ℕ} (x : Euc d) :
    x - intVec (fun i ↦ Int.ceil (x i - 1 / 2)) ∈ closure (unitCube d) := by
  let z : Euc d := x - intVec (fun i ↦ Int.ceil (x i - 1 / 2))
  have htend : Tendsto (fun n : ℕ ↦ ((n : ℝ) / ((n : ℝ) + 1)) • z) atTop (𝓝 z) := by
    have hc : Tendsto (fun n : ℕ ↦ (n : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 1) := by
      simpa using tendsto_natCast_div_add_atTop (1 : ℝ)
    simpa using hc.smul_const z
  refine mem_closure_of_tendsto htend (Eventually.of_forall fun n i ↦ ?_)
  have hce1 := Int.ceil_lt_add_one (x i - 1 / 2); have hce2 := Int.le_ceil (x i - 1 / 2)
  have hzi : -1 / 2 ≤ z i ∧ z i ≤ 1 / 2 := by
    simp only [z, PiLp.sub_apply, intVec_apply]; constructor <;> linarith
  have hn0 : 0 ≤ (n : ℝ) / ((n : ℝ) + 1) := by positivity
  have hn1 : (n : ℝ) / ((n : ℝ) + 1) < 1 := by rw [div_lt_one (by positivity)]; linarith
  rw [PiLp.smul_apply, smul_eq_mul]; constructor <;> nlinarith

private lemma periodic_eval_sub_ceil {d : ℕ} {a : Euc d → ℝ}
    (ha : IsPeriodicContDiff 0 a) (x : Euc d) :
    a (x - intVec (fun i ↦ Int.ceil (x i - 1 / 2))) = a x := by
  let k : Fin d → ℤ := fun i ↦ Int.ceil (x i - 1 / 2)
  have hadd : x - intVec k = x + intVec (-k) := by
    ext i; simp [sub_eq_add_neg, intVec_apply]
  rw [hadd, ha.2 x (-k)]

/-- Global uniform bound for any continuous `ℤ^d`-periodic function. -/
theorem exists_upper_bound_of_periodicContDiff {d : ℕ} {a : Euc d → ℝ}
    (ha : IsPeriodicContDiff 0 a) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ x : Euc d, ‖a x‖ ≤ M := by
  obtain ⟨x₀, _, hx₀⟩ := (isCompact_closure_unitCube d).exists_isMaxOn
    ⟨0, subset_closure fun i ↦ by norm_num⟩ ha.1.continuous.norm.continuousOn
  exact ⟨‖a x₀‖, norm_nonneg _, fun x ↦ by
    rw [← periodic_eval_sub_ceil ha x]; exact hx₀ (sub_ceil_mem_closure_unitCube x)⟩

/-- Strictly positive uniform lower bound for a positive continuous `ℤ^d`-periodic function. -/
theorem exists_pos_lower_bound_periodic {d : ℕ} {a : Euc d → ℝ}
    (ha : IsPeriodicContDiff 0 a) (ha_pos : ∀ x, 0 < a x) :
    ∃ c : ℝ, 0 < c ∧ ∀ x : Euc d, c ≤ a x := by
  obtain ⟨x₀, _, hx₀⟩ := (isCompact_closure_unitCube d).exists_isMinOn
    ⟨0, subset_closure fun i ↦ by norm_num⟩ ha.1.continuous.continuousOn
  exact ⟨a x₀, ha_pos x₀, fun x ↦ by
    rw [← periodic_eval_sub_ceil ha x]; exact hx₀ (sub_ceil_mem_closure_unitCube x)⟩

theorem IsPeriodicContDiff.memLp {d : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {n : WithTop ℕ∞} {f : Euc d → F} (hf : IsPeriodicContDiff n f) (p : ℝ≥0∞) :
    MemLp f p (torusMeasure d) := by
  obtain ⟨C, hC⟩ := (isCompact_closure_unitCube d).exists_bound_of_continuousOn
    hf.1.continuous.continuousOn
  refine MemLp.of_bound hf.1.continuous.aestronglyMeasurable C ?_
  filter_upwards [ae_restrict_mem (measurableSet_unitCube d)] with x hx
  exact hC x (subset_closure hx)

theorem IsPeriodicContDiff.integrable {d : ℕ} {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {n : WithTop ℕ∞} {f : Euc d → F} (hf : IsPeriodicContDiff n f) :
    Integrable f (torusMeasure d) :=
  (memLp_one_iff_integrable.mp (hf.memLp 1))

private lemma unitCube_ae_eq_vadd_unitPeriodicBox (d : ℕ) :
    let a : Euc d := (WithLp.equiv 2 (Fin d → ℝ)).symm fun _ ↦ (-1 / 2 : ℝ)
    unitCube d =ᵐ[volume] a +ᵥ PeriodicBox.unitPeriodicBox d := by
  intro a
  have hvadd : a +ᵥ PeriodicBox.unitPeriodicBox d =
      {x : Euc d | ∀ i : Fin d, x i ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2)} := by
    ext x
    simp only [Set.mem_vadd_set_iff_neg_vadd_mem, PeriodicBox.mem_unitPeriodicBox_iff,
      vadd_eq_add, neg_add_eq_sub, PiLp.sub_apply, Set.mem_ofPred_eq, Set.mem_Icc, a]
    refine forall_congr' fun i ↦ ?_
    change (0 ≤ x i - (-1 / 2 : ℝ) ∧ x i - (-1 / 2 : ℝ) ≤ 1) ↔
      (-1 / 2 ≤ x i ∧ x i ≤ 1 / 2)
    constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩
  rw [hvadd, ← closure_unitCube]
  have hdiff : volume (closure (unitCube d) \ unitCube d) = 0 := by
    have hvol_cl : volume (closure (unitCube d)) = 1 := by
      have hcl : closure (unitCube d) = a +ᵥ PeriodicBox.unitPeriodicBox d := by
        rw [hvadd, ← closure_unitCube]
      rw [hcl, measure_vadd, PeriodicBox.volume_unitPeriodicBox_eq]
    rw [measure_sdiff subset_closure (measurableSet_unitCube d).nullMeasurableSet
      (by rw [volume_unitCube]; exact ENNReal.one_ne_top), hvol_cl, volume_unitCube, tsub_self]
  exact MeasureTheory.ae_eq_set.mpr ⟨by
    rw [Set.sdiff_eq_empty.mpr subset_closure, measure_empty], hdiff⟩

end DomainAndMeasure

/-! ### 2. Periodic Calculus, Iterated Laplacians, and Periodic Integration by Parts -/

section PeriodicCalculus

theorem periodicCube_one_eq_unitPeriodicBox (d : ℕ) :
    PDE.periodicCube d 1 = PeriodicBox.unitPeriodicBox d := by
  ext x
  simp only [PDE.mem_periodicCube_iff, PeriodicBox.mem_unitPeriodicBox_iff, Set.mem_Icc]

theorem setIntegral_unitCube_eq_unitPeriodicBox {d : ℕ} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {f : Euc d → E} (hf : IsUnitPeriodic f) :
    ∫ x in unitCube d, f x = ∫ x in PeriodicBox.unitPeriodicBox d, f x := by
  rw [MeasureTheory.setIntegral_congr_set (unitCube_ae_eq_vadd_unitPeriodicBox d)]
  exact ((isUnitPeriodic_iff_isSpatiallyPeriodic f).mp hf).setIntegral_vadd_periodicBox
    zero_lt_one _

theorem setIntegral_unitCube_eq_periodicCube {d : ℕ} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {f : Euc d → E} (hf : IsUnitPeriodic f) :
    ∫ x in unitCube d, f x = ∫ x in PDE.periodicCube d 1, f x := by
  rw [periodicCube_one_eq_unitPeriodicBox]
  exact setIntegral_unitCube_eq_unitPeriodicBox hf

theorem integral_torusMeasure_eq_setIntegral {d : ℕ} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (f : Euc d → E) :
    ∫ x, f x ∂torusMeasure d = ∫ x in unitCube d, f x := rfl

theorem setIntegral_unitCube_add_right {d : ℕ} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {f : Euc d → E} (hf : IsUnitPeriodic f) (a : Euc d) :
    ∫ x in unitCube d, f (x + a) = ∫ x in unitCube d, f x := by
  have hfa : IsUnitPeriodic (fun x ↦ f (x + a)) := fun x k ↦ by
    dsimp only
    rw [add_right_comm, hf]
  rw [setIntegral_unitCube_eq_unitPeriodicBox hfa, setIntegral_unitCube_eq_unitPeriodicBox hf]
  exact ((isUnitPeriodic_iff_isSpatiallyPeriodic f).mp hf).setIntegral_periodicBox_add_right
    zero_lt_one a

theorem integral_torusMeasure_add_right {d : ℕ} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {f : Euc d → E} (hf : IsUnitPeriodic f) (a : Euc d) :
    ∫ x, f (x + a) ∂torusMeasure d = ∫ x, f x ∂torusMeasure d :=
  setIntegral_unitCube_add_right hf a

/-- Iterated Laplacian `Δ^k f` on `ℝ^d`. -/
def iterLaplacian {d : ℕ} : ℕ → (Euc d → ℝ) → (Euc d → ℝ)
  | 0, f => f
  | k + 1, f => fun x ↦ Δ (iterLaplacian k f) x

@[simp]
theorem iterLaplacian_zero {d : ℕ} (f : Euc d → ℝ) : iterLaplacian 0 f = f := by rfl

@[simp]
theorem iterLaplacian_succ {d : ℕ} (k : ℕ) (f : Euc d → ℝ) :
    iterLaplacian (k + 1) f = fun x ↦ Δ (iterLaplacian k f) x := by rfl

theorem iterLaplacian_add {d : ℕ} (a b : ℕ) (f : Euc d → ℝ) :
    iterLaplacian (a + b) f = iterLaplacian a (iterLaplacian b f) := by
  induction a with
  | zero => simp
  | succ a ih => rw [Nat.succ_add, iterLaplacian_succ, ih, iterLaplacian_succ]

theorem iterLaplacian_succ_left {d : ℕ} (k : ℕ) (f : Euc d → ℝ) :
    iterLaplacian (k + 1) f = iterLaplacian k (Δ f) := by
  simpa [Nat.add_comm] using iterLaplacian_add k 1 f

/-- Frobenius squared norm `|D² f(x)|² = ∑_{i,j} (∂_i ∂_j f(x))²`. -/
def hessNormSq {d : ℕ} (f : Euc d → ℝ) (x : Euc d) : ℝ :=
  ∑ i : Fin d, ∑ j : Fin d, (partialDeriv i (partialDeriv j f) x) ^ 2

theorem hessNormSq_nonneg {d : ℕ} (f : Euc d → ℝ) (x : Euc d) : 0 ≤ hessNormSq f x :=
  Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

theorem hessNormSq_def {d : ℕ} (f : Euc d → ℝ) (x : Euc d) :
    hessNormSq f x = ∑ i : Fin d, ∑ j : Fin d, (partialDeriv i (partialDeriv j f) x) ^ 2 := by
  rfl

/-- Frobenius squared norm `|Df(x)|² = ∑_{i,j} (∂_i f_j(x))²` for `f : ℝ^d → ℝ^d`. -/
def fderivMatrixNormSq {d : ℕ} (f : Euc d → Euc d) (x : Euc d) : ℝ :=
  ∑ i : Fin d, ∑ j : Fin d, (partialDeriv i (fun y ↦ f y j) x) ^ 2

theorem fderivMatrixNormSq_nonneg {d : ℕ} (f : Euc d → Euc d) (x : Euc d) :
    0 ≤ fderivMatrixNormSq f x :=
  Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

theorem fderivMatrixNormSq_def {d : ℕ} (f : Euc d → Euc d) (x : Euc d) :
    fderivMatrixNormSq f x =
      ∑ i : Fin d, ∑ j : Fin d, (partialDeriv i (fun y ↦ f y j) x) ^ 2 := by
  rfl

private lemma fderiv_comp_add_right_eq {d : ℕ} {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] (f : Euc d → F) (c x : Euc d) :
    fderiv ℝ (fun y ↦ f (y + c)) x = fderiv ℝ f (x + c) := by
  by_cases h : DifferentiableAt ℝ f (x + c)
  · have hder := (h.hasFDerivAt.comp x ((hasFDerivAt_id x).add_const c)).fderiv
    simpa [Function.comp_def] using hder
  · have h' : ¬ DifferentiableAt ℝ (fun y ↦ f (y + c)) x := by
      intro hd
      apply h
      have hsub : HasFDerivAt (fun z ↦ f ((z - c) + c)) (fderiv ℝ (fun y ↦ f (y + c)) x)
          (x + c) := by
        have hd' : HasFDerivAt (fun y ↦ f (y + c)) (fderiv ℝ (fun y ↦ f (y + c)) x)
            (id (x + c) - c) := by
          simpa [id, add_sub_cancel_right] using hd.hasFDerivAt
        simpa [Function.comp_def] using
          hd'.comp (x + c) ((hasFDerivAt_id (x + c)).sub_const c)
      have hfun : (fun z ↦ f ((z - c) + c)) = f := by funext z; simp [sub_add_cancel]
      rw [hfun] at hsub
      exact hsub.differentiableAt
    rw [fderiv_zero_of_not_differentiableAt h, fderiv_zero_of_not_differentiableAt h']

theorem IsUnitPeriodic.fderiv_periodic {d : ℕ} {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {f : Euc d → F} (hf : IsUnitPeriodic f) :
    IsUnitPeriodic (fderiv ℝ f) := by
  intro x k
  rw [← fderiv_comp_add_right_eq f (intVec k) x]
  have hfun : (fun y ↦ f (y + intVec k)) = f := funext fun y ↦ hf y k
  rw [hfun]

theorem IsUnitPeriodic.partialDeriv_periodic {d : ℕ} {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {f : Euc d → F} (hf : IsUnitPeriodic f) (i : Fin d) :
    IsUnitPeriodic (partialDeriv i f) := by
  intro x k
  simp only [partialDeriv_apply, hf.fderiv_periodic x k]

theorem IsUnitPeriodic.gradient_periodic {d : ℕ} {f : Euc d → ℝ} (hf : IsUnitPeriodic f) :
    IsUnitPeriodic (∇ f) := by
  intro x k
  have h1 : fderiv ℝ f (x + intVec k) = fderiv ℝ f x := hf.fderiv_periodic x k
  have h2 : InnerProductSpace.toDual ℝ (Euc d) (∇ f (x + intVec k)) =
      InnerProductSpace.toDual ℝ (Euc d) (∇ f x) := by
    simp [gradient, h1]
  exact (InnerProductSpace.toDual ℝ (Euc d)).injective h2

theorem IsUnitPeriodic.spatialDiv_periodic {d : ℕ} {u : Euc d → Euc d} (hu : IsUnitPeriodic u) :
    IsUnitPeriodic (spatialDiv u) := by
  intro x k
  simp only [spatialDiv_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  exact (IsUnitPeriodic.comp hu (fun v : Euc d ↦ v i)).partialDeriv_periodic i x k

theorem IsPeriodicContDiff.fderiv_periodic {d : ℕ} {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {n : WithTop ℕ∞} {f : Euc d → F} (hf : IsPeriodicContDiff (n + 1) f) :
    IsPeriodicContDiff n (fderiv ℝ f) :=
  ⟨hf.1.fderiv_right le_rfl, hf.2.fderiv_periodic⟩

theorem IsPeriodicContDiff.partialDeriv_periodic {d : ℕ} {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {n : WithTop ℕ∞} {f : Euc d → F} (hf : IsPeriodicContDiff (n + 1) f)
    (i : Fin d) : IsPeriodicContDiff n (partialDeriv i f) := by
  refine ⟨?_, hf.2.partialDeriv_periodic i⟩
  change ContDiff ℝ n (fun x ↦ fderiv ℝ f x (EuclideanSpace.single i 1))
  exact (hf.1.fderiv_right le_rfl).clm_apply contDiff_const

theorem IsPeriodicContDiff.gradient_periodic {d : ℕ} {n : WithTop ℕ∞} {f : Euc d → ℝ}
    (hf : IsPeriodicContDiff (n + 1) f) : IsPeriodicContDiff n (∇ f) := by
  refine ⟨?_, hf.2.gradient_periodic⟩
  have h : (∇ f) = fun x ↦ (InnerProductSpace.toDual ℝ (Euc d)).symm (fderiv ℝ f x) := by
    ext1 x; rfl
  rw [h]
  exact (InnerProductSpace.toDual ℝ (Euc d)).symm.toContinuousLinearMap.contDiff.comp
    (hf.1.fderiv_right le_rfl)

theorem IsPeriodicContDiff.proj {d : ℕ} {n : WithTop ℕ∞} {u : Euc d → Euc d}
    (hu : IsPeriodicContDiff n u) (i : Fin d) : IsPeriodicContDiff n (fun x ↦ u x i) := by
  let L : Euc d →L[ℝ] ℝ := innerSL ℝ (EuclideanSpace.single i (1 : ℝ))
  have hfun : (fun x ↦ u x i) = L ∘ u := by
    funext x
    simp [L, PiLp.inner_apply, EuclideanSpace.single]
  rw [hfun]
  exact ⟨L.contDiff.comp hu.1, fun x k ↦ congrArg L (hu.2 x k)⟩

theorem IsPeriodicContDiff.spatialDiv_periodic {d : ℕ} {n : WithTop ℕ∞} {u : Euc d → Euc d}
    (hu : IsPeriodicContDiff (n + 1) u) : IsPeriodicContDiff n (spatialDiv u) := by
  refine ⟨?_, hu.2.spatialDiv_periodic⟩
  have h : spatialDiv u = fun x ↦ ∑ i : Fin d, partialDeriv i (fun y ↦ u y i) x := by
    funext x; exact spatialDiv_apply u x
  rw [h]
  exact ContDiff.sum fun i _ ↦ ((hu.proj i).partialDeriv_periodic i).1

theorem IsPeriodicContDiff.partialDeriv_of_one {d : ℕ} {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {f : Euc d → F} (hf : IsPeriodicContDiff 1 f) (i : Fin d) :
    IsPeriodicContDiff 0 (partialDeriv i f) := by
  have hf' : IsPeriodicContDiff (0 + 1 : WithTop ℕ∞) f := by simpa using hf
  exact hf'.partialDeriv_periodic i

theorem IsPeriodicContDiff.gradient_of_one {d : ℕ} {f : Euc d → ℝ}
    (hf : IsPeriodicContDiff 1 f) : IsPeriodicContDiff 0 (∇ f) := by
  have hf' : IsPeriodicContDiff (0 + 1 : WithTop ℕ∞) f := by simpa using hf
  exact hf'.gradient_periodic

theorem IsPeriodicContDiff.spatialDiv_of_one {d : ℕ} {u : Euc d → Euc d}
    (hu : IsPeriodicContDiff 1 u) : IsPeriodicContDiff 0 (spatialDiv u) := by
  have hu' : IsPeriodicContDiff (0 + 1 : WithTop ℕ∞) u := by simpa using hu
  exact hu'.spatialDiv_periodic

theorem IsPeriodicContDiff.laplacian_periodic {d : ℕ} {n : WithTop ℕ∞} {f : Euc d → ℝ}
    (hf : IsPeriodicContDiff (n + 2) f) : IsPeriodicContDiff n (Δ f) := by
  have h02 : (2 : WithTop ℕ∞) ≤ n + 2 :=
    calc (2 : WithTop ℕ∞) = 0 + 2 := (zero_add 2).symm
      _ ≤ n + 2 := add_le_add (zero_le : (0 : WithTop ℕ∞) ≤ n) le_rfl
  have hcd2 : ContDiff ℝ 2 f := hf.1.of_le h02
  have hlap : Δ f = fun x ↦ ∑ i : Fin d, partialDeriv i (partialDeriv i f) x := by
    funext x; exact laplacian_eq_sum_partialDeriv_of_contDiffAt hcd2.contDiffAt
  rw [hlap]
  have h1 : ∀ i : Fin d, IsPeriodicContDiff (n + 1) (partialDeriv i f) := fun i ↦ by
    apply IsPeriodicContDiff.partialDeriv_periodic
    rwa [add_assoc, show (1 : WithTop ℕ∞) + 1 = 2 by rfl]
  refine ⟨ContDiff.sum fun i _ ↦ ((h1 i).partialDeriv_periodic i).1, ?_⟩
  intro x k
  exact Finset.sum_congr rfl fun i _ ↦ ((h1 i).partialDeriv_periodic i).2 x k

theorem IsPeriodicContDiff.iterLaplacian_periodic {d : ℕ} {n : WithTop ℕ∞} (k : ℕ)
    {f : Euc d → ℝ} (hf : IsPeriodicContDiff (n + (2 * k : ℕ)) f) :
    IsPeriodicContDiff n (iterLaplacian k f) := by
  induction k generalizing n with
  | zero => simpa using hf
  | succ k ih =>
    rw [iterLaplacian_succ]
    apply IsPeriodicContDiff.laplacian_periodic
    apply ih
    have hcast : (n + 2) + (2 * k : ℕ) = n + (2 * (k + 1) : ℕ) := by
      rw [add_assoc]
      exact congrArg (n + ·) (by exact_mod_cast (by omega : 2 + 2 * k = 2 * (k + 1)))
    rwa [hcast]

theorem gradient_apply_eq_partialDeriv {d : ℕ} (f : Euc d → ℝ) (x : Euc d) (i : Fin d) :
    (∇ f x) i = partialDeriv i f x := by
  rw [partialDeriv_apply, ← InnerProductSpace.toDual_symm_apply]
  have hsym : ∇ f x = (InnerProductSpace.toDual ℝ (Euc d)).symm (fderiv ℝ f x) := rfl
  rw [← hsym, PiLp.inner_apply]
  simp [EuclideanSpace.single]

theorem euc_eq_sum_single {d : ℕ} (v : Euc d) :
    v = ∑ i : Fin d, v i • EuclideanSpace.single i (1 : ℝ) := by
  ext j
  simp [Finset.sum_apply, Pi.single_apply]

theorem spatialDiv_smul_single {d : ℕ} (h : Euc d → ℝ) (i : Fin d) (x : Euc d) :
    spatialDiv (fun y ↦ h y • EuclideanSpace.single i (1 : ℝ)) x = partialDeriv i h x := by
  rw [spatialDiv_apply]
  have hterm : ∀ j : Fin d,
      partialDeriv j (fun y ↦ (h y • EuclideanSpace.single i (1 : ℝ)) j) x =
        if j = i then partialDeriv i h x else 0 := by
    intro j
    by_cases hji : j = i
    · subst hji; simp [PiLp.smul_apply, EuclideanSpace.single]
    · have hfun : (fun y ↦ (h y • EuclideanSpace.single i (1 : ℝ)) j) = fun _ ↦ 0 := by
        funext y; simp [PiLp.smul_apply, EuclideanSpace.single, hji]
      rw [hfun]
      simp [hji]
  simp_rw [hterm]
  simp

theorem integral_spatialDiv_unitCube_eq_zero {d : ℕ} {u : Euc d → Euc d}
    (hu : IsPeriodicContDiff 1 u) :
    ∫ x in unitCube d, spatialDiv u x = 0 := by
  have hu_div_per : IsUnitPeriodic (spatialDiv u) := hu.2.spatialDiv_periodic
  rw [setIntegral_unitCube_eq_periodicCube hu_div_per]
  exact PDE.integral_spatialDiv_periodicCube_eq_zero_of_contDiff zero_le_one hu.1
    ((isUnitPeriodic_iff_isCoordPeriodic u).mp hu.2)

theorem integral_partialDeriv_unitCube_eq_zero {d : ℕ} {f : Euc d → ℝ}
    (hf : IsPeriodicContDiff 1 f) (i : Fin d) :
    ∫ x in unitCube d, partialDeriv i f x = 0 := by
  have hfun : (fun x ↦ partialDeriv i f x) =
      spatialDiv (fun x ↦ f x • EuclideanSpace.single i (1 : ℝ)) := by
    funext x; exact (spatialDiv_smul_single f i x).symm
  rw [hfun]
  exact integral_spatialDiv_unitCube_eq_zero ⟨hf.1.smul contDiff_const,
    fun x k ↦ by dsimp only; rw [hf.2 x k]⟩

theorem integral_mul_partialDeriv_eq_neg {d : ℕ} {f g : Euc d → ℝ}
    (hf : IsPeriodicContDiff 1 f) (hg : IsPeriodicContDiff 1 g) (i : Fin d) :
    ∫ x in unitCube d, f x * partialDeriv i g x =
      - ∫ x in unitCube d, partialDeriv i f x * g x := by
  have hzero : ∫ x in unitCube d, partialDeriv i (fun y ↦ f y * g y) x = 0 :=
    integral_partialDeriv_unitCube_eq_zero (hf.mul hg) i
  have hprod : (fun x ↦ partialDeriv i (fun y ↦ f y * g y) x) =
      fun x ↦ partialDeriv i f x * g x + f x * partialDeriv i g x := by
    funext x
    exact partialDeriv_fun_mul i (hf.1.differentiable (by simp)).differentiableAt
      (hg.1.differentiable (by simp)).differentiableAt
  rw [hprod, integral_add] at hzero
  · linarith
  · exact ((hf.partialDeriv_periodic i).mul (hg.of_le bot_le)).integrable
  · exact ((hf.of_le bot_le).mul (hg.partialDeriv_periodic i)).integrable

theorem integral_inner_gradient_eq_neg_mul_div {d : ℕ} {f : Euc d → ℝ} {u : Euc d → Euc d}
    (hf : IsPeriodicContDiff 1 f) (hu : IsPeriodicContDiff 1 u) :
    ∫ x in unitCube d, ⟪∇ f x, u x⟫_ℝ = - ∫ x in unitCube d, f x * spatialDiv u x := by
  have hzero : ∫ x in unitCube d, spatialDiv (fun y ↦ f y • u y) x = 0 :=
    integral_spatialDiv_unitCube_eq_zero
      ⟨hf.1.smul hu.1, fun x k ↦ by dsimp only; rw [hf.2 x k, hu.2 x k]⟩
  have hsmul : (fun x ↦ spatialDiv (fun y ↦ f y • u y) x) =
      fun x ↦ ⟪∇ f x, u x⟫_ℝ + f x * spatialDiv u x := by
    funext x
    rw [spatialDiv_smul (hf.1.differentiable (by simp)).differentiableAt
      (hu.1.differentiable (by simp)).differentiableAt, spatialGrad_eq_gradient]
  rw [hsmul, integral_add] at hzero
  · linarith
  · exact (hf.gradient_periodic.inner (hu.of_le bot_le)).integrable
  · exact ((hf.of_le bot_le).mul hu.spatialDiv_periodic).integrable

theorem integral_mul_laplacian_eq_neg_inner_gradient {d : ℕ} {f g : Euc d → ℝ}
    (hf : IsPeriodicContDiff 1 f) (hg : IsPeriodicContDiff 2 g) :
    ∫ x in unitCube d, f x * Δ g x = - ∫ x in unitCube d, ⟪∇ f x, ∇ g x⟫_ℝ := by
  have hg' : IsPeriodicContDiff (1 + 1) g := by
    rwa [show (1 : WithTop ℕ∞) + 1 = 2 by rfl]
  have hdiv : Δ g = spatialDiv (∇ g) := by
    funext x
    rw [← spatialDiv_spatialGrad hg.1.contDiffAt]
    have hsg : spatialGrad g = ∇ g := funext fun y ↦ spatialGrad_eq_gradient g y
    rw [hsg]
  rw [hdiv]
  have hibp := integral_inner_gradient_eq_neg_mul_div hf hg'.gradient_periodic
  linarith

theorem integral_laplacian_unitCube_eq_zero {d : ℕ} {f : Euc d → ℝ}
    (hf : IsPeriodicContDiff 2 f) :
    ∫ x in unitCube d, Δ f x = 0 := by
  have h1 : IsPeriodicContDiff 1 (fun _ : Euc d ↦ (1 : ℝ)) :=
    ⟨contDiff_const, IsUnitPeriodic.const 1⟩
  simpa using integral_mul_laplacian_eq_neg_inner_gradient h1 hf

theorem integral_mul_laplacian_comm {d : ℕ} {f g : Euc d → ℝ}
    (hf : IsPeriodicContDiff 2 f) (hg : IsPeriodicContDiff 2 g) :
    ∫ x in unitCube d, f x * Δ g x = ∫ x in unitCube d, Δ f x * g x := by
  have h1 := integral_mul_laplacian_eq_neg_inner_gradient (hf.of_le (by norm_num)) hg
  have h2 := integral_mul_laplacian_eq_neg_inner_gradient (hg.of_le (by norm_num)) hf
  have hcomm : (fun x ↦ ⟪∇ f x, ∇ g x⟫_ℝ) = fun x ↦ ⟪∇ g x, ∇ f x⟫_ℝ := by
    funext x; exact real_inner_comm _ _
  have hmul : (fun x ↦ g x * Δ f x) = fun x ↦ Δ f x * g x := by
    funext x; exact mul_comm _ _
  rw [h1, hcomm, ← h2, hmul]

theorem integral_mul_iterLaplacian_eq {d : ℕ} (k : ℕ) {f g : Euc d → ℝ}
    (hf : IsPeriodicContDiff (2 * k : ℕ) f) (hg : IsPeriodicContDiff (2 * k : ℕ) g) :
    ∫ x in unitCube d, f x * iterLaplacian k g x =
      ∫ x in unitCube d, iterLaplacian k f x * g x := by
  induction k generalizing f g with
  | zero => simp
  | succ k ih =>
    have hf2 : IsPeriodicContDiff 2 f :=
      hf.of_le (by exact_mod_cast (by omega : 2 ≤ 2 * (k + 1)))
    have hg2k : IsPeriodicContDiff 2 (iterLaplacian k g) := by
      apply IsPeriodicContDiff.iterLaplacian_periodic k
      refine hg.of_le ?_
      exact_mod_cast (by omega : 2 + 2 * k ≤ 2 * (k + 1))
    rw [iterLaplacian_succ, integral_mul_laplacian_comm hf2 hg2k]
    have hLf : IsPeriodicContDiff (2 * k : ℕ) (Δ f) := by
      apply IsPeriodicContDiff.laplacian_periodic
      refine hf.of_le ?_
      exact_mod_cast (by omega : 2 * k + 2 ≤ 2 * (k + 1))
    have hg2k' : IsPeriodicContDiff (2 * k : ℕ) g :=
      hg.of_le (by exact_mod_cast (by omega : 2 * k ≤ 2 * (k + 1)))
    rw [ih hLf hg2k', iterLaplacian_succ_left]

theorem neg_one_pow_mul_integral_iterLaplacian_self_nonneg {d : ℕ} (k : ℕ) {f : Euc d → ℝ}
    (hf : IsPeriodicContDiff (2 * k : ℕ) f) :
    0 ≤ (-1 : ℝ) ^ k * ∫ x in unitCube d, f x * iterLaplacian k f x := by
  rcases Nat.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · have hpow : (-1 : ℝ) ^ (m + m) = 1 := by
      rw [← two_mul, pow_mul]; norm_num
    rw [hpow, one_mul, iterLaplacian_add m m f]
    have hf_m : IsPeriodicContDiff (2 * m : ℕ) f :=
      hf.of_le (by exact_mod_cast (by omega : 2 * m ≤ 2 * (m + m)))
    have hgm : IsPeriodicContDiff (2 * m : ℕ) (iterLaplacian m f) := by
      apply IsPeriodicContDiff.iterLaplacian_periodic m
      refine hf.of_le ?_
      exact_mod_cast (by omega : 2 * m + 2 * m ≤ 2 * (m + m))
    rw [integral_mul_iterLaplacian_eq m hf_m hgm]
    exact integral_nonneg fun x ↦ mul_self_nonneg _
  · have hpow : (-1 : ℝ) ^ (2 * m + 1) = -1 := by rw [pow_add, pow_mul]; norm_num
    rw [hpow, neg_one_mul, show 2 * m + 1 = m + (1 + m) by omega, iterLaplacian_add m (1 + m) f,
      iterLaplacian_add 1 m f, iterLaplacian_succ, iterLaplacian_zero]
    have hf_m : IsPeriodicContDiff (2 * m : ℕ) f :=
      hf.of_le (by exact_mod_cast (by omega : 2 * m ≤ 2 * (2 * m + 1)))
    have hg_m : IsPeriodicContDiff (2 * m : ℕ) (Δ (iterLaplacian m f)) := by
      apply IsPeriodicContDiff.laplacian_periodic
      apply IsPeriodicContDiff.iterLaplacian_periodic m
      refine hf.of_le ?_
      exact_mod_cast (by omega : 2 * m + 2 + 2 * m ≤ 2 * (2 * m + 1))
    have hu : IsPeriodicContDiff 2 (iterLaplacian m f) := by
      apply IsPeriodicContDiff.iterLaplacian_periodic m
      refine hf.of_le ?_
      exact_mod_cast (by omega : 2 + 2 * m ≤ 2 * (2 * m + 1))
    rw [integral_mul_iterLaplacian_eq m hf_m hg_m,
      integral_mul_laplacian_eq_neg_inner_gradient (hu.of_le (by norm_num)) hu, neg_neg]
    exact integral_nonneg fun x ↦ real_inner_self_nonneg

private lemma unitCube_translate_disjoint {d : ℕ} {y : Euc d} {k₁ k₂ : Fin d → ℤ}
    (h₁ : y - intVec k₁ ∈ unitCube d) (h₂ : y - intVec k₂ ∈ unitCube d) : k₁ = k₂ := by
  ext i
  have ha := h₁ i
  have hb := h₂ i
  simp only [PiLp.sub_apply, intVec_apply, Set.mem_Ioo] at ha hb
  have hr : |(k₁ i : ℝ) - (k₂ i : ℝ)| < 1 := abs_sub_lt_iff.mpr ⟨by linarith, by linarith⟩
  have hlt : |k₁ i - k₂ i| < 1 := by exact_mod_cast hr
  exact sub_eq_zero.mp (Int.abs_lt_one_iff.mp hlt)

private noncomputable def periodizeCompact {d : ℕ} (φ : Euc d → ℝ) (x : Euc d) : ℝ :=
  ∑' k : Fin d → ℤ, φ (x - intVec k)

private lemma periodizeCompact_eq_on_unitCube {d : ℕ} {φ : Euc d → ℝ}
    (hsupp : Function.support φ ⊆ unitCube d) {x : Euc d} (hx : x ∈ unitCube d) :
    periodizeCompact φ x = φ x := by
  unfold periodizeCompact
  rw [tsum_eq_single (0 : Fin d → ℤ)]
  · simp
  · intro k hk
    by_contra hne
    have hmem : x - intVec k ∈ unitCube d := hsupp (Function.mem_support.mpr hne)
    have hx0 : x - intVec (0 : Fin d → ℤ) ∈ unitCube d := by simpa using hx
    exact hk (unitCube_translate_disjoint hmem hx0)

private lemma isUnitPeriodic_periodizeCompact {d : ℕ} (φ : Euc d → ℝ) :
    IsUnitPeriodic (periodizeCompact φ) := by
  intro x m
  unfold periodizeCompact
  rw [← (Equiv.subRight m).tsum_eq (fun k ↦ φ (x - intVec k))]
  refine tsum_congr fun k ↦ ?_
  have hvec : x + intVec m - intVec k = x - intVec (Equiv.subRight m k) := by
    ext i; simp [intVec_apply, Equiv.subRight]; ring
  rw [hvec]

private lemma contDiff_periodizeCompact {d : ℕ} {φ : Euc d → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (hsupp : Function.support φ ⊆ unitCube d) : ContDiff ℝ ∞ (periodizeCompact φ) := by
  rw [contDiff_iff_contDiffAt]
  intro x₀
  let S : Finset (Fin d → ℤ) :=
    Fintype.piFinset fun i : Fin d ↦ Finset.Icc (⌊x₀ i⌋ - 2) (⌈x₀ i⌉ + 2)
  have heq : periodizeCompact φ =ᶠ[𝓝 x₀] fun y ↦ ∑ k ∈ S, φ (y - intVec k) := by
    refine Filter.eventually_of_mem (Metric.ball_mem_nhds x₀ zero_lt_one) fun y hy ↦ ?_
    unfold periodizeCompact
    refine tsum_eq_sum fun k hk ↦ ?_
    by_contra hne
    have hmem : y - intVec k ∈ unitCube d := hsupp (Function.mem_support.mpr hne)
    apply hk
    simp only [S, Fintype.mem_piFinset, Finset.mem_Icc]
    intro i
    have hyx : |y i - x₀ i| < 1 := by
      have hle : ‖(y - x₀) i‖ ≤ ‖y - x₀‖ := PiLp.norm_apply_le (y - x₀) i
      rw [← dist_eq_norm] at hle
      exact lt_of_le_of_lt (by simpa [Real.norm_eq_abs, PiLp.sub_apply] using hle)
        (Metric.mem_ball.mp hy)
    have hcube := hmem i
    simp only [PiLp.sub_apply, intVec_apply, Set.mem_Ioo] at hcube
    have hylt : x₀ i - 1 < y i := by linarith [(abs_lt.mp hyx).1]
    have hygt : y i < x₀ i + 1 := by linarith [(abs_lt.mp hyx).2]
    have hfl : (⌊x₀ i⌋ : ℝ) ≤ x₀ i := Int.floor_le _
    have hcl : x₀ i ≤ (⌈x₀ i⌉ : ℝ) := Int.le_ceil _
    have hk1 : (⌊x₀ i⌋ - 2 : ℝ) < (k i : ℝ) := by linarith
    have hk2 : (k i : ℝ) < (⌈x₀ i⌉ + 2 : ℝ) := by linarith
    exact ⟨le_of_lt (by exact_mod_cast hk1), le_of_lt (by exact_mod_cast hk2)⟩
  have hsum : ContDiff ℝ ∞ (fun y ↦ ∑ k ∈ S, φ (y - intVec k)) :=
    ContDiff.sum fun k _ ↦ hφ.comp (contDiff_id.sub contDiff_const)
  exact hsum.contDiffAt.congr_of_eventuallyEq heq

/-- **Periodic du Bois–Reymond lemma**: if `f` is integrable on `unitCube d` and integrates to `0`
against every `C^∞` unit-periodic scalar test function, then `f = 0` a.e. on `unitCube d`. -/
theorem ae_eq_zero_of_integral_periodic_contDiff_eq_zero {d : ℕ} {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] {f : Euc d → F}
    (hf : Integrable f (torusMeasure d))
    (h : ∀ ψ : Euc d → ℝ, IsPeriodicContDiff ∞ ψ → ∫ x in unitCube d, ψ x • f x = 0) :
    f =ᵐ[torusMeasure d] 0 := by
  have hf_on : IntegrableOn f (unitCube d) volume := hf
  have hloc : LocallyIntegrableOn f (unitCube d) volume := hf_on.locallyIntegrableOn
  have hae := (isOpen_unitCube d).ae_eq_zero_of_integral_contDiff_smul_eq_zero hloc
      fun φ hφ _ htsupp ↦ by
    have hsupp : Function.support φ ⊆ unitCube d := (subset_tsupport φ).trans htsupp
    have hψ : IsPeriodicContDiff ∞ (periodizeCompact φ) :=
      ⟨contDiff_periodizeCompact hφ hsupp, isUnitPeriodic_periodizeCompact φ⟩
    have hcongr : Set.EqOn (fun x ↦ periodizeCompact φ x • f x) (fun x ↦ φ x • f x)
        (unitCube d) := fun x hx ↦ by
      dsimp only
      rw [periodizeCompact_eq_on_unitCube hsupp hx]
    have hzero : ∫ x in unitCube d, φ x • f x = 0 := by
      rw [← setIntegral_congr_fun (measurableSet_unitCube d) hcongr]
      exact h _ hψ
    have hcompl : ∀ x ∉ unitCube d, φ x • f x = 0 := fun x hx ↦ by
      have : φ x = 0 := by
        by_contra hne
        exact hx (hsupp (Function.mem_support.mpr hne))
      simp [this]
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hcompl]
    exact hzero
  exact (ae_restrict_iff' (measurableSet_unitCube d)).mpr hae

theorem ae_eq_zero_of_integral_periodic_contDiff_two_eq_zero {d : ℕ} {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] {f : Euc d → F}
    (hf : Integrable f (torusMeasure d))
    (h : ∀ ψ : Euc d → ℝ, IsPeriodicContDiff 2 ψ → ∫ x in unitCube d, ψ x • f x = 0) :
    f =ᵐ[torusMeasure d] 0 :=
  ae_eq_zero_of_integral_periodic_contDiff_eq_zero hf fun ψ hψ ↦ h ψ (hψ.of_le (by simp))

theorem ae_eq_zero_of_integral_periodic_contDiff_mul_eq_zero {d : ℕ} {f : Euc d → ℝ}
    (hf : Integrable f (torusMeasure d))
    (h : ∀ ψ : Euc d → ℝ, IsPeriodicContDiff ∞ ψ → ∫ x in unitCube d, ψ x * f x = 0) :
    f =ᵐ[torusMeasure d] 0 :=
  ae_eq_zero_of_integral_periodic_contDiff_eq_zero hf fun ψ hψ ↦ by
    simpa [smul_eq_mul] using h ψ hψ

end PeriodicCalculus

/-! ### 3. Periodic Sobolev Spaces `W^{1,p}(𝕋^d)` -/

section PeriodicSobolevSpaces

theorem integrable_periodicContDiff_smul {d : ℕ} {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {φ : Euc d → ℝ} {f : Euc d → F} (hφ : IsPeriodicContDiff 0 φ)
    (hf : Integrable f (torusMeasure d)) :
    Integrable (fun x ↦ φ x • f x) (torusMeasure d) := by
  obtain ⟨C, _, hC⟩ := hφ.bounded
  refine (hf.norm.const_mul C).mono'
    (hφ.1.continuous.aestronglyMeasurable.smul hf.aestronglyMeasurable) (ae_of_all _ fun x ↦ ?_)
  rw [norm_smul]
  exact mul_le_mul_of_nonneg_right (hC x) (norm_nonneg _)

theorem integrable_smul_periodicContDiff {d : ℕ} {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {f : Euc d → ℝ} {v : Euc d → F} (hf : Integrable f (torusMeasure d))
    (hv : IsPeriodicContDiff 0 v) :
    Integrable (fun x ↦ f x • v x) (torusMeasure d) := by
  obtain ⟨C, _, hC⟩ := hv.bounded
  refine (hf.norm.const_mul C).mono'
    (hf.aestronglyMeasurable.smul hv.1.continuous.aestronglyMeasurable) (ae_of_all _ fun x ↦ ?_)
  rw [norm_smul, mul_comm C]
  exact mul_le_mul_of_nonneg_left (hC x) (norm_nonneg _)

theorem memLp_periodicContDiff_smul {d : ℕ} {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {p : ℝ≥0∞} {φ : Euc d → ℝ} {f : Euc d → F}
    (hφ : IsPeriodicContDiff 0 φ) (hf : MemLp f p (torusMeasure d)) :
    MemLp (fun x ↦ φ x • f x) p (torusMeasure d) := by
  obtain ⟨C, hC0, hC⟩ := hφ.bounded
  refine (hf.norm.const_mul C).mono'
    (hφ.1.continuous.aestronglyMeasurable.smul hf.aestronglyMeasurable) (ae_of_all _ fun x ↦ ?_)
  rw [norm_smul]
  exact mul_le_mul_of_nonneg_right (hC x) (norm_nonneg _)

theorem memLp_smul_periodicContDiff {d : ℕ} {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {p : ℝ≥0∞} {f : Euc d → ℝ} {v : Euc d → F}
    (hf : MemLp f p (torusMeasure d)) (hv : IsPeriodicContDiff 0 v) :
    MemLp (fun x ↦ f x • v x) p (torusMeasure d) := by
  obtain ⟨C, hC0, hC⟩ := hv.bounded
  refine (hf.norm.const_mul C).mono'
    (hf.aestronglyMeasurable.smul hv.1.continuous.aestronglyMeasurable) (ae_of_all _ fun x ↦ ?_)
  rw [norm_smul, mul_comm C]
  exact mul_le_mul_of_nonneg_left (hC x) (norm_nonneg _)

theorem integrable_sum_finset {d : ℕ} {ι F : Type*}
    [NormedAddCommGroup F] {μ : Measure (Euc d)} (s : Finset ι)
    {f : ι → Euc d → F} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun x ↦ ∑ i ∈ s, f i x) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hfun : (fun x ↦ ∑ i ∈ insert a s, f i x) = fun x ↦ f a x + ∑ i ∈ s, f i x := by
      funext x; rw [Finset.sum_insert ha]
    rw [hfun]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

theorem integral_sum_finset {d : ℕ} {ι F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] {μ : Measure (Euc d)}
    (s : Finset ι) {f : ι → Euc d → F} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    ∫ x, (∑ i ∈ s, f i x) ∂μ = ∑ i ∈ s, ∫ x, f i x ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hfun : (fun x ↦ ∑ i ∈ insert a s, f i x) = fun x ↦ f a x + ∑ i ∈ s, f i x := by
      funext x; rw [Finset.sum_insert ha]
    rw [hfun, integral_add (hf a (Finset.mem_insert_self a s))
      (integrable_sum_finset s fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi), Finset.sum_insert ha]

theorem memLp_sum_finset {d : ℕ} {ι F : Type*}
    [NormedAddCommGroup F] {μ : Measure (Euc d)} {p : ℝ≥0∞}
    (s : Finset ι) {f : ι → Euc d → F} (hf : ∀ i ∈ s, MemLp (f i) p μ) :
    MemLp (fun x ↦ ∑ i ∈ s, f i x) p μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hfun : (fun x ↦ ∑ i ∈ insert a s, f i x) = fun x ↦ f a x + ∑ i ∈ s, f i x := by
      funext x; rw [Finset.sum_insert ha]
    rw [hfun]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- `g : ℝ^d → ℝ^d` is the weak gradient of `u : ℝ^d → ℝ` on `𝕋^d` (`Q = (-1/2, 1/2)^d`). -/
def HasPeriodicWeakGrad {d : ℕ} (u : Euc d → ℝ) (g : Euc d → Euc d) : Prop :=
  Integrable u (torusMeasure d) ∧
  Integrable g (torusMeasure d) ∧
  ∀ φ : Euc d → ℝ, IsPeriodicContDiff 1 φ →
    ∫ x in unitCube d, u x • ∇ φ x = - ∫ x in unitCube d, φ x • g x

/-- Predicate `u ∈ W^{1,p}(𝕋^d)`:
`u` and a periodic weak gradient belong to `L^p(torusMeasure d)`. -/
def MemPeriodicW1p {d : ℕ} (p : ℝ≥0∞) (u : Euc d → ℝ) : Prop :=
  MemLp u p (torusMeasure d) ∧
  ∃ g : Euc d → Euc d, MemLp g p (torusMeasure d) ∧ HasPeriodicWeakGrad u g

theorem memPeriodicW1p_mk {d : ℕ} {p : ℝ≥0∞} {u : Euc d → ℝ} {g : Euc d → Euc d}
    (hu : MemLp u p (torusMeasure d)) (hg : MemLp g p (torusMeasure d))
    (hweak : HasPeriodicWeakGrad u g) : MemPeriodicW1p p u :=
  ⟨hu, g, hg, hweak⟩

theorem HasPeriodicWeakGrad.integrable {d : ℕ} {u : Euc d → ℝ} {g : Euc d → Euc d}
    (h : HasPeriodicWeakGrad u g) : Integrable u (torusMeasure d) := h.1

theorem HasPeriodicWeakGrad.integrable_grad {d : ℕ} {u : Euc d → ℝ} {g : Euc d → Euc d}
    (h : HasPeriodicWeakGrad u g) : Integrable g (torusMeasure d) := h.2.1

theorem HasPeriodicWeakGrad.integral_smul_gradient {d : ℕ} {u : Euc d → ℝ} {g : Euc d → Euc d}
    (h : HasPeriodicWeakGrad u g) {φ : Euc d → ℝ} (hφ : IsPeriodicContDiff 1 φ) :
    ∫ x in unitCube d, u x • ∇ φ x = - ∫ x in unitCube d, φ x • g x :=
  h.2.2 φ hφ

theorem MemPeriodicW1p.memLp {d : ℕ} {p : ℝ≥0∞} {u : Euc d → ℝ} (h : MemPeriodicW1p p u) :
    MemLp u p (torusMeasure d) := h.1

/-- Chosen periodic weak gradient of `u` (unique `torusMeasure d`-a.e.). -/
def periodicWeakGrad {d : ℕ} (u : Euc d → ℝ) : Euc d → Euc d := by
  classical
  exact if h : ∃ g : Euc d → Euc d, HasPeriodicWeakGrad u g then Classical.choose h else 0

theorem HasPeriodicWeakGrad.ae_eq {d : ℕ} {u : Euc d → ℝ} {g₁ g₂ : Euc d → Euc d}
    (h₁ : HasPeriodicWeakGrad u g₁) (h₂ : HasPeriodicWeakGrad u g₂) :
    g₁ =ᵐ[torusMeasure d] g₂ := by
  have hzero : (fun x ↦ g₁ x - g₂ x) =ᵐ[torusMeasure d] 0 := by
    refine ae_eq_zero_of_integral_periodic_contDiff_eq_zero (h₁.2.1.sub h₂.2.1) fun φ hφ ↦ ?_
    have hφ0 : IsPeriodicContDiff 0 φ := hφ.of_le (WithTop.coe_le_coe.mpr le_top)
    have hφ1 : IsPeriodicContDiff 1 φ := hφ.of_le (WithTop.coe_le_coe.mpr le_top)
    have hfun : (fun x ↦ φ x • (g₁ x - g₂ x)) = fun x ↦ φ x • g₁ x - φ x • g₂ x := by
      funext x; exact smul_sub _ _ _
    have heq : ∫ x in unitCube d, φ x • g₁ x = ∫ x in unitCube d, φ x • g₂ x :=
      neg_inj.mp (by rw [← h₁.2.2 φ hφ1, ← h₂.2.2 φ hφ1])
    have hint1 := integrable_periodicContDiff_smul hφ0 h₁.2.1
    have hint2 := integrable_periodicContDiff_smul hφ0 h₂.2.1
    dsimp only [torusMeasure] at hint1 hint2
    rw [hfun, integral_sub hint1 hint2, heq, sub_self]
  filter_upwards [hzero] with x hx
  exact sub_eq_zero.mp hx

theorem HasPeriodicWeakGrad.periodicWeakGrad_ae_eq {d : ℕ} {u : Euc d → ℝ} {g : Euc d → Euc d}
    (h : HasPeriodicWeakGrad u g) : periodicWeakGrad u =ᵐ[torusMeasure d] g := by
  classical
  have hex : ∃ g' : Euc d → Euc d, HasPeriodicWeakGrad u g' := ⟨g, h⟩
  exact (by simpa [periodicWeakGrad, hex] using Classical.choose_spec hex :
    HasPeriodicWeakGrad u (periodicWeakGrad u)).ae_eq h

theorem MemPeriodicW1p.hasPeriodicWeakGrad {d : ℕ} {p : ℝ≥0∞} {u : Euc d → ℝ}
    (hu : MemPeriodicW1p p u) : HasPeriodicWeakGrad u (periodicWeakGrad u) := by
  classical
  rcases hu.2 with ⟨g, _, hg⟩
  have hex : ∃ g' : Euc d → Euc d, HasPeriodicWeakGrad u g' := ⟨g, hg⟩
  simpa [periodicWeakGrad, hex] using Classical.choose_spec hex

theorem MemPeriodicW1p.memLp_grad {d : ℕ} {p : ℝ≥0∞} {u : Euc d → ℝ}
    (hu : MemPeriodicW1p p u) : MemLp (periodicWeakGrad u) p (torusMeasure d) := by
  rcases hu.2 with ⟨g, hgp, hg⟩
  exact hgp.ae_eq hg.periodicWeakGrad_ae_eq.symm

theorem integrable_euc_proj {d : ℕ} {μ : Measure (Euc d)} {g : Euc d → Euc d}
    (hg : Integrable g μ) (i : Fin d) : Integrable (fun x ↦ g x i) μ := by
  let L : Euc d →L[ℝ] ℝ := innerSL ℝ (EuclideanSpace.single i (1 : ℝ))
  have hfun : (fun x ↦ g x i) = fun x ↦ L (g x) := by
    funext x
    simp [L, innerSL_apply_apply, PiLp.inner_apply, EuclideanSpace.single]
  rw [hfun]
  exact L.integrable_comp hg

theorem HasPeriodicWeakGrad.congr_ae {d : ℕ} {u₁ u₂ : Euc d → ℝ} {g₁ g₂ : Euc d → Euc d}
    (h : HasPeriodicWeakGrad u₁ g₁) (hu : u₁ =ᵐ[torusMeasure d] u₂)
    (hg : g₁ =ᵐ[torusMeasure d] g₂) : HasPeriodicWeakGrad u₂ g₂ := by
  refine ⟨h.1.congr hu, h.2.1.congr hg, fun φ hφ ↦ ?_⟩
  have hL : (fun x ↦ u₁ x • ∇ φ x) =ᵐ[torusMeasure d] fun x ↦ u₂ x • ∇ φ x :=
    hu.mono fun x hx ↦ by dsimp only; rw [hx]
  have hR : (fun x ↦ φ x • g₁ x) =ᵐ[torusMeasure d] fun x ↦ φ x • g₂ x :=
    hg.mono fun x hx ↦ by dsimp only; rw [hx]
  dsimp only [torusMeasure] at hL hR
  rw [← integral_congr_ae hL, ← integral_congr_ae hR]
  exact h.2.2 φ hφ

theorem MemPeriodicW1p.ae_eq {d : ℕ} {p : ℝ≥0∞} {u₁ u₂ : Euc d → ℝ}
    (h₁ : MemPeriodicW1p p u₁) (hu : u₁ =ᵐ[torusMeasure d] u₂) : MemPeriodicW1p p u₂ := by
  rcases h₁.2 with ⟨g, hgp, hg⟩
  exact ⟨h₁.1.ae_eq hu, g, hgp, hg.congr_ae hu .rfl⟩

theorem HasPeriodicWeakGrad.integral_mul_partialDeriv {d : ℕ} {u : Euc d → ℝ} {g : Euc d → Euc d}
    (h : HasPeriodicWeakGrad u g) {φ : Euc d → ℝ} (hφ : IsPeriodicContDiff 1 φ) (i : Fin d) :
    ∫ x in unitCube d, u x * partialDeriv i φ x = - ∫ x in unitCube d, φ x * g x i := by
  let L : Euc d →L[ℝ] ℝ := innerSL ℝ (EuclideanSpace.single i (1 : ℝ))
  have hcomm1 := L.integral_comp_comm (integrable_smul_periodicContDiff h.1 hφ.gradient_of_one)
  have hcomm2 := L.integral_comp_comm
    (integrable_periodicContDiff_smul (hφ.of_le (zero_le : (0 : WithTop ℕ∞) ≤ 1)) h.2.1)
  dsimp only [torusMeasure] at hcomm1 hcomm2
  have h1 : (fun x ↦ L (u x • ∇ φ x)) = fun x ↦ u x * partialDeriv i φ x := by
    funext x
    rw [innerSL_apply_apply, real_inner_smul_right, real_inner_comm, PiLp.inner_apply]
    simp [EuclideanSpace.single, gradient_apply_eq_partialDeriv]
  have h2 : (fun x ↦ L (φ x • g x)) = fun x ↦ φ x * g x i := by
    funext x
    rw [innerSL_apply_apply, real_inner_smul_right, real_inner_comm, PiLp.inner_apply]
    simp [EuclideanSpace.single]
  have heq : ∫ x in unitCube d, u x • ∇ φ x = - ∫ x in unitCube d, φ x • g x := h.2.2 φ hφ
  rw [← h1, hcomm1, heq, map_neg, ← hcomm2, h2]

theorem hasPeriodicWeakGrad_of_forall_partialDeriv {d : ℕ} {u : Euc d → ℝ} {g : Euc d → Euc d}
    (hu : Integrable u (torusMeasure d)) (hg : Integrable g (torusMeasure d))
    (h : ∀ φ : Euc d → ℝ, IsPeriodicContDiff 1 φ → ∀ i : Fin d,
      ∫ x in unitCube d, u x * partialDeriv i φ x = - ∫ x in unitCube d, φ x * g x i) :
    HasPeriodicWeakGrad u g := by
  refine ⟨hu, hg, fun φ hφ ↦ ?_⟩
  have hL : ∫ x in unitCube d, u x • ∇ φ x =
      ∑ i : Fin d, (∫ x in unitCube d, u x * partialDeriv i φ x) •
        EuclideanSpace.single i (1 : ℝ) := by
    have hfun : (fun x ↦ u x • ∇ φ x) =
        fun x ↦ ∑ i : Fin d, (u x * partialDeriv i φ x) • EuclideanSpace.single i (1 : ℝ) := by
      funext x
      conv_lhs => rw [euc_eq_sum_single (u x • ∇ φ x)]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [PiLp.smul_apply, smul_eq_mul, gradient_apply_eq_partialDeriv]
    rw [hfun, integral_sum_finset]
    · exact Finset.sum_congr rfl fun i _ ↦ by rw [integral_smul_const]
    · intro i _
      have hi : IsPeriodicContDiff 0
          (fun x ↦ partialDeriv i φ x • EuclideanSpace.single i (1 : ℝ)) :=
        ⟨(hφ.partialDeriv_of_one i).1.smul contDiff_const, fun x k ↦ by
          dsimp only; rw [(hφ.partialDeriv_of_one i).2 x k]⟩
      have hint := integrable_smul_periodicContDiff hu hi
      dsimp only [torusMeasure] at hint
      simpa [mul_smul] using hint
  have hR : ∫ x in unitCube d, φ x • g x =
      ∑ i : Fin d, (∫ x in unitCube d, φ x * g x i) • EuclideanSpace.single i (1 : ℝ) := by
    have hfun : (fun x ↦ φ x • g x) =
        fun x ↦ ∑ i : Fin d, (φ x * g x i) • EuclideanSpace.single i (1 : ℝ) := by
      funext x
      conv_lhs => rw [euc_eq_sum_single (φ x • g x)]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [PiLp.smul_apply, smul_eq_mul]
    rw [hfun, integral_sum_finset]
    · exact Finset.sum_congr rfl fun i _ ↦ by rw [integral_smul_const]
    · intro i _
      have hgi := integrable_euc_proj hg i
      have hmul : Integrable (fun x ↦ φ x * g x i) (torusMeasure d) := by
        simpa [smul_eq_mul] using
          integrable_periodicContDiff_smul (hφ.of_le (zero_le : (0 : WithTop ℕ∞) ≤ 1)) hgi
      dsimp only [torusMeasure] at hmul
      exact hmul.smul_const (EuclideanSpace.single i (1 : ℝ))
  rw [hL, hR]
  simp_rw [h φ hφ]
  simp [Finset.sum_neg_distrib]

theorem hasPeriodicWeakGrad_const {d : ℕ} (c : ℝ) :
    HasPeriodicWeakGrad (fun _ : Euc d ↦ c) 0 := by
  refine ⟨integrable_const c, integrable_zero _ _ _, fun φ hφ ↦ ?_⟩
  have hfun : (fun x ↦ c • ∇ φ x) =
      fun x ↦ ∑ i : Fin d, (c * partialDeriv i φ x) • EuclideanSpace.single i (1 : ℝ) := by
    funext x
    conv_lhs => rw [euc_eq_sum_single (c • ∇ φ x)]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [PiLp.smul_apply, smul_eq_mul, gradient_apply_eq_partialDeriv]
  rw [hfun, integral_sum_finset]
  · simp [integral_smul_const, integral_const_mul, integral_partialDeriv_unitCube_eq_zero hφ]
  · intro i _
    have hi : IsPeriodicContDiff 0
        (fun x ↦ (c * partialDeriv i φ x) • EuclideanSpace.single i (1 : ℝ)) :=
      ⟨(contDiff_const.mul (hφ.partialDeriv_of_one i).1).smul contDiff_const, fun x k ↦ by
        dsimp only; rw [(hφ.partialDeriv_of_one i).2 x k]⟩
    exact hi.integrable

theorem HasPeriodicWeakGrad.add {d : ℕ} {u₁ u₂ : Euc d → ℝ} {g₁ g₂ : Euc d → Euc d}
    (h₁ : HasPeriodicWeakGrad u₁ g₁) (h₂ : HasPeriodicWeakGrad u₂ g₂) :
    HasPeriodicWeakGrad (fun x ↦ u₁ x + u₂ x) (fun x ↦ g₁ x + g₂ x) := by
  refine ⟨h₁.1.add h₂.1, h₁.2.1.add h₂.2.1, fun φ hφ ↦ ?_⟩
  have h1 : (fun x ↦ (u₁ x + u₂ x) • ∇ φ x) = fun x ↦ u₁ x • ∇ φ x + u₂ x • ∇ φ x := by
    funext x; exact add_smul _ _ _
  have h2 : (fun x ↦ φ x • (g₁ x + g₂ x)) = fun x ↦ φ x • g₁ x + φ x • g₂ x := by
    funext x; exact smul_add _ _ _
  have hint1 := integrable_smul_periodicContDiff h₁.1 hφ.gradient_of_one
  have hint2 := integrable_smul_periodicContDiff h₂.1 hφ.gradient_of_one
  have hint3 := integrable_periodicContDiff_smul (hφ.of_le (zero_le : (0 : WithTop ℕ∞) ≤ 1)) h₁.2.1
  have hint4 := integrable_periodicContDiff_smul (hφ.of_le (zero_le : (0 : WithTop ℕ∞) ≤ 1)) h₂.2.1
  dsimp only [torusMeasure] at hint1 hint2 hint3 hint4
  rw [h1, integral_add hint1 hint2, h2, integral_add hint3 hint4, h₁.2.2 φ hφ, h₂.2.2 φ hφ]
  abel

theorem HasPeriodicWeakGrad.neg {d : ℕ} {u : Euc d → ℝ} {g : Euc d → Euc d}
    (h : HasPeriodicWeakGrad u g) : HasPeriodicWeakGrad (fun x ↦ -u x) (fun x ↦ -g x) := by
  refine ⟨h.1.neg, h.2.1.neg, fun φ hφ ↦ ?_⟩
  rw [show (fun x ↦ (-u x) • ∇ φ x) = fun x ↦ -(u x • ∇ φ x) by funext x; exact neg_smul _ _,
    integral_neg, show (fun x ↦ φ x • (-g x)) = fun x ↦ -(φ x • g x) by
    funext x; exact smul_neg _ _, integral_neg, h.2.2 φ hφ]

theorem HasPeriodicWeakGrad.sub {d : ℕ} {u₁ u₂ : Euc d → ℝ} {g₁ g₂ : Euc d → Euc d}
    (h₁ : HasPeriodicWeakGrad u₁ g₁) (h₂ : HasPeriodicWeakGrad u₂ g₂) :
    HasPeriodicWeakGrad (fun x ↦ u₁ x - u₂ x) (fun x ↦ g₁ x - g₂ x) := by
  simpa only [sub_eq_add_neg] using h₁.add h₂.neg

theorem HasPeriodicWeakGrad.smul {d : ℕ} {u : Euc d → ℝ} {g : Euc d → Euc d}
    (c : ℝ) (h : HasPeriodicWeakGrad u g) :
    HasPeriodicWeakGrad (fun x ↦ c * u x) (fun x ↦ c • g x) := by
  have hg : Integrable (fun x ↦ c • g x) (torusMeasure d) := by
    simpa using (c • ContinuousLinearMap.id ℝ (Euc d)).integrable_comp h.2.1
  refine ⟨h.1.const_mul c, hg, fun φ hφ ↦ ?_⟩
  rw [show (fun x ↦ (c * u x) • ∇ φ x) = fun x ↦ c • (u x • ∇ φ x) by
    funext x; rw [mul_smul], integral_smul, h.2.2 φ hφ,
    show (fun x ↦ φ x • (c • g x)) = fun x ↦ c • (φ x • g x) by
    funext x; rw [smul_comm], integral_smul, smul_neg]

theorem IsPeriodicContDiff.hasPeriodicWeakGrad {d : ℕ} {u : Euc d → ℝ}
    (hu : IsPeriodicContDiff 1 u) : HasPeriodicWeakGrad u (∇ u) := by
  refine hasPeriodicWeakGrad_of_forall_partialDeriv
    (hu.of_le (zero_le : (0 : WithTop ℕ∞) ≤ 1)).integrable
    hu.gradient_of_one.integrable fun φ hφ i ↦ ?_
  rw [show (fun x ↦ φ x * (∇ u x) i) = fun x ↦ φ x * partialDeriv i u x by
    funext x; rw [gradient_apply_eq_partialDeriv],
    integral_mul_partialDeriv_eq_neg hφ hu i, neg_neg]
  congr 1; funext x; ring

theorem HasPeriodicWeakGrad.integral_inner_eq_neg_mul_spatialDiv {d : ℕ} {u : Euc d → ℝ}
    {g : Euc d → Euc d} (h : HasPeriodicWeakGrad u g) {ψ : Euc d → Euc d}
    (hψ : IsPeriodicContDiff 1 ψ) :
    ∫ x in unitCube d, ⟪g x, ψ x⟫_ℝ = - ∫ x in unitCube d, u x * spatialDiv ψ x := by
  have hfun1 : (fun x ↦ ⟪g x, ψ x⟫_ℝ) = fun x ↦ ∑ i : Fin d, ψ x i * g x i := by
    funext x
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
  have hfun2 : (fun x ↦ u x * spatialDiv ψ x) =
      fun x ↦ ∑ i : Fin d, u x * partialDeriv i (fun y ↦ ψ y i) x := by
    funext x; rw [spatialDiv_apply, Finset.mul_sum]
  rw [hfun1, hfun2, integral_sum_finset, integral_sum_finset]
  · rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hψi := hψ.proj i
    linarith [h.integral_mul_partialDeriv hψi i]
  · intro i _
    have hint := integrable_smul_periodicContDiff h.1 ((hψ.proj i).partialDeriv_of_one i)
    dsimp only [torusMeasure] at hint
    simpa [smul_eq_mul] using hint
  · intro i _
    have hψi := (hψ.of_le (zero_le : (0 : WithTop ℕ∞) ≤ 1)).proj i
    have hint := integrable_periodicContDiff_smul hψi (integrable_euc_proj h.2.1 i)
    dsimp only [torusMeasure] at hint
    simpa [smul_eq_mul] using hint

theorem HasPeriodicWeakGrad.contDiff_mul {d : ℕ} {u η : Euc d → ℝ} {g : Euc d → Euc d}
    (h : HasPeriodicWeakGrad u g) (hη : IsPeriodicContDiff 1 η) :
    HasPeriodicWeakGrad (fun x ↦ η x * u x) (fun x ↦ u x • ∇ η x + η x • g x) := by
  have hη0 := hη.of_le (zero_le : (0 : WithTop ℕ∞) ≤ 1)
  refine ⟨by simpa [smul_eq_mul] using integrable_periodicContDiff_smul hη0 h.1,
    (integrable_smul_periodicContDiff h.1 hη.gradient_of_one).add
      (integrable_periodicContDiff_smul hη0 h.2.1), fun φ hφ ↦ ?_⟩
  have hgrad_prod : ∀ x : Euc d, ∇ (fun y ↦ η y * φ y) x = η x • ∇ φ x + φ x • ∇ η x := by
    intro x; ext i
    rw [PiLp.add_apply, PiLp.smul_apply, PiLp.smul_apply, gradient_apply_eq_partialDeriv,
      gradient_apply_eq_partialDeriv, gradient_apply_eq_partialDeriv,
      partialDeriv_fun_mul i (hη.1.differentiable (by simp)).differentiableAt
        (hφ.1.differentiable (by simp)).differentiableAt, smul_eq_mul, smul_eq_mul]
    ring
  have h1 : (fun x ↦ (η x * u x) • ∇ φ x) =
      fun x ↦ u x • ∇ (fun y ↦ η y * φ y) x - φ x • (u x • ∇ η x) := by
    funext x
    rw [hgrad_prod x, smul_add, mul_smul, smul_comm (η x) (u x) (∇ φ x),
      smul_comm (u x) (φ x) (∇ η x)]
    abel
  have h2 : (fun x ↦ φ x • (u x • ∇ η x + η x • g x)) =
      fun x ↦ φ x • (u x • ∇ η x) + (η x * φ x) • g x := by
    funext x; rw [smul_add, mul_smul, smul_comm (φ x) (η x) (g x)]
  have hintA := integrable_smul_periodicContDiff h.1 (hη.mul hφ).gradient_of_one
  have hintB := integrable_periodicContDiff_smul (hφ.of_le (zero_le : (0 : WithTop ℕ∞) ≤ 1))
    (integrable_smul_periodicContDiff h.1 hη.gradient_of_one)
  have hintC := integrable_periodicContDiff_smul
    (hη0.mul (hφ.of_le (zero_le : (0 : WithTop ℕ∞) ≤ 1))) h.2.1
  dsimp only [torusMeasure] at hintA hintB hintC
  rw [h1, integral_sub hintA hintB, h.2.2 (fun y ↦ η y * φ y) (hη.mul hφ),
    h2, integral_add hintB hintC]
  abel

theorem memPeriodicW1p_const {d : ℕ} (p : ℝ≥0∞) (c : ℝ) :
    MemPeriodicW1p p (fun _ : Euc d ↦ c) :=
  ⟨memLp_const c, 0, MemLp.zero, hasPeriodicWeakGrad_const c⟩

theorem MemPeriodicW1p.add {d : ℕ} {p : ℝ≥0∞} {u₁ u₂ : Euc d → ℝ}
    (h₁ : MemPeriodicW1p p u₁) (h₂ : MemPeriodicW1p p u₂) :
    MemPeriodicW1p p (fun x ↦ u₁ x + u₂ x) := by
  rcases h₁.2 with ⟨g₁, hg₁p, hg₁⟩; rcases h₂.2 with ⟨g₂, hg₂p, hg₂⟩
  exact ⟨h₁.1.add h₂.1, fun x ↦ g₁ x + g₂ x, hg₁p.add hg₂p, hg₁.add hg₂⟩

theorem MemPeriodicW1p.neg {d : ℕ} {p : ℝ≥0∞} {u : Euc d → ℝ} (h : MemPeriodicW1p p u) :
    MemPeriodicW1p p (fun x ↦ -u x) := by
  rcases h.2 with ⟨g, hgp, hg⟩
  exact ⟨h.1.neg, fun x ↦ -g x, hgp.neg, hg.neg⟩

theorem MemPeriodicW1p.sub {d : ℕ} {p : ℝ≥0∞} {u₁ u₂ : Euc d → ℝ}
    (h₁ : MemPeriodicW1p p u₁) (h₂ : MemPeriodicW1p p u₂) :
    MemPeriodicW1p p (fun x ↦ u₁ x - u₂ x) := by
  simpa only [sub_eq_add_neg] using h₁.add h₂.neg

theorem MemPeriodicW1p.smul {d : ℕ} {p : ℝ≥0∞} {u : Euc d → ℝ} (c : ℝ)
    (h : MemPeriodicW1p p u) : MemPeriodicW1p p (fun x ↦ c * u x) := by
  rcases h.2 with ⟨g, hgp, hg⟩
  exact ⟨h.1.const_mul c, fun x ↦ c • g x, hgp.const_smul c, hg.smul c⟩

theorem IsPeriodicContDiff.memPeriodicW1p {d : ℕ} (p : ℝ≥0∞) {u : Euc d → ℝ}
    (hu : IsPeriodicContDiff 1 u) : MemPeriodicW1p p u :=
  ⟨(hu.of_le bot_le).memLp p, ∇ u, hu.gradient_of_one.memLp p, hu.hasPeriodicWeakGrad⟩

theorem IsPeriodicContDiff.periodicWeakGrad_ae_eq {d : ℕ} {u : Euc d → ℝ}
    (hu : IsPeriodicContDiff 1 u) : periodicWeakGrad u =ᵐ[torusMeasure d] ∇ u :=
  hu.hasPeriodicWeakGrad.periodicWeakGrad_ae_eq

theorem MemPeriodicW1p.contDiff_mul {d : ℕ} {p : ℝ≥0∞} {u η : Euc d → ℝ}
    (h : MemPeriodicW1p p u) (hη : IsPeriodicContDiff 1 η) :
    MemPeriodicW1p p (fun x ↦ η x * u x) := by
  rcases h.2 with ⟨g, hgp, hg⟩
  have hη0 := hη.of_le bot_le
  refine ⟨?_, fun x ↦ u x • ∇ η x + η x • g x, ?_, hg.contDiff_mul hη⟩
  · simpa [smul_eq_mul] using memLp_periodicContDiff_smul hη0 h.1
  · exact (memLp_smul_periodicContDiff h.1 hη.gradient_of_one).add
      (memLp_periodicContDiff_smul hη0 hgp)

/-- Real-valued `W^{1,p}(𝕋^d)` norm `‖u‖_{L^p} + ‖∇u‖_{L^p}`. -/
def periodicW1pNorm (d : ℕ) (p : ℝ≥0∞) (u : Euc d → ℝ) : ℝ :=
  (eLpNorm u p (torusMeasure d)).toReal +
    (eLpNorm (periodicWeakGrad u) p (torusMeasure d)).toReal

theorem periodicW1pNorm_def (d : ℕ) (p : ℝ≥0∞) (u : Euc d → ℝ) :
    periodicW1pNorm d p u =
      (eLpNorm u p (torusMeasure d)).toReal +
        (eLpNorm (periodicWeakGrad u) p (torusMeasure d)).toReal := by
  rfl

theorem periodicW1pNorm_nonneg (d : ℕ) (p : ℝ≥0∞) (u : Euc d → ℝ) :
    0 ≤ periodicW1pNorm d p u :=
  add_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg

theorem periodicW1pNorm_add_le {d : ℕ} {p : ℝ≥0∞} (hp : 1 ≤ p) {u v : Euc d → ℝ}
    (hu : MemPeriodicW1p p u) (hv : MemPeriodicW1p p v) :
    periodicW1pNorm d p (fun x ↦ u x + v x) ≤
      periodicW1pNorm d p u + periodicW1pNorm d p v := by
  have h1 : eLpNorm (fun x ↦ u x + v x) p (torusMeasure d) ≤
      eLpNorm u p (torusMeasure d) + eLpNorm v p (torusMeasure d) := by
    exact eLpNorm_add_le (f := u) (g := v) hp
  have hg := (hu.hasPeriodicWeakGrad.add hv.hasPeriodicWeakGrad).periodicWeakGrad_ae_eq
  have h2 : eLpNorm (periodicWeakGrad (fun x ↦ u x + v x)) p (torusMeasure d) ≤
      eLpNorm (periodicWeakGrad u) p (torusMeasure d) +
        eLpNorm (periodicWeakGrad v) p (torusMeasure d) :=
    (eLpNorm_congr_ae hg).trans_le (eLpNorm_add_le (f := periodicWeakGrad u)
      (g := periodicWeakGrad v) hp)
  have ht1 : (eLpNorm (fun x ↦ u x + v x) p (torusMeasure d)).toReal ≤
      (eLpNorm u p (torusMeasure d)).toReal + (eLpNorm v p (torusMeasure d)).toReal := by
    rw [← ENNReal.toReal_add hu.1.eLpNorm_lt_top.ne hv.1.eLpNorm_lt_top.ne]
    exact ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hu.1.eLpNorm_lt_top.ne,
      hv.1.eLpNorm_lt_top.ne⟩) h1
  have ht2 : (eLpNorm (periodicWeakGrad (fun x ↦ u x + v x)) p (torusMeasure d)).toReal ≤
      (eLpNorm (periodicWeakGrad u) p (torusMeasure d)).toReal +
        (eLpNorm (periodicWeakGrad v) p (torusMeasure d)).toReal := by
    rw [← ENNReal.toReal_add hu.memLp_grad.eLpNorm_lt_top.ne hv.memLp_grad.eLpNorm_lt_top.ne]
    exact ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hu.memLp_grad.eLpNorm_lt_top.ne,
      hv.memLp_grad.eLpNorm_lt_top.ne⟩) h2
  dsimp only [periodicW1pNorm]; linarith

theorem eLpNorm_mono_exponent_torusMeasure {d : ℕ} {F : Type*} [NormedAddCommGroup F]
    {f : Euc d → F} {p q : ℝ≥0∞} (hpq : p ≤ q) (_hf : AEStronglyMeasurable f (torusMeasure d)) :
    eLpNorm f p (torusMeasure d) ≤ eLpNorm f q (torusMeasure d) :=
  MeasureTheory.eLpNorm_le_eLpNorm_of_exponent_le hpq

theorem MemLp.mono_exponent_torusMeasure {d : ℕ} {F : Type*} [NormedAddCommGroup F]
    {f : Euc d → F} {p q : ℝ≥0∞} (hpq : p ≤ q) (hf : MemLp f q (torusMeasure d)) :
    MemLp f p (torusMeasure d) :=
  hf.mono_exponent hpq

theorem MemPeriodicW1p.mono_exponent {d : ℕ} {p q : ℝ≥0∞} (hpq : p ≤ q) {u : Euc d → ℝ}
    (hu : MemPeriodicW1p q u) : MemPeriodicW1p p u := by
  rcases hu.2 with ⟨g, hgq, hg⟩
  exact ⟨hu.1.mono_exponent hpq, g, hgq.mono_exponent hpq, hg⟩

end PeriodicSobolevSpaces

end Papers.arxiv_2604_00681
