/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuri Ashrafyan, Diogo A. Gomes,
   "Quantifying and minimizing collision intensity in stationary crowd flow", arXiv:2611.07837
   (v2), https://arxiv.org/abs/2611.07837. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.BumpFunction.Basic
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
public import Mathlib.Analysis.Calculus.BumpFunction.Normed
public import Mathlib.Analysis.Convolution
public import Papers.arxiv_2611_07837.RelaxedExistence
public import TauCeti.Analysis.Sobolev.W1p.Restriction

import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.Topology.MetricSpace.Bounded
import TauCeti.Analysis.Distribution.TestFunction.PartitionOfUnity
import TauCeti.Analysis.Sobolev.W1p.CompactSupport
import TauCeti.Analysis.Sobolev.W1p.Multiplication

/-!
# Section 5.3 (Part 1): Partition of Unity, Cutoffs, and the `TD²` Remainder

Supporting lemmas for boundary-preserving strict `TD²`-recovery (`thm:TD_strict_recovery`):

1. `exists_telescoping_pou`: locally finite nonnegative telescoping partition of unity
   `{φ_i : 𝓓(Ω, ℝ)}_{i : ℕ}` with compact exhaustion `{exhaustU Ω n}` and cutoffs `{χ_n}` on any
   bounded open set `Ω ⊂ ℝ²`.
2. `exists_testFunction_bound`, `testFunctionSMul`, and `stdBump`: reusable test-function
   multiplication `φ • u ∈ W^{1,1}_0(Ω)` and standard radial mollifier.
3. `td2Rem` and `td2RemClassical`: exact classical Leibniz rule `TD²(φ f) = φ TD² f + ℛ_φ[f]`,
   local vanishing of finite remainder sums, and `L¹` continuity bound in `q`.
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set TopologicalSpace TauCeti
open scoped ContDiff Convolution Distributions ENNReal Gradient InnerProductSpace NNReal
  Pointwise Real Topology

namespace Papers.arxiv_2611_07837

/-! ### 1. Telescoping Smooth Partition of Unity on Bounded Open `Ω ⊂ ℝ²` -/

lemma compl_nonempty_of_isBounded {Ω : Opens R2} (hbd : Bornology.IsBounded (Ω : Set R2)) :
    (Ω : Set R2)ᶜ.Nonempty := by
  by_contra h
  rw [Set.not_nonempty_iff_eq_empty, Set.compl_empty_iff] at h
  obtain ⟨R, hR⟩ := isBounded_iff_forall_norm_le.mp hbd
  have hx := hR (mkR2 (max R 0 + 1) 0) (by simp [h])
  have h0 : max R 0 + 1 ≤ ‖mkR2 (max R 0 + 1) 0‖ := by
    calc max R 0 + 1 = |max R 0 + 1| := (abs_of_pos (by positivity)).symm
      _ = ‖mkR2 (max R 0 + 1) 0 0‖ := by simp
      _ ≤ ‖mkR2 (max R 0 + 1) 0‖ := PiLp.norm_apply_le _ 0
  linarith [le_max_left R 0]

/-- Compact exhaustion set `{x ∈ Ω | dist(x, Ωᶜ) ≥ 1 / (n + 1)}`. -/
def exhaustK (Ω : Opens R2) (n : ℕ) : Set R2 :=
  {x : R2 | (1 : ℝ) / ((n : ℝ) + 1) ≤ Metric.infDist x (Ω : Set R2)ᶜ}

/-- Open exhaustion set `{x ∈ Ω | dist(x, Ωᶜ) > 1 / (n + 2)}`. -/
def exhaustU (Ω : Opens R2) (n : ℕ) : Opens R2 :=
  ⟨{x : R2 | (1 : ℝ) / ((n : ℝ) + 2) < Metric.infDist x (Ω : Set R2)ᶜ},
    isOpen_lt continuous_const (Metric.continuous_infDist_pt _)⟩

lemma exhaustK_subset_open {Ω : Opens R2} (_hbd : Bornology.IsBounded (Ω : Set R2)) (n : ℕ) :
    exhaustK Ω n ⊆ (Ω : Set R2) := by
  intro x hx
  have hpos : 0 < Metric.infDist x (Ω : Set R2)ᶜ :=
    lt_of_lt_of_le (by positivity) hx
  by_contra hxn
  rw [Metric.infDist_zero_of_mem hxn] at hpos
  exact lt_irrefl 0 hpos

lemma exhaustU_subset_open {Ω : Opens R2} (_hbd : Bornology.IsBounded (Ω : Set R2)) (n : ℕ) :
    (exhaustU Ω n : Set R2) ⊆ (Ω : Set R2) := by
  intro x hx
  have hpos : 0 < Metric.infDist x (Ω : Set R2)ᶜ :=
    lt_trans (by positivity) hx
  by_contra hxn
  rw [Metric.infDist_zero_of_mem hxn] at hpos
  exact lt_irrefl 0 hpos

lemma isCompact_exhaustK {Ω : Opens R2} (hbd : Bornology.IsBounded (Ω : Set R2)) (n : ℕ) :
    IsCompact (exhaustK Ω n) := by
  have hcl : IsClosed (exhaustK Ω n) :=
    isClosed_le continuous_const (Metric.continuous_infDist_pt _)
  exact IsCompact.of_isClosed_subset hbd.isCompact_closure hcl
    ((exhaustK_subset_open hbd n).trans subset_closure)

lemma exhaustK_subset_exhaustU (Ω : Opens R2) (n : ℕ) :
    exhaustK Ω n ⊆ (exhaustU Ω n : Set R2) := by
  intro x hx
  have hlt : (1 : ℝ) / ((n : ℝ) + 2) < (1 : ℝ) / ((n : ℝ) + 1) :=
    div_lt_div_of_pos_left one_pos (by positivity) (by linarith)
  exact lt_of_lt_of_le hlt hx

lemma exhaustU_subset_exhaustK (Ω : Opens R2) (n : ℕ) :
    (exhaustU Ω n : Set R2) ⊆ exhaustK Ω (n + 1) := by
  intro x hx
  change (1 : ℝ) / ((↑(n + 1) : ℝ) + 1) ≤ Metric.infDist x (Ω : Set R2)ᶜ
  have heq : (↑(n + 1) : ℝ) + 1 = (n : ℝ) + 2 := by push_cast; ring
  rw [heq]
  exact le_of_lt hx

lemma exhaustK_mono (Ω : Opens R2) {m n : ℕ} (h : m ≤ n) :
    exhaustK Ω m ⊆ exhaustK Ω n := by
  intro x hx
  have hle : (1 : ℝ) / ((n : ℝ) + 1) ≤ (1 : ℝ) / ((m : ℝ) + 1) :=
    div_le_div_of_nonneg_left zero_le_one (by positivity)
      (by exact_mod_cast Nat.add_le_add_right h 1)
  exact hle.trans hx

lemma exhaustU_mono (Ω : Opens R2) {m n : ℕ} (h : m ≤ n) :
    exhaustU Ω m ≤ exhaustU Ω n := by
  intro x hx
  have hle : (1 : ℝ) / ((n : ℝ) + 2) ≤ (1 : ℝ) / ((m : ℝ) + 2) :=
    div_le_div_of_nonneg_left zero_le_one (by positivity)
      (by exact_mod_cast Nat.add_le_add_right h 2)
  exact lt_of_le_of_lt hle hx

lemma exists_exhaustU_superset_of_isCompact {Ω : Opens R2}
    (hbd : Bornology.IsBounded (Ω : Set R2)) {C : Set R2} (hC : IsCompact C)
    (hCΩ : C ⊆ (Ω : Set R2)) : ∃ N : ℕ, C ⊆ (exhaustU Ω N : Set R2) := by
  by_cases hne : C.Nonempty
  · have hcomp_ne := compl_nonempty_of_isBounded hbd
    have hcont : ContinuousOn (fun x : R2 ↦ Metric.infDist x (Ω : Set R2)ᶜ) C :=
      (Metric.continuous_infDist_pt _).continuousOn
    obtain ⟨x₀, hx₀C, hx₀min⟩ := hC.exists_isMinOn hne hcont
    have hpos : 0 < Metric.infDist x₀ (Ω : Set R2)ᶜ :=
      (Ω.isOpen.isClosed_compl.notMem_iff_infDist_pos hcomp_ne).mp
        (Set.notMem_compl_iff.mpr (hCΩ hx₀C))
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt hpos
    refine ⟨N, fun x hx ↦ ?_⟩
    have hlt : (1 : ℝ) / ((N : ℝ) + 2) < (1 : ℝ) / ((N : ℝ) + 1) :=
      div_lt_div_of_pos_left one_pos (by positivity) (by linarith)
    exact lt_of_lt_of_le (hlt.trans hN) (hx₀min hx)
  · rw [Set.not_nonempty_iff_eq_empty] at hne
    exact ⟨0, by simp [hne]⟩

/-- Telescoping smooth partition of unity `{φ_i}` with exhaustion `{exhaustU Ω n}` and cutoffs
`{χ_n}` on any bounded open set `Ω ⊂ ℝ²`. -/
theorem exists_telescoping_pou {Ω : Opens R2} (hbd : Bornology.IsBounded (Ω : Set R2)) :
    ∃ (χ φ : ℕ → 𝓓(Ω, ℝ)),
      (∀ n x, χ n x ∈ Icc (0 : ℝ) 1) ∧
      (∀ n x, x ∈ exhaustK Ω n → χ n x = 1) ∧
      (∀ n, tsupport (χ n : R2 → ℝ) ⊆ (exhaustU Ω n : Set R2)) ∧
      (∀ i x, 0 ≤ φ i x ∧ φ i x ≤ 1) ∧
      (∀ i, tsupport (φ i : R2 → ℝ) ⊆ (exhaustU Ω (i + 1) : Set R2)) ∧
      (∀ N x, x ∈ (exhaustU Ω N : Set R2) →
        (∀ i ≥ N + 2, φ i x = 0) ∧
        ∑ i ∈ Finset.range (N + 2), φ i x = 1) ∧
      (∀ i x, x ∈ (exhaustU Ω (i + 1) : Set R2) → χ (i + 2) x = 1) := by
  have hχ_ex : ∀ n : ℕ, ∃ c : 𝓓(exhaustU Ω n, ℝ),
      (∀ᶠ x in 𝓝ˢ (exhaustK Ω n), c x = 1) ∧ ∀ x, c x ∈ Icc (0 : ℝ) 1 := fun n ↦
    TestFunction.exists_eventually_eq_one (n := (⊤ : ℕ∞)) (isCompact_exhaustK hbd n)
      (exhaustK_subset_exhaustU Ω n)
  choose c hc_one hc_Icc using hχ_ex
  let χ : ℕ → 𝓓(Ω, ℝ) := fun n ↦
    (TestFunction.monoCLM ℝ (c n) : 𝓓(Ω, ℝ))
  have hχ_coe : ∀ n x, χ n x = c n x := fun n x ↦ by
    have hle : exhaustU Ω n ≤ Ω := exhaustU_subset_open hbd n
    have := TestFunction.monoCLM_apply (𝕜 := ℝ) (Ω₁ := exhaustU Ω n) (Ω₂ := Ω)
      (n₁ := (⊤ : ℕ∞)) (n₂ := (⊤ : ℕ∞)) (c n)
    have heq : (χ n : R2 → ℝ) = (c n : R2 → ℝ) := by
      simp [χ, hle]
    exact congrFun heq x
  have hχ_Icc : ∀ n x, χ n x ∈ Icc (0 : ℝ) 1 := fun n x ↦ by rw [hχ_coe]; exact hc_Icc n x
  have hχ_one : ∀ n x, x ∈ exhaustK Ω n → χ n x = 1 := fun n x hx ↦ by
    rw [hχ_coe]
    exact mem_of_mem_nhds (mem_nhdsSet_iff_forall.mp (hc_one n) x hx)
  have hχ_ts : ∀ n, tsupport (χ n : R2 → ℝ) ⊆ (exhaustU Ω n : Set R2) := fun n ↦ by
    have heq : (χ n : R2 → ℝ) = (c n : R2 → ℝ) := funext (hχ_coe n)
    rw [heq]; exact (c n).tsupport_subset
  let φ : ℕ → 𝓓(Ω, ℝ) := fun i ↦ match i with
    | 0 => χ 0
    | k + 1 => χ (k + 1) - χ k
  have hφ_nonneg_le_one : ∀ i x, 0 ≤ φ i x ∧ φ i x ≤ 1 := by
    intro i x
    cases i with
    | zero => exact hχ_Icc 0 x
    | succ k =>
      change 0 ≤ χ (k + 1) x - χ k x ∧ χ (k + 1) x - χ k x ≤ 1
      have h0 := hχ_Icc k x
      have h1 := hχ_Icc (k + 1) x
      by_cases hu : x ∈ (exhaustU Ω k : Set R2)
      · rw [hχ_one (k + 1) x (exhaustU_subset_exhaustK Ω k hu)]
        constructor <;> linarith [h0.1, h0.2]
      · have hzero : χ k x = 0 := image_eq_zero_of_notMem_tsupport fun ht ↦ hu (hχ_ts k ht)
        rw [hzero, sub_zero]
        exact h1
  have hφ_ts : ∀ i, tsupport (φ i : R2 → ℝ) ⊆ (exhaustU Ω (i + 1) : Set R2) := by
    intro i
    cases i with
    | zero => exact (hχ_ts 0).trans (exhaustU_mono Ω (Nat.le_succ 0))
    | succ k =>
      have hsub : tsupport (fun x ↦ χ (k + 1) x - χ k x) ⊆
          tsupport (χ (k + 1) : R2 → ℝ) ∪ tsupport (χ k : R2 → ℝ) := by
        simpa [sub_eq_add_neg, tsupport_neg] using
          tsupport_add (χ (k + 1) : R2 → ℝ) (-(χ k : R2 → ℝ))
      intro x hx
      rcases hsub hx with h1 | h0
      · exact exhaustU_mono Ω (Nat.le_succ (k + 1)) (hχ_ts (k + 1) h1)
      · exact exhaustU_mono Ω (by omega) (hχ_ts k h0)
  have hsum_range : ∀ m x, ∑ i ∈ Finset.range (m + 1), φ i x = χ m x := by
    intro m x
    induction m with
    | zero => simp [φ]
    | succ k ih =>
      rw [Finset.sum_range_succ, ih]
      change χ k x + (χ (k + 1) x - χ k x) = χ (k + 1) x
      ring
  have hloc : ∀ N x, x ∈ (exhaustU Ω N : Set R2) →
      (∀ i ≥ N + 2, φ i x = 0) ∧ ∑ i ∈ Finset.range (N + 2), φ i x = 1 := by
    intro N x hx
    have hxK : x ∈ exhaustK Ω (N + 1) := exhaustU_subset_exhaustK Ω N hx
    constructor
    · intro i hi
      obtain ⟨k, rfl⟩ : ∃ k, i = k + 1 := ⟨i - 1, by omega⟩
      have hk : N + 1 ≤ k := by omega
      change χ (k + 1) x - χ k x = 0
      rw [hχ_one (k + 1) x (exhaustK_mono Ω (by omega) hxK),
        hχ_one k x (exhaustK_mono Ω hk hxK), sub_self]
    · rw [hsum_range (N + 1) x, hχ_one (N + 1) x hxK]
  have hη : ∀ i x, x ∈ (exhaustU Ω (i + 1) : Set R2) → χ (i + 2) x = 1 := fun i x hx ↦
    hχ_one (i + 2) x (exhaustU_subset_exhaustK Ω (i + 1) hx)
  exact ⟨χ, φ, hχ_Icc, hχ_one, hχ_ts, hφ_nonneg_le_one, hφ_ts, hloc, hη⟩

/-! ### 2. Test-Function Multiplier Helper & Standard Radial Bump -/

/-- Every test function `φ : 𝓓(Ω, ℝ)` admits a uniform bound `M ≥ 0` on `|φ|` and `‖∇φ‖`. -/
theorem exists_testFunction_bound {Ω : Opens R2} (φ : 𝓓(Ω, ℝ)) :
    ∃ M : ℝ, 0 ≤ M ∧ (∀ x : R2, |φ x| ≤ M) ∧ (∀ x : R2, ‖∇ (φ : R2 → ℝ) x‖ ≤ M) := by
  have h1 : ∃ M₁ : ℝ, ∀ x : R2, |φ x| ≤ M₁ := by
    obtain ⟨M₁, hM₁⟩ := φ.continuous.bounded_above_of_compact_support φ.hasCompactSupport
    exact ⟨M₁, fun x ↦ by simpa [Real.norm_eq_abs] using hM₁ x⟩
  have hgrad_cont : Continuous (fun x : R2 ↦ ∇ (φ : R2 → ℝ) x) :=
    (InnerProductSpace.toDual ℝ R2).symm.continuous.comp (φ.contDiff.continuous_fderiv (by simp))
  have hgrad_cpt : HasCompactSupport (fun x : R2 ↦ ∇ (φ : R2 → ℝ) x) := by
    refine HasCompactSupport.intro φ.hasCompactSupport fun x hx ↦ ?_
    have hev : (φ : R2 → ℝ) =ᶠ[𝓝 x] 0 := by
      have hopen : IsOpen (tsupport (φ : R2 → ℝ))ᶜ := (isClosed_tsupport _).isOpen_compl
      filter_upwards [hopen.mem_nhds hx] with y hy
      exact image_eq_zero_of_notMem_tsupport hy
    simp [gradient, hev.fderiv_eq]
  obtain ⟨M₁, hM₁⟩ := h1
  obtain ⟨M₂, hM₂⟩ := hgrad_cont.bounded_above_of_compact_support hgrad_cpt
  refine ⟨max 0 (max M₁ M₂), le_max_left _ _, fun x ↦ ?_, fun x ↦ ?_⟩
  · exact (hM₁ x).trans ((le_max_left _ _).trans (le_max_right _ _))
  · exact (hM₂ x).trans ((le_max_right _ _).trans (le_max_right _ _))

/-- Canonical multiplication `φ u ∈ W^{1,1}(Ω)` for `φ : 𝓓(Ω, ℝ)` and `u ∈ W^{1,1}(Ω)`. -/
def testFunctionSMul {Ω : Opens R2} (φ : 𝓓(Ω, ℝ)) (u : W1p volume Ω 1) : W1p volume Ω 1 :=
  let h := exists_testFunction_bound φ
  W1p.contDiffSMul (φ : R2 → ℝ) φ.contDiff h.choose_spec.1
    (fun x _ ↦ h.choose_spec.2.1 x) (fun x _ ↦ h.choose_spec.2.2 x) u

theorem value_testFunctionSMul_ae {Ω : Opens R2} (φ : 𝓓(Ω, ℝ)) (u : W1p volume Ω 1) :
    ∀ᵐ x ∂volume.restrict (Ω : Set R2),
      W1p.value (testFunctionSMul φ u) x = φ x * W1p.value u x := by
  have := W1p.value_contDiffSMul_ae (mu := volume) (Omega := Ω) (p := 1)
    φ.contDiff (exists_testFunction_bound φ).choose_spec.1
    (fun x _ ↦ (exists_testFunction_bound φ).choose_spec.2.1 x)
    (fun x _ ↦ (exists_testFunction_bound φ).choose_spec.2.2 x) u
  simpa [testFunctionSMul, smul_eq_mul] using this

theorem gradient_testFunctionSMul_ae {Ω : Opens R2} (φ : 𝓓(Ω, ℝ)) (u : W1p volume Ω 1) :
    ∀ᵐ x ∂volume.restrict (Ω : Set R2),
      W1p.gradient (testFunctionSMul φ u) x =
        φ x • W1p.gradient u x + W1p.value u x • ∇ (φ : R2 → ℝ) x :=
  W1p.gradient_contDiffSMul_ae (mu := volume) (Omega := Ω) (p := 1)
    φ.contDiff (exists_testFunction_bound φ).choose_spec.1
    (fun x _ ↦ (exists_testFunction_bound φ).choose_spec.2.1 x)
    (fun x _ ↦ (exists_testFunction_bound φ).choose_spec.2.2 x) u

theorem testFunctionSMul_mem_w1p0 {Ω : Opens R2} (φ : 𝓓(Ω, ℝ)) (u : W1p volume Ω 1) :
    testFunctionSMul φ u ∈ w1p0Submodule volume Ω 1 :=
  W1p.contDiffSMul_mem_w1p0Submodule_of_hasCompactSupport ENNReal.one_ne_top
    φ.contDiff (exists_testFunction_bound φ).choose_spec.1
    (fun x _ ↦ (exists_testFunction_bound φ).choose_spec.2.1 x)
    (fun x _ ↦ (exists_testFunction_bound φ).choose_spec.2.2 x)
    φ.hasCompactSupport φ.tsupport_subset u

theorem testFunctionSMul_sub {Ω : Opens R2} (φ : 𝓓(Ω, ℝ)) (u v : W1p volume Ω 1) :
    testFunctionSMul φ (u - v) = testFunctionSMul φ u - testFunctionSMul φ v := by
  refine W1p.ext_value (Lp.ext ?_)
  filter_upwards [value_testFunctionSMul_ae φ (u - v), W1p.value_sub_ae u v,
    W1p.value_sub_ae (testFunctionSMul φ u) (testFunctionSMul φ v),
    value_testFunctionSMul_ae φ u, value_testFunctionSMul_ae φ v] with x h1 h2 h3 h4 h5
  rw [h1, h2, h3]
  change φ x * (W1p.value u x - W1p.value v x) =
    W1p.value (testFunctionSMul φ u) x - W1p.value (testFunctionSMul φ v) x
  rw [h4, h5, mul_sub]

theorem norm_testFunctionSMul_le {Ω : Opens R2} (φ : 𝓓(Ω, ℝ)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u : W1p volume Ω 1, ‖testFunctionSMul φ u‖ ≤ C * ‖u‖ := by
  let h := exists_testFunction_bound φ
  refine ⟨2 * h.choose, mul_nonneg (by norm_num) h.choose_spec.1, fun u ↦ ?_⟩
  exact W1p.norm_contDiffSMul_le φ.contDiff h.choose_spec.1
    (fun x _ ↦ h.choose_spec.2.1 x) (fun x _ ↦ h.choose_spec.2.2 x) u

/-- Standard radial smooth bump of outer radius `δ` and inner radius `δ / 2` centered at `0`. -/
def stdBump (δ : ℝ) (hδ : 0 < δ) : ContDiffBump (0 : R2) where
  rIn := δ / 2
  rOut := δ
  rIn_pos := half_pos hδ
  rIn_lt_rOut := half_lt_self hδ

@[simp]
theorem rOut_stdBump (δ : ℝ) (hδ : 0 < δ) : (stdBump δ hδ).rOut = δ := by
  simp [stdBump]

/-- Uniform convergence of mollifications of a test function `φ : 𝓓(Ω, ℝ)`. -/
theorem exists_delta_sup_mollify_sub_le {Ω : Opens R2} (φ : 𝓓(Ω, ℝ)) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ (δ : ℝ) (hδ : 0 < δ), δ < δ₀ →
      ∀ x : R2, |((stdBump δ hδ).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume]
        (φ : R2 → ℝ)) x - φ x| ≤ ε := by
  have huc : UniformContinuous (φ : R2 → ℝ) :=
    φ.hasCompactSupport.uniformContinuous_of_continuous φ.continuous
  obtain ⟨δ₀, hδ₀, hmod⟩ := Metric.uniformContinuous_iff.mp huc ε hε
  refine ⟨δ₀, hδ₀, fun δ hδ hlt x ↦ ?_⟩
  have hdist := ContDiffBump.dist_normed_convolution_le (μ := volume)
    (φ := stdBump δ hδ) (g := (φ : R2 → ℝ)) (x₀ := x) (ε := ε)
    φ.continuous.aestronglyMeasurable fun y hy ↦ by
      have hd : dist y x < δ₀ := (Metric.mem_ball.mp hy).trans hlt
      exact le_of_lt (hmod hd)
  simpa [Real.dist_eq] using hdist

/-! ### 3. The Remainder Operator `ℛ_φ[q]` and Distributional/Classical Product Rule -/

/-- The first-order remainder operator
`ℛ_φ[q] = (2 φ_x q_y + 2 φ_y q_x + 2 φ_{xy} q, 2 φ_x q_x - 2 φ_y q_y + (φ_{xx} - φ_{yy}) q)`. -/
@[expose]
def td2Rem {Ω : Opens R2} (φ : 𝓓(Ω, ℝ)) (q : W1p volume Ω 1) (x : R2) : R2 :=
  mkR2
    (2 * partialDeriv 0 (φ : R2 → ℝ) x * W1p.gradient q x 1 +
      2 * partialDeriv 1 (φ : R2 → ℝ) x * W1p.gradient q x 0 +
      2 * partialDeriv2 0 1 (φ : R2 → ℝ) x * W1p.value q x)
    (2 * partialDeriv 0 (φ : R2 → ℝ) x * W1p.gradient q x 0 -
      2 * partialDeriv 1 (φ : R2 → ℝ) x * W1p.gradient q x 1 +
      (partialDeriv2 0 0 (φ : R2 → ℝ) x - partialDeriv2 1 1 (φ : R2 → ℝ) x) * W1p.value q x)

/-- Classical version of the remainder `ℛ_φ[f]` for a smooth scalar function `f`. -/
def td2RemClassical (φ f : R2 → ℝ) (x : R2) : R2 :=
  mkR2
    (2 * partialDeriv 0 φ x * partialDeriv 1 f x +
      2 * partialDeriv 1 φ x * partialDeriv 0 f x +
      2 * partialDeriv2 0 1 φ x * f x)
    (2 * partialDeriv 0 φ x * partialDeriv 0 f x -
      2 * partialDeriv 1 φ x * partialDeriv 1 f x +
      (partialDeriv2 0 0 φ x - partialDeriv2 1 1 φ x) * f x)

/-- Smoothness of `partialDeriv j g` for `g ∈ C^∞(ℝ²)`. -/
lemma contDiff_partialDeriv {g : R2 → ℝ} (hg : ContDiff ℝ (⊤ : ℕ∞) g) (j : Fin 2) :
    ContDiff ℝ (⊤ : ℕ∞) (partialDeriv j g) :=
  (hg.fderiv_right (by simp)).clm_apply contDiff_const

/-- Smoothness of `partialDeriv2 j k g` for `g ∈ C^∞(ℝ²)`. -/
lemma contDiff_partialDeriv2 {g : R2 → ℝ} (hg : ContDiff ℝ (⊤ : ℕ∞) g) (j k : Fin 2) :
    ContDiff ℝ (⊤ : ℕ∞) (partialDeriv2 j k g) :=
  contDiff_partialDeriv (contDiff_partialDeriv hg k) j

private lemma partialDeriv_mul {φ f : R2 → ℝ} {x : R2}
    (hφ : DifferentiableAt ℝ φ x) (hf : DifferentiableAt ℝ f x) (i : Fin 2) :
    partialDeriv i (fun y ↦ φ y * f y) x =
      partialDeriv i φ x * f x + φ x * partialDeriv i f x := by
  have hm := hφ.hasFDerivAt.mul hf.hasFDerivAt
  change fderiv ℝ (φ * f) x (EuclideanSpace.single i 1) = _
  rw [hm.fderiv]
  simp only [add_apply, smul_apply, smul_eq_mul, partialDeriv]
  ring

private lemma partialDeriv2_mul {φ f : R2 → ℝ} {x : R2}
    (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (hf : ContDiff ℝ (⊤ : ℕ∞) f) (i j : Fin 2) :
    partialDeriv2 i j (fun y ↦ φ y * f y) x =
      partialDeriv2 i j φ x * f x +
      partialDeriv j φ x * partialDeriv i f x +
      partialDeriv i φ x * partialDeriv j f x +
      φ x * partialDeriv2 i j f x := by
  have hfun : partialDeriv j (fun y ↦ φ y * f y) =
      partialDeriv j φ * f + φ * partialDeriv j f := funext fun y ↦
    partialDeriv_mul (hφ.differentiable (by simp) y) (hf.differentiable (by simp) y) j
  have h1 := ((contDiff_partialDeriv hφ j).differentiable (by simp) x).hasFDerivAt.mul
    (hf.differentiable (by simp) x).hasFDerivAt
  have h2 := (hφ.differentiable (by simp) x).hasFDerivAt.mul
    ((contDiff_partialDeriv hf j).differentiable (by simp) x).hasFDerivAt
  change fderiv ℝ (partialDeriv j (fun y ↦ φ y * f y)) x (EuclideanSpace.single i 1) = _
  rw [hfun, (h1.add h2).fderiv]
  simp only [add_apply, smul_apply, smul_eq_mul, partialDeriv, partialDeriv2]
  ring

/-- Exact classical Leibniz rule: `TD²(φ f) = φ TD² f + ℛ_φ[f]`. -/
theorem td2Classical_mul {φ f : R2 → ℝ} (hφ : ContDiff ℝ (⊤ : ℕ∞) φ)
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) (x : R2) :
    td2Classical (fun y ↦ φ y * f y) x =
      φ x • td2Classical f x + td2RemClassical φ f x := by
  ext i
  fin_cases i
  · simp only [Fin.zero_eta, td2Classical, td2RemClassical, PiLp.add_apply, PiLp.smul_apply,
      smul_eq_mul, mkR2_apply_zero]
    rw [partialDeriv2_mul hφ hf 0 1]; ring
  · simp only [Fin.mk_one, td2Classical, td2RemClassical, PiLp.add_apply, PiLp.smul_apply,
      smul_eq_mul, mkR2_apply_one]
    rw [partialDeriv2_mul hφ hf 0 0, partialDeriv2_mul hφ hf 1 1]; ring

theorem td2Rem_sub_ae {Ω : Opens R2} (φ : 𝓓(Ω, ℝ)) (u v : W1p volume Ω 1) :
    ∀ᵐ x ∂volume.restrict (Ω : Set R2),
      td2Rem φ (u - v) x = td2Rem φ u x - td2Rem φ v x := by
  have hg_sub : ⇑(W1p.gradient (u - v)) =ᵐ[volume.restrict (Ω : Set R2)]
      ⇑(W1p.gradient u) - ⇑(W1p.gradient v) := by
    simpa only [← W1p.gradientL_apply, map_sub] using Lp.coeFn_sub (W1p.gradient u) (W1p.gradient v)
  filter_upwards [W1p.value_sub_ae u v, hg_sub] with x hv hg
  have hvx : W1p.value (u - v) x = W1p.value u x - W1p.value v x := hv
  have hgx : W1p.gradient (u - v) x = W1p.gradient u x - W1p.gradient v x := hg
  ext i
  fin_cases i
  · simp only [Fin.zero_eta, td2Rem, PiLp.sub_apply, mkR2_apply_zero, hvx, hgx]; ring
  · simp only [Fin.mk_one, td2Rem, PiLp.sub_apply, mkR2_apply_one, hvx, hgx]; ring

theorem td2Rem_eq_classical_ae {Ω : Opens R2} (φ : 𝓓(Ω, ℝ)) (f : 𝓓((⊤ : Opens R2), ℝ)) :
    ∀ᵐ x ∂volume.restrict (Ω : Set R2),
      td2Rem φ (W1p.restrictL le_top (W1p.ofTestFunctionₗ volume ⊤ 1 f)) x =
        td2RemClassical (φ : R2 → ℝ) (f : R2 → ℝ) x := by
  have hv := W1p.value_restrictL_ae (mu := volume) (p := 1) (le_top : Ω ≤ ⊤)
    (W1p.ofTestFunctionₗ volume ⊤ 1 f)
  have hg : W1p.gradient (W1p.restrictL (U := Ω) (Omega := ⊤) le_top
      (W1p.ofTestFunctionₗ volume ⊤ 1 f))
      =ᵐ[volume.restrict (Ω : Set R2)]
      W1p.gradient (W1p.ofTestFunctionₗ volume ⊤ 1 f) := by
    have hle : volume.restrict (Ω : Set R2) ≤
        (1 : ℝ≥0∞) • volume.restrict ((⊤ : Opens R2) : Set R2) := by
      simpa only [one_smul, Opens.coe_top] using
        Measure.restrict_mono_set volume (Set.subset_univ (Ω : Set R2))
    rw [W1p.gradient_restrictL (U := Ω) (Omega := ⊤) le_top]
    exact Lp.coeFn_LpToLpOfMeasureLeSMul (c := 1) (by decide : (1 : ℝ≥0∞) ≠ (∞ : ℝ≥0∞)) hle _
  have hfv : W1p.value (W1p.ofTestFunctionₗ volume ⊤ 1 f) =ᵐ[volume.restrict (Ω : Set R2)]
      (f : R2 → ℝ) := by
    rw [W1p.value_ofTestFunctionₗ]
    exact ae_restrict_of_ae_restrict_of_subset (Set.subset_univ _)
      (testFunctionLp_apply_ae (mu := volume) 1 f)
  have hfg : W1p.gradient (W1p.ofTestFunctionₗ volume ⊤ 1 f) =ᵐ[volume.restrict (Ω : Set R2)]
      fun x ↦ ∇ (f : R2 → ℝ) x := by
    rw [W1p.gradient_ofTestFunctionₗ]
    exact ae_restrict_of_ae_restrict_of_subset (Set.subset_univ _)
      (gradientTestFunctionLp_apply_ae (mu := volume) 1 f)
  filter_upwards [hv, hg, hfv, hfg] with x h1 h2 h3 h4
  have hg_eq : ∀ j : Fin 2, ∇ (f : R2 → ℝ) x j = partialDeriv j (f : R2 → ℝ) x := fun j ↦ by
    have h := EuclideanSpace.inner_single_right (𝕜 := ℝ) j (1 : ℝ) (∇ (f : R2 → ℝ) x)
    simp only [starRingEnd_apply, star_trivial, one_mul, gradient,
      InnerProductSpace.toDual_symm_apply] at h
    exact h.symm.trans (by simp [partialDeriv])
  ext i
  fin_cases i
  · simp [td2Rem, td2RemClassical, h1, h2, h3, h4, hg_eq]
  · simp [td2Rem, td2RemClassical, h1, h2, h3, h4, hg_eq]

private lemma partialDeriv_sum_eq_zero_of_eq_one {Ω : Opens R2} {s : Finset ℕ}
    {φ : ℕ → 𝓓(Ω, ℝ)} {V : Set R2} (hV : IsOpen V)
    (hsum : ∀ y ∈ V, ∑ i ∈ s, φ i y = 1) {x : R2} (hx : x ∈ V) (j : Fin 2) :
    ∑ i ∈ s, partialDeriv j (φ i : R2 → ℝ) x = 0 := by
  have h1 : HasFDerivAt (fun y ↦ ∑ i ∈ s, (φ i : R2 → ℝ) y)
      (∑ i ∈ s, fderiv ℝ (φ i : R2 → ℝ) x) x :=
    HasFDerivAt.fun_sum fun i _ ↦ (φ i).contDiff.differentiable (by simp) x |>.hasFDerivAt
  have hev : (fun y ↦ ∑ i ∈ s, (φ i : R2 → ℝ) y) =ᶠ[𝓝 x] fun _ ↦ (1 : ℝ) :=
    Filter.eventually_of_mem (hV.mem_nhds hx) hsum
  have h0 : fderiv ℝ (fun y ↦ ∑ i ∈ s, (φ i : R2 → ℝ) y) x = 0 := by
    rw [hev.fderiv_eq, fderiv_const_apply]
  have := congrArg (fun L : R2 →L[ℝ] ℝ ↦ L (EuclideanSpace.single j 1)) (h1.fderiv.symm.trans h0)
  simpa [partialDeriv, sum_apply] using this

private lemma partialDeriv2_sum_eq_zero_of_eq_one {Ω : Opens R2} {s : Finset ℕ}
    {φ : ℕ → 𝓓(Ω, ℝ)} {V : Set R2} (hV : IsOpen V)
    (hsum : ∀ y ∈ V, ∑ i ∈ s, φ i y = 1) {x : R2} (hx : x ∈ V) (j k : Fin 2) :
    ∑ i ∈ s, partialDeriv2 j k (φ i : R2 → ℝ) x = 0 := by
  have hpd_diff : ∀ i : ℕ, DifferentiableAt ℝ (partialDeriv k (φ i : R2 → ℝ)) x := fun i ↦
    (contDiff_partialDeriv (φ i).contDiff k).differentiable (by simp) x
  have h1 : HasFDerivAt (fun y ↦ ∑ i ∈ s, partialDeriv k (φ i : R2 → ℝ) y)
      (∑ i ∈ s, fderiv ℝ (partialDeriv k (φ i : R2 → ℝ)) x) x :=
    HasFDerivAt.fun_sum fun i _ ↦ (hpd_diff i).hasFDerivAt
  have hev : (fun y ↦ ∑ i ∈ s, partialDeriv k (φ i : R2 → ℝ) y) =ᶠ[𝓝 x] fun _ ↦ (0 : ℝ) :=
    Filter.eventually_of_mem (hV.mem_nhds hx) fun y hy ↦
      partialDeriv_sum_eq_zero_of_eq_one hV hsum hy k
  have h0 : fderiv ℝ (fun y ↦ ∑ i ∈ s, partialDeriv k (φ i : R2 → ℝ) y) x = 0 := by
    rw [hev.fderiv_eq, fderiv_const_apply]
  have := congrArg (fun L : R2 →L[ℝ] ℝ ↦ L (EuclideanSpace.single j 1)) (h1.fderiv.symm.trans h0)
  simpa [partialDeriv2, sum_apply] using this

/-- If `∑_{i ∈ s} φ_i = 1` on an open set `V`, then `∑_{i ∈ s} ℛ_{φ_i}[q] = 0` pointwise on `V`. -/
theorem sum_td2Rem_eq_zero_of_eq_one {Ω : Opens R2} {s : Finset ℕ}
    {φ : ℕ → 𝓓(Ω, ℝ)} {V : Set R2} (hV : IsOpen V)
    (hsum : ∀ y ∈ V, ∑ i ∈ s, φ i y = 1) (q : W1p volume Ω 1) {x : R2} (hx : x ∈ V) :
    ∑ i ∈ s, td2Rem (φ i) q x = 0 := by
  have hd0 := partialDeriv_sum_eq_zero_of_eq_one hV hsum hx 0
  have hd1 := partialDeriv_sum_eq_zero_of_eq_one hV hsum hx 1
  have hd01 := partialDeriv2_sum_eq_zero_of_eq_one hV hsum hx 0 1
  have hd00 := partialDeriv2_sum_eq_zero_of_eq_one hV hsum hx 0 0
  have hd11 := partialDeriv2_sum_eq_zero_of_eq_one hV hsum hx 1 1
  ext j
  have hcoord : (∑ i ∈ s, td2Rem (φ i) q x) j = ∑ i ∈ s, (td2Rem (φ i) q x) j := by
    simp
  rw [hcoord]
  fin_cases j
  · simp only [Fin.zero_eta, td2Rem, mkR2_apply_zero, PiLp.zero_apply,
      Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum]
    rw [hd0, hd1, hd01]; simp
  · simp only [Fin.mk_one, td2Rem, mkR2_apply_one, PiLp.zero_apply,
      Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.mul_sum]
    rw [hd0, hd1, hd00, hd11]; simp

lemma partialDeriv_bounded_test {Ω : Opens R2} (φ : 𝓓(Ω, ℝ)) (j : Fin 2) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ x : R2, |partialDeriv j (φ : R2 → ℝ) x| ≤ M := by
  have hcont : Continuous (partialDeriv j (φ : R2 → ℝ)) :=
    (contDiff_partialDeriv φ.contDiff j).continuous
  have hcpt : HasCompactSupport (partialDeriv j (φ : R2 → ℝ)) :=
    HasCompactSupport.intro φ.hasCompactSupport fun x hx ↦ by
      have hev : (φ : R2 → ℝ) =ᶠ[𝓝 x] 0 :=
        Filter.eventually_of_mem ((isClosed_tsupport _).isOpen_compl.mem_nhds hx)
          fun y hy ↦ image_eq_zero_of_notMem_tsupport hy
      simp [partialDeriv, hev.fderiv_eq]
  obtain ⟨M, hM⟩ := hcont.bounded_above_of_compact_support hcpt
  refine ⟨max M 0, le_max_right _ _, fun x ↦ ?_⟩
  have hx : |partialDeriv j (φ : R2 → ℝ) x| ≤ M := by simpa [Real.norm_eq_abs] using hM x
  exact hx.trans (le_max_left _ _)

lemma partialDeriv2_bounded_test {Ω : Opens R2} (φ : 𝓓(Ω, ℝ)) (j k : Fin 2) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ x : R2, |partialDeriv2 j k (φ : R2 → ℝ) x| ≤ M := by
  have hcont : Continuous (partialDeriv2 j k (φ : R2 → ℝ)) :=
    (contDiff_partialDeriv2 φ.contDiff j k).continuous
  have hcpt : HasCompactSupport (partialDeriv2 j k (φ : R2 → ℝ)) :=
    HasCompactSupport.intro φ.hasCompactSupport fun x hx ↦ by
      have hev : partialDeriv k (φ : R2 → ℝ) =ᶠ[𝓝 x] 0 := by
        filter_upwards [(isClosed_tsupport _).isOpen_compl.mem_nhds hx] with y hy
        have h0 : (φ : R2 → ℝ) =ᶠ[𝓝 y] 0 :=
          Filter.eventually_of_mem ((isClosed_tsupport _).isOpen_compl.mem_nhds hy)
            fun z hz ↦ image_eq_zero_of_notMem_tsupport hz
        simp [partialDeriv, h0.fderiv_eq]
      simp [partialDeriv2, hev.fderiv_eq]
  obtain ⟨M, hM⟩ := hcont.bounded_above_of_compact_support hcpt
  refine ⟨max M 0, le_max_right _ _, fun x ↦ ?_⟩
  have hx : |partialDeriv2 j k (φ : R2 → ℝ) x| ≤ M := by simpa [Real.norm_eq_abs] using hM x
  exact hx.trans (le_max_left _ _)

private lemma norm_td2Rem_le_aux {Ω : Opens R2} {φ : 𝓓(Ω, ℝ)} {q : W1p volume Ω 1}
    {M0 M1 M01 M00 M11 : ℝ}
    (hb0 : ∀ x, |partialDeriv 0 (φ : R2 → ℝ) x| ≤ M0)
    (hb1 : ∀ x, |partialDeriv 1 (φ : R2 → ℝ) x| ≤ M1)
    (hb01 : ∀ x, |partialDeriv2 0 1 (φ : R2 → ℝ) x| ≤ M01)
    (hb00 : ∀ x, |partialDeriv2 0 0 (φ : R2 → ℝ) x| ≤ M00)
    (hb11 : ∀ x, |partialDeriv2 1 1 (φ : R2 → ℝ) x| ≤ M11)
    (hM0 : 0 ≤ M0) (hM1 : 0 ≤ M1) (hM01 : 0 ≤ M01) (hM00 : 0 ≤ M00) (hM11 : 0 ≤ M11)
    (x : R2) :
    ‖td2Rem φ q x‖ ≤
      (4 * (M0 + M1) + 2 * M01 + M00 + M11) * (|W1p.value q x| + ‖W1p.gradient q x‖) := by
  have hg0 : |W1p.gradient q x 0| ≤ ‖W1p.gradient q x‖ := by
    simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (W1p.gradient q x) 0
  have hg1 : |W1p.gradient q x 1| ≤ ‖W1p.gradient q x‖ := by
    simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (W1p.gradient q x) 1
  have h0_le : |td2Rem φ q x 0| ≤
      2 * M0 * ‖W1p.gradient q x‖ + 2 * M1 * ‖W1p.gradient q x‖ +
      2 * M01 * |W1p.value q x| := by
    simp only [td2Rem, mkR2_apply_zero]
    have htri := (abs_add_le
      (2 * partialDeriv 0 (φ : R2 → ℝ) x * W1p.gradient q x 1 +
        2 * partialDeriv 1 (φ : R2 → ℝ) x * W1p.gradient q x 0)
      (2 * partialDeriv2 0 1 (φ : R2 → ℝ) x * W1p.value q x)).trans
      (add_le_add (abs_add_le _ _) le_rfl)
    refine htri.trans ?_
    simp only [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    exact add_le_add
      (add_le_add
        (mul_le_mul (mul_le_mul_of_nonneg_left (hb0 x) (by norm_num)) hg1
          (abs_nonneg _) (by positivity))
        (mul_le_mul (mul_le_mul_of_nonneg_left (hb1 x) (by norm_num)) hg0
          (abs_nonneg _) (by positivity)))
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hb01 x) (by norm_num))
        (abs_nonneg _))
  have h1_le : |td2Rem φ q x 1| ≤
      2 * M0 * ‖W1p.gradient q x‖ + 2 * M1 * ‖W1p.gradient q x‖ +
      (M00 + M11) * |W1p.value q x| := by
    simp only [td2Rem, mkR2_apply_one]
    have htri := (abs_add_le
      (2 * partialDeriv 0 (φ : R2 → ℝ) x * W1p.gradient q x 0 -
        2 * partialDeriv 1 (φ : R2 → ℝ) x * W1p.gradient q x 1)
      ((partialDeriv2 0 0 (φ : R2 → ℝ) x - partialDeriv2 1 1 (φ : R2 → ℝ) x) *
        W1p.value q x)).trans
      (add_le_add (abs_sub _ _) le_rfl)
    refine htri.trans ?_
    simp only [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    exact add_le_add
      (add_le_add
        (mul_le_mul (mul_le_mul_of_nonneg_left (hb0 x) (by norm_num)) hg0
          (abs_nonneg _) (by positivity))
        (mul_le_mul (mul_le_mul_of_nonneg_left (hb1 x) (by norm_num)) hg1
          (abs_nonneg _) (by positivity)))
      (mul_le_mul_of_nonneg_right ((abs_sub _ _).trans (add_le_add (hb00 x) (hb11 x)))
        (abs_nonneg _))
  have hsq : ‖td2Rem φ q x‖ ^ 2 ≤ (|td2Rem φ q x 0| + |td2Rem φ q x 1|) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp only [Real.norm_eq_abs, sq_abs]
    have hcross : 0 ≤ 2 * |td2Rem φ q x 0| * |td2Rem φ q x 1| := by positivity
    have h0sq : |td2Rem φ q x 0| ^ 2 = td2Rem φ q x 0 ^ 2 := sq_abs _
    have h1sq : |td2Rem φ q x 1| ^ 2 = td2Rem φ q x 1 ^ 2 := sq_abs _
    linarith only [hcross, h0sq, h1sq, show (|td2Rem φ q x 0| + |td2Rem φ q x 1|) ^ 2 =
      |td2Rem φ q x 0| ^ 2 + |td2Rem φ q x 1| ^ 2 + 2 * |td2Rem φ q x 0| * |td2Rem φ q x 1|
      by ring]
  have hsum : ‖td2Rem φ q x‖ ≤ |td2Rem φ q x 0| + |td2Rem φ q x 1| :=
    le_of_sq_le_sq hsq (add_nonneg (abs_nonneg _) (abs_nonneg _))
  have h1 := abs_nonneg (W1p.value q x)
  have h2 := norm_nonneg (W1p.gradient q x)
  nlinarith only [hsum, h0_le, h1_le, h1, h2, hM0, hM1, hM01, hM00, hM11]

/-- `L¹` continuity bound for the remainder operator: `∫_Ω ‖ℛ_φ[q]‖ ≤ C_φ ‖q‖_{W^{1,1}(Ω)}`. -/
theorem exists_td2Rem_bound {Ω : Opens R2} (φ : 𝓓(Ω, ℝ)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ q : W1p volume Ω 1,
      IntegrableOn (td2Rem φ q) (Ω : Set R2) volume ∧
      ∫ x in (Ω : Set R2), ‖td2Rem φ q x‖ ≤ C * ‖q‖ := by
  obtain ⟨M0, hM0, hb0⟩ := partialDeriv_bounded_test φ 0
  obtain ⟨M1, hM1, hb1⟩ := partialDeriv_bounded_test φ 1
  obtain ⟨M01, hM01, hb01⟩ := partialDeriv2_bounded_test φ 0 1
  obtain ⟨M00, hM00, hb00⟩ := partialDeriv2_bounded_test φ 0 0
  obtain ⟨M11, hM11, hb11⟩ := partialDeriv2_bounded_test φ 1 1
  let B : ℝ := 4 * (M0 + M1) + 2 * M01 + M00 + M11
  have hB_nn : 0 ≤ B := by positivity
  refine ⟨2 * B, by positivity, fun q ↦ ?_⟩
  have hval_int : Integrable (W1p.value q) (volume.restrict (Ω : Set R2)) :=
    memLp_one_iff_integrable.mp (Lp.memLp _)
  have hgrad_int : Integrable (W1p.gradient q) (volume.restrict (Ω : Set R2)) :=
    memLp_one_iff_integrable.mp (Lp.memLp _)
  have hpt : ∀ x : R2, ‖td2Rem φ q x‖ ≤ B * (|W1p.value q x| + ‖W1p.gradient q x‖) :=
    norm_td2Rem_le_aux hb0 hb1 hb01 hb00 hb11 hM0 hM1 hM01 hM00 hM11
  have hmeas : AEStronglyMeasurable (td2Rem φ q) (volume.restrict (Ω : Set R2)) := by
    have hc : ∀ j : Fin 2, Continuous (partialDeriv j (φ : R2 → ℝ)) := fun j ↦
      (contDiff_partialDeriv φ.contDiff j).continuous
    have hc2 : ∀ j k : Fin 2, Continuous (partialDeriv2 j k (φ : R2 → ℝ)) := fun j k ↦
      (contDiff_partialDeriv2 φ.contDiff j k).continuous
    have hvg : ∀ j : Fin 2,
        AEStronglyMeasurable (fun x ↦ W1p.gradient q x j) (volume.restrict (Ω : Set R2)) :=
      fun j ↦ (EuclideanSpace.proj (𝕜 := ℝ) j).continuous.comp_aestronglyMeasurable
        hgrad_int.aestronglyMeasurable
    have heq : td2Rem φ q = fun x ↦
        (td2Rem φ q x 0) • EuclideanSpace.single 0 (1 : ℝ) +
        (td2Rem φ q x 1) • EuclideanSpace.single 1 (1 : ℝ) := by
      funext x; ext i; fin_cases i <;> simp
    rw [heq]
    have h0_meas : AEStronglyMeasurable (fun x ↦ td2Rem φ q x 0)
        (volume.restrict (Ω : Set R2)) := by
      have heq0 : (fun x ↦ td2Rem φ q x 0) = fun x ↦
          2 * partialDeriv 0 (φ : R2 → ℝ) x * W1p.gradient q x 1 +
          2 * partialDeriv 1 (φ : R2 → ℝ) x * W1p.gradient q x 0 +
          2 * partialDeriv2 0 1 (φ : R2 → ℝ) x * W1p.value q x :=
        funext fun x ↦ mkR2_apply_zero _ _
      rw [heq0]
      exact (((((hc 0).aestronglyMeasurable.const_mul 2).mul (hvg 1)).add
        (((hc 1).aestronglyMeasurable.const_mul 2).mul (hvg 0))).add
        (((hc2 0 1).aestronglyMeasurable.const_mul 2).mul hval_int.aestronglyMeasurable))
    have h1_meas : AEStronglyMeasurable (fun x ↦ td2Rem φ q x 1)
        (volume.restrict (Ω : Set R2)) := by
      have heq1 : (fun x ↦ td2Rem φ q x 1) = fun x ↦
          2 * partialDeriv 0 (φ : R2 → ℝ) x * W1p.gradient q x 0 -
          2 * partialDeriv 1 (φ : R2 → ℝ) x * W1p.gradient q x 1 +
          (partialDeriv2 0 0 (φ : R2 → ℝ) x - partialDeriv2 1 1 (φ : R2 → ℝ) x) *
            W1p.value q x :=
        funext fun x ↦ mkR2_apply_one _ _
      rw [heq1]
      exact (((((hc 0).aestronglyMeasurable.const_mul 2).mul (hvg 0)).sub
        (((hc 1).aestronglyMeasurable.const_mul 2).mul (hvg 1))).add
        (((hc2 0 0).aestronglyMeasurable.sub (hc2 1 1).aestronglyMeasurable).mul
          hval_int.aestronglyMeasurable))
    exact (h0_meas.smul_const (EuclideanSpace.single (0 : Fin 2) (1 : ℝ))).add
      (h1_meas.smul_const (EuclideanSpace.single (1 : Fin 2) (1 : ℝ)))
  have hdom_int : Integrable (fun x ↦ B * (|W1p.value q x| + ‖W1p.gradient q x‖))
      (volume.restrict (Ω : Set R2)) :=
    (hval_int.norm.add hgrad_int.norm).const_mul B
  have hrem_int : IntegrableOn (td2Rem φ q) (Ω : Set R2) volume :=
    hdom_int.mono' hmeas (ae_of_all _ hpt)
  refine ⟨hrem_int, ?_⟩
  have hnorm_le : ∫ x in (Ω : Set R2), (|W1p.value q x| + ‖W1p.gradient q x‖) ≤ 2 * ‖q‖ := by
    simp_rw [← Real.norm_eq_abs]
    rw [integral_add hval_int.norm hgrad_int.norm,
      ← L1.norm_eq_integral_norm, ← L1.norm_eq_integral_norm]
    linarith [W1p.norm_value_le q, W1p.norm_gradient_le q]
  calc ∫ x in (Ω : Set R2), ‖td2Rem φ q x‖
      ≤ ∫ x in (Ω : Set R2), B * (|W1p.value q x| + ‖W1p.gradient q x‖) :=
        integral_mono hrem_int.norm hdom_int hpt
    _ = B * ∫ x in (Ω : Set R2), (|W1p.value q x| + ‖W1p.gradient q x‖) :=
        integral_const_mul B _
    _ ≤ B * (2 * ‖q‖) := mul_le_mul_of_nonneg_left hnorm_le hB_nn
    _ = 2 * B * ‖q‖ := by ring

end Papers.arxiv_2611_07837
