/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2612_50207.EdgeTruncation
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.Tactic

/-! # Lemma C.1 on events of probability tending to one -/

@[expose] public section
namespace Papers.arxiv_2612_50207
open Filter Matrix MeasureTheory SphericalDesign
open scoped Topology Matrix.Norms.L2Operator

variable {p q : ℕ → ℕ} {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
local notation "I" n => Fin (p n) ⊕ Fin (q n)

/-- Lemma C.1 for the score matrices of an arbitrary ordered ridge eigenbasis. On the
original count events the bound holds for all sufficiently large n. Both the quantitative
bound and every fixed relaxation of its limiting value have probability tending to one.
The center and grid may depend on the outcome, and all tied leading modes are included. -/
theorem ridge_edge_truncation_of_local_count
    (P : ∀ n, Measure (Ω n)) [∀ n, IsProbabilityMeasure (P n)]
    (good : ∀ n, Set (Ω n)) (hgood : Tendsto (fun n ↦ P n (good n)) atTop (𝓝 1))
    (S : ∀ n, Ω n → Matrix (I n) (I n) ℝ) (x y : ∀ n, Ω n → ℝ)
    (F : ∀ n ω, OrderedPencilBasis (ridgeCrossMatrix (S n ω))
      (ridgeMatrix (S n ω).toBlocks₁₁ (S n ω).toBlocks₂₂ (x n ω) (y n ω)))
    (dim : ∀ n, 0 < Fintype.card (I n)) (η : ℕ → ℝ) {R₀ b C ε : ℝ}
    (hC : 0 ≤ C) (hηpos : ∀ᶠ n in atTop, 0 < η n) (hη : Tendsto η atTop (𝓝 0))
    (hrem : Tendsto (fun n : ℕ ↦ (n : ℝ)^(ε-1)/η n) atTop (𝓝 0))
    (hcount : ∀ᶠ n in atTop, ∀ ω ∈ good n, (S n ω).PosSemidef ∧ 0 ≤ x n ω ∧ 0 ≤ y n ω ∧
      HasLocalEdgeCount n (F n ω).root ((F n ω).root ⟨0,dim n⟩) (η n) R₀ b C ((n:ℝ)^ε))
    {τ : ℝ} (hτ : 0 < τ) (hτR : τ < R₀/8) :
    let values := fun n (ω : Ω n) ↦ smoothedEdgeTailNorms n (F n ω).root
      (fun i ↦ edgeModeWeight (S n ω) ((F n ω).basis i)) ((F n ω).root ⟨0,dim n⟩) τ (η n)
    let L := 8*(C*((2*b)*Real.sqrt (2*b)))*Real.sqrt τ
    let bound := fun n : ℕ ↦ L + 3*((n:ℝ)^(ε-1)/η n)
    (∀ᶠ n in atTop, ∀ ω ∈ good n, BddAbove (values n ω) ∧ sSup (values n ω) ≤ bound n) ∧
      Tendsto (fun n ↦ P n {ω | BddAbove (values n ω) ∧ sSup (values n ω) ≤ bound n})
        atTop (𝓝 1) ∧
      ∀ a > L, Tendsto (fun n ↦ P n {ω | BddAbove (values n ω) ∧ sSup (values n ω) ≤ a})
        atTop (𝓝 1) := by
  intro values L bound
  have hpath : ∀ᶠ n in atTop, ∀ ω ∈ good n,
      BddAbove (values n ω) ∧ sSup (values n ω) ≤ bound n := by
    filter_upwards [eventually_gt_atTop (0 : ℕ), hηpos, hη.eventually_lt_const hτ, hcount]
      with n hn hpos hsmall hmodel
    intro ω hω
    obtain ⟨hS,hx,hy,hlocal⟩ := hmodel ω hω
    have he := (F n ω).smoothedEdgeTail_sup_le (S n ω) hS hx hy (dim n) hn hpos hsmall.le
      hτR hC (Real.rpow_nonneg (Nat.cast_nonneg n) ε) hlocal
    have hpower : 3*((n:ℝ)^ε)/(n*η n) = 3*((n:ℝ)^(ε-1)/η n) := by
      rw [Real.rpow_sub_one (by exact_mod_cast hn.ne') ε]
      ring
    exact ⟨he.1, he.2.trans_eq (congrArg (L + ·) hpower)⟩
  have transfer (H : ∀ n, Set (Ω n)) (hH : ∀ᶠ n in atTop, good n ⊆ H n) :
      Tendsto (fun n ↦ P n (H n)) atTop (𝓝 1) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' hgood tendsto_const_nhds
      (hH.mono fun _ h ↦ measure_mono h) (.of_forall fun _ ↦ prob_le_one)
  refine ⟨hpath, transfer _ hpath, ?_⟩
  intro a ha
  have hlim : Tendsto bound atTop (𝓝 L) := by
    simpa only [mul_zero,add_zero] using
      (tendsto_const_nhds (x := L)).add ((tendsto_const_nhds (x := (3 : ℝ))).mul hrem)
  apply transfer
  filter_upwards [hpath, hlim.eventually_lt_const ha] with n hpathn hbn
  intro ω hω
  exact ⟨(hpathn ω hω).1, (hpathn ω hω).2.trans hbn.le⟩

end Papers.arxiv_2612_50207
