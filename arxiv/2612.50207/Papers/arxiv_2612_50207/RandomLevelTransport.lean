/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2612_50207.RandomLevelTraceLimit
public import Mathlib.Probability.HasLaw

/-! # Transport of the bulk trace estimates to the observed sample -/

@[expose] public section
namespace Papers.arxiv_2612_50207
open Filter Matrix MeasureTheory ProbabilityTheory Set
open scoped Topology Matrix.Norms.L2Operator

variable {Ω D : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] [∀ n, MeasurableSpace (D n)]
variable {P : ∀ n, Measure (Ω n)} {Q : ∀ n, Measure (D n)} {Z : ∀ n, Ω n → D n}
variable {N p q : ℕ → ℕ} {x y η : ℕ → ℝ}
local notation "Gram" n => Matrix (Fin (p n) ⊕ Fin (q n)) (Fin (p n) ⊕ Fin (q n)) ℝ

private theorem preimage_le_of_law
    (hZ : ∀ n, HasLaw (Z n) (Q n) (P n)) (n : ℕ) (E : Set (D n)) :
    P n (Z n ⁻¹' E) ≤ Q n E :=
  (Measure.le_map_apply (hZ n).aemeasurable E).trans_eq (by rw [(hZ n).map_eq])

private theorem zeroInProbability_of_preimage
    (hZ : ∀ n, HasLaw (Z n) (Q n) (P n))
    {f : ∀ n, D n → ℝ} (hf : TendsToZeroInProbability Q f) :
    TendsToZeroInProbability P (fun n ω ↦ f n (Z n ω)) := by
  intro δ hδ
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (hf δ hδ)
    (fun _ ↦ zero_le)
  exact fun n ↦ preimage_le_of_law hZ n {d | δ ≤ |f n d|}

private theorem realMeasure_preimage_tendsTo_zero [∀ n, IsFiniteMeasure (Q n)]
    (hZ : ∀ n, HasLaw (Z n) (Q n) (P n))
    {E : ∀ n, Set (D n)} (hE : Tendsto (fun n ↦ (Q n).real (E n)) atTop (𝓝 0)) :
    Tendsto (fun n ↦ (P n).real (Z n ⁻¹' E n)) atTop (𝓝 0) := by
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hE
    (fun _ ↦ measureReal_nonneg)
  exact fun n ↦ ENNReal.toReal_mono (measure_ne_top _ _) (preimage_le_of_law hZ n (E n))

/-- Realizing the observations on another sample space preserves the prescribed
matrix weak limit for every bounded continuous test function. -/
theorem HasRidgeMatrixWeakLimitAtSize.comp_hasLaw
    {S : ∀ n, D n → Gram n} {μ : VectorMeasure ℝ (Matrix (Fin 2) (Fin 2) ℝ)}
    (h : HasRidgeMatrixWeakLimitAtSize N Q S x y μ)
    (hZ : ∀ n, HasLaw (Z n) (Q n) (P n)) :
    HasRidgeMatrixWeakLimitAtSize N P (fun n ω ↦ S n (Z n ω)) x y μ := by
  intro f
  exact zeroInProbability_of_preimage hZ (h f)

/-- The leading-root, window-count and weighted truncation estimates hold on the
original sample space if its bulk observations have the prescribed law. -/
theorem RandomLevelEdgeEstimates.comp_hasLaw [∀ n, IsFiniteMeasure (Q n)]
    {S : Bool → ∀ n, D n → Gram n} {dim : ∀ n, 0 < Fintype.card (Fin (p n) ⊕ Fin (q n))}
    {e : ℝ} (h : RandomLevelEdgeEstimates N Q S x y η dim e)
    (hZ : ∀ n, HasLaw (Z n) (Q n) (P n)) :
    RandomLevelEdgeEstimates N P (fun c n ω ↦ S c n (Z n ω)) x y η dim e := by
  refine ⟨fun c ↦ zeroInProbability_of_preimage hZ (h.leading c), ?_, ?_⟩
  · obtain ⟨R,hR,K,hK,hcount⟩ := h.count
    exact ⟨R,hR,K,hK,fun u hu huR ↦ realMeasure_preimage_tendsTo_zero hZ (hcount u hu huR)⟩
  · obtain ⟨R,hR,A,hA,htail⟩ := h.truncation
    exact ⟨R,hR,A,hA,fun u hu huR b hb ↦
      realMeasure_preimage_tendsTo_zero hZ (htail u hu huR b hb)⟩

end Papers.arxiv_2612_50207
