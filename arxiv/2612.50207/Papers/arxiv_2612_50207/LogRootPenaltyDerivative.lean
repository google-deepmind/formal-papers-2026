/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2612_50207.LogRootSupport
public import Papers.arxiv_2612_50207.LeadingBlockNormContinuity
public import Papers.arxiv_2612_50207.SupportingSlopeDerivative
public import Mathlib.Analysis.Convex.Function
import Mathlib.Tactic

/-! # Penalty derivatives of the leading sample ridge root in Proposition A.2 -/

@[expose] public section
namespace Papers.arxiv_2612_50207
open Matrix Set WithLp
open scoped Topology

variable {p q : ℕ}
local notation "I" => Fin p ⊕ Fin q
local notation "lead" dim => Fin.castLE dim (0 : Fin 2)
local notation "D" => Set.prod (Ioi (0 : ℝ)) (Ioi (0 : ℝ))
local notation:max "nx " w:arg => ‖toLp 2 ((w) ∘ Sum.inl)‖ ^ 2
local notation:max "ny " w:arg => ‖toLp 2 ((w) ∘ Sum.inr)‖ ^ 2

private theorem logRoot_supports_on_quadrant
    (S : Matrix I I ℝ) (hS : S.PosSemidef) (dim : 2 ≤ Fintype.card I)
    {z : ℝ × ℝ} (hx : 0 < z.1) (hy : 0 < z.2)
    (hs : 0 < selectedRidgeRoot z.1 z.2 (lead dim) S) :
    let f := fun t : ℝ × ℝ ↦ Real.log (selectedRidgeRoot t.1 t.2 (lead dim) S)
    let w := fun t : ℝ × ℝ ↦ selectedRidgeDirection t.1 t.2 (lead dim) S
    ∀ a ∈ D, ∀ b ∈ D,
      f a + (-(nx (w a))) * (b.1-a.1) + (-(ny (w a))) * (b.2-a.2) ≤ f b := by
  intro f w a ha b hb
  have ha' := (log_selectedLeadingRoot_support S hS dim hx hy ha.1 ha.2 hs).1
  have h := (log_selectedLeadingRoot_support S hS dim ha.1 ha.2 hb.1 hb.2 ha').2
  dsimp only [f, w]
  linarith only [h]

/-- If the leading sample root is positive at one positive penalty pair, its logarithm
is convex on the entire positive quadrant, including penalties with a tied leading root. -/
theorem convexOn_log_selectedLeadingRoot
    (S : Matrix I I ℝ) (hS : S.PosSemidef) (dim : 2 ≤ Fintype.card I)
    {z : ℝ × ℝ} (hx : 0 < z.1) (hy : 0 < z.2)
    (hs : 0 < selectedRidgeRoot z.1 z.2 (lead dim) S) :
    ConvexOn ℝ D (fun t ↦ Real.log (selectedRidgeRoot t.1 t.2 (lead dim) S)) := by
  let f (t : ℝ × ℝ) := Real.log (selectedRidgeRoot t.1 t.2 (lead dim) S)
  have hD : Convex ℝ D := (convex_Ioi _).prod (convex_Ioi _)
  refine ⟨hD, ?_⟩
  intro x hx' y hy' a b ha hb hab
  let m := a • x + b • y
  have hm : m ∈ D := hD hx' hy' ha hb hab
  let w := selectedRidgeDirection m.1 m.2 (lead dim) S
  let u := -(nx w)
  let v := -(ny w)
  let affine (t : ℝ × ℝ) := f m + u * (t.1 - m.1) + v * (t.2 - m.2)
  have support (t : ℝ × ℝ) (ht : t ∈ D) : affine t ≤ f t :=
    logRoot_supports_on_quadrant S hS dim hx hy hs m hm t ht
  have mean (X Y : ℝ) : a * (X - (a*X + b*Y)) + b * (Y - (a*X + b*Y)) = 0 := by
    calc
      _ = (a*X + b*Y) - (a+b)*(a*X + b*Y) := by ring
      _ = 0 := by rw [hab, one_mul, sub_self]
  have mx : a * (x.1-m.1) + b * (y.1-m.1) = 0 := mean _ _
  have my : a * (x.2-m.2) + b * (y.2-m.2) = 0 := mean _ _
  change f m ≤ a * f x + b * f y
  calc
    f m = (a+b) * f m + u * (a * (x.1-m.1) + b * (y.1-m.1)) +
        v * (a * (x.2-m.2) + b * (y.2-m.2)) := by rw [hab, mx, my]; ring
    _ = a * affine x + b * affine y := by dsimp only [affine]; ring
    _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left (support x hx') ha)
      (mul_le_mul_of_nonneg_left (support y hy') hb)

/-- The generalized Hellmann–Feynman formula (eq:performance-HF). At a simple positive
leading root, the two partial derivatives of its logarithm are the negatives of the
squared Euclidean block norms of the ridge fit. They also give the joint derivative. -/
theorem log_selectedLeadingRoot_hasDerivAt
    (S : Matrix I I ℝ) (hS : S.PosSemidef) (dim : 2 ≤ Fintype.card I)
    {z : ℝ × ℝ} (hx : 0 < z.1) (hy : 0 < z.2)
    (hgap : 0 < leadingRidgeGap dim z.1 z.2 S) :
    let f := fun t : ℝ × ℝ ↦ Real.log (selectedRidgeRoot t.1 t.2 (lead dim) S)
    let w := selectedRidgeDirection z.1 z.2 (lead dim) S
    HasFDerivAt f ((-(nx w)) • ContinuousLinearMap.fst ℝ ℝ ℝ +
      (-(ny w)) • ContinuousLinearMap.snd ℝ ℝ ℝ) z ∧
      HasDerivAt (fun x ↦ f (x,z.2)) (-(nx w)) z.1 ∧
      HasDerivAt (fun y ↦ f (z.1,y)) (-(ny w)) z.2 := by
  intro f w
  have hs := (half_pos hgap).trans_le (half_leadingRidgeGap_le_root S hS dim hx hy)
  have hD : D ∈ 𝓝 z := (isOpen_Ioi.prod isOpen_Ioi).mem_nhds ⟨hx, hy⟩
  have support := logRoot_supports_on_quadrant S hS dim hx hy hs
  obtain ⟨hu,hv⟩ := selectedRidgeBlockNormSq_continuousAt S hS dim hx hy hgap
  exact ⟨hasFDerivAt_of_supporting_slopes hD support hu.neg hv.neg,
    hasDerivAt_partials_of_supporting_slopes hD support hu.neg hv.neg⟩

/-- At a simple leading root the same derivative formula holds for every
metric-normalized leading eigenvector of the pencil. -/
theorem log_leadingRidgeRoot_hasFDerivAt_of_eigenvector
    (S : Matrix I I ℝ) (hS : S.PosSemidef) (dim : 2 ≤ Fintype.card I)
    {z : ℝ × ℝ} (hx : 0 < z.1) (hy : 0 < z.2) (hgap : 0 < leadingRidgeGap dim z.1 z.2 S)
    {w : I → ℝ} (hn : w ⬝ᵥ (ridgeMatrix S.toBlocks₁₁ S.toBlocks₂₂ z.1 z.2 *ᵥ w) = 1)
    (he : ridgeCrossMatrix S *ᵥ w = selectedRidgeRoot z.1 z.2 (lead dim) S •
      (ridgeMatrix S.toBlocks₁₁ S.toBlocks₂₂ z.1 z.2 *ᵥ w)) :
    HasFDerivAt (fun t : ℝ × ℝ ↦ Real.log (selectedRidgeRoot t.1 t.2 (lead dim) S))
      ((-(nx w)) • ContinuousLinearMap.fst ℝ ℝ ℝ + (-(ny w)) • ContinuousLinearMap.snd ℝ ℝ ℝ) z := by
  have hs := (half_pos hgap).trans_le (half_leadingRidgeGap_le_root S hS dim hx hy)
  have hd := (log_selectedLeadingRoot_hasDerivAt S hS dim hx hy hgap).1
  let A := (-(nx w)) • ContinuousLinearMap.fst ℝ ℝ ℝ + (-(ny w)) • ContinuousLinearMap.snd ℝ ℝ ℝ
  have hU : D ∈ 𝓝 z := (isOpen_Ioi.prod isOpen_Ioi).mem_nhds ⟨hx,hy⟩
  have hsame := eq_of_hasFDerivAt_of_affine_support (A := A) hd (by
    filter_upwards [hU] with t ht
    have h := (log_leadingRidgeRoot_support S hS dim ht.1 ht.2 hs hn he).2
    change Real.log _ + ((-(nx w)) * (t.1-z.1) + (-(ny w)) * (t.2-z.2)) ≤ Real.log _
    linarith only [h])
  rw [hsame] at hd
  exact hd

end Papers.arxiv_2612_50207
