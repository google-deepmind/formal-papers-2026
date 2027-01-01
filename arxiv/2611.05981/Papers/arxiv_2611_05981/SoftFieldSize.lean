module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chunyang Wang, Yitong Yin, Yixiao Yu, Yiyao
   Zhang, "Single-Variable Connectivity in Random $k$-SAT", arXiv:2611.05981 (v1),
   https://arxiv.org/abs/2611.05981. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/
/- Released under Apache 2.0 license as described in the file LICENSE. -/

public import Papers.arxiv_2611_05981.SoftFieldTarget

/-!
# Marking each free field by its number of unrevealed variables
-/

namespace Papers.arxiv_2611_05981.SoftField

public section

noncomputable section

open Real

open Finset

/-- One integer mark is carried by each history of a weighted field. -/
structure MarkedLaw where
  /-- Countable weighted law of the field histories. -/
  law : Law
  /-- Number of free variables recorded on each history. -/
  size : law.Sample → ℕ

/-- Sum of marks on a Poisson cloud. -/
@[expose] def MarkedLaw.children (X : MarkedLaw) (c : Cloud X.law.Sample) :=
  ∑ i, X.size (c.2 i)

/-- The parent contributes one variable. The two clouds are the two signs. -/
@[expose] def MarkedLaw.family (X : MarkedLaw)
    (c : Cloud X.law.Sample × Cloud X.law.Sample) :=
  1 + (X.children c.1 + X.children c.2)

/-- Weighted expected unrevealed size, without normalization. -/
@[expose] def MarkedLaw.volume (X : MarkedLaw) :=
  ∑' i, X.law.mass i * (X.size i : ℝ)

/-- Independent retention keeps the mark on every surviving history. -/
@[expose] def MarkedLaw.scale (X : MarkedLaw) (θ : ℝ) : MarkedLaw :=
  ⟨X.law.scale θ, X.size⟩

/-- The size of every free parent is the sum of the surviving child
marks plus one. Histories pinned by the window have zero mass. -/
@[expose] def MarkedLaw.parent (X : MarkedLaw) (P : Params) : MarkedLaw :=
  ⟨P.step X.law, X.family⟩

/-- A dummy positive size on the zero-mass frozen history. -/
@[expose] def boundary : MarkedLaw := ⟨frozen, fun _ ↦ 1⟩

/-- The marked version of the recursion before thinning. -/
@[expose] def Params.marked (P : Params) : ℕ → MarkedLaw
  | 0 => boundary
  | r + 1 => (P.marked r).parent P

/-- Regularity and sign symmetry with the size mark retained. -/
structure Measured (P : Params) (X : MarkedLaw) : Prop where
  valid : Valid P X.law
  pos : ∀ i, 0 < X.size i
  finite : Summable fun i ↦ X.law.mass i * (X.size i : ℝ)
  mirror : ∃ e : X.law.Sample ≃ X.law.Sample, (∀ i, X.law.mass (e i) = X.law.mass i) ∧
    (∀ i, X.law.value (e i) = -X.law.value i) ∧ ∀ i, X.size (e i) = X.size i

variable {P : Params} {X : MarkedLaw} {θ : ℝ}

theorem Params.marked_law (P : Params) (r : ℕ) : (P.marked r).law = P.path r := by
  induction r with
  | zero => rfl
  | succ r ih => rw [marked, path, MarkedLaw.parent]; exact congrArg P.step ih

theorem Measured.volume_nonneg (h : Measured P X) : 0 ≤ X.volume :=
  tsum_nonneg fun i ↦ mul_nonneg (h.valid.reg.nonneg i) (Nat.cast_nonneg _)

theorem boundary_measured (P : Params) : Measured P boundary := by
  refine ⟨P.valid 0, fun _ ↦ Nat.one_pos, ?_, ⟨Equiv.refl _, fun _ ↦ rfl,
    fun _ ↦ neg_zero.symm, fun _ ↦ rfl⟩⟩
  simp [boundary, frozen]

theorem boundary_volume : boundary.volume = 0 := by simp [MarkedLaw.volume, boundary, frozen]

theorem MarkedLaw.scale_volume (X : MarkedLaw) (θ : ℝ) :
    (X.scale θ).volume = θ * X.volume := by
  simp only [scale, Law.scale, volume, mul_assoc, tsum_mul_left]

theorem Measured.scale (h : Measured P X) (ht : θ ∈ Set.Icc (0 : ℝ) 1) :
    Measured P (X.scale θ) := by
  obtain ⟨e, he, hv, hs⟩ := h.mirror
  refine ⟨h.valid.scale ht, h.pos, ?_, ⟨e, fun i ↦ congrArg (θ * ·) (he i), hv, hs⟩⟩
  simpa only [MarkedLaw.scale, Law.scale, mul_assoc] using h.finite.mul_left θ

end

end

end Papers.arxiv_2611_05981.SoftField
