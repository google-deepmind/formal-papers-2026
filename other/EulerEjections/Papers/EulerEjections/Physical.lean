/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   A sharp free-time criterion for Euler ejections (v1, December 2026).
   Ryan Duff, research direction. AI-assisted research, proofs and text.
   https://github.com/flyryan/three-body-lean/releases/tag/euler-ejections-v1
   Source text licensed where applicable under CC BY 4.0, without warranties.
   https://creativecommons.org/licenses/by/4.0/
   Changes: AI-generated Lean formalization and package adaptation.
   Adapted from flyryan/three-body-lean, aec71ef. See README.md for provenance.
   No endorsement implied.
-/

public import Papers.EulerEjections.Coordinates

/-!
# The criterion in unrestricted physical gap paths

The two positive initial gap lengths identify the Euler configuration in the
chosen order. Competitors need not preserve that order, line, or plane.
-/
public section
noncomputable section
open Set MeasureTheory Filter
open scoped RealInnerProductSpace

namespace Papers.EulerEjections.Gaps
open Euler (Path)

variable (F : Gaps)
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {h T : ℝ} {P : Path E}

/-- Instantaneous cost in physical gap variables. -/
@[expose] def rate (h : ℝ) (P : Path E) (t : ℝ) :=
  F.metric (P.v t) (P.w t) / 2 + F.potential (P.x t) (P.y t) + h

/-- Total cost of a gap path. -/
@[expose] def integral (h T : ℝ) (P : Path E) := ∫ t in (0:ℝ)..T, F.rate h P t

/-- Physical path with finite action and regularity almost everywhere. -/
structure Admissible (h T : ℝ) (P : Path E) : Prop where
  time : 0 < T
  xac : AbsolutelyContinuousOnInterval P.x 0 T
  yac : AbsolutelyContinuousOnInterval P.y 0 T
  aed : ∀ᵐ t ∂volume.restrict (Icc 0 T),
    HasDerivAt P.x (P.v t) t ∧ HasDerivAt P.y (P.w t) t ∧ regular (P.x t) (P.y t)
  integ : IntervalIntegrable (F.rate h P) volume 0 T

/-- Comparison with all admissible gap paths between the same endpoints. -/
@[expose] def Least (h T : ℝ) (P : Path E) : Prop :=
  F.Admissible h T P ∧ ∀ (S : ℝ) (Q : Path E), F.Admissible h S Q →
    Q.x 0 = P.x 0 → Q.y 0 = P.y 0 → Q.x S = P.x T → Q.y S = P.y T →
    F.integral h T P ≤ F.integral h S Q

/-- Transfer a physical gap path into the orthonormal frame. -/
@[expose] def read (P : Path E) : Path E :=
  ⟨fun t => F.x (P.x t) (P.y t), fun t => F.y (P.x t) (P.y t),
   fun t => F.x (P.v t) (P.w t), fun t => F.y (P.v t) (P.w t)⟩

/-- Recover a physical gap path from the orthonormal frame. -/
@[expose] def write (P : Path E) : Path E :=
  ⟨fun t => F.u (P.x t) (P.y t), fun t => F.w (P.x t) (P.y t),
   fun t => F.u (P.v t) (P.w t), fun t => F.w (P.v t) (P.w t)⟩

lemma undo (P : Path E) : F.write (F.read P) = P := by
  simp [read, write, F.ux, F.wx]

lemma rate_eq (h : ℝ) (P : Path E) :
    F.rate h (F.write P) = F.frame.density h P := by
  funext t
  simp only [rate, write, F.isometry, F.potential_eq, Euler.density, Euler.cost]

lemma integral_eq (h T : ℝ) (P : Path E) :
    F.integral h T (F.write P) = F.frame.action h T P := by
  rw [integral,F.rate_eq]
  rfl

lemma forward (hf : F.frame.Finite h T P) : F.Admissible h T (F.write P) := by
  refine ⟨hf.time,(hf.xac.const_smul F.a).add (hf.yac.const_smul F.l),
    (hf.xac.const_smul F.b).add (hf.yac.const_smul F.j),?_,?_⟩
  · filter_upwards [hf.aed] with t ht
    exact ⟨(ht.1.const_smul F.a).add (ht.2.1.const_smul F.l),
      (ht.1.const_smul F.b).add (ht.2.1.const_smul F.j), (F.regular_iff _ _).mpr ht.2.2⟩
  · rw [F.rate_eq]
    exact hf.integ

lemma backward (hf : F.Admissible h T P) : F.frame.Finite h T (F.read P) := by
  refine ⟨hf.time,(hf.xac.const_smul F.A).add (hf.yac.const_smul F.B),
    ((hf.yac.const_smul F.a).sub (hf.xac.const_smul F.b)).const_smul F.d,?_,?_⟩
  · filter_upwards [hf.aed] with t ht
    refine ⟨(ht.1.const_smul F.A).add (ht.2.1.const_smul F.B),
      ((ht.2.1.const_smul F.a).sub (ht.1.const_smul F.b)).const_smul F.d,?_⟩
    rw [← F.regular_iff]
    simpa only [read,F.ux,F.wx] using ht.2.2
  · rw [← F.rate_eq, F.undo]
    exact hf.integ

lemma least_iff : F.Least h T (F.write P) ↔ F.frame.Minimizes h T P := by
  constructor
  · intro hP
    have hf := F.backward hP.1
    simp only [read,write,F.xu,F.yu] at hf
    refine ⟨hf, fun S Q hQ hx hy hx' hy' => ?_⟩
    rw [← F.integral_eq, ← F.integral_eq]
    exact hP.2 S (F.write Q) (F.forward hQ)
      (by simp [write,hx,hy]) (by simp [write,hx,hy])
      (by simp [write,hx',hy']) (by simp [write,hx',hy'])
  · intro hP
    refine ⟨F.forward hP.1, fun S Q hQ hx hy hx' hy' => ?_⟩
    have hh := hP.2 S (F.read Q) (F.backward hQ)
      (by simp only [read,hx,hy,write,F.xu]) (by simp only [read,hx,hy,write,F.yu])
      (by simp only [read,hx',hy',write,F.xu]) (by simp only [read,hx',hy',write,F.yu])
    rwa [← F.integral_eq, ← F.integral_eq, F.undo] at hh

/-- Physical Euler gaps of lengths a*r, b*r. -/
@[expose] def line (r v : ℝ → ℝ) (e : E) : Path E :=
  ⟨fun t => (F.a*r t) • e, fun t => (F.b*r t) • e,
   fun t => (F.a*v t) • e, fun t => (F.b*v t) • e⟩

lemma write_axis (r v : ℝ → ℝ) (e : E) :
    F.write (Euler.axis r v e) = F.line r v e := by
  simp [write, Euler.axis, line, u, w, smul_smul]

theorem criterion {r v : ℝ → ℝ} {e n : E} (hh : 0 ≤ h)
    (he : ‖e‖ = 1) (hn : ‖n‖ = 1) (hen : ⟪e, n⟫ = 0)
    (H : Ray F.frame.U h T r v) (h0 : r 0 = 0) :
    F.Least h T (F.line r v e) ↔ 8*F.frame.L ≤ 9*F.frame.U := by
  rw [← F.write_axis, F.least_iff]
  exact F.frame.minimizes_iff hh he hn hen H h0

theorem parabolic_criterion {e n : E} (ht : 0 < T)
    (he : ‖e‖ = 1) (hn : ‖n‖ = 1) (hen : ⟪e, n⟫ = 0) :
    F.Least 0 T (F.line (radius F.frame.U) (speed F.frame.U) e)
    ↔ 8*F.frame.L ≤ 9*F.frame.U :=
  F.criterion le_rfl he hn hen (parabolic F.frame.U_pos ht) (radius_zero _)

end Papers.EulerEjections.Gaps
