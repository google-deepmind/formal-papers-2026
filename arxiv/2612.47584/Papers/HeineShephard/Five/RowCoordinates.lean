/-
Copyright 2026 Caius Folkerts.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Caius Folkerts, The Heine–Shephard problem.
   Zenodo v2, 25 December 2026. https://doi.org/10.5281/zenodo.25635213
   CC BY 4.0, without warranties. https://creativecommons.org/licenses/by/4.0/
   Adapted from the author's Lean project at caiusdfolkerts/research,
   4b455f80df437627864bbf3b44ccd44e03a92de8. See README.md for changes and credit.
-/

public import Papers.HeineShephard.Five.RowSemantics

/-!
# Coordinates for retained points, normals and supports

Index changes identify the arithmetic columns with the geometric
variables. Multiplication by the fixed positive conversion factor
for each cone is invertible, even at zero normals.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set Module
open scoped Pointwise
namespace Papers.HeineShephard.Comparison

open VolumePolynomials PolytopeGeometry

variable {d n m s : ℕ} {S : Set (Space d)}

namespace GridAlgorithm

open Approximation.Program PolytopeSearch BodySupport

variable {k : ℕ} {D : Data n m d k} {Q : Fan d} {B : Fin m → Body d}

/-- Link the arithmetic inputs with their geometric meanings. Each cone
can use any one compatible change of projected volume units, the same
at every substitution. -/
structure ValidData (Q : Fan d) (D : Data n m d k) (B : Fin m → Body d) where
  /-- All proper nonempty faces occur, each exactly once. -/
  face : Q.Face ≃ Fin k
  /-- The recorded dimensions are the normal cone dimensions. -/
  dim : ∀ F, D.dim (face F) = F.j
  /-- Conversion between the chosen charts and the geometric volume units. -/
  scale : Q.Face → ℝ
  /-- Both volume units are positive. -/
  pos : ∀ F, 0 < scale F
  /-- The linear inequalities express cone membership. -/
  cone : ∀ F u, Allowed (D.rows (face F)) u ↔ u ∈ F.cone
  /-- The recorded ambient volume. -/
  volume : ∀ z, (D.volume z : ℝ) =
    bodyVolume (weightedSum B (fun i => (z.val (Fin.natAdd n i) : ℝ)))
  /-- The projected volumes in the chosen coordinates. -/
  mass : ∀ z F, (D.mass z (face F) : ℝ) = scale F *
    F.faceVolume (weightedSum B (fun i => (z.val (Fin.natAdd n i) : ℝ)))
  /-- Each piece works on the entire closed cone. -/
  piece : ∀ z F, ∀ u ∈ F.cone,
    support (weightedSum B (fun i => (z.val (Fin.natAdd n i) : ℝ))) u =
      u (latticeCast d (D.piece z (face F)))

namespace ValidData

/-- Local slot indices of one cone. -/
abbrev Fiber (n j : ℕ) := MultiIndex n (j - 1) × Fin (n + j)

/-- Relabel the local indices along equality of cone dimensions. -/
def transport (n : ℕ) {a b : ℕ} (h : a = b) : Fiber n a ≃ Fiber n b :=
  Equiv.cast (congrArg (Fiber n) h)

private theorem transport_weight (x : Fin n → ℝ) {a b : ℕ} (h : a = b)
    (p : Fiber n a) : weight x (transport n h p).1 = weight x p.1 := by
  subst b
  rfl

variable (h : ValidData Q D B)

/-- Change of indices for the support slots. -/
def slot : Slot Q n ≃ Slots n D.dim :=
  Equiv.sigmaCongr h.face (fun F => transport n (h.dim F).symm)

/-- Change of labels, leaving zero and the corners fixed. -/
def label : Label Q n ≃ Labels n d D.dim :=
  Equiv.optionCongr (h.slot.sumCongr (Equiv.refl _))

theorem slot_weight (x : Fin n → ℝ) (p : Slot Q n) :
    weight x (h.slot p).2.1 = weight x p.2.1 :=
  transport_weight x (h.dim p.1).symm p.2

/-- Decode the retained points. -/
def vertices (x : Column n d D.dim → ℝ) (i : Fin n) (p : Label Q n) : Space d :=
  position x i (h.label p)

/-- Decode the normals in the units of the geometric comparison. -/
def atoms (x : Column n d D.dim → ℝ) : Atoms Q n :=
  fun F α i => h.scale F • functional x (h.slot ⟨F, α, i⟩)

/-- Decode the designated support values in the same units as the normals. -/
def heights (x : Column n d D.dim → ℝ) (i : Fin n) (p : Slot Q n) : ℝ :=
  h.scale p.1 * x (.support i (h.slot p))

theorem direction_apply (x : Column n d D.dim → ℝ) (p : Slot Q n) (v : Space d) :
    direction (h.atoms x) p v = h.scale p.1 * functional x (h.slot p) v := rfl

/-- Every geometric assignment can be encoded in the arithmetic coordinates. -/
theorem encode (c : Coefficients n d) (v : Fin n → Label Q n → Space d)
    (A : Atoms Q n) (w : Fin n → Fin d → ℝ) (H : Fin n → Slot Q n → ℝ) :
    ∃ x : Column n d D.dim → ℝ, coefficients x = c ∧ h.vertices x = v ∧
      h.atoms x = A ∧ (fun i t => x (.width i t)) = w ∧ h.heights x = H := by
  choose u hu using fun p : Slot Q n => normal_surjective ((h.scale p.1)⁻¹ • direction A p)
  let x : Column n d D.dim → ℝ
    | .input a => c a
    | .point i p l => v i (h.label.symm p) l
    | .normal p l => u (h.slot.symm p) l
    | .width i l => w i l
    | .support i p => (h.scale (h.slot.symm p).1)⁻¹ * H i (h.slot.symm p)
  refine ⟨x, rfl, ?_, ?_, rfl, ?_⟩
  · funext i p t
    simp [vertices, position, x]
  · funext F α i
    change h.scale F • normal (u (h.slot.symm (h.slot ⟨F, α, i⟩))) = _
    rw [Equiv.symm_apply_apply, hu]
    exact smul_inv_smul₀ (h.pos F).ne' _
  · funext i p
    dsimp only [heights, x]
    rw [Equiv.symm_apply_apply, mul_inv_cancel_left₀ (h.pos p.1).ne']

end ValidData

end GridAlgorithm

end Papers.HeineShephard.Comparison

end

end
