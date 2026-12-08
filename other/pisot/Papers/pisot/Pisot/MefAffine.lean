/- Released under Apache 2.0 license as described in the file LICENSE. -/
module

public import Papers.pisot.Pisot.MefPhase
public import Papers.pisot.Pisot.GeometryRotation
public import Mathlib.MeasureTheory.Measure.Haar.Basic

public section

/-! # Inflation on the compact full-phase group

The incidence action sends physical displacement at time t to displacement
at time βt. Minimality makes the residual phase of forward substitution
constant. On full histories the linear part of this affine action has the
left shift as its inverse. -/

noncomputable section
open Set Function MeasureTheory
open scoped BigOperators Matrix

namespace Papers.pisot.Pisot.Native

variable {alphabetCard : ℕ} [AlphabetSize alphabetCard]
variable {σ : Substitution} {β : ℝ} {ℓ : Letter → ℝ}

/-- Integer incidence acts on circle coordinates. -/
def incidenceTorusMap (σ : Substitution) : NativePhaseTorus →+ NativePhaseTorus where
  toFun y i := ∑ j, incidence σ i j • y j
  map_zero' := by ext i; simp
  map_add' y z := by ext i; simp [smul_add, Finset.sum_add_distrib]

theorem continuous_incidenceTorusMap (σ : Substitution) : Continuous (incidenceTorusMap σ) := by
  apply continuous_pi
  intro i
  change Continuous (fun y : NativePhaseTorus => ∑ j, incidence σ i j • y j)
  apply continuous_finsetSum
  intro j _
  exact (show Continuous (fun a : AddCircle (1 : ℝ) => incidence σ i j • a) from
    continuous_zsmul _).comp (continuous_apply j)

namespace NativeTorusLift
variable (d : NativeTorusLift σ β ℓ)

theorem incidenceTorusMap_direction (t : ℝ) :
    incidenceTorusMap σ (d.phaseDirection t) = d.phaseDirection (β*t) := by
  funext i
  let q : ℝ →+ AddCircle (1 : ℝ) := QuotientAddGroup.mk' _
  let L := ℓ ⬝ᵥ d.frequency
  have he := congrFun d.frequency_eigen i
  change (∑ j, (incidence σ i j : ℝ) * d.frequency j) = β * d.frequency i at he
  change (∑ j, incidence σ i j • q ((t/L)*d.frequency j)) = q ((β*t/L)*d.frequency i)
  calc
    _ = q (∑ j, incidence σ i j • ((t/L)*d.frequency j)) := by simp only [map_sum, map_zsmul]
    _ = q ((t/L) * ∑ j, (incidence σ i j : ℝ)*d.frequency j) := by
      congr 1
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      rw [zsmul_eq_mul]
      ring
    _ = _ := by rw [he]; congr 1; ring

/-- The difference between the true coarse phase of the inflated tiling
and the incidence image of its coarse phase is constant across the hull. -/
theorem phase_inflation (hp : IsPrimitive σ) (hl : IsPerronLength σ β ℓ)
    (o x : Suspension σ ℓ) :
    d.phase (nativeInflation σ β ℓ hp.nonerasing hl x) =
      incidenceTorusMap σ (d.phase x) +
        (d.phase (nativeInflation σ β ℓ hp.nonerasing hl o) - incidenceTorusMap σ (d.phase o)) := by
  let Φ := nativeInflation σ β ℓ hp.nonerasing hl
  let f (z : Suspension σ ℓ) := d.phase (Φ z) - incidenceTorusMap σ (d.phase z)
  have hf : Continuous f := (d.continuous_phase.comp Φ.continuous).sub
    ((continuous_incidenceTorusMap σ).comp d.continuous_phase)
  have hconst : f x = f o := by
    apply (denseRange_native_translate hp ℓ o).induction_on
      (p := fun z => f z = f o) x (isClosed_eq hf continuous_const)
    intro t
    simp only [f, Φ, nativeInflation_translate, d.phase_translate, map_add]
    change d.phase _ + d.phaseDirection (β*t) -
      (incidenceTorusMap σ (d.phase o) + incidenceTorusMap σ (d.phaseDirection t)) = _
    rw [d.incidenceTorusMap_direction]
    abel
  exact (sub_eq_iff_eq_add.mp hconst).trans (add_comm _ _)

end NativeTorusLift

/-- On phase differences the new head is the incidence image of the old
head, and all older coordinates move one place. -/
def phaseAdvance (σ : Substitution) : NativePhaseProduct →+ NativePhaseProduct where
  toFun v n := Nat.casesOn n (incidenceTorusMap σ (v 0)) v
  map_zero' := by funext n; cases n with | zero => exact map_zero _ | succ _ => rfl
  map_add' v w := by funext n; cases n with | zero => exact map_add _ _ _ | succ _ => rfl

theorem continuous_phaseAdvance (σ : Substitution) : Continuous (phaseAdvance σ) := by
  apply continuous_pi
  intro n
  cases n with
  | zero => exact (continuous_incidenceTorusMap σ).comp (continuous_apply 0)
  | succ n => exact continuous_apply n

/-- Discard the initial coordinate of the phase history. -/
@[expose] def phaseDrop : NativePhaseProduct →+ NativePhaseProduct where
  toFun v n := v (n+1)
  map_zero' := rfl
  map_add' _ _ := rfl

theorem continuous_phaseDrop : Continuous phaseDrop := continuous_pi fun n => continuous_apply (n+1)

namespace NativeTorusLift
variable (d : NativeTorusLift σ β ℓ) {hp : IsPrimitive σ} {hl : IsPerronLength σ β ℓ}

theorem phaseAdvance_direction (hβ : β ≠ 0) (t : ℝ) :
    phaseAdvance σ (d.historyDirection t) = d.historyDirection (β*t) := by
  funext n
  cases n with
  | zero =>
    change incidenceTorusMap σ (d.phaseDirection (t / β^0)) = d.phaseDirection ((β*t) / β^0)
    simp [d.incidenceTorusMap_direction]
  | succ n =>
    change d.phaseDirection (t/β^n) = d.phaseDirection ((β*t)/β^(n+1))
    congr 1
    rw [pow_succ]
    field_simp

theorem phaseDrop_direction (t : ℝ) :
    phaseDrop (d.historyDirection t) = d.historyDirection (t/β) := by
  funext n
  change d.phaseDirection (t/β^(n+1)) = d.phaseDirection ((t/β)/β^n)
  rw [div_div, pow_succ']

/-- Both phase operators preserve the closure of the physical rotations. -/
def linearInflation (hβ : β ≠ 0) : d.historyGroup →+ d.historyGroup :=
  ((phaseAdvance σ).comp d.historyGroup.subtype).codRestrict _ fun g => by
    apply d.denseRange_historyRotation.induction_on
      (p := fun v => phaseAdvance σ v.val ∈ d.historyGroup) g
    · exact d.historyDirection.range.isClosed_topologicalClosure.preimage
        ((continuous_phaseAdvance σ).comp continuous_subtype_val)
    · intro t
      rw [d.coe_historyRotation, d.phaseAdvance_direction hβ]
      exact d.historyDirection.range.le_topologicalClosure ⟨_,rfl⟩

/-- The endomorphism of the history group induced by dropping the initial phase. -/
def linearDeflation : d.historyGroup →+ d.historyGroup :=
  (phaseDrop.comp d.historyGroup.subtype).codRestrict _ fun g => by
    apply d.denseRange_historyRotation.induction_on
      (p := fun v => phaseDrop v.val ∈ d.historyGroup) g
    · exact d.historyDirection.range.isClosed_topologicalClosure.preimage
        (continuous_phaseDrop.comp continuous_subtype_val)
    · intro t
      rw [d.coe_historyRotation, d.phaseDrop_direction]
      exact d.historyDirection.range.le_topologicalClosure ⟨_,rfl⟩

theorem continuous_linearInflation (hβ : β ≠ 0) : Continuous (d.linearInflation hβ) :=
  ((continuous_phaseAdvance σ).comp continuous_subtype_val).subtype_mk _

theorem continuous_linearDeflation : Continuous d.linearDeflation :=
  (continuous_phaseDrop.comp continuous_subtype_val).subtype_mk _

theorem linearInflation_rotation (hβ : β ≠ 0) (t : ℝ) :
    d.linearInflation hβ (d.historyRotation t) = d.historyRotation (β*t) :=
  Subtype.ext (d.phaseAdvance_direction hβ t)

theorem linearDeflation_rotation (t : ℝ) :
    d.linearDeflation (d.historyRotation t) = d.historyRotation (t/β) :=
  Subtype.ext (d.phaseDrop_direction t)

/-- The linear part is a homeomorphism on the history rotation group. -/
def linearInflationHomeomorph (hβ : β ≠ 0) : d.historyGroup ≃ₜ d.historyGroup where
  toFun := d.linearInflation hβ
  invFun := d.linearDeflation
  left_inv g := Subtype.ext rfl
  right_inv g := by
    apply d.denseRange_historyRotation.induction_on
      (p := fun v => d.linearInflation hβ (d.linearDeflation v) = v) g
      (isClosed_eq ((d.continuous_linearInflation hβ).comp d.continuous_linearDeflation)
          continuous_id)
    intro t
    rw [d.linearDeflation_rotation, d.linearInflation_rotation]
    congr 1
    field_simp
  continuous_toFun := d.continuous_linearInflation hβ
  continuous_invFun := d.continuous_linearDeflation

/-- The translation term records the full phase of the inflated basepoint. -/
def affineInflation (hβ : β ≠ 0) (o : NativeHistory hp hl) : d.historyGroup ≃ₜ d.historyGroup :=
  (d.linearInflationHomeomorph hβ).trans
    (Homeomorph.addRight (d.historyFactor hβ o (NativeHistory.inflation hp hl o)))

theorem historyFactor_inflation (hβ : β ≠ 0) (o x : NativeHistory hp hl) :
    d.historyFactor hβ o (NativeHistory.inflation hp hl x) =
      d.affineInflation hβ o (d.historyFactor hβ o x) := by
  let A := NativeHistory.inflation hp hl
  have he : d.historyPhases (A x) - d.historyPhases (A o) =
      phaseAdvance σ (d.historyPhases x - d.historyPhases o) := by
    funext n
    cases n with
    | zero =>
      change d.phase (nativeInflation σ β ℓ hp.nonerasing hl (x.val 0)) -
        d.phase (nativeInflation σ β ℓ hp.nonerasing hl (o.val 0)) =
        incidenceTorusMap σ (d.phase (x.val 0) - d.phase (o.val 0))
      rw [map_sub, d.phase_inflation hp hl (o.val 0) (x.val 0)]
      abel
    | succ n => rfl
  apply Subtype.ext
  change d.historyPhases (A x) - d.historyPhases o =
    phaseAdvance σ (d.historyPhases x - d.historyPhases o) +
        (d.historyPhases (A o) - d.historyPhases o)
  rw [← he]
  abel

theorem affineInflation_rotation (hβ : β ≠ 0) (o : NativeHistory hp hl)
    (t : ℝ) (g : d.historyGroup) :
    d.affineInflation hβ o (d.historyRotation t + g) =
      d.historyRotation (β*t) + d.affineInflation hβ o g := by
  change d.linearInflation hβ (_ + _) + _ = _ + (d.linearInflation hβ g + _)
  rw [map_add, d.linearInflation_rotation, add_assoc]

/-- The affine action preserves every Haar measure of this compact group. -/
theorem measurePreserving_affineInflation (hβ : β ≠ 0) (o : NativeHistory hp hl)
    [MeasurableSpace d.historyGroup] [BorelSpace d.historyGroup]
    (μ : Measure d.historyGroup) [Measure.IsAddHaarMeasure μ] :
    MeasurePreserving (d.affineInflation hβ o) μ μ := by
  have hlin : MeasurePreserving (d.linearInflation hβ) μ μ :=
    AddMonoidHom.measurePreserving (d.continuous_linearInflation hβ)
      (d.linearInflationHomeomorph hβ).surjective rfl
  exact (measurePreserving_add_right μ _).comp hlin

end NativeTorusLift
end Papers.pisot.Pisot.Native
