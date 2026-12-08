/- Released under Apache 2.0 license as described in the file LICENSE. -/
module

public import Papers.pisot.Pisot.MefHistory
public import Papers.pisot.Pisot.NativeTorusPhase

public section

/-! # The compact rotation of full ancestor phases

The phase group is the closure of the explicitly scaled physical direction
in the countable product of native tori. Choosing a base history sets the
origin in the phase image. -/

noncomputable section
open Set Function
open scoped Matrix BigOperators
namespace Papers.pisot.Pisot.Native

variable {alphabetCard : ℕ} [AlphabetSize alphabetCard]

/-- The space of sequences of native torus phases indexed by the inflation level. -/
abbrev NativePhaseProduct := ℕ → NativePhaseTorus

namespace NativeTorusLift

variable {σ : Substitution} {β : ℝ} {ℓ : Letter → ℝ}
    (d : NativeTorusLift σ β ℓ) {hp : IsPrimitive σ} {hl : IsPerronLength σ β ℓ}

/-- Physical displacement in the unscaled torus. -/
@[expose] def phaseDirection : ℝ →+ NativePhaseTorus where
  toFun t i := ((t / (ℓ ⬝ᵥ d.frequency) * d.frequency i : ℝ) : AddCircle (1 : ℝ))
  map_zero' := by ext i; simp
  map_add' s t := by ext i; simp [add_div, add_mul]

theorem continuous_phaseDirection : Continuous d.phaseDirection :=
  continuous_pi fun i => (AddCircle.continuous_mk' (1 : ℝ)).comp
    ((continuous_id.div_const (ℓ ⬝ᵥ d.frequency)).mul_const (d.frequency i))

/-- The n-th component measures the physical time in the n-th ancestor. -/
@[expose] def historyDirection : ℝ →+ NativePhaseProduct where
  toFun t n := d.phaseDirection (t / β^n)
  map_zero' := by ext n i; simp
  map_add' s t := by ext n i; simp [add_div]

theorem continuous_historyDirection : Continuous d.historyDirection :=
  continuous_pi fun n => d.continuous_phaseDirection.comp (continuous_id.div_const (β^n))

/-- The compact additive group of displacements of full phase histories. -/
@[expose] def historyGroup : AddSubgroup NativePhaseProduct :=
  d.historyDirection.range.topologicalClosure

instance : CompactSpace d.historyGroup :=
  isCompact_iff_compactSpace.mp d.historyDirection.range.isClosed_topologicalClosure.isCompact

instance : TopologicalSpace.MetrizableSpace d.historyGroup :=
  Topology.IsEmbedding.subtypeVal.metrizableSpace

/-- The physical rotation with its codomain restricted to its orbit closure. -/
@[expose] def historyRotation : ℝ →+ d.historyGroup :=
  d.historyDirection.codRestrict _ fun t =>
    d.historyDirection.range.le_topologicalClosure (show d.historyDirection t ∈
      d.historyDirection.range from ⟨t,rfl⟩)

@[simp] theorem coe_historyRotation (t : ℝ) : (d.historyRotation t).val =
    d.historyDirection t := rfl

theorem continuous_historyRotation : Continuous d.historyRotation :=
  d.continuous_historyDirection.subtype_mk _

theorem denseRange_historyRotation : DenseRange d.historyRotation := by
  apply Subtype.dense_iff.mpr
  rw [← range_comp]
  exact Subset.rfl

/-- The real flow on the history group given by adding the rotation at time `t`. -/
@[expose] def historyRotationFlow : Flow ℝ d.historyGroup where
  toFun t g := d.historyRotation t + g
  cont' := (d.continuous_historyRotation.comp continuous_fst).add continuous_snd
  map_add' s t g := by rw [map_add, add_assoc]
  map_zero' g := by rw [map_zero, zero_add]

/-- The torus phase of every coordinate of an actual native history. -/
@[expose] def historyPhases (x : NativeHistory hp hl) : NativePhaseProduct :=
  fun n => d.phase (x.val n)

theorem continuous_historyPhases : Continuous (d.historyPhases (hp := hp) (hl := hl)) :=
  continuous_pi fun n => d.continuous_phase.comp (NativeHistory.continuous_level n)

theorem historyPhases_flow (hβ : β ≠ 0) (t : ℝ) (x : NativeHistory hp hl) :
    d.historyPhases (NativeHistory.flow hp hl hβ t x) = d.historyPhases x + d.historyDirection t :=
  funext fun n => d.phase_translate _ (x.val n)

theorem historyPhases_sub_mem (hβ : β ≠ 0) (o x : NativeHistory hp hl) :
    d.historyPhases x - d.historyPhases o ∈ d.historyGroup := by
  apply (NativeHistory.denseRange_flow hp hl hβ o).induction_on
    (p := fun y => d.historyPhases y - d.historyPhases o ∈ d.historyGroup) x
  · exact d.historyDirection.range.isClosed_topologicalClosure.preimage
      (d.continuous_historyPhases.sub continuous_const)
  · intro t
    rw [d.historyPhases_flow, add_sub_cancel_left]
    exact d.historyDirection.range.le_topologicalClosure ⟨t,rfl⟩

/-- A full phase based at o with values in the group of physical rotations. -/
@[expose] def historyFactor (hβ : β ≠ 0) (o : NativeHistory hp hl) :
    C(NativeHistory hp hl, d.historyGroup) where
  toFun x := ⟨d.historyPhases x - d.historyPhases o, d.historyPhases_sub_mem hβ o x⟩
  continuous_toFun := (d.continuous_historyPhases.sub continuous_const).subtype_mk _

@[simp] theorem historyFactor_base (hβ : β ≠ 0) (o : NativeHistory hp hl) :
    d.historyFactor hβ o o = 0 := Subtype.ext (sub_self _)

theorem historyFactor_flow (hβ : β ≠ 0) (o : NativeHistory hp hl) (t : ℝ)
    (x : NativeHistory hp hl) :
    d.historyFactor hβ o (NativeHistory.flow hp hl hβ t x) =
      d.historyRotation t + d.historyFactor hβ o x := by
  apply Subtype.ext
  change d.historyPhases _ - d.historyPhases o = d.historyDirection t + (_ - _)
  rw [d.historyPhases_flow]
  abel

theorem historyFactor_surjective (hβ : β ≠ 0) (o : NativeHistory hp hl) :
    Surjective (d.historyFactor hβ o) := by
  intro g
  apply d.denseRange_historyRotation.induction_on
    (p := fun b => b ∈ range (d.historyFactor hβ o)) g
    (isCompact_range (d.historyFactor hβ o).continuous).isClosed
  intro t
  exact ⟨NativeHistory.flow hp hl hβ t o, by simp [d.historyFactor_flow]⟩

theorem historyFactor_eq_iff (hβ : β ≠ 0) (o x y : NativeHistory hp hl) :
    d.historyFactor hβ o x = d.historyFactor hβ o y ↔ ∀ n, d.phase (x.val n) =
        d.phase (y.val n) := by
  change (⟨_,_⟩ : d.historyGroup) = ⟨_,_⟩ ↔ _
  rw [Subtype.ext_iff]
  change d.historyPhases x - d.historyPhases o = d.historyPhases y - d.historyPhases o ↔ _
  rw [sub_left_inj]
  exact funext_iff

end NativeTorusLift
end Papers.pisot.Pisot.Native
