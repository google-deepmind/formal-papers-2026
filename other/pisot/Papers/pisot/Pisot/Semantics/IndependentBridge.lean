/- Released under Apache 2.0 license as described in the file LICENSE. -/
module

public import Papers.pisot.Pisot.Semantics.IndependentPisot
public import Papers.pisot.Pisot.Target

import Papers.pisot.Pisot.Semantics.IndependentStrip
import Papers.pisot.Pisot.FullConjecture
import Papers.pisot.Pisot.FinalSpectralTransport

public section

noncomputable section

open MeasureTheory Function Set

namespace Papers.pisot.Pisot.Independent.Bridge

open Papers.pisot.Pisot.Native Papers.pisot.Pisot.Geometry Papers.pisot.Pisot.SpectralTransport
variable {alphabetCard : ℕ} [A : AlphabetSize alphabetCard]

theorem physical_from_native (s : Substitution) (ell : Letter → ℝ)
    (hp : ∀ i, 0 < ell i) (hs : TilingPurePoint s ell) : Papers.pisot.Pisot.Independent.physical s
        ell := by
  let e := stripEquiv s ell hp
  let F (t : ℝ) (y : NativeStrip s ell) := e.symm (translate s ell t (e y))
  obtain ⟨nu, hnu, hu, hd⟩ := hs
  let _ : IsProbabilityMeasure nu := hnu.1
  let mu := nu.map e.symm
  have hback : MeasurePreserving e.symm nu mu := e.symm.measurable.measurePreserving nu
  have hforw : MeasurePreserving e mu nu := MeasurePreserving.symm e.symm hback
  have ht (t : ℝ) : MeasurePreserving (F t) mu mu :=
    hback.comp ((hnu.2 t).comp hforw)
  have hita : Papers.pisot.Pisot.Independent.flowProbability F mu :=
    ⟨inferInstanceAs (IsProbabilityMeasure (nu.map e.symm)), ht⟩
  have huniq (m : Measure (NativeStrip s ell))
      (hinv : Papers.pisot.Pisot.Independent.flowProbability F m) :
      m = mu := by
    let _ : IsProbabilityMeasure m := hinv.1
    have hme := e.measurable.measurePreserving m
    have inh : FlowInvariantProbability s ell (m.map e) :=
      ⟨inferInstanceAs (IsProbabilityMeasure (m.map e)), fun t =>
        hme.of_semiconj (hinv.2 t) (fun y => e.apply_symm_apply _)
          (measurable_translate s ell t)⟩
    have hpush := hu (m.map e) inh
    have hid : (e.symm : Suspension s ell → NativeStrip s ell) ∘ e = id :=
      funext (fun y => e.symm_apply_apply y)
    calc
      m = (m.map e).map e.symm := by
        rw [Measure.map_map e.symm.measurable e.measurable, hid, Measure.map_id]
      _ = mu := congrArg (fun v : Measure (Suspension s ell) => v.map e.symm) hpush
  have hspan :=
    dense_eigenfunctions_factor (T := translate s ell) (S := F)
      Papers.pisot.Pisot.SpectralTransport.phase hback hnu.2 ht
      (fun t => pull_surjective_of_inverse (ht t) (ht (-t)) (fun y => by
        dsimp [F]
        rw [e.apply_symm_apply, ← translate_add, neg_add_cancel, translate_zero,
            e.symm_apply_apply]))
      (fun t => ae_of_all _ (fun x => by
        change e.symm (translate s ell t x) = e.symm (translate s ell t (e (e.symm x)))
        rw [e.apply_symm_apply])) hd
  have hspec : Papers.pisot.Pisot.Independent.flowPure F mu := by
    apply hspan.mono
    apply Submodule.span_mono
    rintro f ⟨_, w, hw⟩
    refine ⟨w/(2*Real.pi), fun t => ?_⟩
    rw [osc_angular]
    exact hw t
  unfold Papers.pisot.Pisot.Independent.physical Papers.pisot.Pisot.Independent.physicalMotion
      Papers.pisot.Pisot.Independent.Strip
    Papers.pisot.Pisot.Independent.Seq
  rw [seq_predicate_eq s]
  exact ⟨F, (fun t y => strip_motion s ell hp t y),
    ⟨mu, hita, huniq⟩, (fun m hm => huniq m hm ▸ hspec)⟩

omit A in
theorem independent_target : Papers.pisot.Pisot.Independent.Target := by
  intro d hd s theta _ hprim hpis
  let _ : AlphabetSize d := ⟨hd⟩
  have hp := (prim_eq s).mp hprim
  have hP := (algebraic_eq s theta).mp hpis
  obtain ⟨hs, ⟨ell, he⟩, hall⟩ := native_irreducible_pisot s theta hp hP
  refine ⟨symbolic_from_native s hs, ⟨ell, (nativeLength_eq s theta ell).mpr he⟩, ?_⟩
  intro ell' hell'
  exact physical_from_native s ell' hell'.1 (hall ell' ((nativeLength_eq s theta ell').mp hell'))


end Papers.pisot.Pisot.Independent.Bridge
