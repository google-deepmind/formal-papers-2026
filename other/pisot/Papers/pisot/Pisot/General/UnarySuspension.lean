/- Released under Apache 2.0 license as described in the file LICENSE. -/
module

public import Mathlib.Topology.Instances.AddCircle.Real
public import Papers.pisot.Pisot.TargetDynamics

public section

noncomputable section
open MeasureTheory Function Set

namespace Papers.pisot.Pisot.Native


variable {alphabetCard : ℕ} [AlphabetSize alphabetCard] {σ : Substitution}

theorem unary_shift_spectrum (o : Subshift σ) [Subsingleton (Subshift σ)] :
    SymbolicPurePoint σ := by
  let μ : Measure (Subshift σ) := Measure.dirac o
  have hshift : shift σ = id := funext fun _ => Subsingleton.elim _ _
  refine ⟨μ, ⟨by dsimp [μ]; infer_instance, by rw [hshift]; exact MeasurePreserving.id _⟩, ?_, ?_⟩
  · rintro ν ⟨hν,_⟩
    let : IsProbabilityMeasure ν := hν
    let : IsProbabilityMeasure μ := by dsimp [μ]; infer_instance
    apply Measure.ext
    intro s _
    by_cases ho : o ∈ s
    · have hs : s = univ := Set.eq_univ_of_forall (fun y => (Subsingleton.elim o y) ▸ ho)
      simp [hs]
    · have hs : s = ∅ := Set.eq_empty_iff_forall_notMem.mpr (fun y => (Subsingleton.elim o y) ▸ ho)
      simp [hs]
  · have htop : Submodule.span ℂ (ShiftEigenfunctions σ μ) = ⊤ := by
      apply top_unique
      intro f _
      by_cases hf : f = 0
      · rw [hf]; exact Submodule.zero_mem _
      · apply Submodule.subset_span
        exact ⟨hf, 1, norm_one, ae_of_all _ (fun x => by simp [hshift])⟩
    rw [htop]
    exact dense_univ

/-- Identify the suspension of a singleton subshift with the circle of its roof length. -/
def unaryCircleEquiv (o : Subshift σ) [Subsingleton (Subshift σ)] (ℓ : Letter → ℝ) :
    Suspension σ ℓ ≃ₜ AddCircle (roof ℓ o) := by
  let c := roof ℓ o
  let p : ℝ → Suspension σ ℓ := fun s => Quot.mk (roofRelation σ ℓ) (o,s)
  have hp : Periodic p c := by
    intro t
    apply Quot.sound
    exact ⟨Subsingleton.elim _ _, by simp [c]⟩
  let q : Suspension σ ℓ → AddCircle c := Quot.lift
    (fun v : Subshift σ × ℝ => (v.2 : AddCircle c)) (by
      intro v w h
      have hr : roof ℓ v.1 = c := congrArg (roof ℓ) (Subsingleton.elim _ o)
      rw [h.2, hr, AddCircle.coe_sub, AddCircle.coe_period, sub_zero])
  have hpc : Continuous p := (continuous_coinduced_rng : Continuous
      (Quot.mk (roofRelation σ ℓ) : Subshift σ × ℝ → Suspension σ ℓ)).comp
      (continuous_const.prodMk continuous_id)
  refine
    { toFun := q
      invFun := hp.lift
      left_inv := ?_
      right_inv := ?_
      continuous_toFun := ?_
      continuous_invFun := ?_ }
  · intro z
    induction z using Quot.ind with
    | _ v =>
      change hp.lift (v.2 : AddCircle c) = Quot.mk (roofRelation σ ℓ) v
      rw [Periodic.lift_coe]
      exact congrArg (Quot.mk _) (Prod.ext (Subsingleton.elim _ _) rfl)
  · intro z
    induction z using QuotientAddGroup.induction_on with
    | _ t => rfl
  · apply continuous_coinduced_dom.mpr
    exact (AddCircle.continuous_mk' c).comp continuous_snd
  · apply continuous_coinduced_dom.mpr
    exact hpc

theorem unaryCircleEquiv_motion (o : Subshift σ) [Subsingleton (Subshift σ)] (ℓ : Letter → ℝ)
    (t : ℝ) (z : Suspension σ ℓ) :
    unaryCircleEquiv o ℓ (translate σ ℓ t z) =
      (t : AddCircle (roof ℓ o)) + unaryCircleEquiv o ℓ z := by
  induction z using Quot.ind with
  | _ v =>
    change ((v.2+t : ℝ) : AddCircle (roof ℓ o)) = (t : AddCircle (roof ℓ o)) + v.2
    rw [AddCircle.coe_add, add_comm]

end Papers.pisot.Pisot.Native
