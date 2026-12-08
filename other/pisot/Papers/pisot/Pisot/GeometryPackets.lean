/- Released under Apache 2.0 license as described in the file LICENSE. -/
module

public import Papers.pisot.Pisot.Geometry
public import Mathlib.Dynamics.Ergodic.MeasurePreserving

public section

/-!
# Invariant probabilities on same-phase pairs

The phase projection from the fiber product intertwines the two flows. When
the phase has a unique invariant probability, any relation satisfied by all
pairs over almost every phase holds almost surely for every invariant pair
probability. For unordered complete packets over a regular phase the relation
of interest is equality.
-/

open Filter MeasureTheory Set
open scoped Topology

namespace Papers.pisot.Pisot.Geometry

noncomputable section

variable {K G : Type*} [TopologicalSpace K] [TopologicalSpace G]

/-- The fiber product of a phase map with itself. -/
@[expose] def samePhasePairs (p : C(K, G)) : Set (K × K) := {w | p w.1 = p w.2}

theorem isClosed_samePhasePairs [T2Space G] (p : C(K, G)) : IsClosed (samePhasePairs p) :=
  isClosed_eq (p.continuous.comp continuous_fst) (p.continuous.comp continuous_snd)

/-- The common phase of an ordered pair in the fiber product. -/
def pairPhase (p : C(K, G)) : C(samePhasePairs p, G) :=
  ⟨fun w ↦ p w.val.1, p.continuous.comp (continuous_fst.comp continuous_subtype_val)⟩

/-- Simultaneous translation of two points with equal phase. -/
@[expose]
def samePhaseFlow (p : C(K, G)) (φ : Flow ℝ K) (ψ : Flow ℝ G)
    (hp : ∀ t, Function.Semiconj p (φ t) (ψ t)) : Flow ℝ (samePhasePairs p) where
  toFun t w := ⟨(φ t w.val.1, φ t w.val.2),
    (hp t _).trans ((congrArg (ψ t) w.property).trans (hp t _).symm)⟩
  cont' := by
    apply Continuous.subtype_mk
    exact (φ.continuous continuous_fst (continuous_subtype_val.comp continuous_snd).fst).prodMk
      (φ.continuous continuous_fst (continuous_subtype_val.comp continuous_snd).snd)
  map_add' s t w := Subtype.ext (Prod.ext (φ.map_add s t w.val.1) (φ.map_add s t w.val.2))
  map_zero' w := Subtype.ext (Prod.ext (φ.map_zero_apply w.val.1) (φ.map_zero_apply w.val.2))

theorem pairPhase_semiconj (p : C(K, G)) (φ : Flow ℝ K) (ψ : Flow ℝ G)
    (hp : ∀ t, Function.Semiconj p (φ t) (ψ t)) (t : ℝ) :
    Function.Semiconj (pairPhase p) (samePhaseFlow p φ ψ hp t) (ψ t) :=
  fun w ↦ hp t w.val.1

variable [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K]
  [MeasurableSpace G] [BorelSpace G]

/-- Lift an almost-sure fiber relation from the unique invariant phase
probability to every invariant probability on the pair flow. -/
theorem ae_relation_samePhasePairs (p : C(K, G)) (φ : Flow ℝ K) (ψ : Flow ℝ G)
    (hp : ∀ t, Function.Semiconj p (φ t) (ψ t)) (m : ProbabilityMeasure G)
    (hunique : ∀ ν : ProbabilityMeasure G,
      (∀ t : ℝ, MeasurePreserving (ψ t) (ν : Measure G) ν) → ν = m)
    {R : K → K → Prop} (hregular : ∀ᵐ g ∂(m : Measure G),
      ∀ a b : K, p a = g → p b = g → R a b)
    (μ : ProbabilityMeasure (samePhasePairs p))
    (hinv : ∀ t : ℝ, MeasurePreserving (samePhaseFlow p φ ψ hp t)
      (μ : Measure (samePhasePairs p)) μ) :
    ∀ᵐ w ∂(μ : Measure (samePhasePairs p)), R w.val.1 w.val.2 := by
  let π := pairPhase p
  let ν := μ.map π
  have hπ : MeasurePreserving π (μ : Measure (samePhasePairs p)) (ν : Measure G) :=
    ⟨π.continuous.measurable, rfl⟩
  have hν : ν = m := hunique ν (fun t ↦ hπ.of_semiconj (hinv t)
    (pairPhase_semiconj p φ ψ hp t) (ψ.continuous_toFun t).measurable)
  have hpush : ∀ᵐ g ∂((μ : Measure (samePhasePairs p)).map π),
      ∀ a b : K, p a = g → p b = g → R a b := by
    rw [hπ.map_eq, hν]
    exact hregular
  filter_upwards [ae_of_ae_map π.continuous.measurable.aemeasurable hpush] with w hw
  exact hw w.val.1 w.val.2 rfl w.property.symm

/-- Uniform occupation for a closed pair event which never occurs for pairs
satisfying the almost-sure regular-fiber relation. -/
theorem uniform_samePhasePairs_occupation [CompactSpace K] [TopologicalSpace.MetrizableSpace K]
    [T2Space G] (p : C(K, G)) (φ : Flow ℝ K) (ψ : Flow ℝ G)
    (hp : ∀ t, Function.Semiconj p (φ t) (ψ t)) (m : ProbabilityMeasure G)
    (hunique : ∀ ν : ProbabilityMeasure G,
      (∀ t : ℝ, MeasurePreserving (ψ t) (ν : Measure G) ν) → ν = m)
    {R : K → K → Prop} (hregular : ∀ᵐ g ∂(m : Measure G),
      ∀ a b : K, p a = g → p b = g → R a b)
    {B : Set (samePhasePairs p)} (hB : IsClosed B)
    (hexcl : ∀ w ∈ B, ¬R w.val.1 w.val.2) {ε : ℝ} (hε : 0 < ε) :
    ∃ L₀ : ℝ, 0 < L₀ ∧ ∀ L ≥ L₀, ∀ w : samePhasePairs p,
      L⁻¹ * (∫ t in 0..L, B.indicator (fun _ ↦ (1 : ℝ))
        (samePhaseFlow p φ ψ hp t w)) ≤ ε := by
  let : CompactSpace (samePhasePairs p) :=
    isCompact_iff_compactSpace.mp (isClosed_samePhasePairs p).isCompact
  apply uniform_orbit_occupation (samePhaseFlow p φ ψ hp) hB _ hε
  intro μ hinv
  have hrel := ae_relation_samePhasePairs p φ ψ hp m hunique hregular μ hinv
  have hev : ∀ᵐ w ∂(μ : Measure (samePhasePairs p)), w ∉ B :=
    hrel.mono (fun w hw hwB ↦ hexcl w hwB hw)
  simpa only [ae_iff, not_not, ofPred_mem_eq] using hev


end

end Papers.pisot.Pisot.Geometry
