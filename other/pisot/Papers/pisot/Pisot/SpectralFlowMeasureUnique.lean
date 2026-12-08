/- Released under Apache 2.0 license as described in the file LICENSE. -/
module

public import Papers.pisot.Pisot.SpectralFlowMeasure
public import Papers.pisot.Pisot.AlgebraNativeTopology
public import Mathlib.MeasureTheory.Constructions.Polish.Basic

public section

/-! # The shift marginal determines an invariant suspension probability -/

open MeasureTheory Set
open scoped ENNReal

namespace Papers.pisot.Pisot.Native

variable {alphabetCard : ℕ} [AlphabetSize alphabetCard]

noncomputable section

/-- Representatives with the offset in the half-open interval `[0, c)`. -/
abbrev constantRoofStrip (σ : Substitution) (c : ℝ) :=
  {p : Subshift σ × ℝ // p.2 ∈ Ico 0 c}

private def constantRoofStripClass (σ : Substitution) (c : ℝ) :
    constantRoofStrip σ c → Suspension σ (fun _ ↦ c) :=
  fun p ↦ constantRoofClass σ c p.val

/-- Choose the representative of a constant-roof suspension point with height in `[0,c)`. -/
def constantRoofRepresentative (σ : Substitution) (c : ℝ) (hc : 0 < c) :
    Suspension σ (fun _ ↦ c) → constantRoofStrip σ c :=
  Quot.lift (fun p : Subshift σ × ℝ ↦
    ⟨(shiftBy σ (toIcoDiv hc 0 p.2) p.1, toIcoMod hc 0 p.2),
      by simpa only [zero_add] using toIcoMod_mem_Ico hc 0 p.2⟩) (by
    intro p q h
    have hq : q.2 = p.2 - c := h.2
    apply Subtype.ext
    apply Prod.ext
    · change shiftBy σ (toIcoDiv hc 0 p.2) p.1 = shiftBy σ (toIcoDiv hc 0 q.2) q.1
      rw [h.1, hq, toIcoDiv_sub, shift, ← shiftBy_add, sub_add_cancel]
    · change toIcoMod hc 0 p.2 = toIcoMod hc 0 q.2
      rw [hq, toIcoMod_sub])

theorem constantRoofRepresentative_class (σ : Substitution) (c : ℝ) (hc : 0 < c)
    (p : constantRoofStrip σ c) :
    constantRoofRepresentative σ c hc (constantRoofClass σ c p.val) = p := by
  have hp : p.val.2 ∈ Ico 0 (0 + c) := by simpa only [zero_add] using p.property
  have hdiv : toIcoDiv hc 0 p.val.2 = 0 :=
    toIcoDiv_eq_of_sub_zsmul_mem_Ico hc (by simpa only [zero_zsmul, sub_zero] using hp)
  apply Subtype.ext
  change (shiftBy σ (toIcoDiv hc 0 p.val.2) p.val.1, toIcoMod hc 0 p.val.2) = p.val
  rw [hdiv, shiftBy_zero, (toIcoMod_eq_self hc).2 hp, Prod.eta]

private theorem constantRoofStripClass_surjective (σ : Substitution) (c : ℝ) (hc : 0 < c) :
    Function.Surjective (constantRoofStripClass σ c) := by
  intro z
  obtain ⟨x, t, ht, hz⟩ :=
    Papers.pisot.Pisot.Geometry.exists_bounded_suspension_representative σ (fun _ ↦ c)
    hc (fun _ ↦ le_rfl) (fun _ ↦ le_rfl) z
  rcases lt_or_eq_of_le ht.2 with hlt | heq
  · exact ⟨⟨(x, t), ⟨ht.1, hlt⟩⟩, hz⟩
  · refine ⟨⟨(shift σ x, 0), ⟨le_rfl, hc⟩⟩, ?_⟩
    have hstep : constantRoofClass σ c (shift σ x, 0) = constantRoofClass σ c (x, c) := by
      simpa only [zero_add] using (constantRoofClass_add_roof σ c x 0).symm
    rw [heq] at hz
    exact hstep.trans hz

theorem constantRoofClass_representative (σ : Substitution) (c : ℝ) (hc : 0 < c)
    (z : Suspension σ (fun _ ↦ c)) :
    constantRoofClass σ c (constantRoofRepresentative σ c hc z).val = z := by
  obtain ⟨p, rfl⟩ := constantRoofStripClass_surjective σ c hc z
  change constantRoofClass σ c (constantRoofRepresentative σ c hc
    (constantRoofClass σ c p.val)).val = _
  rw [constantRoofRepresentative_class]
  rfl

theorem measurable_constantRoofRepresentative (σ : Substitution) (c : ℝ) (hc : 0 < c) :
    Measurable (constantRoofRepresentative σ c hc) := by
  let : TopologicalSpace.PseudoMetrizableSpace Letter :=
    TopologicalSpace.PseudoMetrizableSpace.of_regularSpace_secondCountableTopology _
  let := TopologicalSpace.metrizableSpaceMetric (ℤ → Letter)
  let : PolishSpace (Subshift σ) := (nativeSubshift_isClosed σ).polishSpace
  let : TopologicalSpace.MetrizableSpace (Suspension σ (fun _ ↦ c)) :=
    metrizableSpace_nativeSuspension σ (fun _ ↦ c) (fun _ ↦ hc)
  have hq : MeasurableEmbedding (constantRoofStripClass σ c) := by
    change MeasurableEmbedding
      (({v : Subshift σ × ℝ | v.2 ∈ Ico 0 c} : Set _).domRestrict (constantRoofClass σ c))
    apply ContinuousOn.measurableEmbedding
    · exact measurableSet_Ico.preimage measurable_snd
    · exact (continuous_constantRoofClass σ c).continuousOn
    · intro p hp q hq heq
      exact congrArg Subtype.val ((constantRoofRepresentative_class σ c hc ⟨p, hp⟩).symm.trans
        ((congrArg (constantRoofRepresentative σ c hc) heq).trans
          (constantRoofRepresentative_class σ c hc ⟨q, hq⟩)))
  have hid : constantRoofStripClass σ c ∘ constantRoofRepresentative σ c hc = id :=
    funext (constantRoofClass_representative σ c hc)
  rw [← hq.measurable_comp_iff, hid]
  exact measurable_id

theorem constantRoofRepresentative_translate_roof (σ : Substitution) (c : ℝ) (hc : 0 < c)
    (z : Suspension σ (fun _ ↦ c)) :
    (constantRoofRepresentative σ c hc (translate σ (fun _ ↦ c) c z)).val =
      (shift σ (constantRoofRepresentative σ c hc z).val.1,
        (constantRoofRepresentative σ c hc z).val.2) := by
  let r := constantRoofRepresentative σ c hc
  let p : constantRoofStrip σ c := ⟨(shift σ (r z).val.1, (r z).val.2), (r z).property⟩
  have hz : translate σ (fun _ ↦ c) c z = constantRoofClass σ c p.val := by
    nth_rw 1 [← constantRoofClass_representative σ c hc z]
    rw [translate_constantRoofClass, constantRoofClass_add_roof]
  rw [hz, constantRoofRepresentative_class]

/-- The symbolic marginal induced by the canonical offset representative. -/
def constantRoofMarginal (σ : Substitution) (c : ℝ) (hc : 0 < c)
    (ν : Measure (Suspension σ (fun _ ↦ c))) : Measure (Subshift σ) :=
  ν.map (fun z ↦ (constantRoofRepresentative σ c hc z).val.1)

theorem shiftInvariantProbability_constantRoofMarginal (σ : Substitution) (c : ℝ) (hc : 0 < c)
    (ν : Measure (Suspension σ (fun _ ↦ c))) (hν : FlowInvariantProbability σ (fun _ ↦ c) ν) :
    ShiftInvariantProbability σ (constantRoofMarginal σ c hc ν) := by
  let := hν.1
  have hm : Measurable (fun z ↦ (constantRoofRepresentative σ c hc z).val.1) :=
    (measurable_subtype_coe.comp (measurable_constantRoofRepresentative σ c hc)).fst
  exact ⟨(Measure.isProbabilityMeasure_map_iff hm.aemeasurable).2 hν.1,
    (hm.measurePreserving ν).of_semiconj (hν.2 c)
      (fun z ↦ congrArg Prod.fst (constantRoofRepresentative_translate_roof σ c hc z))
      (measurable_shiftBy σ 1)⟩

/-- Integrating over one roof interval of the flow recovers normalized product
measure from the shift marginal of any invariant probability. -/
theorem eq_constantRoofMeasure_of_flowInvariantProbability (σ : Substitution) (c : ℝ) (hc : 0 < c)
    (ν : Measure (Suspension σ (fun _ ↦ c))) (hν : FlowInvariantProbability σ (fun _ ↦ c) ν) :
    ν = constantRoofMeasure σ c (constantRoofMarginal σ c hc ν) := by
  let := hν.1
  apply Measure.ext_of_lintegral
  intro f hf
  let q := constantRoofClass σ c
  let r := constantRoofRepresentative σ c hc
  let T := translate σ (fun _ ↦ c)
  let τ : Measure ℝ := volume.restrict (Ioc 0 c)
  let U (z : Suspension σ (fun _ ↦ c)) := ∫⁻ t in Ioc (r z).val.2 c, f (q ((r z).val.1, t))
  let V (z : Suspension σ (fun _ ↦ c)) := ∫⁻ t in Ioc 0 (r z).val.2, f (q ((r z).val.1, t))
  have hr := measurable_subtype_coe.comp (measurable_constantRoofRepresentative σ c hc)
  have hq := (continuous_constantRoofClass σ c).measurable
  have hV : Measurable V := by
    let S : Set (Suspension σ (fun _ ↦ c) × ℝ) := {p | p.2 ∈ Ioc 0 (r p.1).val.2}
    have hS : MeasurableSet S := (measurableSet_lt measurable_const measurable_snd).inter
      (measurableSet_le measurable_snd (hr.snd.comp measurable_fst))
    have hF : Measurable (fun p : Suspension σ (fun _ ↦ c) × ℝ ↦
        f (q ((r p.1).val.1, p.2))) :=
      hf.comp (hq.comp ((hr.fst.comp measurable_fst).prodMk measurable_snd))
    have hI := (hF.indicator hS).lintegral_prod_right' (ν := (volume : Measure ℝ))
    convert hI using 1
    funext z
    rw [show (fun t ↦ S.indicator (fun p ↦ f (q ((r p.1).val.1, p.2))) (z, t)) =
        (Ioc 0 (r z).val.2).indicator (fun t ↦ f (q ((r z).val.1, t))) from rfl,
      lintegral_indicator measurableSet_Ioc]
  have hsplit (z : Suspension σ (fun _ ↦ c)) :
      (∫⁻ t, f (T t z) ∂τ) = U z + V (T c z) := by
    have he := lintegral_constantRoof_split σ c f (r z).val.1
      (r z).property.1 (r z).property.2.le
    change (∫⁻ t in Ioc 0 c, f (T t (q ((r z).val.1, (r z).val.2)))) = _ at he
    have hrep : q (r z).val = z := constantRoofClass_representative σ c hc z
    rw [Prod.eta, hrep] at he
    simpa only [U, V, T, q, r, constantRoofRepresentative_translate_roof] using he
  have hwhole (z : Suspension σ (fun _ ↦ c)) :
      U z + V z = ∫⁻ t, f (q ((r z).val.1, t)) ∂τ := by
    change _ = ∫⁻ t in Ioc 0 c, f (q ((r z).val.1, t))
    rw [← Ioc_union_Ioc_eq_Ioc (r z).property.1 (r z).property.2.le,
      lintegral_union measurableSet_Ioc (Ioc_disjoint_Ioc_of_le le_rfl)]
    exact add_comm _ _
  have hF : Measurable (fun p : Suspension σ (fun _ ↦ c) × ℝ ↦ f (T p.2 p.1)) :=
    hf.comp ((Papers.pisot.Pisot.Geometry.nativeSuspensionFlow σ (fun _ ↦ c)).continuous
      continuous_snd continuous_fst).measurable
  have hτ : τ univ = ENNReal.ofReal c := by
    simp [τ, Real.volume_Ioc]
  have horbit : (∫⁻ z, (∫⁻ t, f (T t z) ∂τ) ∂ν) = ENNReal.ofReal c * ∫⁻ z, f z ∂ν := by
    rw [lintegral_lintegral_swap (f := fun z t ↦ f (T t z)) hF.aemeasurable]
    calc
      _ = ∫⁻ t, (∫⁻ z, f z ∂ν) ∂τ := by
        apply lintegral_congr
        intro t
        exact (hν.2 t).lintegral_comp hf
      _ = _ := by rw [lintegral_const, hτ, mul_comm]
  have havg : (∫⁻ z, (∫⁻ t, f (q ((r z).val.1, t)) ∂τ) ∂ν) =
      ENNReal.ofReal c * ∫⁻ z, f z ∂ν := by
    rw [← horbit]
    simp_rw [hsplit, ← hwhole]
    have hVT : Measurable (fun z ↦ V (T c z)) := hV.comp (hν.2 c).measurable
    have hvEq : (∫⁻ z, V (T c z) ∂ν) = ∫⁻ z, V z ∂ν := (hν.2 c).lintegral_comp hV
    rw [lintegral_add_right _ hV, lintegral_add_right _ hVT, hvEq]
  have hbase : Measurable (fun x : Subshift σ ↦ ∫⁻ t, f (q (x, t)) ∂τ) :=
    (hf.comp hq).lintegral_prod_right'
  rw [lintegral_constantRoofMeasure σ c _ hf, constantRoofMarginal]
  change _ = ENNReal.ofReal c⁻¹ * (∫⁻ x, (∫⁻ t, f (q (x, t)) ∂τ) ∂ν.map (fun z ↦ (r z).val.1))
  have hbaseMap : Measurable (fun z ↦ (r z).val.1) := hr.fst
  rw [lintegral_map hbase hbaseMap, havg, ← mul_assoc,
    ← ENNReal.ofReal_mul (inv_nonneg.mpr hc.le), inv_mul_cancel₀ hc.ne',
    ENNReal.ofReal_one, one_mul]

/-- A positive constant-roof suspension over a uniquely ergodic shift has a
unique flow-invariant probability. -/
theorem existsUnique_flowInvariantProbability_constantRoof (σ : Substitution) (c : ℝ) (hc : 0 < c)
    (h : ∃! μ, ShiftInvariantProbability σ μ) :
    ∃! ν, FlowInvariantProbability σ (fun _ ↦ c) ν := by
  obtain ⟨μ, hμ, huniq⟩ := h
  refine ⟨constantRoofMeasure σ c μ, flowInvariantProbability_constantRoofMeasure σ c hc μ hμ,
    fun ν hν ↦ ?_⟩
  rw [eq_constantRoofMeasure_of_flowInvariantProbability σ c hc ν hν,
    huniq _ (shiftInvariantProbability_constantRoofMarginal σ c hc ν hν)]


end

end Papers.pisot.Pisot.Native
