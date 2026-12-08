/- Released under Apache 2.0 license as described in the file LICENSE. -/
module

public import Papers.pisot.Pisot.GeometryNativeFlow
public import Papers.pisot.Pisot.SpectralSuspension
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Algebra.Order.ToIntervalMod

public section

/-! # Invariant probability on a suspension with constant roof -/

open MeasureTheory Set
open scoped ENNReal

namespace Papers.pisot.Pisot.Native

variable {alphabetCard : ℕ} [AlphabetSize alphabetCard]

noncomputable section

/-- The class of a symbolic sequence and an offset in the constant-roof suspension. -/
abbrev constantRoofClass (σ : Substitution) (c : ℝ) (p : Subshift σ × ℝ) :
    Suspension σ (fun _ ↦ c) := Quot.mk (roofRelation σ (fun _ ↦ c)) p

theorem continuous_constantRoofClass (σ : Substitution) (c : ℝ) :
    Continuous (constantRoofClass σ c) := continuous_quot_mk

theorem constantRoofClass_add_roof (σ : Substitution) (c : ℝ) (x : Subshift σ) (t : ℝ) :
    constantRoofClass σ c (x, t + c) = constantRoofClass σ c (shift σ x, t) :=
  Quot.sound ⟨rfl, by change t = t + c - c; ring⟩

theorem translate_constantRoofClass (σ : Substitution) (c t : ℝ) (p : Subshift σ × ℝ) :
    translate σ (fun _ ↦ c) t (constantRoofClass σ c p) =
      constantRoofClass σ c (p.1, p.2 + t) := rfl

/-- Normalized product measure, projected from one full roof interval. -/
def constantRoofMeasure (σ : Substitution) (c : ℝ) (μ : Measure (Subshift σ)) :
    Measure (Suspension σ (fun _ ↦ c)) :=
  ENNReal.ofReal c⁻¹ • (μ.prod (volume.restrict (Ioc 0 c))).map (constantRoofClass σ c)

theorem lintegral_constantRoofMeasure (σ : Substitution) (c : ℝ) (μ : Measure (Subshift σ))
    {f : Suspension σ (fun _ ↦ c) → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ z, f z ∂constantRoofMeasure σ c μ) =
      ENNReal.ofReal c⁻¹ * (∫⁻ x, (∫⁻ t in Ioc 0 c, f (constantRoofClass σ c (x, t))) ∂μ) := by
  rw [constantRoofMeasure, lintegral_smul_measure,
    lintegral_map hf (continuous_constantRoofClass σ c).measurable,
    lintegral_prod (fun p ↦ f (constantRoofClass σ c p))
      (hf.comp (continuous_constantRoofClass σ c).measurable).aemeasurable,
    smul_eq_mul]

theorem isProbabilityMeasure_constantRoofMeasure (σ : Substitution) (c : ℝ) (hc : 0 < c)
    (μ : Measure (Subshift σ)) [IsProbabilityMeasure μ] :
    IsProbabilityMeasure (constantRoofMeasure σ c μ) := by
  constructor
  rw [← lintegral_one, lintegral_constantRoofMeasure σ c μ measurable_const]
  simp only [lintegral_const, Measure.restrict_apply_univ, Real.volume_Ioc, sub_zero,
    measure_univ, mul_one, one_mul]
  rw [← ENNReal.ofReal_mul (inv_nonneg.mpr hc.le), inv_mul_cancel₀ hc.ne', ENNReal.ofReal_one]

omit [AlphabetSize alphabetCard] in
private theorem lintegral_Ioc_add (f : ℝ → ℝ≥0∞) (a b t : ℝ) :
    (∫⁻ s in Ioc a b, f (s + t)) = ∫⁻ s in Ioc (a + t) (b + t), f s := by
  rw [← image_add_const_Ioc]
  exact (measurePreserving_add_right volume t).setLIntegral_comp_emb
    (MeasurableEquiv.addRight t).measurableEmbedding f _

/-- During one full roof interval, the orbit crosses one roof edge. -/
theorem lintegral_constantRoof_split (σ : Substitution) (c : ℝ)
    (f : Suspension σ (fun _ ↦ c) → ℝ≥0∞) (x : Subshift σ) {s : ℝ}
    (hs : 0 ≤ s) (hsc : s ≤ c) :
    (∫⁻ t in Ioc 0 c, f (translate σ (fun _ ↦ c) t (constantRoofClass σ c (x, s)))) =
      (∫⁻ t in Ioc s c, f (constantRoofClass σ c (x, t))) +
        ∫⁻ t in Ioc 0 s, f (constantRoofClass σ c (shift σ x, t)) := by
  have hs' : c ≤ c + s := le_add_of_nonneg_right hs
  simp only [translate_constantRoofClass, add_comm s]
  rw [lintegral_Ioc_add (fun t ↦ f (constantRoofClass σ c (x, t))), zero_add,
    ← Ioc_union_Ioc_eq_Ioc hsc hs',
    lintegral_union measurableSet_Ioc (Ioc_disjoint_Ioc_of_le le_rfl)]
  have hlast := lintegral_Ioc_add (fun t ↦ f (constantRoofClass σ c (x, t))) 0 s c
  rw [zero_add, add_comm s c] at hlast
  rw [← hlast]
  simp only [constantRoofClass_add_roof]

private theorem measurePreserving_constantRoofMeasure_short (σ : Substitution) (c : ℝ)
    (μ : Measure (Subshift σ)) (hμ : MeasurePreserving (shift σ) μ μ)
    {t : ℝ} (ht : 0 ≤ t) (htc : t ≤ c) :
    MeasurePreserving (translate σ (fun _ ↦ c) t) (constantRoofMeasure σ c μ)
      (constantRoofMeasure σ c μ) := by
  have hm := measurable_translate σ (fun _ ↦ c) t
  refine ⟨hm, Measure.ext_of_lintegral _ fun f hf ↦ ?_⟩
  rw [lintegral_map hf hm,
    lintegral_constantRoofMeasure σ c μ
      (show Measurable (fun z ↦ f (translate σ _ t z)) from hf.comp hm),
    lintegral_constantRoofMeasure σ c μ hf]
  congr 1
  let a (x : Subshift σ) := ∫⁻ s in Ioc t c, f (constantRoofClass σ c (x, s))
  let b (x : Subshift σ) := ∫⁻ s in Ioc 0 t, f (constantRoofClass σ c (x, s))
  have ha : Measurable a :=
    (hf.comp (continuous_constantRoofClass σ c).measurable).lintegral_prod_right'
  have hb : Measurable b :=
    (hf.comp (continuous_constantRoofClass σ c).measurable).lintegral_prod_right'
  calc
    _ = ∫⁻ x, a x + b (shift σ x) ∂μ := by
      apply lintegral_congr
      intro x
      simpa only [translate_constantRoofClass, add_comm t] using
        lintegral_constantRoof_split σ c f x ht htc
    _ = (∫⁻ x, a x ∂μ) + ∫⁻ x, b (shift σ x) ∂μ := lintegral_add_left ha _
    _ = ∫⁻ x, b x + a x ∂μ := by
      rw [hμ.lintegral_comp hb, lintegral_add_left hb, add_comm]
    _ = _ := by
      apply lintegral_congr
      intro x
      rw [← Ioc_union_Ioc_eq_Ioc ht htc,
        lintegral_union measurableSet_Ioc (Ioc_disjoint_Ioc_of_le le_rfl)]

/-- The normalized product of a shift-invariant probability and one roof
interval gives an invariant probability for every real translation. -/
theorem flowInvariantProbability_constantRoofMeasure (σ : Substitution) (c : ℝ) (hc : 0 < c)
    (μ : Measure (Subshift σ)) (hμ : ShiftInvariantProbability σ μ) :
    FlowInvariantProbability σ (fun _ ↦ c) (constantRoofMeasure σ c μ) := by
  let := hμ.1
  refine ⟨isProbabilityMeasure_constantRoofMeasure σ c hc μ, ?_⟩
  let ν := constantRoofMeasure σ c μ
  let T := translate σ (fun _ ↦ c)
  let G : AddSubgroup ℝ :=
    { carrier := {t | MeasurePreserving (T t) ν ν}
      zero_mem' := by
        change MeasurePreserving (T 0) ν ν
        simpa only [show T 0 = id from funext (translate_zero σ _)] using
          MeasurePreserving.id ν
      add_mem' := fun {s t} hs ht ↦ by
        change MeasurePreserving (T (s + t)) ν ν
        rw [show T (s + t) = T s ∘ T t from funext (translate_add σ _ s t)]
        exact (show MeasurePreserving (T s) ν ν from hs).comp ht
      neg_mem' := fun {t} ht ↦ by
        have h := (show MeasurePreserving (T t) ν ν from ht).map_eq
        refine ⟨measurable_translate σ _ _, ?_⟩
        change ν.map (T (-t)) = ν
        nth_rw 1 [← h]
        rw [Measure.map_map (measurable_translate σ _ _) (measurable_translate σ _ _),
          ← show T (-t + t) = T (-t) ∘ T t from funext (translate_add σ _ (-t) t),
          neg_add_cancel, show T 0 = id from funext (translate_zero σ _), Measure.map_id] }
  have hshort (s : ℝ) (hs : 0 ≤ s) (hsc : s ≤ c) : s ∈ G :=
    measurePreserving_constantRoofMeasure_short σ c μ hμ.2 hs hsc
  intro t
  change t ∈ G
  have ht := toIcoMod_mem_Ico hc 0 t
  rw [zero_add] at ht
  rw [← toIcoMod_add_toIcoDiv_zsmul hc 0 t]
  exact G.add_mem (hshort _ ht.1 ht.2.le) (G.zsmul_mem (hshort c hc.le le_rfl) _)

theorem flowInvariantProbability_map_conjugacy (σ : Substitution) (ℓ ℓ' : Letter → ℝ)
    (e : Suspension σ ℓ ≃ₜ Suspension σ ℓ')
    (he : ∀ t z, e (translate σ ℓ t z) = translate σ ℓ' t (e z))
    (μ : Measure (Suspension σ ℓ)) (hμ : FlowInvariantProbability σ ℓ μ) :
    FlowInvariantProbability σ ℓ' (μ.map e) := by
  let := hμ.1
  have hm := e.continuous.measurable
  exact ⟨inferInstance, fun t ↦
    (hm.measurePreserving μ).of_semiconj (hμ.2 t) (he t) (measurable_translate σ ℓ' t)⟩


end

end Papers.pisot.Pisot.Native
