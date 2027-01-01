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


public import Papers.arxiv_2611_05981.TreeGibbsShift
public import Mathlib.Probability.ProductMeasure
public import Mathlib.Probability.Independence.Integration
public import Mathlib.Probability.Independence.InfinitePi
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure

/-!
# Independence of the subtrees below the root

The labels at the root and in the subtrees of finitely many children are independent, and each
subtree has the law of the full tree. The last part treats a product of random measures.
-/

namespace Papers.arxiv_2611_05981.TreeGibbs

public section

noncomputable section

open MeasureTheory Measure ProbabilityTheory PoissonTree Set
open scoped ENNReal

section Pull

variable {I J X : Type} [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ]

theorem pull_injective {e : J → I} (he : Function.Injective e) :
    (infinitePi fun _ : I ↦ μ).map (fun ω j ↦ ω (e j)) = infinitePi fun _ : J ↦ μ := by
  classical
  refine eq_infinitePi _ fun s t ht ↦ ?_
  have hm : Measurable fun (ω : I → X) (j : J) ↦ ω (e j) := by fun_prop
  rw [map_apply hm (.pi s.countable_toSet fun _ _ ↦ ht _)]
  have hs : (fun (ω : I → X) (j : J) ↦ ω (e j)) ⁻¹' Set.pi s t =
      Set.pi (s.image e) (Function.extend e t fun _ ↦ univ) := by
    ext ω
    simp [Set.mem_pi, he.extend_apply]
  rw [hs, infinitePi_pi, Finset.prod_image fun _ _ _ _ h ↦ he h]
  · simp only [he.extend_apply]
  · intro i hi
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hi
    rw [he.extend_apply]
    exact ht j

theorem cons_law : ((μ.prod (infinitePi fun _ : J ↦ μ)).map
      fun (x : X × (J → X)) (o : Option J) ↦ o.elim x.1 x.2) =
    infinitePi fun _ : Option J ↦ μ := by
  classical
  have hm : Measurable fun (x : X × (J → X)) (o : Option J) ↦ o.elim x.1 x.2 := by
    refine Measurable.of_eval fun o ↦ ?_
    cases o <;> simp only [Option.elim] <;> fun_prop
  refine eq_infinitePi _ fun s t ht ↦ ?_
  rw [map_apply hm (.pi s.countable_toSet fun _ _ ↦ ht _)]
  have hs : (fun (x : X × (J → X)) (o : Option J) ↦ o.elim x.1 x.2) ⁻¹' Set.pi s t =
      (if none ∈ s then t none else univ) ×ˢ
        Set.pi (Finset.eraseNone s) (fun j ↦ t (some j)) := by
    ext x
    simp only [mem_preimage, Set.mem_pi, SetLike.mem_coe, Option.forall, Option.elim, mem_prod,
      Finset.mem_eraseNone]
    refine and_congr ?_ Iff.rfl
    split <;> simp [*]
  rw [hs, prod_prod, infinitePi_pi _ fun _ _ ↦ ht _]
  have he (f : Option J → ℝ≥0∞) : ∏ o ∈ s, f o =
      (if none ∈ s then f none else 1) * ∏ j ∈ Finset.eraseNone s, f (some j) := by
    by_cases h : none ∈ s
    · rw [ite_eq_left h, ← Finset.mul_prod_erase s f h]
      congr 1
      rw [← Finset.map_some_eraseNone, Finset.prod_map]
      rfl
    · rw [ite_eq_right h, one_mul]
      conv_lhs => rw [← Finset.erase_eq_of_notMem h, ← Finset.map_some_eraseNone]
      rw [Finset.prod_map]
      rfl
  rw [he]
  congr 1
  split <;> simp

/-- The value at `[]` and the restrictions to the subtrees of finitely many children. -/
theorem split_law {d N : ℕ} :
    (infinitePi fun _ : Node d ↦ μ).map
        (fun t ↦ (t [], fun i : Fin (N * d) ↦ shift (slot i) t)) =
      μ.prod (Measure.pi fun _ : Fin (N * d) ↦ infinitePi fun _ : Node d ↦ μ) := by
  let e : Option (Fin (N * d) × Node d) → Node d := fun o ↦ o.elim [] fun x ↦ x.2 ++ [slot x.1]
  have he : Function.Injective e := by
    rintro (_ | ⟨i, a⟩) (_ | ⟨i', a'⟩) h
    · rfl
    · simp [e] at h
    · simp [e] at h
    · obtain ⟨rfl, hs⟩ := List.append_inj' h rfl
      exact congrArg (fun k ↦ some (k, a)) (slot_injective (List.singleton_injective hs))
  let c := MeasurableEquiv.curry (Fin (N * d)) (Node d) X
  have h1 : (infinitePi fun _ : Node d ↦ μ).map
      (fun t ↦ (t [], fun x : Fin (N * d) × Node d ↦ t (x.2 ++ [slot x.1]))) =
      μ.prod (infinitePi fun _ : Fin (N * d) × Node d ↦ μ) := by
    have h2 := (pull_injective μ he).trans (cons_law μ).symm
    have hc : Measurable fun (x : X × (Fin (N * d) × Node d → X))
        (o : Option (Fin (N * d) × Node d)) ↦ o.elim x.1 x.2 := by
      refine Measurable.of_eval fun o ↦ ?_
      cases o <;> simp only [Option.elim] <;> fun_prop
    have hb : Measurable fun y : Option (Fin (N * d) × Node d) → X ↦
        (y none, fun x ↦ y (some x)) := by fun_prop
    have h3 := congrArg (fun ν ↦ ν.map fun y ↦ (y none, fun x ↦ y (some x))) h2
    rw [map_map hb (by fun_prop), map_map hb hc] at h3
    exact h3.trans map_id
  have h4 : (μ.prod (infinitePi fun _ : Fin (N * d) × Node d ↦ μ)).map (Prod.map id c) =
      μ.prod (Measure.pi fun _ : Fin (N * d) ↦ infinitePi fun _ : Node d ↦ μ) := by
    rw [← map_prod_map _ _ measurable_id c.measurable, map_id,
      infinitePi_map_curry (fun (_ : Fin (N * d)) (_ : Node d) ↦ μ), infinitePi_eq_pi]
  rw [← h4, ← h1, map_map (by fun_prop) (by fun_prop)]
  rfl

end Pull

section Joint

variable {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y] (μ : Measure X) (ν : Measure Y)
  [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]

theorem joint_split {d N : ℕ} :
    ((infinitePi fun _ : Node d ↦ μ).prod (infinitePi fun _ : Node d ↦ ν)).map
        (fun x ↦ (x.1 [], fun i : Fin (N * d) ↦ (shift (slot i) x.1, shift (slot i) x.2))) =
      μ.prod (Measure.pi fun _ : Fin (N * d) ↦
        (infinitePi fun _ : Node d ↦ μ).prod (infinitePi fun _ : Node d ↦ ν)) := by
  let a := infinitePi fun _ : Node d ↦ μ
  let b := infinitePi fun _ : Node d ↦ ν
  let e := MeasurableEquiv.arrowProdEquivProdArrow (Node d → X) (Node d → Y) (Fin (N * d))
  have hs {Z : Type} [MeasurableSpace Z] : Measurable fun t : Node d → Z ↦
      (t [], fun i : Fin (N * d) ↦ shift (slot i) t) := by unfold shift; fun_prop
  have hv : Measurable fun (t : Node d → Y) (i : Fin (N * d)) ↦ shift (slot i) t :=
    measurable_snd.comp hs
  have hb : b.map (fun t ↦ fun i : Fin (N * d) ↦ shift (slot i) t) =
      Measure.pi fun _ : Fin (N * d) ↦ b := by
    have h := congrArg (fun m ↦ m.map Prod.snd) (split_law ν (d := d) (N := N))
    simp only at h
    rw [map_map measurable_snd hs, map_snd_prod, measure_univ, one_smul] at h
    exact h
  have h1 : (a.prod b).map (Prod.map (fun t ↦ (t [], fun i : Fin (N * d) ↦ shift (slot i) t))
      fun t ↦ fun i : Fin (N * d) ↦ shift (slot i) t) =
      (μ.prod (Measure.pi fun _ : Fin (N * d) ↦ a)).prod (Measure.pi fun _ : Fin (N * d) ↦ b) := by
    rw [← map_prod_map _ _ hs hv, split_law, hb]
  have h2 : (Measure.pi fun _ : Fin (N * d) ↦ a).prod (Measure.pi fun _ : Fin (N * d) ↦ b) =
      (Measure.pi fun _ : Fin (N * d) ↦ a.prod b).map e :=
    (measurePreserving_arrowProdEquivProdArrow _ _ _ (fun _ ↦ a) (fun _ ↦ b)).map_eq.symm
  have h3 := congrArg (fun m ↦ m.map (Prod.map id e.symm ∘ MeasurableEquiv.prodAssoc)) h1
  have hq : Measurable (Prod.map id e.symm ∘ MeasurableEquiv.prodAssoc :
      (X × (Fin (N * d) → Node d → X)) × (Fin (N * d) → Node d → Y) →
        X × (Fin (N * d) → (Node d → X) × (Node d → Y))) :=
    (measurable_id.prodMap e.symm.measurable).comp MeasurableEquiv.prodAssoc.measurable
  rw [map_map hq (hs.prodMap hv),
    ← map_map (measurable_id.prodMap e.symm.measurable) MeasurableEquiv.prodAssoc.measurable,
    prodAssoc_prod, h2, ← map_prod_map _ _ measurable_id e.symm.measurable, map_id,
    map_map e.symm.measurable e.measurable, e.symm_comp_self, map_id] at h3
  exact h3

end Joint

section Random

variable {B S X : Type} [Fintype B] [MeasurableSpace S] [MeasurableSpace X]
  (κ : S → Measure X) [∀ s, IsProbabilityMeasure (κ s)]

theorem measurable_product (hκ : Measurable κ) :
    Measurable fun s : B → S ↦ Measure.pi fun i ↦ κ (s i) := by
  refine Measurable.measure_of_isPiSystem_of_isProbabilityMeasure
    (S := Set.pi univ '' Set.pi univ fun _ : B ↦ {s : Set X | MeasurableSet s})
    generateFrom_pi.symm isPiSystem_pi ?_
  rintro _ ⟨t, ht, rfl⟩
  simp only [pi_pi]
  exact Finset.measurable_prod _ fun i _ ↦
    (measurable_coe (ht i (mem_univ i))).comp (hκ.comp (measurable_pi_apply i))

/-- Independent experiments may be averaged coordinate by coordinate. -/
theorem product_bind (hκ : Measurable κ) (μ : Measure S) [IsProbabilityMeasure μ] :
    ((Measure.pi fun _ : B ↦ μ).bind fun s ↦ Measure.pi fun i ↦ κ (s i)) =
      Measure.pi fun _ : B ↦ μ.bind κ := by
  have : IsProbabilityMeasure (μ.bind κ) :=
    isProbabilityMeasure_bind hκ.aemeasurable (Filter.Eventually.of_forall inferInstance)
  refine (pi_eq fun t ht ↦ ?_).symm
  rw [bind_apply (.univ_pi ht) (measurable_product κ hκ).aemeasurable]
  simp only [pi_pi, bind_apply (ht _) hκ.aemeasurable]
  have hm (i : B) : Measurable fun s ↦ κ s (t i) := (measurable_coe (ht i)).comp hκ
  rw [lintegral_prod_eq_prod_lintegral_of_indepFun Finset.univ
    (fun i (s : B → S) ↦ κ (s i) (t i))
    (iIndepFun_pi (μ := fun _ : B ↦ μ) fun i ↦ (hm i).aemeasurable)
    fun i ↦ (hm i).comp (measurable_pi_apply i)]
  exact Finset.prod_congr rfl fun i _ ↦
    (measurePreserving_eval (fun _ : B ↦ μ) i).lintegral_comp (hm i)

end Random

end

end

end Papers.arxiv_2611_05981.TreeGibbs
