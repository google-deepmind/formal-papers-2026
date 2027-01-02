/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Mathlib.MeasureTheory.MeasurableSpace.Embedding
import Mathlib.Topology.Maps.Proper.Basic
import Mathlib.Topology.Order.Compact
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Choose
import Mathlib.Tactic.Convert

/-! # A measurable choice from a closed relation with finitely many real coordinates

On a compact box, minimize one coordinate at a time, keeping the previously chosen
coordinates fixed. The sublevel sets of each minimum are measurable because projection
along a compact factor is closed. Increasing boxes cover all possible witnesses.
-/

@[expose] public section
namespace Papers.arxiv_2612_50207

open Set MeasureTheory

variable {X ι : Type*} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
  [Fintype ι]
local notation "V" => ι → ℝ

private theorem closed_hit {A Y : Type*} [TopologicalSpace A] [TopologicalSpace Y]
    [CompactSpace Y] {G : Set (A × Y)} (hG : IsClosed G) :
    IsClosed {a | ∃ y, (a, y) ∈ G} := by
  have h := isClosedMap_fst_of_compactSpace G hG
  convert h using 1
  ext a
  simp

private theorem choose_in_box {K : Set V} (hK : IsCompact K) {G : Set (X × V)}
    (hG : IsClosed G) {Ω : Type*} [MeasurableSpace Ω] {u : Ω → X} (hu : Measurable u)
    (hex : ∀ ω, ∃ v ∈ K, (u ω, v) ∈ G) :
    ∃ f : Ω → V, Measurable f ∧ ∀ ω, f ω ∈ K ∧ (u ω, f ω) ∈ G := by
  classical
  let : CompactSpace K := isCompact_iff_compactSpace.mp hK
  have partialFit (s : Finset ι) : ∃ f : Ω → V, Measurable f ∧
      ∀ ω, ∃ v : K, (u ω, v.val) ∈ G ∧ ∀ j ∈ s, v.val j = f ω j := by
    induction s using Finset.induction_on with
    | empty =>
      refine ⟨fun _ ↦ 0, measurable_const, fun ω ↦ ?_⟩
      obtain ⟨v, hv, hg⟩ := hex ω
      exact ⟨⟨v, hv⟩, hg, by simp⟩
    | insert i s _ ih =>
      obtain ⟨f, hf, hprev⟩ := ih
      let H : Set ((X × V) × K) := {z | (z.1.1, z.2.val) ∈ G ∧
        ∀ j ∈ s, z.2.val j = z.1.2 j}
      have hH : IsClosed H := by
        change IsClosed (((fun z : (X × V) × K ↦ (z.1.1, z.2.val)) ⁻¹' G) ∩
          {z : (X × V) × K | ∀ j ∈ s, z.2.val j = z.1.2 j})
        refine IsClosed.inter (hG.preimage (show Continuous
          (fun z : (X × V) × K ↦ (z.1.1, z.2.val)) by fun_prop)) ?_
        simp only [ofPred_forall]
        exact isClosed_iInter fun j ↦ isClosed_iInter fun _ ↦ isClosed_eq
          ((continuous_apply j).comp (continuous_subtypeVal.comp continuous_snd))
          ((continuous_apply j).comp (continuous_snd.comp continuous_fst))
      let t (ω : Ω) : Set K := {v | ((u ω, f ω), v) ∈ H}
      have hmin (ω : Ω) : ∃ v ∈ t ω, IsMinOn (fun w : K ↦ w.val i) (t ω) v :=
        (hH.preimage (show Continuous (fun v : K ↦ ((u ω, f ω), v)) by fun_prop)).isCompact.exists_isMinOn
          (hprev ω) ((continuous_apply i).comp continuous_subtypeVal).continuousOn
      choose g hg hleast using hmin
      have hm : Measurable (fun ω ↦ (g ω).val i) := by
        apply measurable_of_Iic
        intro r
        let T : Set ((X × V) × K) := H ∩ {z | z.2.val i ≤ r}
        have hT : IsClosed T := hH.inter (isClosed_le
          ((continuous_apply i).comp (continuous_subtypeVal.comp continuous_snd)) continuous_const)
        have he : (fun ω ↦ (g ω).val i) ⁻¹' Iic r =
            (fun ω ↦ (u ω, f ω)) ⁻¹' {a | ∃ v : K, (a, v) ∈ T} := by
          ext ω
          constructor
          · exact fun hw ↦ ⟨g ω, hg ω, hw⟩
          · rintro ⟨v, hv, hr⟩
            exact ((isMinOn_iff.mp (hleast ω)) v hv).trans hr
        rw [he]
        exact (hu.prodMk hf) (closed_hit hT).measurableSet
      refine ⟨fun ω j ↦ if j = i then (g ω).val i else f ω j, .of_eval ?_, fun ω ↦ ?_⟩
      · intro j
        by_cases h : j = i
        · simpa [h] using hm
        · simpa [h, Function.comp_def] using (measurable_pi_apply j).comp hf
      · obtain ⟨hgG, hagree⟩ := hg ω
        refine ⟨g ω, hgG, fun j hj ↦ ?_⟩
        by_cases h : j = i
        · simp [h]
        · simpa [h] using hagree j ((Finset.mem_insert.mp hj).resolve_left h)
  obtain ⟨f, hf, hall⟩ := partialFit Finset.univ
  refine ⟨f, hf, fun ω ↦ ?_⟩
  obtain ⟨v, hv, hcoord⟩ := hall ω
  have he : v.val = f ω := funext fun j ↦ hcoord j (Finset.mem_univ j)
  exact he ▸ And.intro v.property hv

/-- A finite-dimensional closed relation admits a Borel choice on every nonempty
fiber. The selector is a total function, including off the projection of the relation. -/
theorem exists_measurable_selection_of_isClosed {G : Set (X × V)} (hG : IsClosed G) :
    ∃ f : X → V, Measurable f ∧ ∀ x, (∃ v, (x, v) ∈ G) → (x, f x) ∈ G := by
  classical
  let K (m : ℕ) : Set V := Metric.closedBall 0 m
  have hK (m : ℕ) : IsCompact (K m) := isCompact_closedBall _ _
  let D (m : ℕ) : Set X := {x | ∃ v : K m, (x, v.val) ∈ G}
  have hD (m : ℕ) : MeasurableSet (D m) := by
    let : CompactSpace (K m) := isCompact_iff_compactSpace.mp (hK m)
    exact (closed_hit (hG.preimage (show Continuous (fun z : X × K m ↦ (z.1, z.2.val)) by
      fun_prop))).measurableSet
  have localFit (m : ℕ) : ∃ f : X → V, Measurable f ∧ ∀ x ∈ D m, (x, f x) ∈ G := by
    obtain ⟨g, hg, hgG⟩ := choose_in_box (hK m) hG (u := (Subtype.val : D m → X))
      measurable_subtypeVal (fun x ↦ by
        obtain ⟨v, hv⟩ := x.property
        exact ⟨v.val, v.property, hv⟩)
    obtain ⟨f, hf, he⟩ := (MeasurableEmbedding.subtypeVal (hD m)).exists_measurable_extend hg
      (fun _ ↦ ⟨0⟩)
    exact ⟨f, hf, fun x hx ↦ by
      have he' := congrFun he (⟨x, hx⟩ : D m)
      change f x = g ⟨x, hx⟩ at he'
      rw [he']
      exact (hgG ⟨x, hx⟩).2⟩
  choose f hf hfit using localFit
  let P (m : ℕ) (x : X) := x ∈ D m ∨ x ∉ ⋃ k, D k
  have hP (x : X) : ∃ m, P m x := by
    by_cases h : x ∈ ⋃ k, D k
    · obtain ⟨m, hm⟩ := mem_iUnion.mp h
      exact ⟨m, Or.inl hm⟩
    · exact ⟨0, Or.inr h⟩
  refine ⟨fun x ↦ f (Nat.find (hP x)) x,
    Measurable.find (p := P) hf (fun m ↦ (hD m).union (MeasurableSet.iUnion hD).compl) hP, ?_⟩
  rintro x ⟨v, hv⟩
  obtain ⟨m, hm⟩ := exists_nat_ge (dist v 0)
  have hmem : x ∈ D m := ⟨⟨v, hm⟩, hv⟩
  exact hfit _ x ((Nat.find_spec (hP x)).resolve_right (not_not.mpr (mem_iUnion.mpr ⟨m, hmem⟩)))

end Papers.arxiv_2612_50207
