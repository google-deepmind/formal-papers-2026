/- Released under Apache 2.0 license as described in the file LICENSE. -/
module

public import Papers.pisot.Pisot.FibrePairs
public import Papers.pisot.Pisot.GeometryCompletePackets
public import Mathlib.MeasureTheory.Measure.OpenPos

public section

/-! The cardinal of a finite fibre is Borel. For a uniquely invariant
phase probability it is almost everywhere a fixed positive integer. -/

noncomputable section
open Set Function Filter MeasureTheory
open scoped Topology
namespace Papers.pisot.Pisot.Fibres

variable {X G : Type*} [MetricSpace X] [CompactSpace X]
  [TopologicalSpace G] [T2Space G] [MeasurableSpace G] [BorelSpace G]

/-- Phases with `k + 1` points in their fibre separated by at least `1 / (n + 1)`. -/
def separatedPhases (p : X → G) (k n : ℕ) : Set G :=
  {g | ∃ v : Fin (k+1) → X, (∀ i, p (v i) = g) ∧
    ∀ i j, i ≠ j → 1/(n+1:ℝ) ≤ dist (v i) (v j)}

omit [MeasurableSpace G] [BorelSpace G] in
theorem isClosed_separatedPhases (p : X → G) (hp : Continuous p) (k n : ℕ) :
    IsClosed (separatedPhases p k n) := by
  let C : Set (Fin (k+1) → X) := {v | (∀ i, p (v i) = p (v 0)) ∧
    ∀ i j, i ≠ j → 1/(n+1:ℝ) ≤ dist (v i) (v j)}
  have hC : IsClosed C := by
    change IsClosed ({v : Fin (k+1) → X | ∀ i, p (v i) = p (v 0)} ∩
      {v : Fin (k+1) → X | ∀ i j, i ≠ j → 1/(n+1:ℝ) ≤ dist (v i) (v j)})
    apply IsClosed.inter
    · simp only [ofPred_forall]
      exact isClosed_iInter fun i => isClosed_eq
        (hp.comp (continuous_apply i)) (hp.comp (continuous_apply 0))
    · simp only [ofPred_forall]
      exact isClosed_iInter fun i => isClosed_iInter fun j => isClosed_iInter fun _ =>
        isClosed_le continuous_const ((continuous_apply i).dist (continuous_apply j))
  have he : separatedPhases p k n = (fun v : Fin (k+1) → X => p (v 0)) '' C := by
    ext g
    constructor
    · rintro ⟨v,hp,hsep⟩
      exact ⟨v,⟨fun i => (hp i).trans (hp 0).symm,hsep⟩,hp 0⟩
    · rintro ⟨v,⟨hp,hsep⟩,rfl⟩
      exact ⟨v,hp,hsep⟩
  rw [he]
  exact (hC.isCompact.image (hp.comp (continuous_apply 0))).isClosed

omit [CompactSpace X] [TopologicalSpace G] [T2Space G] [MeasurableSpace G] [BorelSpace G] in
theorem fibre_threshold_eq_union (p : X → G) (k : ℕ) :
    {g | ((k+1:ℕ):ℕ∞) ≤ (p ⁻¹' {g}).encard} = ⋃ n, separatedPhases p k n := by
  classical
  ext g
  constructor
  · intro hg
    obtain ⟨F,hF,hcard⟩ := exists_subset_encard_eq hg
    let : Fintype F := (finite_of_encard_eq_coe hcard).fintype
    have hc : Fintype.card F = k+1 := by exact_mod_cast F.coe_fintypeCard.trans hcard
    let e := (Fintype.equivFinOfCardEq hc).symm
    let v : Fin (k+1) → X := fun i => (e i).val
    have hv : Injective v := Subtype.val_injective.comp e.injective
    let d : Fin (k+1) × Fin (k+1) → ℝ :=
      fun ij => if ij.1 = ij.2 then 1 else dist (v ij.1) (v ij.2)
    let δ := Finset.univ.inf' Finset.univ_nonempty d
    have hδ : 0 < δ := by
      apply (Finset.lt_inf'_iff _).mpr
      intro ij _
      dsimp [d]
      split_ifs with he
      · exact zero_lt_one
      · exact dist_pos.mpr (hv.ne he)
    obtain ⟨n,hn⟩ := exists_nat_one_div_lt hδ
    refine mem_iUnion.mpr ⟨n,v,fun i => hF (e i).property,?_⟩
    intro i j hij
    have hmin : δ ≤ d (i,j) := Finset.inf'_le d (Finset.mem_univ (i,j))
    simpa only [d, ite_eq_right hij] using hn.le.trans hmin
  · intro hg
    obtain ⟨n,v,hp,hsep⟩ := mem_iUnion.mp hg
    have hv : Injective v := by
      intro i j he
      by_contra hij
      have h := hsep i j hij
      rw [he,dist_self] at h
      exact (by positivity : (0:ℝ) < 1/(n+1:ℝ)).not_ge h
    have hsub : range v ⊆ p ⁻¹' {g} := by rintro x ⟨i,rfl⟩; exact hp i
    calc
      ((k+1:ℕ):ℕ∞) ≤ (range v).encard := by simpa using hv.encard_range.ge
      _ ≤ (p ⁻¹' {g}).encard := encard_mono hsub

theorem measurableSet_fibre_encard_eq (p : X → G) (hp : Continuous p)
    (hf : ∀ g, (p ⁻¹' {g}).Finite) (c : ℕ) :
    MeasurableSet {g | (p ⁻¹' {g}).encard = c} := by
  have hth (k : ℕ) : MeasurableSet {g | (k:ℕ∞) ≤ (p ⁻¹' {g}).encard} := by
    cases k with
    | zero => simp
    | succ k =>
      rw [fibre_threshold_eq_union]
      exact MeasurableSet.iUnion fun n => (isClosed_separatedPhases p hp k n).measurableSet
  have he : {g | (p ⁻¹' {g}).encard = c} =
      {g | (c:ℕ∞) ≤ (p ⁻¹' {g}).encard} \ {g | ((c+1:ℕ):ℕ∞) ≤ (p ⁻¹' {g}).encard} := by
    ext g
    obtain ⟨k,hk⟩ := (hf g).exists_encard_eq_coe
    simp only [mem_ofPred_eq,Set.mem_sdiff,hk,Nat.cast_inj, Nat.cast_le, not_le]
    omega
  rw [he]
  exact (hth c).diff (hth (c+1))

omit [T2Space G] [BorelSpace G] in
/-- An invariant measurable set is null or conull whenever an invariant
probability is unique. Normalized restriction supplies the other invariant
probability needed for this conclusion. -/
theorem null_or_conull_of_unique_invariant (ψ : Flow ℝ G) (m : ProbabilityMeasure G)
    (hm : ∀ t, MeasurePreserving (ψ t) (m : Measure G) m)
    (hu : ∀ ν : ProbabilityMeasure G,
      (∀ t, MeasurePreserving (ψ t) (ν : Measure G) ν) → ν = m)
    (s : Set G) (hs : MeasurableSet s) (hi : ∀ t, (ψ t) ⁻¹' s = s) :
    (m : Measure G) s = 0 ∨ (m : Measure G) sᶜ = 0 := by
  by_cases hzero : (m : Measure G) s = 0
  · exact Or.inl hzero
  · right
    let ν : ProbabilityMeasure G := ⟨((m : Measure G) s)⁻¹ • (m : Measure G).restrict s, ⟨by
      rw [smul_apply,Measure.restrict_apply_univ,smul_eq_mul,
        ENNReal.inv_mul_cancel hzero (measure_ne_top _ _)]⟩⟩
    have hν : ν = m := hu ν (fun t => by
      change MeasurePreserving (ψ t) (((m : Measure G) s)⁻¹ • (m : Measure G).restrict s)
        (((m : Measure G) s)⁻¹ • (m : Measure G).restrict s)
      have h := ((hm t).restrict_preimage hs).smul_measure (((m : Measure G) s)⁻¹)
      simpa only [hi t] using h)
    rw [← hν]
    change ((((m : Measure G) s)⁻¹ • (m : Measure G).restrict s) sᶜ) = 0
    simp [Measure.restrict_apply hs.compl]

omit [CompactSpace X] [T2Space G] [MeasurableSpace G] [BorelSpace G] in
theorem fibre_encard_flow (p : X → G) (φ : Flow ℝ X) (ψ : Flow ℝ G)
    (he : ∀ t, Semiconj p (φ t) (ψ t)) (t : ℝ) (g : G) :
    (p ⁻¹' {ψ t g}).encard = (p ⁻¹' {g}).encard := by
  have hset : p ⁻¹' {ψ t g} = (φ t) '' (p ⁻¹' {g}) := by
    ext x
    constructor
    · intro hx
      refine ⟨φ (-t) x,?_,by rw [← φ.map_add,add_neg_cancel,φ.map_zero_apply]⟩
      change p (φ (-t) x) = g
      rw [he,show p x = ψ t g from hx,← ψ.map_add,neg_add_cancel,ψ.map_zero_apply]
    · rintro ⟨y,hy,rfl⟩
      change p (φ t y) = ψ t g
      rw [he,show p y = g from hy]
  rw [hset]
  exact (φ.toHomeomorph t).injective.encard_image _

theorem exists_ae_positive_fibre_card (p : X → G) (hp : Continuous p)
    (hsur : Surjective p) (hf : ∀ g, (p ⁻¹' {g}).Finite)
    (φ : Flow ℝ X) (ψ : Flow ℝ G) (he : ∀ t, Semiconj p (φ t) (ψ t))
    (m : ProbabilityMeasure G)
    (hm : ∀ t, MeasurePreserving (ψ t) (m : Measure G) m)
    (hu : ∀ ν : ProbabilityMeasure G,
      (∀ t, MeasurePreserving (ψ t) (ν : Measure G) ν) → ν = m) :
    ∃ c : ℕ, 0 < c ∧ ∀ᵐ g ∂(m : Measure G), (p ⁻¹' {g}).encard = c := by
  let S (c : ℕ) : Set G := {g | (p ⁻¹' {g}).encard = c}
  have hall : (⋃ c, S c) = univ := by
    ext g
    simp only [mem_iUnion,mem_univ,iff_true]
    exact (hf g).exists_encard_eq_coe
  have hsome : ∃ c, (m : Measure G) (S c) ≠ 0 := by
    by_contra! hz
    have hh := measure_iUnion_null hz
    rw [hall] at hh
    simp at hh
  obtain ⟨c,hc⟩ := hsome
  have hpos : 0 < c := by
    by_contra! h
    have hz : c = 0 := Nat.eq_zero_of_le_zero h
    have he0 : S c = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro g hg
      obtain ⟨x,hx⟩ := hsur g
      have hnon : (p ⁻¹' {g}).Nonempty := ⟨x,hx⟩
      have hg0 : (p ⁻¹' {g}).encard = 0 := by simpa [S,hz] using hg
      exact hnon.ne_empty (encard_eq_zero.mp hg0)
    exact hc (by rw [he0,measure_empty])
  refine ⟨c,hpos,ae_iff.mpr ?_⟩
  have hi (t : ℝ) : (ψ t) ⁻¹' S c = S c := by
    ext g
    change (p ⁻¹' {ψ t g}).encard = c ↔ (p ⁻¹' {g}).encard = c
    rw [fibre_encard_flow p φ ψ he t g]
  have hnull := (null_or_conull_of_unique_invariant ψ m hm hu (S c)
    (measurableSet_fibre_encard_eq p hp hf c) hi).resolve_left hc
  exact hnull

end Papers.pisot.Pisot.Fibres
