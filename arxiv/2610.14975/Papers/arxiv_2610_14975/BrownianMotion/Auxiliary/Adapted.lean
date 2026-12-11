module

/- Source paper attribution (adapted work):
   Adapted from Qi Lü and Yu Wang, "A Unified Kalman-Type Classification of
   Controllability for Linear Stochastic Systems", arXiv:2610.14975v2,
   https://arxiv.org/abs/2610.14975v2. Copyright (c) 2026 Qi Lü and Yu Wang.
   The paper is licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/)
   and is provided without warranties (https://creativecommons.org/licenses/by/4.0/legalcode).
   Adaptation: mathematical statements and proofs expressed in Lean 4 with AI assistance.
   See README.md for software provenance and scope.
-/

/-
Released under Apache 2.0 license as described in the file LICENSE.
See README.md for the upstream source and attribution.
-/

/- This submission modified the file for the Formal Papers namespace and module system. -/


/- Vendored from BrownianMotion 5c2a915460b5 for Lean 4.36. See provenance.json. -/

public import Mathlib.Probability.Process.Indistinguishable
public import Mathlib.Probability.Process.Adapted
import Mathlib.MeasureTheory.Function.Piecewise
public import Papers.arxiv_2610_14975.BrownianMotion.StochasticIntegral.Cadlag

namespace Papers.arxiv_2610_14975

open Papers.arxiv_2610_14975

public section

open Filter Set TopologicalSpace Function MeasureTheory
open scoped _root_.NNReal _root_.ENNReal Topology

namespace MeasureTheory
open _root_.MeasureTheory

variable {ι Ω β : Type*} {mΩ : MeasurableSpace Ω} [TopologicalSpace β]

variable [TopologicalSpace ι] [LinearOrder ι] [OrderTopology ι] [SecondCountableTopology ι]
  [MeasurableSpace ι] [OpensMeasurableSpace ι] [PseudoMetrizableSpace β] {X : ι → Ω → β}
  {τ : Ω → WithTop ι} {n : ι}

omit [MeasurableSpace ι] [OpensMeasurableSpace ι] in
private lemma exists_countable_right_grid (t : ι) :
    ∃ (s : Set (Iic t)) (u : ℕ → s), Dense s ∧ Surjective u ∧
      (⟨t, le_rfl⟩ : Iic t) ∈ s ∧ ∀ x : Iic t, 𝓝[>] x = ⊥ → x ∈ s := by
  let ip := {x : Iic t | 𝓝[>] x = ⊥}
  have tmemip : ⟨t, le_rfl⟩ ∈ ip := by
    simp only [← not_neBot, nhdsWithin_neBot, not_forall,
      not_nonempty_iff_eq_empty, mem_ofPred_eq, ip]
    use univ
    simp only [subset_univ, inf_of_le_right, Ioi_eq_empty_iff, isMax_iff_eq_top, univ_mem,
        exists_const]
    rfl
  have ipc : ip.Countable := countable_setOfPred_isolated_right (α := Iic t)
  -- d is the set of points dense in (-∞,t]
  obtain ⟨d, dc, dd⟩ := TopologicalSpace.exists_countable_dense (Iic t)
  let s := ip ∪ d
  have tmems : ⟨t, le_rfl⟩ ∈ s := Or.inl tmemip
  have nonemptys : Nonempty s := ⟨_, tmems⟩
  obtain ⟨u, hu⟩ := countable_iff_exists_surjective.mp (Countable.union ipc dc)
  exact ⟨s, u, dd.mono Set.subset_union_right, hu, tmems, fun _ hx => Or.inl hx⟩

omit [MeasurableSpace ι] [OpensMeasurableSpace ι] [SecondCountableTopology ι] in
/-- Right-endpoint approximations converge at a point outside the dense grid if they
eventually precede each larger grid point. Right-isolated points belong to the grid. -/
private lemma tendsto_grid_from_right {t : ι} {s : Set (Iic t)} (hd : Dense s)
    (ht : (⟨t, le_rfl⟩ : Iic t) ∈ s) (hi : ∀ x : Iic t, 𝓝[>] x = ⊥ → x ∈ s)
    (x : Iic t) (hx : x ∉ s) (w : ℕ → Iic t) (hw : ∀ n, w n ∈ s)
    (hl : ∀ n, x ≤ w n) (hu : ∀ e ∈ s, x < e → ∀ᶠ n in atTop, w n ≤ e) :
    Tendsto (fun n => (w n : ι)) atTop (𝓝[>] (x : ι)) := by
  apply tendsto_nhdsWithin_iff.mpr
  constructor
  · apply tendsto_atTop_nhds.mpr
    intro V hV hopen
    have hVx := (hopen.preimage continuous_subtype_val).mem_nhds
      (show x ∈ Subtype.val ⁻¹' V from hV)
    have hxt : x < (⟨t, le_rfl⟩ : Iic t) :=
      lt_of_le_of_ne x.property (fun heq => hx (heq ▸ ht))
    obtain ⟨ep, hxp, hsub⟩ := exists_Ico_subset_of_mem_nhds hVx ⟨_, hxt⟩
    have hinterval : (Ioo x ep).Nonempty := by
      by_contra! hempty
      apply hx
      apply hi
      rw [← empty_mem_iff_bot, ← hempty]
      exact inter_mem_nhdsWithin (Ioi x) (isOpen_Iio.mem_nhds hxp)
    obtain ⟨e, ⟨hxe, hep⟩, hes⟩ := hd.inter_open_nonempty (Ioo x ep) isOpen_Ioo hinterval
    obtain ⟨N, hN⟩ := eventually_atTop.mp (hu e hes hxe)
    exact ⟨N, fun n hn => hsub ⟨hl n, (hN n hn).trans_lt hep⟩⟩
  · exact Eventually.of_forall fun n =>
      (show x < w n from lt_of_le_of_ne (hl n) (fun heq => hx (heq ▸ hw n)))

section GridCells
variable {α : Type*} [LinearOrder α] {l : ℕ} (v : Fin l ↪o α) (hl : 0 < l)

/-- Each time belongs to the cell ending at its first grid point from the right. -/
private def gridCell (i : Fin l) : Set (α × Ω) :=
  if h0 : i = ⟨0, hl⟩ then Iic (v i) ×ˢ univ
  else Ioc (v ⟨i.val - 1, lt_trans (Nat.sub_one_lt (fun h => h0 (Fin.eq_of_val_eq h))) i.isLt⟩)
    (v i) ×ˢ univ

private lemma gridCell_disjoint [Nonempty Ω] :
    Pairwise (Disjoint on (gridCell (Ω := Ω) v hl)) := by
  simp only [pairwise_disjoint_on]
  intro i j hij
  by_cases hi0 : i = ⟨0, hl⟩
  · have hj0 : ⟨0, hl⟩ ≠ j := by simp [← hi0, hij.ne]
    simp [gridCell, hi0, hj0.symm]
  · have hj0 : 0 < j.val := (Nat.zero_le _).trans_lt hij
    have hj1 : ⟨0, hl⟩ ≠ j := Fin.ne_of_val_ne hj0.ne
    simp only [hi0, ↓reduceDIte, hj1.symm, Set.disjoint_prod, Ioc_disjoint_Ioc, le_sup_iff,
      inf_le_iff, OrderEmbedding.le_iff_le, disjoint_self, bot_eq_empty, univ_eq_empty_iff,
      not_isEmpty_of_nonempty, or_false, gridCell]
    simp only [Fin.lt_def, ← Nat.le_sub_one_iff_lt hj0] at hij
    exact Or.inr (Or.inl hij)

private noncomputable def gridPartition [hΩ : Nonempty Ω] (cover : ∀ a : α × Ω, ∃ i, a.fst ≤ v i) :
    IndexedPartition (gridCell (Ω := Ω) v hl) where
  eq_of_mem {a i j} hai haj := by_contradiction fun h =>
    (gridCell_disjoint v hl h).le_bot ⟨hai, haj⟩
  some i := (v i, hΩ.some)
  some_mem i := by
    by_cases h0 : i = ⟨0, hl⟩
    · simp [gridCell, h0]
    · simp [gridCell, h0, Fin.lt_def, Nat.sub_one_lt (fun j => h0 (Fin.eq_of_val_eq j))]
  index a := Fin.find _ (cover a)
  mem_index a := by
    let i := Fin.find _ (cover a)
    have hi : a.fst ≤ v i := Fin.find_spec (cover a)
    -- The partition index is the first endpoint i at or above the time coordinate.
    change a ∈ gridCell v hl i
    by_cases h0 : i = ⟨0, hl⟩
    · simpa only [gridCell, h0, ↓reduceDIte, mem_prod, mem_Iic, mem_univ, and_true] using
        (show a.fst ≤ v ⟨0, hl⟩ from h0 ▸ hi)
    · simp only [gridCell, h0, ↓reduceDIte, mem_prod, mem_Ioc, mem_univ, and_true]
      refine ⟨lt_of_not_ge (Fin.find_min (cover a) ?_), hi⟩
      exact Nat.sub_one_lt (fun hz => h0 (Fin.eq_of_val_eq hz))

end GridCells

omit [MeasurableSpace ι] [OpensMeasurableSpace ι] [SecondCountableTopology ι]
  [PseudoMetrizableSpace β] in
private lemma tendsto_right_sample {t : ι} {s : Set (Iic t)} (hd : Dense s)
    (ht : (⟨t, le_rfl⟩ : Iic t) ∈ s) (hi : ∀ x : Iic t, 𝓝[>] x = ⊥ → x ∈ s)
    (x : Iic t) (w : ℕ → Iic t) (hw : ∀ n, w n ∈ s) (hl : ∀ n, x ≤ w n)
    (hu : ∀ e ∈ s, x ≤ e → ∀ᶠ n in atTop, w n ≤ e)
    {f : ι → β} (hf : IsRightContinuous f) : Tendsto (fun n => f (w n)) atTop (𝓝 (f x)) := by
  by_cases hx : x ∈ s
  · exact tendsto_nhds_of_eventually_eq ((hu x hx le_rfl).mono fun n hn =>
      congrArg (fun y : Iic t => f y) (le_antisymm hn (hl n)))
  · exact (hf x).tendsto.comp (tendsto_grid_from_right hd ht hi x hx w hw hl
      (fun e he hxe => hu e he hxe.le))

lemma StronglyAdapted.isStronglyProgressive_of_rightContinuous {𝓕 : Filtration ι mΩ}
    (h : StronglyAdapted 𝓕 X) (hu_cont : ∀ ω, IsRightContinuous (X · ω)) :
    IsStronglyProgressive 𝓕 X := by
  intro t
  -- separate into two cases because the partition we defined below cannot contain empty sets
  rcases isEmpty_or_nonempty Ω with hΩ | hΩ
  · fun_prop
  obtain ⟨s, u, dd, hu, tmems, isolated_mem⟩ := exists_countable_right_grid t
  obtain ⟨k, hk⟩ := hu ⟨_, tmems⟩
  let r (n : ℕ) := (Finset.range (n + k + 1)).image (Subtype.val ∘ u)
  -- rearrange the set {u 0, ..., u (n + k)} so that it is in the increasing order
  let v (n : ℕ) := Finset.orderEmbOfFin (r n) rfl
  have cover (n : ℕ) (a : Iic t × Ω) : ∃ i, a.fst ≤ v n i := by
    have ht : (⟨t, le_rfl⟩ : Iic t) ∈ (r n : Set (Iic t)) := by
      exact Finset.mem_image.mpr ⟨k, Finset.mem_range.mpr (by omega), congrArg Subtype.val hk⟩
    rw [← Finset.range_orderEmbOfFin (r n) rfl] at ht
    obtain ⟨i, hi⟩ := ht
    exact ⟨i, hi ▸ a.fst.property⟩
  let P (n : ℕ) := gridPartition (v n) (by simp [r]) (cover n)
  -- discrete approximation of X
  let U : ℕ → (Iic t) × Ω → β := fun n p => (P n).piecewise (fun m => fun q => X (v n m) q.snd) p
  -- X is strongly measurable because it is the pointwise limit of strongly measurable functions
  refine stronglyMeasurable_of_tendsto (f := U) (u := atTop) (fun n => ?_) ?_
  · let : MeasurableSpace Ω := 𝓕 t
    refine (P n).stronglyMeasurable_piecewise (fun m => ?_) (fun m => ?_)
    · by_cases h0 : m = ⟨0, by simp [r]⟩
      · simpa [gridCell, h0] using MeasurableSet.prod measurableSet_Iic MeasurableSet.univ
      · simpa [gridCell, h0] using MeasurableSet.prod measurableSet_Ioc MeasurableSet.univ
    · exact ((h (v n m)).mono (𝓕.mono' (by grind))).comp_snd
  · simp only [tendsto_pi_nhds]
    intro a
    let w (n : ℕ) : Iic t := v n ((P n).index a)
    apply tendsto_right_sample dd tmems isolated_mem a.fst w _ (fun n => Fin.find_spec (cover n a))
      _ (hu_cont a.snd)
    · intro n
      have hm : w n ∈ (r n : Set (Iic t)) := by simp [w, v]
      exact (show (r n : Set (Iic t)) ⊆ s by
        simpa [r] using MapsTo.subset_preimage (fun _ _ => by simp)) hm
    · intro e he hae
      obtain ⟨N, hN⟩ := hu ⟨e, he⟩
      refine eventually_atTop.mpr ⟨N, fun n hn => ?_⟩
      have hev : e ∈ univ.image (v n) := by
        simpa [v, r] using ⟨N, by linarith, by simp [hN]⟩
      obtain ⟨i, _, hi⟩ := hev
      exact hi ▸ (v n).monotone (Fin.find_le_of_pos (cover n a) (hi ▸ hae))

section AEStronglyAdapted

variable {Ω ι E : Type*} {mΩ : MeasurableSpace Ω} [Preorder ι] {𝓕 : Filtration ι mΩ}
  {X Y : ι → Ω → E} {P : Measure Ω} [TopologicalSpace E]

/-- A stochastic process is a.e. strongly adapted if it is undistinguishable from a
strongly adapted process. -/
def AEStronglyAdapted (X : ι → Ω → E) (𝓕 : Filtration ι mΩ) (P : Measure Ω) : Prop :=
  ∃ Y, StronglyAdapted 𝓕 Y ∧ X ≡ᵐ[P] Y

lemma AEStronglyAdapted.congr (hX : AEStronglyAdapted X 𝓕 P) (h : X ≡ᵐ[P] Y) :
    AEStronglyAdapted Y 𝓕 P :=
  ⟨hX.choose, hX.choose_spec.1, h.symm.trans hX.choose_spec.2⟩

lemma StronglyAdapted.aestronglyAdapted (hX : StronglyAdapted 𝓕 X) :
    AEStronglyAdapted X 𝓕 P :=
  ⟨X, hX, .rfl⟩

lemma AEStronglyAdapted.const {c : E} : AEStronglyAdapted (fun _ _ ↦ c) 𝓕 P :=
  (stronglyAdapted_const 𝓕 c).aestronglyAdapted

/-- Given a `hX : AEStronglyAdapted` process `X`, `hX.mk X` is a strongly adapted process
that is indistinguishable from `X`. -/
noncomputable def AEStronglyAdapted.mk (X : ι → Ω → E) (hX : AEStronglyAdapted X 𝓕 P) :
    ι → Ω → E := hX.choose

lemma AEStronglyAdapted.stronglyAdapted_mk (hX : AEStronglyAdapted X 𝓕 P) :
    StronglyAdapted 𝓕 (hX.mk X) := hX.choose_spec.1

lemma AEStronglyAdapted.indist_mk (hX : AEStronglyAdapted X 𝓕 P) :
    X ≡ᵐ[P] hX.mk X := hX.choose_spec.2

lemma Continuous.comp_stronglyAdapted {F : Type*} [TopologicalSpace F] {g : E → F}
    (hg : Continuous g) (hX : StronglyAdapted 𝓕 X) :
    StronglyAdapted 𝓕 (fun t ↦ g ∘ (X t)) :=
  fun t ↦ hg.comp_stronglyMeasurable (hX t)

lemma Continuous.comp_aestronglyAdapted {F : Type*} [TopologicalSpace F] {g : E → F}
    (hg : Continuous g) (hX : AEStronglyAdapted X 𝓕 P) :
    AEStronglyAdapted (fun t ↦ g ∘ (X t)) 𝓕 P :=
  ⟨fun t ↦ g ∘ (hX.mk X t), Continuous.comp_stronglyAdapted hg hX.stronglyAdapted_mk,
    hX.indist_mk.fun_comp g⟩

lemma StronglyAdapted.prodMk {F : Type*} [TopologicalSpace F] {Y : ι → Ω → F}
    (hX : StronglyAdapted 𝓕 X) (hY : StronglyAdapted 𝓕 Y) :
    StronglyAdapted 𝓕 (fun t ω ↦ (X t ω, Y t ω)) :=
  fun t ↦ (hX t).prodMk (hY t)

lemma AEStronglyAdapted.prodMk {F : Type*} [TopologicalSpace F] {Y : ι → Ω → F}
    (hX : AEStronglyAdapted X 𝓕 P) (hY : AEStronglyAdapted Y 𝓕 P) :
    AEStronglyAdapted (fun t ω ↦ (X t ω, Y t ω)) 𝓕 P :=
  ⟨fun t ω ↦ (hX.mk X t ω, hY.mk Y t ω), hX.stronglyAdapted_mk.prodMk hY.stronglyAdapted_mk,
    hX.indist_mk.prodMk hY.indist_mk⟩

@[to_additive]
lemma StronglyAdapted.const_smul {R : Type*} [SMul R E] [ContinuousConstSMul R E] {c : R}
    (hX : StronglyAdapted 𝓕 X) :
    StronglyAdapted 𝓕 (c • X) :=
  fun t ↦ (hX t).const_smul c

@[to_additive]
lemma AEStronglyAdapted.const_smul {R : Type*} [SMul R E] [ContinuousConstSMul R E] {c : R}
    (hX : AEStronglyAdapted X 𝓕 P) :
    AEStronglyAdapted (c • X) 𝓕 P :=
  ⟨c • hX.mk X, hX.stronglyAdapted_mk.const_smul, hX.indist_mk.const_smul⟩

@[to_additive]
lemma AEStronglyAdapted.mul [Mul E] [ContinuousMul E]
    (hX : AEStronglyAdapted X 𝓕 P) (hY : AEStronglyAdapted Y 𝓕 P) :
    AEStronglyAdapted (X * Y) 𝓕 P :=
  ⟨(hX.mk X) * (hY.mk Y), hX.stronglyAdapted_mk.mul hY.stronglyAdapted_mk,
    hX.indist_mk.mul hY.indist_mk⟩

@[to_additive]
lemma AEStronglyAdapted.inv [Group E] [ContinuousInv E] (hX : AEStronglyAdapted X 𝓕 P) :
    AEStronglyAdapted X⁻¹ 𝓕 P :=
  ⟨(hX.mk X)⁻¹, hX.stronglyAdapted_mk.inv, hX.indist_mk.inv⟩

@[to_additive sub]
lemma AEStronglyAdapted.div' [Div E] [ContinuousDiv E]
    (hX : AEStronglyAdapted X 𝓕 P) (hY : AEStronglyAdapted Y 𝓕 P) :
    AEStronglyAdapted (X / Y) 𝓕 P :=
  ⟨(hX.mk X) / (hY.mk Y), hX.stronglyAdapted_mk.div' hY.stronglyAdapted_mk,
    hX.indist_mk.div hY.indist_mk⟩

end AEStronglyAdapted

end MeasureTheory
end
end Papers.arxiv_2610_14975
