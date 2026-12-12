module

/-
Copyright 2026 Chunyang Wang
Released under Apache 2.0 license as described in the file LICENSE.

Source: Chunyang Wang, Yuichi Yoshida, and Zihan Zhang, arXiv:2607.10119v1.
-/

public import Papers.arxiv_2607_10119.ChordalPinning
public import Papers.arxiv_2607_10119.Singleton
import Mathlib.Tactic

/-!
# Entropy inside a simplicial-deletion fiber

The entropy comparison within a fixed retained coloring is (9) in the chordal argument.
-/

namespace Papers.arxiv_2607_10119

public section

open scoped BigOperators ENNReal
open Cslib.Probability.PMF
open SimpleGraph

variable {X A : Type*} [Fintype X]

private theorem conditionalEntropy_nonneg' (μ : PMF X) (obs : X → A)
    (f : X → ℝ) (hf : ∀ x, 0 ≤ f x) (x : X) :
    0 ≤ conditionalEntropy μ obs f x := by
  classical
  by_cases h : 0 < fiberMass μ obs (obs x)
  · rw [conditionalEntropy_eq_entropy μ obs h]
    exact entropy_nonneg _ (fun y ↦ hf y.val)
  · simp [conditionalEntropy, conditionalExpectation, h]

private theorem expectedConditionalEntropy_nonneg' (μ : PMF X) (obs : X → A)
    (f : X → ℝ) (hf : ∀ x, 0 ≤ f x) :
    0 ≤ expectedConditionalEntropy μ obs f :=
  Finset.sum_nonneg (fun x _ ↦ mul_nonneg ENNReal.toReal_nonneg
    (conditionalEntropy_nonneg' μ obs f hf x))

private theorem expectation_const' (μ : PMF X) (r : ℝ) :
    expectation μ (fun _ ↦ r) = r := by
  rw [expectation, ← Finset.sum_mul, sum_pmf_toReal, one_mul]

private theorem entropy_const' (μ : PMF X) (r : ℝ) :
    entropy μ (fun _ ↦ r) = 0 := by
  rw [entropy, expectation_const', expectation_const', sub_self]

/-- Conditioning on a constant observation leaves the entropy unchanged. -/
theorem expectedConditionalEntropy_of_constant (μ : PMF X) (obs : X → A)
    (hobs : ∀ x y, obs x = obs y) (f : X → ℝ) :
    expectedConditionalEntropy μ obs f = entropy μ f := by
  have hg (x : X) : conditionalExpectation μ obs f x = expectation μ f := by
    have hh (y : X) : obs y = obs x := hobs y x
    simp only [conditionalExpectation_eq_div, fiberSum, fiberMass, Finset.sum_filter, hh,
      ite_true, sum_pmf_toReal, div_one, expectation]
  rw [law_total_entropy μ obs f, show conditionalExpectation μ obs f = _ from funext hg,
    entropy_const', zero_add]

omit [Fintype X] in
private theorem entropy_of_subsingleton' [Fintype X] [Subsingleton X] [Nonempty X]
    (μ : PMF X) (f : X → ℝ) : entropy μ f = 0 := by
  obtain ⟨x⟩ := ‹Nonempty X›
  have he : f = fun _ ↦ f x := funext (fun y ↦ congrArg f (Subsingleton.elim y x))
  rw [he]
  exact entropy_const' μ _

variable {C : Type*} [Fintype C] [DecidableEq C]

omit [DecidableEq C] in
/-- A coloring space consisting of one state has zero entropy. -/
theorem acse_of_subsingleton [Subsingleton X] (μ : PMF X) {V : Type*}
    (configuration : X → V → C) {k : ℝ} (hk : 0 < k) :
    ACSE μ configuration k := by
  classical
  have : Nonempty X := ⟨Classical.choose μ.support_nonempty⟩
  refine ⟨hk, fun f hf ↦ ?_⟩
  rw [entropy_of_subsingleton' μ f]
  exact mul_nonneg hk.le (Finset.sum_nonneg fun c _ ↦
    expectedConditionalEntropy_nonneg' μ (fun x ↦ {v | configuration x v = c}) f hf)

/-- The complete palette contributes one entropy term for each unavailable color.
The available colors obey the single-spin entropy inequality. -/
theorem palette_colorEntropy_bound (S : Set C) [Fintype S] [Nonempty S]
    (f : S → ℝ) (hf : ∀ x, 0 ≤ f x) :
    ((Fintype.card C : ℝ) - 2) * entropy (uniformOfFintype S) f ≤
      ∑ c : C, expectedConditionalEntropy (uniformOfFintype S)
        (fun x : S ↦ decide (x.val = c)) f := by
  classical
  let μ := uniformOfFintype S
  let H (c : C) := expectedConditionalEntropy μ (fun x : S ↦ decide (x.val = c)) f
  let E := entropy μ f
  have hH (c : C) : 0 ≤ H c := expectedConditionalEntropy_nonneg' _ _ _ hf
  change ((Fintype.card C : ℝ) - 2) * E ≤ ∑ c, H c
  by_cases hs : Fintype.card S ≤ 1
  · have : Subsingleton S := Fintype.card_le_one_iff_subsingleton.mp hs
    rw [show E = 0 from entropy_of_subsingleton' μ f, mul_zero]
    exact Finset.sum_nonneg (fun c _ ↦ hH c)
  · have hinside : ((Fintype.card S : ℝ) - 2) * E ≤ ∑ c : S, H c.val := by
      by_cases h2 : Fintype.card S = 2
      · simp only [h2, Nat.cast_ofNat, sub_self, zero_mul]
        exact Finset.sum_nonneg (fun c _ ↦ hH c.val)
      · have h3 : 3 ≤ Fintype.card S := by omega
        have hc : (3 : ℝ) ≤ Fintype.card S := by exact_mod_cast h3
        have hn : 0 < (Fintype.card S : ℝ) - 2 := by linarith
        have hub := entropy_single_spin_le_color_reveals h3 f hf
        have heq (c : S) : (fun x : S ↦ decide (x = c)) =
            (fun x : S ↦ decide (x.val = c.val)) := by
          funext x
          simp only [decide_eq_decide]
          exact Subtype.ext_iff
        simp only [heq, one_div, inv_mul_eq_div] at hub
        exact mul_comm _ E ▸ (le_div_iff₀ hn).mp hub
    let present := Finset.univ.filter (fun c : C ↦ c ∈ S)
    let absent := Finset.univ.filter (fun c : C ↦ c ∉ S)
    have hsplit : ∑ c ∈ present, H c + ∑ c ∈ absent, H c = ∑ c, H c :=
      Finset.sum_filter_add_sum_filter_not _ _ H
    have hpresent : ∑ c ∈ present, H c = ∑ c : S, H c.val :=
      Finset.sum_subtype present (fun c ↦ by simp [present]) H
    have hpCard : present.card = Fintype.card S := by
      exact (Fintype.card_subtype (fun c : C ↦ c ∈ S)).symm
    have hcard : absent.card + Fintype.card S = Fintype.card C := by
      rw [← hpCard, add_comm, ← Finset.card_univ (α := C)]
      exact Finset.card_filter_add_card_filter_not _
    have habsent : ∑ c ∈ absent, H c = (absent.card : ℝ) * E := by
      rw [show ∑ c ∈ absent, H c = ∑ _c ∈ absent, E from
        Finset.sum_congr rfl (fun c hc ↦ ?_), Finset.sum_const, nsmul_eq_mul]
      have hno : c ∉ S := (Finset.mem_filter.mp hc).2
      exact expectedConditionalEntropy_of_constant μ _
        (fun x y ↦ by
          have hx : x.val ≠ c := fun h ↦ hno (h ▸ x.property)
          have hy : y.val ≠ c := fun h ↦ hno (h ▸ y.property)
          simp [hx, hy]) f
    have hc : (absent.card : ℝ) + Fintype.card S = Fintype.card C := by exact_mod_cast hcard
    rw [← hsplit, hpresent, habsent]
    linarith [congrArg (· * E) hc]

variable {V : Type*} [Fintype V] {G : SimpleGraph V}

open Classical in
/-- The law inside a fixed retained coloring, transported to the available color at
the deleted vertex. -/
theorem conditionalPinnedDeletion_map_available {v : V} {K : Set V}
    {κ : (G.induce K).Coloring C} [Nonempty (PinnedColoring K κ)] (hv : v ∉ K)
    (x : PinnedColoring K κ)
    (ha : 0 < fiberMass (uniformOfFintype (PinnedColoring K κ))
      (deletePinnedColoring v) (deletePinnedColoring v x)) :
    let e := pinnedDeletionFiberEquiv hv (deletePinnedColoring v x)
    let _ : Nonempty (AvailableColors v (deletePinnedColoring v x).val) := ⟨e ⟨x, rfl⟩⟩
    (conditionalPMF (uniformOfFintype (PinnedColoring K κ)) (deletePinnedColoring v)
      (deletePinnedColoring v x) ha).map e =
      uniformOfFintype (AvailableColors v (deletePinnedColoring v x).val) := by
  let r := deletePinnedColoring (κ := κ) v
  let : Nonempty {σ // r σ = r x} := ⟨⟨x, rfl⟩⟩
  let e := pinnedDeletionFiberEquiv hv (r x)
  let : Nonempty (AvailableColors v (r x).val) := ⟨e ⟨x, rfl⟩⟩
  change (conditionalPMF (uniformOfFintype (PinnedColoring K κ)) r (r x) ha).map e = _
  rw [conditional_uniform (deletePinnedColoring v) x ha]
  apply uniformOfFintype_map_equiv

open Classical in
/-- Inside a fixed retained coloring, summing the local indicator entropies
retains at least `q - 2` times the fiber entropy. -/
theorem pinnedDeletion_fiberEntropy_bound {v : V} {K : Set V}
    {κ : (G.induce K).Coloring C} [Nonempty (PinnedColoring K κ)] (hv : v ∉ K)
    (x : PinnedColoring K κ) (f : PinnedColoring K κ → ℝ) (hf : ∀ y, 0 ≤ f y)
    (ha : 0 < fiberMass (uniformOfFintype (PinnedColoring K κ))
      (deletePinnedColoring v) (deletePinnedColoring v x)) :
    let μ := uniformOfFintype (PinnedColoring K κ)
    let r := deletePinnedColoring (κ := κ) v
    ((Fintype.card C : ℝ) - 2) * conditionalEntropy μ r f x ≤
      ∑ c : C, conditionalExpectation μ r
        (conditionalEntropy μ (fun σ ↦ (r σ, decide (σ.val v = c))) f) x := by
  classical
  let μ := uniformOfFintype (PinnedColoring K κ)
  let r := deletePinnedColoring (κ := κ) v
  let τ := r x
  let e := pinnedDeletionFiberEquiv hv τ
  let : Nonempty (AvailableColors v τ.val) := ⟨e ⟨x, rfl⟩⟩
  let p := conditionalPMF μ r τ ha
  let g (a : AvailableColors v τ.val) := f (e.symm a).val
  have hmap : p.map e = uniformOfFintype (AvailableColors v τ.val) :=
    conditionalPinnedDeletion_map_available hv x ha
  have hg : (fun σ : {σ // r σ = τ} ↦ g (e σ)) = fun σ ↦ f σ.val := by
    funext σ
    simp [g]
  have hEnt : entropy (uniformOfFintype (AvailableColors v τ.val)) g =
      conditionalEntropy μ r f x := by
    rw [← hmap, entropy_map_equiv, hg]
    exact (conditionalEntropy_eq_entropy μ r ha f).symm
  have hTerm (c : C) :
      expectedConditionalEntropy (uniformOfFintype (AvailableColors v τ.val))
        (fun a : AvailableColors v τ.val ↦ decide (a.val = c)) g =
      conditionalExpectation μ r
        (conditionalEntropy μ (fun σ ↦ (r σ, decide (σ.val v = c))) f) x := by
    rw [← hmap, expectedConditionalEntropy_map_equiv, hg]
    have he (σ : {σ // r σ = τ}) : (e σ).val = σ.val.val v :=
      pinnedDeletionFiberEquiv_apply hv τ σ
    simp only [he]
    rw [expectedConditionalEntropy_congr_observe _ _
      (fun σ : {σ // r σ = τ} ↦ (r σ.val, decide (σ.val.val v = c))) (by
        intro y z
        simp only [y.property, z.property, Prod.mk.injEq, true_and])]
    exact expectedConditionalEntropy_refinement μ r ha
      (fun σ ↦ (r σ, decide (σ.val v = c))) (fun {_ _} h ↦ congrArg Prod.fst h) f
  have h := palette_colorEntropy_bound (AvailableColors v τ.val) g (fun a ↦ hf (e.symm a).val)
  simpa only [hEnt, hTerm] using h

open Classical in
/-- Averaging the local fiber inequalities gives Equation (12). -/
theorem pinnedDeletion_entropy_sum_bound {v : V} {K : Set V}
    {κ : (G.induce K).Coloring C} [Nonempty (PinnedColoring K κ)] (hv : v ∉ K)
    (f : PinnedColoring K κ → ℝ) (hf : ∀ y, 0 ≤ f y) :
    let μ := uniformOfFintype (PinnedColoring K κ)
    let r := deletePinnedColoring (κ := κ) v
    ((Fintype.card C : ℝ) - 2) * expectedConditionalEntropy μ r f ≤
      ∑ c : C, expectedConditionalEntropy μ (fun σ ↦ (r σ, decide (σ.val v = c))) f := by
  classical
  let μ := uniformOfFintype (PinnedColoring K κ)
  let r := deletePinnedColoring (κ := κ) v
  let k := (Fintype.card C : ℝ) - 2
  let fine (c : C) (σ : PinnedColoring K κ) := (r σ, decide (σ.val v = c))
  have hmass (x : PinnedColoring K κ) : 0 < (μ x).toReal := by
    simp only [μ, uniformOfFintype_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast]
    exact inv_pos.mpr (by exact_mod_cast Fintype.card_pos)
  have hpt (x : PinnedColoring K κ) : k * conditionalEntropy μ r f x ≤
      ∑ c : C, conditionalExpectation μ r (conditionalEntropy μ (fine c) f) x :=
    pinnedDeletion_fiberEntropy_bound hv x f hf (fiberMass_pos μ r (hmass x))
  change k * expectedConditionalEntropy μ r f ≤ ∑ c, expectedConditionalEntropy μ (fine c) f
  calc
    _ = expectation μ (fun x ↦ k * conditionalEntropy μ r f x) := by
      unfold expectedConditionalEntropy expectation
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl (fun _ _ ↦ by ring)
    _ ≤ expectation μ (fun x ↦ ∑ c, conditionalExpectation μ r
          (conditionalEntropy μ (fine c) f) x) :=
      Finset.sum_le_sum (fun x _ ↦ mul_le_mul_of_nonneg_left (hpt x) ENNReal.toReal_nonneg)
    _ = _ := by
      unfold expectation
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl (fun c _ ↦ expectation_conditionalExpectation μ r _)

omit [Fintype C] in
open Classical in
private theorem uniform_indicator_fiberMass_true (S : Set C) [Fintype S] [Nonempty S] (c : C) :
    fiberMass (uniformOfFintype S) (fun a : S ↦ decide (a.val = c)) true =
      if c ∈ S then (Fintype.card S : ℝ)⁻¹ else 0 := by
  classical
  rw [fiberMass]
  by_cases hc : c ∈ S
  · let a : S := ⟨c, hc⟩
    have hfilter (d : DecidablePred (fun a : S ↦ decide (a.val = c) = true)) :
        @Finset.filter S _ d Finset.univ = {a} := by
      ext x
      simp [a, Subtype.ext_iff]
    simp only [hfilter, Finset.sum_singleton, hc, ite_true, uniformOfFintype_apply,
      ENNReal.toReal_inv, ENNReal.toReal_natCast]
  · have hfilter (d : DecidablePred (fun a : S ↦ decide (a.val = c) = true)) :
        @Finset.filter S _ d Finset.univ = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro a ha
      have h : a.val = c := of_decide_eq_true (Finset.mem_filter.mp ha).2
      exact hc (h ▸ a.property)
    simp only [hfilter, Finset.sum_empty, hc, ite_false]

omit [Fintype C] in
private theorem uniform_indicator_fiberMass_false (S : Set C) [Fintype S] [Nonempty S] (c : C) :
    fiberMass (uniformOfFintype S) (fun a : S ↦ decide (a.val = c)) false =
      1 - fiberMass (uniformOfFintype S) (fun a : S ↦ decide (a.val = c)) true := by
  let μ := uniformOfFintype S
  let stat (a : S) := decide (a.val = c)
  have h :
      fiberMass μ stat false + fiberMass μ stat true = 1 := by
    rw [← sum_pmf_toReal μ]
    simp only [fiberMass, Finset.sum_filter, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro a _
    cases stat a <;> simp
  change fiberMass μ stat false = 1 - fiberMass μ stat true
  linarith

omit [Fintype C] in
private theorem uniform_indicator_fiberMass_congr {S T : Set C} [Fintype S] [Fintype T]
    [Nonempty S] [Nonempty T] (hcard : Fintype.card S = Fintype.card T) (c : C)
    (hc : c ∈ S ↔ c ∈ T) (d : Bool) :
    fiberMass (uniformOfFintype S) (fun a : S ↦ decide (a.val = c)) d =
      fiberMass (uniformOfFintype T) (fun a : T ↦ decide (a.val = c)) d := by
  classical
  cases d <;> simp only [uniform_indicator_fiberMass_false, uniform_indicator_fiberMass_true,
    hcard, hc]

private theorem fiberMass_map_equiv' {Y : Type*} [Fintype Y] (μ : PMF X) (e : X ≃ Y)
    (obs : Y → A) (a : A) :
    fiberMass (μ.map e) obs a = fiberMass μ (fun x ↦ obs (e x)) a := by
  classical
  simp only [fiberMass, Finset.sum_filter]
  rw [← e.sum_comp (fun y ↦ if obs y = a then (μ.map e y).toReal else 0)]
  simp only [pmf_map_equiv_apply]

open Classical in
/-- The probability of the deleted vertex's color indicator, conditioned on the
retained coloring, only depends on that retained coloring's color class. -/
theorem pinnedDeletion_indicator_fiberMass_eq {v : V} (hvs : G.IsSimplicial v) {K : Set V}
    {κ : (G.induce K).Coloring C} [Nonempty (PinnedColoring K κ)] (hv : v ∉ K)
    (c : C) (d : Bool) (x y : PinnedColoring K κ)
    (h : (deletePinnedColoring v x).val.colorClass c =
      (deletePinnedColoring v y).val.colorClass c)
    (hx : 0 < fiberMass (uniformOfFintype (PinnedColoring K κ))
      (deletePinnedColoring v) (deletePinnedColoring v x))
    (hy : 0 < fiberMass (uniformOfFintype (PinnedColoring K κ))
      (deletePinnedColoring v) (deletePinnedColoring v y)) :
    let μ := uniformOfFintype (PinnedColoring K κ)
    let r := deletePinnedColoring (κ := κ) v
    fiberMass (conditionalPMF μ r (r x) hx) (fun a ↦ decide (a.val.val v = c)) d =
      fiberMass (conditionalPMF μ r (r y) hy) (fun a ↦ decide (a.val.val v = c)) d := by
  classical
  let μ := uniformOfFintype (PinnedColoring K κ)
  let r := deletePinnedColoring (κ := κ) v
  let bar (z : PinnedColoring K κ) := AvailableColors v (r z).val
  let ez (z : PinnedColoring K κ) := pinnedDeletionFiberEquiv hv (r z)
  let (z : PinnedColoring K κ) : Nonempty (bar z) := ⟨ez z ⟨z, rfl⟩⟩
  have hm (z : PinnedColoring K κ) (hz : 0 < fiberMass μ r (r z)) :
      fiberMass (conditionalPMF μ r (r z) hz) (fun a ↦ decide (a.val.val v = c)) d =
        fiberMass (uniformOfFintype (bar z)) (fun a : bar z ↦ decide (a.val = c)) d := by
    have hmap : (conditionalPMF μ r (r z) hz).map (ez z) = uniformOfFintype (bar z) :=
      conditionalPinnedDeletion_map_available hv z hz
    rw [← hmap, fiberMass_map_equiv']
    have happly (a : {a // r a = r z}) : (ez z a).val = a.val.val v :=
      pinnedDeletionFiberEquiv_apply hv (r z) a
    apply congrArg (fun obs ↦ fiberMass (conditionalPMF μ r (r z) hz) obs d)
    funext a
    simp only [happly]
  change fiberMass (conditionalPMF μ r (r x) hx) (fun a ↦ decide (a.val.val v = c)) d =
    fiberMass (conditionalPMF μ r (r y) hy) (fun a ↦ decide (a.val.val v = c)) d
  rw [hm x hx, hm y hy]
  have hcard : Fintype.card (bar x) = Fintype.card (bar y) := by
    rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card]
    change Nat.card (AvailableColors v (r x).val) = Nat.card (AvailableColors v (r y).val)
    rw [natCard_availableColors v hvs, natCard_availableColors v hvs]
  have hc : c ∈ bar x ↔ c ∈ bar y := not_congr (usedNeighborColors_mem_congr h)
  exact uniform_indicator_fiberMass_congr hcard c hc d

end

end Papers.arxiv_2607_10119
