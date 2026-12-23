/-
Copyright (c) 2026 Chunyang Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chunyang Wang
-/
module

public import Papers.arxiv_2609_32357.Horn
public import Papers.arxiv_2609_32357.LawTransfer
public import Papers.arxiv_2609_32357.Retention
import Mathlib.Tactic

/-!
# Random retention for Horn and dual-Horn languages

The algorithm of §4.1 of arXiv:2609.32357v1 uses a uniform threshold followed by
independent occurrence retention. The marginal probability of each retained subset
is the integral of its conditional Bernoulli probability.
-/

namespace Papers.arxiv_2609_32357

public section

noncomputable section

open MeasureTheory TauCeti
open scoped ENNReal

variable {V : Type} [Fintype V]

private def extremalCount (bias : Bool) (I : Instance V) : ℝ :=
  (Finset.univ.filter fun v => I.extremalAssignment bias v = bias).card

private theorem monotone_extremalCount (bias : Bool) : Monotone (extremalCount (V := V) bias) := by
  intro I J hIJ
  exact Nat.cast_le.mpr <| Finset.card_le_card fun v hv =>
    Finset.mem_filter.mpr ⟨Finset.mem_univ v, Instance.extremalAssignment_monotone hIJ bias v
      (Finset.mem_filter.mp hv).2⟩

private theorem hammingDist_extremalAssignment_eq_count_diff {I J : Instance V}
    (hIJ : I ≤ J) (bias : Bool) :
    (hammingDist (I.extremalAssignment bias) (J.extremalAssignment bias) : ℝ) =
      extremalCount bias J - extremalCount bias I := by
  rw [Instance.hammingDist_extremalAssignment_eq_sub hIJ]
  apply Nat.cast_sub
  exact Nat.cast_le.mp (monotone_extremalCount bias hIJ)

private theorem extremalCount_le_maxArity_card {Γ : Language} {I : Instance V}
    (hI : I.Over Γ) (hSat : I.Satisfiable) (bias : Bool) :
    extremalCount bias I ≤ (Γ.maxArity : ℝ) * I.card := by
  classical
  let U := I.bind fun c => c.variables.val
  have hsub : (Finset.univ.filter fun v => I.extremalAssignment bias v = bias) ⊆ U.toFinset := by
    intro v hv
    rw [Multiset.mem_toFinset]
    by_contra hn
    obtain ⟨x, hx⟩ := hSat
    let y := Function.update x v (!bias)
    have hy : I.IsSolution y := by
      intro c hc
      have hneq (i : Fin c.relation.arity) : c.scope i ≠ v := by
        intro heq
        apply hn
        exact Multiset.mem_bind.mpr ⟨c, hc, heq ▸
          Finset.mem_image_of_mem _ (Finset.mem_univ i)⟩
      have heq : (fun i => y (c.scope i)) = fun i => x (c.scope i) := by
        funext i
        exact Function.update_of_ne (hneq i) _ _
      unfold Constraint.Satisfies
      rw [heq]
      exact hx c hc
    have hext := (Instance.extremalAssignment_eq_bias_iff I bias v).mp
      (Finset.mem_filter.mp hv).2 y hy
    cases bias <;> simp [y] at hext
  have hg : U.card ≤ Γ.maxArity * I.card := by
    calc
      U.card ≤ (I.map fun _ => Γ.maxArity).sum := by
        rw [show U = I.bind (fun c => c.variables.val) by rfl, Multiset.card_bind]
        apply Multiset.sum_map_le_sum_map
        intro c hc
        have hcard : c.variables.card ≤ c.relation.arity := by
          simpa only [Constraint.variables, Finset.card_univ, Fintype.card_fin] using
            (Finset.card_image_le (s := Finset.univ) (f := c.scope))
        exact hcard.trans (Language.arity_le_maxArity (hI c hc))
      _ = _ := by simp [Nat.mul_comm]
  unfold extremalCount
  exact_mod_cast (Finset.card_le_card hsub).trans ((Multiset.toFinset_card_le U).trans hg)

omit [Fintype V] in
private theorem violations_le_card_sub {I S : Instance V} (hSI : S ≤ I)
    {x : V → Bool} (hx : S.IsSolution x) : I.violations x ≤ I.card - S.card := by
  classical
  have hs : S.filter (fun c => ¬ c.Satisfies x) = 0 := by
    apply Multiset.eq_zero_of_forall_notMem
    exact fun c hc => (Multiset.mem_filter.mp hc).2 (hx c (Multiset.mem_filter.mp hc).1)
  calc
    I.violations x = ((I - S + S).filter (fun c => ¬ c.Satisfies x)).card := by
      rw [Multiset.add_sub_cancel hSI]
      rfl
    _ = ((I - S).filter (fun c => ¬ c.Satisfies x)).card := by
      rw [Multiset.filter_add, hs, add_zero]
    _ ≤ (I - S).card := Multiset.card_le_card (Multiset.filter_le _ _)
    _ = _ := Multiset.card_sub hSI

private theorem ofReal_sum_multiset {ι : Type} (s : Multiset ι) (w : ι → ℝ)
    (h : ∀ i ∈ s, 0 ≤ w i) :
    ENNReal.ofReal (s.map w).sum = (s.map fun i => ENNReal.ofReal (w i)).sum := by
  induction s using Multiset.induction with
  | empty => simp
  | cons a s ih =>
    have ha := h a (Multiset.mem_cons_self _ _)
    have hs : ∀ i ∈ s, 0 ≤ w i := fun i hi => h i (Multiset.mem_cons_of_mem hi)
    rw [Multiset.map_cons, Multiset.sum_cons, ENNReal.ofReal_add ha]
    · rw [ih hs, Multiset.map_cons, Multiset.sum_cons]
    · exact Multiset.sum_nonneg fun x hx => by
        obtain ⟨i, hi, rfl⟩ := Multiset.mem_map.mp hx
        exact hs i hi

omit [Fintype V] in
private theorem sum_retentionENNReal {ε : ℝ} (hε : 0 < ε) (hε' : ε ≤ 1)
    (I : Instance V) :
    (I.powerset.map fun S => ENNReal.ofReal (averagedRetentionWeight ε I S)).sum = 1 := by
  rw [← ofReal_sum_multiset _ _ (fun S _ => averagedRetentionWeight_nonneg I S hε.le hε'),
    averagedRetentionWeight_sum I hε, ENNReal.ofReal_one]

/-- Definition 4.2. Use the least solution for Horn (bias=true) and greatest solution
for dual-Horn (bias=false), after independent retention with a uniform threshold. -/
def hornRetention (bias : Bool) (ε : ℝ) (hε : 0 < ε) (hε' : ε ≤ 1) : Algorithm := fun I =>
  OutputLaw.multisetMixture I.powerset (fun S => ENNReal.ofReal (averagedRetentionWeight ε I S))
    (sum_retentionENNReal hε hε' I) (fun S => OutputLaw.dirac (Instance.extremalAssignment S bias))

/-- Expectations of the Horn algorithm are the retention-weighted values at the
extremal assignments. -/
theorem integral_hornRetention [DecidableEq V] (bias : Bool) {ε : ℝ}
    (hε : 0 < ε) (hε' : ε ≤ 1) (I : Instance V) (f : HammingAssignment V → ℝ) :
    (∫ x, f x ∂(hornRetention bias ε hε hε' I).measure) =
      (I.powerset.map fun S => averagedRetentionWeight ε I S *
        f (Hamming.toHamming (Instance.extremalAssignment S bias))).sum := by
  unfold hornRetention
  rw [OutputLaw.integral_multisetMixture]
  apply congrArg Multiset.sum
  apply Multiset.map_congr rfl
  intro S _
  rw [ENNReal.toReal_ofReal (averagedRetentionWeight_nonneg _ _ hε.le hε'),
    OutputLaw.measure_dirac, integral_dirac]

private theorem measure_inj {μ ν : OutputLaw V} (hmeas : μ.measure = ν.measure) :
    μ = ν := by
  apply WassersteinSpace.ext
  exact Subtype.ext hmeas

private theorem wasserstein_hornRetention_cons_le [DecidableEq V] (bias : Bool) {ε : ℝ}
    (hε : 0 < ε) (hε' : ε ≤ 1) (J : Instance V) (c : Constraint V) :
    wasserstein (hornRetention bias ε hε hε' (c ::ₘ J)) (hornRetention bias ε hε hε' J) ≤
      (J.powerset.map fun S => averagedRetentionWeight ε (c ::ₘ J) (c ::ₘ S) *
        (extremalCount bias (c ::ₘ S) - extremalCount bias S)).sum := by
  classical
  let caseset : Multiset (Instance V ⊕ Instance V) :=
    J.powerset.map Sum.inl + J.powerset.map Sum.inr
  let before : Instance V ⊕ Instance V → Instance V := Sum.elim id (fun S => c ::ₘ S)
  let after : Instance V ⊕ Instance V → Instance V := Sum.elim id id
  let w : Instance V ⊕ Instance V → ℝ≥0∞ :=
    fun s => ENNReal.ofReal (averagedRetentionWeight ε (c ::ₘ J) (before s))
  let law (S : Instance V) := OutputLaw.dirac (S.extremalAssignment bias)
  have hbefore : caseset.map before = (c ::ₘ J).powerset := by
    simp [caseset, before, Multiset.powerset_cons, Multiset.map_map, Function.comp_def]
  have hw : (caseset.map w).sum = 1 := by
    have heq : caseset.map w = ((c ::ₘ J).powerset.map
        fun S => ENNReal.ofReal (averagedRetentionWeight ε (c ::ₘ J) S)) := by
      rw [← hbefore, Multiset.map_map]
      rfl
    rw [heq]
    exact sum_retentionENNReal hε hε' (c ::ₘ J)
  have hfst : hornRetention bias ε hε hε' (c ::ₘ J) =
      OutputLaw.multisetMixture caseset w hw (law ∘ before) := by
    apply measure_inj
    simp only [hornRetention, OutputLaw.measure_multisetMixture, law, w, Function.comp_def]
    rw [← hbefore, Multiset.map_map]
    rfl
  have hsnd : hornRetention bias ε hε hε' J =
      OutputLaw.multisetMixture caseset w hw (law ∘ after) := by
    apply measure_inj
    simp only [hornRetention, OutputLaw.measure_multisetMixture, caseset, w, law,
      before, after, Function.comp_def, Multiset.map_add, Multiset.sum_add,
      Multiset.map_map, Sum.elim_inl, Sum.elim_inr, id_eq]
    rw [← Multiset.sum_map_add]
    apply congrArg Multiset.sum (Multiset.map_congr rfl ?_)
    intro S hS
    rw [← add_smul, ← ENNReal.ofReal_add
      (averagedRetentionWeight_nonneg _ _ hε.le hε')
      (averagedRetentionWeight_nonneg _ _ hε.le hε'),
      averagedRetentionWeight_cons_add c (Multiset.mem_powerset.mp hS) ε]
  rw [hfst, hsnd]
  refine (wasserstein_multisetMixture_le caseset w hw (law ∘ before) (law ∘ after)).trans_eq ?_
  simp only [caseset, w, law, before, after, Function.comp_def, Multiset.map_add,
    Multiset.map_map, Multiset.sum_add, Sum.elim_inl, Sum.elim_inr, id_eq, wasserstein_self,
    mul_zero, Multiset.map_const', Multiset.sum_replicate, nsmul_zero, zero_add]
  apply congrArg Multiset.sum (Multiset.map_congr rfl ?_)
  intro S _
  rw [ENNReal.toReal_ofReal (averagedRetentionWeight_nonneg _ _ hε.le hε'),
    wasserstein_comm, wasserstein_dirac_dirac,
    hammingDist_extremalAssignment_eq_count_diff (Multiset.le_cons_self _ _)]

/-- The Horn and dual-Horn retention algorithm has the claimed approximation guarantee. -/
theorem hornRetention_approximates {Γ : Language} (bias : Bool) (hΓ : Γ.HornAt bias)
    {ε : ℝ} (hε : 0 < ε) (hε' : ε ≤ 1) :
    Approximates (hornRetention bias ε hε hε') Γ ε := by
  intro V _ _ I hI hSat
  unfold expectedViolations hornRetention
  rw [OutputLaw.integral_multisetMixture]
  calc
    _ ≤ (I.powerset.map fun S => averagedRetentionWeight ε I S * ((I.card : ℝ) - S.card)).sum := by
      apply Multiset.sum_map_le_sum_map
      intro S hS
      rw [ENNReal.toReal_ofReal (averagedRetentionWeight_nonneg _ _ hε.le hε'),
        OutputLaw.measure_dirac, integral_dirac]
      simp only [Hamming.ofHamming_toHamming]
      have hSI := Multiset.mem_powerset.mp hS
      apply mul_le_mul_of_nonneg_left _ (averagedRetentionWeight_nonneg _ _ hε.le hε')
      rw [← Nat.cast_sub (Multiset.card_le_card hSI)]
      exact_mod_cast violations_le_card_sub hSI
        (Instance.extremalAssignment_isSolution hΓ (Instance.over_of_le hSI hI)
          (Instance.satisfiable_of_le hSI hSat))
    _ ≤ _ := sum_averagedRetentionWeight_missing_le I hε

/-- The upper bound in §4.1 with explicit constant equal to the maximum relation arity. -/
theorem hornRetention_averageSensitivity_le {Γ : Language} (bias : Bool)
    {ε : ℝ} (hε : 0 < ε) (hε' : ε ≤ 1) [DecidableEq V] (I : Instance V) (hI : I.Over Γ)
    (hSat : I.Satisfiable) :
    averageSensitivity (hornRetention bias ε hε hε') I ≤ (Γ.maxArity : ℝ) / ε := by
  by_cases h0 : I = 0
  · subst I
    rw [averageSensitivity_empty]
    positivity
  have hcard : (0 : ℝ) < I.card := by
    exact_mod_cast Multiset.card_pos.mpr h0
  rw [averageSensitivity_eq_div _ _ h0, div_le_iff₀ hcard]
  calc
    _ ≤ (I.map fun c => ε⁻¹ * ∫ p in (1 - ε)..1,
        p * retentionInfluence I (extremalCount bias) c p).sum := by
      apply Multiset.sum_map_le_sum_map
      intro c hc
      have hle := wasserstein_hornRetention_cons_le bias hε hε' (I.erase c) c
      rw [Multiset.cons_erase hc] at hle
      exact hle.trans_eq (averagedRetention_cons_diff I c hc ε (extremalCount bias))
    _ = ε⁻¹ * ∫ p in (1 - ε)..1,
        (I.map fun c => p * retentionInfluence I (extremalCount bias) c p).sum := by
      rw [Multiset.sum_map_mul_left, integral_sum_retentionInfluence]
    _ ≤ ε⁻¹ * (extremalCount bias I - extremalCount bias (0 : Instance V)) :=
      mul_le_mul_of_nonneg_left
        (integral_retentionInfluence_le I (monotone_extremalCount bias) hε.le hε')
        (inv_nonneg.mpr hε.le)
    _ ≤ (Γ.maxArity : ℝ) / ε * I.card := by
      have hzero : 0 ≤ extremalCount bias (0 : Instance V) := Nat.cast_nonneg _
      calc
        _ ≤ ε⁻¹ * ((Γ.maxArity : ℝ) * I.card) :=
          mul_le_mul_of_nonneg_left
            ((sub_le_self _ hzero).trans (extremalCount_le_maxArity_card hI hSat bias))
            (inv_nonneg.mpr hε.le)
        _ = _ := by ring

/-- The Horn and dual-Horn upper bound of §4.1, attained by uniform-threshold retention. -/
theorem hornRetention_guarantees {Γ : Language} (bias : Bool) (hΓ : Γ.HornAt bias)
    {ε : ℝ} (hε : 0 < ε) (hε' : ε ≤ 1) :
    Approximates (hornRetention bias ε hε hε') Γ ε ∧
      ∀ {W : Type} [Fintype W] [DecidableEq W] (I : Instance W),
        I.Over Γ → I.Satisfiable →
          averageSensitivity (hornRetention bias ε hε hε') I ≤ (Γ.maxArity : ℝ) / ε :=
  ⟨hornRetention_approximates bias hΓ hε hε',
    fun I hI hSat => hornRetention_averageSensitivity_le bias hε hε' I hI hSat⟩

end

end

end Papers.arxiv_2609_32357
