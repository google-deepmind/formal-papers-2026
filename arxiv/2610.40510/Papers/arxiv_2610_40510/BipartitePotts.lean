module

/-
Formalization of Appendix A.4 of "Zero-freeness for Random Regular Graphs up to the Replica
Symmetry Breaking Threshold" by Zejia Chen, Chunyang Wang and Xinyuan Zhang
(arXiv:2610.40510v2).
-/

public import Papers.arxiv_2610_40510.PottsVariationalBridges
public import Papers.arxiv_2610_40510.VariationalRSConverse
public import Papers.arxiv_2610_40510.RevealedEntropy
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The bipartite Potts free energy

The zero-reveal entropy bound applies whenever the Bethe functional is nonpositive,
including equality at additional maximizers. Gaussian concentration transfers the
normalized mean to the loop-free law. Together with the fractional-moment gap, this
proves both alternatives in Lemma A.4.
-/

public section
namespace Papers.arxiv_2610_40510

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped BigOperators ENNReal Finset ProbabilityTheory

variable {d q n : ℕ} {β : ℝ}

private lemma loopfree_prob_lower (hd : 3 ≤ d) :
    ∃ p : ℝ, 0 < p ∧ ∀ᶠ (n : ℕ) in admissibleFilter d,
      AdmissibleN d n ∧ p ≤ (cmMeasure d n).real {g | IsLoopFreePairing g} := by
  obtain ⟨p, hp, hs⟩ := simplicity_prob_lower hd
  refine ⟨p, hp, ?_⟩
  filter_upwards [Filter.mem_inf_of_left hs,
    Filter.mem_inf_of_right (Filter.mem_principal_self _)] with n hn ha
  have : IsProbabilityMeasure (cmMeasure d n) := isProbabilityMeasure_cmMeasure ha
  exact ⟨ha, (hn ha).trans (measureReal_mono (fun _ hg => ⟨hg.1, hg.2.1⟩))⟩

private lemma loopfree_probability (ha : AdmissibleN d n)
    (h : 0 < (cmMeasure d n).real {g | IsLoopFreePairing g}) :
    IsProbabilityMeasure (cmLoopFreeMeasure d n) := by
  have : IsProbabilityMeasure (cmMeasure d n) := isProbabilityMeasure_cmMeasure ha
  exact cond_isProbabilityMeasure fun h0 =>
    h.ne' (by rw [Measure.real, h0, ENNReal.toReal_zero])

private lemma ae_pairing_loopfree :
    ∀ᵐ g ∂cmLoopFreeMeasure d n, SimpleGraph.IsPairing g := by
  have h : ∀ᵐ g ∂cmLoopFreeMeasure d n, IsLoopFreePairing g :=
    ae_cond_mem (Set.toFinite _).measurableSet
  exact h.mono fun _ hg => hg.1

/-- Conditioning on no loops changes the normalized mean by at most a constant
times the inverse square root of the graph order. -/
private lemma loopfree_mean_zero (hd : 3 ≤ d) {X : ∀ n, RegPairing d n → ℝ}
    (hmean : Tendsto (fun n : ℕ => (∫ g, X n g ∂cmMeasure d n) / (n : ℝ))
      (admissibleFilter d) (𝓝 0))
    (hconc : ∃ c > 0, ∀ n ≥ 1, Even (d * n) → ∀ u ≥ 0,
      (cmMeasure d n).real {g | u ≤ |X n g - ∫ τ, X n τ ∂cmMeasure d n|} ≤
        2 * Real.exp (-c * u ^ 2 / (n : ℝ))) :
    Tendsto (fun n : ℕ => (∫ g, X n g ∂cmLoopFreeMeasure d n) / (n : ℝ))
      (admissibleFilter d) (𝓝 0) := by
  obtain ⟨c, hc, htail⟩ := hconc
  obtain ⟨p, hp, hs⟩ := loopfree_prob_lower hd
  have hsqrt : Tendsto (fun n : ℕ => (gaussianL1Const c / p) / Real.sqrt (n : ℝ))
      atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [hs, Filter.mem_inf_of_left (hsqrt.eventually (gt_mem_nhds (half_pos hε))),
    Metric.tendsto_nhds.mp hmean _ (half_pos hε)] with n h he hn
  obtain ⟨ha, hb⟩ := h
  have hn1 : 1 ≤ n := by have := ha.2.1; omega
  have hn0 : 0 < (n : ℝ) := Nat.cast_pos.mpr hn1
  have hroot := Real.sqrt_pos.mpr hn0
  have : IsProbabilityMeasure (cmMeasure d n) := isProbabilityMeasure_cmMeasure ha
  have hdev := abs_integral_cond_sub_le_of_gaussian_tail hc hn1 (htail n hn1 ha.2.2)
    (hp.trans_le hb)
  have hdiff : dist ((∫ g, X n g ∂cmLoopFreeMeasure d n) / (n : ℝ))
      ((∫ g, X n g ∂cmMeasure d n) / (n : ℝ)) < ε / 2 := by
    rw [Real.dist_eq, ← sub_div, abs_div, abs_of_pos hn0]
    refine lt_of_le_of_lt ?_ he
    have hu := mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_left (gaussianL1Const_nonneg c) hp hb) hroot.le
    refine (div_le_div_of_nonneg_right (hdev.trans hu) hn0.le).trans_eq ?_
    field_simp
    rw [Real.sq_sqrt hn0.le]
  exact lt_of_le_of_lt (dist_triangle _ _ _) ((add_lt_add hdiff hn).trans_eq (add_halves ε))

/-- Variational nonpositivity implies the bipartite Bethe prediction, even when
the maximizer need not be unique. -/
theorem bipartite_potts_limit_of_variational (hd : 3 ≤ d) (hq : 2 ≤ q)
    (hb : 0 < β) (hb1 : β < 1) (hv : IsVariationalRS (pottsKernel d q) (d : ℝ) β) :
    Tendsto (fun n : ℕ => 1 / (n : ℝ) *
      ∫ g, Real.log (pottsPartitionFnPairing g q (β : ℂ)).re ∂cmLoopFreeMeasure d n)
      (admissibleFilter d) (𝓝 (pottsPhi d q (β : ℂ)).re) := by
  have hk := safeBetheKernel_potts d hq hb hb1.le
  have hconc := cm_log_partialPartitionFn_concentration_potts (by omega : 1 ≤ d) hq hb hb1.le
  have hcm := cm_mean_log_of_sublinear_entropy hk
    (partialFirstMoment_log_div_n_tendsto_zero (by omega) hk)
    (planted_kl_div_n_tendsto_zero_of_variational (by omega) hk hv) hconc
  have ht := loopfree_mean_zero hd
    (X := fun _ g => Real.log (partialPartitionFn (pottsKernel d q) g β)) hcm hconc
  obtain ⟨p, hp, hs⟩ := loopfree_prob_lower hd
  have hlim := ht.const_add (pottsPhi d q (β : ℂ)).re
  rw [add_zero] at hlim
  refine hlim.congr' ?_
  filter_upwards [hs] with n h
  obtain ⟨ha, hlo⟩ := h
  have hn : 0 < (n : ℝ) := Nat.cast_pos.mpr (by have := ha.2.1; omega)
  have : IsProbabilityMeasure (cmLoopFreeMeasure d n) := loopfree_probability ha (hp.trans_le hlo)
  have heq := integral_congr_ae (ae_pairing_loopfree (d := d) (n := n) |>.mono
    (potts_log_pairing_eq_shift hq hb hb1.le))
  rw [heq, integral_add Integrable.of_finite Integrable.of_finite, integral_const,
    probReal_univ, one_smul]
  field_simp

/-- The constant coloring alone is enough to give a uniform lower bound. This
ensures that the real limsup in the strict alternative is taken on a bounded tail. -/
private lemma loopfree_mean_lower (hd : 3 ≤ d) (hq : 2 ≤ q) (hb : 0 < β) :
    ∀ᶠ (n : ℕ) in admissibleFilter d,
      (d : ℝ) / 2 * Real.log β ≤ 1 / (n : ℝ) *
        ∫ g, Real.log (pottsPartitionFnPairing g q (β : ℂ)).re ∂cmLoopFreeMeasure d n := by
  classical
  obtain ⟨p, hp, hs⟩ := loopfree_prob_lower hd
  filter_upwards [hs] with n h
  obtain ⟨ha, hlo⟩ := h
  have hn : 0 < (n : ℝ) := Nat.cast_pos.mpr (by have := ha.2.1; omega)
  have : IsProbabilityMeasure (cmLoopFreeMeasure d n) := loopfree_probability ha (hp.trans_le hlo)
  let σ : Fin n → Fin q := fun _ => ⟨0, by omega⟩
  have hpt : ∀ᵐ g ∂cmLoopFreeMeasure d n, (n : ℝ) * ((d : ℝ) / 2 * Real.log β) ≤
      Real.log (pottsPartitionFnPairing g q (β : ℂ)).re := by
    filter_upwards [ae_pairing_loopfree] with g hg
    have he : 2 * pottsMonoCountPairing g σ = n * d := by
      rw [two_mul_pottsMonoCountPairing hg]
      simp [σ]
    have he' : 2 * (pottsMonoCountPairing g σ : ℝ) = (n : ℝ) * d := by exact_mod_cast he
    have hZ : β ^ pottsMonoCountPairing g σ ≤ (pottsPartitionFnPairing g q (β : ℂ)).re := by
      simp only [pottsPartitionFnPairing, Complex.re_sum, ← Complex.ofReal_pow, Complex.ofReal_re]
      exact Finset.single_le_sum (f := fun x : Fin n → Fin q => β ^ pottsMonoCountPairing g x)
        (fun _ _ => by positivity) (Finset.mem_univ σ)
    refine le_trans ?_ (Real.log_le_log (by positivity) hZ)
    rw [Real.log_pow]
    exact le_of_eq (by linear_combination -(Real.log β / 2) * he')
  have hi := integral_mono_ae (Integrable.of_finite (μ := cmLoopFreeMeasure d n))
    Integrable.of_finite hpt
  rw [integral_const, probReal_univ, one_smul] at hi
  exact le_trans (le_of_eq (by field_simp))
    (mul_le_mul_of_nonneg_left hi (by positivity : 0 ≤ 1 / (n : ℝ)))

/-- **Lemma A.4 (bipartite factor-graph Potts free energy).** The bipartite Bethe maximum
is attained. The normalized loop-free mean converges to the replica-symmetric value if
and only if the maximum equals that value. A larger maximum gives a strict limsup gap. -/
theorem bipartite_potts_free_energy (hd : 3 ≤ d) (hq : 2 ≤ q) (hb : 0 < β) (hb1 : β < 1) :
    let φ := (pottsPhi d q (β : ℂ)).re
    let F := fun n : ℕ => 1 / (n : ℝ) *
      ∫ g, Real.log (pottsPartitionFnPairing g q (β : ℂ)).re ∂cmLoopFreeMeasure d n
    ∃ B : ℝ, IsGreatest (pottsBipBetheFunctional d q β ''
        CavityMessageDist (fun a => ((pottsKernel d q).π (β : ℂ) a).re)) B ∧
      φ ≤ B ∧ (Tendsto F (admissibleFilter d) (𝓝 φ) ↔ B = φ) ∧
      (φ < B → limsup F (admissibleFilter d) < φ) := by
  intro φ F
  have : (admissibleFilter d).NeBot := neBot_admissibleFilter hd
  have hk := safeBetheKernel_potts d hq hb hb1.le
  obtain ⟨ν, hν, hνmax, hνval⟩ := exists_maximizer_revealedBetheFunctional hk d 0
  let B := pottsBipBetheFunctional d q β ν
  have hmax (μ) (hμ : μ ∈ CavityMessageDist (fun a => ((pottsKernel d q).π (β : ℂ) a).re)) :
      pottsBipBetheFunctional d q β μ ≤ B := by
    unfold B
    rw [pottsBipBetheFunctional_eq hq hb.le hb1.le hμ,
      pottsBipBetheFunctional_eq hq hb.le hb1.le hν]
    exact add_le_add_right (by simpa [revealedBetheFunctional] using hνmax μ hμ) _
  have hge : φ ≤ B := by
    have h := maxRevealedBethe_nonneg hk d 0
    rw [hνval] at h
    unfold B
    rw [pottsBipBetheFunctional_eq hq hb.le hb1.le hν]
    exact le_add_of_nonneg_right (by simpa [revealedBetheFunctional] using h)
  have hgap (h : φ < B) : limsup F (admissibleFilter d) < φ := by
    obtain ⟨δ, hδ, hu⟩ := bipartite_potts_free_energy_criterion hd hq hb hb1 ⟨ν, hν, h⟩
    have hl := isCoboundedUnder_le_of_eventually_le (admissibleFilter d)
      (loopfree_mean_lower hd hq hb)
    exact (limsup_le_of_le hl hu).trans_lt (sub_lt_self _ hδ)
  refine ⟨B, ⟨⟨ν, hν, rfl⟩, ?_⟩, hge, ⟨?_, ?_⟩, hgap⟩
  · rintro _ ⟨μ, hμ, rfl⟩
    exact hmax μ hμ
  · intro ht
    exact le_antisymm (le_of_not_gt fun h => (hgap h).ne ht.limsup_eq) hge
  · intro he
    apply bipartite_potts_limit_of_variational hd hq hb hb1
    intro μ hμ
    have h := (hmax μ hμ).trans_eq he
    rw [pottsBipBetheFunctional_eq hq hb.le hb1.le hμ] at h
    rw [betheFunctional_natCast]
    exact nonpos_of_add_le_right h

end Papers.arxiv_2610_40510
