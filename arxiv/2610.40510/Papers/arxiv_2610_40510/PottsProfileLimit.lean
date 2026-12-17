module

/-
Formalization of Lemma 4.12 of "Zero-freeness for Random Regular Graphs up to the Replica
Symmetry Breaking Threshold" by Zejia Chen, Chunyang Wang and Xinyuan Zhang
(arXiv:2610.40510v2).
-/

public import Papers.arxiv_2610_40510.PottsProfileRigidity
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Topology.Order.Compact
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The mean weighted profile error

Compactness of the marginal polytope upgrades the algebraic characterization at
zero residual to an estimate uniform in the graph size. It also bounds the cost
of retaining a small mass on nonsimple pairings.
-/

public section
namespace Papers.arxiv_2610_40510.PottsEntropy

open Finset Filter Topology
open scoped Finset Papers.arxiv_2610_40510

variable {q n d : ℕ} {β : ℝ}

private abbrev Space (q : ℕ) := (Fin q → ℝ) × (Fin q → Fin q → ℝ)

private lemma cont_ρ (a : Fin q) : Continuous fun x : Space q => x.1 a :=
  (continuous_apply a).comp continuous_fst

private lemma cont_Q (a b : Fin q) : Continuous fun x : Space q => x.2 a b :=
  ((continuous_apply b : Continuous fun f : Fin q → ℝ => f b).comp
    (continuous_apply a : Continuous fun f : Fin q → Fin q → ℝ => f a)).comp continuous_snd

private lemma compact_profiles (q : ℕ) :
    IsCompact {x : Space q | IsEdgeMarginal x.1 x.2} := by
  have hbox : IsCompact (Set.Icc (0 : Space q) 1) := isCompact_Icc
  have hc : IsClosed {x : Space q | IsEdgeMarginal x.1 x.2} := by
    rw [show {x : Space q | IsEdgeMarginal x.1 x.2} =
      (⋂ a, {x : Space q | 0 ≤ x.1 a}) ∩
      ({x : Space q | ∑ a, x.1 a = 1} ∩
      ((⋂ a, ⋂ b, {x : Space q | 0 ≤ x.2 a b}) ∩
      ((⋂ a, ⋂ b, {x : Space q | x.2 a b = x.2 b a}) ∩
      (⋂ a, {x : Space q | ∑ b, x.2 a b = x.1 a})))) by ext x; simp [IsEdgeMarginal]]
    exact (isClosed_iInter fun a => isClosed_le continuous_const (cont_ρ a)).inter
      ((isClosed_eq (continuous_finsetSum _ fun a _ => cont_ρ a) continuous_const).inter
        ((isClosed_iInter fun a => isClosed_iInter fun b =>
          isClosed_le continuous_const (cont_Q a b)).inter
          ((isClosed_iInter fun a => isClosed_iInter fun b =>
            isClosed_eq (cont_Q a b) (cont_Q b a)).inter
            (isClosed_iInter fun a => isClosed_eq
              (continuous_finsetSum _ fun b _ => cont_Q a b) (cont_ρ a)))))
  apply hbox.of_isClosed_subset hc
  rintro ⟨ρ, Q⟩ ⟨hr, hs, hq, _, he⟩
  have hr1 (a) : ρ a ≤ 1 := (single_le_sum (fun b _ => hr b) (mem_univ a)).trans_eq hs
  exact ⟨⟨hr, hq⟩, hr1, fun a b =>
    (single_le_sum (fun c _ => hq a c) (mem_univ b)).trans ((he a).le.trans (hr1 a))⟩

private lemma cont_loss (d q : ℕ) (β : ℝ) :
    Continuous fun x : Space q => |loss d β x.1 x.2| := by
  exact (continuous_const.sub (((continuous_const.mul (continuous_finsetSum _ fun a _ =>
    Real.continuous_mul_log.comp (cont_ρ a))).sub
      (continuous_const.mul (continuous_finsetSum _ fun a _ => continuous_finsetSum _ fun b _ =>
        Real.continuous_mul_log.comp (cont_Q a b)))).add
      ((continuous_const.mul (continuous_finsetSum _ fun a _ =>
        cont_Q a a)).mul continuous_const))).abs

private lemma cont_deviation (q : ℕ) (β : ℝ) :
    Continuous fun x : Space q => imbalance x.1 + residual β x.2 := by
  have h (p : Colors q) : Continuous fun x : Space q => pairMass x.2 p :=
    (cont_Q _ _).mul (cont_Q _ _)
  exact (continuous_finsetSum _ (fun a _ => ((cont_ρ a).sub continuous_const).pow 2)).add
    (continuous_finsetSum _ fun p _ => (((h p).mul continuous_const).sub
      ((h (cross p)).mul continuous_const)).pow 2)

private lemma test_bounded (F : (Fin q → ℝ) → (Fin q → Fin q → ℝ) → ℝ)
    (hcont : Continuous fun x : (Fin q → ℝ) × (Fin q → Fin q → ℝ) => |F x.1 x.2|) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ (ρ : Fin q → ℝ) Q, IsEdgeMarginal ρ Q → |F ρ Q| ≤ M := by
  obtain ⟨M, hM⟩ :=
    (compact_profiles q).exists_bound_of_continuousOn hcont.continuousOn
  refine ⟨max 0 M, le_max_left _ _, fun ρ Q hm => ?_⟩
  have h := hM (ρ, Q) hm
  rw [Real.norm_eq_abs, abs_abs] at h
  exact h.trans (le_max_right _ _)

lemma loss_bounded (d q : ℕ) (β : ℝ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ (ρ : Fin q → ℝ) Q, IsEdgeMarginal ρ Q → |loss d β ρ Q| ≤ M := by
  exact test_bounded (loss d β) (cont_loss d q β)

private lemma test_le (F : (Fin q → ℝ) → (Fin q → Fin q → ℝ) → ℝ)
    (hcont : Continuous fun x : (Fin q → ℝ) × (Fin q → Fin q → ℝ) => |F x.1 x.2|)
    (hz : ∀ ρ Q, IsEdgeMarginal ρ Q → imbalance ρ + residual β Q = 0 → F ρ Q = 0)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (ρ : Fin q → ℝ) Q, IsEdgeMarginal ρ Q →
      |F ρ Q| ≤ ε + C * (imbalance ρ + residual β Q) := by
  let S := {x : Space q | IsEdgeMarginal x.1 x.2} ∩
    {x : Space q | ε ≤ |F x.1 x.2|}
  have hS : IsCompact S := (compact_profiles q).inter_right
    (isClosed_le continuous_const hcont)
  by_cases hne : S.Nonempty
  · obtain ⟨x, hx, hmin⟩ := hS.exists_isMinOn hne (cont_deviation q β).continuousOn
    obtain ⟨M, hM, hm⟩ := test_bounded F hcont
    have hp : 0 < imbalance x.1 + residual β x.2 := by
      refine lt_of_le_of_ne (add_nonneg (sum_nonneg fun _ _ => sq_nonneg _)
        (residual_nonneg _ _)) fun he => ?_
      have h : ε ≤ |F x.1 x.2| := hx.2
      rw [hz _ _ hx.1 he.symm, abs_zero] at h
      exact hε.not_ge h
    refine ⟨M / (imbalance x.1 + residual β x.2), by positivity, fun ρ Q h => ?_⟩
    by_cases ht : ε ≤ |F ρ Q|
    · refine (hm ρ Q h).trans (le_add_of_nonneg_of_le hε.le ?_)
      exact (le_of_eq (div_mul_cancel₀ M hp.ne').symm).trans
        (mul_le_mul_of_nonneg_left (hmin (show (ρ, Q) ∈ S from ⟨h, ht⟩)) (by positivity))
    · exact (le_of_not_ge ht).trans (le_add_of_nonneg_right (mul_nonneg (by positivity)
        (add_nonneg (sum_nonneg fun _ _ => sq_nonneg _) (residual_nonneg _ _))))
  · refine ⟨0, le_rfl, fun ρ Q h => ?_⟩
    rw [zero_mul, add_zero]
    exact le_of_not_ge fun ht => hne ⟨(ρ, Q), h, ht⟩

lemma edge_freq_profile (g : RegPairing d n) (σ : Fin n → Fin q) :
    edgeColorFreq g σ = profileEdgeDensity n d q (spinProfile σ g).2 := by
  ext a b
  simp only [edgeColorFreq, profileEdgeDensity, spinProfile, Nat.cast_mul]

lemma spin_marginal (hd : 1 ≤ d) (hn : 1 ≤ n) {g : RegPairing d n}
    (hg : SimpleGraph.IsPairing g) (σ : Fin n → Fin q) :
    IsEdgeMarginal (profileVertexDensity n q (vertexSpinCount σ)) (edgeColorFreq g σ) := by
  rw [edge_freq_profile]
  exact isEdgeMarginal_of_isFeasibleProfile hd hn
    (mem_feasibleProfilesFinset.mp (spinProfile_mem_feasibleProfilesFinset σ hg))

/-- Absolute error of the first-moment exponent at a realized profile. -/
@[expose] noncomputable def profileError (β : ℝ) (g : RegPairing d n) (σ : Fin n → Fin q) : ℝ :=
  |loss d β (profileVertexDensity n q (vertexSpinCount σ)) (edgeColorFreq g σ)|

/-- Conditional mean absolute error of the first-moment exponent given the pairing. -/
@[expose] noncomputable def avgError (q : ℕ) (β : ℝ) (g : RegPairing d n) : ℝ :=
  ∑ σ, prob q β g σ * profileError β g σ

lemma avgError_nonneg (hq : 2 ≤ q) (hb : 0 < β) (g : RegPairing d n) : 0 ≤ avgError q β g :=
  sum_nonneg fun σ _ => mul_nonneg (prob_pos hq hb g σ).le (abs_nonneg _)

lemma avgError_le (hd : 1 ≤ d) (hn : 1 ≤ n) (hq : 2 ≤ q) (hb : 0 < β)
    {M : ℝ} (hm : ∀ (ρ : Fin q → ℝ) Q, IsEdgeMarginal ρ Q → |loss d β ρ Q| ≤ M)
    {g : RegPairing d n} (hg : SimpleGraph.IsPairing g) : avgError q β g ≤ M := by
  refine (sum_le_sum fun σ _ => mul_le_mul_of_nonneg_left (hm _ _ (spin_marginal hd hn hg σ))
    (prob_pos hq hb g σ).le).trans_eq ?_
  rw [← sum_mul, prob_sum hq hb, one_mul]

private lemma mean_test_le (F : (Fin q → ℝ) → (Fin q → Fin q → ℝ) → ℝ)
    (hd : 1 ≤ d) (hn : 1 ≤ n) (hq : 2 ≤ q) (hb : 0 < β)
    {ε C : ℝ} (hε : 0 < ε)
    (hc : ∀ (ρ : Fin q → ℝ) Q, IsEdgeMarginal ρ Q →
      |F ρ Q| ≤ ε + C * (imbalance ρ + residual β Q)) :
    mean (d := d) (n := n) (fun g => ∑ σ, prob q β g σ *
      |F (profileVertexDensity n q (vertexSpinCount σ)) (edgeColorFreq g σ)|) ≤ ε + C *
      (mean (d := d) (n := n) (fun g => ∑ σ, prob q β g σ *
        imbalance (profileVertexDensity n q (vertexSpinCount σ))) +
      mean (d := d) (n := n) fun g => ∑ σ, prob q β g σ * residual β (edgeColorFreq g σ)) := by
  refine le_trans ?_ (add_le_add (mean_const (d := d) (n := n) hε.le) le_rfl)
  rw [← mean_add, ← mean_scale, ← mean_add]
  refine mean_mono fun g hg => ?_
  refine (sum_le_sum fun σ _ => mul_le_mul_of_nonneg_left (hc _ _ (spin_marginal hd hn hg.1 σ))
    (prob_pos hq hb g σ).le).trans_eq ?_
  simp only [mul_add, sum_add_distrib]
  rw [← sum_mul, prob_sum hq hb, one_mul]
  simp only [mul_sum, mul_left_comm C]

/-- Every continuous observable vanishing at the rigid profile has vanishing
expected absolute value under geometric replica symmetry. -/
theorem profile_test_limit (hd : 1 ≤ d) (hq : 2 ≤ q) (hb : 0 < β) (hb1 : β ≤ 1)
    (hrs : IsReplicaSymmetric (pottsKernel d q) d β)
    (F : (Fin q → ℝ) → (Fin q → Fin q → ℝ) → ℝ)
    (hcont : Continuous fun x : (Fin q → ℝ) × (Fin q → Fin q → ℝ) => |F x.1 x.2|)
    (hz : ∀ ρ Q, IsEdgeMarginal ρ Q → imbalance ρ + residual β Q = 0 → F ρ Q = 0) :
    Tendsto (fun n => mean (d := d) (n := n) (fun g => ∑ σ, prob q β g σ *
      |F (profileVertexDensity n q (vertexSpinCount σ)) (edgeColorFreq g σ)|))
      (admissibleFilter d) (𝓝 0) := by
  refine tendsto_order.mpr ⟨fun _ ha => Eventually.of_forall fun _ =>
    ha.trans_le (mean_nonneg fun g _ =>
      sum_nonneg fun σ _ => mul_nonneg (prob_pos hq hb g σ).le (abs_nonneg _)), fun ε hε => ?_⟩
  obtain ⟨C, _, hc⟩ := test_le F hcont hz (half_pos hε)
  have ht := ((imbalance_limit hq hb hrs).add
    (residual_limit hd hq hb hb1 hrs)).const_mul C
  rw [add_zero, mul_zero] at ht
  filter_upwards [ht.eventually (gt_mem_nhds (half_pos hε)),
    Eventually.filter_mono inf_le_left (eventually_ge_atTop 1)] with n h hn
  exact (mean_test_le F hd hn hq hb (half_pos hε) hc).trans_lt
    ((add_lt_add_right h _).trans_eq (add_halves ε))

/-- The mean absolute profile error goes to zero under replica symmetry. -/
theorem avgError_limit (hd : 1 ≤ d) (hq : 2 ≤ q) (hb : 0 < β) (hb1 : β ≤ 1)
    (hrs : IsReplicaSymmetric (pottsKernel d q) d β) :
    Tendsto (fun n => mean (d := d) (n := n) (avgError q β)) (admissibleFilter d) (𝓝 0) := by
  exact profile_test_limit hd hq hb hb1 hrs (loss d β) (cont_loss d q β)
    (fun _ _ hm h => loss_zero d hq hb hb1 hm h)

end Papers.arxiv_2610_40510.PottsEntropy
