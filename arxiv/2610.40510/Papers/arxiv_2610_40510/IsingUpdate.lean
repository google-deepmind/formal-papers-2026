module

/-
Formalization of Section 1.1, Eq. (5) of "Zero-freeness for Random Regular Graphs up to the Replica
Symmetry Breaking Threshold" by Zejia Chen, Chunyang Wang and Xinyuan Zhang
(arXiv:2610.40510v2).
-/

public import Papers.arxiv_2610_40510.IsingEdge
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The tilted binary cavity update

For a tuple of incoming messages the two conditional likelihoods have mean one.
Their average is the density of the observed tuple. Under that density the posterior
spin bias has mean zero, and its second moment grows by at most `θ² Var(μ)` per input.
-/

public section
namespace Papers.arxiv_2610_40510.Ising
open MeasureTheory BetheVariation
open scoped ENNReal

variable {n : ℕ} {θ : ℝ}

/-- Likelihood conditional on one of the two root spins. The other spin replaces `θ` by `-θ`. -/
@[expose] noncomputable def like (θ : ℝ) (z : Fin n → Msg) : ℝ :=
  ∏ i, (1 - θ * bias (z i))

/-- Likelihood averaged over the uniform root. -/
@[expose] noncomputable def weight (θ : ℝ) (z : Fin n → Msg) : ℝ :=
  (like θ z + like (-θ) z) / 2

/-- Unnormalized difference of the two posterior probabilities. -/
@[expose] noncomputable def diff (θ : ℝ) (z : Fin n → Msg) : ℝ :=
  (like θ z - like (-θ) z) / 2

/-- Bias of the posterior spin law. -/
@[expose] noncomputable def post (θ : ℝ) (z : Fin n → Msg) : ℝ :=
  diff θ z / weight θ z

lemma cts_like (θ : ℝ) : Continuous (like (n := n) θ) :=
  continuous_finsetProd _ fun i _ =>
    continuous_const.sub (continuous_const.mul (cts_bias.comp (continuous_apply i)))

lemma cts_weight (θ : ℝ) : Continuous (weight (n := n) θ) :=
  ((cts_like θ).add (cts_like (-θ))).div_const 2

lemma cts_diff (θ : ℝ) : Continuous (diff (n := n) θ) :=
  ((cts_like θ).sub (cts_like (-θ))).div_const 2

lemma like_pos (hθ : |θ| < 1) (z : Fin n → Msg) : 0 < like θ z := by
  refine Finset.prod_pos fun i _ => sub_pos.mpr ((le_abs_self _).trans_lt ?_)
  rw [abs_mul]
  exact (mul_le_of_le_one_right (abs_nonneg _) (abs_bias _)).trans_lt hθ

lemma weight_pos (hθ : |θ| < 1) (z : Fin n → Msg) : 0 < weight θ z := by
  have h1 := like_pos hθ z
  have h2 := like_pos (show |-θ| < 1 by rwa [abs_neg]) z
  unfold weight
  positivity

lemma post_bound (hθ : |θ| < 1) (z : Fin n → Msg) : |post θ z| ≤ 1 := by
  have h1 := like_pos hθ z
  have h2 := like_pos (show |-θ| < 1 by rwa [abs_neg]) z
  rw [post, abs_div, abs_of_pos (weight_pos hθ _), div_le_iff₀ (weight_pos hθ _), abs_le]
  unfold diff weight
  constructor <;> linarith

lemma cts_post (hθ : |θ| < 1) : Continuous (post (n := n) θ) :=
  (cts_diff θ).div (cts_weight θ) fun z => (weight_pos hθ z).ne'

lemma weight_post (hθ : |θ| < 1) (z : Fin n → Msg) : weight θ z * post θ z = diff θ z :=
  mul_div_cancel₀ _ (weight_pos hθ _).ne'

lemma like_cons (θ : ℝ) (x : Msg) (z : Fin n → Msg) :
    like θ (Fin.cons x z) = (1 - θ * bias x) * like θ z := by
  simp only [like, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ]

lemma weight_cons (hθ : |θ| < 1) (x : Msg) (z : Fin n → Msg) :
    weight θ (Fin.cons x z) = weight θ z * (1 - post θ z * (θ * bias x)) := by
  rw [mul_sub, mul_one, ← mul_assoc, weight_post hθ]
  simp only [weight, diff, like_cons]
  ring

lemma post_cons (hθ : |θ| < 1) (x : Msg) (z : Fin n → Msg) :
    post θ (Fin.cons x z) = (post θ z - θ * bias x) / (1 - post θ z * (θ * bias x)) := by
  have he : diff θ (Fin.cons x z) = weight θ z * (post θ z - θ * bias x) := by
    rw [mul_sub, weight_post hθ]
    simp only [weight, diff, like_cons]
    ring
  rw [post, he, weight_cons hθ, mul_div_mul_left _ _ (weight_pos hθ _).ne']

lemma mean_like {μ : Law} (hμ : μ ∈ CavityMessageDist (fun _ => 1 / 2)) (θ : ℝ) (n : ℕ) :
    iid μ (like (n := n) θ) = 1 := by
  induction n with
  | zero =>
    rw [iid, iid_zero]
    simp [like]
  | succ n ih =>
    rw [iid_eq _ (cts_like θ)]
    have he : oneCoord μ (like (n := n + 1) θ) = like θ := by
      funext z
      unfold oneCoord
      simp only [like_cons]
      rw [integral_mul_const, integral_sub (integrable_const _)
        ((int_cts cts_bias).const_mul _), integral_const, probReal_univ, one_smul,
        integral_const_mul, mean_bias hμ, mul_zero, sub_zero, one_mul]
    rwa [he]

lemma mean_weight {μ : Law} (hμ : μ ∈ CavityMessageDist (fun _ => 1 / 2)) (θ : ℝ) (n : ℕ) :
    iid μ (weight (n := n) θ) = 1 := by
  have h1 := mean_like hμ θ n
  have h2 := mean_like hμ (-θ) n
  unfold iid at *
  unfold weight
  rw [integral_div, integral_add (int_cts (cts_like _)) (int_cts (cts_like _)), h1, h2]
  norm_num

lemma mean_diff {μ : Law} (hμ : μ ∈ CavityMessageDist (fun _ => 1 / 2)) (θ : ℝ) (n : ℕ) :
    iid μ (diff (n := n) θ) = 0 := by
  have h1 := mean_like hμ θ n
  have h2 := mean_like hμ (-θ) n
  unfold iid at *
  unfold diff
  rw [integral_div, integral_sub (int_cts (cts_like _)) (int_cts (cts_like _)), h1, h2]
  norm_num

private noncomputable def msg (b : ℝ) (hb : |b| ≤ 1) : Msg :=
  ⟨![(1 + b) / 2, (1 - b) / 2], fun i => by
    fin_cases i <;> simp <;> linarith [(abs_le.mp hb).1, (abs_le.mp hb).2],
    by simp [Fin.sum_univ_two]; ring⟩

private lemma bias_msg (b : ℝ) (hb : |b| ≤ 1) : bias (msg b hb) = b := by
  simp [bias, msg]
  ring

/-- Distribution of the posterior message under the likelihood-tilted product law. -/
theorem exists_update {μ : Law} (hμ : μ ∈ CavityMessageDist (fun _ => 1 / 2))
    (hθ : |θ| < 1) (n : ℕ) :
    ∃ ν : Law, ν ∈ CavityMessageDist (fun _ => 1 / 2) ∧
      ∀ g : ℝ → ℝ, Continuous g → (∫ x, g (bias x) ∂(ν : Measure Msg)) =
        iid μ (fun z : Fin n → Msg => weight θ z * g (post θ z)) := by
  let ρ := Measure.pi fun _ : Fin n => (μ : Measure Msg)
  let w := fun z : Fin n → Msg => ENNReal.ofReal (weight θ z)
  let F := fun z : Fin n → Msg => msg (post θ z) (post_bound hθ z)
  have hc : Continuous F := by
    refine Continuous.subtype_mk (continuous_pi fun i => ?_) _
    fin_cases i
    · exact (continuous_const.add (cts_post hθ)).div_const 2
    · exact (continuous_const.sub (cts_post hθ)).div_const 2
  have hp : IsProbabilityMeasure ((ρ.withDensity w).map F) := by
    constructor
    rw [Measure.map_apply hc.measurable MeasurableSet.univ, Set.preimage_univ,
      withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    have hw := ofReal_integral_eq_lintegral_ofReal (μ := ρ) (int_cts (cts_weight θ))
      (ae_of_all _ fun z => (weight_pos hθ z).le)
    have h1 : (∫ z, weight θ z ∂ρ) = 1 := mean_weight hμ θ n
    rwa [h1, ENNReal.ofReal_one, eq_comm] at hw
  let ν : Law := ⟨_, hp⟩
  have he (g : ℝ → ℝ) (hg : Continuous g) : (∫ x, g (bias x) ∂(ν : Measure Msg)) =
      iid μ (fun z : Fin n → Msg => weight θ z * g (post θ z)) := by
    change (∫ x, g (bias x) ∂(ρ.withDensity w).map F) = _
    rw [integral_map (f := fun x => g (bias x)) hc.measurable.aemeasurable
        (hg.comp cts_bias).aestronglyMeasurable,
      integral_withDensity_eq_integral_toReal_smul
        (show Measurable w from (cts_weight θ).measurable.ennreal_ofReal)
        (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
    simp only [w, F, ENNReal.toReal_ofReal (weight_pos hθ _).le, smul_eq_mul, bias_msg]
    rfl
  refine ⟨ν, mem_of_mean_bias ?_, he⟩
  have hm := he id continuous_id
  simp only [id_eq, weight_post hθ, mean_diff hμ] at hm
  exact hm

private lemma step_bound {u y : ℝ} (hu : |u| ≤ 1) (hy : |y| < 1) :
    (1 - u * y) * ((u - y) / (1 - u * y)) ^ 2 ≤
      u ^ 2 + (u ^ 3 - 2 * u) * y + y ^ 2 + u * y ^ 3 := by
  have hp : 0 < 1 - u * y := by
    refine sub_pos.mpr ((le_abs_self _).trans_lt ?_)
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) hu).trans_lt hy
  have he : 0 ≤ 2 - u ^ 2 - y ^ 2 := by
    nlinarith [(abs_le.mp hu).1, (abs_le.mp hu).2, (abs_lt.mp hy).1, (abs_lt.mp hy).2]
  field_simp
  nlinarith only [mul_nonneg (sq_nonneg (u * y)) he]

private lemma integrated_step {μ : Law} (hμ : μ ∈ CavityMessageDist (fun _ => 1 / 2))
    (hθ : |θ| < 1) (z : Fin n → Msg) :
    (∫ x, weight θ (Fin.cons x z) * post θ (Fin.cons x z) ^ 2 ∂(μ : Measure Msg)) ≤
      weight θ z * post θ z ^ 2 + weight θ z * (θ ^ 2 * variance μ) +
        diff θ z * (θ ^ 3 * ∫ x, bias x ^ 3 ∂(μ : Measure Msg)) := by
  let u := post θ z
  have hc := cts_weight (n := n + 1) θ
  have hp := cts_post (n := n + 1) hθ
  have hi : Continuous (fun x : Msg =>
      weight θ (Fin.cons x z) * post θ (Fin.cons x z) ^ 2) :=
    (hc.mul (hp.pow 2)).comp (cts_cons.comp (continuous_id.prodMk continuous_const))
  calc
    _ ≤ ∫ x, weight θ z * (u ^ 2 + ((u ^ 3 - 2 * u) * θ) * bias x +
        θ ^ 2 * bias x ^ 2 + (u * θ ^ 3) * bias x ^ 3) ∂(μ : Measure Msg) := by
      refine integral_mono (int_cts hi) (int_cts (continuous_const.mul
        (((continuous_const.add (continuous_const.mul cts_bias)).add
          (continuous_const.mul (cts_bias.pow 2))).add (continuous_const.mul
            (cts_bias.pow 3))))) fun x => ?_
      rw [weight_cons hθ, post_cons hθ, mul_assoc]
      apply mul_le_mul_of_nonneg_left _ (weight_pos hθ z).le
      have hy : |θ * bias x| < 1 := by
        rw [abs_mul]
        exact (mul_le_of_le_one_right (abs_nonneg _) (abs_bias x)).trans_lt hθ
      exact (step_bound (post_bound hθ z) hy).trans_eq (by dsimp [u]; ring)
    _ = _ := by
      have h1 := (int_cts (μ := (μ : Measure Msg)) cts_bias).const_mul ((u ^ 3 - 2 * u) * θ)
      have h2 := (int_cts (μ := (μ : Measure Msg)) (cts_bias.pow 2)).const_mul (θ ^ 2)
      have h3 := (int_cts (μ := (μ : Measure Msg)) (cts_bias.pow 3)).const_mul (u * θ ^ 3)
      have h0 := integrable_const (μ := (μ : Measure Msg)) (u ^ 2)
      erw [integral_const_mul, integral_add ((h0.add h1).add h2) h3,
        integral_add (h0.add h1) h2, integral_add h0 h1, integral_const, probReal_univ, one_smul,
        integral_const_mul, integral_const_mul, integral_const_mul, mean_bias hμ,
        ← weight_post hθ z]
      unfold variance u
      simp only [Pi.pow_apply]
      ring

/-- The posterior second moment is at most the sum of the one-input second moments.
The cubic correction in the one-step estimate integrates to zero by the barycenter condition. -/
theorem contraction {μ : Law} (hμ : μ ∈ CavityMessageDist (fun _ => 1 / 2))
    (hθ : |θ| < 1) (n : ℕ) :
    iid μ (fun z : Fin n → Msg => weight θ z * post θ z ^ 2) ≤ (n : ℝ) * θ ^ 2 * variance μ := by
  induction n with
  | zero =>
    rw [iid, iid_zero]
    simp [post, diff, like]
  | succ n ih =>
    rw [iid_eq μ (f := fun z => weight θ z * post θ z ^ 2)
      ((cts_weight θ).mul ((cts_post hθ).pow 2))]
    let ρ := Measure.pi fun _ : Fin n => (μ : Measure Msg)
    let c := θ ^ 3 * ∫ x, bias x ^ 3 ∂(μ : Measure Msg)
    have hi := int_cts (μ := ρ) ((cts_weight θ).mul ((cts_post hθ).pow 2))
    have hw := (int_cts (μ := ρ) (cts_weight θ)).mul_const (θ ^ 2 * variance μ)
    have hd := (int_cts (μ := ρ) (cts_diff θ)).mul_const c
    refine le_trans (b := ∫ z, weight θ z * post θ z ^ 2 + weight θ z * (θ ^ 2 * variance μ) +
      diff θ z * c ∂ρ) ?_ ?_
    · exact integral_mono (int_cts (cts_oneCoord μ
        ((cts_weight _).mul ((cts_post hθ).pow 2)))) ((hi.add hw).add hd) (integrated_step hμ hθ)
    · have h1 : (∫ z, weight θ z ∂ρ) = 1 := mean_weight hμ θ n
      have h0 : (∫ z, diff θ z ∂ρ) = 0 := mean_diff hμ θ n
      erw [integral_add (hi.add hw) hd, integral_add hi hw]
      simp only [Pi.mul_apply, Pi.pow_apply]
      rw [integral_mul_const,
        integral_mul_const, h1, h0, Nat.cast_succ]
      unfold iid at ih
      dsimp only [ρ]
      linarith

end Papers.arxiv_2610_40510.Ising
