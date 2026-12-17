module

/-
Formalization of Section 1.1, Eq. (5) of "Zero-freeness for Random Regular Graphs up to the Replica
Symmetry Breaking Threshold" by Zejia Chen, Chunyang Wang and Xinyuan Zhang
(arXiv:2610.40510v2).
-/

public import Papers.arxiv_2610_40510.BetheVariation
public import Papers.arxiv_2610_40510.PottsColoringVariational
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The Ising edge term and the second moment of a message

Writing a binary message as its signed bias turns the normalized edge factor into
`1 - θ x y`. After removing the linear term, its entropy has a power series with strictly
positive coefficients. The quadratic form on two laws therefore controls the difference
of their second moments.
-/

public section
namespace Papers.arxiv_2610_40510.Ising

open MeasureTheory BetheVariation

/-- A binary probability vector. -/
abbrev Msg := Simplex (Fin 2)

/-- Law of a binary message. -/
abbrev Law := ProbabilityMeasure Msg

/-- Probability vectors on the two spins are determined by this signed difference. -/
@[expose] def bias (x : Msg) : ℝ := x.1 0 - x.1 1

lemma coords (x : Msg) : x.1 0 + x.1 1 = 1 := by
  simpa only [Fin.sum_univ_two] using x.2.2

lemma abs_bias (x : Msg) : |bias x| ≤ 1 := by
  unfold bias
  rw [abs_le]
  constructor <;> linarith [x.2.1 0, x.2.1 1, coords x]

lemma cts_bias : Continuous bias :=
  (continuous_simplex_coord 0).sub (continuous_simplex_coord 1)

/-- The second moment of the message bias. -/
@[expose] noncomputable def variance (μ : Law) : ℝ :=
  ∫ x, bias x ^ 2 ∂(μ : Measure Msg)

/-- Edge entropy integrand at coupling strength `θ`. -/
@[expose] noncomputable def edge (θ : ℝ) (p : Msg × Msg) : ℝ :=
  (1 - θ * bias p.1 * bias p.2) * Real.log (1 - θ * bias p.1 * bias p.2)

lemma cts_edge (θ : ℝ) : Continuous (edge θ) :=
  Real.continuous_mul_log.comp
    (continuous_const.sub ((continuous_const.mul (cts_bias.comp continuous_fst)).mul
      (cts_bias.comp continuous_snd)))

lemma symm_edge (θ : ℝ) (x y : Msg) : edge θ (x, y) = edge θ (y, x) := by
  simp only [edge, mul_right_comm θ (bias x) (bias y)]

lemma mean_bias {μ : Law} (hμ : μ ∈ CavityMessageDist (fun _ => 1 / 2)) :
    (∫ x, bias x ∂(μ : Measure Msg)) = 0 := by
  unfold bias
  rw [integral_sub (int_cts (continuous_simplex_coord 0))
    (int_cts (continuous_simplex_coord 1)), hμ 0, hμ 1, sub_self]

lemma mem_of_mean_bias {μ : Law} (h : (∫ x, bias x ∂(μ : Measure Msg)) = 0) :
    μ ∈ CavityMessageDist (fun _ => 1 / 2) := by
  have h0 : Integrable (fun x : Msg => x.1 0) (μ : Measure Msg) :=
    int_cts (continuous_simplex_coord 0)
  have h1 : Integrable (fun x : Msg => x.1 1) (μ : Measure Msg) :=
    int_cts (continuous_simplex_coord 1)
  have hs := (integral_add h0 h1).symm
  simp only [coords, integral_const, probReal_univ, one_smul] at hs
  unfold bias at h
  rw [integral_sub h0 h1] at h
  intro a
  fin_cases a
  · change (∫ x : Msg, x.1 0 ∂(μ : Measure Msg)) = 1 / 2
    linarith
  · change (∫ x : Msg, x.1 1 ∂(μ : Measure Msg)) = 1 / 2
    linarith

private lemma entropy_sum {x : ℝ} (hx : |x| < 1) :
    HasSum (fun n : ℕ => x ^ (n + 2) / (((n : ℝ) + 1) * (n + 2)))
      ((1 - x) * Real.log (1 - x) + x) := by
  have h := Real.hasSum_pow_div_log_of_abs_lt_one hx
  have h' := (hasSum_nat_add_iff' 1).mpr h
  simp only [Finset.sum_range_one, zero_add, Nat.cast_zero, pow_one, div_one] at h'
  have hs := (h.mul_left x).sub h'
  rw [show x * -Real.log (1 - x) - (-Real.log (1 - x) - x) =
    (1 - x) * Real.log (1 - x) + x by ring] at hs
  refine hs.congr_fun fun n => ?_
  simp only [Nat.cast_add, Nat.cast_one, show n + 1 + 1 = n + 2 by rfl]
  rw [show (n : ℝ) + 1 + 1 = n + 2 by ring, pow_succ' x (n + 1)]
  field_simp
  ring

private noncomputable def moment (μ : Law) (n : ℕ) : ℝ :=
  ∫ x, bias x ^ (n + 2) ∂(μ : Measure Msg)

private noncomputable def coeff (θ : ℝ) (n : ℕ) : ℝ :=
  θ ^ (n + 2) / (((n : ℝ) + 1) * (n + 2))

private lemma pair_sum {θ : ℝ} (hθ : 0 < θ) (h1 : θ < 1)
    {μ ν : Law} (hμ : μ ∈ CavityMessageDist (fun _ => 1 / 2)) :
    HasSum (fun n => coeff θ n * (moment μ n * moment ν n)) (pair μ ν (edge θ)) := by
  let z : Msg × Msg → ℝ := fun p => θ * bias p.1 * bias p.2
  have hz : Continuous z := (continuous_const.mul (cts_bias.comp continuous_fst)).mul
    (cts_bias.comp continuous_snd)
  have hb (p : Msg × Msg) : |z p| ≤ θ := by
    unfold z
    rw [abs_mul, abs_mul, abs_of_pos hθ]
    exact (mul_le_of_le_one_right (by positivity) (abs_bias p.2)).trans
      (mul_le_of_le_one_right hθ.le (abs_bias p.1))
  let ρ := (μ : Measure Msg).prod (ν : Measure Msg)
  let F : ℕ → Msg × Msg → ℝ := fun n p => (z p) ^ (n + 2) / (((n : ℝ) + 1) * (n + 2))
  have hs : HasSum (fun n => ∫ p, F n p ∂ρ) (∫ p, edge θ p + z p ∂ρ) := by
    refine hasSum_integral_of_dominated_convergence (F := F) (fun n _ => θ ^ n)
      (fun n => ((hz.pow _).div_const _).aestronglyMeasurable) (fun n =>
        ae_of_all _ fun p => ?_) (ae_of_all _ fun _ => summable_geometric_of_lt_one hθ.le h1)
      (integrable_const _) (ae_of_all _ fun p => entropy_sum ((hb p).trans_lt h1))
    dsimp only [F]
    rw [Real.norm_eq_abs, abs_div, abs_pow, abs_of_pos (by positivity :
        (0 : ℝ) < ((n : ℝ) + 1) * (n + 2))]
    refine (div_le_self (by positivity) (by nlinarith [Nat.cast_nonneg (α := ℝ) n])).trans ?_
    exact (pow_le_pow_left₀ (abs_nonneg _) (hb p) _).trans
      (pow_le_pow_of_le_one hθ.le h1.le (by omega))
  have hz0 : (∫ p, z p ∂ρ) = 0 := by
    have he : z = fun p : Msg × Msg => θ * (bias p.1 * bias p.2) :=
      funext fun p => mul_assoc _ _ _
    rw [he, integral_const_mul, integral_prod_mul, mean_bias hμ, zero_mul, mul_zero]
  rw [integral_add (int_cts (cts_edge _)) (int_cts hz), hz0, add_zero] at hs
  refine hs.congr_fun fun n => ?_
  have he : F n = fun p => coeff θ n * (bias p.1 ^ (n + 2) * bias p.2 ^ (n + 2)) := by
    funext p
    simp only [F, z, coeff, mul_pow]
    ring
  rw [he, integral_const_mul, integral_prod_mul (fun x => bias x ^ (n + 2))
    (fun x => bias x ^ (n + 2))]
  rfl

/-- At a stationary law the nonpositive quadratic form forces agreement of second moments. -/
theorem variance_eq {θ : ℝ} (hθ : 0 < θ) (h1 : θ < 1) {μ ν : Law}
    (hμ : μ ∈ CavityMessageDist (fun _ => 1 / 2))
    (hν : ν ∈ CavityMessageDist (fun _ => 1 / 2))
    (h : pair ν ν (edge θ) - pair ν μ (edge θ) ≤
      pair ν μ (edge θ) - pair μ μ (edge θ)) : variance ν = variance μ := by
  have hs : HasSum (fun n => coeff θ n * (moment ν n - moment μ n) ^ 2)
      (pair ν ν (edge θ) - 2 * pair ν μ (edge θ) + pair μ μ (edge θ)) :=
    (((pair_sum (ν := ν) hθ h1 hν).sub ((pair_sum (ν := μ) hθ h1 hν).mul_left 2)).add
      (pair_sum (ν := μ) hθ h1 hμ)).congr_fun fun n => by ring
  have hle := hs.summable.le_tsum 0 fun j _ => by unfold coeff; positivity
  rw [hs.tsum_eq] at hle
  have hn : (moment ν 0 - moment μ 0) ^ 2 ≤ 0 := by
    apply nonpos_of_mul_nonpos_right _ (show 0 < coeff θ 0 by unfold coeff; positivity)
    linarith
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hn (sq_nonneg _)))

end Papers.arxiv_2610_40510.Ising
