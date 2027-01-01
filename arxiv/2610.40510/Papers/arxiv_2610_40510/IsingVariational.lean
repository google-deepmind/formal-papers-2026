module

/-
Formalization of Section 1.1, Eq. (5) of "Zero-freeness for Random Regular Graphs up to the Replica
Symmetry Breaking Threshold" by Zejia Chen, Chunyang Wang and Xinyuan Zhang
(arXiv:2610.40510v2).
-/

public import Papers.arxiv_2610_40510.IsingUpdate
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Variational replica symmetry of the Ising antiferromagnet above the KS threshold

At a maximizing law, perturb toward the distribution of the posterior after `d - 1`
inputs. The first variation and positivity of the edge entropy force the two laws to
have equal second moments. The strict second-moment contraction then forces the maximizer
to be the point mass at the unbiased message.
-/

public section
namespace Papers.arxiv_2610_40510
namespace Ising

open MeasureTheory BetheVariation

variable {θ β : ℝ} {n : ℕ}

private noncomputable def vertex (θ : ℝ) (z : Fin n → Msg) : ℝ :=
  weight θ z * Real.log (weight θ z)

private lemma cts_vertex (θ : ℝ) : Continuous (vertex (n := n) θ) :=
  Real.continuous_mul_log.comp (cts_weight _)

private lemma symm_vertex (θ : ℝ) : ProdSymm (vertex (n := n) θ) := by
  intro x y h
  have he (c : ℝ) : like c x = like c y := h fun a => 1 - c * bias a
  simp only [vertex, weight, he]

private noncomputable def edgeMean (θ : ℝ) (ρ : Law) (b : ℝ) : ℝ :=
  ∫ x, (1 - θ * b * bias x) * Real.log (1 - θ * b * bias x) ∂(ρ : Measure Msg)

private lemma cts_edgeMean (θ : ℝ) (ρ : Law) : Continuous (edgeMean θ ρ) := by
  refine cts_mean (f := fun b x =>
    (1 - θ * b * bias x) * Real.log (1 - θ * b * bias x)) ?_
  exact Real.continuous_mul_log.comp
    (continuous_const.sub ((continuous_const.mul continuous_fst).mul
      (cts_bias.comp continuous_snd)))

private lemma vertex_step (hθ : |θ| < 1) {ρ : Law}
    (hρ : ρ ∈ CavityMessageDist (fun _ => 1 / 2)) (z : Fin n → Msg) :
    oneCoord ρ (vertex θ) z = vertex θ z + weight θ z * edgeMean θ ρ (post θ z) := by
  let E := fun x => 1 - θ * post θ z * bias x
  have hE : Continuous E := continuous_const.sub (continuous_const.mul cts_bias)
  have hw (x : Msg) : weight θ (Fin.cons x z) = weight θ z * E x := by
    rw [weight_cons hθ]
    unfold E
    ring
  have hp (x : Msg) : 0 < E x := pos_of_mul_pos_right (by
    rw [← hw]; exact weight_pos hθ _) (weight_pos hθ z).le
  have he (x : Msg) : vertex θ (Fin.cons x z) =
      vertex θ z * E x + weight θ z * (E x * Real.log (E x)) := by
    unfold vertex
    rw [hw, Real.log_mul (weight_pos hθ _).ne' (hp x).ne']
    ring
  have h1 : (∫ x, E x ∂(ρ : Measure Msg)) = 1 := by
    unfold E
    rw [integral_sub (integrable_const _) ((int_cts cts_bias).const_mul _), integral_const,
      probReal_univ, one_smul, integral_const_mul, mean_bias hρ, mul_zero, sub_zero]
  unfold oneCoord
  simp only [he]
  have hi : Integrable (fun x => E x * Real.log (E x)) (ρ : Measure Msg) :=
    int_cts (Real.continuous_mul_log.comp hE)
  rw [integral_add ((int_cts hE).const_mul _) (hi.const_mul _), integral_const_mul,
    integral_const_mul, h1, mul_one]
  rfl

private lemma vertex_sum (hθ : |θ| < 1) {μ ν ρ : Law}
    (hu : ∀ g : ℝ → ℝ, Continuous g → (∫ x, g (bias x) ∂(ν : Measure Msg)) =
      iid μ (fun z : Fin n → Msg => weight θ z * g (post θ z)))
    (hρ : ρ ∈ CavityMessageDist (fun _ => 1 / 2)) :
    iid μ (oneCoord ρ (vertex (n := n + 1) θ)) =
      iid μ (vertex (n := n) θ) + pair ν ρ (edge θ) := by
  have he : pair ν ρ (edge θ) = ∫ x, edgeMean θ ρ (bias x) ∂(ν : Measure Msg) :=
    integral_prod _ (int_cts (cts_edge θ))
  rw [he, hu _ (cts_edgeMean _ _)]
  simp only [iid, vertex_step hθ hρ]
  exact integral_add (int_cts (cts_vertex _))
    (int_cts ((cts_weight _).mul ((cts_edgeMean _ _).comp (cts_post hθ))))

private lemma variance_zero_of_max (hθ : 0 < θ) (h1 : θ < 1) (hc : (n : ℝ) * θ ^ 2 < 1)
    {μ : Law} (hμ : μ ∈ CavityMessageDist (fun _ => 1 / 2))
    (hm : ∀ ρ ∈ CavityMessageDist (fun _ : Fin 2 => 1 / 2),
      iid ρ (vertex (n := n + 1) θ) - (((n : ℝ) + 1) / 2) * pair ρ ρ (edge θ) ≤
      iid μ (vertex (n := n + 1) θ) - (((n : ℝ) + 1) / 2) * pair μ μ (edge θ)) :
    variance μ = 0 := by
  have hθ' : |θ| < 1 := by rwa [abs_of_pos hθ]
  obtain ⟨ν, hν, hu⟩ := exists_update hμ hθ' n
  have hf := first_variation (n := n) μ ν (cts_vertex θ) (symm_vertex θ)
    (cts_edge θ) (symm_edge θ) (fun _ ht => hm _ (mix_mem hμ hν ht))
  rw [vertex_sum hθ' hu hν, iid_eq μ (cts_vertex (n := n + 1) θ), vertex_sum hθ' hu hμ] at hf
  have he := variance_eq hθ h1 hμ hν (by linarith)
  have hle := contraction hμ hθ' n
  rw [← hu (fun x => x ^ 2) (continuous_id.pow 2)] at hle
  change variance ν ≤ _ at hle
  rw [he] at hle
  refine le_antisymm (le_of_not_gt fun h => ?_) (integral_nonneg fun _ => sq_nonneg _)
  exact (not_lt.mpr hle) (mul_lt_of_lt_one_left h hc)

private lemma weight_eq (d : ℕ) (hβ : 0 ≤ β) (z : Fin n → Msg) :
    cavityVertexFactor (pottsKernel d 2) n β z = weight ((1 - β) / (1 + β)) z := by
  let θ := (1 - β) / (1 + β)
  have h0 (x : Msg) : 1 + (2 : ℝ) * (-(1 - β) / (2 - 1 + β)) * (x.1 0 - 1 / 2) =
      1 - θ * bias x := by
    rw [show (2 : ℝ) - 1 = 1 by norm_num]
    unfold θ bias
    rw [show x.1 1 = 1 - x.1 0 by linarith [coords x]]
    ring
  have h1 (x : Msg) : 1 + (2 : ℝ) * (-(1 - β) / (2 - 1 + β)) * (x.1 1 - 1 / 2) =
      1 - -θ * bias x := by
    rw [show (2 : ℝ) - 1 = 1 by norm_num]
    unfold θ bias
    rw [show x.1 1 = 1 - x.1 0 by linarith [coords x]]
    ring
  rw [cavityVertexFactor, Fin.sum_univ_two]
  simp only [pottsKernel_π_re d (le_refl 2) hβ, potts_M_apply d (le_refl 2) hβ,
    Nat.cast_ofNat, h0, h1]
  unfold weight like θ
  ring

private lemma edge_eq (d : ℕ) (hβ : 0 ≤ β) (x y : Msg) :
    cavityEdgeFactor (pottsKernel d 2) β x y = 1 - (1 - β) / (1 + β) * bias x * bias y := by
  rw [potts_edge_eq d (le_refl 2) hβ, Fin.sum_univ_two, Nat.cast_ofNat,
    show (2 : ℝ) - 1 = 1 by norm_num]
  unfold bias
  rw [show x.1 1 = 1 - x.1 0 by linarith [coords x],
    show y.1 1 = 1 - y.1 0 by linarith [coords y]]
  ring

private lemma bethe_eq (d : ℕ) (hβ : 0 ≤ β) (μ : Law) :
    betheFunctionalInt (pottsKernel d 2) (n + 1) β μ =
      iid μ (vertex (n := n + 1) ((1 - β) / (1 + β))) -
      (((n : ℝ) + 1) / 2) * pair μ μ (edge ((1 - β) / (1 + β))) := by
  simp only [betheFunctionalInt, weight_eq d hβ, edge_eq d hβ, Nat.cast_add, Nat.cast_one]
  rfl

private lemma dirac_of_zero {μ : Law} (h : variance μ = 0) (π : Msg) (hp : ∀ a, π.1 a = 1 / 2) :
    μ = diracMessageDist π := by
  by_contra hn
  obtain ⟨a, ha⟩ := exists_sq_integral_pos_of_ne_dirac hn
  have he (x : Msg) : (x.1 a - π.1 a) ^ 2 = (1 / 4 : ℝ) * bias x ^ 2 := by
    rw [hp a, bias]
    fin_cases a
    · change (x.1 0 - 1 / 2) ^ 2 = _
      rw [show x.1 1 = 1 - x.1 0 by linarith [coords x]]
      ring
    · change (x.1 1 - 1 / 2) ^ 2 = _
      rw [show x.1 1 = 1 - x.1 0 by linarith [coords x]]
      ring
  unfold variance at h
  simp only [he, integral_const_mul, h, mul_zero, lt_self_iff_false] at ha

/-- At coupling `θ = (1 - β)/(1 + β)`, `(d - 1)θ² < 1` suffices for variational RS. -/
theorem variational_of_contraction (hβ : 0 < β) (h1 : β < 1)
    (hc : (n : ℝ) * ((1 - β) / (1 + β)) ^ 2 < 1) :
    IsVariationalRS (pottsKernel (n + 1) 2) ((n + 1 : ℕ) : ℝ) β := by
  let bk := pottsKernel (n + 1) 2
  let S := CavityMessageDist (fun _ : Fin 2 => 1 / 2)
  have he : (fun a => (bk.π (β : ℂ) a).re) = (fun _ : Fin 2 => (1 / 2 : ℝ)) := by
    funext a
    simpa using pottsKernel_π_re (n + 1) (le_refl 2) hβ.le a
  have hp (a) : 0 < (bk.π (β : ℂ) a).re := by
    rw [congrFun he a]
    norm_num
  have hs : ∑ a, (bk.π (β : ℂ) a).re = 1 := by
    rw [Fin.sum_univ_two, congrFun he 0, congrFun he 1]
    norm_num
  let π : Msg := ⟨_, fun a => (hp a).le, hs⟩
  have hdir : diracMessageDist π ∈ S := by
    unfold S
    rw [← he]
    exact diracMessageDist_mem π
  obtain ⟨μ, hμ, hm⟩ := (isCompact_cavityMessageDist _).exists_isMaxOn
    (show S.Nonempty from ⟨_, hdir⟩) (continuous_betheFunctionalInt bk (n + 1) β).continuousOn
  have hθ : 0 < (1 - β) / (1 + β) := div_pos (sub_pos.mpr h1) (by positivity)
  have hθ' : (1 - β) / (1 + β) < 1 := (div_lt_one (by positivity)).mpr (by linarith)
  have hvar := variance_zero_of_max hθ hθ' hc hμ (fun ρ hρ => by
    rw [← bethe_eq (n + 1) hβ.le, ← bethe_eq (n + 1) hβ.le]
    exact hm hρ)
  have hzero : betheFunctionalInt bk (n + 1) β μ = 0 := by
    rw [dirac_of_zero hvar π (congrFun he), ← betheFunctional_natCast]
    exact betheFunctional_dirac bk (pottsKernel_P_im _ _ _) hp hs _
  intro ν hν
  change ν ∈ CavityMessageDist (fun a => (bk.π (β : ℂ) a).re) at hν
  rw [he] at hν
  rw [betheFunctional_natCast]
  exact (hm hν).trans_eq hzero

end Ising

/-- Variational replica symmetry strictly above the antiferromagnetic Ising threshold
of Eq. (5), proved directly for the functional in Definition 2.7. -/
theorem ising_variational_above_ks (d : ℕ) (hd : 3 ≤ d) (β : ℝ)
    (hlo : (Real.sqrt ((d : ℝ) - 1) - 1) / (Real.sqrt ((d : ℝ) - 1) + 1) < β)
    (h1 : β < 1) : IsVariationalRS (pottsKernel d 2) (d : ℝ) β := by
  cases d with
  | zero => omega
  | succ n =>
    rw [Nat.cast_succ, add_sub_cancel_right] at hlo
    have hn : (2 : ℝ) ≤ n := by exact_mod_cast (show 2 ≤ n by omega)
    have hs : 1 < Real.sqrt n := by
      rw [← Real.sqrt_one]
      exact Real.sqrt_lt_sqrt zero_le_one (by linarith)
    have hβ : 0 < β := (div_pos (by linarith) (by linarith)).trans hlo
    refine Ising.variational_of_contraction hβ h1 ?_
    have h : Real.sqrt n * ((1 - β) / (1 + β)) < 1 := by
      rw [← mul_div_assoc, div_lt_one (by linarith : 0 < 1 + β)]
      linarith [(div_lt_iff₀ (by positivity)).mp hlo]
    have h0 := mul_pos (show 0 < Real.sqrt n by linarith)
      (div_pos (sub_pos.mpr h1) (by linarith : 0 < 1 + β))
    have hp : (Real.sqrt n * ((1 - β) / (1 + β))) ^ 2 < 1 := by nlinarith
    rwa [mul_pow, Real.sq_sqrt (by positivity)] at hp

end Papers.arxiv_2610_40510
