module
/- Source paper attribution: Formalization of: Zejia Chen, Chunyang Wang, and Xinyuan Zhang,
"Zero-freeness for Random Regular Graphs up to the Replica Symmetry Breaking Threshold",
arXiv:2610.40510v2, https://arxiv.org/abs/2610.40510 (author-contributed under the Google CLA and
Apache-2.0). -/

public import Papers.arxiv_2610_40510.VariationalConditions
public import Papers.arxiv_2610_40510.VariationalBridges
public import Papers.arxiv_2610_40510.PottsVariationalBridges
public import Mathlib.Probability.Distributions.Poisson.Basic

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog

/-!
# Asymptotics of the Replica Symmetry Breaking Thresholds

Formalizes Section 4.5 (Lemmas 4.28–4.29 and proofs of Eqs. (2) and (3)) and Section 1.1 Eq. (5)
of Chen–Wang–Zhang (arXiv:2610.40510v2):

1. **Hardcore RSB threshold asymptotics (Eq. 2)**:
   `d * α_RSB(d) = 2 log d - 2 log log d + 2 - 2 log 2 + o_d(1)`, combining the lower bound from
   `GerencserHarangi2025Hyp` (Lemma 4.28) + `LelargeOulamara2018Hyp` with the unconditional sharp
   hard-field trial upper bound.
2. **Proper `q`-coloring RSB threshold asymptotics (Eq. 3)**:
   `d_RSB(q) = (2 q - 1) log q - 2 log 2 + o_q(1)`, combining the Poisson-Jensen lower bound from
   `CojaOghlanKrzakalaPerkinsZdeborova2018Hyp` (Lemma 4.29) with the unconditional sharp
   hard-field factorial-moment upper bound.
3. **Antiferromagnetic Ising RSB threshold (Eq. 5)**:
   `β_RSB(d, 2) = (√(d - 1) - 1) / (√(d - 1) + 1)` for every `d ≥ 3`, under
   `CojaOghlanLoickMezeiSorkin2022IsingHyp`.
-/

public section

namespace Papers.arxiv_2610_40510

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped BigOperators ENNReal Finset NNReal ProbabilityTheory

/-! ### 1. Analytic, Paley–Zygmund, and Poisson Helpers -/

section Helpers

private lemma tendsto_log_div_self :
    Tendsto (fun x : ℝ => Real.log x / x) atTop (𝓝 0) := by
  have hupper : Tendsto (fun x : ℝ => 2 / Real.sqrt x) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop Real.tendsto_sqrt_atTop
  refine squeeze_zero' ?_ ?_ hupper
  · filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
    exact div_nonneg (Real.log_nonneg hx) (by linarith)
  · filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
    have hx0 : 0 < x := by linarith
    have hs : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx0
    have hlog : Real.log x ≤ 2 * Real.sqrt x := by
      have h1 := Real.log_le_sub_one_of_pos hs
      have h2 : Real.log x = 2 * Real.log (Real.sqrt x) := by
        conv_lhs => rw [← Real.sq_sqrt hx0.le]
        rw [Real.log_pow]; norm_num
      linarith
    calc Real.log x / x ≤ (2 * Real.sqrt x) / x := div_le_div_of_nonneg_right hlog hx0.le
      _ = 2 / Real.sqrt x := by
          rw [div_eq_div_iff hx0.ne' hs.ne']
          calc 2 * Real.sqrt x * Real.sqrt x = 2 * (Real.sqrt x * Real.sqrt x) := by ring
            _ = 2 * x := by rw [Real.mul_self_sqrt hx0.le]

private lemma neg_log_one_sub_ge_add_half_sq {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1) :
    x + x ^ 2 / 2 ≤ -Real.log (1 - x) := by
  let g : ℝ → ℝ := fun t => -Real.log (1 - t) - t - t ^ 2 / 2
  have hdg : ∀ t ∈ Set.Icc (0 : ℝ) x, HasDerivAt g (t ^ 2 / (1 - t)) t := fun t ht => by
    have h1t : 0 < 1 - t := by linarith [ht.2]
    have hsub : HasDerivAt (fun u : ℝ => 1 - u) (-1) t := by
      simpa using (hasDerivAt_id' t).const_sub 1
    have hlog : HasDerivAt (fun u : ℝ => -Real.log (1 - u)) (1 / (1 - t)) t := by
      convert (hsub.log h1t.ne').neg using 1; ring
    have hsq : HasDerivAt (fun u : ℝ => u ^ 2 / 2) t t := by
      convert (hasDerivAt_pow 2 t).div_const 2 using 1; ring
    convert (hlog.fun_sub (hasDerivAt_id' t)).fun_sub hsq using 1
    field_simp [h1t.ne']; ring
  have hmono : MonotoneOn g (Set.Icc 0 x) := monotoneOn_of_deriv_nonneg (convex_Icc 0 x)
    (fun t ht => (hdg t ht).continuousAt.continuousWithinAt)
    (fun t ht => (hdg t (interior_subset ht)).differentiableAt.differentiableWithinAt)
    fun t ht => by
      have ht' := interior_subset ht
      rw [(hdg t ht').deriv]
      exact div_nonneg (sq_nonneg t) (by linarith [ht'.2])
  have hge : 0 ≤ g x := by simpa [g] using hmono ⟨le_rfl, hx0⟩ ⟨hx0, le_rfl⟩ hx0
  dsimp only [g] at hge; linarith

private lemma log_one_sub_ge_neg_sub_sq {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 2) :
    -x - x ^ 2 ≤ Real.log (1 - x) := by
  let g : ℝ → ℝ := fun t => Real.log (1 - t) + t + t ^ 2
  have hdg : ∀ t ∈ Set.Icc (0 : ℝ) x, HasDerivAt g (t * (1 - 2 * t) / (1 - t)) t := fun t ht => by
    have h1t : 0 < 1 - t := by linarith [ht.2]
    have hsub : HasDerivAt (fun u : ℝ => 1 - u) (-1) t := by
      simpa using (hasDerivAt_id' t).const_sub 1
    have hlog : HasDerivAt (fun u : ℝ => Real.log (1 - u)) (-1 / (1 - t)) t := hsub.log h1t.ne'
    have hsq : HasDerivAt (fun u : ℝ => u ^ 2) (2 * t) t := by simpa using hasDerivAt_pow 2 t
    convert (hlog.fun_add (hasDerivAt_id' t)).fun_add hsq using 1
    field_simp [h1t.ne']; ring
  have hmono : MonotoneOn g (Set.Icc 0 x) := monotoneOn_of_deriv_nonneg (convex_Icc 0 x)
    (fun t ht => (hdg t ht).continuousAt.continuousWithinAt)
    (fun t ht => (hdg t (interior_subset ht)).differentiableAt.differentiableWithinAt)
    fun t ht => by
      have ht' := interior_subset ht
      rw [(hdg t ht').deriv]
      exact div_nonneg (mul_nonneg ht'.1 (by linarith [ht'.2])) (by linarith [ht'.2])
  have hge : 0 ≤ g x := by simpa [g] using hmono ⟨le_rfl, hx0⟩ ⟨hx0, le_rfl⟩ hx0
  dsimp only [g] at hge; linarith

private lemma paley_zygmund_half_finite {α : Type*} [Finite α] [MeasurableSpace α]
    [MeasurableSingletonClass α] {P : Measure α} [IsProbabilityMeasure P] {Y : α → ℝ}
    (hE : 0 < ∫ g, Y g ∂P) :
    (1 / 4 : ℝ) * ((∫ g, Y g ∂P) ^ 2 / ∫ g, (Y g) ^ 2 ∂P) ≤
      P.real {g | (∫ τ, Y τ ∂P) / 2 ≤ Y g} ∧ 0 < ∫ g, (Y g) ^ 2 ∂P := by
  classical
  have := Fintype.ofFinite α
  let E : ℝ := ∫ g, Y g ∂P
  let F : Finset α := Finset.univ.filter fun g => E / 2 ≤ Y g
  have hsum_one : ∑ g : α, P.real {g} = 1 := by
    have hu : (Set.univ : Set α) = ⋃ g ∈ (Finset.univ : Finset α), ({g} : Set α) := by
      ext g; simp
    rw [← probReal_univ (μ := P), hu,
      measureReal_biUnion_finset (fun _ _ _ _ hne => Set.disjoint_singleton.mpr hne)
        (fun g _ => measurableSet_singleton g)]
  have hPA : P.real {g | E / 2 ≤ Y g} = ∑ g ∈ F, P.real {g} := by
    have hset : ({g : α | E / 2 ≤ Y g} : Set α) = ⋃ g ∈ F, ({g} : Set α) := by
      ext g; simp [F]
    rw [hset, measureReal_biUnion_finset (fun _ _ _ _ hne => Set.disjoint_singleton.mpr hne)
      (fun g _ => measurableSet_singleton g)]
  have hE_sum : E = ∑ g : α, P.real {g} * Y g := by
    dsimp only [E]; rw [integral_fintype Integrable.of_finite]; simp [smul_eq_mul]
  have hE2_sum : ∫ g, (Y g) ^ 2 ∂P = ∑ g : α, P.real {g} * (Y g) ^ 2 := by
    rw [integral_fintype Integrable.of_finite]; simp [smul_eq_mul]
  have hcompl : ∑ g ∈ Fᶜ, P.real {g} * Y g ≤ E / 2 := by
    calc ∑ g ∈ Fᶜ, P.real {g} * Y g
        ≤ ∑ g ∈ Fᶜ, P.real {g} * (E / 2) := Finset.sum_le_sum fun g hg => by
          have hlt : Y g < E / 2 := by simpa [F] using hg
          exact mul_le_mul_of_nonneg_left hlt.le measureReal_nonneg
      _ = (∑ g ∈ Fᶜ, P.real {g}) * (E / 2) := (Finset.sum_mul _ _ _).symm
      _ ≤ (∑ g : α, P.real {g}) * (E / 2) :=
          mul_le_mul_of_nonneg_right
            (Finset.sum_le_univ_sum_of_nonneg fun _ => measureReal_nonneg) (by positivity)
      _ = E / 2 := by rw [hsum_one, one_mul]
  have hF_ge : E / 2 ≤ ∑ g ∈ F, P.real {g} * Y g := by
    have hsplit := Finset.sum_add_sum_compl F (fun g : α => P.real {g} * Y g)
    linarith [hE_sum]
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq F
    (fun g => Real.sqrt (P.real {g})) (fun g => Real.sqrt (P.real {g}) * Y g)
  have hcs1 : ∑ g ∈ F, Real.sqrt (P.real {g}) * (Real.sqrt (P.real {g}) * Y g) =
      ∑ g ∈ F, P.real {g} * Y g :=
    Finset.sum_congr rfl fun g _ => by
      rw [← mul_assoc, Real.mul_self_sqrt measureReal_nonneg]
  have hcs2 : ∑ g ∈ F, (Real.sqrt (P.real {g})) ^ 2 = P.real {g | E / 2 ≤ Y g} := by
    rw [hPA]; exact Finset.sum_congr rfl fun g _ => Real.sq_sqrt measureReal_nonneg
  have hcs3 : ∑ g ∈ F, (Real.sqrt (P.real {g}) * Y g) ^ 2 ≤ ∫ g, (Y g) ^ 2 ∂P := by
    rw [hE2_sum]
    calc ∑ g ∈ F, (Real.sqrt (P.real {g}) * Y g) ^ 2
        = ∑ g ∈ F, P.real {g} * (Y g) ^ 2 := Finset.sum_congr rfl fun g _ => by
          rw [mul_pow, Real.sq_sqrt measureReal_nonneg]
      _ ≤ ∑ g : α, P.real {g} * (Y g) ^ 2 :=
          Finset.sum_le_univ_sum_of_nonneg fun g => mul_nonneg measureReal_nonneg (sq_nonneg _)
  rw [hcs1, hcs2] at hcs
  have hsq_le : (E / 2) ^ 2 ≤ P.real {g | E / 2 ≤ Y g} * ∫ g, (Y g) ^ 2 ∂P :=
    calc (E / 2) ^ 2 ≤ (∑ g ∈ F, P.real {g} * Y g) ^ 2 :=
          pow_le_pow_left₀ (by positivity) hF_ge 2
      _ ≤ P.real {g | E / 2 ≤ Y g} * ∑ g ∈ F, (Real.sqrt (P.real {g}) * Y g) ^ 2 := hcs
      _ ≤ P.real {g | E / 2 ≤ Y g} * ∫ g, (Y g) ^ 2 ∂P :=
          mul_le_mul_of_nonneg_left hcs3 measureReal_nonneg
  have hE2_pos : 0 < ∫ g, (Y g) ^ 2 ∂P := by
    by_contra hle; push Not at hle
    have h0 : P.real {g | E / 2 ≤ Y g} * ∫ g, (Y g) ^ 2 ∂P ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos measureReal_nonneg hle
    have : 0 < (E / 2) ^ 2 := by positivity
    linarith
  refine ⟨?_, hE2_pos⟩
  rw [show (1 / 4 : ℝ) * (E ^ 2 / ∫ g, (Y g) ^ 2 ∂P) = (E / 2) ^ 2 / ∫ g, (Y g) ^ 2 ∂P by ring,
    div_le_iff₀ hE2_pos]
  exact hsq_le

private lemma poissonMeasure_integral_natCast (r : ℝ≥0) :
    Integrable (fun k : ℕ => (k : ℝ)) (poissonMeasure r) ∧
      ∫ k : ℕ, (k : ℝ) ∂poissonMeasure r = (r : ℝ) := by
  have h1 : HasSum (fun n : ℕ => (r : ℝ) * (Real.exp (-(r : ℝ)) * (r : ℝ) ^ n / (n.factorial : ℝ)))
      (r : ℝ) := by simpa using (hasSum_one_poissonMeasure r).mul_left (r : ℝ)
  have hshift : HasSum (fun n : ℕ =>
      (Real.exp (-(r : ℝ)) * (r : ℝ) ^ (n + 1) / ((n + 1).factorial : ℝ)) * ((n + 1 : ℕ) : ℝ))
      (r : ℝ) := h1.congr_fun fun n => by
    rw [Nat.factorial_succ, Nat.cast_mul, pow_succ]
    have hne : ((n + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
    have hfne : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
    field_simp [hne, hfne]
  have hsum : HasSum (fun k : ℕ =>
      (Real.exp (-(r : ℝ)) * (r : ℝ) ^ k / (k.factorial : ℝ)) * (k : ℝ)) (r : ℝ) := by
    rw [← hasSum_nat_add_iff' 1]
    simpa [Finset.sum_range_one] using hshift
  have hint : Integrable (fun k : ℕ => (k : ℝ)) (poissonMeasure r) := by
    rw [integrable_poissonMeasure_iff]
    simpa [Real.norm_of_nonneg (Nat.cast_nonneg _)] using hsum.summable
  refine ⟨hint, ?_⟩
  rw [integral_poissonMeasure' hint]
  simpa [smul_eq_mul] using hsum.tsum_eq

end Helpers

/-! ### 2. Hardcore Asymptotic Bounds and Eq. (2) (Lemma 4.28) -/

section HardcoreAsymptotics

/-- Number `N_n(α)` of independent sets of size `⌊α n⌋` in the multigraph of a `d`-regular
pairing `g` (Section 4.5, Lemma 4.28). -/
@[expose] noncomputable def indepSetSizeCount {d n : ℕ} (g : RegPairing d n) (α : ℝ) : ℕ :=
  open scoped Classical in
  #(Finset.univ.filter fun σ : Fin n → Bool =>
    #(Finset.univ.filter fun v : Fin n => σ v = true) = Nat.floor (α * (n : ℝ)) ∧
    ∀ e ∈ pairingEdges g,
      Sym2.lift ⟨fun x y : RegHalfEdge d n => ¬ (σ x.1 = true ∧ σ y.1 = true),
        fun _ _ => propext (not_congr and_comm)⟩ e)

private lemma indepSetSizeCount_le_hardcorePartitionFnPairing {d n : ℕ} (g : RegPairing d n)
    (α : ℝ) {lam : ℝ} (hlam : 0 < lam) :
    (indepSetSizeCount g α : ℝ) * lam ^ Nat.floor (α * (n : ℝ)) ≤
      (hardcorePartitionFnPairing g (lam : ℂ)).re := by
  classical
  let S : Finset (Fin n → Bool) := Finset.univ.filter fun σ : Fin n → Bool =>
    #(Finset.univ.filter fun v : Fin n => σ v = true) = Nat.floor (α * (n : ℝ)) ∧
    ∀ e ∈ pairingEdges g,
      Sym2.lift ⟨fun x y : RegHalfEdge d n => ¬ (σ x.1 = true ∧ σ y.1 = true),
        fun _ _ => propext (not_congr and_comm)⟩ e
  have hterm_re : ∀ σ : Fin n → Bool,
      ((∏ e ∈ pairingEdges g,
        Sym2.lift ⟨fun x y : RegHalfEdge d n => if σ x.1 && σ y.1 then (0 : ℂ) else 1,
          fun _ _ => by dsimp only; rw [Bool.and_comm]⟩ e) *
        (lam : ℂ) ^ #(Finset.univ.filter fun v : Fin n => σ v = true)).re =
      (∏ e ∈ pairingEdges g,
        Sym2.lift ⟨fun x y : RegHalfEdge d n => if σ x.1 && σ y.1 then (0 : ℝ) else 1,
          fun _ _ => by dsimp only; rw [Bool.and_comm]⟩ e) *
        lam ^ #(Finset.univ.filter fun v : Fin n => σ v = true) := fun σ => by
    have hprodC : (∏ e ∈ pairingEdges g,
        Sym2.lift ⟨fun x y : RegHalfEdge d n => if σ x.1 && σ y.1 then (0 : ℂ) else 1,
          fun _ _ => by dsimp only; rw [Bool.and_comm]⟩ e) =
        ((∏ e ∈ pairingEdges g,
          Sym2.lift ⟨fun x y : RegHalfEdge d n => if σ x.1 && σ y.1 then (0 : ℝ) else 1,
            fun _ _ => by dsimp only; rw [Bool.and_comm]⟩ e : ℝ) : ℂ) := by
      rw [Complex.ofReal_prod]
      refine Finset.prod_congr rfl fun e _ => ?_
      induction e using Sym2.ind with
      | _ x y => simp only [Sym2.lift_mk]; split_ifs <;> simp
    rw [hprodC, ← Complex.ofReal_pow, ← Complex.ofReal_mul, Complex.ofReal_re]
  rw [hardcorePartitionFnPairing, Complex.re_sum]
  simp_rw [hterm_re]
  calc (indepSetSizeCount g α : ℝ) * lam ^ Nat.floor (α * (n : ℝ))
      = ∑ _σ ∈ S, lam ^ Nat.floor (α * (n : ℝ)) := by
        simp [S, indepSetSizeCount, Finset.sum_const, nsmul_eq_mul]
    _ = ∑ σ ∈ S, (∏ e ∈ pairingEdges g,
          Sym2.lift ⟨fun x y : RegHalfEdge d n => if σ x.1 && σ y.1 then (0 : ℝ) else 1,
            fun _ _ => by dsimp only; rw [Bool.and_comm]⟩ e) *
          lam ^ #(Finset.univ.filter fun v : Fin n => σ v = true) :=
        Finset.sum_congr rfl fun σ hσ => by
          obtain ⟨hcard, hind⟩ := (Finset.mem_filter.mp hσ).2
          have hprod1 : ∏ e ∈ pairingEdges g,
              Sym2.lift ⟨fun x y : RegHalfEdge d n => if σ x.1 && σ y.1 then (0 : ℝ) else 1,
                fun _ _ => by dsimp only; rw [Bool.and_comm]⟩ e = 1 :=
            Finset.prod_eq_one fun e he => by
              have hne := hind e he
              induction e using Sym2.ind with
              | _ x y =>
                simp only [Sym2.lift_mk] at hne ⊢
                have hf : (σ x.1 && σ y.1) = false := by
                  cases hx : σ x.1 <;> cases hy : σ y.1 <;> simp_all
                simp [hf]
          rw [hprod1, one_mul, hcard]
    _ ≤ ∑ σ : Fin n → Bool, (∏ e ∈ pairingEdges g,
          Sym2.lift ⟨fun x y : RegHalfEdge d n => if σ x.1 && σ y.1 then (0 : ℝ) else 1,
            fun _ _ => by dsimp only; rw [Bool.and_comm]⟩ e) *
          lam ^ #(Finset.univ.filter fun v : Fin n => σ v = true) :=
        Finset.sum_le_univ_sum_of_nonneg fun σ =>
          mul_nonneg (Finset.prod_nonneg fun e _ => by
            induction e using Sym2.ind with
            | _ x y => simp only [Sym2.lift_mk]; split_ifs <;> norm_num) (pow_nonneg hlam.le _)

/-- **External literature hypothesis (Lemma 4.28, citing Gerencsér–Harangi 2025,
`arXiv:2510.12600v3`)**: there exists a sequence `α : ℕ → ℝ` with
`d * α d = 2 log d - 2 log log d + 2 - 2 log 2 + o_d(1)` such that for all sufficiently large `d`,
`α d ∈ (0, 1/2)` and under `CM_{n,d}` (`n → ∞` along `admissibleFilter d`), the independent-set
count `N_n(α d) = indepSetSizeCount g (α d)` has positive expectation eventually,
`n⁻¹ log 𝔼[N_n] → φ_d(α d) - α d · log λ(α d)`, and `n⁻¹ log (𝔼[N_n²] / (𝔼[N_n])²) → 0`. -/
@[expose] def GerencserHarangi2025Hyp : Prop :=
  ∃ α : ℕ → ℝ,
    Tendsto (fun d : ℕ =>
      (d : ℝ) * α d - (2 * Real.log (d : ℝ) - 2 * Real.log (Real.log (d : ℝ)) + 2 -
        2 * Real.log 2)) atTop (𝓝 0) ∧
    ∀ᶠ d : ℕ in atTop,
      0 < α d ∧ α d < 1 / 2 ∧
      (∀ᶠ n : ℕ in admissibleFilter d,
        0 < ∫ g, (indepSetSizeCount g (α d) : ℝ) ∂cmMeasure d n) ∧
      Tendsto (fun n : ℕ =>
        Real.log (∫ g, (indepSetSizeCount g (α d) : ℝ) ∂cmMeasure d n) / (n : ℝ))
        (admissibleFilter d)
        (𝓝 ((hardcorePhi d (α d : ℂ)).re - α d * Real.log (hardcoreFugacity d (α d : ℂ)).re)) ∧
      Tendsto (fun n : ℕ =>
        Real.log ((∫ g, ((indepSetSizeCount g (α d) : ℝ) ^ 2) ∂cmMeasure d n) /
          (∫ g, (indepSetSizeCount g (α d) : ℝ) ∂cmMeasure d n) ^ 2) / (n : ℝ))
        (admissibleFilter d) (𝓝 0)

/-- **Hardcore asymptotic lower bound (Section 4.5)**: under `GerencserHarangi2025Hyp` and
`LelargeOulamara2018Hyp`, for every `ε > 0` and all sufficiently large `d`,
`2 log d - 2 log log d + 2 - 2 log 2 - ε ≤ d * α_RSB(d)`. -/
theorem alphaRSB_lower_asymptotic (hGH : GerencserHarangi2025Hyp) (hLO : LelargeOulamara2018Hyp) :
    ∀ ε > 0, ∀ᶠ d : ℕ in atTop,
      2 * Real.log (d : ℝ) - 2 * Real.log (Real.log (d : ℝ)) + 2 - 2 * Real.log 2 - ε ≤
        (d : ℝ) * alphaRSB d := by
  rcases hGH with ⟨α, hα_lim, hα_ev⟩
  intro ε hε
  filter_upwards [eventually_ge_atTop 3, hα_ev,
    hα_lim.eventually (Metric.ball_mem_nhds 0 hε)] with d hd3 ⟨hα0, hα2, hEpos, hM1, hM2⟩ hball
  have hα_le : α d ≤ alphaRSB d := by
    by_contra hlt; push Not at hlt
    rcases hardcore_mem_witnessSet_of_alphaRSB_lt hd3 hlt hα2 with ⟨_, _, ν, hν, hpos⟩
    obtain ⟨δ, hδ, _, hexp_rrg⟩ := strict_free_energy_gap_hardcore hLO hd3 hα0 hα2 hν hpos
    have hd1 : 1 ≤ d := by omega
    let lam : ℝ := α d * (1 - α d) ^ (d - 1) / (1 - 2 * α d) ^ d
    have hlam_pos : 0 < lam := by
      have : 0 < 1 - α d := by linarith
      have : 0 < 1 - 2 * α d := by linarith
      positivity
    have hlamC : hardcoreFugacity d (α d : ℂ) = (lam : ℂ) := by
      simp [hardcoreFugacity, lam]
    have hlam_re : (hardcoreFugacity d (α d : ℂ)).re = lam := by rw [hlamC, Complex.ofReal_re]
    rw [hlam_re] at hM1
    obtain ⟨c, hc, htail⟩ :=
      (regular_logz_concentration hd1 (q := 2) (by omega) hlam_pos
        (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) ≠ 1)).1
    obtain ⟨p₀, hp₀, hsimp⟩ := simplicity_prob_lower hd3
    let X : ∀ n, RegPairing d n → ℝ := fun n g =>
      Real.log (hardcorePartitionFnPairing g (lam : ℂ)).re
    have hXY : ∀ n (g : RegPairing d n), SimpleGraph.IsSimplePairing g →
        X n g = Real.log (hardcoreZ d (SimpleGraph.pairingToSimpleGraph g) (α d : ℂ)).re :=
      fun n g hg => by
        dsimp only [X]; rw [hardcoreZ, hlamC, hardcorePartitionFnPairing_eq_of_isSimplePairing hg]
    have hsqrt0 : Tendsto (fun n : ℕ => (gaussianL1Const c / p₀) / Real.sqrt (n : ℝ))
        atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
    have hcm_mean : ∀ᶠ (n : ℕ) in admissibleFilter d,
        (1 / (n : ℝ)) * ∫ g, X n g ∂cmMeasure d n ≤ (hardcorePhi d (α d : ℂ)).re - 3 / 4 * δ := by
      filter_upwards [Filter.mem_inf_of_right (Filter.mem_principal_self _),
        Filter.mem_inf_of_left hsimp,
        Filter.mem_inf_of_left (hsqrt0.eventually (gt_mem_nhds (by linarith : 0 < δ / 4))),
        hexp_rrg] with n hadm hsp hsq hrrg
      have hn1 : 1 ≤ n := by have := hadm.1; have := hadm.2.1; omega
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
      have hs_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn_pos
      have : IsProbabilityMeasure (cmMeasure d n) := isProbabilityMeasure_cmMeasure hadm
      have hPA : p₀ ≤ (cmMeasure d n).real {σ | SimpleGraph.IsSimplePairing σ} := hsp hadm
      have hdiff := abs_integral_cond_sub_le_of_gaussian_tail hc hn1 (htail n hn1)
        (lt_of_lt_of_le hp₀ hPA)
      rw [← integral_rrg_eq_integral_cond_simple (X := X n)
        (Y := fun G => Real.log (hardcoreZ d G (α d : ℂ)).re) (hXY n)] at hdiff
      have h1 : (gaussianL1Const c /
            (cmMeasure d n).real {σ | SimpleGraph.IsSimplePairing σ}) * Real.sqrt (n : ℝ) ≤
          (gaussianL1Const c / p₀) * Real.sqrt (n : ℝ) :=
        mul_le_mul_of_nonneg_right
          (div_le_div_of_nonneg_left (gaussianL1Const_nonneg c) hp₀ hPA) hs_pos.le
      have h2 : |∫ G, Real.log (hardcoreZ d G (α d : ℂ)).re ∂rrgMeasure d n -
          ∫ τ, X n τ ∂cmMeasure d n| ≤ (δ / 4) * (n : ℝ) := by
        have h3 := (div_lt_iff₀ hs_pos).mp hsq
        have h4 := Real.mul_self_sqrt hn_pos.le
        exact (hdiff.trans h1).trans (by nlinarith)
      have h3 : (1 / (n : ℝ)) * (∫ τ, X n τ ∂cmMeasure d n -
          ∫ G, Real.log (hardcoreZ d G (α d : ℂ)).re ∂rrgMeasure d n) ≤ δ / 4 := by
        rw [one_div, inv_mul_eq_div, div_le_iff₀ hn_pos]
        linarith [(abs_le.mp h2).1]
      rw [mul_sub] at h3; linarith
    have hfl : Tendsto (fun n : ℕ => ((Nat.floor (α d * (n : ℝ)) : ℕ) : ℝ) / (n : ℝ))
        (admissibleFilter d) (𝓝 (α d)) := by
      have h0 : Tendsto (fun n : ℕ => α d - 1 / (n : ℝ)) atTop (𝓝 (α d)) := by
        simpa only [sub_zero] using (tendsto_const_nhds (x := α d)).sub
          (tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop (R := ℝ)))
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (h0.mono_left inf_le_left)
        tendsto_const_nhds ?_ ?_
      · filter_upwards [Filter.mem_inf_of_left (eventually_ge_atTop 1)] with n hn
        have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
        have hlt := Nat.lt_floor_add_one (α d * (n : ℝ))
        rw [show α d - 1 / (n : ℝ) = (α d * (n : ℝ) - 1) / (n : ℝ) by field_simp [hn_pos.ne']]
        exact div_le_div_of_nonneg_right (by linarith) hn_pos.le
      · filter_upwards [Filter.mem_inf_of_left (eventually_ge_atTop 1)] with n hn
        have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
        rw [div_le_iff₀ hn_pos]
        exact Nat.floor_le (mul_nonneg hα0.le hn_pos.le)
    have hlog2_zero : Tendsto (fun n : ℕ => Real.log 2 / (n : ℝ)) (admissibleFilter d) (𝓝 0) :=
      (tendsto_const_nhds.div_atTop
        (tendsto_natCast_atTop_atTop (R := ℝ))).mono_left inf_le_left
    have hlog4_zero : Tendsto (fun n : ℕ => Real.log 4 / (n : ℝ)) (admissibleFilter d) (𝓝 0) :=
      (tendsto_const_nhds.div_atTop
        (tendsto_natCast_atTop_atTop (R := ℝ))).mono_left inf_le_left
    have hlb_lim : Tendsto (fun n : ℕ =>
        ((Nat.floor (α d * (n : ℝ)) : ℕ) : ℝ) / (n : ℝ) * Real.log lam +
          Real.log (∫ g, (indepSetSizeCount g (α d) : ℝ) ∂cmMeasure d n) / (n : ℝ) -
          Real.log 2 / (n : ℝ))
        (admissibleFilter d) (𝓝 (hardcorePhi d (α d : ℂ)).re) := by
      have h1 := ((hfl.mul_const (Real.log lam)).add hM1).sub hlog2_zero
      simpa [add_sub_cancel, sub_zero] using h1
    have hLHS_lim : Tendsto (fun n : ℕ =>
        -Real.log 4 / (n : ℝ) -
          Real.log ((∫ g, ((indepSetSizeCount g (α d) : ℝ) ^ 2) ∂cmMeasure d n) /
            (∫ g, (indepSetSizeCount g (α d) : ℝ) ∂cmMeasure d n) ^ 2) / (n : ℝ))
        (admissibleFilter d) (𝓝 0) := by
      have h1 := (hlog4_zero.neg).sub hM2
      simpa [neg_div] using h1
    have hRHS_lim : Tendsto (fun n : ℕ => Real.log 2 / (n : ℝ) - c * (δ / 2) ^ 2)
        (admissibleFilter d) (𝓝 (-c * (δ / 2) ^ 2)) := by
      simpa [zero_sub, neg_mul] using hlog2_zero.sub tendsto_const_nhds
    have hcomp : ∀ᶠ (n : ℕ) in admissibleFilter d,
        -Real.log 4 / (n : ℝ) -
          Real.log ((∫ g, ((indepSetSizeCount g (α d) : ℝ) ^ 2) ∂cmMeasure d n) /
            (∫ g, (indepSetSizeCount g (α d) : ℝ) ∂cmMeasure d n) ^ 2) / (n : ℝ) ≤
          Real.log 2 / (n : ℝ) - c * (δ / 2) ^ 2 := by
      filter_upwards [Filter.mem_inf_of_right (Filter.mem_principal_self _),
        hEpos, hcm_mean,
        hlb_lim.eventually (lt_mem_nhds (by linarith :
          (hardcorePhi d (α d : ℂ)).re - δ / 4 < (hardcorePhi d (α d : ℂ)).re))] with
        n hadm hEn hmean hlb
      have hn1 : 1 ≤ n := by have := hadm.1; have := hadm.2.1; omega
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
      have : IsProbabilityMeasure (cmMeasure d n) := isProbabilityMeasure_cmMeasure hadm
      let E : ℝ := ∫ g, (indepSetSizeCount g (α d) : ℝ) ∂cmMeasure d n
      let S2 : ℝ := ∫ g, (indepSetSizeCount g (α d) : ℝ) ^ 2 ∂cmMeasure d n
      obtain ⟨hPZ, hS2_pos⟩ := paley_zygmund_half_finite (P := cmMeasure d n) hEn
      have hsub : {g : RegPairing d n | E / 2 ≤ (indepSetSizeCount g (α d) : ℝ)} ⊆
          {g : RegPairing d n |
            (δ / 2) * (n : ℝ) ≤ |X n g - ∫ τ, X n τ ∂cmMeasure d n|} := fun g hg => by
        have hZ_ge : (E / 2) * lam ^ Nat.floor (α d * (n : ℝ)) ≤
            (hardcorePartitionFnPairing g (lam : ℂ)).re :=
          (mul_le_mul_of_nonneg_right hg (pow_nonneg hlam_pos.le _)).trans
            (indepSetSizeCount_le_hardcorePartitionFnPairing g (α d) hlam_pos)
        have hlogZ : Real.log (E / 2) + (Nat.floor (α d * (n : ℝ)) : ℝ) * Real.log lam ≤ X n g := by
          have h1 := Real.log_le_log (mul_pos (half_pos hEn) (pow_pos hlam_pos _)) hZ_ge
          rwa [Real.log_mul (half_pos hEn).ne' (pow_pos hlam_pos _).ne', Real.log_pow] at h1
        have hX_ge : ((hardcorePhi d (α d : ℂ)).re - δ / 4) * (n : ℝ) ≤ X n g := by
          have hlogE2 : Real.log (E / 2) = Real.log E - Real.log 2 :=
            Real.log_div hEn.ne' two_ne_zero
          have hlb' : (hardcorePhi d (α d : ℂ)).re - δ / 4 <
              (Real.log E - Real.log 2 + (Nat.floor (α d * (n : ℝ)) : ℝ) * Real.log lam) /
                (n : ℝ) := by
            have heq : ((Nat.floor (α d * (n : ℝ)) : ℕ) : ℝ) / (n : ℝ) * Real.log lam +
                Real.log E / (n : ℝ) - Real.log 2 / (n : ℝ) =
                (Real.log E - Real.log 2 +
                  (Nat.floor (α d * (n : ℝ)) : ℝ) * Real.log lam) / (n : ℝ) := by
              field_simp [hn_pos.ne']; ring
            linarith
          have hmul := (lt_div_iff₀ hn_pos).mp hlb'
          linarith
        have hmean_n : ∫ τ, X n τ ∂cmMeasure d n ≤
            ((hardcorePhi d (α d : ℂ)).re - 3 / 4 * δ) * (n : ℝ) := by
          rwa [one_div, inv_mul_eq_div, div_le_iff₀ hn_pos] at hmean
        have hgap : (δ / 2) * (n : ℝ) ≤ X n g - ∫ τ, X n τ ∂cmMeasure d n := by nlinarith
        exact hgap.trans (le_abs_self _)
      have hprob_le : (1 / 4 : ℝ) * (E ^ 2 / S2) ≤
          2 * Real.exp (-c * ((δ / 2) * (n : ℝ)) ^ 2 / (n : ℝ)) :=
        hPZ.trans ((measureReal_mono hsub).trans
          (htail n hn1 ((δ / 2) * (n : ℝ)) (by positivity)))
      have hlog_le := Real.log_le_log (by positivity) hprob_le
      have hL : Real.log ((1 / 4 : ℝ) * (E ^ 2 / S2)) =
          -Real.log 4 - Real.log (S2 / E ^ 2) := by
        rw [Real.log_mul (by norm_num) (div_pos (sq_pos_of_pos hEn) hS2_pos).ne', one_div,
          Real.log_inv,
          show Real.log (E ^ 2 / S2) = -Real.log (S2 / E ^ 2) by rw [← Real.log_inv, inv_div]]
        ring
      have hR : Real.log (2 * Real.exp (-c * ((δ / 2) * (n : ℝ)) ^ 2 / (n : ℝ))) =
          Real.log 2 - c * (δ / 2) ^ 2 * (n : ℝ) := by
        rw [Real.log_mul two_ne_zero (Real.exp_pos _).ne', Real.log_exp]
        field_simp [hn_pos.ne']; ring
      rw [hL, hR] at hlog_le
      have hdiv := div_le_div_of_nonneg_right hlog_le hn_pos.le
      rw [sub_div, sub_div, mul_div_cancel_right₀ _ hn_pos.ne'] at hdiv
      exact hdiv
    have : (admissibleFilter d).NeBot := neBot_admissibleFilter hd3
    have hcontra : (0 : ℝ) ≤ -c * (δ / 2) ^ 2 :=
      le_of_tendsto_of_tendsto hLHS_lim hRHS_lim hcomp
    have hneg : 0 < c * (δ / 2) ^ 2 := by positivity
    linarith
  have hd_nn : (0 : ℝ) ≤ (d : ℝ) := Nat.cast_nonneg d
  have h1 : |(d : ℝ) * α d - (2 * Real.log (d : ℝ) - 2 * Real.log (Real.log (d : ℝ)) + 2 -
      2 * Real.log 2)| < ε := by simpa [Real.dist_eq] using hball
  have h2 := (abs_lt.mp h1).1
  nlinarith [mul_le_mul_of_nonneg_left hα_le hd_nn]

/-- **Sharp hardcore asymptotic upper bound (Section 4.5, Eq. 2)**: unconditionally, for every
`ε > 0` and all sufficiently large `d`,
`d * α_RSB(d) ≤ 2 log d - 2 log log d + 2 - 2 log 2 + ε`. -/
theorem alphaRSB_upper_asymptotic_sharp :
    ∀ ε > 0, ∀ᶠ d : ℕ in atTop,
      (d : ℝ) * alphaRSB d ≤
        2 * Real.log (d : ℝ) - 2 * Real.log (Real.log (d : ℝ)) + 2 - 2 * Real.log 2 + ε := by
  intro ε hε
  let t : ℕ → ℝ := fun d =>
    2 * Real.log (d : ℝ) - 2 * Real.log (Real.log (d : ℝ)) + 2 - 2 * Real.log 2 + ε
  have hlogd : Tendsto (fun d : ℕ => Real.log (d : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hratio : Tendsto (fun d : ℕ => t d / (2 * Real.log (d : ℝ))) atTop (𝓝 1) := by
    have h1 : Tendsto (fun d : ℕ => Real.log (Real.log (d : ℝ)) / Real.log (d : ℝ))
        atTop (𝓝 0) := tendsto_log_div_self.comp hlogd
    have h2 : Tendsto (fun d : ℕ => (2 - 2 * Real.log 2 + ε) / (2 * Real.log (d : ℝ)))
        atTop (𝓝 0) := tendsto_const_nhds.div_atTop (hlogd.const_mul_atTop two_pos)
    have hlim : Tendsto (fun d : ℕ =>
        1 - Real.log (Real.log (d : ℝ)) / Real.log (d : ℝ) +
          (2 - 2 * Real.log 2 + ε) / (2 * Real.log (d : ℝ))) atTop (𝓝 1) := by
      simpa using (tendsto_const_nhds.sub h1).add h2
    refine hlim.congr' ?_
    filter_upwards [hlogd.eventually_gt_atTop 0] with d hld
    dsimp only [t]; field_simp [hld.ne']; ring
  have hθ0_lim : Tendsto (fun d : ℕ => t d / (d : ℝ)) atTop (𝓝 0) := by
    have hld_d : Tendsto (fun d : ℕ => 2 * Real.log (d : ℝ) / (d : ℝ)) atTop (𝓝 0) := by
      have h1 := (tendsto_log_div_self.comp (tendsto_natCast_atTop_atTop (R := ℝ))).const_mul 2
      simpa [mul_div_assoc] using h1
    have hprod : Tendsto (fun d : ℕ =>
        (t d / (2 * Real.log (d : ℝ))) * (2 * Real.log (d : ℝ) / (d : ℝ))) atTop (𝓝 0) := by
      simpa using hratio.mul hld_d
    refine hprod.congr' ?_
    filter_upwards [hlogd.eventually_gt_atTop 0] with d hld
    field_simp [hld.ne']
  have hinner_lim : Tendsto (fun d : ℕ =>
      ε / 2 - t d / (d : ℝ) + Real.log (t d / (2 * Real.log (d : ℝ))))
      atTop (𝓝 (ε / 2)) := by
    have hlogr : Tendsto (fun d : ℕ => Real.log (t d / (2 * Real.log (d : ℝ)))) atTop (𝓝 0) := by
      simpa [Function.comp_def, Real.log_one] using
        (Real.continuousAt_log one_ne_zero).tendsto.comp hratio
    simpa using (tendsto_const_nhds.sub hθ0_lim).add hlogr
  filter_upwards [eventually_ge_atTop 3, hlogd.eventually_gt_atTop 0,
    hratio.eventually (lt_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1)),
    hθ0_lim.eventually (gt_mem_nhds one_pos),
    hinner_lim.eventually (lt_mem_nhds (half_pos hε))] with d hd3 hld hr_gt hθ1 hinner_pos
  have hdR : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
  have ht_pos : 0 < t d := by
    have h1 := (lt_div_iff₀ (mul_pos two_pos hld)).mp hr_gt
    nlinarith
  let θ : ℝ := t d / (d : ℝ)
  have hθ0 : 0 < θ := div_pos ht_pos hdR
  obtain ⟨ν, hν, hle⟩ := hardcore_hard_witness_lower (by omega : 1 ≤ d) hθ0 hθ1
  have hsym : θ ^ 2 ≤ (1 + θ) * Real.log (1 + θ) + (1 - θ) * Real.log (1 - θ) := by
    have h1 := xlogx_sub_ge_quad_sub_cube (by linarith : -1 < θ)
    have h2 := xlogx_sub_ge_quad_sub_cube (by linarith : -1 < -θ)
    rw [show (1 : ℝ) + -θ = 1 - θ by ring] at h2
    linarith
  have hsym_div : θ ^ 2 / (1 + θ) ≤
      Real.log (1 + θ) + ((1 - θ) / (1 + θ)) * Real.log (1 - θ) := by
    have h1θ : (0 : ℝ) < 1 + θ := by linarith
    rw [div_le_iff₀ h1θ]
    calc θ ^ 2 ≤ (1 + θ) * Real.log (1 + θ) + (1 - θ) * Real.log (1 - θ) := hsym
      _ = (Real.log (1 + θ) + ((1 - θ) / (1 + θ)) * Real.log (1 - θ)) * (1 + θ) := by
          field_simp [h1θ.ne']
  have hlog1p : Real.log (1 + θ) ≤ θ := by
    linarith [Real.log_le_sub_one_of_pos (by linarith : (0 : ℝ) < 1 + θ)]
  have hlogθ : Real.log θ = Real.log 2 + Real.log (Real.log (d : ℝ)) +
      Real.log (t d / (2 * Real.log (d : ℝ))) - Real.log (d : ℝ) := by
    dsimp only [θ]
    rw [Real.log_div ht_pos.ne' hdR.ne']
    conv_lhs =>
      rw [show t d = (2 * Real.log (d : ℝ)) * (t d / (2 * Real.log (d : ℝ))) by
        field_simp [hld.ne']]
    rw [Real.log_mul (mul_pos two_pos hld).ne' (div_pos ht_pos (mul_pos two_pos hld)).ne',
      Real.log_mul two_ne_zero hld.ne']
  have hinner_eq : ((d : ℝ) / 2) * θ - (1 + θ) + Real.log θ =
      ε / 2 - t d / (d : ℝ) + Real.log (t d / (2 * Real.log (d : ℝ))) := by
    rw [hlogθ]
    have hdθ : ((d : ℝ) / 2) * θ = t d / 2 := by dsimp only [θ]; field_simp [hdR.ne']
    rw [hdθ]; dsimp only [t, θ]; ring
  have hpos : 0 < betheFunctionalInt (hardcoreKernel d) d (θ / (1 + θ)) ν := by
    have h1 : (θ / (1 + θ)) * (((d : ℝ) / 2) * θ - (1 + θ) + Real.log θ) ≤
        ((d : ℝ) - 2) / 2 * Real.log (1 + θ) +
          ((d : ℝ) / 2) * ((1 - θ) / (1 + θ)) * Real.log (1 - θ) +
          (θ / (1 + θ)) * Real.log θ := by
      have hmul := mul_le_mul_of_nonneg_left hsym_div (by positivity : (0 : ℝ) ≤ (d : ℝ) / 2)
      have hrew : ((d : ℝ) / 2) * (θ ^ 2 / (1 + θ)) - θ + (θ / (1 + θ)) * Real.log θ =
          (θ / (1 + θ)) * (((d : ℝ) / 2) * θ - (1 + θ) + Real.log θ) := by
        field_simp [show 1 + θ ≠ 0 by linarith]
      linarith
    rw [hinner_eq] at h1
    exact lt_of_lt_of_le (mul_pos (div_pos hθ0 (by linarith)) hinner_pos) (h1.trans hle)
  have hmem : θ / (1 + θ) ∈ hardcoreRSBWitnessSet d :=
    ⟨div_pos hθ0 (by linarith), by rw [div_lt_div_iff₀ (by linarith) two_pos]; linarith,
      ν, hν, hpos⟩
  have hne : (hardcoreRSBWitnessSet d).Nonempty := ⟨_, hmem⟩
  have hle_rsb : alphaRSB d ≤ θ := by
    have h1 : alphaRSB d ≤ θ / (1 + θ) := by
      simp only [alphaRSB, hne, ↓reduceIte]
      exact csInf_le ⟨0, fun x hx => hx.1.le⟩ hmem
    exact h1.trans (div_le_self hθ0.le (by linarith))
  calc (d : ℝ) * alphaRSB d ≤ (d : ℝ) * θ := mul_le_mul_of_nonneg_left hle_rsb hdR.le
    _ = t d := by dsimp only [θ]; field_simp [hdR.ne']

/-- **Hardcore RSB threshold asymptotic (Eq. 2)**:
`d * α_RSB(d) = 2 log d - 2 log log d + 2 - 2 log 2 + o_d(1)`. -/
theorem alphaRSB_asymptotic (hGH : GerencserHarangi2025Hyp) (hLO : LelargeOulamara2018Hyp) :
    Tendsto (fun d : ℕ => (d : ℝ) * alphaRSB d -
      (2 * Real.log (d : ℝ) - 2 * Real.log (Real.log (d : ℝ)) + 2 - 2 * Real.log 2))
      atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hev := (alphaRSB_lower_asymptotic hGH hLO (ε / 2) (half_pos hε)).and
    (alphaRSB_upper_asymptotic_sharp (ε / 2) (half_pos hε))
  rcases Filter.eventually_atTop.mp hev with ⟨N, hN⟩
  refine ⟨N, fun d hd => ?_⟩
  obtain ⟨hlo, hhi⟩ := hN d hd
  rw [Real.dist_eq, sub_zero, abs_lt]
  exact ⟨by linarith, by linarith⟩

end HardcoreAsymptotics

/-! ### 3. Proper `q`-Coloring Asymptotic Bounds and Eq. (3) (Lemma 4.29) -/

section ColoringAsymptotics

/-- **External literature hypothesis (Lemma 4.29, citing Coja-Oghlan–Krzakala–Perkins–Zdeborová
2018)**: there exists `ε : ℕ → ℝ` with `ε q → 0` such that for all sufficiently large `q` and all
real `3 ≤ r < (2 q - 1) log q - 2 log 2 + ε q`, every `ν ∈ 𝒫_{U_q}` satisfies
`𝔼_{K ∼ Poisson(r)}[ℬ_{K,0}(ν)] ≤ 0`. -/
@[expose] def CojaOghlanKrzakalaPerkinsZdeborova2018Hyp : Prop :=
  ∃ ε : ℕ → ℝ, Tendsto ε atTop (𝓝 0) ∧
    ∀ᶠ q : ℕ in atTop, ∀ r : ℝ, 3 ≤ r →
      r < (2 * (q : ℝ) - 1) * Real.log (q : ℝ) - 2 * Real.log 2 + ε q →
      ∀ ν ∈ CavityMessageDist (fun a => ((pottsKernel 3 q).π (0 : ℂ) a).re),
        ∫ k : ℕ, betheFunctionalInt (pottsKernel 3 q) k 0 ν ∂poissonMeasure r.toNNReal ≤ 0

private lemma coloring_betheFunctional_continuousOn_Ici {q : ℕ} (hq : 2 ≤ q)
    {ν : ProbabilityMeasure (Simplex (Fin q))}
    (hν : ν ∈ CavityMessageDist (fun a => ((pottsKernel 3 q).π (0 : ℂ) a).re)) :
    ContinuousOn (fun s : ℝ => betheFunctional (pottsKernel 3 q) s 0 ν) (Set.Ici 0) := by
  have hν' : ν ∈ CavityMessageDist (fun a => ((pottsKernel 3 q).π ((0 : ℝ) : ℂ) a).re) := by
    simpa using hν
  have hconv := (coloring_betheFunctional_convexOn 3 hq hν').1
  intro s hs
  rcases eq_or_lt_of_le (Set.mem_Ici.mp hs) with rfl | hs_pos
  · let lin : ℝ → ℝ := fun t =>
      (1 - t) * betheFunctionalInt (pottsKernel 3 q) 0 0 ν +
        t * betheFunctionalInt (pottsKernel 3 q) 1 0 ν
    have hcont : ContinuousWithinAt lin (Set.Ici 0) 0 :=
      (((continuous_const.sub continuous_id).mul continuous_const).add
        (continuous_id.mul continuous_const)).continuousWithinAt
    refine hcont.congr_of_eventuallyEq ?_ (by simp [betheFunctional, lin])
    filter_upwards [Ico_mem_nhdsGE zero_lt_one] with t ht
    have hfl : Nat.floor t = 0 := Nat.floor_eq_zero.mpr ht.2
    simp [betheFunctional, lin, hfl]
  · have hopen := hconv.continuousOn_interior
    rw [interior_Ici] at hopen
    exact (hopen.continuousAt (Ioi_mem_nhds hs_pos)).continuousWithinAt

private lemma abs_coloring_betheFunctionalInt_le {q : ℕ} (hq : 2 ≤ q)
    {ν : ProbabilityMeasure (Simplex (Fin q))}
    (hν : ν ∈ CavityMessageDist (fun a => ((pottsKernel 3 q).π (0 : ℂ) a).re)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ k : ℕ, |betheFunctionalInt (pottsKernel 3 q) k 0 ν| ≤ C * (k : ℝ) := by
  let E0 : ℝ := ∫ p : Simplex (Fin q) × Simplex (Fin q),
    cavityEdgeFactor (pottsKernel 3 q) 0 p.1 p.2 *
      Real.log (cavityEdgeFactor (pottsKernel 3 q) 0 p.1 p.2)
    ∂((ν : Measure (Simplex (Fin q))).prod (ν : Measure (Simplex (Fin q))))
  refine ⟨Real.log 2 + |E0| / 2, by positivity, fun k => ?_⟩
  let Pd : Measure (Fin k → Simplex (Fin q)) :=
    Measure.pi (fun _ : Fin k => (ν : Measure (Simplex (Fin q))))
  let V : (Fin k → Simplex (Fin q)) → ℝ := cavityVertexFactor (pottsKernel 3 q) k 0
  have hV_bd : ∀ μ, 0 ≤ V μ ∧ V μ ≤ 2 ^ k := fun μ =>
    potts_vertex_bounds 3 k hq le_rfl zero_le_one μ
  have hV_cont : Continuous V :=
    continuous_finsetSum _ fun _ _ => continuous_const.mul (continuous_finsetProd _ fun i _ =>
      continuous_finsetSum _ fun b _ =>
        continuous_const.mul ((continuous_simplex_coord b).comp (continuous_apply i)))
  have hV_int : Integrable V Pd :=
    Integrable.of_bound hV_cont.aestronglyMeasurable (2 ^ k)
      (ae_of_all _ fun μ => by rw [Real.norm_of_nonneg (hV_bd μ).1]; exact (hV_bd μ).2)
  have hVlog_int : Integrable (fun μ => V μ * Real.log (V μ)) Pd := by
    obtain ⟨M, hM⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 2 ^ k)).exists_bound_of_continuousOn
      Real.continuous_mul_log.continuousOn
    exact Integrable.of_bound (Real.continuous_mul_log.comp hV_cont).aestronglyMeasurable M
      (ae_of_all _ fun μ => hM _ ⟨(hV_bd μ).1, (hV_bd μ).2⟩)
  have hV_mean : ∫ μ, V μ ∂Pd = 1 := by
    have hqR : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (by omega)
    have hPreal : ∀ a b : Fin q, ((pottsKernel 3 q).P ((0 : ℝ) : ℂ) a b).im = 0 := fun a b => by
      have hC : (pottsKernel 3 q).P ((0 : ℝ) : ℂ) a b =
          (((if a = b then (0 : ℝ) else 1) / ((q : ℝ) * ((q : ℝ) - 1 + 0)) : ℝ) : ℂ) := by
        simp only [pottsKernel]; split_ifs <;> push_cast <;> rfl
      rw [hC, Complex.ofReal_im]
    have hπ : ∀ a : Fin q, ((pottsKernel 3 q).π ((0 : ℝ) : ℂ) a).re = 1 / (q : ℝ) :=
      pottsKernel_π_re 3 hq le_rfl
    exact integral_cavityVertexFactor_eq_one (pottsKernel 3 q) k hPreal
      (fun a => by rw [hπ a]; positivity) (by simp_rw [hπ]; simp [hqR.ne']) (by simpa using hν)
  have hV_lo : 0 ≤ ∫ μ, V μ * Real.log (V μ) ∂Pd := by
    have h1 : Integrable (fun μ => V μ - 1) Pd := hV_int.sub (integrable_const 1)
    have hmono := integral_mono h1 hVlog_int fun μ => by
      rcases eq_or_lt_of_le (hV_bd μ).1 with h0 | hpos
      · rw [← h0]; simp
      · have h2 := Real.log_le_sub_one_of_pos (inv_pos.mpr hpos)
        rw [Real.log_inv] at h2
        have h3 := mul_le_mul_of_nonneg_left h2 hpos.le
        rw [mul_sub, mul_inv_cancel₀ hpos.ne', mul_one] at h3
        linarith
    rwa [integral_sub hV_int (integrable_const 1), hV_mean, integral_const, probReal_univ,
      one_smul, sub_self] at hmono
  have hV_hi : ∫ μ, V μ * Real.log (V μ) ∂Pd ≤ (k : ℝ) * Real.log 2 := by
    have hmono := integral_mono hVlog_int (hV_int.const_mul ((k : ℝ) * Real.log 2)) fun μ => by
      rcases eq_or_lt_of_le (hV_bd μ).1 with h0 | hpos
      · rw [← h0]; simp
      · have hlog : Real.log (V μ) ≤ (k : ℝ) * Real.log 2 := by
          rw [← Real.log_pow]
          exact Real.log_le_log hpos (hV_bd μ).2
        calc V μ * Real.log (V μ) ≤ V μ * ((k : ℝ) * Real.log 2) :=
              mul_le_mul_of_nonneg_left hlog hpos.le
          _ = (k : ℝ) * Real.log 2 * V μ := mul_comm _ _
    rwa [integral_const_mul, hV_mean, mul_one] at hmono
  have hV_abs : |∫ μ, V μ * Real.log (V μ) ∂Pd| ≤ Real.log 2 * (k : ℝ) := by
    rw [abs_of_nonneg hV_lo]; linarith
  have hE_abs : |((k : ℝ) / 2) * E0| = |E0| / 2 * (k : ℝ) := by
    rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (k : ℝ) / 2)]; ring
  change |(∫ μ, V μ * Real.log (V μ) ∂Pd) - ((k : ℝ) / 2) * E0| ≤ _
  calc |(∫ μ, V μ * Real.log (V μ) ∂Pd) - ((k : ℝ) / 2) * E0|
      ≤ |∫ μ, V μ * Real.log (V μ) ∂Pd| + |((k : ℝ) / 2) * E0| := abs_sub _ _
    _ ≤ Real.log 2 * (k : ℝ) + |E0| / 2 * (k : ℝ) := by linarith [hV_abs, hE_abs]
    _ = (Real.log 2 + |E0| / 2) * (k : ℝ) := by ring

/-- **Proper `q`-coloring asymptotic lower bound (Section 4.5, Lemma 4.29)**: under
`CojaOghlanKrzakalaPerkinsZdeborova2018Hyp`, for every `ε > 0` and all sufficiently large `q`,
`(2 q - 1) log q - 2 log 2 - ε ≤ d_RSB(q)`. -/
theorem dRSB_lower_asymptotic (hCKPZ : CojaOghlanKrzakalaPerkinsZdeborova2018Hyp) :
    ∀ ε > 0, ∀ᶠ q : ℕ in atTop,
      (((2 * (q : ℝ) - 1) * Real.log (q : ℝ) - 2 * Real.log 2 - ε : ℝ) : EReal) ≤ dRSB q := by
  rcases hCKPZ with ⟨δ, hδ_lim, hδ_ev⟩
  intro ε hε
  filter_upwards [eventually_ge_atTop 3, hδ_ev,
    hδ_lim.eventually (Metric.ball_mem_nhds 0 hε)] with q hq3 hq_po hδ_ball
  have hδ_gt : -ε < δ q := (abs_lt.mp (by simpa [Real.dist_eq] using hδ_ball)).1
  unfold dRSB
  refine le_sInf ?_
  rintro _ ⟨r, ⟨hr3, ν, hν, hpos⟩, rfl⟩
  rw [EReal.coe_le_coe_iff]
  by_contra hlt; push Not at hlt
  have hr_lt : r < (2 * (q : ℝ) - 1) * Real.log (q : ℝ) - 2 * Real.log 2 + δ q := by linarith
  have hpo := hq_po r hr3 hr_lt ν hν
  let μ : Measure ℕ := poissonMeasure r.toNNReal
  have hr0 : 0 ≤ r := by linarith
  obtain ⟨hnat_int, hnat_mean⟩ := poissonMeasure_integral_natCast r.toNNReal
  rw [Real.coe_toNNReal r hr0] at hnat_mean
  have hν' : ν ∈ CavityMessageDist (fun a => ((pottsKernel 3 q).π ((0 : ℝ) : ℂ) a).re) := by
    simpa using hν
  have hconv := (coloring_betheFunctional_convexOn 3 (by omega) hν').1
  have hcont := coloring_betheFunctional_continuousOn_Ici (by omega) hν
  obtain ⟨C, hC0, hCbd⟩ := abs_coloring_betheFunctionalInt_le (by omega) hν
  have hg_int : Integrable (fun k : ℕ => betheFunctional (pottsKernel 3 q) (k : ℝ) 0 ν) μ := by
    refine (hnat_int.const_mul C).mono' (Measurable.of_discrete).aestronglyMeasurable
      (ae_of_all _ fun k => ?_)
    rw [Real.norm_eq_abs, betheFunctional_natCast]
    exact hCbd k
  have hjensen := hconv.map_integral_le hcont isClosed_Ici
    (ae_of_all _ fun k : ℕ => Nat.cast_nonneg k) hnat_int hg_int
  rw [hnat_mean] at hjensen
  simp_rw [betheFunctional_natCast] at hjensen
  linarith

/-- **Sharp proper `q`-coloring hard-field witness lower bound (Section 4.5)**: for `q ≥ 3`,
the uniform hard-field law `ν_hard = (1/q) ∑_a δ_{e_a}` satisfies for every `k : ℕ`,
`(k / 2) log(q / (q - 1)) - log q + log 2 · ((q - 1)(1 - 1/(q - 1))^k -
(q - 1)(q - 2)(1 - 2/(q - 1))^k) ≤ ℬ_{k,0}(ν_hard)`. -/
theorem coloring_hard_witness_sharp_lower (d₀ : ℕ) {q : ℕ} (hq : 3 ≤ q) :
    ∃ ν ∈ CavityMessageDist (fun a => ((pottsKernel d₀ q).π ((0 : ℝ) : ℂ) a).re),
      ∀ k : ℕ,
        ((k : ℝ) / 2) * Real.log ((q : ℝ) / ((q : ℝ) - 1)) - Real.log (q : ℝ) +
          Real.log 2 * (((q : ℝ) - 1) * (1 - 1 / ((q : ℝ) - 1)) ^ k -
            ((q : ℝ) - 1) * ((q : ℝ) - 2) * (1 - 2 / ((q : ℝ) - 1)) ^ k) ≤
          betheFunctionalInt (pottsKernel d₀ q) k 0 ν := by
  have hq3 : (3 : ℝ) ≤ (q : ℝ) := Nat.cast_le.mpr hq
  have hqR : (0 : ℝ) < (q : ℝ) := by linarith
  have hqm1 : (0 : ℝ) < (q : ℝ) - 1 := by linarith
  have hq2 : 2 ≤ q := by omega
  let w : Fin q → ℝ := fun _ => 1 / (q : ℝ)
  have hw_nn : ∀ _a, 0 ≤ w _a := fun _ => by positivity
  have hw_sum : ∑ a : Fin q, w a = 1 := by
    simp [w, Finset.sum_const, nsmul_eq_mul, mul_inv_cancel₀ hqR.ne']
  let e : Fin q → Simplex (Fin q) := fun a =>
    ⟨fun b => if b = a then 1 else 0, fun b => by dsimp only; split_ifs <;> norm_num,
      by simp [Finset.sum_ite_eq']⟩
  let ν : ProbabilityMeasure (Simplex (Fin q)) := finProbMeasure w hw_nn hw_sum e
  have hν_mem : ν ∈ CavityMessageDist (fun a => ((pottsKernel d₀ q).π ((0 : ℝ) : ℂ) a).re) :=
    fun a => by
      change ∫ m, m.1 a ∂(finProbMeasure w hw_nn hw_sum e : Measure (Simplex (Fin q))) = _
      rw [integral_finProbMeasure hw_nn hw_sum e (fun m => m.1 a)]
      dsimp only
      rw [pottsKernel_π_re d₀ hq2 le_rfl a]
      simp only [w, e, ← Finset.mul_sum]
      have hs : ∑ i : Fin q, (if a = i then (1 : ℝ) else 0) = 1 := by simp [Finset.sum_ite_eq]
      rw [hs, mul_one]
  refine ⟨ν, hν_mem, fun k => ?_⟩
  let cq : ℝ := (q : ℝ) / ((q : ℝ) - 1)
  have hcq_pos : 0 < cq := div_pos hqR hqm1
  have hE_pt : ∀ a b : Fin q, cavityEdgeFactor (pottsKernel d₀ q) 0 (e a) (e b) =
      if a = b then 0 else cq := fun a b => by
    simp only [cavityEdgeFactor, e, cq, mul_ite, mul_one, mul_zero, ite_mul, one_mul, zero_mul,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, pottsKernel_M_re d₀ hq2 le_rfl]
    by_cases hab : a = b <;> simp [hab]
  have hE_eval : ∫ p : Simplex (Fin q) × Simplex (Fin q),
      cavityEdgeFactor (pottsKernel d₀ q) 0 p.1 p.2 *
        Real.log (cavityEdgeFactor (pottsKernel d₀ q) 0 p.1 p.2)
      ∂((ν : Measure (Simplex (Fin q))).prod (ν : Measure (Simplex (Fin q)))) = Real.log cq := by
    rw [integral_prod_finProbMeasure hw_nn hw_sum e]
    simp_rw [hE_pt, w]
    have hinner : ∀ a : Fin q, ∑ b : Fin q,
        (1 / (q : ℝ)) * (1 / (q : ℝ)) *
          ((if a = b then (0 : ℝ) else cq) * Real.log (if a = b then (0 : ℝ) else cq)) =
        (1 / (q : ℝ)) * Real.log cq := fun a => by
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ a)]
      simp only [↓reduceIte, Real.log_zero, mul_zero, zero_add]
      rw [Finset.sum_congr rfl
          (g := fun _ => (1 / (q : ℝ)) * (1 / (q : ℝ)) * (cq * Real.log cq))
          fun b hb => by simp [(Finset.mem_erase.mp hb).1.symm],
        Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ a), Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul, Nat.cast_sub (by omega : 1 ≤ q), Nat.cast_one]
      dsimp only [cq]; field_simp [hqR.ne', hqm1.ne']
    simp_rw [hinner, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      ← mul_assoc, mul_one_div_cancel hqR.ne', one_mul]
  let absent : (Fin k → Fin q) → Finset (Fin q) := fun c =>
    Finset.univ.filter fun a : Fin q => ∀ i : Fin k, c i ≠ a
  have hV_eq : ∀ c : Fin k → Fin q,
      cavityVertexFactor (pottsKernel d₀ q) k 0 (fun i => e (c i)) =
        (1 / (q : ℝ)) * cq ^ k * (#(absent c) : ℝ) := fun c => by
    unfold cavityVertexFactor
    have hterm : ∀ a : Fin q,
        ((pottsKernel d₀ q).π ((0 : ℝ) : ℂ) a).re *
          ∏ i : Fin k, ∑ b : Fin q, ((pottsKernel d₀ q).M ((0 : ℝ) : ℂ) a b).re * (e (c i)).1 b =
        (1 / (q : ℝ)) * cq ^ k * (if a ∈ absent c then (1 : ℝ) else 0) := fun a => by
      simp only [pottsKernel_π_re d₀ hq2 le_rfl, e, mul_ite, mul_one, mul_zero,
        Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, pottsKernel_M_re d₀ hq2 le_rfl]
      by_cases ha : a ∈ absent c
      · have hall : ∀ i : Fin k, a ≠ c i := fun i => ((Finset.mem_filter.mp ha).2 i).symm
        have hp : ∏ i : Fin k, (if a = c i then (0 : ℝ) else (q : ℝ)) / ((q : ℝ) - 1 + 0) =
            cq ^ k := by
          rw [Finset.prod_congr rfl (g := fun _ => cq) fun i _ => by simp [cq, hall i],
            Finset.prod_const, Finset.card_univ, Fintype.card_fin]
        rw [hp]; simp [ha]
      · have hex : ∃ i : Fin k, a = c i := by
          simp only [absent, Finset.mem_filter, Finset.mem_univ, true_and, not_forall,
            Classical.not_not] at ha
          rcases ha with ⟨i, hi⟩; exact ⟨i, hi.symm⟩
        rcases hex with ⟨i, hi⟩
        have hp : ∏ j : Fin k, (if a = c j then (0 : ℝ) else (q : ℝ)) / ((q : ℝ) - 1 + 0) = 0 :=
          Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])
        rw [hp]; simp [ha]
    simp_rw [hterm, ← Finset.mul_sum, Finset.sum_boole, Finset.filter_mem_eq_inter,
      Finset.univ_inter]
  have hlog_ineq : ∀ j : ℕ,
      Real.log 2 * (j : ℝ) - Real.log 2 * ((j : ℝ) * ((j : ℝ) - 1)) ≤ Real.log (1 + (j : ℝ)) := by
    intro j
    rcases j with _ | _ | j
    · simp
    · norm_num
    · push_cast
      have hj : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg j
      have h0 : 0 ≤ Real.log (1 + ((j : ℝ) + 1 + 1)) := Real.log_nonneg (by linarith)
      have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
      have hneg : Real.log 2 * ((j : ℝ) + 1 + 1) -
          Real.log 2 * (((j : ℝ) + 1 + 1) * ((j : ℝ) + 1 + 1 - 1)) =
          -(Real.log 2 * ((j : ℝ) + 2) * (j : ℝ)) := by ring
      have hnn : 0 ≤ Real.log 2 * ((j : ℝ) + 2) * (j : ℝ) := by positivity
      linarith
  have hsum_avoid : ∀ S : Finset (Fin q),
      ∑ c : Fin k → Fin q, (∏ i : Fin k, (if c i ∈ S then (0 : ℝ) else 1)) =
        ((q : ℝ) - (#S : ℝ)) ^ k := fun S => by
    rw [← Fintype.prod_sum (fun (_ : Fin k) (b : Fin q) => if b ∈ S then (0 : ℝ) else 1)]
    have h1 : ∑ b : Fin q, (if b ∈ S then (0 : ℝ) else 1) = (q : ℝ) - (#S : ℝ) := by
      have hflip : ∀ b : Fin q, (if b ∈ S then (0 : ℝ) else 1) = if b ∉ S then 1 else 0 :=
        fun b => by by_cases hb : b ∈ S <;> simp [hb]
      have hsc : ∑ b : Fin q, (if b ∈ S then (0 : ℝ) else 1) = (#(Finset.univ \ S) : ℝ) := by
        rw [Finset.sum_congr rfl fun b _ => hflip b, Finset.sum_boole, Finset.sdiff_eq_filter]
      rw [hsc, Finset.card_sdiff_of_subset (Finset.subset_univ S), Finset.card_univ,
        Nat.cast_sub (Finset.card_le_univ S), Fintype.card_fin]
    simp [h1]
  have hind_avoid : ∀ (S : Finset (Fin q)) (c : Fin k → Fin q),
      (if S ⊆ absent c then (1 : ℝ) else 0) =
        ∏ i : Fin k, (if c i ∈ S then (0 : ℝ) else 1) := fun S c => by
    by_cases hS : S ⊆ absent c
    · simp only [hS, ↓reduceIte]
      refine (Finset.prod_eq_one fun i _ => ?_).symm
      have hni : c i ∉ S := fun hmem => (Finset.mem_filter.mp (hS hmem)).2 i rfl
      simp [hni]
    · simp only [hS, ↓reduceIte]
      rw [Finset.subset_iff] at hS; push Not at hS
      rcases hS with ⟨x, hxS, hxna⟩
      simp only [absent, Finset.mem_filter, Finset.mem_univ, true_and, not_forall,
        Classical.not_not] at hxna
      rcases hxna with ⟨i, hi⟩
      exact (Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi, hxS])).symm
  have hV_int_ge : (k : ℝ) * Real.log cq - Real.log (q : ℝ) +
      Real.log 2 * (((q : ℝ) - 1) * (1 - 1 / ((q : ℝ) - 1)) ^ k -
        ((q : ℝ) - 1) * ((q : ℝ) - 2) * (1 - 2 / ((q : ℝ) - 1)) ^ k) ≤
      ∑ c : Fin k → Fin q, (∏ i : Fin k, w (c i)) *
        (cavityVertexFactor (pottsKernel d₀ q) k 0 (fun i => e (c i)) *
          Real.log (cavityVertexFactor (pottsKernel d₀ q) k 0 (fun i => e (c i)))) := by
    have hpref : (1 / (q : ℝ)) ^ k * ((1 / (q : ℝ)) * cq ^ k) =
        (1 / (q : ℝ)) * (1 / ((q : ℝ) - 1)) ^ k := by
      have h1 : (1 / (q : ℝ)) ^ k * cq ^ k = (1 / ((q : ℝ) - 1)) ^ k := by
        rw [← mul_pow]; congr 1; dsimp only [cq]; field_simp [hqR.ne', hqm1.ne']
      calc (1 / (q : ℝ)) ^ k * ((1 / (q : ℝ)) * cq ^ k)
          = (1 / (q : ℝ)) * ((1 / (q : ℝ)) ^ k * cq ^ k) := by ring
        _ = (1 / (q : ℝ)) * (1 / ((q : ℝ) - 1)) ^ k := by rw [h1]
    have hrew : ∑ c : Fin k → Fin q, (∏ i : Fin k, w (c i)) *
        (cavityVertexFactor (pottsKernel d₀ q) k 0 (fun i => e (c i)) *
          Real.log (cavityVertexFactor (pottsKernel d₀ q) k 0 (fun i => e (c i)))) =
        (1 / (q : ℝ)) * ∑ a : Fin q, (1 / ((q : ℝ) - 1)) ^ k *
          ∑ c ∈ Finset.univ.filter (fun c : Fin k → Fin q => a ∈ absent c),
            ((k : ℝ) * Real.log cq - Real.log (q : ℝ) + Real.log (#(absent c) : ℝ)) := by
      have h1 : ∀ c : Fin k → Fin q, (∏ i : Fin k, w (c i)) *
          (cavityVertexFactor (pottsKernel d₀ q) k 0 (fun i => e (c i)) *
            Real.log (cavityVertexFactor (pottsKernel d₀ q) k 0 (fun i => e (c i)))) =
          ∑ a : Fin q, (1 / (q : ℝ)) * (1 / ((q : ℝ) - 1)) ^ k *
            (if a ∈ absent c then
              (k : ℝ) * Real.log cq - Real.log (q : ℝ) + Real.log (#(absent c) : ℝ)
            else 0) := fun c => by
        rw [hV_eq c]
        have hpw : ∏ _i : Fin k, w (c _i) = (1 / (q : ℝ)) ^ k := by simp [w]
        rw [hpw]
        by_cases h0 : #(absent c) = 0
        · have hempty : absent c = ∅ := Finset.card_eq_zero.mp h0
          simp [hempty]
        · have hpos : (0 : ℝ) < (#(absent c) : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero h0)
          have hlog : Real.log ((1 / (q : ℝ)) * cq ^ k * (#(absent c) : ℝ)) =
              (k : ℝ) * Real.log cq - Real.log (q : ℝ) + Real.log (#(absent c) : ℝ) := by
            rw [Real.log_mul (mul_pos (by positivity) (pow_pos hcq_pos k)).ne' hpos.ne',
              Real.log_mul (by positivity) (pow_pos hcq_pos k).ne', one_div, Real.log_inv,
              Real.log_pow]
            ring
          rw [hlog, ← Finset.mul_sum, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const,
            nsmul_eq_mul]
          calc (1 / (q : ℝ)) ^ k * ((1 / (q : ℝ)) * cq ^ k * (#(absent c) : ℝ) *
                ((k : ℝ) * Real.log cq - Real.log (q : ℝ) + Real.log (#(absent c) : ℝ)))
              = ((1 / (q : ℝ)) ^ k * ((1 / (q : ℝ)) * cq ^ k)) * ((#(absent c) : ℝ) *
                ((k : ℝ) * Real.log cq - Real.log (q : ℝ) + Real.log (#(absent c) : ℝ))) := by
                ring
            _ = (1 / (q : ℝ)) * (1 / ((q : ℝ) - 1)) ^ k * ((#(absent c) : ℝ) *
                ((k : ℝ) * Real.log cq - Real.log (q : ℝ) + Real.log (#(absent c) : ℝ))) := by
                rw [hpref]
      simp_rw [h1]
      rw [Finset.sum_comm, Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      simp_rw [mul_assoc, ← Finset.mul_sum, Finset.sum_ite, Finset.sum_const_zero, add_zero]
    rw [hrew]
    have hper_a : ∀ a : Fin q,
        (k : ℝ) * Real.log cq - Real.log (q : ℝ) +
          Real.log 2 * (((q : ℝ) - 1) * (1 - 1 / ((q : ℝ) - 1)) ^ k -
            ((q : ℝ) - 1) * ((q : ℝ) - 2) * (1 - 2 / ((q : ℝ) - 1)) ^ k) ≤
        (1 / ((q : ℝ) - 1)) ^ k *
          ∑ c ∈ Finset.univ.filter (fun c : Fin k → Fin q => a ∈ absent c),
            ((k : ℝ) * Real.log cq - Real.log (q : ℝ) + Real.log (#(absent c) : ℝ)) := fun a => by
      let Sa : Finset (Fin k → Fin q) := Finset.univ.filter fun c => a ∈ absent c
      have hcard_Sa : (#Sa : ℝ) = ((q : ℝ) - 1) ^ k := by
        have h1 : (#Sa : ℝ) = ∑ c : Fin k → Fin q,
            ∏ i : Fin k, (if c i ∈ ({a} : Finset (Fin q)) then (0 : ℝ) else 1) := by
          rw [Finset.card_eq_sum_ones, Nat.cast_sum, Nat.cast_one]
          dsimp only [Sa]; rw [Finset.sum_filter]
          exact Finset.sum_congr rfl fun c _ => by rw [← hind_avoid {a} c]; simp
        rw [h1, hsum_avoid {a}]; simp
      have hM1 : ∑ c ∈ Sa, (#((absent c).erase a) : ℝ) =
          ((q : ℝ) - 1) * ((q : ℝ) - 2) ^ k := by
        have hswap : ∑ c ∈ Sa, (#((absent c).erase a) : ℝ) =
            ∑ b ∈ Finset.univ.erase a, ∑ c : Fin k → Fin q,
              ∏ i : Fin k, (if c i ∈ ({a, b} : Finset (Fin q)) then (0 : ℝ) else 1) := by
          have h1 : ∀ c ∈ Sa, (#((absent c).erase a) : ℝ) =
              ∑ b ∈ Finset.univ.erase a, if b ∈ absent c then (1 : ℝ) else 0 := fun c _ => by
            rw [Finset.sum_boole]
            congr 2; ext b; simp [and_comm]
          rw [Finset.sum_congr rfl h1, Finset.sum_comm]
          refine Finset.sum_congr rfl fun b _ => ?_
          dsimp only [Sa]; rw [Finset.sum_filter]
          exact Finset.sum_congr rfl fun c _ => by
            rw [← hind_avoid {a, b} c]
            by_cases ha : a ∈ absent c <;> simp [ha, Finset.insert_subset_iff]
        rw [hswap]
        have hconst : ∀ b ∈ Finset.univ.erase a,
            ∑ c : Fin k → Fin q,
              ∏ i : Fin k, (if c i ∈ ({a, b} : Finset (Fin q)) then (0 : ℝ) else 1) =
              ((q : ℝ) - 2) ^ k := fun b hb => by
          have hab : a ≠ b := (Finset.mem_erase.mp hb).1.symm
          rw [hsum_avoid {a, b}, Finset.card_pair hab]; norm_num
        rw [Finset.sum_congr rfl hconst, Finset.sum_const,
          Finset.card_erase_of_mem (Finset.mem_univ a), Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul, Nat.cast_sub (by omega : 1 ≤ q), Nat.cast_one]
      have hM2 : ∑ c ∈ Sa, (#((absent c).erase a) : ℝ) * ((#((absent c).erase a) : ℝ) - 1) =
          ((q : ℝ) - 1) * ((q : ℝ) - 2) * ((q : ℝ) - 3) ^ k := by
        have hfact : ∀ T : Finset (Fin q),
            (#T : ℝ) * ((#T : ℝ) - 1) = ∑ b₁ ∈ T, ∑ b₂ ∈ T.erase b₁, (1 : ℝ) := fun T => by
          have h1 : ∀ b₁ ∈ T, ∑ _b₂ ∈ T.erase b₁, (1 : ℝ) = (#T : ℝ) - 1 := fun b₁ hb₁ => by
            rw [Finset.sum_const, Finset.card_erase_of_mem hb₁, nsmul_eq_mul, mul_one,
              Nat.cast_sub (Finset.one_le_card.mpr ⟨b₁, hb₁⟩), Nat.cast_one]
          rw [Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul]
        have hswap : ∑ c ∈ Sa, (#((absent c).erase a) : ℝ) * ((#((absent c).erase a) : ℝ) - 1) =
            ∑ b₁ ∈ Finset.univ.erase a, ∑ b₂ ∈ (Finset.univ.erase a).erase b₁,
              ∑ c : Fin k → Fin q,
                ∏ i : Fin k, (if c i ∈ ({a, b₁, b₂} : Finset (Fin q)) then (0 : ℝ) else 1) := by
          have h1 : ∀ c ∈ Sa,
              (#((absent c).erase a) : ℝ) * ((#((absent c).erase a) : ℝ) - 1) =
              ∑ b₁ ∈ Finset.univ.erase a, ∑ b₂ ∈ (Finset.univ.erase a).erase b₁,
                if b₁ ∈ absent c ∧ b₂ ∈ absent c then (1 : ℝ) else 0 := fun c _ => by
            rw [hfact]
            have h2 : ∑ b₁ ∈ (absent c).erase a, ∑ _b₂ ∈ ((absent c).erase a).erase b₁, (1 : ℝ) =
                ∑ b₁ ∈ Finset.univ.erase a, if b₁ ∈ absent c then
                  ∑ _b₂ ∈ ((absent c).erase a).erase b₁, (1 : ℝ) else 0 := by
              rw [← Finset.sum_filter]
              refine Finset.sum_congr ?_ fun _ _ => rfl
              ext b; simp [and_comm]
            rw [h2]
            refine Finset.sum_congr rfl fun b₁ _ => ?_
            by_cases hb₁ : b₁ ∈ absent c
            · simp only [hb₁, true_and, ↓reduceIte]
              rw [← Finset.sum_filter]
              refine Finset.sum_congr ?_ fun _ _ => rfl
              ext b; simp; tauto
            · simp only [hb₁, false_and, ↓reduceIte, Finset.sum_const_zero]
          rw [Finset.sum_congr rfl h1, Finset.sum_comm]
          refine Finset.sum_congr rfl fun b₁ _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun b₂ _ => ?_
          dsimp only [Sa]; rw [Finset.sum_filter]
          exact Finset.sum_congr rfl fun c _ => by
            rw [← hind_avoid {a, b₁, b₂} c]
            by_cases ha : a ∈ absent c <;> simp [ha, Finset.insert_subset_iff]
        rw [hswap]
        have hconst : ∀ b₁ ∈ Finset.univ.erase a, ∀ b₂ ∈ (Finset.univ.erase a).erase b₁,
            ∑ c : Fin k → Fin q,
              ∏ i : Fin k, (if c i ∈ ({a, b₁, b₂} : Finset (Fin q)) then (0 : ℝ) else 1) =
              ((q : ℝ) - 3) ^ k := fun b₁ hb₁ b₂ hb₂ => by
          have h1 : a ≠ b₁ := (Finset.mem_erase.mp hb₁).1.symm
          have h2 : a ≠ b₂ := (Finset.mem_erase.mp (Finset.mem_erase.mp hb₂).2).1.symm
          have h3 : b₁ ≠ b₂ := (Finset.mem_erase.mp hb₂).1.symm
          have hcard3 : #({a, b₁, b₂} : Finset (Fin q)) = 3 := by
            rw [Finset.card_insert_of_notMem (by simp [h1, h2]), Finset.card_pair h3]
          rw [hsum_avoid {a, b₁, b₂}, hcard3]; norm_num
        have hinner : ∀ b₁ ∈ Finset.univ.erase a,
            ∑ b₂ ∈ (Finset.univ.erase a).erase b₁, ∑ c : Fin k → Fin q,
              ∏ i : Fin k, (if c i ∈ ({a, b₁, b₂} : Finset (Fin q)) then (0 : ℝ) else 1) =
              ((q : ℝ) - 2) * ((q : ℝ) - 3) ^ k := fun b₁ hb₁ => by
          rw [Finset.sum_congr rfl (hconst b₁ hb₁), Finset.sum_const,
            Finset.card_erase_of_mem hb₁, Finset.card_erase_of_mem (Finset.mem_univ a),
            Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
            Nat.cast_sub (by omega : 1 ≤ q - 1), Nat.cast_sub (by omega : 1 ≤ q), Nat.cast_one]
          ring
        rw [Finset.sum_congr rfl hinner, Finset.sum_const,
          Finset.card_erase_of_mem (Finset.mem_univ a), Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul, Nat.cast_sub (by omega : 1 ≤ q), Nat.cast_one]
        ring
      have hsum_le : ∑ c ∈ Sa, ((k : ℝ) * Real.log cq - Real.log (q : ℝ) +
          (Real.log 2 * (#((absent c).erase a) : ℝ) -
            Real.log 2 * ((#((absent c).erase a) : ℝ) * ((#((absent c).erase a) : ℝ) - 1)))) ≤
          ∑ c ∈ Sa, ((k : ℝ) * Real.log cq - Real.log (q : ℝ) + Real.log (#(absent c) : ℝ)) :=
        Finset.sum_le_sum fun c hc => by
          have ha : a ∈ absent c := (Finset.mem_filter.mp hc).2
          have hcard : (#(absent c) : ℝ) = 1 + (#((absent c).erase a) : ℝ) := by
            have := Finset.card_erase_add_one ha
            have hcast : (#((absent c).erase a) : ℝ) + 1 = (#(absent c) : ℝ) := by
              exact_mod_cast this
            linarith
          rw [hcard]; linarith [hlog_ineq #((absent c).erase a)]
      have hlhs_eval : (1 / ((q : ℝ) - 1)) ^ k *
          ∑ c ∈ Sa, ((k : ℝ) * Real.log cq - Real.log (q : ℝ) +
            (Real.log 2 * (#((absent c).erase a) : ℝ) -
              Real.log 2 * ((#((absent c).erase a) : ℝ) * ((#((absent c).erase a) : ℝ) - 1)))) =
          (k : ℝ) * Real.log cq - Real.log (q : ℝ) +
            Real.log 2 * (((q : ℝ) - 1) * (1 - 1 / ((q : ℝ) - 1)) ^ k -
              ((q : ℝ) - 1) * ((q : ℝ) - 2) * (1 - 2 / ((q : ℝ) - 1)) ^ k) := by
        simp_rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
          Finset.sum_const, nsmul_eq_mul, hcard_Sa, hM1, hM2]
        have h1 : (1 / ((q : ℝ) - 1)) ^ k * ((q : ℝ) - 1) ^ k = 1 := by
          rw [← mul_pow, one_div_mul_cancel hqm1.ne', one_pow]
        have h2 : (1 / ((q : ℝ) - 1)) ^ k * ((q : ℝ) - 2) ^ k = (1 - 1 / ((q : ℝ) - 1)) ^ k := by
          rw [← mul_pow]; congr 1; field_simp [hqm1.ne']; ring
        have h3 : (1 / ((q : ℝ) - 1)) ^ k * ((q : ℝ) - 3) ^ k = (1 - 2 / ((q : ℝ) - 1)) ^ k := by
          rw [← mul_pow]; congr 1; field_simp [hqm1.ne']; ring
        linear_combination ((k : ℝ) * Real.log cq - Real.log (q : ℝ)) * h1 +
          Real.log 2 * ((q : ℝ) - 1) * h2 - Real.log 2 * ((q : ℝ) - 1) * ((q : ℝ) - 2) * h3
      rw [← hlhs_eval]
      exact mul_le_mul_of_nonneg_left hsum_le (by positivity)
    have hsum_all := Finset.sum_le_sum fun a (_ : a ∈ Finset.univ) => hper_a a
    have hconst : ∑ _a : Fin q,
        ((k : ℝ) * Real.log cq - Real.log (q : ℝ) +
          Real.log 2 * (((q : ℝ) - 1) * (1 - 1 / ((q : ℝ) - 1)) ^ k -
            ((q : ℝ) - 1) * ((q : ℝ) - 2) * (1 - 2 / ((q : ℝ) - 1)) ^ k)) =
        (q : ℝ) * ((k : ℝ) * Real.log cq - Real.log (q : ℝ) +
          Real.log 2 * (((q : ℝ) - 1) * (1 - 1 / ((q : ℝ) - 1)) ^ k -
            ((q : ℝ) - 1) * ((q : ℝ) - 2) * (1 - 2 / ((q : ℝ) - 1)) ^ k)) := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [hconst] at hsum_all
    have hmul := mul_le_mul_of_nonneg_left hsum_all (by positivity : (0 : ℝ) ≤ 1 / (q : ℝ))
    rwa [← mul_assoc, one_div_mul_cancel hqR.ne', one_mul] at hmul
  unfold betheFunctionalInt
  rw [hE_eval, integral_pi_finProbMeasure k hw_nn hw_sum e]
  dsimp only [cq] at hV_int_ge
  linarith

private lemma dRSB_upper_sharp_main_lim (ε : ℝ) :
    Tendsto (fun q : ℕ =>
      -Real.log 2 + ε / 2 - (Real.log (q : ℝ) + 2 * Real.log 2) / (4 * (q : ℝ)) +
        Real.log 2 * Real.exp (Real.log (1 - 1 / (q : ℝ)) -
          (Real.log (q : ℝ) + ε + 1) / ((q : ℝ) - 1) -
          (2 * (q : ℝ) * Real.log (q : ℝ) + ε + 1) / ((q : ℝ) - 1) ^ 2) -
        Real.log 2 * (Real.exp 2 / (q : ℝ))) atTop (𝓝 (ε / 2)) := by
  have hlogq_div_q : Tendsto (fun q : ℕ => Real.log (q : ℝ) / (q : ℝ)) atTop (𝓝 0) :=
    tendsto_log_div_self.comp tendsto_natCast_atTop_atTop
  have hinv_q : Tendsto (fun q : ℕ => (1 : ℝ) / (q : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have hinv_qm1 : Tendsto (fun q : ℕ => (1 : ℝ) / ((q : ℝ) - 1)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop
      (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have hqq : Tendsto (fun q : ℕ => (q : ℝ) / ((q : ℝ) - 1)) atTop (𝓝 1) := by
    have h2 : Tendsto (fun q : ℕ => 1 + 1 / ((q : ℝ) - 1)) atTop (𝓝 1) := by
      simpa using tendsto_const_nhds.add hinv_qm1
    refine h2.congr' ?_
    filter_upwards [eventually_ge_atTop 2] with q hq
    have hqm1 : (q : ℝ) - 1 ≠ 0 := by have : (2 : ℝ) ≤ q := Nat.cast_le.mpr hq; linarith
    field_simp [hqm1]; ring
  have hlogq_div_qm1 : Tendsto (fun q : ℕ => Real.log (q : ℝ) / ((q : ℝ) - 1)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun q : ℕ => (Real.log (q : ℝ) / (q : ℝ)) *
        ((q : ℝ) / ((q : ℝ) - 1))) atTop (𝓝 0) := by simpa using hlogq_div_q.mul hqq
    refine h1.congr' ?_
    filter_upwards [eventually_ge_atTop 2] with q hq
    have hq0 : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    field_simp [hq0]
  have htermA_err : Tendsto (fun q : ℕ =>
      Real.log (1 - 1 / (q : ℝ)) -
        (Real.log (q : ℝ) + ε + 1) / ((q : ℝ) - 1) -
        (2 * (q : ℝ) * Real.log (q : ℝ) + ε + 1) / ((q : ℝ) - 1) ^ 2) atTop (𝓝 0) := by
    have h1 : Tendsto (fun q : ℕ => Real.log (1 - 1 / (q : ℝ))) atTop (𝓝 0) := by
      have hsub : Tendsto (fun q : ℕ => 1 - 1 / (q : ℝ)) atTop (𝓝 1) := by
        simpa only [sub_zero] using (tendsto_const_nhds (x := (1 : ℝ))).sub hinv_q
      simpa [Function.comp_def, Real.log_one] using
        (Real.continuousAt_log one_ne_zero).tendsto.comp hsub
    have h2 : Tendsto (fun q : ℕ => (Real.log (q : ℝ) + ε + 1) / ((q : ℝ) - 1)) atTop (𝓝 0) := by
      have h0 : Tendsto (fun q : ℕ =>
          Real.log (q : ℝ) / ((q : ℝ) - 1) + (ε + 1) * (1 / ((q : ℝ) - 1))) atTop (𝓝 0) := by
        simpa using hlogq_div_qm1.add (hinv_qm1.const_mul (ε + 1))
      refine h0.congr' ?_
      filter_upwards [eventually_ge_atTop 2] with q hq
      have hqm1 : (q : ℝ) - 1 ≠ 0 := by have : (2 : ℝ) ≤ q := Nat.cast_le.mpr hq; linarith
      field_simp [hqm1]; ring
    have h3 : Tendsto (fun q : ℕ =>
        (2 * (q : ℝ) * Real.log (q : ℝ) + ε + 1) / ((q : ℝ) - 1) ^ 2) atTop (𝓝 0) := by
      have h0 : Tendsto (fun q : ℕ =>
          2 * (((q : ℝ) / ((q : ℝ) - 1)) * (Real.log (q : ℝ) / ((q : ℝ) - 1))) +
            (ε + 1) * ((1 / ((q : ℝ) - 1)) * (1 / ((q : ℝ) - 1)))) atTop (𝓝 0) := by
        simpa using ((hqq.mul hlogq_div_qm1).const_mul 2).add
          ((hinv_qm1.mul hinv_qm1).const_mul (ε + 1))
      refine h0.congr' ?_
      filter_upwards [eventually_ge_atTop 2] with q hq
      have hqm1 : (q : ℝ) - 1 ≠ 0 := by have : (2 : ℝ) ≤ q := Nat.cast_le.mpr hq; linarith
      field_simp [hqm1]; ring
    simpa using (h1.sub h2).sub h3
  have h1 : Tendsto (fun q : ℕ => (Real.log (q : ℝ) + 2 * Real.log 2) / (4 * (q : ℝ)))
      atTop (𝓝 0) := by
    have h0 : Tendsto (fun q : ℕ =>
        (Real.log (q : ℝ) / (q : ℝ) + (2 * Real.log 2) * (1 / (q : ℝ))) / 4) atTop (𝓝 0) := by
      simpa using (hlogq_div_q.add (hinv_q.const_mul (2 * Real.log 2))).div_const 4
    refine h0.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with q hq
    have hq0 : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    field_simp [hq0]
  have h2 : Tendsto (fun q : ℕ => Real.log 2 * Real.exp (Real.log (1 - 1 / (q : ℝ)) -
      (Real.log (q : ℝ) + ε + 1) / ((q : ℝ) - 1) -
      (2 * (q : ℝ) * Real.log (q : ℝ) + ε + 1) / ((q : ℝ) - 1) ^ 2))
      atTop (𝓝 (Real.log 2)) := by
    simpa [Function.comp_def, Real.exp_zero] using
      ((Real.continuous_exp.tendsto 0).comp htermA_err).const_mul (Real.log 2)
  have h3 : Tendsto (fun q : ℕ => Real.log 2 * (Real.exp 2 / (q : ℝ))) atTop (𝓝 0) := by
    have h0 : Tendsto (fun q : ℕ => (Real.log 2 * Real.exp 2) * (1 / (q : ℝ))) atTop (𝓝 0) := by
      simpa using hinv_q.const_mul (Real.log 2 * Real.exp 2)
    exact h0.congr fun q => by ring
  have htot := (((tendsto_const_nhds (x := -Real.log 2 + ε / 2)).sub h1).add h2).sub h3
  convert htot using 2; ring

private lemma dRSB_upper_sharp_AB {q k : ℕ} {ε : ℝ} (hε : 0 < ε) (hq5 : 5 ≤ q)
    (hlog_ge2 : 2 * Real.log 2 + 2 ≤ Real.log (q : ℝ))
    (hk_lo : (2 * (q : ℝ) - 1) * Real.log (q : ℝ) - 2 * Real.log 2 + ε - 1 ≤ (k : ℝ))
    (hk_hi : (k : ℝ) ≤ (2 * (q : ℝ) - 1) * Real.log (q : ℝ) - 2 * Real.log 2 + ε + 1) :
    Real.exp (Real.log (1 - 1 / (q : ℝ)) -
        (Real.log (q : ℝ) + ε + 1) / ((q : ℝ) - 1) -
        (2 * (q : ℝ) * Real.log (q : ℝ) + ε + 1) / ((q : ℝ) - 1) ^ 2) -
      Real.exp 2 / (q : ℝ) ≤
    (q : ℝ) * (((q : ℝ) - 1) * (1 - 1 / ((q : ℝ) - 1)) ^ k -
      ((q : ℝ) - 1) * ((q : ℝ) - 2) * (1 - 2 / ((q : ℝ) - 1)) ^ k) := by
  have hq5R : (5 : ℝ) ≤ (q : ℝ) := Nat.cast_le.mpr hq5
  have hqR : (0 : ℝ) < (q : ℝ) := by linarith
  have hqm1 : (0 : ℝ) < (q : ℝ) - 1 := by linarith
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hA_ge : Real.exp (Real.log (1 - 1 / (q : ℝ)) -
      (Real.log (q : ℝ) + ε + 1) / ((q : ℝ) - 1) -
      (2 * (q : ℝ) * Real.log (q : ℝ) + ε + 1) / ((q : ℝ) - 1) ^ 2) ≤
      (q : ℝ) * ((q : ℝ) - 1) * (1 - 1 / ((q : ℝ) - 1)) ^ k := by
    have h1m_pos : 0 < 1 - 1 / ((q : ℝ) - 1) := by rw [sub_pos, div_lt_one hqm1]; linarith
    have hprod_pos : 0 < (q : ℝ) * ((q : ℝ) - 1) * (1 - 1 / ((q : ℝ) - 1)) ^ k := by positivity
    rw [← Real.exp_log hprod_pos]
    refine Real.exp_le_exp.mpr ?_
    rw [Real.log_mul (mul_pos hqR hqm1).ne' (pow_pos h1m_pos k).ne',
      Real.log_mul hqR.ne' hqm1.ne', Real.log_pow]
    have h1mq_pos : 0 < 1 - 1 / (q : ℝ) := by rw [sub_pos, div_lt_one hqR]; linarith
    have hlog_qm1 : Real.log ((q : ℝ) - 1) = Real.log (q : ℝ) + Real.log (1 - 1 / (q : ℝ)) := by
      rw [show (q : ℝ) - 1 = (q : ℝ) * (1 - 1 / (q : ℝ)) by field_simp [hqR.ne'],
        Real.log_mul hqR.ne' h1mq_pos.ne']
    have hlog_step := log_one_sub_ge_neg_sub_sq (x := 1 / ((q : ℝ) - 1)) (by positivity)
      (by rw [div_le_div_iff₀ hqm1 two_pos]; linarith)
    have hk_mul := mul_le_mul_of_nonneg_left hlog_step (Nat.cast_nonneg k)
    rw [mul_sub, mul_neg] at hk_mul
    have hk_le1 : (k : ℝ) ≤ (2 * (q : ℝ) - 1) * Real.log (q : ℝ) + ε + 1 := by linarith
    have hk_le2 : (k : ℝ) ≤ 2 * (q : ℝ) * Real.log (q : ℝ) + ε + 1 := by linarith
    have hdiv1 : -((k : ℝ) * (1 / ((q : ℝ) - 1))) ≥
        -2 * Real.log (q : ℝ) - (Real.log (q : ℝ) + ε + 1) / ((q : ℝ) - 1) := by
      have h1 := div_le_div_of_nonneg_right hk_le1 hqm1.le
      have h2 : ((2 * (q : ℝ) - 1) * Real.log (q : ℝ) + ε + 1) / ((q : ℝ) - 1) =
          2 * Real.log (q : ℝ) + (Real.log (q : ℝ) + ε + 1) / ((q : ℝ) - 1) := by
        field_simp [hqm1.ne']; ring
      rw [mul_one_div]; linarith
    have hdiv2 : -((k : ℝ) * (1 / ((q : ℝ) - 1)) ^ 2) ≥
        -((2 * (q : ℝ) * Real.log (q : ℝ) + ε + 1) / ((q : ℝ) - 1) ^ 2) := by
      have h1 := div_le_div_of_nonneg_right hk_le2 (sq_nonneg ((q : ℝ) - 1))
      rw [div_pow, one_pow, mul_one_div]; linarith
    rw [hlog_qm1]; linarith
  have hB_le : (q : ℝ) * ((q : ℝ) - 1) * ((q : ℝ) - 2) * (1 - 2 / ((q : ℝ) - 1)) ^ k ≤
      Real.exp 2 / (q : ℝ) := by
    have h1m_nn : 0 ≤ 1 - 2 / ((q : ℝ) - 1) := by rw [sub_nonneg, div_le_one hqm1]; linarith
    have hexp_base : 1 - 2 / ((q : ℝ) - 1) ≤ Real.exp (-(2 / ((q : ℝ) - 1))) := by
      linarith [Real.add_one_le_exp (-(2 / ((q : ℝ) - 1)))]
    have hpow : (1 - 2 / ((q : ℝ) - 1)) ^ k ≤ Real.exp (-(2 * (k : ℝ) / ((q : ℝ) - 1))) := by
      calc (1 - 2 / ((q : ℝ) - 1)) ^ k
          ≤ (Real.exp (-(2 / ((q : ℝ) - 1)))) ^ k := pow_le_pow_left₀ h1m_nn hexp_base k
        _ = Real.exp (-(2 * (k : ℝ) / ((q : ℝ) - 1))) := by
            rw [← Real.exp_nat_mul]; congr 1; ring
    have hexp_arg : -(2 * (k : ℝ) / ((q : ℝ) - 1)) ≤ -4 * Real.log (q : ℝ) + 2 := by
      have h1 : 2 * ((q : ℝ) - 1) * Real.log (q : ℝ) - ((q : ℝ) - 1) ≤ (k : ℝ) := by nlinarith
      have h2 := div_le_div_of_nonneg_right h1 hqm1.le
      have h3 : (2 * ((q : ℝ) - 1) * Real.log (q : ℝ) - ((q : ℝ) - 1)) / ((q : ℝ) - 1) =
          2 * Real.log (q : ℝ) - 1 := by field_simp [hqm1.ne']
      rw [mul_div_assoc]; linarith
    have hq3_le : (q : ℝ) * ((q : ℝ) - 1) * ((q : ℝ) - 2) ≤ (q : ℝ) ^ 3 := by nlinarith
    calc (q : ℝ) * ((q : ℝ) - 1) * ((q : ℝ) - 2) * (1 - 2 / ((q : ℝ) - 1)) ^ k
        ≤ (q : ℝ) ^ 3 * Real.exp (-4 * Real.log (q : ℝ) + 2) :=
          mul_le_mul hq3_le (hpow.trans (Real.exp_le_exp.mpr hexp_arg))
            (pow_nonneg h1m_nn k) (pow_nonneg hqR.le 3)
      _ = Real.exp 2 / (q : ℝ) := by
          rw [Real.exp_add, show -4 * Real.log (q : ℝ) = -((4 : ℕ) * Real.log (q : ℝ)) by
              push_cast; ring,
            Real.exp_neg, Real.exp_nat_mul, Real.exp_log hqR]
          field_simp [hqR.ne']
  linarith

/-- **Sharp proper `q`-coloring asymptotic upper bound (Section 4.5, Eq. 3)**: unconditionally,
for every `ε > 0` and all sufficiently large `q`,
`d_RSB(q) ≤ (2 q - 1) log q - 2 log 2 + ε`. -/
theorem dRSB_upper_asymptotic_sharp :
    ∀ ε > 0, ∀ᶠ q : ℕ in atTop,
      dRSB q ≤ (((2 * (q : ℝ) - 1) * Real.log (q : ℝ) - 2 * Real.log 2 + ε : ℝ) : EReal) := by
  intro ε hε
  let r : ℕ → ℝ := fun q => (2 * (q : ℝ) - 1) * Real.log (q : ℝ) - 2 * Real.log 2 + ε
  have hlogq : Tendsto (fun q : ℕ => Real.log (q : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop 5,
    hlogq.eventually_ge_atTop (max 3 (2 * Real.log 2 + 2)),
    (dRSB_upper_sharp_main_lim ε).eventually (lt_mem_nhds (half_pos hε))] with
    q hq5 hlog_ge hmain_pos
  have hq3 : 3 ≤ q := by omega
  have hq5R : (5 : ℝ) ≤ (q : ℝ) := Nat.cast_le.mpr hq5
  have hqR : (0 : ℝ) < (q : ℝ) := by linarith
  have hlog_ge3 : 3 ≤ Real.log (q : ℝ) := (le_max_left _ _).trans hlog_ge
  have hlog_ge2 : 2 * Real.log 2 + 2 ≤ Real.log (q : ℝ) := (le_max_right _ _).trans hlog_ge
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hr_ge3 : 3 ≤ r q := by dsimp only [r]; nlinarith
  obtain ⟨ν, hν, hsharp⟩ := coloring_hard_witness_sharp_lower 3 hq3
  have hlog_cq : 1 / (q : ℝ) + 1 / (2 * (q : ℝ) ^ 2) ≤ Real.log ((q : ℝ) / ((q : ℝ) - 1)) := by
    have h1 := neg_log_one_sub_ge_add_half_sq (x := 1 / (q : ℝ)) (by positivity)
      (by rw [div_lt_one hqR]; linarith)
    have h2 : -Real.log (1 - 1 / (q : ℝ)) = Real.log ((q : ℝ) / ((q : ℝ) - 1)) := by
      rw [show 1 - 1 / (q : ℝ) = ((q : ℝ) - 1) / (q : ℝ) by field_simp [hqR.ne'],
        ← Real.log_inv, inv_div]
    rw [h2] at h1
    linarith [show (1 / (q : ℝ)) ^ 2 / 2 = 1 / (2 * (q : ℝ) ^ 2) by ring]
  have hlin_bound : -Real.log 2 + ε / 2 - (Real.log (q : ℝ) + 2 * Real.log 2) / (4 * (q : ℝ)) ≤
      (q : ℝ) * ((r q / 2) * Real.log ((q : ℝ) / ((q : ℝ) - 1)) - Real.log (q : ℝ)) := by
    have hmul := mul_le_mul_of_nonneg_left hlog_cq (by linarith : (0 : ℝ) ≤ r q / 2)
    have hqmul := mul_le_mul_of_nonneg_left (sub_le_sub_right hmul (Real.log (q : ℝ))) hqR.le
    have hId : (q : ℝ) * ((r q / 2) * (1 / (q : ℝ) + 1 / (2 * (q : ℝ) ^ 2)) - Real.log (q : ℝ)) =
        -Real.log 2 + ε / 2 - (Real.log (q : ℝ) + 2 * Real.log 2) / (4 * (q : ℝ)) +
          ε / (4 * (q : ℝ)) := by
      dsimp only [r]; field_simp [hqR.ne']; ring
    have hεq : 0 ≤ ε / (4 * (q : ℝ)) := by positivity
    linarith
  let E : ℝ := Real.exp (Real.log (1 - 1 / (q : ℝ)) -
      (Real.log (q : ℝ) + ε + 1) / ((q : ℝ) - 1) -
      (2 * (q : ℝ) * Real.log (q : ℝ) + ε + 1) / ((q : ℝ) - 1) ^ 2) - Real.exp 2 / (q : ℝ)
  have hstep : ∀ k : ℕ, r q - 1 ≤ (k : ℝ) → (k : ℝ) ≤ r q + 1 →
      (q : ℝ) * (((k : ℝ) / 2) * Real.log ((q : ℝ) / ((q : ℝ) - 1)) - Real.log (q : ℝ)) +
        Real.log 2 * E ≤
      (q : ℝ) * betheFunctionalInt (pottsKernel 3 q) k 0 ν := fun k hk_lo hk_hi => by
    have h1 := mul_le_mul_of_nonneg_left (hsharp k) hqR.le
    have h2 := mul_le_mul_of_nonneg_left (dRSB_upper_sharp_AB hε hq5 hlog_ge2 hk_lo hk_hi)
      hlog2_pos.le
    linarith
  let k0 : ℕ := Nat.floor (r q)
  have hk0_le : (k0 : ℝ) ≤ r q := Nat.floor_le (by linarith)
  have hk0_gt : r q - 1 < (k0 : ℝ) := by linarith [Nat.lt_floor_add_one (r q)]
  let w0 : ℝ := 1 - r q + (k0 : ℝ)
  let w1 : ℝ := r q - (k0 : ℝ)
  have hw0_nn : 0 ≤ w0 := by dsimp only [w0]; linarith
  have hw1_nn : 0 ≤ w1 := by dsimp only [w1]; linarith
  have hB_pos : 0 < betheFunctional (pottsKernel 3 q) (r q) 0 ν := by
    have h0 := mul_le_mul_of_nonneg_left (hstep k0 hk0_gt.le (by linarith)) hw0_nn
    have h1 := mul_le_mul_of_nonneg_left
      (hstep (k0 + 1) (by push_cast; linarith) (by push_cast; linarith)) hw1_nn
    have hsum := add_le_add h0 h1
    have hL : w0 * ((q : ℝ) * (((k0 : ℝ) / 2) * Real.log ((q : ℝ) / ((q : ℝ) - 1)) -
            Real.log (q : ℝ)) + Real.log 2 * E) +
        w1 * ((q : ℝ) * ((((k0 + 1 : ℕ) : ℝ) / 2) * Real.log ((q : ℝ) / ((q : ℝ) - 1)) -
            Real.log (q : ℝ)) + Real.log 2 * E) =
        (q : ℝ) * ((r q / 2) * Real.log ((q : ℝ) / ((q : ℝ) - 1)) - Real.log (q : ℝ)) +
          Real.log 2 * E := by dsimp only [w0, w1]; push_cast; ring
    have hR : w0 * ((q : ℝ) * betheFunctionalInt (pottsKernel 3 q) k0 0 ν) +
        w1 * ((q : ℝ) * betheFunctionalInt (pottsKernel 3 q) (k0 + 1) 0 ν) =
        (q : ℝ) * betheFunctional (pottsKernel 3 q) (r q) 0 ν := by
      dsimp only [betheFunctional, k0, w0, w1]; ring
    rw [hL, hR] at hsum
    have hqB : 0 < (q : ℝ) * betheFunctional (pottsKernel 3 q) (r q) 0 ν := by
      dsimp only [E] at hsum; linarith
    exact pos_of_mul_pos_right hqB hqR.le
  have hν' : ν ∈ CavityMessageDist (fun a => ((pottsKernel 3 q).π (0 : ℂ) a).re) := by
    simpa using hν
  exact sInf_le ⟨r q, ⟨hr_ge3, ν, hν', hB_pos⟩, rfl⟩

/-- **Proper `q`-coloring RSB threshold asymptotic in `ℝ` (Eq. 3)**:
`(d_RSB(q)).toReal = (2 q - 1) log q - 2 log 2 + o_q(1)`. -/
theorem dRSB_toReal_asymptotic (hCKPZ : CojaOghlanKrzakalaPerkinsZdeborova2018Hyp) :
    Tendsto (fun q : ℕ =>
      (dRSB q).toReal - ((2 * (q : ℝ) - 1) * Real.log (q : ℝ) - 2 * Real.log 2))
      atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hev := (eventually_ge_atTop 3).and
    ((dRSB_lower_asymptotic hCKPZ (ε / 2) (half_pos hε)).and
      (dRSB_upper_asymptotic_sharp (ε / 2) (half_pos hε)))
  rcases Filter.eventually_atTop.mp hev with ⟨Q, hQ⟩
  refine ⟨Q, fun q hq => ?_⟩
  obtain ⟨hq3, hlo, hhi⟩ := hQ q hq
  have htop : dRSB q ≠ ⊤ := (dRSB_lt_top hq3).ne
  have hbot : dRSB q ≠ ⊥ := (lt_of_lt_of_le (EReal.bot_lt_coe 3) (three_le_dRSB q)).ne'
  have hcoe : (((dRSB q).toReal : ℝ) : EReal) = dRSB q := EReal.coe_toReal htop hbot
  rw [← hcoe, EReal.coe_le_coe_iff] at hlo hhi
  rw [Real.dist_eq, sub_zero, abs_lt]
  exact ⟨by linarith, by linarith⟩

/-- **Proper `q`-coloring RSB threshold asymptotic in `EReal` (Eq. 3)**:
`d_RSB(q) - ((2 q - 1) log q - 2 log 2) → 0` as `q → ∞`. -/
theorem dRSB_asymptotic (hCKPZ : CojaOghlanKrzakalaPerkinsZdeborova2018Hyp) :
    Tendsto (fun q : ℕ =>
      dRSB q - (((2 * (q : ℝ) - 1) * Real.log (q : ℝ) - 2 * Real.log 2 : ℝ) : EReal))
      atTop (𝓝 0) := by
  have h1 : Tendsto (fun q : ℕ =>
      (((dRSB q).toReal - ((2 * (q : ℝ) - 1) * Real.log (q : ℝ) - 2 * Real.log 2) : ℝ) : EReal))
      atTop (𝓝 ((0 : ℝ) : EReal)) := EReal.tendsto_coe.mpr (dRSB_toReal_asymptotic hCKPZ)
  refine h1.congr' ?_
  filter_upwards [eventually_ge_atTop 3] with q hq3
  have htop : dRSB q ≠ ⊤ := (dRSB_lt_top hq3).ne
  have hbot : dRSB q ≠ ⊥ := (lt_of_lt_of_le (EReal.bot_lt_coe 3) (three_le_dRSB q)).ne'
  rw [EReal.coe_sub, EReal.coe_toReal htop hbot]

end ColoringAsymptotics

/-! ### 4. Antiferromagnetic Ising RSB Threshold (Section 1.1, Eq. 5) -/

section IsingThreshold

/-- **External literature hypothesis (Section 1.1, Eq. (5), citing Coja-Oghlan–Loick–Mezei–Sorkin,
SIAM J. Discrete Math. 2022)**: for every `d ≥ 3` and every `β` strictly above the Kesten–Stigum
threshold `(√(d - 1) - 1) / (√(d - 1) + 1)` and below `1`, the antiferromagnetic Ising model
(`q = 2`) satisfies variational replica symmetry. -/
@[expose] def CojaOghlanLoickMezeiSorkin2022IsingHyp : Prop :=
  ∀ d : ℕ, 3 ≤ d → ∀ β : ℝ,
    (Real.sqrt ((d : ℝ) - 1) - 1) / (Real.sqrt ((d : ℝ) - 1) + 1) < β → β < 1 →
      IsVariationalRS (pottsKernel d 2) (d : ℝ) β

/-- Thermodynamic replica symmetry of the antiferromagnetic Ising model above the Kesten–Stigum
threshold implies `CojaOghlanLoickMezeiSorkin2022IsingHyp` via
`thermodynamic_implies_variational_potts`. -/
theorem cojaOghlanLoickMezeiSorkin2022IsingHyp_of_thermoRS
    (hCKPZ : CojaOghlanBipartitePottsHyp)
    (hTRS : ∀ d : ℕ, 3 ≤ d → ∀ β : ℝ,
      (Real.sqrt ((d : ℝ) - 1) - 1) / (Real.sqrt ((d : ℝ) - 1) + 1) < β → β < 1 →
        IsThermoRS (pottsKernel d 2) d β) :
    CojaOghlanLoickMezeiSorkin2022IsingHyp := fun d hd β hβ_lo hβ1 => by
  have hd3 : (3 : ℝ) ≤ (d : ℝ) := Nat.cast_le.mpr hd
  have hs1 : 1 < Real.sqrt ((d : ℝ) - 1) := by
    conv_lhs => rw [← Real.sqrt_one]
    exact Real.sqrt_lt_sqrt zero_le_one (by linarith)
  have hβ0 : 0 < β := lt_of_le_of_lt (div_nonneg (by linarith) (by linarith)) hβ_lo
  exact thermodynamic_implies_variational_potts hCKPZ hd (le_refl 2) hβ0 hβ1.le
    (hTRS d hd β hβ_lo hβ1)

/-- **Antiferromagnetic Ising RSB threshold (Eq. 5)**: for every `d ≥ 3`, under
`CojaOghlanLoickMezeiSorkin2022IsingHyp`, `β_RSB(d, 2) = (√(d - 1) - 1) / (√(d - 1) + 1)`. -/
theorem ising_betaRSB_eq {d : ℕ} (hd : 3 ≤ d)
    (hIsing : CojaOghlanLoickMezeiSorkin2022IsingHyp) :
    betaRSB d 2 = (Real.sqrt ((d : ℝ) - 1) - 1) / (Real.sqrt ((d : ℝ) - 1) + 1) := by
  refine le_antisymm ?_ (ising_betaRSB_ge_ks hd)
  by_contra hgt; push Not at hgt
  let βKS : ℝ := (Real.sqrt ((d : ℝ) - 1) - 1) / (Real.sqrt ((d : ℝ) - 1) + 1)
  let β : ℝ := (βKS + betaRSB d 2) / 2
  have hd3 : (3 : ℝ) ≤ (d : ℝ) := Nat.cast_le.mpr hd
  have hs1 : 1 < Real.sqrt ((d : ℝ) - 1) := by
    conv_lhs => rw [← Real.sqrt_one]
    exact Real.sqrt_lt_sqrt zero_le_one (by linarith)
  have hβKS_pos : 0 < βKS := div_pos (by linarith) (by linarith)
  have hβ_gt : βKS < β := by dsimp only [β]; linarith
  have hβ_lt : β < betaRSB d 2 := by dsimp only [β]; linarith
  have hβ_lt1 : β < 1 := hβ_lt.trans (betaRSB_lt_one hd (le_refl 2))
  have hRS := hIsing d hd β hβ_gt hβ_lt1
  rcases potts_mem_witnessSet_of_lt_betaRSB hd (le_refl 2) (hβKS_pos.trans hβ_gt) hβ_lt with
    ⟨_, _, ν, hν, hpos⟩
  have hle := hRS ν hν; rw [betheFunctional_natCast] at hle; linarith

end IsingThreshold

end Papers.arxiv_2610_40510
