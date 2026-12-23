module

/-
Source paper: Zejia Chen, Chunyang Wang, and Xinyuan Zhang,
"Zero-freeness for Random Regular Graphs up to the Replica Symmetry Breaking Threshold",
arXiv:2610.40510v2 (2026), Section 3 (Definition 3.1), Section 5.1–5.2 (Lemma 5.5(3)–(4)), and
Appendix D.3.
-/

public import Mathlib.LinearAlgebra.Matrix.Trace
public import PaperLib.Probability.Combinatorics.BollobasWormaldShortCycles
public import Papers.arxiv_2610_40510.HolomorphicRSSC
public import Papers.arxiv_2610_40510.JansonSSC
public import Papers.arxiv_2610_40510.SpinModels

import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import TauCeti.Probability.Distributions.Uniform.Finite

/-!
# Short-Cycle Counts, Poisson Limit `(B1)`, Trace Factors `δ_ℓ(z)`, `(B3)`, and Nonvanishing

Formalization of Definition 3.1, the trace identity Eq. 20, and parts (3)–(4) of Lemma 5.5
(Appendix D.3) of Zejia Chen, Chunyang Wang, and Xinyuan Zhang,
*Zero-freeness for Random Regular Graphs up to the Replica Symmetry Breaking Threshold*
(arXiv:2610.40510v2).

## Main declarations

* `shortCycleCount`, `shortCycleCount_one_two_eq_zero_iff_isSimplePairing`,
  `cyclePoissonMean`, `cm_shortCycles_tendsto_poisson`, `cm_shortCycles_tendsto_poisson_comp`:
  short-cycle counts `X_{ℓ,n}` on `RegPairing d n`, asymptotic Poisson means
  `λ_ℓ = (d - 1)^ℓ / (2 ℓ)`, exact simplicity equivalence `{X_{1,n} = 0 ∧ X_{2,n} = 0} ↔
  IsSimplePairing`, and joint Poisson convergence `(B1)` bridged from
  `BollobasWormaldShortCycles`.
* `BetheKernel.KMat`, `BetheKernel.JMat`, `BetheKernel.RMat`, `cycleFactorDelta`,
  `cycleFactorDelta_eq_trace_RMat`, `differentiableOn_cycleFactorDelta`,
  `cycleFactorDelta_hardcore`, `cycleFactorDelta_potts`:
  short-cycle factors `δ_ℓ(z) = tr(K_z^ℓ) - 1 = tr(R_z^ℓ)` and closed-form specializations for
  the hardcore and antiferromagnetic Potts models.
* `symmCenteredKernel`, `quadForm_M_le_one_of_nonpos_eigenvalues`: symmetrized centered
  transition kernel at a real parameter `t` and quadratic-form bound `ρᵀ M(t) ρ ≤ 1` when all
  nonconstant eigenvalues of `K_t` are nonpositive.
* `cycleFactor_summable_B3`, `one_add_cycleFactor_ne_zero`,
  `hardcore_cycleFactor_B3_and_ne_zero`, `potts_cycleFactor_B3_and_ne_zero`:
  RSSC condition `(B3)` (`∑_ℓ λ_ℓ ‖δ_ℓ‖_K^2 < ∞`) and nonvanishing `1 + δ_ℓ(z) ≠ 0` (`ℓ ≥ 3`)
  on a complex disk around `t` under `StrictKS`.
-/

public section

open Complex Filter Matrix MeasureTheory Metric ProbabilityTheory Set Topology
open PaperLib.Probability.Combinatorics.BollobasWormaldShortCycles
open scoped BigOperators ENNReal Finset Matrix Nat

namespace Papers.arxiv_2610_40510

/-! ### 1. Configuration Model Bridge and Short-Cycle Counts (`(B1)`) -/

section ShortCyclesBridge

/-- Convert a valid `d`-regular pairing on `RegHalfEdge d n` to a `Configuration d n`. -/
@[expose] def regPairingToConfig {d n : ℕ} (g : RegPairing d n) (hg : SimpleGraph.IsPairing g) :
    Configuration d n where
  toFun p := ((g ⟨p.1, p.2⟩).1, (g ⟨p.1, p.2⟩).2)
  involution p := by
    change ((g (g ⟨p.1, p.2⟩)).1, (g (g ⟨p.1, p.2⟩)).2) = p
    rw [hg.apply_apply ⟨p.1, p.2⟩]
  no_fixed p h := by
    apply hg.apply_ne ⟨p.1, p.2⟩
    exact Sigma.ext (congrArg Prod.fst h) (heq_of_eq (congrArg Prod.snd h))

/-- Convert a `Configuration d n` to a `RegPairing d n`. -/
@[expose] def configToRegPairing {d n : ℕ} (M : Configuration d n) : RegPairing d n where
  toFun x := ⟨(M (x.1, x.2)).1, (M (x.1, x.2)).2⟩
  invFun x := ⟨(M (x.1, x.2)).1, (M (x.1, x.2)).2⟩
  left_inv x := by
    have h := M.involution (x.1, x.2)
    exact Sigma.ext (congrArg Prod.fst h) (heq_of_eq (congrArg Prod.snd h))
  right_inv x := by
    have h := M.involution (x.1, x.2)
    exact Sigma.ext (congrArg Prod.fst h) (heq_of_eq (congrArg Prod.snd h))

theorem isPairing_configToRegPairing {d n : ℕ} (M : Configuration d n) :
    SimpleGraph.IsPairing (configToRegPairing M) :=
  ⟨fun x ↦ by
      have h := M.involution (x.1, x.2)
      exact Sigma.ext (congrArg Prod.fst h) (heq_of_eq (congrArg Prod.snd h)),
    fun x h ↦ M.no_fixed (x.1, x.2)
      (Prod.ext (congrArg Sigma.fst h) (eq_of_heq (Sigma.mk.inj h).2))⟩

/-- Equivalence between valid `d`-regular pairings and `Configuration d n`. -/
@[expose] def pairingSubtypeEquivConfig (d n : ℕ) :
    {g : RegPairing d n // SimpleGraph.IsPairing g} ≃ Configuration d n where
  toFun g := regPairingToConfig g.1 g.2
  invFun M := ⟨configToRegPairing M, isPairing_configToRegPairing M⟩
  left_inv _ := Subtype.ext <| Equiv.ext fun ⟨_, _⟩ ↦ rfl
  right_inv _ := PerfectMatching.ext fun ⟨_, _⟩ ↦ rfl

/-- The `ℓ`-cycle count `X_{ℓ,n}(g)` on `RegPairing d n` (Definition 3.1). For valid pairings and
`ℓ ≥ 1`, this agrees with `BollobasWormaldShortCycles.cycleCount`; on non-pairings we set it to `1`
for `ℓ ≥ 1` so that `{X_{1,n} = 0 ∧ X_{2,n} = 0}` coincides identically with
`SimpleGraph.IsSimplePairing`. -/
@[expose] def shortCycleCount (d n ℓ : ℕ) (g : RegPairing d n) : ℕ :=
  if hℓ : 0 < ℓ then
    if hg : SimpleGraph.IsPairing g then
      cycleCount d n ℓ hℓ (regPairingToConfig g hg)
    else 1
  else 0

theorem shortCycleCount_eq_cycleCount {d n ℓ : ℕ} (hℓ : 0 < ℓ) {g : RegPairing d n}
    (hg : SimpleGraph.IsPairing g) :
    shortCycleCount d n ℓ g = cycleCount d n ℓ hℓ (regPairingToConfig g hg) := by
  simp only [shortCycleCount, hℓ, hg, ↓reduceDIte]

theorem shortCycleCount_configToRegPairing {d n ℓ : ℕ} (hℓ : 0 < ℓ) (M : Configuration d n) :
    shortCycleCount d n ℓ (configToRegPairing M) = cycleCount d n ℓ hℓ M := by
  rw [shortCycleCount_eq_cycleCount hℓ (isPairing_configToRegPairing M)]
  congr 1

/-- `shortCycleCount d n ℓ` is measurable with respect to the discrete `σ`-algebra on
`RegPairing d n`. -/
theorem measurable_shortCycleCount (d n ℓ : ℕ) :
    @Measurable (RegPairing d n) ℕ (instMeasurableSpaceRegPairing d n) _
      (shortCycleCount d n ℓ) := by
  let _ := instMeasurableSpaceRegPairing d n
  let _ := instDiscreteMeasurableSpaceRegPairing d n
  exact measurable_of_countable _

/-- Exact simplicity characterization: `X_{1,n}(g) = 0 ∧ X_{2,n}(g) = 0 ↔ IsSimplePairing g`. -/
theorem shortCycleCount_one_two_eq_zero_iff_isSimplePairing {d n : ℕ} (g : RegPairing d n) :
    shortCycleCount d n 1 g = 0 ∧ shortCycleCount d n 2 g = 0 ↔
      SimpleGraph.IsSimplePairing g := by
  by_cases hg : SimpleGraph.IsPairing g
  · rw [shortCycleCount_eq_cycleCount (by omega) hg, shortCycleCount_eq_cycleCount (by omega) hg,
      ← isSimple_iff_cycleCount_zero (regPairingToConfig g hg), SimpleGraph.isSimplePairing_iff]
    simp only [hg, true_and, isSimple, regPairingToConfig]
    constructor
    · rintro ⟨hloop, hpar⟩
      refine ⟨fun ⟨v, i⟩ ↦ hloop v i, fun ⟨u, i₁⟩ ⟨v, i₂⟩ huv hfst ↦ ?_⟩
      dsimp only at huv; subst huv
      exact Sigma.ext rfl (heq_of_eq (hpar u i₁ i₂ hfst))
    · rintro ⟨hloop, hpar⟩
      refine ⟨fun v i ↦ hloop ⟨v, i⟩, fun u i₁ i₂ hfst ↦ ?_⟩
      have h := hpar ⟨u, i₁⟩ ⟨u, i₂⟩ rfl hfst
      exact eq_of_heq (Sigma.mk.inj h).2
  · simp only [shortCycleCount, Nat.zero_lt_one, hg, ↓reduceDIte, one_ne_zero, false_and,
      SimpleGraph.isSimplePairing_iff]

/-- Probability bridge between `cmMeasure d n` and `BollobasWormaldShortCycles.configProb`. -/
theorem cmMeasure_real_eq_configProb {d n : ℕ} (P : Configuration d n → Prop) [DecidablePred P] :
    (cmMeasure d n).real
        {g : RegPairing d n | ∃ hg : SimpleGraph.IsPairing g, P (regPairingToConfig g hg)} =
      configProb d n P := by
  classical
  let _ := instMeasurableSpaceRegPairing d n
  let _ := instDiscreteMeasurableSpaceRegPairing d n
  let P_all : Finset (RegPairing d n) := SimpleGraph.pairingFinset (RegHalfEdge d n)
  let S : Finset (RegPairing d n) := Finset.univ.filter
    fun g : RegPairing d n ↦ ∃ hg : SimpleGraph.IsPairing g, P (regPairingToConfig g hg)
  have hS_set : ({g : RegPairing d n |
      ∃ hg : SimpleGraph.IsPairing g, P (regPairingToConfig g hg)} : Set _) = (S : Set _) := by
    ext g; simp [S]
  rw [cmMeasure, SimpleGraph.configPairingMeasure_def, measureReal_def, hS_set,
    ProbabilityTheory.uniformOn_apply_finset, ENNReal.toReal_div, ENNReal.toReal_natCast,
    ENNReal.toReal_natCast, configProb, finiteProb]
  have hcard_all : #P_all = Fintype.card (Configuration d n) := by
    rw [← Fintype.card_congr (pairingSubtypeEquivConfig d n), Fintype.card_subtype]
    rfl
  have hcard_inter : #(P_all ∩ S) = #(Finset.univ.filter P) := by
    refine Finset.card_bij (fun g hg ↦ regPairingToConfig g
        (SimpleGraph.mem_pairingFinset.mp (Finset.mem_inter.mp hg).1))
      (fun g hg ↦ ?_) (fun g₁ h₁ g₂ h₂ heq ↦ ?_) (fun M hM ↦ ?_)
    · have hSmem := (Finset.mem_filter.mp (Finset.mem_inter.mp hg).2).2
      rcases hSmem with ⟨_, hP⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hP⟩
    · have hp1 := SimpleGraph.mem_pairingFinset.mp (Finset.mem_inter.mp h₁).1
      have hp2 := SimpleGraph.mem_pairingFinset.mp (Finset.mem_inter.mp h₂).1
      exact congrArg Subtype.val ((pairingSubtypeEquivConfig d n).injective
        (a₁ := ⟨g₁, hp1⟩) (a₂ := ⟨g₂, hp2⟩) heq)
    · refine ⟨configToRegPairing M, Finset.mem_inter.mpr
        ⟨SimpleGraph.mem_pairingFinset.mpr (isPairing_configToRegPairing M),
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, isPairing_configToRegPairing M,
            (Finset.mem_filter.mp hM).2⟩⟩,
        (pairingSubtypeEquivConfig d n).right_inv M⟩
  rw [hcard_all, hcard_inter]

/-- Expectation bridge between `cmMeasure d n` and `BollobasWormaldShortCycles.configExpect`. -/
theorem integral_cmMeasure_eq_configExpect {d n : ℕ} (f : RegPairing d n → ℝ) :
    ∫ g, f g ∂cmMeasure d n = configExpect d n (fun M ↦ f (configToRegPairing M)) := by
  let _ := instMeasurableSpaceRegPairing d n
  let _ := instDiscreteMeasurableSpaceRegPairing d n
  let P_all : Finset (RegPairing d n) := SimpleGraph.pairingFinset (RegHalfEdge d n)
  rw [cmMeasure, SimpleGraph.configPairingMeasure_def, Finset.integral_uniformOn_finset,
    smul_eq_mul, configExpect, finiteExpect, div_eq_inv_mul]
  have hcard : #P_all = Fintype.card (Configuration d n) := by
    rw [← Fintype.card_congr (pairingSubtypeEquivConfig d n), Fintype.card_subtype]
    rfl
  have hsum : ∑ g ∈ P_all, f g = ∑ M : Configuration d n, f (configToRegPairing M) := by
    refine Finset.sum_bij (fun g hg ↦ regPairingToConfig g (SimpleGraph.mem_pairingFinset.mp hg))
      (fun _ _ ↦ Finset.mem_univ _) (fun g₁ h₁ g₂ h₂ heq ↦ congrArg Subtype.val
        ((pairingSubtypeEquivConfig d n).injective
          (a₁ := ⟨g₁, SimpleGraph.mem_pairingFinset.mp h₁⟩)
          (a₂ := ⟨g₂, SimpleGraph.mem_pairingFinset.mp h₂⟩) heq))
      (fun M _ ↦ ⟨configToRegPairing M,
        SimpleGraph.mem_pairingFinset.mpr (isPairing_configToRegPairing M),
        (pairingSubtypeEquivConfig d n).right_inv M⟩)
      (fun g hg ↦ by
        have hleft := congrArg Subtype.val ((pairingSubtypeEquivConfig d n).left_inv
          ⟨g, SimpleGraph.mem_pairingFinset.mp hg⟩)
        exact congrArg f hleft.symm)
  rw [hcard, hsum]

/-- Asymptotic Poisson mean `λ_ℓ = (d - 1)^ℓ / (2 ℓ)` of `ℓ`-cycles in `CM_{n,d}`
(Definition 3.1). -/
@[expose] noncomputable def cyclePoissonMean (d ℓ : ℕ) : ℝ :=
  ((d : ℝ) - 1) ^ ℓ / (2 * (ℓ : ℝ))

theorem cyclePoissonMean_eq_poissonParam (d ℓ : ℕ) :
    cyclePoissonMean d ℓ = poissonParam d ℓ := rfl

theorem cyclePoissonMean_nonneg {d : ℕ} (hd : 1 ≤ d) (ℓ : ℕ) :
    0 ≤ cyclePoissonMean d ℓ := by
  unfold cyclePoissonMean
  have hd1 : (0 : ℝ) ≤ (d : ℝ) - 1 := by
    have : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    linarith
  positivity

theorem cyclePoissonMean_pos {d ℓ : ℕ} (hd : 2 ≤ d) (hℓ : 1 ≤ ℓ) :
    0 < cyclePoissonMean d ℓ := by
  unfold cyclePoissonMean
  have hd1 : (0 : ℝ) < (d : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    linarith
  have hℓ0 : (0 : ℝ) < (ℓ : ℝ) := Nat.cast_pos.mpr (by omega)
  positivity

theorem admissibleFilter_le_evenProdFilter (d : ℕ) :
    admissibleFilter d ≤ evenProdFilter d :=
  inf_le_inf_left Filter.atTop (Filter.principal_mono.mpr fun _ hn ↦ hn.2.2)

/-- Exact equality of joint short-cycle point probabilities under `cmMeasure d n` and
`configProb d n` for every `m ≥ 0` and `c : Fin m → ℕ`. -/
theorem cmMeasure_real_shortCycles_eq (d n m : ℕ) (c : Fin m → ℕ) :
    (cmMeasure d n).real
        {g : RegPairing d n | ∀ i : Fin m, shortCycleCount d n (i.1 + 1) g = c i} =
      configProb d n (fun M ↦
        ∀ i : Fin m, cycleCount d n (i.1 + 1) (Nat.succ_pos i.1) M = c i) := by
  classical
  let _ := instMeasurableSpaceRegPairing d n
  let _ := instDiscreteMeasurableSpaceRegPairing d n
  let P_all : Finset (RegPairing d n) := SimpleGraph.pairingFinset (RegHalfEdge d n)
  let S₁ : Finset (RegPairing d n) := Finset.univ.filter fun g : RegPairing d n ↦
    ∀ i : Fin m, shortCycleCount d n (i.1 + 1) g = c i
  let S₂ : Finset (RegPairing d n) := Finset.univ.filter fun g : RegPairing d n ↦
    ∃ hg : SimpleGraph.IsPairing g,
      ∀ i : Fin m, cycleCount d n (i.1 + 1) (Nat.succ_pos i.1) (regPairingToConfig g hg) = c i
  have hS₁ : ({g : RegPairing d n | ∀ i : Fin m, shortCycleCount d n (i.1 + 1) g = c i} : Set _) =
      (S₁ : Set _) := by ext g; simp [S₁]
  have hS₂ : ({g : RegPairing d n | ∃ hg : SimpleGraph.IsPairing g,
      ∀ i : Fin m, cycleCount d n (i.1 + 1) (Nat.succ_pos i.1) (regPairingToConfig g hg) = c i} :
      Set _) = (S₂ : Set _) := by ext g; simp [S₂]
  have hinter : P_all ∩ S₁ = P_all ∩ S₂ := by
    ext g
    simp only [Finset.mem_inter, P_all, SimpleGraph.mem_pairingFinset, S₁, S₂, Finset.mem_filter,
      Finset.mem_univ, true_and]
    refine ⟨fun ⟨hg, hc⟩ ↦ ⟨hg, hg, fun i ↦ ?_⟩, fun ⟨hg, _, hc⟩ ↦ ⟨hg, fun i ↦ ?_⟩⟩
    · simpa [shortCycleCount_eq_cycleCount (Nat.succ_pos i.1) hg] using hc i
    · rw [shortCycleCount_eq_cycleCount (Nat.succ_pos i.1) hg]; exact hc i
  rw [← cmMeasure_real_eq_configProb (d := d) (n := n)
    (fun M ↦ ∀ i : Fin m, cycleCount d n (i.1 + 1) (Nat.succ_pos i.1) M = c i),
    measureReal_def, measureReal_def, hS₁, hS₂, cmMeasure, SimpleGraph.configPairingMeasure_def,
    ProbabilityTheory.uniformOn_apply_finset, ProbabilityTheory.uniformOn_apply_finset, hinter]

/-- **RSSC `(B1)` (even-product filter)**: joint Poisson convergence of `(X_{1,n}, …, X_{m,n})`
under `cmMeasure d n` along `evenProdFilter d`. -/
theorem cm_shortCycles_tendsto_poisson_evenProd {d : ℕ} (hd : 1 ≤ d) (m : ℕ) (c : Fin m → ℕ) :
    Tendsto (fun n ↦ (cmMeasure d n).real
        {g : RegPairing d n | ∀ i : Fin m, shortCycleCount d n (i.1 + 1) g = c i})
      (evenProdFilter d) (𝓝 (poissonPointProb (cyclePoissonMean d) m c)) := by
  simpa only [cmMeasure_real_shortCycles_eq, poissonPointProb,
    cyclePoissonMean_eq_poissonParam] using tendsto_short_cycles_joint_poisson d m hd c

/-- **RSSC `(B1)` (admissible filter)**: joint Poisson convergence of `(X_{1,n}, …, X_{m,n})`
under `cmMeasure d n` along `admissibleFilter d` (Lemma 5.5(3)). -/
theorem cm_shortCycles_tendsto_poisson {d : ℕ} (hd : 1 ≤ d) (m : ℕ) (c : Fin m → ℕ) :
    Tendsto (fun n ↦ (cmMeasure d n).real
        {g : RegPairing d n | ∀ i : Fin m, shortCycleCount d n (i.1 + 1) g = c i})
      (admissibleFilter d) (𝓝 (poissonPointProb (cyclePoissonMean d) m c)) :=
  (cm_shortCycles_tendsto_poisson_evenProd hd m c).mono_left (admissibleFilter_le_evenProdFilter d)

/-- **RSSC `(B1)` (sequence wrapper)**: direct `atTop` form for any sequence `nseq : ℕ → ℕ`
tending to `evenProdFilter d` (in particular, any admissible sequence), matching the exact `(B1)`
hypothesis of `reinforced_small_subgraph_conditioning`. -/
theorem cm_shortCycles_tendsto_poisson_comp {d : ℕ} (hd : 1 ≤ d) {nseq : ℕ → ℕ}
    (hnseq : Tendsto nseq atTop (evenProdFilter d)) (m : ℕ) (c : Fin m → ℕ) :
    Tendsto (fun k ↦ (cmMeasure d (nseq k)).real
        {g : RegPairing d (nseq k) |
          ∀ i : Fin m, shortCycleCount d (nseq k) (i.1 + 1) g = c i})
      atTop (𝓝 (poissonPointProb (cyclePoissonMean d) m c)) :=
  (cm_shortCycles_tendsto_poisson_evenProd hd m c).comp hnseq

/-- Joint factorial moment convergence for `shortCycleCount` under `cmMeasure d n` along
`evenProdFilter d`. -/
theorem cm_shortCycles_tendsto_factorial_moments_evenProd {d : ℕ} (hd : 1 ≤ d) (m : ℕ)
    (r : Fin m → ℕ) :
    Tendsto (fun n ↦ ∫ g, (∏ i : Fin m,
        ((shortCycleCount d n (i.1 + 1) g).descFactorial (r i) : ℝ)) ∂cmMeasure d n)
      (evenProdFilter d) (𝓝 (∏ i : Fin m, cyclePoissonMean d (i.1 + 1) ^ r i)) := by
  simpa only [integral_cmMeasure_eq_configExpect,
    shortCycleCount_configToRegPairing (Nat.succ_pos _), cyclePoissonMean_eq_poissonParam] using
    tendsto_joint_factorial_moments d m hd r

/-- Joint factorial moment convergence for `shortCycleCount` under `cmMeasure d n` along
`admissibleFilter d`. -/
theorem cm_shortCycles_tendsto_factorial_moments {d : ℕ} (hd : 1 ≤ d) (m : ℕ) (r : Fin m → ℕ) :
    Tendsto (fun n ↦ ∫ g, (∏ i : Fin m,
        ((shortCycleCount d n (i.1 + 1) g).descFactorial (r i) : ℝ)) ∂cmMeasure d n)
      (admissibleFilter d) (𝓝 (∏ i : Fin m, cyclePoissonMean d (i.1 + 1) ^ r i)) :=
  (cm_shortCycles_tendsto_factorial_moments_evenProd hd m r).mono_left
    (admissibleFilter_le_evenProdFilter d)

/-- Convergence of the simplicity probability under `cmMeasure d n` to `exp(-(d^2 - 1)/4)`. -/
theorem cm_isSimplePairing_tendsto {d : ℕ} (hd : 1 ≤ d) :
    Tendsto (fun n ↦ (cmMeasure d n).real
        {g : RegPairing d n | SimpleGraph.IsSimplePairing g})
      (evenProdFilter d) (𝓝 (Real.exp (-(((d : ℝ) ^ 2 - 1) / 4)))) := by
  have hEq : ∀ n, (cmMeasure d n).real {g : RegPairing d n | SimpleGraph.IsSimplePairing g} =
      configProb d n (fun M ↦ isSimple M) := fun n ↦ by
    rw [← cmMeasure_real_eq_configProb (d := d) (n := n) (fun M ↦ isSimple M)]
    congr 1; ext g; simp only [Set.mem_ofPred_eq, SimpleGraph.isSimplePairing_iff, isSimple,
      regPairingToConfig]
    constructor
    · rintro ⟨hg, hloop, hpar⟩
      refine ⟨hg, fun v i ↦ hloop ⟨v, i⟩, fun u i₁ i₂ hfst ↦ ?_⟩
      exact eq_of_heq (Sigma.mk.inj (hpar ⟨u, i₁⟩ ⟨u, i₂⟩ rfl hfst)).2
    · rintro ⟨hg, hloop, hpar⟩
      refine ⟨hg, fun ⟨v, i⟩ ↦ hloop v i, fun ⟨u, i₁⟩ ⟨v, i₂⟩ huv hfst ↦ ?_⟩
      dsimp only at huv; subst huv
      exact Sigma.ext rfl (heq_of_eq (hpar u i₁ i₂ hfst))
  simpa only [hEq] using tendsto_prob_isSimple d hd

end ShortCyclesBridge

/-! ### 2. Short-Cycle Factors `δ_ℓ(z)` and Trace Identities (Definition 3.1, Eq. 20) -/

section CycleFactors

namespace BetheKernel

/-- Broadcasting matrix `K_z ∈ ℂ^{Ω × Ω}` with entries `K_z(a, b) = P_{ab}(z) / π_a(z)`. -/
@[expose] noncomputable def KMat {Ω : Type*} [Fintype Ω] (bk : BetheKernel Ω) (z : ℂ) :
    Matrix Ω Ω ℂ :=
  Matrix.of (bk.K z)

/-- Stationary rank-one projection matrix `J_z = 1 π(z)ᵀ ∈ ℂ^{Ω × Ω}`. -/
@[expose] def JMat {Ω : Type*} [Fintype Ω] (bk : BetheKernel Ω) (z : ℂ) :
    Matrix Ω Ω ℂ :=
  Matrix.of fun _ b ↦ bk.π z b

/-- Centered broadcasting matrix `R_z = K_z - 1 π(z)ᵀ ∈ ℂ^{Ω × Ω}`. -/
@[expose] noncomputable def RMat {Ω : Type*} [Fintype Ω] (bk : BetheKernel Ω) (z : ℂ) :
    Matrix Ω Ω ℂ :=
  bk.KMat z - bk.JMat z

theorem JMat_mul_JMat {Ω : Type*} [Fintype Ω] (bk : BetheKernel Ω) {z : ℂ}
    (hsum : ∑ a : Ω, bk.π z a = 1) :
    bk.JMat z * bk.JMat z = bk.JMat z := by
  ext a b
  simp only [Matrix.mul_apply, JMat, Matrix.of_apply, ← Finset.sum_mul, hsum, one_mul]

theorem KMat_mul_JMat {Ω : Type*} [Fintype Ω] (bk : BetheKernel Ω) {z : ℂ}
    (hπ : ∀ a : Ω, bk.π z a ≠ 0) :
    bk.KMat z * bk.JMat z = bk.JMat z := by
  ext a b
  simp only [Matrix.mul_apply, KMat, JMat, Matrix.of_apply, ← Finset.sum_mul,
    bk.sum_K_eq_one (hπ a), one_mul]

theorem JMat_mul_KMat {Ω : Type*} [Fintype Ω] (bk : BetheKernel Ω) {z : ℂ}
    (hπ : ∀ a : Ω, bk.π z a ≠ 0) :
    bk.JMat z * bk.KMat z = bk.JMat z := by
  ext a b
  simp only [Matrix.mul_apply, KMat, JMat, Matrix.of_apply]
  exact bk.sum_π_mul_K hπ

theorem RMat_mul_JMat {Ω : Type*} [Fintype Ω] (bk : BetheKernel Ω) {z : ℂ}
    (hπ : ∀ a : Ω, bk.π z a ≠ 0) (hsum : ∑ a : Ω, bk.π z a = 1) :
    bk.RMat z * bk.JMat z = 0 := by
  rw [RMat, sub_mul, bk.KMat_mul_JMat hπ, bk.JMat_mul_JMat hsum, sub_self]

theorem JMat_mul_RMat {Ω : Type*} [Fintype Ω] (bk : BetheKernel Ω) {z : ℂ}
    (hπ : ∀ a : Ω, bk.π z a ≠ 0) (hsum : ∑ a : Ω, bk.π z a = 1) :
    bk.JMat z * bk.RMat z = 0 := by
  rw [RMat, mul_sub, bk.JMat_mul_KMat hπ, bk.JMat_mul_JMat hsum, sub_self]

/-- Spectral splitting `K_z^ℓ = J_z + R_z^ℓ` for all `ℓ ≥ 1`. -/
theorem KMat_pow_eq_JMat_add_RMat_pow {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    (bk : BetheKernel Ω) {z : ℂ} (hπ : ∀ a : Ω, bk.π z a ≠ 0)
    (hsum : ∑ a : Ω, bk.π z a = 1) {ℓ : ℕ} (hℓ : 1 ≤ ℓ) :
    bk.KMat z ^ ℓ = bk.JMat z + bk.RMat z ^ ℓ := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hℓ
  clear hℓ
  induction k with
  | zero => simp [RMat]
  | succ k ih =>
    have hRJ : bk.RMat z ^ (k + 1) * bk.JMat z = 0 := by
      rw [pow_succ, Matrix.mul_assoc, bk.RMat_mul_JMat hπ hsum, Matrix.mul_zero]
    rw [pow_succ (bk.KMat z), ih, show bk.KMat z = bk.JMat z + bk.RMat z by simp [RMat],
      add_mul, mul_add, mul_add, bk.JMat_mul_JMat hsum, bk.JMat_mul_RMat hπ hsum, add_zero,
      hRJ, zero_add, ← pow_succ]

end BetheKernel

/-- Short-cycle factor `δ_ℓ(z) = tr(K_z^ℓ) - 1` (Definition 3.1, Eq. 20). -/
@[expose] noncomputable def cycleFactorDelta {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    (bk : BetheKernel Ω) (ℓ : ℕ) (z : ℂ) : ℂ :=
  Matrix.trace (bk.KMat z ^ ℓ) - 1

/-- Trace identity `δ_ℓ(z) = tr(R_z^ℓ)` for `ℓ ≥ 1` whenever `π(z)` is nowhere zero and sums
to `1`. -/
theorem cycleFactorDelta_eq_trace_RMat {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    (bk : BetheKernel Ω) {z : ℂ} (hπ : ∀ a : Ω, bk.π z a ≠ 0)
    (hsum : ∑ a : Ω, bk.π z a = 1) {ℓ : ℕ} (hℓ : 1 ≤ ℓ) :
    cycleFactorDelta bk ℓ z = Matrix.trace (bk.RMat z ^ ℓ) := by
  rw [cycleFactorDelta, bk.KMat_pow_eq_JMat_add_RMat_pow hπ hsum hℓ, Matrix.trace_add]
  have htrJ : Matrix.trace (bk.JMat z) = 1 := by
    simp only [Matrix.trace, Matrix.diag_apply, BetheKernel.JMat, Matrix.of_apply, hsum]
  rw [htrJ, add_sub_cancel_left]

private lemma continuousAt_finset_sum' {α β ι : Type*} [TopologicalSpace α] [AddCommMonoid β]
    [TopologicalSpace β] [ContinuousAdd β] (s : Finset ι) {f : ι → α → β} {a : α}
    (hf : ∀ i ∈ s, ContinuousAt (f i) a) : ContinuousAt (fun x ↦ ∑ i ∈ s, f i x) a := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact continuousAt_const
  | insert i s hi ih =>
    simp_rw [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i s)).add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private lemma differentiableOn_matrix_pow_entry {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    {D : Set ℂ} {A : ℂ → Matrix Ω Ω ℂ}
    (hA : ∀ a b : Ω, DifferentiableOn ℂ (fun z ↦ A z a b) D) (ℓ : ℕ) (a b : Ω) :
    DifferentiableOn ℂ (fun z ↦ (A z ^ ℓ) a b) D := by
  induction ℓ generalizing a b with
  | zero =>
    have hconst : (fun z : ℂ ↦ (A z ^ 0) a b) = fun _ ↦ (1 : Matrix Ω Ω ℂ) a b := by
      funext z; simp
    rw [hconst]; exact differentiableOn_const _
  | succ ℓ ih =>
    have hmul : (fun z : ℂ ↦ (A z ^ (ℓ + 1)) a b) =
        fun z ↦ ∑ c : Ω, (A z ^ ℓ) a c * A z c b := by
      funext z; rw [pow_succ, Matrix.mul_apply]
    rw [hmul]
    exact DifferentiableOn.fun_sum fun c _ ↦ (ih a c).mul (hA c b)

private lemma continuousAt_matrix_pow_entry {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    {z₀ : ℂ} {A : ℂ → Matrix Ω Ω ℂ}
    (hA : ∀ a b : Ω, ContinuousAt (fun z ↦ A z a b) z₀) (ℓ : ℕ) (a b : Ω) :
    ContinuousAt (fun z ↦ (A z ^ ℓ) a b) z₀ := by
  induction ℓ generalizing a b with
  | zero =>
    have hconst : (fun z : ℂ ↦ (A z ^ 0) a b) = fun _ ↦ (1 : Matrix Ω Ω ℂ) a b := by
      funext z; simp
    rw [hconst]; exact continuousAt_const
  | succ ℓ ih =>
    have hmul : (fun z : ℂ ↦ (A z ^ (ℓ + 1)) a b) =
        fun z ↦ ∑ c : Ω, (A z ^ ℓ) a c * A z c b := by
      funext z; rw [pow_succ, Matrix.mul_apply]
    rw [hmul]
    exact continuousAt_finset_sum' Finset.univ fun c _ ↦ (ih a c).mul (hA c b)

/-- Holomorphy of `cycleFactorDelta bk ℓ` on any set `D` where `bk.P` is holomorphic and `bk.π`
is nowhere zero. -/
theorem differentiableOn_cycleFactorDelta {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    (bk : BetheKernel Ω) {D : Set ℂ}
    (hP : ∀ a b : Ω, DifferentiableOn ℂ (fun z ↦ bk.P z a b) D)
    (hπ : ∀ z ∈ D, ∀ a : Ω, bk.π z a ≠ 0) (ℓ : ℕ) :
    DifferentiableOn ℂ (cycleFactorDelta bk ℓ) D := by
  have hK : ∀ a b : Ω, DifferentiableOn ℂ (fun z ↦ bk.KMat z a b) D := fun a b ↦
    (hP a b).div (DifferentiableOn.fun_sum fun c _ ↦ hP a c) (fun z hz ↦ hπ z hz a)
  exact (DifferentiableOn.fun_sum fun a _ ↦
    differentiableOn_matrix_pow_entry hK ℓ a a).sub (differentiableOn_const 1)

/-- Continuity of `cycleFactorDelta bk ℓ` at `z₀` when `bk.P` is continuous at `z₀` and
`bk.π z₀` is nowhere zero. -/
theorem continuousAt_cycleFactorDelta {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    (bk : BetheKernel Ω) {z₀ : ℂ}
    (hP : ∀ a b : Ω, ContinuousAt (fun z ↦ bk.P z a b) z₀)
    (hπ : ∀ a : Ω, bk.π z₀ a ≠ 0) (ℓ : ℕ) :
    ContinuousAt (cycleFactorDelta bk ℓ) z₀ := by
  have hK : ∀ a b : Ω, ContinuousAt (fun z ↦ bk.KMat z a b) z₀ := fun a b ↦
    (hP a b).div (continuousAt_finset_sum' Finset.univ fun c _ ↦ hP a c) (hπ a)
  exact (continuousAt_finset_sum' Finset.univ fun a _ ↦
    continuousAt_matrix_pow_entry hK ℓ a a).sub continuousAt_const

private lemma cycleFactorDelta_of_rank_one_scalar {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    (bk : BetheKernel Ω) {z κ : ℂ} (hπ : ∀ a : Ω, bk.π z a ≠ 0)
    (hsum : ∑ a : Ω, bk.π z a = 1)
    (heig : ∀ v : Ω → ℂ, (∑ a : Ω, bk.π z a * v a = 0) →
      ∀ a : Ω, ∑ b : Ω, bk.K z a b * v b = κ * v a)
    {ℓ : ℕ} (hℓ : 1 ≤ ℓ) :
    cycleFactorDelta bk ℓ z = ((Fintype.card Ω : ℂ) - 1) * κ ^ ℓ := by
  have hR_eq : bk.RMat z = κ • ((1 : Matrix Ω Ω ℂ) - bk.JMat z) := by
    ext a b
    let v : Ω → ℂ := fun c ↦ (if c = b then (1 : ℂ) else 0) - bk.π z b
    have hv_orth : ∑ c : Ω, bk.π z c * v c = 0 := by
      simp only [v, mul_sub, Finset.sum_sub_distrib, mul_ite, mul_one, mul_zero,
        Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, ← Finset.sum_mul, hsum, one_mul, sub_self]
    have hKv := heig v hv_orth a
    have hLHS : ∑ c : Ω, bk.K z a c * v c = bk.K z a b - bk.π z b := by
      simp only [v, mul_sub, Finset.sum_sub_distrib, mul_ite, mul_one, mul_zero,
        Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, ← Finset.sum_mul,
        bk.sum_K_eq_one (hπ a), one_mul]
    rw [hLHS] at hKv
    simpa [BetheKernel.RMat, BetheKernel.KMat, BetheKernel.JMat, Matrix.one_apply, v] using hKv
  have hP_idem : ((1 : Matrix Ω Ω ℂ) - bk.JMat z) * ((1 : Matrix Ω Ω ℂ) - bk.JMat z) =
      (1 : Matrix Ω Ω ℂ) - bk.JMat z := by
    simp only [sub_mul, mul_sub, Matrix.one_mul, Matrix.mul_one, bk.JMat_mul_JMat hsum]; abel
  have hP_pow : ∀ k : ℕ, 1 ≤ k →
      ((1 : Matrix Ω Ω ℂ) - bk.JMat z) ^ k = (1 : Matrix Ω Ω ℂ) - bk.JMat z := by
    intro k hk; obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk; clear hk
    induction m with
    | zero => simp
    | succ m ih => rw [pow_succ, ih, hP_idem]
  rw [cycleFactorDelta_eq_trace_RMat bk hπ hsum hℓ, hR_eq, smul_pow, hP_pow ℓ hℓ,
    Matrix.trace_smul, Matrix.trace_sub, Matrix.trace_one, smul_eq_mul]
  have htrJ : Matrix.trace (bk.JMat z) = 1 := by
    simp only [Matrix.trace, Matrix.diag_apply, BetheKernel.JMat, Matrix.of_apply, hsum]
  rw [htrJ, mul_comm]

/-- Explicit short-cycle factor for the hardcore model: `δ_ℓ(α) = (-α / (1 - α))^ℓ` for `ℓ ≥ 1`. -/
theorem cycleFactorDelta_hardcore (d : ℕ) {α : ℂ} (hα : α ≠ 0) (h1α : 1 - α ≠ 0)
    {ℓ : ℕ} (hℓ : 1 ≤ ℓ) :
    cycleFactorDelta (hardcoreKernel d) ℓ α = hardcoreKappa α ^ ℓ := by
  have hπ : ∀ a : Bool, (hardcoreKernel d).π α a ≠ 0 := fun
    | false => by simpa [hardcoreKernel_π_false] using h1α
    | true => by simpa [hardcoreKernel_π_true] using hα
  have hsum : ∑ a : Bool, (hardcoreKernel d).π α a = 1 := by
    simp only [Fintype.sum_bool, hardcoreKernel_π_false, hardcoreKernel_π_true]; ring
  have h := cycleFactorDelta_of_rank_one_scalar (hardcoreKernel d) hπ hsum
    (fun _ hv ↦ hardcoreKernel_eigenvalue d hα h1α hv) hℓ
  rw [Fintype.card_bool, Nat.cast_ofNat] at h
  have h21 : ((2 : ℂ) - 1) = 1 := by norm_num
  rw [h21, one_mul] at h
  exact h

/-- Explicit short-cycle factor for the `q`-state Potts model:
`δ_ℓ(β) = (q - 1) * (-(1 - β) / (q - 1 + β))^ℓ` for `ℓ ≥ 1`. -/
theorem cycleFactorDelta_potts (d : ℕ) {q : ℕ} (hq : 1 ≤ q) {β : ℂ} (hβ : (q : ℂ) - 1 + β ≠ 0)
    {ℓ : ℕ} (hℓ : 1 ≤ ℓ) :
    cycleFactorDelta (pottsKernel d q) ℓ β = ((q : ℂ) - 1) * pottsKappa q β ^ ℓ := by
  have hq0 : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hπ : ∀ a : Fin q, (pottsKernel d q).π β a ≠ 0 := fun a ↦ by
    rw [pottsKernel_π d hq hβ a]; exact div_ne_zero one_ne_zero hq0
  have hsum : ∑ a : Fin q, (pottsKernel d q).π β a = 1 := by
    simp only [pottsKernel_π d hq hβ, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, one_div, mul_inv_cancel₀ hq0]
  have h := cycleFactorDelta_of_rank_one_scalar (pottsKernel d q) hπ hsum
    (fun _ hv ↦ pottsKernel_eigenvalue d hq hβ hv) hℓ
  simpa [Fintype.card_fin] using h

end CycleFactors

/-! ### 3. Symmetrized Centered Kernel, Quadratic-Form Bound, `(B3)`, and Nonvanishing -/

section SpectralAndB3

/-- Real symmetrized centered transition kernel
`T₀(a, b) = P₀(a, b) / √(π₀(a) π₀(b)) - √(π₀(a) π₀(b))`. -/
@[expose] noncomputable def symmCenteredKernel {Ω : Type*} (π₀ : Ω → ℝ)
    (P₀ : Matrix Ω Ω ℝ) : Matrix Ω Ω ℝ :=
  Matrix.of fun a b ↦ P₀ a b / Real.sqrt (π₀ a * π₀ b) - Real.sqrt (π₀ a * π₀ b)

theorem symmCenteredKernel_isHermitian {Ω : Type*} (π₀ : Ω → ℝ) {P₀ : Matrix Ω Ω ℝ}
    (hP : P₀.IsSymm) : (symmCenteredKernel π₀ P₀).IsHermitian := by
  ext a b
  simp only [Matrix.conjTranspose_apply, star_trivial, symmCenteredKernel, Matrix.of_apply,
    hP.apply b a, mul_comm (π₀ b) (π₀ a)]

private lemma symmCenteredKernel_mulVec_sqrt {Ω : Type*} [Fintype Ω] {π₀ : Ω → ℝ}
    {P₀ : Matrix Ω Ω ℝ} (hπ : ∀ a, 0 < π₀ a) (hπsum : ∑ a : Ω, π₀ a = 1)
    (hrow : ∀ a, ∑ b : Ω, P₀ a b = π₀ a) :
    (symmCenteredKernel π₀ P₀).mulVec (fun a ↦ Real.sqrt (π₀ a)) = 0 := by
  funext a
  simp only [symmCenteredKernel, Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.zero_apply]
  have hterm : ∀ b : Ω, (P₀ a b / Real.sqrt (π₀ a * π₀ b) - Real.sqrt (π₀ a * π₀ b)) *
      Real.sqrt (π₀ b) = P₀ a b / Real.sqrt (π₀ a) - Real.sqrt (π₀ a) * π₀ b := fun b ↦ by
    have hsqb : Real.sqrt (π₀ b) ≠ 0 := Real.sqrt_ne_zero'.mpr (hπ b)
    rw [sub_mul, Real.sqrt_mul (hπ a).le (π₀ b), div_mul_eq_mul_div,
      mul_div_mul_right _ _ hsqb, mul_assoc, Real.mul_self_sqrt (hπ b).le]
  simp_rw [hterm, Finset.sum_sub_distrib, ← Finset.sum_div, ← Finset.mul_sum, hrow a, hπsum,
    mul_one]
  rw [sub_eq_zero, div_eq_iff (Real.sqrt_ne_zero'.mpr (hπ a)), Real.mul_self_sqrt (hπ a).le]

private lemma real_isHermitian_dotProduct_comm {Ω : Type*} [Fintype Ω] {T : Matrix Ω Ω ℝ}
    (hT : T.IsHermitian) (x y : Ω → ℝ) :
    dotProduct (T.mulVec x) y = dotProduct x (T.mulVec y) := by
  simp only [dotProduct, Matrix.mulVec, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
  have hab : T b a = T a b := by simpa using congrFun (congrFun hT.eq a) b
  rw [hab]; ring

private lemma real_orthonormalBasis_parseval {Ω : Type*} [Fintype Ω]
    (b : OrthonormalBasis Ω ℝ (EuclideanSpace ℝ Ω)) (w : Ω → ℝ) :
    ∑ j : Ω, (dotProduct (b j).ofLp w) ^ 2 = dotProduct w w := by
  let wE : EuclideanSpace ℝ Ω := WithLp.toLp 2 w
  have hinner : ∀ j : Ω, inner ℝ (b j) wE = dotProduct (b j).ofLp w := fun j ↦ by
    simp [wE, EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
  have hnorm : ‖wE‖ ^ 2 = dotProduct w w := by
    rw [EuclideanSpace.norm_sq_eq]; simp [wE, dotProduct, sq]
  simpa only [hinner, hnorm] using b.sum_sq_inner_right wE

private lemma real_isHermitian_dotProduct_mulVec_eq {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    {T : Matrix Ω Ω ℝ} (hT : T.IsHermitian) (w : Ω → ℝ) :
    dotProduct w (T.mulVec w) =
      ∑ j : Ω, hT.eigenvalues j * (dotProduct (hT.eigenvectorBasis j).ofLp w) ^ 2 := by
  let wE : EuclideanSpace ℝ Ω := WithLp.toLp 2 w
  have hw : w = ∑ j : Ω, dotProduct (hT.eigenvectorBasis j).ofLp w •
      (hT.eigenvectorBasis j).ofLp := by
    have hinner : ∀ j, inner ℝ (hT.eigenvectorBasis j) wE =
        dotProduct (hT.eigenvectorBasis j).ofLp w := fun j ↦ by
      simp [wE, EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
    funext a
    simpa [wE, hinner] using congrArg (fun x : EuclideanSpace ℝ Ω ↦ x.ofLp a)
      (hT.eigenvectorBasis.sum_repr' wE).symm
  have hTw : T.mulVec w = ∑ j : Ω, (hT.eigenvalues j * dotProduct (hT.eigenvectorBasis j).ofLp w) •
      (hT.eigenvectorBasis j).ofLp := by
    conv_lhs => rw [hw]
    simp only [Matrix.mulVec_sum, Matrix.mulVec_smul, hT.mulVec_eigenvectorBasis, smul_smul,
      mul_comm]
  rw [hTw, dotProduct_sum]
  exact Finset.sum_congr rfl fun j _ ↦ by
    rw [dotProduct_smul, smul_eq_mul, dotProduct_comm w]; ring

private lemma real_isHermitian_trace_pow_eq_sum_eigenvalues {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    {T : Matrix Ω Ω ℝ} (hT : T.IsHermitian) (ℓ : ℕ) :
    Matrix.trace (T ^ ℓ) = ∑ j : Ω, hT.eigenvalues j ^ ℓ := by
  have hpow_eig : ∀ (j : Ω) (m : ℕ),
      (T ^ m).mulVec (hT.eigenvectorBasis j).ofLp =
        (hT.eigenvalues j ^ m) • (hT.eigenvectorBasis j).ofLp := fun j m ↦ by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [pow_succ, ← Matrix.mulVec_mulVec, hT.mulVec_eigenvectorBasis j, Matrix.mulVec_smul, ih,
        smul_smul, mul_comm, ← pow_succ]
  have hnorm_one : ∀ j : Ω,
      dotProduct (hT.eigenvectorBasis j).ofLp (hT.eigenvectorBasis j).ofLp = 1 := fun j ↦ by
    have h := hT.eigenvectorBasis.orthonormal.1 j
    have hsq : ‖hT.eigenvectorBasis j‖ ^ 2 = 1 := by rw [h, one_pow]
    rw [EuclideanSpace.norm_sq_eq] at hsq
    simpa [dotProduct, sq] using hsq
  have hsum_orth : ∀ a b : Ω,
      ∑ j : Ω, (hT.eigenvectorBasis j).ofLp a * (hT.eigenvectorBasis j).ofLp b =
        if a = b then 1 else 0 := fun a b ↦ by
    let ea : EuclideanSpace ℝ Ω := WithLp.toLp 2 (Pi.single a (1 : ℝ))
    let eb : EuclideanSpace ℝ Ω := WithLp.toLp 2 (Pi.single b (1 : ℝ))
    have hparse := hT.eigenvectorBasis.sum_inner_mul_inner ea eb
    have hia : ∀ j : Ω, inner ℝ ea (hT.eigenvectorBasis j) = (hT.eigenvectorBasis j).ofLp a :=
      fun j ↦ by
        simp [ea, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Pi.single_apply]
    have hib : ∀ j : Ω, inner ℝ (hT.eigenvectorBasis j) eb = (hT.eigenvectorBasis j).ofLp b :=
      fun j ↦ by
        simp [eb, EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
    have hab : inner ℝ ea eb = if a = b then (1 : ℝ) else 0 := by
      simp [ea, eb, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Pi.single_apply, eq_comm]
    simpa only [hia, hib, hab] using hparse
  calc Matrix.trace (T ^ ℓ)
      = ∑ a : Ω, ∑ b : Ω, (T ^ ℓ) a b * (if a = b then 1 else 0) := by
          simp only [Matrix.trace, Matrix.diag_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq,
            Finset.mem_univ, ↓reduceIte]
    _ = ∑ a : Ω, ∑ b : Ω, (T ^ ℓ) a b *
          ∑ j : Ω, (hT.eigenvectorBasis j).ofLp a * (hT.eigenvectorBasis j).ofLp b := by
          refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ by
            rw [hsum_orth a b]
    _ = ∑ j : Ω, dotProduct (hT.eigenvectorBasis j).ofLp
          ((T ^ ℓ).mulVec (hT.eigenvectorBasis j).ofLp) := by
          simp_rw [Finset.mul_sum]
          conv_lhs => arg 2; ext a; rw [Finset.sum_comm]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
          refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ by ring
    _ = ∑ j : Ω, hT.eigenvalues j ^ ℓ := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [hpow_eig j ℓ, dotProduct_smul, smul_eq_mul, hnorm_one j, mul_one]

/-- Every nonzero eigenvalue `μ` of `symmCenteredKernel π₀ P₀` is a nonconstant eigenvalue of
`bk.K (t : ℂ)` when `bk.P (t : ℂ)` equals the real symmetric matrix `P₀`. -/
private lemma symmCenteredKernel_eigenvalue_isNonconstant {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    {bk : BetheKernel Ω} {t : ℝ} {π₀ : Ω → ℝ} {P₀ : Matrix Ω Ω ℝ}
    (hP_eq : ∀ a b : Ω, bk.P (t : ℂ) a b = (P₀ a b : ℂ))
    (hπ : ∀ a : Ω, 0 < π₀ a) (hπsum : ∑ a : Ω, π₀ a = 1)
    (hP_symm : P₀.IsSymm) (hrow : ∀ a : Ω, ∑ b : Ω, P₀ a b = π₀ a)
    (j : Ω) (hμ0 : (symmCenteredKernel_isHermitian π₀ hP_symm).eigenvalues j ≠ 0) :
    IsNonconstantEigenvalue bk (t : ℂ)
      (((symmCenteredKernel_isHermitian π₀ hP_symm).eigenvalues j : ℝ) : ℂ) := by
  set hT := symmCenteredKernel_isHermitian π₀ hP_symm
  set z : Ω → ℝ := (hT.eigenvectorBasis j).ofLp
  set u₀ : Ω → ℝ := fun a ↦ Real.sqrt (π₀ a)
  have hTu₀ : (symmCenteredKernel π₀ P₀).mulVec u₀ = 0 :=
    symmCenteredKernel_mulVec_sqrt hπ hπsum hrow
  have hz_orth : dotProduct z u₀ = 0 := by
    have h1 : hT.eigenvalues j * dotProduct z u₀ = 0 := by
      calc hT.eigenvalues j * dotProduct z u₀
          = dotProduct ((symmCenteredKernel π₀ P₀).mulVec z) u₀ := by
              rw [hT.mulVec_eigenvectorBasis j, smul_dotProduct, smul_eq_mul]
        _ = dotProduct z ((symmCenteredKernel π₀ P₀).mulVec u₀) :=
              real_isHermitian_dotProduct_comm hT z u₀
        _ = 0 := by rw [hTu₀, dotProduct_zero]
    exact (mul_eq_zero.mp h1).resolve_left hμ0
  have hz0 : z ≠ 0 := fun h0 ↦ by
    have hE0 : hT.eigenvectorBasis j = 0 := by ext a; exact congrFun h0 a
    have hn : ‖hT.eigenvectorBasis j‖ = 1 := hT.eigenvectorBasis.orthonormal.1 j
    rw [hE0, norm_zero] at hn; exact zero_ne_one hn
  have hπC : ∀ a : Ω, bk.π (t : ℂ) a = (π₀ a : ℂ) := fun a ↦ by
    simp only [BetheKernel.π, hP_eq, ← Complex.ofReal_sum, hrow a]
  let v : Ω → ℂ := fun a ↦ ((z a / Real.sqrt (π₀ a) : ℝ) : ℂ)
  refine ⟨v, fun hv0 ↦ hz0 (funext fun a ↦ ?_), ?_, fun a ↦ ?_⟩
  · have ha : z a / Real.sqrt (π₀ a) = 0 := Complex.ofReal_eq_zero.mp (congrFun hv0 a)
    exact (div_eq_zero_iff.mp ha).resolve_right (Real.sqrt_ne_zero'.mpr (hπ a))
  · have hterm : ∀ a : Ω, bk.π (t : ℂ) a * v a = ((z a * u₀ a : ℝ) : ℂ) := fun a ↦ by
      rw [hπC a]; simp only [v, u₀, ← Complex.ofReal_mul]; congr 1
      have hsq : Real.sqrt (π₀ a) ≠ 0 := Real.sqrt_ne_zero'.mpr (hπ a)
      calc π₀ a * (z a / Real.sqrt (π₀ a))
          = Real.sqrt (π₀ a) * Real.sqrt (π₀ a) * (z a / Real.sqrt (π₀ a)) := by
              rw [Real.mul_self_sqrt (hπ a).le]
        _ = z a * Real.sqrt (π₀ a) := by field_simp [hsq]
    simp_rw [hterm, ← Complex.ofReal_sum]
    exact_mod_cast hz_orth
  · have ha := congrFun (hT.mulVec_eigenvectorBasis j) a
    simp only [symmCenteredKernel, Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.smul_apply,
      smul_eq_mul] at ha
    change ∑ b : Ω, (P₀ a b / Real.sqrt (π₀ a * π₀ b) - Real.sqrt (π₀ a * π₀ b)) * z b =
      hT.eigenvalues j * z a at ha
    have hcross : ∑ b : Ω, Real.sqrt (π₀ a * π₀ b) * z b = 0 := by
      have h1 : ∀ b : Ω, Real.sqrt (π₀ a * π₀ b) * z b = Real.sqrt (π₀ a) * (z b * u₀ b) :=
        fun b ↦ by rw [Real.sqrt_mul (hπ a).le (π₀ b)]; simp only [u₀]; ring
      simp_rw [h1, ← Finset.mul_sum]; rw [show ∑ b : Ω, z b * u₀ b = dotProduct z u₀ from rfl,
        hz_orth, mul_zero]
    have hSz : ∑ b : Ω, P₀ a b / Real.sqrt (π₀ a * π₀ b) * z b = hT.eigenvalues j * z a := by
      simp_rw [sub_mul, Finset.sum_sub_distrib, hcross, sub_zero] at ha; exact ha
    have hterm : ∀ b : Ω, bk.K (t : ℂ) a b * v b =
        ((P₀ a b / Real.sqrt (π₀ a * π₀ b) * z b / Real.sqrt (π₀ a) : ℝ) : ℂ) := fun b ↦ by
      rw [BetheKernel.K, hP_eq a b, hπC a]
      simp only [v, ← Complex.ofReal_div, ← Complex.ofReal_mul]; congr 1
      have hsqa : Real.sqrt (π₀ a) ≠ 0 := Real.sqrt_ne_zero'.mpr (hπ a)
      have hsqb : Real.sqrt (π₀ b) ≠ 0 := Real.sqrt_ne_zero'.mpr (hπ b)
      rw [Real.sqrt_mul (hπ a).le (π₀ b)]
      calc P₀ a b / π₀ a * (z b / Real.sqrt (π₀ b))
          = P₀ a b / (Real.sqrt (π₀ a) * Real.sqrt (π₀ a)) * (z b / Real.sqrt (π₀ b)) := by
              rw [Real.mul_self_sqrt (hπ a).le]
        _ = P₀ a b / (Real.sqrt (π₀ a) * Real.sqrt (π₀ b)) * z b / Real.sqrt (π₀ a) := by
              field_simp [hsqa, hsqb]
    simp_rw [hterm, ← Complex.ofReal_sum, ← Finset.sum_div, hSz]
    simp only [v, ← Complex.ofReal_mul]; congr 1; ring

/-- **Quadratic-form bound for Proposition 5.3(2)**: if `bk.P (t : ℂ)` is a real symmetric matrix
`P₀` with positive vertex marginal `π₀` summing to `1` and every real nonconstant eigenvalue of
`bk.K (t : ℂ)` is nonpositive, then `ρᵀ M(t) ρ ≤ 1` for every `ρ : Ω → ℝ` summing to `1`. -/
theorem quadForm_M_le_one_of_nonpos_eigenvalues {Ω : Type*} [Fintype Ω]
    {bk : BetheKernel Ω} {t : ℝ} {π₀ : Ω → ℝ} {P₀ : Matrix Ω Ω ℝ}
    (hP_eq : ∀ a b : Ω, bk.P (t : ℂ) a b = (P₀ a b : ℂ))
    (hπ : ∀ a : Ω, 0 < π₀ a) (hπsum : ∑ a : Ω, π₀ a = 1)
    (hP_symm : P₀.IsSymm) (hrow : ∀ a : Ω, ∑ b : Ω, P₀ a b = π₀ a)
    (hnonpos : ∀ κ : ℝ, IsNonconstantEigenvalue bk (t : ℂ) (κ : ℂ) → κ ≤ 0)
    {ρ : Ω → ℝ} (hρsum : ∑ a : Ω, ρ a = 1) :
    ∑ a : Ω, ∑ b : Ω, ρ a * (P₀ a b / (π₀ a * π₀ b)) * ρ b ≤ 1 := by
  classical
  set hT := symmCenteredKernel_isHermitian π₀ hP_symm
  let w : Ω → ℝ := fun a ↦ ρ a / Real.sqrt (π₀ a)
  have hquad : dotProduct w ((symmCenteredKernel π₀ P₀).mulVec w) =
      (∑ a : Ω, ∑ b : Ω, ρ a * (P₀ a b / (π₀ a * π₀ b)) * ρ b) - 1 := by
    simp only [dotProduct, Matrix.mulVec, symmCenteredKernel, Matrix.of_apply, Finset.mul_sum]
    have hterm : ∀ a b : Ω, w a * ((P₀ a b / Real.sqrt (π₀ a * π₀ b) -
        Real.sqrt (π₀ a * π₀ b)) * w b) =
        ρ a * (P₀ a b / (π₀ a * π₀ b)) * ρ b - ρ a * ρ b := fun a b ↦ by
      have hsqa : Real.sqrt (π₀ a) ≠ 0 := Real.sqrt_ne_zero'.mpr (hπ a)
      have hsqb : Real.sqrt (π₀ b) ≠ 0 := Real.sqrt_ne_zero'.mpr (hπ b)
      have hmul := Real.sqrt_mul (hπ a).le (π₀ b)
      have hsa2 : Real.sqrt (π₀ a) * Real.sqrt (π₀ a) = π₀ a := Real.mul_self_sqrt (hπ a).le
      have hsb2 : Real.sqrt (π₀ b) * Real.sqrt (π₀ b) = π₀ b := Real.mul_self_sqrt (hπ b).le
      simp only [w, hmul]
      calc ρ a / Real.sqrt (π₀ a) * ((P₀ a b / (Real.sqrt (π₀ a) * Real.sqrt (π₀ b)) -
              Real.sqrt (π₀ a) * Real.sqrt (π₀ b)) * (ρ b / Real.sqrt (π₀ b)))
          = ρ a * P₀ a b * ρ b / ((Real.sqrt (π₀ a) * Real.sqrt (π₀ a)) *
              (Real.sqrt (π₀ b) * Real.sqrt (π₀ b))) - ρ a * ρ b := by field_simp [hsqa, hsqb]
        _ = ρ a * (P₀ a b / (π₀ a * π₀ b)) * ρ b - ρ a * ρ b := by
              rw [hsa2, hsb2]; field_simp [(hπ a).ne', (hπ b).ne']
    simp_rw [hterm, Finset.sum_sub_distrib, ← Finset.mul_sum, hρsum, mul_one, hρsum]
  have heig_le : ∀ j : Ω, hT.eigenvalues j ≤ 0 := fun j ↦ by
    by_cases h0 : hT.eigenvalues j = 0
    · exact h0.le
    · exact hnonpos _ (symmCenteredKernel_eigenvalue_isNonconstant hP_eq hπ hπsum hP_symm hrow j h0)
  have hle0 : dotProduct w ((symmCenteredKernel π₀ P₀).mulVec w) ≤ 0 := by
    rw [real_isHermitian_dotProduct_mulVec_eq hT w]
    exact Finset.sum_nonpos fun j _ ↦ mul_nonpos_of_nonpos_of_nonneg (heig_le j) (sq_nonneg _)
  linarith

/-- Nonpositivity of real nonconstant eigenvalues of the hardcore model for `α ∈ (0, 1/2)`. -/
theorem hardcore_nonconstant_eigenvalue_nonpos (d : ℕ) {α : ℝ} (hα : 0 < α) (hα2 : α < 1 / 2)
    {κ : ℝ} (hκ : IsNonconstantEigenvalue (hardcoreKernel d) (α : ℂ) (κ : ℂ)) : κ ≤ 0 := by
  have hαC : (α : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hα.ne'
  have h1αC : (1 : ℂ) - (α : ℂ) ≠ 0 := by exact_mod_cast (show (1 : ℝ) - α ≠ 0 by linarith)
  rcases hκ with ⟨v, hv0, hvorth, hveig⟩
  obtain ⟨a, ha⟩ : ∃ a : Bool, v a ≠ 0 := by by_contra h; push Not at h; exact hv0 (funext h)
  have heqC : (κ : ℂ) = hardcoreKappa (α : ℂ) :=
    mul_right_cancel₀ ha ((hveig a).symm.trans (hardcoreKernel_eigenvalue d hαC h1αC hvorth a))
  have heqR : κ = -α / (1 - α) := by
    have : (κ : ℂ) = ((-α / (1 - α) : ℝ) : ℂ) := by simpa [hardcoreKappa] using heqC
    exact Complex.ofReal_injective this
  rw [heqR]; exact div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)

/-- Nonpositivity of real nonconstant eigenvalues of the antiferromagnetic Potts model
(`q ≥ 2`, `β ∈ [0, 1]`). -/
theorem potts_nonconstant_eigenvalue_nonpos (d : ℕ) {q : ℕ} (hq : 2 ≤ q) {β : ℝ}
    (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1)
    {κ : ℝ} (hκ : IsNonconstantEigenvalue (pottsKernel d q) (β : ℂ) (κ : ℂ)) : κ ≤ 0 := by
  have hdenR : 0 < (q : ℝ) - 1 + β := by have : (2 : ℝ) ≤ q := Nat.cast_le.mpr hq; linarith
  have hdenC : (q : ℂ) - 1 + (β : ℂ) ≠ 0 := by exact_mod_cast hdenR.ne'
  rcases hκ with ⟨v, hv0, hvorth, hveig⟩
  obtain ⟨a, ha⟩ : ∃ a : Fin q, v a ≠ 0 := by by_contra h; push Not at h; exact hv0 (funext h)
  have heqC : (κ : ℂ) = pottsKappa q (β : ℂ) :=
    mul_right_cancel₀ ha ((hveig a).symm.trans (pottsKernel_eigenvalue d (by omega) hdenC hvorth a))
  have heqR : κ = -(1 - β) / ((q : ℝ) - 1 + β) := by
    have : (κ : ℂ) = ((-(1 - β) / ((q : ℝ) - 1 + β) : ℝ) : ℂ) := by
      simpa [pottsKappa] using heqC
    exact Complex.ofReal_injective this
  rw [heqR]; exact div_nonpos_of_nonpos_of_nonneg (by linarith) hdenR.le

private lemma complex_vec_norm_mulVec_real_isHermitian_le {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    {T : Matrix Ω Ω ℝ} (hT : T.IsHermitian) {ρ₀ : ℝ} (hρ₀ : 0 ≤ ρ₀)
    (heig : ∀ j : Ω, |hT.eigenvalues j| ≤ ρ₀) (x : Ω → ℂ) :
    ‖(WithLp.toLp 2 ((T.map ((↑) : ℝ → ℂ)).mulVec x) : EuclideanSpace ℂ Ω)‖ ≤
      ρ₀ * ‖(WithLp.toLp 2 x : EuclideanSpace ℂ Ω)‖ := by
  have hreal : ∀ w : Ω → ℝ, dotProduct (T.mulVec w) (T.mulVec w) ≤ ρ₀ ^ 2 * dotProduct w w := by
    intro w
    rw [← real_orthonormalBasis_parseval hT.eigenvectorBasis (T.mulVec w),
      ← real_orthonormalBasis_parseval hT.eigenvectorBasis w, Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    have hdot : dotProduct (hT.eigenvectorBasis j).ofLp (T.mulVec w) =
        hT.eigenvalues j * dotProduct (hT.eigenvectorBasis j).ofLp w := by
      rw [← real_isHermitian_dotProduct_comm hT, hT.mulVec_eigenvectorBasis j, smul_dotProduct,
        smul_eq_mul]
    rw [hdot, mul_pow]
    have hsq : hT.eigenvalues j ^ 2 ≤ ρ₀ ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (heig j) 2
    exact mul_le_mul_of_nonneg_right hsq (sq_nonneg _)
  let u : Ω → ℝ := fun a ↦ (x a).re
  let v : Ω → ℝ := fun a ↦ (x a).im
  have hre_im : ∀ a : Ω,
      (((T.map ((↑) : ℝ → ℂ)).mulVec x) a).re = (T.mulVec u) a ∧
      (((T.map ((↑) : ℝ → ℂ)).mulVec x) a).im = (T.mulVec v) a := fun a ↦ by
    simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Complex.re_sum, Complex.im_sum,
      Complex.re_ofReal_mul, Complex.im_ofReal_mul, u, v, and_self]
  have hnorm_sq : ∀ y : Ω → ℂ, ‖(WithLp.toLp 2 y : EuclideanSpace ℂ Ω)‖ ^ 2 =
      dotProduct (fun a ↦ (y a).re) (fun a ↦ (y a).re) +
        dotProduct (fun a ↦ (y a).im) (fun a ↦ (y a).im) := fun y ↦ by
    rw [EuclideanSpace.norm_sq_eq, dotProduct, dotProduct, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  have hsq_le : ‖(WithLp.toLp 2 ((T.map ((↑) : ℝ → ℂ)).mulVec x) : EuclideanSpace ℂ Ω)‖ ^ 2 ≤
      (ρ₀ * ‖(WithLp.toLp 2 x : EuclideanSpace ℂ Ω)‖) ^ 2 := by
    rw [hnorm_sq ((T.map ((↑) : ℝ → ℂ)).mulVec x), mul_pow, hnorm_sq x, mul_add]
    have h1 : (fun a ↦ (((T.map ((↑) : ℝ → ℂ)).mulVec x) a).re) = T.mulVec u :=
      funext fun a ↦ (hre_im a).1
    have h2 : (fun a ↦ (((T.map ((↑) : ℝ → ℂ)).mulVec x) a).im) = T.mulVec v :=
      funext fun a ↦ (hre_im a).2
    rw [h1, h2]
    exact add_le_add (hreal u) (hreal v)
  exact le_of_sq_le_sq hsq_le (mul_nonneg hρ₀ (norm_nonneg _))

private lemma complex_vec_norm_mulVec_frob_le {Ω : Type*} [Fintype Ω]
    (E : Matrix Ω Ω ℂ) {ε : ℝ} (hε : 0 ≤ ε)
    (hfrob : ∑ a : Ω, ∑ b : Ω, ‖E a b‖ ^ 2 ≤ ε ^ 2) (x : Ω → ℂ) :
    ‖(WithLp.toLp 2 (E.mulVec x) : EuclideanSpace ℂ Ω)‖ ≤
      ε * ‖(WithLp.toLp 2 x : EuclideanSpace ℂ Ω)‖ := by
  have hsq : ‖(WithLp.toLp 2 (E.mulVec x) : EuclideanSpace ℂ Ω)‖ ^ 2 ≤
      (ε * ‖(WithLp.toLp 2 x : EuclideanSpace ℂ Ω)‖) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, mul_pow, EuclideanSpace.norm_sq_eq]
    calc ∑ a : Ω, ‖(E.mulVec x) a‖ ^ 2
        ≤ ∑ a : Ω, (∑ b : Ω, ‖E a b‖ ^ 2) * (∑ b : Ω, ‖x b‖ ^ 2) := by
            refine Finset.sum_le_sum fun a _ ↦ ?_
            have htri : ‖(E.mulVec x) a‖ ≤ ∑ b : Ω, ‖E a b‖ * ‖x b‖ := by
              simpa [Matrix.mulVec, dotProduct, norm_mul] using
                norm_sum_le Finset.univ (fun b : Ω ↦ E a b * x b)
            exact (pow_le_pow_left₀ (norm_nonneg _) htri 2).trans
              (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun b ↦ ‖E a b‖) (fun b ↦ ‖x b‖))
      _ = (∑ a : Ω, ∑ b : Ω, ‖E a b‖ ^ 2) * ∑ b : Ω, ‖x b‖ ^ 2 := (Finset.sum_mul _ _ _).symm
      _ ≤ ε ^ 2 * ∑ b : Ω, ‖x b‖ ^ 2 :=
            mul_le_mul_of_nonneg_right hfrob (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  exact le_of_sq_le_sq hsq (mul_nonneg hε (norm_nonneg _))

private lemma trace_pow_norm_le_of_mulVec_bound {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    (A : Matrix Ω Ω ℂ) {b : ℝ} (hb : 0 ≤ b)
    (hA : ∀ x : Ω → ℂ, ‖(WithLp.toLp 2 (A.mulVec x) : EuclideanSpace ℂ Ω)‖ ≤
      b * ‖(WithLp.toLp 2 x : EuclideanSpace ℂ Ω)‖) (ℓ : ℕ) :
    ‖Matrix.trace (A ^ ℓ)‖ ≤ (Fintype.card Ω : ℝ) * b ^ ℓ := by
  have hpow : ∀ (m : ℕ) (x : Ω → ℂ),
      ‖(WithLp.toLp 2 ((A ^ m).mulVec x) : EuclideanSpace ℂ Ω)‖ ≤
        b ^ m * ‖(WithLp.toLp 2 x : EuclideanSpace ℂ Ω)‖ := fun m ↦ by
    induction m with
    | zero => intro x; simp
    | succ m ih =>
      intro x
      rw [pow_succ', ← Matrix.mulVec_mulVec]
      exact (hA ((A ^ m).mulVec x)).trans
        ((mul_le_mul_of_nonneg_left (ih x) hb).trans_eq (by ring))
  calc ‖Matrix.trace (A ^ ℓ)‖
      = ‖∑ a : Ω, (A ^ ℓ) a a‖ := rfl
    _ ≤ ∑ a : Ω, ‖(A ^ ℓ) a a‖ := norm_sum_le _ _
    _ ≤ ∑ _a : Ω, b ^ ℓ := by
          refine Finset.sum_le_sum fun a _ ↦ ?_
          let e : Ω → ℂ := Pi.single a (1 : ℂ)
          have he_norm : ‖(WithLp.toLp 2 e : EuclideanSpace ℂ Ω)‖ = 1 := by
            have hsq : ‖(WithLp.toLp 2 e : EuclideanSpace ℂ Ω)‖ ^ 2 = 1 := by
              rw [EuclideanSpace.norm_sq_eq]
              simp only [e, Pi.single_apply, apply_ite norm, norm_one, norm_zero,
                apply_ite (· ^ 2), one_pow, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
                zero_pow, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
            have hnn : 0 ≤ ‖(WithLp.toLp 2 e : EuclideanSpace ℂ Ω)‖ := norm_nonneg _
            exact (sq_eq_one_iff.mp hsq).resolve_right (by linarith)
          have hentry : ((A ^ ℓ).mulVec e) a = (A ^ ℓ) a a := by
            simp [Matrix.mulVec, dotProduct, e, Pi.single_apply]
          have hcoord : ‖(A ^ ℓ) a a‖ ≤
              ‖(WithLp.toLp 2 ((A ^ ℓ).mulVec e) : EuclideanSpace ℂ Ω)‖ := by
            rw [← hentry]
            have hsq : ‖((A ^ ℓ).mulVec e) a‖ ^ 2 ≤
                ‖(WithLp.toLp 2 ((A ^ ℓ).mulVec e) : EuclideanSpace ℂ Ω)‖ ^ 2 := by
              rw [EuclideanSpace.norm_sq_eq]
              exact Finset.single_le_sum (fun c _ ↦ sq_nonneg ‖((A ^ ℓ).mulVec e) c‖)
                (Finset.mem_univ a)
            exact le_of_sq_le_sq hsq (norm_nonneg _)
          exact hcoord.trans ((hpow ℓ e).trans (by rw [he_norm, mul_one]))
    _ = (Fintype.card Ω : ℝ) * b ^ ℓ := by simp

private lemma trace_conj_diagonal_pow {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    (D : Ω → ℂ) (hD : ∀ a, D a ≠ 0) (A : Matrix Ω Ω ℂ) (ℓ : ℕ) :
    Matrix.trace ((Matrix.diagonal D * A * Matrix.diagonal (fun a ↦ (D a)⁻¹)) ^ ℓ) =
      Matrix.trace (A ^ ℓ) := by
  have hmul_inv : Matrix.diagonal (fun a ↦ (D a)⁻¹) * Matrix.diagonal D = 1 := by
    rw [Matrix.diagonal_mul_diagonal]
    have h1 : (fun a ↦ (D a)⁻¹ * D a) = fun _ ↦ (1 : ℂ) := funext fun a ↦ inv_mul_cancel₀ (hD a)
    rw [h1, Matrix.diagonal_one]
  have hpow : ∀ m : ℕ, (Matrix.diagonal D * A * Matrix.diagonal (fun a ↦ (D a)⁻¹)) ^ m =
      Matrix.diagonal D * A ^ m * Matrix.diagonal (fun a ↦ (D a)⁻¹) := fun m ↦ by
    induction m with
    | zero =>
      simp only [pow_zero, Matrix.mul_one, Matrix.diagonal_mul_diagonal]
      have h1 : (fun a ↦ D a * (D a)⁻¹) = fun _ ↦ (1 : ℂ) := funext fun a ↦ mul_inv_cancel₀ (hD a)
      rw [h1, Matrix.diagonal_one]
    | succ m ih =>
      rw [pow_succ, pow_succ, ih]
      calc Matrix.diagonal D * A ^ m * Matrix.diagonal (fun a ↦ (D a)⁻¹) *
              (Matrix.diagonal D * A * Matrix.diagonal (fun a ↦ (D a)⁻¹))
          = Matrix.diagonal D * A ^ m * (Matrix.diagonal (fun a ↦ (D a)⁻¹) * Matrix.diagonal D) *
              A * Matrix.diagonal (fun a ↦ (D a)⁻¹) := by simp only [Matrix.mul_assoc]
        _ = Matrix.diagonal D * (A ^ m * A) * Matrix.diagonal (fun a ↦ (D a)⁻¹) := by
              rw [hmul_inv, Matrix.mul_one]; simp only [Matrix.mul_assoc]
  rw [hpow ℓ, Matrix.trace_mul_cycle, hmul_inv, Matrix.one_mul]

private lemma matrix_map_ofReal_pow {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    (A : Matrix Ω Ω ℝ) (ℓ : ℕ) :
    (A.map ((↑) : ℝ → ℂ)) ^ ℓ = (A ^ ℓ).map ((↑) : ℝ → ℂ) := by
  induction ℓ with
  | zero =>
    ext a b; by_cases h : a = b <;> simp [h]
  | succ m ih =>
    rw [pow_succ, pow_succ, ih]
    ext a b
    simp [Matrix.mul_apply, Complex.ofReal_sum, Complex.ofReal_mul]

private lemma conj_diagonal_RMat_eq_symmCenteredKernel {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    {bk : BetheKernel Ω} {t : ℝ} {π₀ : Ω → ℝ} {P₀ : Matrix Ω Ω ℝ}
    (hP_eq : ∀ a b : Ω, bk.P (t : ℂ) a b = (P₀ a b : ℂ))
    (hπ : ∀ a : Ω, 0 < π₀ a) (hrow : ∀ a : Ω, ∑ b : Ω, P₀ a b = π₀ a) :
    let D : Ω → ℂ := fun a ↦ ((Real.sqrt (π₀ a) : ℝ) : ℂ)
    Matrix.diagonal D * bk.RMat (t : ℂ) * Matrix.diagonal (fun a ↦ (D a)⁻¹) =
      (symmCenteredKernel π₀ P₀).map ((↑) : ℝ → ℂ) := by
  intro D
  have hπC : ∀ a : Ω, bk.π (t : ℂ) a = (π₀ a : ℂ) := fun a ↦ by
    simp only [BetheKernel.π, hP_eq, ← Complex.ofReal_sum, hrow a]
  ext a b
  simp only [Matrix.mul_diagonal, Matrix.diagonal_mul, BetheKernel.RMat, Matrix.sub_apply,
    BetheKernel.KMat, BetheKernel.JMat, Matrix.of_apply, BetheKernel.K, hP_eq, hπC, D,
    symmCenteredKernel, Matrix.map_apply]
  have hsqa : Real.sqrt (π₀ a) ≠ 0 := Real.sqrt_ne_zero'.mpr (hπ a)
  have hsqb : Real.sqrt (π₀ b) ≠ 0 := Real.sqrt_ne_zero'.mpr (hπ b)
  have hsa2 : Real.sqrt (π₀ a) * Real.sqrt (π₀ a) = π₀ a := Real.mul_self_sqrt (hπ a).le
  have hsb2 : Real.sqrt (π₀ b) * Real.sqrt (π₀ b) = π₀ b := Real.mul_self_sqrt (hπ b).le
  rw [← Complex.ofReal_div, ← Complex.ofReal_sub, ← Complex.ofReal_inv, ← Complex.ofReal_mul,
    ← Complex.ofReal_mul]
  congr 1; rw [Real.sqrt_mul (hπ a).le (π₀ b)]
  calc Real.sqrt (π₀ a) * (P₀ a b / π₀ a - π₀ b) * (Real.sqrt (π₀ b))⁻¹
      = Real.sqrt (π₀ a) * (P₀ a b / (Real.sqrt (π₀ a) * Real.sqrt (π₀ a)) -
          Real.sqrt (π₀ b) * Real.sqrt (π₀ b)) * (Real.sqrt (π₀ b))⁻¹ := by rw [hsa2, hsb2]
    _ = P₀ a b / (Real.sqrt (π₀ a) * Real.sqrt (π₀ b)) -
          Real.sqrt (π₀ a) * Real.sqrt (π₀ b) := by field_simp [hsqa, hsqb]

/-- Uniform geometric bound on `‖cycleFactorDelta bk ℓ z‖` on a small closed disk around a real
parameter `t` satisfying `StrictKS bk d t`. -/
theorem cycleFactorDelta_norm_bound_near_real {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    {bk : BetheKernel Ω} {d : ℕ} (hd : 2 ≤ d) {t : ℝ} {π₀ : Ω → ℝ} {P₀ : Matrix Ω Ω ℝ}
    (hP_eq : ∀ a b : Ω, bk.P (t : ℂ) a b = (P₀ a b : ℂ))
    (hπ : ∀ a : Ω, 0 < π₀ a) (hπsum : ∑ a : Ω, π₀ a = 1)
    (hP_symm : P₀.IsSymm) (hrow : ∀ a : Ω, ∑ b : Ω, P₀ a b = π₀ a)
    (hP_cont : ∀ a b : Ω, ContinuousAt (fun z ↦ bk.P z a b) (t : ℂ))
    (hπsum_nhds : ∀ᶠ z in 𝓝 (t : ℂ), ∑ a : Ω, bk.π z a = 1)
    (hKS : StrictKS bk d t) :
    ∃ r > 0, ∃ b > 0, ((d : ℝ) - 1) * b ^ 2 < 1 ∧
      (∀ z ∈ Metric.closedBall (t : ℂ) r, ∀ a : Ω, bk.π z a ≠ 0) ∧
      (∀ z ∈ Metric.closedBall (t : ℂ) r, ∑ a : Ω, bk.π z a = 1) ∧
      ∀ ℓ ≥ 1, ∀ z ∈ Metric.closedBall (t : ℂ) r,
        ‖cycleFactorDelta bk ℓ z‖ ≤ (Fintype.card Ω : ℝ) * b ^ ℓ := by
  have hne : Nonempty Ω := by
    by_contra hempty
    have : IsEmpty Ω := not_nonempty_iff.mp hempty
    simp at hπsum
  have hd1_pos : (0 : ℝ) < (d : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (d : ℝ) := Nat.cast_le.mpr hd; linarith
  set hT := symmCenteredKernel_isHermitian π₀ hP_symm
  have heig_lt : ∀ j : Ω, |hT.eigenvalues j| < 1 / Real.sqrt ((d : ℝ) - 1) := fun j ↦ by
    have hsq : ((d : ℝ) - 1) * |hT.eigenvalues j| ^ 2 < 1 := by
      by_cases h0 : hT.eigenvalues j = 0
      · simp [h0]
      · have hks := hKS _ (symmCenteredKernel_eigenvalue_isNonconstant hP_eq hπ hπsum hP_symm hrow
          j h0)
        simpa [Complex.norm_real, Real.norm_eq_abs] using hks
    have hlt_sq : |hT.eigenvalues j| ^ 2 < (1 / Real.sqrt ((d : ℝ) - 1)) ^ 2 := by
      rw [div_pow, one_pow, Real.sq_sqrt hd1_pos.le, lt_div_iff₀ hd1_pos]; linarith
    have h := Real.sqrt_lt_sqrt (sq_nonneg _) hlt_sq
    rwa [Real.sqrt_sq (abs_nonneg _), Real.sqrt_sq (by positivity)] at h
  let ρ₀ : ℝ := Finset.univ.sup' Finset.univ_nonempty (fun j : Ω ↦ |hT.eigenvalues j|)
  have hρ₀_nn : 0 ≤ ρ₀ :=
    (abs_nonneg _).trans (Finset.le_sup' (fun j : Ω ↦ |hT.eigenvalues j|)
      (Finset.mem_univ (Classical.arbitrary Ω)))
  have hρ₀_lt : ρ₀ < 1 / Real.sqrt ((d : ℝ) - 1) :=
    (Finset.sup'_lt_iff Finset.univ_nonempty).mpr fun j _ ↦ heig_lt j
  have hρ₀_ge : ∀ j : Ω, |hT.eigenvalues j| ≤ ρ₀ := fun j ↦
    Finset.le_sup' (fun k : Ω ↦ |hT.eigenvalues k|) (Finset.mem_univ j)
  let b : ℝ := (ρ₀ + 1 / Real.sqrt ((d : ℝ) - 1)) / 2
  have hb_pos : 0 < b := by positivity
  have hb_gt : ρ₀ < b := by dsimp only [b]; linarith
  have hb_lt : b < 1 / Real.sqrt ((d : ℝ) - 1) := by dsimp only [b]; linarith
  have hdb2 : ((d : ℝ) - 1) * b ^ 2 < 1 := by
    have hsq : b ^ 2 < (1 / Real.sqrt ((d : ℝ) - 1)) ^ 2 :=
      pow_lt_pow_left₀ hb_lt hb_pos.le (by norm_num)
    have hrhs : (1 / Real.sqrt ((d : ℝ) - 1)) ^ 2 = 1 / ((d : ℝ) - 1) := by
      rw [div_pow, one_pow, Real.sq_sqrt hd1_pos.le]
    rw [hrhs, lt_div_iff₀ hd1_pos] at hsq; linarith
  let ε : ℝ := b - ρ₀
  have hε_pos : 0 < ε := sub_pos.mpr hb_gt
  let D : Ω → ℂ := fun a ↦ ((Real.sqrt (π₀ a) : ℝ) : ℂ)
  have hD_ne : ∀ a : Ω, D a ≠ 0 := fun a ↦
    Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr (hπ a))
  let Tmat : ℂ → Matrix Ω Ω ℂ := fun z ↦
    Matrix.diagonal D * bk.RMat z * Matrix.diagonal (fun a ↦ (D a)⁻¹)
  have hπC : ∀ a : Ω, bk.π (t : ℂ) a = (π₀ a : ℂ) := fun a ↦ by
    simp only [BetheKernel.π, hP_eq, ← Complex.ofReal_sum, hrow a]
  have hπ_t_ne : ∀ a : Ω, bk.π (t : ℂ) a ≠ 0 := fun a ↦ by
    rw [hπC a]; exact Complex.ofReal_ne_zero.mpr (hπ a).ne'
  have hTmat_t : Tmat (t : ℂ) = (symmCenteredKernel π₀ P₀).map ((↑) : ℝ → ℂ) :=
    conj_diagonal_RMat_eq_symmCenteredKernel hP_eq hπ hrow
  have hTmat_cont : ∀ a b : Ω, ContinuousAt (fun z ↦ Tmat z a b) (t : ℂ) := fun a b ↦ by
    have hπ_cont : ∀ c : Ω, ContinuousAt (fun z ↦ bk.π z c) (t : ℂ) := fun c ↦
      continuousAt_finset_sum' Finset.univ fun d _ ↦ hP_cont c d
    have hR_cont : ContinuousAt (fun z ↦ bk.RMat z a b) (t : ℂ) :=
      ((hP_cont a b).div (hπ_cont a) (hπ_t_ne a)).sub (hπ_cont b)
    have heq : (fun z ↦ Tmat z a b) = fun z ↦ D a * bk.RMat z a b * (D b)⁻¹ := funext fun z ↦ by
      simp [Tmat, Matrix.mul_diagonal, Matrix.diagonal_mul]
    rw [heq]
    exact (continuousAt_const.mul hR_cont).mul continuousAt_const
  have hfrob_cont : ContinuousAt
      (fun z ↦ ∑ a : Ω, ∑ b : Ω, ‖Tmat z a b - (symmCenteredKernel π₀ P₀ a b : ℂ)‖ ^ 2)
      (t : ℂ) :=
    continuousAt_finset_sum' Finset.univ fun a _ ↦
      continuousAt_finset_sum' Finset.univ fun b _ ↦
        (((hTmat_cont a b).sub continuousAt_const).norm).pow 2
  have hfrob_zero : (∑ a : Ω, ∑ b : Ω,
      ‖Tmat (t : ℂ) a b - (symmCenteredKernel π₀ P₀ a b : ℂ)‖ ^ 2) = 0 := by
    rw [hTmat_t]; simp
  have hfrob_ev : ∀ᶠ z in 𝓝 (t : ℂ),
      ∑ a : Ω, ∑ b : Ω, ‖Tmat z a b - (symmCenteredKernel π₀ P₀ a b : ℂ)‖ ^ 2 ≤ ε ^ 2 := by
    have hlt := hfrob_cont.eventually (gt_mem_nhds (by
      change (∑ a : Ω, ∑ b : Ω, ‖Tmat (t : ℂ) a b - (symmCenteredKernel π₀ P₀ a b : ℂ)‖ ^ 2) <
        ε ^ 2
      rw [hfrob_zero]; positivity))
    exact hlt.mono fun _ h ↦ h.le
  have hπ_ev : ∀ᶠ z in 𝓝 (t : ℂ), ∀ a : Ω, bk.π z a ≠ 0 := by
    rw [Filter.eventually_all]
    exact fun a ↦ (continuousAt_finset_sum' Finset.univ fun b _ ↦ hP_cont a b).eventually_ne
      (hπ_t_ne a)
  obtain ⟨r₁, hr₁_pos, hr₁⟩ := Metric.eventually_nhds_iff.mp
    (hfrob_ev.and (hπ_ev.and hπsum_nhds))
  refine ⟨r₁ / 2, half_pos hr₁_pos, b, hb_pos, hdb2,
    fun z hz ↦ (hr₁ (lt_of_le_of_lt hz (half_lt_self hr₁_pos))).2.1,
    fun z hz ↦ (hr₁ (lt_of_le_of_lt hz (half_lt_self hr₁_pos))).2.2,
    fun ℓ hℓ z hz ↦ ?_⟩
  have hmem := hr₁ (lt_of_le_of_lt hz (half_lt_self hr₁_pos))
  rw [cycleFactorDelta_eq_trace_RMat bk hmem.2.1 hmem.2.2 hℓ,
    ← trace_conj_diagonal_pow D hD_ne (bk.RMat z) ℓ]
  refine trace_pow_norm_le_of_mulVec_bound (Tmat z) hb_pos.le (fun x ↦ ?_) ℓ
  let T₀C : Matrix Ω Ω ℂ := (symmCenteredKernel π₀ P₀).map ((↑) : ℝ → ℂ)
  let E : Matrix Ω Ω ℂ := Tmat z - T₀C
  have hsplit : (Tmat z).mulVec x = T₀C.mulVec x + E.mulVec x := by
    rw [← Matrix.add_mulVec, show T₀C + E = Tmat z by simp [E]]
  have h1 := complex_vec_norm_mulVec_real_isHermitian_le hT hρ₀_nn hρ₀_ge x
  have h2 := complex_vec_norm_mulVec_frob_le E hε_pos.le hmem.1 x
  have htri : ‖(WithLp.toLp 2 (T₀C.mulVec x + E.mulVec x) : EuclideanSpace ℂ Ω)‖ ≤
      ‖(WithLp.toLp 2 (T₀C.mulVec x) : EuclideanSpace ℂ Ω)‖ +
        ‖(WithLp.toLp 2 (E.mulVec x) : EuclideanSpace ℂ Ω)‖ :=
    norm_add_le (WithLp.toLp 2 (T₀C.mulVec x) : EuclideanSpace ℂ Ω)
      (WithLp.toLp 2 (E.mulVec x) : EuclideanSpace ℂ Ω)
  rw [hsplit]
  calc ‖(WithLp.toLp 2 (T₀C.mulVec x + E.mulVec x) : EuclideanSpace ℂ Ω)‖
      ≤ ρ₀ * ‖(WithLp.toLp 2 x : EuclideanSpace ℂ Ω)‖ +
          ε * ‖(WithLp.toLp 2 x : EuclideanSpace ℂ Ω)‖ := by linarith
    _ = b * ‖(WithLp.toLp 2 x : EuclideanSpace ℂ Ω)‖ := by simp only [ε]; ring

/-- **RSSC `(B3)`** (Lemma 5.5(4), first part): under `StrictKS bk d t` (`2 ≤ d`), on a small
closed disk around `t`, `∑_ℓ λ_ℓ ‖δ_ℓ‖_K^2 < ∞` for every compact subset `K` of the disk. -/
theorem cycleFactor_summable_B3 {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    {bk : BetheKernel Ω} {d : ℕ} (hd : 2 ≤ d) {t : ℝ} {π₀ : Ω → ℝ} {P₀ : Matrix Ω Ω ℝ}
    (hP_eq : ∀ a b : Ω, bk.P (t : ℂ) a b = (P₀ a b : ℂ))
    (hπ : ∀ a : Ω, 0 < π₀ a) (hπsum : ∑ a : Ω, π₀ a = 1)
    (hP_symm : P₀.IsSymm) (hrow : ∀ a : Ω, ∑ b : Ω, P₀ a b = π₀ a)
    (hP_cont : ∀ a b : Ω, ContinuousAt (fun z ↦ bk.P z a b) (t : ℂ))
    (hπsum_nhds : ∀ᶠ z in 𝓝 (t : ℂ), ∑ a : Ω, bk.π z a = 1)
    (hKS : StrictKS bk d t) :
    ∃ r > 0, (∀ z ∈ Metric.closedBall (t : ℂ) r, ∀ a : Ω, bk.π z a ≠ 0) ∧
      ∀ K ⊆ Metric.closedBall (t : ℂ) r, IsCompact K →
        Summable (fun ℓ ↦ cyclePoissonMean d ℓ * compactSupNorm K (cycleFactorDelta bk ℓ) ^ 2) := by
  obtain ⟨r, hr, b, hb, hdb2, hπ_ne, _, hbound⟩ := cycleFactorDelta_norm_bound_near_real hd hP_eq
    hπ hπsum hP_symm hrow hP_cont hπsum_nhds hKS
  refine ⟨r, hr, hπ_ne, fun K hKr hK ↦ ?_⟩
  let q : ℝ := ((d : ℝ) - 1) * b ^ 2
  have hd1 : (0 : ℝ) < (d : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (d : ℝ) := Nat.cast_le.mpr hd; linarith
  have hq_nn : 0 ≤ q := by positivity
  have hgeom : Summable (fun ℓ : ℕ ↦ (Fintype.card Ω : ℝ) ^ 2 * q ^ ℓ) :=
    (summable_geometric_of_lt_one hq_nn hdb2).mul_left _
  refine Summable.of_nonneg_of_le (fun ℓ ↦ mul_nonneg (cyclePoissonMean_nonneg (by omega) ℓ)
    (sq_nonneg _)) (fun ℓ ↦ ?_) hgeom
  cases ℓ with
  | zero => simp [cyclePoissonMean]
  | succ k =>
    have hsup : compactSupNorm K (cycleFactorDelta bk (k + 1)) ≤
        (Fintype.card Ω : ℝ) * b ^ (k + 1) :=
      Real.sSup_le (fun _ ⟨z, hz, heq⟩ ↦ heq ▸ hbound (k + 1) (Nat.succ_pos k) z (hKr hz))
        (by positivity)
    have hlam : cyclePoissonMean d (k + 1) ≤ ((d : ℝ) - 1) ^ (k + 1) := by
      unfold cyclePoissonMean
      have hden : (1 : ℝ) ≤ 2 * ((k + 1 : ℕ) : ℝ) := by push_cast; linarith
      exact div_le_self (by positivity) hden
    calc cyclePoissonMean d (k + 1) * compactSupNorm K (cycleFactorDelta bk (k + 1)) ^ 2
        ≤ ((d : ℝ) - 1) ^ (k + 1) * ((Fintype.card Ω : ℝ) * b ^ (k + 1)) ^ 2 :=
            mul_le_mul hlam (pow_le_pow_left₀ (compactSupNorm_nonneg _ _) hsup 2)
              (sq_nonneg _) (by positivity)
      _ = (Fintype.card Ω : ℝ) ^ 2 * q ^ (k + 1) := by
            simp only [q, mul_pow, ← pow_mul, mul_comm (k + 1) 2]; ring

/-- **RSSC `(B3)` and Nonvanishing `1 + δ_ℓ(z) ≠ 0` (`ℓ ≥ 3`)** (Lemma 5.5(4)):
for `d ≥ 3`, real nonnegative symmetric `P(t) = P₀` with `π₀ > 0`, nonpositive nonconstant
eigenvalues of `K_t`, and `StrictKS bk d t`, there exists a closed complex disk around `t` on
which `(B3)` holds and `1 + δ_ℓ(z) ≠ 0` for all `ℓ ≥ 3`. -/
theorem one_add_cycleFactor_ne_zero {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    {bk : BetheKernel Ω} {d : ℕ} (hd : 3 ≤ d) {t : ℝ} {π₀ : Ω → ℝ} {P₀ : Matrix Ω Ω ℝ}
    (hP_eq : ∀ a b : Ω, bk.P (t : ℂ) a b = (P₀ a b : ℂ))
    (hP_nn : ∀ a b : Ω, 0 ≤ P₀ a b)
    (hπ : ∀ a : Ω, 0 < π₀ a) (hπsum : ∑ a : Ω, π₀ a = 1)
    (hP_symm : P₀.IsSymm) (hrow : ∀ a : Ω, ∑ b : Ω, P₀ a b = π₀ a)
    (hP_cont : ∀ a b : Ω, ContinuousAt (fun z ↦ bk.P z a b) (t : ℂ))
    (hπsum_nhds : ∀ᶠ z in 𝓝 (t : ℂ), ∑ a : Ω, bk.π z a = 1)
    (hnonpos : ∀ κ : ℝ, IsNonconstantEigenvalue bk (t : ℂ) (κ : ℂ) → κ ≤ 0)
    (hKS : StrictKS bk d t) :
    ∃ r > 0, (∀ z ∈ Metric.closedBall (t : ℂ) r, ∀ a : Ω, bk.π z a ≠ 0) ∧
      (∀ K ⊆ Metric.closedBall (t : ℂ) r, IsCompact K →
        Summable (fun ℓ ↦ cyclePoissonMean d ℓ * compactSupNorm K (cycleFactorDelta bk ℓ) ^ 2)) ∧
      ∀ ℓ ≥ 3, ∀ z ∈ Metric.closedBall (t : ℂ) r, 1 + cycleFactorDelta bk ℓ z ≠ 0 := by
  have hne : Nonempty Ω := by
    by_contra hempty
    have : IsEmpty Ω := not_nonempty_iff.mp hempty
    simp at hπsum
  obtain ⟨r₁, hr₁, b, hb, hdb2, hπ_ne₁, hπsum₁, hbound₁⟩ :=
    cycleFactorDelta_norm_bound_near_real (by omega) hP_eq hπ hπsum hP_symm hrow hP_cont
      hπsum_nhds hKS
  have hd1_ge : (2 : ℝ) ≤ (d : ℝ) - 1 := by
    have : (3 : ℝ) ≤ (d : ℝ) := Nat.cast_le.mpr hd; linarith
  have hb_lt1 : b < 1 := by nlinarith
  -- Step 1: At `z = t`, `1 + δ_ℓ(t) ≠ 0` for all `ℓ ≥ 2`.
  set hT := symmCenteredKernel_isHermitian π₀ hP_symm
  have heig_le0 : ∀ j : Ω, hT.eigenvalues j ≤ 0 := fun j ↦ by
    by_cases h0 : hT.eigenvalues j = 0
    · exact h0.le
    · exact hnonpos _ (symmCenteredKernel_eigenvalue_isNonconstant hP_eq hπ hπsum hP_symm hrow j h0)
  have heig_lt1 : ∀ j : Ω, |hT.eigenvalues j| < 1 := fun j ↦ by
    by_cases h0 : hT.eigenvalues j = 0
    · simp [h0]
    · have hks := hKS _ (symmCenteredKernel_eigenvalue_isNonconstant hP_eq hπ hπsum hP_symm hrow j
        h0)
      have hsq : ((d : ℝ) - 1) * |hT.eigenvalues j| ^ 2 < 1 := by
        simpa [Complex.norm_real, Real.norm_eq_abs] using hks
      nlinarith [abs_nonneg (hT.eigenvalues j)]
  have hsum_abs_le1 : ∑ j : Ω, |hT.eigenvalues j| ≤ 1 := by
    have htr1 := real_isHermitian_trace_pow_eq_sum_eigenvalues hT 1
    simp only [pow_one] at htr1
    have htr_ge : -1 ≤ Matrix.trace (symmCenteredKernel π₀ P₀) := by
      have hdiag : Matrix.trace (symmCenteredKernel π₀ P₀) =
          (∑ a : Ω, P₀ a a / π₀ a) - 1 := by
        simp only [Matrix.trace, Matrix.diag_apply, symmCenteredKernel, Matrix.of_apply,
          Real.sqrt_mul_self (hπ _).le, Finset.sum_sub_distrib, hπsum]
      rw [hdiag]
      have hnn : 0 ≤ ∑ a : Ω, P₀ a a / π₀ a :=
        Finset.sum_nonneg fun a _ ↦ div_nonneg (hP_nn a a) (hπ a).le
      linarith
    have habs : ∑ j : Ω, |hT.eigenvalues j| = -∑ j : Ω, hT.eigenvalues j := by
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun j _ ↦ abs_of_nonpos (heig_le0 j)
    linarith
  have hδ_t_eq : ∀ ℓ ≥ 1, cycleFactorDelta bk ℓ (t : ℂ) =
      ((∑ j : Ω, hT.eigenvalues j ^ ℓ : ℝ) : ℂ) := fun ℓ hℓ ↦ by
    have hπC : ∀ a : Ω, bk.π (t : ℂ) a = (π₀ a : ℂ) := fun a ↦ by
      simp only [BetheKernel.π, hP_eq, ← Complex.ofReal_sum, hrow a]
    have hπ_t_ne : ∀ a : Ω, bk.π (t : ℂ) a ≠ 0 := fun a ↦ by
      rw [hπC a]; exact Complex.ofReal_ne_zero.mpr (hπ a).ne'
    have hsum_t : ∑ a : Ω, bk.π (t : ℂ) a = 1 := by
      simp only [hπC, ← Complex.ofReal_sum, hπsum, Complex.ofReal_one]
    let D : Ω → ℂ := fun a ↦ ((Real.sqrt (π₀ a) : ℝ) : ℂ)
    have hD_ne : ∀ a : Ω, D a ≠ 0 := fun a ↦
      Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr (hπ a))
    have hconj : Matrix.diagonal D * bk.RMat (t : ℂ) * Matrix.diagonal (fun a ↦ (D a)⁻¹) =
        (symmCenteredKernel π₀ P₀).map ((↑) : ℝ → ℂ) :=
      conj_diagonal_RMat_eq_symmCenteredKernel hP_eq hπ hrow
    rw [cycleFactorDelta_eq_trace_RMat bk hπ_t_ne hsum_t hℓ,
      ← trace_conj_diagonal_pow D hD_ne (bk.RMat (t : ℂ)) ℓ, hconj,
      matrix_map_ofReal_pow, ← real_isHermitian_trace_pow_eq_sum_eigenvalues hT ℓ]
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.map_apply, Complex.ofReal_sum]
  have h1_add_t_ne : ∀ ℓ ≥ 2, 1 + cycleFactorDelta bk ℓ (t : ℂ) ≠ 0 := fun ℓ hℓ ↦ by
    let b₀ : ℝ := Finset.univ.sup' Finset.univ_nonempty (fun j : Ω ↦ |hT.eigenvalues j|)
    have hb₀_lt1 : b₀ < 1 := (Finset.sup'_lt_iff Finset.univ_nonempty).mpr fun j _ ↦ heig_lt1 j
    have hb₀_nn : 0 ≤ b₀ :=
      (abs_nonneg _).trans (Finset.le_sup' (fun j : Ω ↦ |hT.eigenvalues j|)
        (Finset.mem_univ (Classical.arbitrary Ω)))
    have hnorm_lt1 : ‖cycleFactorDelta bk ℓ (t : ℂ)‖ < 1 := by
      rw [hδ_t_eq ℓ (by omega), Complex.norm_real, Real.norm_eq_abs]
      calc |∑ j : Ω, hT.eigenvalues j ^ ℓ|
          ≤ ∑ j : Ω, |hT.eigenvalues j ^ ℓ| := Finset.abs_sum_le_sum_abs _ _
        _ = ∑ j : Ω, |hT.eigenvalues j| ^ (ℓ - 1) * |hT.eigenvalues j| := by
              refine Finset.sum_congr rfl fun j _ ↦ ?_
              rw [abs_pow, ← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ ℓ)]
        _ ≤ ∑ j : Ω, b₀ ^ (ℓ - 1) * |hT.eigenvalues j| := by
              refine Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_right
                (pow_le_pow_left₀ (abs_nonneg _)
                  (Finset.le_sup' (fun k : Ω ↦ |hT.eigenvalues k|) (Finset.mem_univ j)) _)
                (abs_nonneg _)
        _ = b₀ ^ (ℓ - 1) * ∑ j : Ω, |hT.eigenvalues j| := (Finset.mul_sum _ _ _).symm
        _ ≤ b₀ ^ (ℓ - 1) * 1 := mul_le_mul_of_nonneg_left hsum_abs_le1 (pow_nonneg hb₀_nn _)
        _ < 1 := by
              rw [mul_one]
              exact pow_lt_one₀ hb₀_nn hb₀_lt1 (by omega)
    intro h0
    have h1 : ‖cycleFactorDelta bk ℓ (t : ℂ)‖ = 1 := by
      simp [eq_neg_of_add_eq_zero_right h0]
    linarith
  -- Step 2: Uniform tail `‖δ_ℓ(z)‖ < 1` for `ℓ ≥ L₀` on `closedBall t r₁`.
  have htend_tail : Tendsto (fun ℓ : ℕ ↦ (Fintype.card Ω : ℝ) * b ^ ℓ) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hb.le hb_lt1).const_mul (Fintype.card Ω : ℝ)
  obtain ⟨L₀, hL₀⟩ := Filter.eventually_atTop.mp (htend_tail.eventually (gt_mem_nhds (by norm_num :
    (0 : ℝ) < 1 / 2)))
  -- Step 3: Continuity for the finitely many lengths `ℓ ∈ Finset.Ico 3 (max L₀ 3)`.
  have hfin_ev : ∀ᶠ z in 𝓝 (t : ℂ),
      ∀ ℓ ∈ Finset.Ico 3 (max L₀ 3), 1 + cycleFactorDelta bk ℓ z ≠ 0 := by
    rw [Filter.eventually_all_finset]
    intro ℓ hℓ
    have hℓ2 : 2 ≤ ℓ := by have := (Finset.mem_Ico.mp hℓ).1; omega
    have hcont : ContinuousAt (fun z ↦ 1 + cycleFactorDelta bk ℓ z) (t : ℂ) :=
      continuousAt_const.add (continuousAt_cycleFactorDelta bk hP_cont
        (hπ_ne₁ (t : ℂ) (Metric.mem_closedBall_self hr₁.le)) ℓ)
    exact hcont.eventually_ne (h1_add_t_ne ℓ hℓ2)
  obtain ⟨r₂, hr₂_pos, hr₂⟩ := Metric.eventually_nhds_iff.mp hfin_ev
  let r : ℝ := min r₁ (r₂ / 2)
  have hr_pos : 0 < r := lt_min hr₁ (half_pos hr₂_pos)
  have hr_le₁ : r ≤ r₁ := min_le_left _ _
  have hr_lt₂ : r < r₂ := (min_le_right _ _).trans_lt (half_lt_self hr₂_pos)
  refine ⟨r, hr_pos, fun z hz ↦ hπ_ne₁ z (Metric.closedBall_subset_closedBall hr_le₁ hz),
    fun K hKr hK ↦ ?_, fun ℓ hℓ z hz ↦ ?_⟩
  · -- `(B3)` on any compact `K ⊆ closedBall t r`.
    let q : ℝ := ((d : ℝ) - 1) * b ^ 2
    have hgeom : Summable (fun ℓ : ℕ ↦ (Fintype.card Ω : ℝ) ^ 2 * q ^ ℓ) :=
      (summable_geometric_of_lt_one (by positivity) hdb2).mul_left _
    refine Summable.of_nonneg_of_le (fun ℓ ↦ mul_nonneg (cyclePoissonMean_nonneg (by omega) ℓ)
      (sq_nonneg _)) (fun ℓ ↦ ?_) hgeom
    cases ℓ with
    | zero => simp [cyclePoissonMean]
    | succ k =>
      have hsup : compactSupNorm K (cycleFactorDelta bk (k + 1)) ≤
          (Fintype.card Ω : ℝ) * b ^ (k + 1) :=
        Real.sSup_le (fun _ ⟨w, hw, heq⟩ ↦ heq ▸ hbound₁ (k + 1) (Nat.succ_pos k) w
          (Metric.closedBall_subset_closedBall hr_le₁ (hKr hw))) (by positivity)
      have hlam : cyclePoissonMean d (k + 1) ≤ ((d : ℝ) - 1) ^ (k + 1) := by
        unfold cyclePoissonMean
        have hden : (1 : ℝ) ≤ 2 * ((k + 1 : ℕ) : ℝ) := by push_cast; linarith
        exact div_le_self (by positivity) hden
      calc cyclePoissonMean d (k + 1) * compactSupNorm K (cycleFactorDelta bk (k + 1)) ^ 2
          ≤ ((d : ℝ) - 1) ^ (k + 1) * ((Fintype.card Ω : ℝ) * b ^ (k + 1)) ^ 2 :=
              mul_le_mul hlam (pow_le_pow_left₀ (compactSupNorm_nonneg _ _) hsup 2)
                (sq_nonneg _) (by positivity)
        _ = (Fintype.card Ω : ℝ) ^ 2 * q ^ (k + 1) := by
              simp only [q, mul_pow, ← pow_mul, mul_comm (k + 1) 2]; ring
  · by_cases hlt : ℓ < max L₀ 3
    · exact hr₂ (lt_of_le_of_lt hz hr_lt₂) ℓ (Finset.mem_Ico.mpr ⟨hℓ, hlt⟩)
    · have hge : L₀ ≤ ℓ := by omega
      have hnorm : ‖cycleFactorDelta bk ℓ z‖ < 1 / 2 :=
        (hbound₁ ℓ (by omega) z (Metric.closedBall_subset_closedBall hr_le₁ hz)).trans_lt
          (hL₀ ℓ hge)
      intro h0
      have h1 : ‖cycleFactorDelta bk ℓ z‖ = 1 := by simp [eq_neg_of_add_eq_zero_right h0]
      linarith

/-- Explicit `(B3)` and nonvanishing (`ℓ ≥ 3`) for the hardcore model at `α ∈ (0, 1/2)` under
`StrictKS` (`d ≥ 3`). -/
theorem hardcore_cycleFactor_B3_and_ne_zero {d : ℕ} (hd : 3 ≤ d) {α : ℝ} (hα : 0 < α)
    (hα2 : α < 1 / 2) (hKS : StrictKS (hardcoreKernel d) d α) :
    ∃ r > 0, (∀ z ∈ Metric.closedBall (α : ℂ) r, ∀ a : Bool, (hardcoreKernel d).π z a ≠ 0) ∧
      (∀ K ⊆ Metric.closedBall (α : ℂ) r, IsCompact K →
        Summable (fun ℓ ↦
          cyclePoissonMean d ℓ * compactSupNorm K (cycleFactorDelta (hardcoreKernel d) ℓ) ^ 2)) ∧
      ∀ ℓ ≥ 3, ∀ z ∈ Metric.closedBall (α : ℂ) r, 1 + cycleFactorDelta (hardcoreKernel d) ℓ z ≠ 0 :=
  one_add_cycleFactor_ne_zero (bk := hardcoreKernel d) hd (t := α)
    (π₀ := fun a ↦ if a then α else 1 - α)
    (P₀ := Matrix.of fun a b ↦ match a, b with
      | false, false => 1 - 2 * α | true, true => 0 | _, _ => α)
    (fun a b ↦ by cases a <;> cases b <;> simp [hardcoreKernel])
    (fun a b ↦ by cases a <;> cases b <;> simp <;> linarith)
    (fun a ↦ by cases a <;> simp <;> linarith)
    (by simp)
    (by ext a b; cases a <;> cases b <;> rfl)
    (fun a ↦ by cases a <;> simp; ring)
    (fun a b ↦ by cases a <;> cases b <;> simp only [hardcoreKernel] <;> fun_prop)
    (Eventually.of_forall fun z ↦ by
      simp only [Fintype.sum_bool, hardcoreKernel_π_false, hardcoreKernel_π_true]; ring)
    (fun _ hκ ↦ hardcore_nonconstant_eigenvalue_nonpos d hα hα2 hκ) hKS

/-- Explicit `(B3)` and nonvanishing (`ℓ ≥ 3`) for the antiferromagnetic Potts / proper coloring
model (`d ≥ 3`, `q ≥ 2`, `β ∈ [0, 1]`) under `StrictKS`. -/
theorem potts_cycleFactor_B3_and_ne_zero {d q : ℕ} (hd : 3 ≤ d) (hq : 2 ≤ q) {β : ℝ}
    (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) (hKS : StrictKS (pottsKernel d q) d β) :
    ∃ r > 0, (∀ z ∈ Metric.closedBall (β : ℂ) r, ∀ a : Fin q, (pottsKernel d q).π z a ≠ 0) ∧
      (∀ K ⊆ Metric.closedBall (β : ℂ) r, IsCompact K →
        Summable (fun ℓ ↦
          cyclePoissonMean d ℓ * compactSupNorm K (cycleFactorDelta (pottsKernel d q) ℓ) ^ 2)) ∧
      ∀ ℓ ≥ 3, ∀ z ∈ Metric.closedBall (β : ℂ) r,
        1 + cycleFactorDelta (pottsKernel d q) ℓ z ≠ 0 := by
  have hqR : (2 : ℝ) ≤ (q : ℝ) := Nat.cast_le.mpr hq
  have hden_pos : (0 : ℝ) < (q : ℝ) - 1 + β := by linarith
  have hdenC : (q : ℂ) - 1 + (β : ℂ) ≠ 0 := by exact_mod_cast hden_pos.ne'
  have hq0 : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hcont_den : ContinuousAt (fun z : ℂ ↦ (q : ℂ) - 1 + z) (β : ℂ) := by fun_prop
  refine one_add_cycleFactor_ne_zero (bk := pottsKernel d q) hd (t := β)
    (π₀ := fun _ ↦ 1 / (q : ℝ))
    (P₀ := Matrix.of fun a b ↦ (if a = b then β else 1) / ((q : ℝ) * ((q : ℝ) - 1 + β)))
    (fun a b ↦ by
      simp only [pottsKernel, Matrix.of_apply]
      split_ifs <;> push_cast <;> rfl)
    (fun a b ↦ by
      simp only [Matrix.of_apply]
      split_ifs <;> positivity)
    (fun _ ↦ by positivity)
    (by simp [Finset.sum_const, nsmul_eq_mul, mul_inv_cancel₀ (by linarith : (q : ℝ) ≠ 0)])
    (by ext a b; simp [eq_comm])
    (fun a ↦ by
      have hsum : (∑ b : Fin q, if a = b then β else (1 : ℝ)) = (q : ℝ) - 1 + β := by
        rw [show (∑ b : Fin q, if a = b then β else (1 : ℝ)) =
            (∑ b : Fin q, if b = a then β - 1 else 0) + ∑ _b : Fin q, (1 : ℝ) by
          rw [← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun b _ ↦ by by_cases h : a = b <;> simp [h, eq_comm]]
        simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Finset.sum_const,
          Finset.card_fin, nsmul_eq_mul, mul_one]; ring
      simp only [Matrix.of_apply, ← Finset.sum_div, hsum]
      field_simp [(by linarith : (q : ℝ) ≠ 0), hden_pos.ne'])
    (fun a b ↦ by
      simp only [pottsKernel]
      by_cases h : a = b
      · simp only [h, ↓reduceIte]
        exact continuousAt_id.div (continuousAt_const.mul hcont_den) (mul_ne_zero hq0 hdenC)
      · simp only [h, ↓reduceIte]
        exact continuousAt_const.div (continuousAt_const.mul hcont_den) (mul_ne_zero hq0 hdenC))
    ((hcont_den.eventually_ne hdenC).mono fun z hz ↦ by
      simp only [pottsKernel_π d (by omega) hz, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul, one_div, mul_inv_cancel₀ hq0])
    (fun _ hκ ↦ potts_nonconstant_eigenvalue_nonpos d hq hβ0 hβ1 hκ) hKS

end SpectralAndB3

end Papers.arxiv_2610_40510
