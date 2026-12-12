/-
Copyright (c) 2026 the Omega Institute and Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2611_30220.SharpGuessingEquality
public import Papers.arxiv_2611_30220.ErrorCurveInverse
public import Papers.arxiv_2611_30220.UniformErrorEndpoint
public import Papers.arxiv_2611_30220.ZeroConditional

/-!
# Theorem 1: the sharp guessing bound and its inverse

Adapted from the author's Lean companion to arXiv:2611.30220v1 and the Omega Institute's
Apache-2.0 subentropy library.
-/

public section

noncomputable section

namespace Papers.arxiv_2611_30220.Measurement

open Matrix MeasureTheory Set Representations ClassicalCurve Pinching Quadratic
open scoped BigOperators ComplexOrder MatrixOrder

open Filter
open scoped Topology

variable {X B : Type*} [Fintype X] [DecidableEq X] [Fintype B] [DecidableEq B]

/-- Optimal errors attained on these spaces at a prescribed conditional subentropy. -/
@[expose] def errorsAt (X B : Type*) [Fintype X] [DecidableEq X] [Fintype B] [DecidableEq B]
    (q : ℝ) : Set ℝ :=
  {r | ∃ (w : X → ℝ) (σ : X → Matrix B B ℂ), w ∈ Set.range (simplexCoordinates X) ∧
    (∀ x, (σ x).PosSemidef ∧ (σ x).trace = 1) ∧ conditionalQ (signalBlocks w σ) = q ∧
    1 - guessingProbability (signalBlocks w σ) = r}

/-- An upper bound by the error curve yields the corresponding lower bound on error. -/
theorem inverse_le_error (m : ℕ) {q e : ℝ} (hq : q ∈ curveRange m)
    (he : e ∈ Icc 0 (uniformError m)) (hb : q ≤ phi m e) : phiInverse m q hq ≤ e := by
  by_contra! h
  have hlt := phi_strictMono m he (phiInverse_mem m q hq) h
  rw [phi_phiInverse] at hlt
  exact hlt.not_ge hb

/-- The inverse is the minimum achievable error at each value of subentropy in the range. -/
theorem inverse_isLeast [Nonempty B] (m : ℕ) (hn : Fintype.card X = m + 2)
    (q : ℝ) (hq : q ∈ curveRange m) :
    IsLeast (errorsAt X B q) (phiInverse m q hq) := by
  obtain ⟨w, σ, hw, hσ, he, hv⟩ :=
    curve_attainable (B := B) m hn (phiInverse m q hq) (phiInverse_mem m q hq)
  refine ⟨⟨w, σ, hw, hσ, hv.trans (phi_phiInverse m q hq), he⟩, ?_⟩
  rintro _ ⟨p, ρ, hp, hρ, rfl, rfl⟩
  exact inverse_le_error m hq (optimal_error_range m hn p hp ρ hρ)
    (optimal_discrimination_bound m hn p hp ρ hρ).2.1

/-- No smaller constant bounds conditional subentropy by a multiple of optimal error,
even with both the label space and the signal dimension fixed. -/
theorem optimal_linear_coefficient [Nonempty B] (m : ℕ) (hn : Fintype.card X = m + 2) (c : ℝ) :
    (∀ (w : X → ℝ) (σ : X → Matrix B B ℂ), w ∈ Set.range (simplexCoordinates X) →
      (∀ x, (σ x).PosSemidef ∧ (σ x).trace = 1) →
      conditionalQ (signalBlocks w σ) ≤ c * (1 - guessingProbability (signalBlocks w σ))) ↔
      1 ≤ c := by
  constructor
  · intro hall
    by_contra! hc
    have hr : 0 < uniformError m := by
      unfold uniformError
      exact sub_pos.mpr ((div_lt_one (by positivity)).2 (by norm_cast; omega))
    have hnear : ∀ᶠ r : ℝ in 𝓝[>] 0, r ∈ Ioo (0 : ℝ) (uniformError m) :=
      Ioo_mem_nhdsGT_of_mem ⟨le_rfl, hr⟩
    have hquot : ∀ᶠ r : ℝ in 𝓝[>] 0, c < phi m r / r :=
      (phi_div_error_tendsto_one m).eventually (Ioi_mem_nhds hc)
    obtain ⟨r, her, hlt⟩ := (hnear.and hquot).exists
    obtain ⟨w, σ, hw, hσ, he, hq⟩ := curve_attainable (B := B) m hn r ⟨her.1.le, her.2.le⟩
    have h := hall w σ hw hσ
    rw [he, hq] at h
    exact h.not_gt ((lt_div_iff₀ her.1).mp hlt)
  · intro hc w σ hw hσ
    obtain ⟨_, hqLePhi, hphiLeError, _⟩ := optimal_discrimination_bound m hn w hw σ hσ
    exact (hqLePhi.trans hphiLeError).trans (le_mul_of_one_le_left
      (optimal_error_range m hn w hw σ hσ).1 hc)

/-- The clauses of Theorem 1 and the optimal inverse bound following it, for `n = m + 2`. -/
structure SharpGuessingConclusion (m : ℕ) (p : X → ℝ) (ρ : X → Matrix B B ℂ) (e q : ℝ) : Prop where
  error_range : e ∈ Icc 0 (uniformError m)
  bounds : 0 ≤ q ∧ q ≤ phi m e ∧ phi m e ≤ e ∧
    e ≤ -Real.log (guessingProbability (signalBlocks p ρ))
  attainable : ∀ r ∈ Icc 0 (uniformError m), ∃ (w : X → ℝ) (σ : X → Matrix B B ℂ),
    w ∈ Set.range (simplexCoordinates X) ∧ (∀ x, (σ x).PosSemidef ∧ (σ x).trace = 1) ∧
    1 - guessingProbability (signalBlocks w σ) = r ∧ conditionalQ (signalBlocks w σ) = phi m r
  positive_equality : 0 < e → (q = phi m e ↔ extremalPure m p ρ e)
  zero_conditional : q = 0 ↔ e = 0
  zero_error : e = 0 ↔ orthogonalSupports p ρ
  strict_tangent : 0 < e → phi m e < e
  optimal_coefficient : ∀ c : ℝ,
    (∀ (w : X → ℝ) (σ : X → Matrix B B ℂ), w ∈ Set.range (simplexCoordinates X) →
      (∀ x, (σ x).PosSemidef ∧ (σ x).trace = 1) →
      conditionalQ (signalBlocks w σ) ≤ c * (1 - guessingProbability (signalBlocks w σ))) ↔ 1 ≤ c
  increasing : StrictMonoOn (phi m) (Icc 0 (uniformError m))
  upper_endpoint : phi m (uniformError m) = Real.log (m + 2 : ℕ) - (harmonic (m + 2) : ℝ) + 1
  subentropy_range : q ∈ curveRange m
  inverse_bound : phiInverse m q subentropy_range ≤ e
  inverse_equality : phiInverse m q subentropy_range = e ↔ q = phi m e
  optimal_inverse : ∀ s (hs : s ∈ curveRange m), IsLeast (errorsAt X B s) (phiInverse m s hs)

/-- Theorem 1 for an arbitrary finite normalized ensemble, including the one-label case. -/
theorem sharp_guessing_bound (p : X → ℝ)
    (hp : p ∈ Set.range (simplexCoordinates X)) (ρ : X → Matrix B B ℂ)
    (hρ : ∀ x, (ρ x).PosSemidef ∧ (ρ x).trace = 1) :
    let n := Fintype.card X
    let A := signalBlocks p ρ
    let e := 1 - guessingProbability A
    let q := conditionalQ A
    (2 ≤ n → SharpGuessingConclusion (n - 2) p ρ e q) ∧ (n = 1 → e = 0 ∧ q = 0) := by
  let A := signalBlocks p ρ
  have hz := corollary_seven p hp ρ hρ
  have he0 : 1 - guessingProbability A = 0 ↔ guessingProbability A = 1 := sub_eq_zero.trans eq_comm
  constructor
  · intro hn
    let m := Fintype.card X - 2
    have hcard : Fintype.card X = m + 2 := by dsimp [m]; omega
    have hX : Nonempty X := Fintype.card_pos_iff.mp (by omega)
    have : Nonempty B := by
      by_contra! he
      have : IsEmpty B := he
      have ht := (hρ (Classical.choice hX)).2
      simp [Matrix.trace] at ht
    have hr := optimal_error_range m hcard p hp ρ hρ
    have hb := optimal_discrimination_bound m hcard p hp ρ hρ
    have hq : conditionalQ A ∈ curveRange m :=
      ⟨hb.1, hb.2.1.trans (phi_maps_to_curveRange m hr).2⟩
    refine {
      error_range := hr
      bounds := hb
      attainable := curve_attainable m hcard
      positive_equality := positive_equality_iff m hcard p hp ρ hρ
      zero_conditional := hz.1.trans he0.symm
      zero_error := he0.trans hz.2.1
      strict_tangent := fun h ↦ phi_lt_error m h (hr.2.trans (uniformError_mem m).2)
      optimal_coefficient := optimal_linear_coefficient m hcard
      increasing := phi_strictMono m
      upper_endpoint := phi_uniform_endpoint m
      subentropy_range := hq
      inverse_bound := inverse_le_error m hq hr hb.2.1
      inverse_equality := ?_
      optimal_inverse := inverse_isLeast m hcard }
    constructor
    · intro h
      exact (phi_phiInverse m _ hq).symm.trans (congrArg (phi m) h)
    · intro h
      exact phi_preimage_unique m (phiInverse_mem m _ hq) hr ((phi_phiInverse m _ hq).trans h)
  · intro hn
    have ho : orthogonalSupports p ρ := fun x y hxy ↦
      (hxy (Fintype.card_le_one_iff.mp hn.le x y)).elim
    have h := hz.2.1.mpr ho
    exact ⟨he0.mpr h, hz.1.mpr h⟩

end Papers.arxiv_2611_30220.Measurement
