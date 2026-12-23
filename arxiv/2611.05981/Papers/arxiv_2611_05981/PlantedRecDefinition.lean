module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chunyang Wang, Yitong Yin, Yixiao Yu, Yiyao
   Zhang, "Single-Variable Connectivity in Random $k$-SAT", arXiv:2611.05981 (v1),
   https://arxiv.org/abs/2611.05981. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/
/- Released under Apache 2.0 license as described in the file LICENSE. -/

public import Papers.arxiv_2611_05981.WeakSignal
public import Papers.arxiv_2611_05981.UpdateWeighted

/-!
# Definition 4.1 for arbitrary input distributions
-/

namespace Papers.arxiv_2611_05981.PlantedRec

public section

noncomputable section

open Real Filter MeasureTheory Pinning Weak
open scoped Topology ENNReal

open TreeUpdate Ordinary Comparison

/-- Average against the normalized planted density at a given auxiliary degree. -/
@[expose] def directAt (μ : ProbabilityMeasure BitProb) (d : ℕ) (L : ℝ)
    (φ : BitProb → ℝ) (N : ℕ) :=
  E (iid (literals d) N) fun s ↦
    mean (replicas (Fin (N * d)) μ) fun x ↦
      exp L / 2 * normalizer (rows N d ℝ (Subtype.val ∘ x)) s *
        φ (clamp (posterior (rows N d ℝ (Subtype.val ∘ x)) s))

/-- One-step planted posterior test, including the ordinary Poisson degree draw. -/
@[expose] def direct (μ : ProbabilityMeasure BitProb) (d : ℕ) (L : ℝ)
    (φ : BitProb → ℝ) :=
  ∑' N, pois (rate d L) N * directAt μ d L φ N

/-- A function of the two root weights. -/
abbrev Score := ℝ × ℝ → ℝ

/-- Lift a test of the marginal to its value times the acceptance probability. -/
@[expose] def probe (ψ : BitProb → ℝ) (w : ℝ × ℝ) :=
  (w.1 + w.2) / 2 * ψ (clamp (w.2 / (w.1 + w.2)))

/-- Add a clause with product probability `q`, averaging over its root sign. -/
@[expose] def move (f : Score) (w : ℝ × ℝ) (q : BitProb) :=
  (f ((1 - (q : ℝ)) * w.1, w.2) + f (w.1, (1 - (q : ℝ)) * w.2)) / 2

/-- Unnormalized integral over one reference clause. -/
@[expose] def refOp (ν : Measure BitProb) (f : Score) (w : ℝ × ℝ) :=
  4 * ∫ q, move f w q ∂ν

/-- The reference-clause form of the soft-field update. Here `ν` is the pushforward
of the measure weighted by the hyperbolic cosine, in bit coordinates. -/
@[expose] def reference (β : ℝ) (ν : Measure BitProb) (ψ : BitProb → ℝ) :=
  β * exp (-2 * ν.real Set.univ) *
    ∑' n : ℕ, (refOp ν)^[n] (probe ψ) (1, 1) / n.factorial

end

end

end Papers.arxiv_2611_05981.PlantedRec
