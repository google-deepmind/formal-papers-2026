module

/-
Source paper attribution: Formalization of: Zejia Chen, Chunyang Wang, and Xinyuan Zhang,
"Zero-freeness for Random Regular Graphs up to the Replica Symmetry Breaking Threshold",
arXiv:2610.40510v2, https://arxiv.org/abs/2610.40510 (author-contributed under the Google CLA and
Apache-2.0).
-/

public import Papers.arxiv_2610_40510.GraphTruncation

/-!
# Zero-Freeness and Polynomial-Time Counting up to the RSB Threshold (Section 1.1 & Section 5)

Unconditionally proves the headline zero-freeness and deterministic polynomial-time approximate
counting results of Zejia Chen, Chunyang Wang, and Xinyuan Zhang, *Zero-freeness for Random
Regular Graphs up to the Replica Symmetry Breaking Threshold* (arXiv:2610.40510v2):

* **Theorem 5.1 (`thm:variational-zero-free`)**: `thm_variational_zero_free_hardcore`,
  `thm_variational_zero_free_potts`, `thm_variational_zero_free_coloring`, and
  `thm_variational_zero_free` (100% unconditional).
* **Theorem 1.2 (`thm:hardcore-zero`)**: `thm_hardcore_zero_free` (100% unconditional).
* **Corollary 1.3 (`cor:hardcore-counting`)**: `cor_hardcore_counting` (100% unconditional).
* **Theorem 1.4 (`thm:potts-zero`)**: `thm_potts_zero_free`, `thm_coloring_zero_free`, and
  `thm_potts_and_coloring_zero_free` (100% unconditional).
* **Corollary 1.5 (`cor:potts-counting`)**: `cor_potts_counting`, `cor_coloring_counting`, and
  `cor_potts_and_coloring_counting` (100% unconditional).
* **Corollary 1.6 (`cor:ising-zero`) & Corollary 1.7 (`cor:ising-counting`)**:
  `cor_ising_zero_free` and `cor_ising_counting` under the cited external literature hypothesis
  `CojaOghlanLoickMezeiSorkin2022IsingHyp`.
-/

public section

namespace Papers.arxiv_2610_40510

open Complex Filter MeasureTheory Metric ProbabilityTheory Set Topology
open scoped BigOperators ENNReal Finset ProbabilityTheory

/-! ### 1. Theorem 5.1 (`thm:variational-zero-free`) — Unconditional Pointwise Zero-Freeness -/

section Theorem5_1

/-- **Theorem 5.1 (`thm:variational-zero-free`, hardcore model)**: for `d ≥ 3` and
`α ∈ (0, 1/2)`, `UniqueVariationalMaximizer` and `StrictKS` unconditionally imply pointwise complex
zero-freeness of `hardcoreZ d G` on a disk `closedBall (α : ℂ) r` w.h.p. -/
theorem thm_variational_zero_free_hardcore {d : ℕ} (hd : 3 ≤ d) {α : ℝ}
    (hα0 : 0 < α) (hαhalf : α < 1 / 2)
    (huniq : UniqueVariationalMaximizer (hardcoreKernel d) d α)
    (hKS : StrictKS (hardcoreKernel d) d α) :
    ∃ r > 0, Tendsto (fun n ↦ (rrgMeasure d n).real
      {G : SimpleGraph (Fin n) | ∀ z ∈ Metric.closedBall (α : ℂ) r, hardcoreZ d G z ≠ 0})
      (admissibleFilter d) (𝓝 1) :=
  variational_zero_free_hardcore hd hα0 hαhalf huniq hKS

/-- **Theorem 5.1 (`thm:variational-zero-free`, antiferromagnetic Potts model)**: for `d ≥ 3`,
`q ≥ 2`, and `β ∈ (0, 1)`, `UniqueVariationalMaximizer` and `StrictKS` unconditionally imply
pointwise complex zero-freeness of `pottsPartitionFn G q` on `closedBall (β : ℂ) r` w.h.p. -/
theorem thm_variational_zero_free_potts {d q : ℕ} (hd : 3 ≤ d) (hq : 2 ≤ q) {β : ℝ}
    (hβ0 : 0 < β) (hβ1 : β < 1)
    (huniq : UniqueVariationalMaximizer (pottsKernel d q) d β)
    (hKS : StrictKS (pottsKernel d q) d β) :
    ∃ r > 0, Tendsto (fun n ↦ (rrgMeasure d n).real
      {G : SimpleGraph (Fin n) | ∀ z ∈ Metric.closedBall (β : ℂ) r, pottsPartitionFn G q z ≠ 0})
      (admissibleFilter d) (𝓝 1) :=
  variational_zero_free_potts hd hq hβ0 hβ1 huniq hKS

/-- **Theorem 5.1 (`thm:variational-zero-free`, proper `q`-coloring / `[0, 1)` Potts model)**:
for `d ≥ 3`, `q ≥ 3`, and `β ∈ [0, 1)`, `UniqueVariationalMaximizer` and `StrictKS` unconditionally
imply pointwise complex zero-freeness of `pottsPartitionFn G q` on `closedBall (β : ℂ) r` w.h.p. -/
theorem thm_variational_zero_free_coloring {d q : ℕ} (hd : 3 ≤ d) (hq : 3 ≤ q) {β : ℝ}
    (hβ0 : 0 ≤ β) (hβ1 : β < 1)
    (huniq : UniqueVariationalMaximizer (pottsKernel d q) d β)
    (hKS : StrictKS (pottsKernel d q) d β) :
    ∃ r > 0, Tendsto (fun n ↦ (rrgMeasure d n).real
      {G : SimpleGraph (Fin n) | ∀ z ∈ Metric.closedBall (β : ℂ) r, pottsPartitionFn G q z ≠ 0})
      (admissibleFilter d) (𝓝 1) :=
  variational_zero_free_coloring hd hq hβ0 hβ1 huniq hKS

/-- **Theorem 5.1 (`thm:variational-zero-free`, unified statement)**: bundles pointwise complex
zero-freeness for the hardcore model (`α ∈ (0, 1/2)`), positive-parameter antiferromagnetic Potts
model (`β ∈ (0, 1)`), and proper `q`-coloring / `[0, 1)` Potts model (`q ≥ 3`, `β ∈ [0, 1)`). -/
theorem thm_variational_zero_free :
    (∀ (d : ℕ), 3 ≤ d → ∀ α : ℝ, 0 < α → α < 1 / 2 →
      UniqueVariationalMaximizer (hardcoreKernel d) d α →
      StrictKS (hardcoreKernel d) d α →
      ∃ r > 0, Tendsto (fun n ↦ (rrgMeasure d n).real
        {G : SimpleGraph (Fin n) | ∀ z ∈ Metric.closedBall (α : ℂ) r, hardcoreZ d G z ≠ 0})
        (admissibleFilter d) (𝓝 1)) ∧
    (∀ (d q : ℕ), 3 ≤ d → 2 ≤ q → ∀ β : ℝ, 0 < β → β < 1 →
      UniqueVariationalMaximizer (pottsKernel d q) d β →
      StrictKS (pottsKernel d q) d β →
      ∃ r > 0, Tendsto (fun n ↦ (rrgMeasure d n).real
        {G : SimpleGraph (Fin n) | ∀ z ∈ Metric.closedBall (β : ℂ) r, pottsPartitionFn G q z ≠ 0})
        (admissibleFilter d) (𝓝 1)) ∧
    (∀ (d q : ℕ), 3 ≤ d → 3 ≤ q → ∀ β : ℝ, 0 ≤ β → β < 1 →
      UniqueVariationalMaximizer (pottsKernel d q) d β →
      StrictKS (pottsKernel d q) d β →
      ∃ r > 0, Tendsto (fun n ↦ (rrgMeasure d n).real
        {G : SimpleGraph (Fin n) | ∀ z ∈ Metric.closedBall (β : ℂ) r, pottsPartitionFn G q z ≠ 0})
        (admissibleFilter d) (𝓝 1)) :=
  ⟨fun _ hd _ hα0 hα2 hUVM hKS ↦ thm_variational_zero_free_hardcore hd hα0 hα2 hUVM hKS,
   fun _ _ hd hq _ hβ0 hβ1 hUVM hKS ↦ thm_variational_zero_free_potts hd hq hβ0 hβ1 hUVM hKS,
   fun _ _ hd hq _ hβ0 hβ1 hUVM hKS ↦ thm_variational_zero_free_coloring hd hq hβ0 hβ1 hUVM hKS⟩

end Theorem5_1

/-! ### 2. Hardcore Model: Theorem 1.2 (`thm:hardcore-zero`) & Corollary 1.3 -/

section HardcoreMainResults

/-- **Theorem 1.2 (`thm:hardcore-zero`)**: for every `d ≥ 3` and `0 < δ < alphaRSB d`, there
exists `η > 0` such that `hardcoreZ d G` has no zeros in the `η`-neighborhood of
`[0, alphaRSB d - δ] ⊆ ℂ` with probability tending to `1` under `rrgMeasure d n`. -/
theorem thm_hardcore_zero_free {d : ℕ} (hd : 3 ≤ d)
    {δ : ℝ} (hδ_pos : 0 < δ) (hδ_lt : δ < alphaRSB d) :
    ∃ η > 0, Tendsto (fun n ↦ (rrgMeasure d n).real
      {G : SimpleGraph (Fin n) |
        ∀ z ∈ complexNbhd (realIccC 0 (alphaRSB d - δ)) η, hardcoreZ d G z ≠ 0})
      (admissibleFilter d) (𝓝 1) :=
  hardcore_zero_free_of_pointwise_variational hd hδ_pos hδ_lt
    fun _ hα0 hα2 hUVM hKS ↦ variational_zero_free_hardcore hd hα0 hα2 hUVM hKS

/-- **Corollary 1.3 (`cor:hardcore-counting`)**: for every `d ≥ 3` and `0 < δ < alphaRSB d`, there
exists a deterministic polynomial-time approximation algorithm (`hardcoreCountAlg`) with uniform
`(η', C, k)` that approximates `hardcoreZ d G α` within `(1 ± ε)` with probability `→ 1` for every
rational `α ∈ (0, alphaRSB d - δ]` and every `ε ∈ (0, 1)`. -/
theorem cor_hardcore_counting {d : ℕ} (hd : 3 ≤ d)
    {δ : ℝ} (hδ_pos : 0 < δ) (hδ_lt : δ < alphaRSB d) :
    ∃ (η' : ℝ) (C k : ℕ), 0 < η' ∧
      ∀ (α : ℚ), 0 < (α : ℝ) → (α : ℝ) ≤ alphaRSB d - δ →
      ∀ ε : ℝ, 0 < ε → ε < 1 →
        (∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
          (∀ u : Fin n, G.degree u ≤ d) →
          ((hardcoreCountAlg d α η' G ε).steps : ℝ) ≤
            (C : ℝ) * (((n + 1 : ℕ) : ℝ) / ε) ^ k) ∧
        Tendsto (fun n ↦ (rrgMeasure d n).real
          {G : SimpleGraph (Fin n) | open scoped Classical in
            (1 - ε) * (hardcoreZ d G ((α : ℝ) : ℂ)).re ≤ (hardcoreCountAlg d α η' G ε).val ∧
            (hardcoreCountAlg d α η' G ε).val ≤
              (1 + ε) * (hardcoreZ d G ((α : ℝ) : ℂ)).re})
          (admissibleFilter d) (𝓝 1) :=
  hardcore_counting_of_pointwise_variational hd hδ_pos hδ_lt
    fun _ hα0 hα2 hUVM hKS ↦ variational_zero_free_hardcore hd hα0 hα2 hUVM hKS

end HardcoreMainResults

/-! ### 3. Antiferromagnetic Potts & Proper `q`-Colorings: Theorem 1.4 & Corollary 1.5 -/

section PottsAndColoringMainResults

/-- **Theorem 1.4(1) (`thm:potts-zero`, antiferromagnetic Potts model)**: for every `d ≥ 3`,
`q ≥ 2`, and `0 < δ < 1 - betaRSB d q`, there exists `η > 0` such that `pottsPartitionFn G q` is
zero-free on `complexNbhd (realIccC (betaRSB d q + δ) 1) η` w.h.p. -/
theorem thm_potts_zero_free {d q : ℕ} (hd : 3 ≤ d) (hq : 2 ≤ q)
    {δ : ℝ} (hδ_pos : 0 < δ) (hδ_lt : δ < 1 - betaRSB d q) :
    ∃ η > 0, Tendsto (fun n ↦ (rrgMeasure d n).real
      {G : SimpleGraph (Fin n) |
        ∀ z ∈ complexNbhd (realIccC (betaRSB d q + δ) 1) η, pottsPartitionFn G q z ≠ 0})
      (admissibleFilter d) (𝓝 1) :=
  potts_zero_free_of_pointwise_variational hd hq hδ_pos hδ_lt
    fun _ hβ0 hβ1 hUVM hKS ↦ variational_zero_free_potts hd hq hβ0 hβ1 hUVM hKS

/-- **Theorem 1.4(2) (`thm:potts-zero`, proper `q`-coloring case)**: for every `d ≥ 3`, `q ≥ 3`,
and `d < dRSB q`, there exists `η > 0` such that `pottsPartitionFn G q` is zero-free on
`complexNbhd (realIccC 0 1) η` (including the proper-coloring endpoint `z = 0`) w.h.p. -/
theorem thm_coloring_zero_free {d q : ℕ} (hd : 3 ≤ d) (hq : 3 ≤ q)
    (hd_lt : ((d : ℝ) : EReal) < dRSB q) :
    ∃ η > 0, Tendsto (fun n ↦ (rrgMeasure d n).real
      {G : SimpleGraph (Fin n) |
        ∀ z ∈ complexNbhd (realIccC 0 1) η, pottsPartitionFn G q z ≠ 0})
      (admissibleFilter d) (𝓝 1) :=
  coloring_zero_free_of_pointwise_variational hd hq hd_lt
    fun _ hβ0 hβ1 hUVM hKS ↦ variational_zero_free_coloring hd hq hβ0 hβ1 hUVM hKS

/-- **Theorem 1.4 (`thm:potts-zero`, combined statement)**: bundles both parts of Theorem 1.4 for
the antiferromagnetic `q`-state Potts model and proper `q`-colorings on random `d`-regular
graphs. -/
theorem thm_potts_and_coloring_zero_free {d q : ℕ} (hd : 3 ≤ d) (hq : 2 ≤ q) :
    (∀ δ : ℝ, 0 < δ → δ < 1 - betaRSB d q →
      ∃ η > 0, Tendsto (fun n ↦ (rrgMeasure d n).real
        {G : SimpleGraph (Fin n) |
          ∀ z ∈ complexNbhd (realIccC (betaRSB d q + δ) 1) η, pottsPartitionFn G q z ≠ 0})
        (admissibleFilter d) (𝓝 1)) ∧
    (3 ≤ q → ((d : ℝ) : EReal) < dRSB q →
      ∃ η > 0, Tendsto (fun n ↦ (rrgMeasure d n).real
        {G : SimpleGraph (Fin n) |
          ∀ z ∈ complexNbhd (realIccC 0 1) η, pottsPartitionFn G q z ≠ 0})
        (admissibleFilter d) (𝓝 1)) :=
  ⟨fun _ hδ_pos hδ_lt ↦ thm_potts_zero_free hd hq hδ_pos hδ_lt,
   fun hq3 hd_lt ↦ thm_coloring_zero_free hd hq3 hd_lt⟩

/-- **Corollary 1.5(1) (`cor:potts-counting`, antiferromagnetic Potts model)**: deterministic
polynomial-time approximation algorithm (`pottsCountAlg`) for all rational
`β ∈ [betaRSB d q + δ, 1]`, succeeding w.h.p. under `rrgMeasure d n`. -/
theorem cor_potts_counting {d q : ℕ} (hd : 3 ≤ d) (hq : 2 ≤ q)
    {δ : ℝ} (hδ_pos : 0 < δ) (hδ_lt : δ < 1 - betaRSB d q) :
    ∃ (η : ℝ) (C k : ℕ), 0 < η ∧
      ∀ (β : ℚ), betaRSB d q + δ ≤ (β : ℝ) → (β : ℝ) ≤ 1 →
      ∀ ε : ℝ, 0 < ε → ε < 1 →
        (∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
          (∀ u : Fin n, G.degree u ≤ d) →
          ((pottsCountAlg d q β η G ε).steps : ℝ) ≤
            (C : ℝ) * (((n + 1 : ℕ) : ℝ) / ε) ^ k) ∧
        Tendsto (fun n ↦ (rrgMeasure d n).real
          {G : SimpleGraph (Fin n) | open scoped Classical in
            (1 - ε) * (pottsPartitionFn G q ((β : ℝ) : ℂ)).re ≤
              (pottsCountAlg d q β η G ε).val ∧
            (pottsCountAlg d q β η G ε).val ≤
              (1 + ε) * (pottsPartitionFn G q ((β : ℝ) : ℂ)).re})
          (admissibleFilter d) (𝓝 1) :=
  potts_counting_of_pointwise_variational hd hq hδ_pos hδ_lt
    fun _ hβ0 hβ1 hUVM hKS ↦ variational_zero_free_potts hd hq hβ0 hβ1 hUVM hKS

/-- **Corollary 1.5(2) (`cor:potts-counting`, proper `q`-coloring case)**: deterministic
polynomial-time approximation algorithm (`pottsCountAlg`) for all rational `β ∈ [0, 1]` (in
particular counting proper `q`-colorings at `β = 0`), succeeding w.h.p. when `d < dRSB q`. -/
theorem cor_coloring_counting {d q : ℕ} (hd : 3 ≤ d) (hq : 3 ≤ q)
    (hd_lt : ((d : ℝ) : EReal) < dRSB q) :
    ∃ (η : ℝ) (C k : ℕ), 0 < η ∧
      ∀ (β : ℚ), 0 ≤ (β : ℝ) → (β : ℝ) ≤ 1 →
      ∀ ε : ℝ, 0 < ε → ε < 1 →
        (∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
          (∀ u : Fin n, G.degree u ≤ d) →
          ((pottsCountAlg d q β η G ε).steps : ℝ) ≤
            (C : ℝ) * (((n + 1 : ℕ) : ℝ) / ε) ^ k) ∧
        Tendsto (fun n ↦ (rrgMeasure d n).real
          {G : SimpleGraph (Fin n) | open scoped Classical in
            (1 - ε) * (pottsPartitionFn G q ((β : ℝ) : ℂ)).re ≤
              (pottsCountAlg d q β η G ε).val ∧
            (pottsCountAlg d q β η G ε).val ≤
              (1 + ε) * (pottsPartitionFn G q ((β : ℝ) : ℂ)).re})
          (admissibleFilter d) (𝓝 1) :=
  coloring_counting_of_pointwise_variational hd hq hd_lt
    fun _ hβ0 hβ1 hUVM hKS ↦ variational_zero_free_coloring hd hq hβ0 hβ1 hUVM hKS

/-- **Corollary 1.5 (`cor:potts-counting`, combined statement)**: bundles both parts of
Corollary 1.5 for the antiferromagnetic Potts model and proper `q`-colorings. -/
theorem cor_potts_and_coloring_counting {d q : ℕ} (hd : 3 ≤ d) (hq : 2 ≤ q) :
    (∀ δ : ℝ, 0 < δ → δ < 1 - betaRSB d q →
      ∃ (η : ℝ) (C k : ℕ), 0 < η ∧
        ∀ (β : ℚ), betaRSB d q + δ ≤ (β : ℝ) → (β : ℝ) ≤ 1 →
        ∀ ε : ℝ, 0 < ε → ε < 1 →
          (∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
            (∀ u : Fin n, G.degree u ≤ d) →
            ((pottsCountAlg d q β η G ε).steps : ℝ) ≤
              (C : ℝ) * (((n + 1 : ℕ) : ℝ) / ε) ^ k) ∧
          Tendsto (fun n ↦ (rrgMeasure d n).real
            {G : SimpleGraph (Fin n) | open scoped Classical in
              (1 - ε) * (pottsPartitionFn G q ((β : ℝ) : ℂ)).re ≤
                (pottsCountAlg d q β η G ε).val ∧
              (pottsCountAlg d q β η G ε).val ≤
                (1 + ε) * (pottsPartitionFn G q ((β : ℝ) : ℂ)).re})
            (admissibleFilter d) (𝓝 1)) ∧
    (3 ≤ q → ((d : ℝ) : EReal) < dRSB q →
      ∃ (η : ℝ) (C k : ℕ), 0 < η ∧
        ∀ (β : ℚ), 0 ≤ (β : ℝ) → (β : ℝ) ≤ 1 →
        ∀ ε : ℝ, 0 < ε → ε < 1 →
          (∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
            (∀ u : Fin n, G.degree u ≤ d) →
            ((pottsCountAlg d q β η G ε).steps : ℝ) ≤
              (C : ℝ) * (((n + 1 : ℕ) : ℝ) / ε) ^ k) ∧
          Tendsto (fun n ↦ (rrgMeasure d n).real
            {G : SimpleGraph (Fin n) | open scoped Classical in
              (1 - ε) * (pottsPartitionFn G q ((β : ℝ) : ℂ)).re ≤
                (pottsCountAlg d q β η G ε).val ∧
              (pottsCountAlg d q β η G ε).val ≤
                (1 + ε) * (pottsPartitionFn G q ((β : ℝ) : ℂ)).re})
            (admissibleFilter d) (𝓝 1)) :=
  ⟨fun _ hδ_pos hδ_lt ↦ cor_potts_counting hd hq hδ_pos hδ_lt,
   fun hq3 hd_lt ↦ cor_coloring_counting hd hq3 hd_lt⟩

end PottsAndColoringMainResults

/-! ### 4. Antiferromagnetic Ising Model: Corollary 1.6 & Corollary 1.7 -/

section IsingMainResults

/-- **Corollary 1.6 (`cor:ising-zero`)**: under the cited external literature input
`CojaOghlanLoickMezeiSorkin2022IsingHyp` identifying `betaRSB d 2 = (√(d-1) - 1) / (√(d-1) + 1)`,
the antiferromagnetic Ising partition function `isingPartitionFn G` is w.h.p. zero-free on a
complex neighborhood of `[(√(d-1) - 1)/(√(d-1) + 1) + δ, 1]`. -/
theorem cor_ising_zero_free {d : ℕ} (hd : 3 ≤ d)
    (hIsing : CojaOghlanLoickMezeiSorkin2022IsingHyp)
    {δ : ℝ} (hδ_pos : 0 < δ) (hδ_lt : δ < 2 / (Real.sqrt ((d : ℝ) - 1) + 1)) :
    ∃ η > 0, Tendsto (fun n ↦ (rrgMeasure d n).real
      {G : SimpleGraph (Fin n) |
        ∀ z ∈ complexNbhd (realIccC
          ((Real.sqrt ((d : ℝ) - 1) - 1) / (Real.sqrt ((d : ℝ) - 1) + 1) + δ) 1) η,
          isingPartitionFn G z ≠ 0})
      (admissibleFilter d) (𝓝 1) :=
  ising_zero_free_of_pointwise_variational hd hIsing hδ_pos hδ_lt
    fun _ hβ0 hβ1 hUVM hKS ↦ variational_zero_free_potts hd (le_refl 2) hβ0 hβ1 hUVM hKS

/-- **Corollary 1.7 (`cor:ising-counting`)**: under the cited external literature input
`CojaOghlanLoickMezeiSorkin2022IsingHyp`, gives a deterministic polynomial-time approximation
algorithm (`pottsCountAlg d 2`) for `isingPartitionFn G β` succeeding w.h.p. for all rational
`β ∈ [(√(d-1) - 1)/(√(d-1) + 1) + δ, 1]`. -/
theorem cor_ising_counting {d : ℕ} (hd : 3 ≤ d)
    (hIsing : CojaOghlanLoickMezeiSorkin2022IsingHyp)
    {δ : ℝ} (hδ_pos : 0 < δ) (hδ_lt : δ < 2 / (Real.sqrt ((d : ℝ) - 1) + 1)) :
    ∃ (η : ℝ) (C k : ℕ), 0 < η ∧
      ∀ (β : ℚ),
        (Real.sqrt ((d : ℝ) - 1) - 1) / (Real.sqrt ((d : ℝ) - 1) + 1) + δ ≤ (β : ℝ) →
        (β : ℝ) ≤ 1 → ∀ ε : ℝ, 0 < ε → ε < 1 →
          (∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
            (∀ u : Fin n, G.degree u ≤ d) →
            ((pottsCountAlg d 2 β η G ε).steps : ℝ) ≤
              (C : ℝ) * (((n + 1 : ℕ) : ℝ) / ε) ^ k) ∧
          Tendsto (fun n ↦ (rrgMeasure d n).real
            {G : SimpleGraph (Fin n) | open scoped Classical in
              (1 - ε) * (isingPartitionFn G ((β : ℝ) : ℂ)).re ≤
                (pottsCountAlg d 2 β η G ε).val ∧
              (pottsCountAlg d 2 β η G ε).val ≤
                (1 + ε) * (isingPartitionFn G ((β : ℝ) : ℂ)).re})
            (admissibleFilter d) (𝓝 1) :=
  ising_counting_of_pointwise_variational hd hIsing hδ_pos hδ_lt
    fun _ hβ0 hβ1 hUVM hKS ↦ variational_zero_free_potts hd (le_refl 2) hβ0 hβ1 hUVM hKS

end IsingMainResults

end Papers.arxiv_2610_40510
