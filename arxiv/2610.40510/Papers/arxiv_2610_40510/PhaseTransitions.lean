module
/- Source paper attribution: Formalization of: Zejia Chen, Chunyang Wang, and Xinyuan Zhang,
"Zero-freeness for Random Regular Graphs up to the Replica Symmetry Breaking Threshold",
arXiv:2610.40510v2, https://arxiv.org/abs/2610.40510 (author-contributed under the Google CLA and
Apache-2.0). -/

public import Papers.arxiv_2610_40510.PhaseTransitionsCore
public import Papers.arxiv_2610_40510.HardColoringEntropy
public import Papers.arxiv_2610_40510.GraphTruncation

/-!
# Charting the Replica-Symmetric Phase: Theorems 4.1, 4.2, 4.3, Remark 4.4, and Theorem 1.8

Top-level phase-transition assembly for Section 4 and Section 1.1.2 of Chen–Wang–Zhang,
*Zero-freeness for Random Regular Graphs up to the Replica Symmetry Breaking Threshold*
(arXiv:2610.40510v2), discharging all variational-to-geometric converse arrows (via
`GraphTruncation`) and the hard-coloring geometric-to-thermodynamic arrow (via
`HardColoringEntropy`) into `PhaseTransitionsCore`:

- **Theorem 4.1 (`thm_hardcore_three_characterizations`,
  `thm_hardcore_three_characterizations_with_asymptotic`)**: equivalence of geometric,
  variational, and thermodynamic replica symmetry (plus quenched free-energy limit and Eq. (2)
  asymptotic) for the hardcore model across `α_RSB(d) ∈ (0, 1/2)`.
- **Theorem 4.2 (`thm_potts_three_characterizations`, `thm_ising_three_characterizations`)**:
  equivalence of all three notions (plus quenched free-energy limit) for the antiferromagnetic
  Potts model across `β_RSB(d, q) ∈ [0, 1)` (including `β = 1`), and the exact Ising (`q = 2`)
  Kesten–Stigum specialization.
- **Theorem 4.3 (`thm_coloring_three_characterizations`,
  `thm_coloring_three_characterizations_with_asymptotic`,
  `coloring_cond_quenched_free_energy_of_lt_dRSB`)**: equivalence of all three notions (plus
  whp `q`-colorability, conditional quenched free energy, and Eq. (3) asymptotic) for proper
  `q`-colorings across `d_RSB(q) ∈ [3, ∞)`.
- **Remark 4.4 (`rem_hardcore_zero_free_sharpness`, `rem_potts_zero_free_sharpness`,
  `rem_ising_zero_free_sharpness`)**: sharpness of the complex zero-free regions across
  `α_RSB(d)`, `β_RSB(d, q) > 0`, and the Ising Kesten–Stigum threshold.
- **Theorem 1.8 (`thm_charting_replica_symmetric_phase`)**: unified charting bundle across all
  three models.
-/

public section

namespace Papers.arxiv_2610_40510

open MeasureTheory ProbabilityTheory Filter Topology Set

/-! ### 1. Theorem 4.1: Hardcore Model -/

/-- **Theorem 4.1 (`thm:hardcore-three-characterizations`)** at fixed `d ≥ 3`:
given `LelargeOulamara2018Hyp`, `α_RSB(d) ∈ (0, 1/2)` separates the replica-symmetric phase
`(0, α_RSB(d))` (where geometric, variational, and thermodynamic RS and the quenched free-energy
identity all hold) from the RSB phase `(α_RSB(d), 1/2)` (where all four fail with a strict
free-energy gap), all four are pairwise equivalent away from `α_RSB(d)`, and no zero-free disk
extends across `α_RSB(d)`. -/
theorem thm_hardcore_three_characterizations (hLO : LelargeOulamara2018Hyp)
    {d : ℕ} (hd : 3 ≤ d) :
    (0 < alphaRSB d ∧ alphaRSB d < 1 / 2) ∧
      (∀ α : ℝ, 0 < α → α < alphaRSB d →
        IsReplicaSymmetric (hardcoreKernel d) d α ∧
        IsVariationalRS (hardcoreKernel d) (d : ℝ) α ∧
        IsThermoRS (hardcoreKernel d) d α ∧
        Tendsto (fun n : ℕ => (1 / (n : ℝ)) *
            ∫ G, Real.log (hardcoreZ d G (α : ℂ)).re ∂rrgMeasure d n)
          (admissibleFilter d) (𝓝 (hardcorePhi d (α : ℂ)).re)) ∧
      (∀ α : ℝ, alphaRSB d < α → α < 1 / 2 →
        ¬ IsReplicaSymmetric (hardcoreKernel d) d α ∧
        ¬ IsVariationalRS (hardcoreKernel d) (d : ℝ) α ∧
        ¬ IsThermoRS (hardcoreKernel d) d α ∧
        ¬ Tendsto (fun n : ℕ => (1 / (n : ℝ)) *
            ∫ G, Real.log (hardcoreZ d G (α : ℂ)).re ∂rrgMeasure d n)
          (admissibleFilter d) (𝓝 (hardcorePhi d (α : ℂ)).re) ∧
        (∃ ε > 0,
          Tendsto (fun n => (rrgMeasure d n).real {G : SimpleGraph (Fin n) |
            Real.log (hardcoreZ d G (α : ℂ)).re / (n : ℝ) ≤ (hardcorePhi d (α : ℂ)).re - ε})
            (admissibleFilter d) (𝓝 1) ∧
          ∀ᶠ (n : ℕ) in admissibleFilter d,
            (1 / (n : ℝ)) * ∫ G, Real.log (hardcoreZ d G (α : ℂ)).re ∂rrgMeasure d n ≤
              (hardcorePhi d (α : ℂ)).re - ε)) ∧
      (∀ α : ℝ, 0 < α → α < 1 / 2 → α ≠ alphaRSB d →
        (IsReplicaSymmetric (hardcoreKernel d) d α ↔
          IsVariationalRS (hardcoreKernel d) (d : ℝ) α) ∧
        (IsVariationalRS (hardcoreKernel d) (d : ℝ) α ↔
          IsThermoRS (hardcoreKernel d) d α) ∧
        (IsThermoRS (hardcoreKernel d) d α ↔
          Tendsto (fun n : ℕ => (1 / (n : ℝ)) *
              ∫ G, Real.log (hardcoreZ d G (α : ℂ)).re ∂rrgMeasure d n)
            (admissibleFilter d) (𝓝 (hardcorePhi d (α : ℂ)).re))) ∧
      (∀ r : ℝ, 0 < r →
        Tendsto (fun n => (rrgMeasure d n).real
            {G : SimpleGraph (Fin n) |
              ∀ z ∈ Metric.ball (alphaRSB d : ℂ) r, hardcoreZ d G z ≠ 0})
          (admissibleFilter d) (𝓝 0)) :=
  hardcore_three_characterizations_of_converse hLO hd
    (fun _ hα0 hα => (hardcore_rs_of_lt_alphaRSB hd hα0 hα).1)

/-- Full **Theorem 4.1 (`thm:hardcore-three-characterizations`)** across all `d ≥ 3` including
the Eq. (2) asymptotic expansion of `d * α_RSB(d)`. -/
theorem thm_hardcore_three_characterizations_with_asymptotic
    (hLO : LelargeOulamara2018Hyp) (hGH : GerencserHarangi2025Hyp) :
    (∀ d : ℕ, 3 ≤ d →
      (0 < alphaRSB d ∧ alphaRSB d < 1 / 2) ∧
      (∀ α : ℝ, 0 < α → α < alphaRSB d →
        IsReplicaSymmetric (hardcoreKernel d) d α ∧
        IsVariationalRS (hardcoreKernel d) (d : ℝ) α ∧
        IsThermoRS (hardcoreKernel d) d α ∧
        Tendsto (fun n : ℕ => (1 / (n : ℝ)) *
            ∫ G, Real.log (hardcoreZ d G (α : ℂ)).re ∂rrgMeasure d n)
          (admissibleFilter d) (𝓝 (hardcorePhi d (α : ℂ)).re)) ∧
      (∀ α : ℝ, alphaRSB d < α → α < 1 / 2 →
        ¬ IsReplicaSymmetric (hardcoreKernel d) d α ∧
        ¬ IsVariationalRS (hardcoreKernel d) (d : ℝ) α ∧
        ¬ IsThermoRS (hardcoreKernel d) d α ∧
        ¬ Tendsto (fun n : ℕ => (1 / (n : ℝ)) *
            ∫ G, Real.log (hardcoreZ d G (α : ℂ)).re ∂rrgMeasure d n)
          (admissibleFilter d) (𝓝 (hardcorePhi d (α : ℂ)).re)) ∧
      (∀ r : ℝ, 0 < r →
        Tendsto (fun n => (rrgMeasure d n).real
            {G : SimpleGraph (Fin n) |
              ∀ z ∈ Metric.ball (alphaRSB d : ℂ) r, hardcoreZ d G z ≠ 0})
          (admissibleFilter d) (𝓝 0))) ∧
    Tendsto (fun d : ℕ => (d : ℝ) * alphaRSB d -
      (2 * Real.log (d : ℝ) - 2 * Real.log (Real.log (d : ℝ)) + 2 - 2 * Real.log 2))
      atTop (𝓝 0) :=
  hardcore_three_characterizations_with_asymptotic_of_converse hLO hGH
    (fun _ hd _ hα0 hα => (hardcore_rs_of_lt_alphaRSB hd hα0 hα).1)

/-! ### 2. Theorem 4.2: Antiferromagnetic Potts & Ising Models -/

/-- **Theorem 4.2 (`thm:potts-three-characterizations`)** at fixed `d ≥ 3, q ≥ 2`:
given `CojaOghlanPerkins2019Hyp` and `CojaOghlanBipartitePottsHyp`, `β_RSB(d, q) ∈ [0, 1)`
separates the RS phase `(β_RSB(d, q), 1]` (including `β = 1`) from the RSB phase
`(0, β_RSB(d, q))`, all four characterizations are pairwise equivalent away from `β_RSB(d, q)`,
and whenever `β_RSB(d, q) > 0` no zero-free disk extends across `β_RSB(d, q)`. -/
theorem thm_potts_three_characterizations (hCP : CojaOghlanPerkins2019Hyp)
    (hCKPZ : CojaOghlanBipartitePottsHyp) {d q : ℕ} (hd : 3 ≤ d) (hq : 2 ≤ q) :
    (0 ≤ betaRSB d q ∧ betaRSB d q < 1) ∧
      (∀ β : ℝ, betaRSB d q < β → β ≤ 1 →
        IsReplicaSymmetric (pottsKernel d q) d β ∧
        IsVariationalRS (pottsKernel d q) (d : ℝ) β ∧
        IsThermoRS (pottsKernel d q) d β ∧
        Tendsto (fun n : ℕ => (1 / (n : ℝ)) *
            ∫ G, Real.log (pottsPartitionFn G q (β : ℂ)).re ∂rrgMeasure d n)
          (admissibleFilter d) (𝓝 (pottsPhi d q (β : ℂ)).re)) ∧
      (∀ β : ℝ, 0 < β → β < betaRSB d q →
        ¬ IsReplicaSymmetric (pottsKernel d q) d β ∧
        ¬ IsVariationalRS (pottsKernel d q) (d : ℝ) β ∧
        ¬ IsThermoRS (pottsKernel d q) d β ∧
        ¬ Tendsto (fun n : ℕ => (1 / (n : ℝ)) *
            ∫ G, Real.log (pottsPartitionFn G q (β : ℂ)).re ∂rrgMeasure d n)
          (admissibleFilter d) (𝓝 (pottsPhi d q (β : ℂ)).re) ∧
        (∃ ε > 0,
          Tendsto (fun n => (rrgMeasure d n).real {G : SimpleGraph (Fin n) |
            Real.log (pottsPartitionFn G q (β : ℂ)).re / (n : ℝ) ≤
              (pottsPhi d q (β : ℂ)).re - ε})
            (admissibleFilter d) (𝓝 1) ∧
          ∀ᶠ (n : ℕ) in admissibleFilter d,
            (1 / (n : ℝ)) * ∫ G, Real.log (pottsPartitionFn G q (β : ℂ)).re ∂rrgMeasure d n ≤
              (pottsPhi d q (β : ℂ)).re - ε)) ∧
      (∀ β : ℝ, 0 < β → β ≤ 1 → β ≠ betaRSB d q →
        (IsReplicaSymmetric (pottsKernel d q) d β ↔
          IsVariationalRS (pottsKernel d q) (d : ℝ) β) ∧
        (IsVariationalRS (pottsKernel d q) (d : ℝ) β ↔
          IsThermoRS (pottsKernel d q) d β) ∧
        (IsThermoRS (pottsKernel d q) d β ↔
          Tendsto (fun n : ℕ => (1 / (n : ℝ)) *
              ∫ G, Real.log (pottsPartitionFn G q (β : ℂ)).re ∂rrgMeasure d n)
            (admissibleFilter d) (𝓝 (pottsPhi d q (β : ℂ)).re))) ∧
      (0 < betaRSB d q → ∀ r : ℝ, 0 < r →
        Tendsto (fun n => (rrgMeasure d n).real
            {G : SimpleGraph (Fin n) |
              ∀ z ∈ Metric.ball (betaRSB d q : ℂ) r, pottsPartitionFn G q z ≠ 0})
          (admissibleFilter d) (𝓝 0)) :=
  potts_three_characterizations_of_converse hCP hCKPZ hd hq
    (fun _ hβ hβ1 => (potts_rs_of_betaRSB_lt hd hq hβ hβ1).1)

/-- **Antiferromagnetic Ising (`q = 2`) specialization of Theorem 4.2 & Remark 4.4**:
identifies `β_RSB(d, 2) = (√(d - 1) - 1) / (√(d - 1) + 1) > 0` and establishes the complete
three-way phase transition and zero-free disk sharpness at the Kesten–Stigum threshold. -/
theorem thm_ising_three_characterizations (hCP : CojaOghlanPerkins2019Hyp)
    (hCKPZ : CojaOghlanBipartitePottsHyp) (hIsing : CojaOghlanLoickMezeiSorkin2022IsingHyp)
    {d : ℕ} (hd : 3 ≤ d) :
    let β_KS := (Real.sqrt ((d : ℝ) - 1) - 1) / (Real.sqrt ((d : ℝ) - 1) + 1)
    (betaRSB d 2 = β_KS ∧ 0 < β_KS ∧ β_KS < 1) ∧
      (∀ β : ℝ, β_KS < β → β ≤ 1 →
        IsReplicaSymmetric (pottsKernel d 2) d β ∧
        IsVariationalRS (pottsKernel d 2) (d : ℝ) β ∧
        IsThermoRS (pottsKernel d 2) d β ∧
        Tendsto (fun n : ℕ => (1 / (n : ℝ)) *
            ∫ G, Real.log (isingPartitionFn G (β : ℂ)).re ∂rrgMeasure d n)
          (admissibleFilter d) (𝓝 (pottsPhi d 2 (β : ℂ)).re)) ∧
      (∀ β : ℝ, 0 < β → β < β_KS →
        ¬ IsReplicaSymmetric (pottsKernel d 2) d β ∧
        ¬ IsVariationalRS (pottsKernel d 2) (d : ℝ) β ∧
        ¬ IsThermoRS (pottsKernel d 2) d β ∧
        ¬ Tendsto (fun n : ℕ => (1 / (n : ℝ)) *
            ∫ G, Real.log (isingPartitionFn G (β : ℂ)).re ∂rrgMeasure d n)
          (admissibleFilter d) (𝓝 (pottsPhi d 2 (β : ℂ)).re)) ∧
      (∀ r : ℝ, 0 < r →
        Tendsto (fun n => (rrgMeasure d n).real
            {G : SimpleGraph (Fin n) | ∀ z ∈ Metric.ball (β_KS : ℂ) r, isingPartitionFn G z ≠ 0})
          (admissibleFilter d) (𝓝 0)) :=
  ising_three_characterizations_of_converse hCP hCKPZ hIsing hd
    (fun _ hβ hβ1 => (potts_rs_of_betaRSB_lt hd (by omega)
      (by rwa [ising_betaRSB_eq hd hIsing]) hβ1).1)

/-! ### 3. Theorem 4.3: Proper `q`-Colorings -/

/-- Conditional quenched free-energy convergence for proper `q`-colorings when `d < d_RSB(q)`. -/
theorem coloring_cond_quenched_free_energy_of_lt_dRSB (hcoerc : GlobalEntropyCoercivityHyp)
    {d q : ℕ} (hd : 3 ≤ d) (hq : 3 ≤ q) (hd_lt : ((d : ℝ) : EReal) < dRSB q) :
    Tendsto (fun n : ℕ ↦ (1 / (n : ℝ)) *
        ∫ G, Real.log (canonicalPartitionFn (pottsKernel d q) G 0).re
          ∂((rrgMeasure d n)[|{G : SimpleGraph (Fin n) |
            0 < (canonicalPartitionFn (pottsKernel d q) G 0).re}]))
      (admissibleFilter d) (𝓝 (coloringBethePhi d q)) := by
  obtain ⟨hcol, hrs⟩ := coloring_variational_rs_converse hd hq hd_lt
  exact (coloring_pointwise_rs_free_energy hd hq hcol hrs hcoerc).2

/-- **Theorem 4.3 (`thm:coloring-three-characterizations`)** at fixed `q ≥ 3`:
given `AyreCojaOghlanGreenhill2022Hyp` and `GlobalEntropyCoercivityHyp`, `d_RSB(q) ∈ [3, ∞)`
separates integer degrees `d < d_RSB(q)` (whp `q`-colorable and all three RS forms hold) from
`d > d_RSB(q)` (all three fail with strict coloring gap), and all three are pairwise equivalent
for every `d ≥ 3` with `d ≠ d_RSB(q)`. -/
theorem thm_coloring_three_characterizations (hACG : AyreCojaOghlanGreenhill2022Hyp)
    (hcoerc : GlobalEntropyCoercivityHyp) {q : ℕ} (hq : 3 ≤ q) :
    ((3 : EReal) ≤ dRSB q ∧ dRSB q < ⊤) ∧
      (∀ d : ℕ, 3 ≤ d → ((d : ℝ) : EReal) < dRSB q →
        IsColorableWHP d q ∧
        IsReplicaSymmetric (pottsKernel d q) d 0 ∧
        IsVariationalRS (pottsKernel d q) (d : ℝ) 0 ∧
        IsThermoRS (pottsKernel d q) d 0) ∧
      (∀ d : ℕ, 3 ≤ d → dRSB q < ((d : ℝ) : EReal) →
        ¬ (IsColorableWHP d q ∧ IsReplicaSymmetric (pottsKernel d q) d 0) ∧
        ¬ IsVariationalRS (pottsKernel d q) (d : ℝ) 0 ∧
        ¬ IsThermoRS (pottsKernel d q) d 0 ∧
        (∃ ε > 0,
          Tendsto (fun n => (rrgMeasure d n).real {G : SimpleGraph (Fin n) |
            (pottsPartitionFn G q (0 : ℂ)).re = 0 ∨
              Real.log (pottsPartitionFn G q (0 : ℂ)).re / (n : ℝ) ≤
                (pottsPhi d q (0 : ℂ)).re - ε})
            (admissibleFilter d) (𝓝 1))) ∧
      (∀ d : ℕ, 3 ≤ d → ((d : ℝ) : EReal) ≠ dRSB q →
        ((IsColorableWHP d q ∧ IsReplicaSymmetric (pottsKernel d q) d 0) ↔
          IsVariationalRS (pottsKernel d q) (d : ℝ) 0) ∧
        (IsVariationalRS (pottsKernel d q) (d : ℝ) 0 ↔
          IsThermoRS (pottsKernel d q) d 0)) :=
  coloring_three_characterizations_of_arrows hACG hq
    (fun _ hd hcol hrs => (coloring_pointwise_rs_free_energy hd hq hcol hrs hcoerc).1)
    (fun _ hd hd_lt => coloring_variational_rs_converse hd hq hd_lt)

/-- Full **Theorem 4.3 (`thm:coloring-three-characterizations`)** across all `q ≥ 3` including
the Eq. (3) threshold asymptotic `d_RSB(q) = (2q - 1) log q - 2 log 2 + o_q(1)`. -/
theorem thm_coloring_three_characterizations_with_asymptotic
    (hACG : AyreCojaOghlanGreenhill2022Hyp)
    (hCKPZ : CojaOghlanKrzakalaPerkinsZdeborova2018Hyp)
    (hcoerc : GlobalEntropyCoercivityHyp) :
    (∀ q : ℕ, 3 ≤ q →
      ((3 : EReal) ≤ dRSB q ∧ dRSB q < ⊤) ∧
      (∀ d : ℕ, 3 ≤ d → ((d : ℝ) : EReal) < dRSB q →
        IsColorableWHP d q ∧
        IsReplicaSymmetric (pottsKernel d q) d 0 ∧
        IsVariationalRS (pottsKernel d q) (d : ℝ) 0 ∧
        IsThermoRS (pottsKernel d q) d 0) ∧
      (∀ d : ℕ, 3 ≤ d → dRSB q < ((d : ℝ) : EReal) →
        ¬ (IsColorableWHP d q ∧ IsReplicaSymmetric (pottsKernel d q) d 0) ∧
        ¬ IsVariationalRS (pottsKernel d q) (d : ℝ) 0 ∧
        ¬ IsThermoRS (pottsKernel d q) d 0)) ∧
    Tendsto (fun q : ℕ =>
      dRSB q - (((2 * (q : ℝ) - 1) * Real.log (q : ℝ) - 2 * Real.log 2 : ℝ) : EReal))
      atTop (𝓝 0) :=
  coloring_three_characterizations_with_asymptotic_of_arrows hACG hCKPZ
    (fun _ hq _ hd hcol hrs => (coloring_pointwise_rs_free_energy hd hq hcol hrs hcoerc).1)
    (fun _ hq _ hd hd_lt => coloring_variational_rs_converse hd hq hd_lt)

/-! ### 4. Remark 4.4: Sharpness of the Zero-Free Regions -/

/-- **Remark 4.4 (Hardcore zero-free sharpness)**: for every `d ≥ 3` and `r > 0`, no disk
`B(α_RSB(d), r)` is zero-free for `hardcoreZ d G` with non-vanishing probability (needs only
`LelargeOulamara2018Hyp`; the RS-side `IsThermoRS` is discharged unconditionally by
`hardcore_rs_of_lt_alphaRSB`). -/
theorem rem_hardcore_zero_free_sharpness (hLO : LelargeOulamara2018Hyp)
    {d : ℕ} (hd : 3 ≤ d) {r : ℝ} (hr : 0 < r) :
    Tendsto (fun n ↦ (rrgMeasure d n).real
      {G : SimpleGraph (Fin n) | ∀ z ∈ Metric.ball (alphaRSB d : ℂ) r, hardcoreZ d G z ≠ 0})
      (admissibleFilter d) (𝓝 0) :=
  hardcore_zero_free_sharpness hLO hd
    (fun _ hα0 hα => (hardcore_rs_of_lt_alphaRSB hd hα0 hα).2) hr

/-- **Remark 4.4 (Potts zero-free sharpness)**: for every `d ≥ 3, q ≥ 2` with `β_RSB(d, q) > 0`
and every `r > 0`, no disk `B(β_RSB(d, q), r)` is zero-free for `pottsPartitionFn G q` with
non-vanishing probability (needs only `CojaOghlanBipartitePottsHyp`; the RS-side `IsThermoRS` is
discharged unconditionally by `potts_rs_of_betaRSB_lt`). -/
theorem rem_potts_zero_free_sharpness (hCKPZ : CojaOghlanBipartitePottsHyp)
    {d q : ℕ} (hd : 3 ≤ d) (hq : 2 ≤ q) (hβ_pos : 0 < betaRSB d q) {r : ℝ} (hr : 0 < r) :
    Tendsto (fun n ↦ (rrgMeasure d n).real
      {G : SimpleGraph (Fin n) |
        ∀ z ∈ Metric.ball (betaRSB d q : ℂ) r, pottsPartitionFn G q z ≠ 0})
      (admissibleFilter d) (𝓝 0) :=
  potts_zero_free_sharpness hCKPZ hd hq hβ_pos
    (fun _ hβ hβ1 => (potts_rs_of_betaRSB_lt hd hq hβ hβ1).2) hr

/-- **Remark 4.4 (Ising zero-free sharpness)**: for every `d ≥ 3` and `r > 0`, no disk centered
at the Kesten–Stigum threshold `(√(d - 1) - 1) / (√(d - 1) + 1)` is zero-free for
`isingPartitionFn G` with non-vanishing probability. -/
theorem rem_ising_zero_free_sharpness (hCKPZ : CojaOghlanBipartitePottsHyp)
    (hIsing : CojaOghlanLoickMezeiSorkin2022IsingHyp) {d : ℕ} (hd : 3 ≤ d) {r : ℝ} (hr : 0 < r) :
    Tendsto (fun n ↦ (rrgMeasure d n).real
      {G : SimpleGraph (Fin n) | ∀ z ∈ Metric.ball
        (((Real.sqrt ((d : ℝ) - 1) - 1) / (Real.sqrt ((d : ℝ) - 1) + 1) : ℝ) : ℂ) r,
        isingPartitionFn G z ≠ 0})
      (admissibleFilter d) (𝓝 0) :=
  ising_zero_free_sharpness hCKPZ hIsing hd
    (fun _ hβ hβ1 => (potts_rs_of_betaRSB_lt hd (by omega)
      (by rwa [ising_betaRSB_eq hd hIsing]) hβ1).2) hr

/-! ### 5. Theorem 1.8: Unified Charting of the Replica-Symmetric Phase -/

/-- **Theorem 1.8 (`thm:hardcore-rs-transition` / `thm:potts-rs-transition` /
`thm:coloring-rs-transition`)**: unified charting of the replica-symmetric phase across the
hardcore model, the antiferromagnetic Potts model, and proper `q`-colorings on `𝒢_{n,d}`,
including threshold bounds, Remark 4.4 zero-free sharpness, and Eq. (2)–(3) threshold
asymptotics. -/
theorem thm_charting_replica_symmetric_phase
    (hLO : LelargeOulamara2018Hyp)
    (hGH : GerencserHarangi2025Hyp)
    (hCP : CojaOghlanPerkins2019Hyp)
    (hBip : CojaOghlanBipartitePottsHyp)
    (hACG : AyreCojaOghlanGreenhill2022Hyp)
    (hCKPZ : CojaOghlanKrzakalaPerkinsZdeborova2018Hyp)
    (hcoerc : GlobalEntropyCoercivityHyp) :
    -- (1) Hardcore model (Theorem 4.1 + Eq. 2 + Remark 4.4)
    ((∀ d : ℕ, 3 ≤ d →
        (0 < alphaRSB d ∧ alphaRSB d < 1 / 2) ∧
        (∀ α : ℝ, 0 < α → α < alphaRSB d →
          IsReplicaSymmetric (hardcoreKernel d) d α ∧
          IsVariationalRS (hardcoreKernel d) (d : ℝ) α ∧
          IsThermoRS (hardcoreKernel d) d α ∧
          Tendsto (fun n : ℕ => (1 / (n : ℝ)) *
              ∫ G, Real.log (hardcoreZ d G (α : ℂ)).re ∂rrgMeasure d n)
            (admissibleFilter d) (𝓝 (hardcorePhi d (α : ℂ)).re)) ∧
        (∀ α : ℝ, alphaRSB d < α → α < 1 / 2 →
          ¬ IsReplicaSymmetric (hardcoreKernel d) d α ∧
          ¬ IsVariationalRS (hardcoreKernel d) (d : ℝ) α ∧
          ¬ IsThermoRS (hardcoreKernel d) d α ∧
          ¬ Tendsto (fun n : ℕ => (1 / (n : ℝ)) *
              ∫ G, Real.log (hardcoreZ d G (α : ℂ)).re ∂rrgMeasure d n)
            (admissibleFilter d) (𝓝 (hardcorePhi d (α : ℂ)).re)) ∧
        (∀ r : ℝ, 0 < r →
          Tendsto (fun n => (rrgMeasure d n).real
              {G : SimpleGraph (Fin n) |
                ∀ z ∈ Metric.ball (alphaRSB d : ℂ) r, hardcoreZ d G z ≠ 0})
            (admissibleFilter d) (𝓝 0))) ∧
      Tendsto (fun d : ℕ => (d : ℝ) * alphaRSB d -
        (2 * Real.log (d : ℝ) - 2 * Real.log (Real.log (d : ℝ)) + 2 - 2 * Real.log 2))
        atTop (𝓝 0)) ∧
    -- (2) Antiferromagnetic Potts model (Theorem 4.2 + Remark 4.4)
    (∀ d q : ℕ, 3 ≤ d → 2 ≤ q →
      (0 ≤ betaRSB d q ∧ betaRSB d q < 1) ∧
      (∀ β : ℝ, betaRSB d q < β → β ≤ 1 →
        IsReplicaSymmetric (pottsKernel d q) d β ∧
        IsVariationalRS (pottsKernel d q) (d : ℝ) β ∧
        IsThermoRS (pottsKernel d q) d β ∧
        Tendsto (fun n : ℕ => (1 / (n : ℝ)) *
            ∫ G, Real.log (pottsPartitionFn G q (β : ℂ)).re ∂rrgMeasure d n)
          (admissibleFilter d) (𝓝 (pottsPhi d q (β : ℂ)).re)) ∧
      (∀ β : ℝ, 0 < β → β < betaRSB d q →
        ¬ IsReplicaSymmetric (pottsKernel d q) d β ∧
        ¬ IsVariationalRS (pottsKernel d q) (d : ℝ) β ∧
        ¬ IsThermoRS (pottsKernel d q) d β ∧
        ¬ Tendsto (fun n : ℕ => (1 / (n : ℝ)) *
            ∫ G, Real.log (pottsPartitionFn G q (β : ℂ)).re ∂rrgMeasure d n)
          (admissibleFilter d) (𝓝 (pottsPhi d q (β : ℂ)).re)) ∧
      (0 < betaRSB d q → ∀ r : ℝ, 0 < r →
        Tendsto (fun n => (rrgMeasure d n).real
            {G : SimpleGraph (Fin n) |
              ∀ z ∈ Metric.ball (betaRSB d q : ℂ) r, pottsPartitionFn G q z ≠ 0})
          (admissibleFilter d) (𝓝 0))) ∧
    -- (3) Proper `q`-colorings (Theorem 4.3 + Eq. 3)
    ((∀ q : ℕ, 3 ≤ q →
        ((3 : EReal) ≤ dRSB q ∧ dRSB q < ⊤) ∧
        (∀ d : ℕ, 3 ≤ d → ((d : ℝ) : EReal) < dRSB q →
          IsColorableWHP d q ∧
          IsReplicaSymmetric (pottsKernel d q) d 0 ∧
          IsVariationalRS (pottsKernel d q) (d : ℝ) 0 ∧
          IsThermoRS (pottsKernel d q) d 0) ∧
        (∀ d : ℕ, 3 ≤ d → dRSB q < ((d : ℝ) : EReal) →
          ¬ (IsColorableWHP d q ∧ IsReplicaSymmetric (pottsKernel d q) d 0) ∧
          ¬ IsVariationalRS (pottsKernel d q) (d : ℝ) 0 ∧
          ¬ IsThermoRS (pottsKernel d q) d 0)) ∧
      Tendsto (fun q : ℕ =>
        dRSB q - (((2 * (q : ℝ) - 1) * Real.log (q : ℝ) - 2 * Real.log 2 : ℝ) : EReal))
        atTop (𝓝 0)) :=
  charting_replica_symmetric_phase_of_arrows hLO hGH hCP hBip hACG hCKPZ
    (fun _ hd _ hα0 hα => (hardcore_rs_of_lt_alphaRSB hd hα0 hα).1)
    (fun _ _ hd hq _ hβ hβ1 => (potts_rs_of_betaRSB_lt hd hq hβ hβ1).1)
    (fun _ hq _ hd hcol hrs => (coloring_pointwise_rs_free_energy hd hq hcol hrs hcoerc).1)
    (fun _ hq _ hd hd_lt => coloring_variational_rs_converse hd hq hd_lt)

end Papers.arxiv_2610_40510
