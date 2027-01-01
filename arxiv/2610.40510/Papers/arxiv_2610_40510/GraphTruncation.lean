module

/-
Source paper attribution: Formalization of: Zejia Chen, Chunyang Wang, and Xinyuan Zhang,
"Zero-freeness for Random Regular Graphs up to the Replica Symmetry Breaking Threshold",
arXiv:2610.40510v2, https://arxiv.org/abs/2610.40510 (author-contributed under the Google CLA and
Apache-2.0).
-/

public import Papers.arxiv_2610_40510.GraphTruncationRSSC
public import Papers.arxiv_2610_40510.RevealedEntropy
public import Papers.arxiv_2610_40510.RevealedEntropyUniform
public import Papers.arxiv_2610_40510.VariationalRSConverse

/-!
# Unconditional Graph Truncation, Variational RS Converse, and Pointwise Zero-Freeness

Assembles `VariationalRSConverse`, `GraphTruncationRSSC`, `RevealedEntropy`, and
`RevealedEntropyUniform` into 100% unconditional proofs (standard Lean axioms only) of:

1. **Lemma 4.16 (`lem:variational-rs-converse`)**:
   * `hardcore_variational_rs_converse`, `hardcore_variational_rs_converse_of_gt_variational`,
     `hardcore_rs_of_lt_alphaRSB`;
   * `potts_variational_rs_converse`, `potts_variational_rs_converse_of_lt_variational`,
     `potts_rs_of_betaRSB_lt`.
2. **Lemma 4.21 (`lem:graph-truncation`), Lemma 4.26 (`lem:coloring-variational-rs-converse`),
   and Theorem 5.1 (`thm:variational-zero-free`)**:
   * `hardcore_variational_zero_free`, `potts_pos_variational_zero_free`,
     `coloring_variational_truncation_zero_free_and_rs`, `coloring_variational_rs_converse`;
   * `variational_zero_free_hardcore`, `variational_zero_free_potts`,
     `variational_zero_free_coloring` matching the Section 5.4 master wrappers in
     `TruncationToZeroFree`.
-/

public section

namespace Papers.arxiv_2610_40510

open Complex Filter MeasureTheory Metric ProbabilityTheory Set Topology
open scoped BigOperators ENNReal Finset ProbabilityTheory

/-! ### 1. Real-Line Bethe Free Energy Helpers -/

private lemma hardcorePhi_im_zero (d : ℕ) {α : ℝ} (hα2 : α < 1 / 2) :
    ((hardcoreKernel d).φ (α : ℂ)).im = 0 := by
  have h1 : (0 : ℝ) < 1 - α := by linarith
  have h2 : (0 : ℝ) < 1 - 2 * α := by linarith
  have hφ : (hardcoreKernel d).φ (α : ℂ) =
      ((((d : ℝ) - 1) * Real.log (1 - α) - (d : ℝ) / 2 * Real.log (1 - 2 * α) : ℝ) : ℂ) := by
    simp only [hardcoreKernel, hardcorePhi]
    rw [show (1 : ℂ) - (α : ℂ) = ((1 - α : ℝ) : ℂ) by push_cast; rfl,
      show (1 : ℂ) - 2 * (α : ℂ) = ((1 - 2 * α : ℝ) : ℂ) by push_cast; rfl,
      ← Complex.ofReal_log h1.le, ← Complex.ofReal_log h2.le]
    push_cast; rfl
  rw [hφ, Complex.ofReal_im]

private lemma pottsPhi_im_zero (d : ℕ) {q : ℕ} (hq : 2 ≤ q) {β : ℝ} (hβ0 : 0 ≤ β) :
    ((pottsKernel d q).φ (β : ℂ)).im = 0 := by
  have hqR : (2 : ℝ) ≤ (q : ℝ) := Nat.cast_le.mpr hq
  have hq0 : (0 : ℝ) < (q : ℝ) := by linarith
  have hnum : (0 : ℝ) < ((q : ℝ) - 1 + β) / (q : ℝ) := div_pos (by linarith) hq0
  have hφ : (pottsKernel d q).φ (β : ℂ) =
      ((Real.log (q : ℝ) + (d : ℝ) / 2 * Real.log (((q : ℝ) - 1 + β) / (q : ℝ)) : ℝ) : ℂ) := by
    simp only [pottsKernel, pottsPhi]
    rw [show (q : ℂ) = ((q : ℝ) : ℂ) by push_cast; rfl,
      show (((q : ℝ) : ℂ) - 1 + (β : ℂ)) / ((q : ℝ) : ℂ) =
        ((((q : ℝ) - 1 + β) / (q : ℝ) : ℝ) : ℂ) by push_cast; rfl,
      ← Complex.ofReal_log hq0.le, ← Complex.ofReal_log hnum.le]
    push_cast; rfl
  rw [hφ, Complex.ofReal_im]

/-! ### 2. Lemma 4.16 (`lem:variational-rs-converse`) — Hardcore & Potts -/

section VariationalRSConverseAssembly

/-- **Lemma 4.16 (`lem:variational-rs-converse`, hardcore model)**: for `d ≥ 3` and
`α ∈ (0, 1/2)`, uniqueness of the Bethe variational maximizer implies both geometric replica
symmetry (`IsReplicaSymmetric`) and thermodynamic replica symmetry (`IsThermoRS`). -/
theorem hardcore_variational_rs_converse {d : ℕ} (hd : 3 ≤ d) {α : ℝ}
    (hα0 : 0 < α) (hαhalf : α < 1 / 2)
    (huniq : UniqueVariationalMaximizer (hardcoreKernel d) d α) :
    IsReplicaSymmetric (hardcoreKernel d) d α ∧ IsThermoRS (hardcoreKernel d) d α := by
  have hk := safeBetheKernel_hardcore d hα0 hαhalf
  have hres := variational_rs_converse_of_entropy_and_overlap hd hk (hardcorePhi_im_zero d hαhalf)
    (partialFirstMoment_log_div_n_tendsto_zero (by omega) hk)
    (planted_kl_div_n_tendsto_zero (by omega) hk huniq)
    (cm_log_partialPartitionFn_concentration_hardcore (by omega) hα0 hαhalf)
    (planted_one_replica_overlap_of_PlantedOverlapExpHyp (by omega) hk
      (hardcore_planted_overlap_exp hd hα0 hαhalf huniq))
  exact ⟨hres.2.2.2.2, hres.2.2.1⟩

/-- **Lemma 4.16 (hardcore model, `IsVariationalRS` form)**: if `IsVariationalRS` holds at some
`α' ∈ (α, 1/2)`, then `α ∈ (0, 1/2)` satisfies both `IsReplicaSymmetric` and `IsThermoRS`. -/
theorem hardcore_variational_rs_converse_of_gt_variational {d : ℕ} (hd : 3 ≤ d) {α α' : ℝ}
    (hα0 : 0 < α) (hαα' : α < α') (hα'half : α' < 1 / 2)
    (hRS' : IsVariationalRS (hardcoreKernel d) (d : ℝ) α') :
    IsReplicaSymmetric (hardcoreKernel d) d α ∧ IsThermoRS (hardcoreKernel d) d α :=
  hardcore_variational_rs_converse hd hα0 (hαα'.trans hα'half)
    (hardcore_variational_conditions (by omega) hα0 hαα' hα'half hRS').1

/-- **Hardcore RS phase below `alphaRSB d`**: for `d ≥ 3` and `0 < α < alphaRSB d`, both geometric
replica symmetry (`IsReplicaSymmetric`) and thermodynamic replica symmetry (`IsThermoRS`) hold. -/
theorem hardcore_rs_of_lt_alphaRSB {d : ℕ} (hd : 3 ≤ d) {α : ℝ}
    (hα0 : 0 < α) (hα : α < alphaRSB d) :
    IsReplicaSymmetric (hardcoreKernel d) d α ∧ IsThermoRS (hardcoreKernel d) d α :=
  hardcore_variational_rs_converse hd hα0 (hα.trans (alphaRSB_lt_half hd))
    (hardcore_variational_conditions_of_lt_alphaRSB hd hα0 hα).2.1

/-- **Lemma 4.16 (`lem:variational-rs-converse`, antiferromagnetic Potts model)**: for `d ≥ 3`,
`q ≥ 2`, and `β ∈ (0, 1)`, uniqueness of the Bethe variational maximizer implies both
`IsReplicaSymmetric` and `IsThermoRS`. -/
theorem potts_variational_rs_converse {d q : ℕ} (hd : 3 ≤ d) (hq : 2 ≤ q) {β : ℝ}
    (hβ0 : 0 < β) (hβ1 : β < 1)
    (huniq : UniqueVariationalMaximizer (pottsKernel d q) d β) :
    IsReplicaSymmetric (pottsKernel d q) d β ∧ IsThermoRS (pottsKernel d q) d β := by
  have hk := safeBetheKernel_potts d hq hβ0 hβ1.le
  have hres := variational_rs_converse_of_entropy_and_overlap hd hk
    (pottsPhi_im_zero d hq hβ0.le)
    (partialFirstMoment_log_div_n_tendsto_zero (by omega) hk)
    (planted_kl_div_n_tendsto_zero (by omega) hk huniq)
    (cm_log_partialPartitionFn_concentration_potts (by omega) hq hβ0 hβ1.le)
    (planted_one_replica_overlap_of_PlantedOverlapExpHyp (by omega) hk
      (potts_planted_overlap_exp hd hq hβ0 hβ1.le huniq))
  exact ⟨hres.2.2.2.2, hres.2.2.1⟩

/-- **Lemma 4.16 (Potts model, `IsVariationalRS` form)**: if `IsVariationalRS` holds at some
`β' ∈ [0, β)`, then `β ∈ (0, 1)` satisfies both `IsReplicaSymmetric` and `IsThermoRS`. -/
theorem potts_variational_rs_converse_of_lt_variational {d q : ℕ} (hd : 3 ≤ d) (hq : 2 ≤ q)
    {β' β : ℝ} (hβ'0 : 0 ≤ β') (hβ'β : β' < β) (hβ1 : β < 1)
    (hRS' : IsVariationalRS (pottsKernel d q) (d : ℝ) β') :
    IsReplicaSymmetric (pottsKernel d q) d β ∧ IsThermoRS (pottsKernel d q) d β :=
  potts_variational_rs_converse hd hq (hβ'0.trans_lt hβ'β) hβ1
    (potts_variational_conditions (by omega) hq hβ'0 hβ'β hβ1 hRS').1

/-- **Antiferromagnetic Potts RS phase above `betaRSB d q`**: for `d ≥ 3`, `q ≥ 2`, and
`betaRSB d q < β < 1`, both `IsReplicaSymmetric` and `IsThermoRS` hold. -/
theorem potts_rs_of_betaRSB_lt {d q : ℕ} (hd : 3 ≤ d) (hq : 2 ≤ q) {β : ℝ}
    (hβ : betaRSB d q < β) (hβ1 : β < 1) :
    IsReplicaSymmetric (pottsKernel d q) d β ∧ IsThermoRS (pottsKernel d q) d β :=
  potts_variational_rs_converse hd hq ((betaRSB_nonneg d q).trans_lt hβ) hβ1
    (potts_variational_conditions_of_betaRSB_lt hd hq hβ hβ1).2.1

end VariationalRSConverseAssembly

/-! ### 3. Lemma 4.21, Lemma 4.26, and Theorem 5.1 (`thm:variational-zero-free`) -/

section GraphTruncationAndZeroFree

/-- **Hardcore Model (`d ≥ 3`, `α ∈ (0, 1/2)`): Lemma 4.21 (`eq:holomorphic-truncation`) and
Theorem 5.1 (`thm:variational-zero-free`)** unconditionally from `UniqueVariationalMaximizer` and
`StrictKS`. -/
theorem hardcore_variational_zero_free {d : ℕ} (hd : 3 ≤ d) {α : ℝ}
    (hα0 : 0 < α) (hαhalf : α < 1 / 2)
    (huniq : UniqueVariationalMaximizer (hardcoreKernel d) d α)
    (hKS : StrictKS (hardcoreKernel d) d α) :
    (∃ (B : Set (Bool → Bool → ℝ)) (r γ M_a : ℝ), 0 < r ∧ 0 < γ ∧ 0 < M_a ∧
      ∃ E : ∀ n : ℕ, Set (RegPairing d n), ∀ᶠ n : ℕ in admissibleFilter d,
        ∀ z ∈ Metric.ball (α : ℂ) r, ∀ w ∈ Metric.ball (α : ℂ) r,
          ‖(∫ g, truncatedPartitionFn (hardcoreKernel d) (E n) g z ∂cmMeasure d n) -
              cmFirstMoment d n (hardcoreKernel d) z‖ ≤
            M_a * Real.exp (-γ * (n : ℝ)) * ‖cmFirstMoment d n (hardcoreKernel d) z‖ ∧
          ‖(∫ g, truncatedPartitionFn (hardcoreKernel d) (E n) g z *
                truncatedPartitionFn (hardcoreKernel d) (E n) g w ∂cmMeasure d n) -
              cmLocalSecondMoment d n (hardcoreKernel d) B z w‖ ≤
            M_a ^ 2 * Real.exp (-γ * (n : ℝ)) *
              ‖cmFirstMoment d n (hardcoreKernel d) z *
                cmFirstMoment d n (hardcoreKernel d) w‖ ∧
          ‖open scoped Classical in
            ∫ g, (if g ∈ E n then
              normPartitionFnPairing (hardcoreKernel d) g z *
                normPartitionFnPairing (hardcoreKernel d) g w -
              localSecondMomentPairing (hardcoreKernel d) B g z w else 0) ∂cmMeasure d n‖ ≤
            M_a ^ 2 * Real.exp (-γ * (n : ℝ)) *
              ‖cmFirstMoment d n (hardcoreKernel d) z *
                cmFirstMoment d n (hardcoreKernel d) w‖) ∧
    (∃ r > 0, Tendsto (fun n ↦ (rrgMeasure d n).real
      {G : SimpleGraph (Fin n) | ∀ z ∈ Metric.closedBall (α : ℂ) r, hardcoreZ d G z ≠ 0})
      (admissibleFilter d) (𝓝 1)) :=
  hardcore_truncation_and_zero_free_of_overlap hd hα0 hαhalf hKS
    (hardcore_planted_overlap_exp hd hα0 hαhalf huniq)

/-- **Positive-Parameter Antiferromagnetic Potts Model (`d ≥ 3`, `q ≥ 2`, `β ∈ (0, 1)`):
Lemma 4.21 (`eq:holomorphic-truncation`) and Theorem 5.1 (`thm:variational-zero-free`)**
unconditionally from `UniqueVariationalMaximizer` and `StrictKS`. -/
theorem potts_pos_variational_zero_free {d q : ℕ} (hd : 3 ≤ d) (hq : 2 ≤ q) {β : ℝ}
    (hβ0 : 0 < β) (hβ1 : β < 1)
    (huniq : UniqueVariationalMaximizer (pottsKernel d q) d β)
    (hKS : StrictKS (pottsKernel d q) d β) :
    (∃ (B : Set (Fin q → Fin q → ℝ)) (r γ M_a : ℝ), 0 < r ∧ 0 < γ ∧ 0 < M_a ∧
      ∃ E : ∀ n : ℕ, Set (RegPairing d n), ∀ᶠ n : ℕ in admissibleFilter d,
        ∀ z ∈ Metric.ball (β : ℂ) r, ∀ w ∈ Metric.ball (β : ℂ) r,
          ‖(∫ g, truncatedPartitionFn (pottsKernel d q) (E n) g z ∂cmMeasure d n) -
              cmFirstMoment d n (pottsKernel d q) z‖ ≤
            M_a * Real.exp (-γ * (n : ℝ)) * ‖cmFirstMoment d n (pottsKernel d q) z‖ ∧
          ‖(∫ g, truncatedPartitionFn (pottsKernel d q) (E n) g z *
                truncatedPartitionFn (pottsKernel d q) (E n) g w ∂cmMeasure d n) -
              cmLocalSecondMoment d n (pottsKernel d q) B z w‖ ≤
            M_a ^ 2 * Real.exp (-γ * (n : ℝ)) *
              ‖cmFirstMoment d n (pottsKernel d q) z *
                cmFirstMoment d n (pottsKernel d q) w‖ ∧
          ‖open scoped Classical in
            ∫ g, (if g ∈ E n then
              normPartitionFnPairing (pottsKernel d q) g z *
                normPartitionFnPairing (pottsKernel d q) g w -
              localSecondMomentPairing (pottsKernel d q) B g z w else 0) ∂cmMeasure d n‖ ≤
            M_a ^ 2 * Real.exp (-γ * (n : ℝ)) *
              ‖cmFirstMoment d n (pottsKernel d q) z *
                cmFirstMoment d n (pottsKernel d q) w‖) ∧
    (∃ r > 0, Tendsto (fun n ↦ (rrgMeasure d n).real
      {G : SimpleGraph (Fin n) | ∀ z ∈ Metric.closedBall (β : ℂ) r, pottsPartitionFn G q z ≠ 0})
      (admissibleFilter d) (𝓝 1)) :=
  potts_pos_truncation_and_zero_free_of_overlap hd hq hβ0 hβ1 hKS
    (potts_planted_overlap_exp hd hq hβ0 hβ1.le huniq)

/-- **Proper `q`-Coloring Endpoint (`d ≥ 3`, `q ≥ 3`, `t = 0`): Lemma 4.21 at `t = 0`,
Theorem 5.1 pointwise zero-freeness at `β = 0`, and Lemma 4.26
(`lem:coloring-variational-rs-converse`)** unconditionally from `UniqueVariationalMaximizer` and
`StrictKS` at `0`. -/
theorem coloring_variational_truncation_zero_free_and_rs {d q : ℕ} (hd : 3 ≤ d) (hq : 3 ≤ q)
    (huniq : UniqueVariationalMaximizer (pottsKernel d q) d 0)
    (hKS : StrictKS (pottsKernel d q) d 0) :
    (∃ (B : Set (Fin q → Fin q → ℝ)) (r γ M_a : ℝ), 0 < r ∧ 0 < γ ∧ 0 < M_a ∧
      ∃ E : ∀ n : ℕ, Set (RegPairing d n), ∀ᶠ n : ℕ in admissibleFilter d,
        ∀ z ∈ Metric.ball (0 : ℂ) r, ∀ w ∈ Metric.ball (0 : ℂ) r,
          ‖(∫ g, truncatedPartitionFn (pottsKernel d q) (E n) g z ∂cmMeasure d n) -
              cmFirstMoment d n (pottsKernel d q) z‖ ≤
            M_a * Real.exp (-γ * (n : ℝ)) * ‖cmFirstMoment d n (pottsKernel d q) z‖ ∧
          ‖(∫ g, truncatedPartitionFn (pottsKernel d q) (E n) g z *
                truncatedPartitionFn (pottsKernel d q) (E n) g w ∂cmMeasure d n) -
              cmLocalSecondMoment d n (pottsKernel d q) B z w‖ ≤
            M_a ^ 2 * Real.exp (-γ * (n : ℝ)) *
              ‖cmFirstMoment d n (pottsKernel d q) z *
                cmFirstMoment d n (pottsKernel d q) w‖ ∧
          ‖open scoped Classical in
            ∫ g, (if g ∈ E n then
              normPartitionFnPairing (pottsKernel d q) g z *
                normPartitionFnPairing (pottsKernel d q) g w -
              localSecondMomentPairing (pottsKernel d q) B g z w else 0) ∂cmMeasure d n‖ ≤
            M_a ^ 2 * Real.exp (-γ * (n : ℝ)) *
              ‖cmFirstMoment d n (pottsKernel d q) z *
                cmFirstMoment d n (pottsKernel d q) w‖) ∧
    (∃ r > 0, Tendsto (fun n ↦ (rrgMeasure d n).real
      {G : SimpleGraph (Fin n) | ∀ z ∈ Metric.closedBall (0 : ℂ) r, pottsPartitionFn G q z ≠ 0})
      (admissibleFilter d) (𝓝 1)) ∧
    (IsColorableWHP d q ∧ IsReplicaSymmetric (pottsKernel d q) d 0) :=
  coloring_truncation_zero_free_and_rs_of_uniform_overlap hd hq hKS
    (potts_uniform_exponential_overlap hd hq huniq)

/-- **Lemma 4.26 (`lem:coloring-variational-rs-converse`, threshold form)**: for `d ≥ 3`, `q ≥ 3`,
and `d < dRSB q`, random `d`-regular graphs are `q`-colorable w.h.p. and the proper `q`-coloring
Gibbs measure is geometrically replica symmetric. -/
theorem coloring_variational_rs_converse {d q : ℕ} (hd : 3 ≤ d) (hq : 3 ≤ q)
    (hd_lt : ((d : ℝ) : EReal) < dRSB q) :
    IsColorableWHP d q ∧ IsReplicaSymmetric (pottsKernel d q) d 0 := by
  have ⟨_, _, hUVM, hKS⟩ := coloring_variational_conditions_of_lt_dRSB hq hd hd_lt
  exact (coloring_variational_truncation_zero_free_and_rs hd hq hUVM hKS).2.2

/-- **Theorem 5.1 (`thm:variational-zero-free`, hardcore model)**: pointwise complex zero-freeness
around `α ∈ (0, 1/2)`, matching `TruncationToZeroFree.hardcore_zero_free_of_pointwise_variational`
verbatim. -/
theorem variational_zero_free_hardcore {d : ℕ} (hd : 3 ≤ d) {α : ℝ}
    (hα0 : 0 < α) (hαhalf : α < 1 / 2)
    (huniq : UniqueVariationalMaximizer (hardcoreKernel d) d α)
    (hKS : StrictKS (hardcoreKernel d) d α) :
    ∃ r > 0, Tendsto (fun n ↦ (rrgMeasure d n).real
      {G : SimpleGraph (Fin n) | ∀ z ∈ Metric.closedBall (α : ℂ) r, hardcoreZ d G z ≠ 0})
      (admissibleFilter d) (𝓝 1) :=
  (hardcore_variational_zero_free hd hα0 hαhalf huniq hKS).2

/-- **Theorem 5.1 (`thm:variational-zero-free`, antiferromagnetic Potts model)**: pointwise complex
zero-freeness around `β ∈ (0, 1)`, matching
`TruncationToZeroFree.potts_zero_free_of_pointwise_variational` and the Ising Section 5.4
wrappers verbatim. -/
theorem variational_zero_free_potts {d q : ℕ} (hd : 3 ≤ d) (hq : 2 ≤ q) {β : ℝ}
    (hβ0 : 0 < β) (hβ1 : β < 1)
    (huniq : UniqueVariationalMaximizer (pottsKernel d q) d β)
    (hKS : StrictKS (pottsKernel d q) d β) :
    ∃ r > 0, Tendsto (fun n ↦ (rrgMeasure d n).real
      {G : SimpleGraph (Fin n) | ∀ z ∈ Metric.closedBall (β : ℂ) r, pottsPartitionFn G q z ≠ 0})
      (admissibleFilter d) (𝓝 1) :=
  (potts_pos_variational_zero_free hd hq hβ0 hβ1 huniq hKS).2

/-- **Theorem 5.1 (`thm:variational-zero-free`, `q`-coloring / `[0, 1)` Potts model)**: pointwise
complex zero-freeness around every `β ∈ [0, 1)`, matching
`TruncationToZeroFree.coloring_zero_free_of_pointwise_variational` and
`coloring_counting_of_pointwise_variational` verbatim. -/
theorem variational_zero_free_coloring {d q : ℕ} (hd : 3 ≤ d) (hq : 3 ≤ q) {β : ℝ}
    (hβ0 : 0 ≤ β) (hβ1 : β < 1)
    (huniq : UniqueVariationalMaximizer (pottsKernel d q) d β)
    (hKS : StrictKS (pottsKernel d q) d β) :
    ∃ r > 0, Tendsto (fun n ↦ (rrgMeasure d n).real
      {G : SimpleGraph (Fin n) | ∀ z ∈ Metric.closedBall (β : ℂ) r, pottsPartitionFn G q z ≠ 0})
      (admissibleFilter d) (𝓝 1) := by
  rcases hβ0.eq_or_lt with rfl | hβ_pos
  · exact (coloring_variational_truncation_zero_free_and_rs hd hq huniq hKS).2.1
  · exact variational_zero_free_potts hd (by omega) hβ_pos hβ1 huniq hKS

end GraphTruncationAndZeroFree

end Papers.arxiv_2610_40510
