/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2612_50207.UniformCorrectionProduct

/-! # Uniform convergence under a change of trace divisor -/

@[expose] public section
namespace Papers.arxiv_2612_50207
open Filter MeasureTheory Set
open scoped Topology

/-- Rescaling the entries of a random field by deterministic factors tending
to one preserves its uniform limit on a compact set. There may be a different
factor for each of finitely many centering conventions. -/
theorem uniform_trace_scalar_rescaling_tail {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {Z ι E : Type*} [TopologicalSpace Z] [Finite ι] [NormedAddCommGroup E] [NormedSpace ℝ E]
    (P : ∀ n, Measure (Ω n)) (K : Set Z) (hK : IsCompact K)
    (G : ∀ n, ι → Z → Ω n → E) (Gstar : Z → E) (hGstar : ContinuousOn Gstar K)
    (a : ι → ℕ → ℝ) (ha : ∀ c, Tendsto (a c) atTop (𝓝 1))
    (hG : ∀ ε > 0, Tendsto (fun n ↦ P n {ω | ∃ c z, z ∈ K ∧
      ε ≤ ‖G n c z ω - Gstar z‖}) atTop (𝓝 0)) :
    ∀ ε > 0, Tendsto (fun n ↦ P n {ω | ∃ c z, z ∈ K ∧
      ε ≤ ‖a c n • G n c z ω - Gstar z‖}) atTop (𝓝 0) := by
  let A := fun n (c : ι) (_ : Z) (_ : Ω n) ↦ a c n
  let oneField : Z → ℝ := fun _ ↦ 1
  have hA (ε : ℝ) (hε : 0 < ε) : Tendsto (fun n ↦ P n {ω | ∃ c z, z ∈ K ∧
      ε ≤ dist (A n c z ω) (oneField z)}) atTop (𝓝 0) := by
    have hall : ∀ᶠ n in atTop, ∀ c, dist (a c n) 1 < ε :=
      Filter.eventually_all.mpr (fun c ↦ Metric.tendsto_nhds.mp (ha c) ε hε)
    apply tendsto_const_nhds.congr'
    filter_upwards [hall] with n hn
    have hempty : {ω : Ω n | ∃ c z, z ∈ K ∧ ε ≤ dist (A n c z ω) (oneField z)} = ∅ :=
      Set.eq_empty_iff_forall_notMem.mpr (fun _ ⟨c,_,_,h⟩ ↦ (hn c).not_ge h)
    rw [hempty,measure_empty]
  have joint := uniform_pair_tail_of_marginals P K A G oneField Gstar hA
    (by simpa only [dist_eq_norm] using hG)
  let T := fun v : ℝ × E ↦ v.1 • v.2
  have hT : Continuous T := continuous_fst.smul continuous_snd
  have lim := uniform_transform_tail_on_compact P K hK (fun n c z ω ↦ (A n c z ω,G n c z ω))
    (fun z ↦ (oneField z,Gstar z)) (continuousOn_const.prodMk hGstar) T
    (fun _ _ ↦ hT.continuousAt) joint
  simpa only [T,A,oneField,one_smul,dist_eq_norm] using lim

end Papers.arxiv_2612_50207
