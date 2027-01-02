/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2612_50207.SchurInverseTraceProbability
import Mathlib.Tactic

/-! # Convergence of a projected spectral residue from exterior resolvent limits -/

@[expose] public section
namespace Papers.arxiv_2612_50207
open Filter Matrix MeasureTheory Set
open scoped Topology

variable {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]

/-- An invertible limit of the signal Schur complement gives convergence of each
entry of its inverse at the same fixed exterior point. -/
theorem HasExteriorSchurLimit.inverse_entry {p q : ℕ → ℕ} {κ : ℕ → Type*}
    [∀ n, Fintype (κ n)] {P : ∀ n, Measure (Ω n)}
    {Z : ∀ n, Ω n → Matrix (Fin n) (Fin (p n) ⊕ Fin (q n)) ℝ}
    {U : ∀ n, Matrix (Fin (p n) ⊕ Fin (q n)) (Fin (p n) ⊕ Fin (q n)) ℝ}
    {e : ∀ n, Fin 2 ⊕ κ n ≃ Fin (p n) ⊕ Fin (q n)} {x y t : ℝ}
    {M : Matrix (Fin 2) (Fin 2) ℝ} (h : HasExteriorSchurLimit P Z U e x y t M)
    (hM : M.det ≠ 0) (i j : Fin 2) :
    TendsToZeroInProbability P (fun n ω ↦
      (signalSchurComplement (empiricalShiftedBlocks (Z n ω) x y t (U n) (e n)))⁻¹ i j -
      M⁻¹ i j) := by
  let vec (A : Matrix (Fin 2) (Fin 2) ℝ) (k : Fin 2 × Fin 2) := A k.1 k.2
  let mat (v : Fin 2 × Fin 2 → ℝ) : Matrix (Fin 2) (Fin 2) ℝ := fun a b ↦ v (a,b)
  let A n (ω : Ω n) := signalSchurComplement (empiricalShiftedBlocks (Z n ω) x y t (U n) (e n))
  have hmat : Continuous mat := continuous_matrix (fun a b ↦ continuous_apply (a,b))
  have hr : (Ring.inverse : ℝ → ℝ) = Inv.inv := funext Ring.inverse_eq_inv
  have hi : ContinuousAt Inv.inv M := continuousAt_matrix_inv M (hr.symm ▸ continuousAt_inv₀ hM)
  have hf : ContinuousAt (fun v ↦ (mat v)⁻¹ i j) (vec M) :=
    (continuous_apply j).continuousAt.comp ((continuous_apply i).continuousAt.comp
      (hi.comp hmat.continuousAt))
  intro ε hε
  obtain ⟨δ,hδ,hnear⟩ := Metric.continuousAt_iff.mp hf ε hε
  let bad (k : Fin 2 × Fin 2) n := {ω | δ ≤ |A n ω k.1 k.2 - M k.1 k.2|}
  have hs : Tendsto (fun n ↦ ∑ k, P n (bad k n)) atTop (𝓝 0) := by
    simpa using tendsto_finsetSum Finset.univ (fun (k : Fin 2 × Fin 2) _ ↦ h.entries k.1 k.2 δ hδ)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hs (fun _ ↦ zero_le)
  intro n
  refine (measure_mono ?_).trans (measure_iUnion_fintype_le (P n) (fun k ↦ bad k n))
  intro ω hω
  rw [mem_iUnion]
  by_contra! hn
  have hv : dist (vec (A n ω)) (vec M) < δ := by
    rw [dist_eq_norm, pi_norm_lt_iff hδ]
    exact fun k ↦ lt_of_not_ge (hn k)
  exact hω.not_gt (by simpa only [Real.dist_eq] using hnear hv)

/-- At a simple leading root, the contribution of the remaining spectrum is at most
`K * (t - first) / (t - a)` above the root, when the second root is below `a`.
Take the sample limit at a fixed exterior point and then let that point tend to the
outlier. Every fit satisfying the bound has the same limiting residue entry. -/
theorem projected_entry_tendsto_of_exterior_residue {W : ℕ → Type*} (P : ∀ n, Measure (Ω n))
    (first second : ∀ n, Ω n → ℝ) (fit : ∀ n, Ω n → W n → Prop) (entry : ∀ n, W n → ℝ)
    (D : ℝ → ∀ n, Ω n → ℝ) (d : ℝ → ℝ) {a s K L : ℝ} (has : a < s)
    (hfirst : TendsToZeroInProbability P (fun n ω ↦ first n ω - s))
    (hgap : Tendsto (fun n ↦ P n {ω | a ≤ second n ω}) atTop (𝓝 0))
    (hD : ∀ t > s, TendsToZeroInProbability P (fun n ω ↦ D t n ω - d t))
    (hres : Tendsto (fun t ↦ (t-s)*d t) (𝓝[>] s) (𝓝 L))
    (hbound : ∀ n ω w, fit n ω w → ∀ t, second n ω < a → a < first n ω → first n ω < t →
      |(t-first n ω)*D t n ω - entry n w| ≤ (t-first n ω)/(t-a)*K) :
    ∀ ε > 0, Tendsto (fun n ↦ P n {ω | ∃ w, fit n ω w ∧ ε ≤ |entry n w - L|})
      atTop (𝓝 0) := by
  intro ε hε
  have hid : Tendsto id (𝓝[>] s) (𝓝 s) := nhdsWithin_le_nhds
  have hrem : Tendsto (fun t : ℝ ↦ (t-s)/(t-a)*K) (𝓝[>] s) (𝓝 0) := by
    simpa using (((hid.sub_const s).div (hid.sub_const a) (sub_ne_zero.mpr has.ne')).mul_const K)
  have hlim : Tendsto (fun t ↦ |(t-s)*d t - L| + (t-s)/(t-a)*K) (𝓝[>] s) (𝓝 0) := by
    simpa using (hres.sub_const L).abs.add hrem
  have hright : ∀ᶠ t in 𝓝[>] s, s < t := self_mem_nhdsWithin
  obtain ⟨t,ht,hsmall⟩ := (hright.and (hlim.eventually_lt_const hε)).exists
  let G (z : ℝ × ℝ) := |(t-z.1)*z.2 - L| + (t-z.1)/(t-a)*K
  have hG : Continuous G := by unfold G; fun_prop
  let V : Set (ℝ × ℝ) := {z | a < z.1 ∧ z.1 < t ∧ G z < ε}
  have hV : IsOpen V := (isOpen_lt continuous_const continuous_fst).inter
    ((isOpen_lt continuous_fst continuous_const).inter (isOpen_lt hG continuous_const))
  obtain ⟨δ,hδ,hball⟩ := Metric.isOpen_iff.mp hV (s,d t) ⟨has,ht,hsmall⟩
  have htotal := hgap.add ((hfirst δ hδ).add (hD t ht δ hδ))
  simp only [add_zero] at htotal
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds htotal (fun _ ↦ zero_le)
  intro n
  let E := {ω : Ω n | a ≤ second n ω}
  let F := {ω : Ω n | δ ≤ |first n ω - s|}
  let H := {ω : Ω n | δ ≤ |D t n ω - d t|}
  apply (measure_mono (t := E ∪ (F ∪ H)) ?_).trans
    ((measure_union_le _ _).trans (add_le_add le_rfl (measure_union_le _ _)))
  rintro ω ⟨w,hw,hwε⟩
  by_contra hout
  obtain ⟨he,hf,hh⟩ := (not_or.mp hout).imp_right not_or.mp
  have hd : (first n ω, D t n ω) ∈ Metric.ball (s,d t) δ := by
    rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq]
    exact ⟨lt_of_not_ge hf,lt_of_not_ge hh⟩
  obtain ⟨haf,hft,hsmall'⟩ := hball hd
  have hb := hbound n ω w hw t (lt_of_not_ge he) haf hft
  have htri := abs_sub_le (entry n w) ((t-first n ω)*D t n ω) L
  rw [abs_sub_comm (entry n w) ((t-first n ω)*D t n ω)] at htri
  change |(t-first n ω)*D t n ω - L| + (t-first n ω)/(t-a)*K < ε at hsmall'
  exact hwε.not_gt (by linarith only [htri,hb,hsmall'])

end Papers.arxiv_2612_50207
