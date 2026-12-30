/-
Copyright (c) 2026 Brian Mingus. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brian Mingus
-/

module
/- Source paper attribution (adapted work):
Brian Mingus, "Universal resource laws for quantum learning and measurement".
Copyright (c) 2026 Brian Mingus. https://doi.org/10.83249/73jk-ax37
Version 1, https://hexagonmath.org/2612.12543v1
Licensed under CC BY 4.0, https://creativecommons.org/licenses/by/4.0/
The paper is provided as is, without warranties, to the extent permitted by law.
See CC BY 4.0 Section 5, https://creativecommons.org/licenses/by/4.0/legalcode.en#s5
Modifications: I adapted the companion proofs to the Lean module system and the
Papers.quantum_learning_and_measurement namespace. See README.md for details.
Companion code (Apache 2.0): https://github.com/mingusb/quantum-learning-and-measurement
-/

public import Papers.quantum_learning_and_measurement.BandAnalytic

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-! The measured detector converse, directly from an absolutely continuous
family of solutions. Records may take values in any finite type. -/
noncomputable section
open Complex Real Filter Set Metric Topology Asymptotics
namespace QuantumLearning.Band
open MeasureTheory
open scoped InnerProductSpace

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]

variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W]
variable {ι : Type*} [Fintype ι]

/-- Kraus operators with the whole environment retained in each branch. -/
structure Instrument (m : ι → V →L[ℂ] W) : Prop where
  /-- `Instrument.complete` has type `∀ v w : V, ∑ i, ⟪m i v,m i w⟫_ℂ = ⟪v,w⟫_ℂ`. -/
  complete : ∀ v w : V, ∑ i, ⟪m i v,m i w⟫_ℂ = ⟪v,w⟫_ℂ

variable {m : ι → V →L[ℂ] W}

/-- `law` is given by `‖m i v‖^2`. -/
def law (m : ι → V →L[ℂ] W) (v : V) (i : ι) := ‖m i v‖^2

theorem Instrument.sum (M : Instrument m) (v : V) : ∑ i, law m v i = ‖v‖^2 := by
  have h := M.complete v v
  simp only [inner_self_eq_norm_sq_to_K] at h
  rw [← Complex.ofReal_inj,ofReal_sum]
  simp only [law,ofReal_pow]
  exact h

namespace Dynamics

variable {D : Dynamics V} {ψ : ℂ → ℝ → V} {u : V} {e w : ℝ → V}

/-- `records` is given by `law m (ψ (edge x) D.T) i`. -/
def records (D : Dynamics V) (ψ : ℂ → ℝ → V) (m : ι → V →L[ℂ] W) (i : ι) (x : ℝ) :=
  law m (ψ (edge x) D.T) i

/-- `amplitudes` is given by `⟪m i (e D.T),m i (D.output ψ z)⟫_ℂ`. -/
def amplitudes (D : Dynamics V) (ψ : ℂ → ℝ → V) (e : ℝ → V) (m : ι → V →L[ℂ] W)
    (i : ι) (z : ℂ) : ℂ := ⟪m i (e D.T),m i (D.output ψ z)⟫_ℂ

omit [Fintype ι] in
lemma amplitudes_bound (D : Dynamics V) (ψ : ℂ → ℝ → V) (e : ℝ → V)
    (m : ι → V →L[ℂ] W) (i : ι) (x : ℝ) :
    ‖D.amplitudes ψ e m i (edge x)‖^2 ≤ law m (e D.T) i * D.records ψ m i x := by
  rw [amplitudes,output_eq (edge_re x).ge,records,law,law,←mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (norm_inner_le_norm _ _) _

lemma Reference.laws (F : D.Reference e w u) (S : D.Solution ψ u) (M : Instrument m) :
    Laws (law m (e D.T)) (D.records ψ m) where
  p0 i := sq_nonneg _
  p1 := by rw [M.sum,F.unit D.T ⟨D.T0,le_rfl⟩,one_pow]
  q0 i x := sq_nonneg _
  q1 x := by
    change ∑ i, law m (ψ (edge x) D.T) i = 1
    rw [M.sum,S.edge_norm,one_pow]
  cont i := by
    have hc : Continuous (fun x => ψ (edge x) D.T) := by
      have he : Continuous edge := by unfold edge; fun_prop
      simpa only [Function.comp_def,output_eq (edge_re _).ge] using S.output_cont.comp he
    exact ((m i).continuous.comp hc).norm.pow 2

variable [CompleteSpace V]

lemma Reference.readout (F : D.Reference e w u) (S : D.Solution ψ u) (M : Instrument m) :
    Readout (D.amplitudes ψ e m) (law m (e D.T)) (D.cost w) where
  regular i := by
    let L := (innerSL ℂ (m i (e D.T))).comp (m i)
    change Regular (⇑L ∘ D.output ψ)
    refine ⟨fun z hz => L.differentiableAt.comp z (S.output_diff hz),
      fun _ _ => (L.continuous.comp S.output_cont).continuousAt,‖L‖,?_⟩
    intro z hz
    rw [Function.comp_apply,output_eq hz]
    exact (L.le_opNorm _).trans
      (mul_le_of_le_one_right (norm_nonneg _) (S.contract hz ⟨D.T0,le_rfl⟩))
  radial i := by
    let L := (innerSL ℂ (m i (e D.T))).comp (m i)
    have hl := (L.continuous.tendsto _).comp (F.radial S)
    have he : L (e D.T) = ↑(law m (e D.T) i) := by
      simp [L,law,inner_self_eq_norm_sq_to_K]
    rw [he] at hl
    refine hl.congr' ?_
    filter_upwards [eventually_ge_atTop (0:ℝ)] with y hy
    rw [amplitudes,output_eq (z := ↑y) hy]
    rfl
  budget y hy := by
    simp only [amplitudes,output_eq (z := ↑y) hy.le,M.complete]
    exact (le_add_of_nonneg_right (mul_nonneg (half_pos hy).le (sq_nonneg _))).trans
      (F.budget S hy)

/-- The finite-readout converse, from the dynamics, reference and one
common instrument. No analytic continuation hypothesis on amplitudes,
probability floor or support condition on the reference is needed. -/
theorem detector_converse (F : D.Reference e w u) (S : D.Solution ψ u) (M : Instrument m) :
    (∫⁻ x : ℝ, entropy (law m (e D.T)) (law m (ψ (edge x) D.T))) ≤
         ENNReal.ofReal (2*π*D.cost w) :=
  entropy_integral (F.laws S M) (F.readout S M) (D.amplitudes_bound ψ e m)

/-- One acceptance outcome is certain on the null path. A band-wide
upper bound δ on its probability forces this much interaction cost. -/
theorem detector_scan (F : D.Reference e w u) (S : D.Solution ψ u) (M : Instrument m)
    (i : ι) (h0 : law m (e D.T) i = 1) {a b δ : ℝ} (hab : a < b) (hd : 0 < δ)
    (hmiss : ∀ x ∈ Ioo a b, D.records ψ m i x ≤ δ) :
    (b-a)*Real.log (1/δ) ≤ 2*π*D.cost w := by
  classical
  have R := F.readout S M
  have hh (j : ι) (hj : j ≠ i) : m j (e D.T) = 0 := by
    have hL := F.laws S M
    have hp := Finset.sum_le_sum_of_subset_of_nonneg
      (s := {i,j}) (Finset.subset_univ _) (fun k _ _ => hL.p0 k)
    rw [Finset.sum_pair hj.symm,h0,hL.p1] at hp
    have hz : law m (e D.T) j = 0 := by linarith [hL.p0 j]
    simpa [law] using hz
  have he (z : ℂ) : ∑ j, D.amplitudes ψ e m j z = D.amplitudes ψ e m i z :=
    Finset.sum_eq_single_of_mem i (Finset.mem_univ _) (fun j _ hji => by
      simp [amplitudes,hh j hji])
  have ha (x : ℝ) : ‖D.amplitudes ψ e m i (edge x)‖ ≤ 1 :=
    (Finset.single_le_sum (fun j _ => norm_nonneg (D.amplitudes ψ e m j (edge x)))
      (Finset.mem_univ i)).trans
        (sum_norm_bound (F.laws S M) (D.amplitudes_bound ψ e m) x)
  refine scan_lower hab (R.regular i) (by simpa [h0] using R.radial i)
    (fun y hy => by simpa only [he] using R.budget y hy) ha hd ?_
  intro x hx
  have h := D.amplitudes_bound ψ e m i x
  rw [h0,one_mul] at h
  exact h.trans (hmiss x hx)

section Closure

variable {U Y : ℕ → Type*}
  [∀ n, NormedAddCommGroup (U n)] [∀ n, InnerProductSpace ℂ (U n)] [∀ n, CompleteSpace (U n)]
  [∀ n, NormedAddCommGroup (Y n)] [∀ n, InnerProductSpace ℂ (Y n)]

/-- Approximation can vary Hilbert spaces, time horizons, reference paths,
instruments and controllers. Only the alphabet must stay fixed. -/
theorem detector_limit
    {d : ∀ n, Dynamics (U n)} {r b : ∀ n, ℝ → U n} {a : ∀ n, U n}
    {ξ : ∀ n, ℂ → ℝ → U n} {l : ∀ n, ι → U n →L[ℂ] Y n}
    (F : ∀ n, (d n).Reference (r n) (b n) (a n))
    (S : ∀ n, (d n).Solution (ξ n) (a n))
    (M : ∀ n, Instrument (l n))
    {p : ι → ℝ} {q : ι → ℝ → ℝ}
    (hP : ∀ i, Tendsto (fun n => law (l n) (r n (d n).T) i) atTop (𝓝 (p i)))
    (hQ : ∀ i x, Tendsto (fun n => (d n).records (ξ n) (l n) i x) atTop (𝓝 (q i x))) :
    (∫⁻ x : ℝ, entropy p (fun i => q i x)) ≤
      liminf (fun n => ENNReal.ofReal (2*π*(d n).cost (b n))) atTop :=
  entropy_closure (fun n => (F n).laws (S n) (M n))
    (fun n => (F n).readout (S n) (M n))
    (fun n => (d n).amplitudes_bound (ξ n) (r n) (l n)) hP hQ

end Closure
end Dynamics
end QuantumLearning.Band
end

end Papers.quantum_learning_and_measurement
