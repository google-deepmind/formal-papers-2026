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

public import Papers.quantum_learning_and_measurement.ResetBridgeUpper

@[expose] public section

namespace Papers.quantum_learning_and_measurement

open Matrix Filter Topology
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate
open _root_.Papers.quantum_learning_and_measurement.Phase
    _root_.Papers.quantum_learning_and_measurement.Phase.Metrology QuantumLearning.Reset

noncomputable section
namespace QuantumLearning.PaperAudit.Middle.Mixing
variable {n : Type} [Fintype n] [DecidableEq n] [Nonempty n]
variable {V : Submodule ℝ (Mat n)} {X C D : Mat n} {M : ℕ} {t : ℝ}
variable {α : Type} {u : α → ℝ} {l : Filter α}

/-! D158. A small admixture of a fixed process changes both attainable values
continuously. We use the original optimizers and restore the respective budgets.
The midpoint need not be invertible. -/

omit [Nonempty n] [DecidableEq n] in
private lemma rp_blend (X C Z : Mat n) (t : ℝ) :
    rp (blend X C t) Z = (1 - t) * rp X Z + t * rp C Z := by
  linarith only [blend_loss X C Z t]

omit [Nonempty n] [DecidableEq n] in
private lemma rp_limit (X C Z : Mat n) (hu : Tendsto u l (𝓝 1)) :
    Tendsto (fun i => rp (blend X C (u i)) Z) l (𝓝 (rp C Z)) := by
  simp_rw [rp_blend]
  simpa using (((tendsto_const_nhds (x := (1 : ℝ))).sub hu).mul
    (tendsto_const_nhds (x := rp X Z))).add (hu.mul (tendsto_const_nhds (x := rp C Z)))

private lemma dilute_limit {b q : ℝ} {y : α → ℝ} (hb : 0 < b) (hq : q ≤ b)
    (hy : Tendsto y l (𝓝 q)) :
    Tendsto (fun i => max (1 : ℝ) (y i / b)) l (𝓝 1) := by
  have h := (tendsto_const_nhds (x := (1 : ℝ))).max (hy.div_const b)
  rwa [max_eq_left ((div_le_one hb).mpr hq)] at h

omit [Nonempty n] [DecidableEq n] in
private lemma positive_second {H : n → Mat n} (hH : ∀ i, (H i).PosSemidef)
    (f : n → ℝ) : (second H f).PosSemidef :=
  effects_psd fun i => (hH i).smul (sq_nonneg _)

private lemma shrink {H : n → Mat n} {f : n → ℝ} {s : ℝ}
    (hv : traceless V) (hx : X.PosSemidef) (D : Mat n) (hp : legal V C M H f)
    (hs : 0 ≤ s) (hs' : s ≤ 1) (hb : s * rp X (second H f) ≤ 1 / M) :
    s * |rp D (moment H f)| ≤ reportCap V X D M := by
  have h : legal V X M H (fun i => s * f i) := by
    refine ⟨hp.1, hp.2.1, fun i => ?_, ?_⟩
    · rw [abs_mul,abs_of_nonneg hs]
      exact (mul_le_of_le_one_left (abs_nonneg _) hs').trans (hp.2.2.1 i)
    · have he : second H (fun i => s * f i) = s^2 • second H f := by
        simp only [second,moment,Finset.smul_sum,mul_pow,mul_smul]
      rw [he,rp_smul,sq,mul_assoc]
      exact (mul_le_of_le_one_left
        (mul_nonneg hs (rp_nonneg hx (positive_second hp.1 f))) hs').trans hb
  have he : moment H (fun i => s * f i) = s • moment H f := by
    simp only [moment,Finset.smul_sum,mul_smul]
  have h' := cap_bound hv hx D h
  rwa [he,rp_smul,abs_mul,abs_of_nonneg hs] at h'

theorem report_mixture (hv : traceless V) (hc : proc V C) (hx : proc V X)
    (D : Mat n) (ht : 0 ≤ t) (ht' : t ≤ 1) (M : ℕ) :
    reportValue V (blend X C t) (t • D) M ≤ reportValue V C D M := by
  obtain ⟨⟨H,f⟩,hp,he⟩ := (cap_greatest hv (hx.blend hc ht ht').1 (t • D) M).1
  change legal V (blend X C t) M H f at hp
  change |rp (t • D) (moment H f)| = _ at he
  rw [rp_comm,rp_smul,rp_comm _ D,abs_mul,abs_of_nonneg ht] at he
  unfold reportValue
  rw [← he]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  apply shrink hv hc.1 D hp ht ht'
  refine le_trans ?_ hp.2.2.2
  rw [rp_blend]
  exact le_add_of_nonneg_left
    (mul_nonneg (sub_nonneg.mpr ht') (rp_nonneg hx.1 (positive_second hp.1 f)))

theorem report_limit (hv : traceless V) (hc : proc V C) (hx : proc V X)
    (D : Mat n) (hm : 0 < M) (hu : Tendsto u l (𝓝 1))
    (hu' : ∀ᶠ i in l, u i ∈ Set.Icc (0 : ℝ) 1) :
    Tendsto (fun i => reportValue V (blend X C (u i)) (u i • D) M)
      l (𝓝 (reportValue V C D M)) := by
  obtain ⟨⟨H,f⟩,hp,he⟩ := (cap_greatest hv hc.1 D M).1
  change legal V C M H f at hp
  change |rp D (moment H f)| = _ at he
  let d (i : α) := max 1 (rp (blend X C (u i)) (second H f) / (1 / M))
  have hb : (0:ℝ) < 1 / M := by positivity
  have hd : Tendsto d l (𝓝 1) :=
    dilute_limit hb hp.2.2.2 (rp_limit X C _ hu)
  have hl : Tendsto (fun i => M * ((d i)⁻¹ * (u i * reportCap V C D M))) l
      (𝓝 (reportValue V C D M)) := by
    simpa [reportValue] using (tendsto_const_nhds (x := (M:ℝ))).mul
      ((hd.inv₀ one_ne_zero).mul (hu.mul (tendsto_const_nhds (x := reportCap V C D M))))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hl tendsto_const_nhds ?_
    (hu'.mono fun i hi => report_mixture hv hc hx D hi.1 hi.2 M)
  filter_upwards [hu'] with i hi
  have hd1 : 1 ≤ d i := le_max_left _ _
  have hd0 := zero_lt_one.trans_le hd1
  have hb' : (d i)⁻¹ * rp (blend X C (u i)) (second H f) ≤ 1 / M :=
    (inv_mul_le_iff₀ hd0).mpr ((div_le_iff₀ hb).mp (le_max_right 1 _))
  have hs := shrink hv (hx.blend hc hi.1 hi.2).1 (u i • D) hp
    (inv_nonneg.mpr hd0.le) (inv_le_one_of_one_le₀ hd1) hb'
  rw [rp_comm,rp_smul,rp_comm _ D,abs_mul,abs_of_nonneg hi.1,he] at hs
  exact mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg _)

theorem block_limit (hv : traceless V) (hc : proc V C) (hx : proc V X)
    (hd : ∀ F, tester V F → (D * F).trace = 0)
    (hu : Tendsto u l (𝓝 1)) (hu' : ∀ᶠ i in l, u i ∈ Set.Icc (0 : ℝ) 1) (k : ℕ) :
    Tendsto (fun i => blockValue V (blend X C (u i)) (u i • D) k)
      l (𝓝 (blockValue V C D k)) := by
  obtain ⟨Z,⟨hz,hb⟩,he⟩ := (block_greatest hv hc D k).1
  let d (i : α) := max 1 (scaledLoss k (blend X C (u i)) Z / (7/25))
  have hq : Tendsto (fun i => scaledLoss k (blend X C (u i)) Z) l
      (𝓝 (scaledLoss k C Z)) :=
    (tendsto_const_nhds (x := (k:ℝ))).mul
      ((tendsto_const_nhds (x := (1:ℝ))).sub (rp_limit X C Z hu))
  have h1 : Tendsto d l (𝓝 1) := dilute_limit (by norm_num) hb hq
  have hl : Tendsto (fun i => u i * blockValue V C D k / d i) l
      (𝓝 (blockValue V C D k)) := by
    have hdiv := (hu.mul (tendsto_const_nhds (x := blockValue V C D k))).div h1 one_ne_zero
    rw [one_mul,div_one] at hdiv
    exact hdiv
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hl tendsto_const_nhds ?_
    (hu'.mono fun i hi => phase_mixture hv hc hx hd hi.1 hi.2 k)
  filter_upwards [hu'] with i hi
  have hd' (F) (hf : tester V F) : ((u i • D) * F).trace = 0 := by
    rw [Matrix.smul_mul,trace_smul,hd F hf,smul_zero]
  have hs := phase_dilution hv (hx.blend hc hi.1 hi.2) hd' hz k
  rw [signal,Matrix.smul_mul,trace_smul,norm_smul,Real.norm_of_nonneg hi.1,mul_left_comm] at hs
  rw [div_le_iff₀ (show 0 < d i from zero_lt_one.trans_le (le_max_left _ _)),← he]
  exact hs

theorem family_limit {L : Set (List ℕ)} (hL : Schedules M L)
    (hv : traceless V) (hc : proc V C) (hx : proc V X)
    (hd : ∀ F, tester V F → (D * F).trace = 0)
    (hu : Tendsto u l (𝓝 1)) (hu' : ∀ᶠ i in l, u i ∈ Set.Icc (0 : ℝ) 1) :
    Tendsto (fun i => familyNorm L (blockValue V (blend X C (u i)) (u i • D)))
      l (𝓝 (familyNorm L (blockValue V C D))) := by
  let b (i : α) := blockValue V (blend X C (u i)) (u i • D)
  obtain ⟨p,hp,he⟩ := (family_greatest hL (blockValue V C D)).1
  have hl : Tendsto (fun i => pathNorm (b i) p) l (𝓝 (familyNorm L (blockValue V C D))) := by
    rw [← he]
    simp_rw [pathNorm,path_index]
    exact (tendsto_finsetSum _ fun j _ =>
      (block_limit hv hc hx hd hu hu' (p.get j)).pow 2).sqrt
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hl tendsto_const_nhds
    (Eventually.of_forall fun i => path_le hL hp (b i)) ?_
  filter_upwards [hu'] with i hi
  obtain ⟨q,hq,heq⟩ := (family_greatest hL (b i)).1
  refine heq.symm.trans_le ((path_mono ?_ ?_).trans (path_le hL hq (blockValue V C D)))
  · exact fun k _ => block_nonneg hv (hx.blend hc hi.1 hi.2) _ k
  · exact fun k _ => phase_mixture hv hc hx hd hi.1 hi.2 k

end QuantumLearning.PaperAudit.Middle.Mixing

end

end Papers.quantum_learning_and_measurement
