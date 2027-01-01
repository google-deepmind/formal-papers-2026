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

public import Papers.quantum_learning_and_measurement.CombFactorPadding
public import Papers.quantum_learning_and_measurement.CombFactorOpen

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Uniform control of every finite-time Choi response

Columnwise pulse error controls a whole turn. Joint convergence in
cutoff and circle coordinate passes through the serial contractions.
Compactness gives uniform convergence including the reference point.
-/

noncomputable section
namespace QuantumLearning.CombFactor
open Matrix Filter Finset
open scoped Matrix Topology ComplexConjugate InnerProductSpace ComplexOrder

variable {P : List Port} {G : Register} {κ : ℝ} {c : Circuit P}

open scoped Matrix.Norms.Elementwise

theorem cut_limit {A B : Type} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
    {g : PulseGate A B} {U : ℂ → Matrix B A ℂ}
    (hk : 0 < κ) (hr : ∀ i j, DiskRational (fun z => U z i j))
    (h : g.Implements κ U) (aux : B) (z : boundary) (e : Bool) (b : B) (i : A) :
    Tendsto (fun s : ℕ × boundary => (g.cut aux s.1).full κ s.2 (b,e) i)
      (atTop ×ˢ 𝓝 z) (𝓝 (if e then 0 else U z b i)) := by
  let v : boundary → ℂ := fun w => if e then 0 else U w b i
  have hc : ContinuousAt v z := by
    cases e
    · exact ((hr b i).analytic (mem_boundary.mp z.property).le).continuousAt.comp
        continuous_subtypeVal.continuousAt
    · exact continuousAt_const
  have ht := hc.tendsto.comp
    (tendsto_snd : Tendsto Prod.snd ((atTop : Filter ℕ) ×ˢ 𝓝 z) (𝓝 z))
  have he := ((Pulse.error_limit g.pulses).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))).abs.comp
    (tendsto_fst : Tendsto Prod.fst (atTop ×ˢ 𝓝 z) (atTop : Filter ℕ))
  rw [abs_zero] at he
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hε' := half_pos hε
  filter_upwards [Metric.tendsto_nhds.mp ht _ hε', he.eventually_lt_const hε'] with s hs hs'
  have hb := (g.cut aux s.1).branch_error hk h s.2 (mem_boundary.mp s.2.property) e b i
  apply lt_of_le_of_lt (dist_triangle _ (v s.2) _)
  have hd : dist ((g.cut aux s.1).full κ s.2 (b,e) i) (v s.2) < ε / 2 := by
    rw [dist_eq_norm]
    exact hb.trans_lt hs'
  simpa only [add_halves] using! add_lt_add hd hs

theorem Plan.amplitude_limit (q : Plan κ c) (hk : 0 < κ) (hc : c.Inner) (z : boundary) :
    Tendsto (fun s : ℕ × boundary => (q.build s.1).amplitude κ s.2)
      (atTop ×ˢ 𝓝 z) (𝓝 (pad (c.amplitude z) (clean P))) := by
  induction q with
  | start =>
    have he : ∀ s : ℕ × boundary,
        ((Plan.start (κ := κ)).build s.1).amplitude κ s.2 =
          pad (Circuit.start.amplitude z) (clean []) := fun s =>
      (Plan.start (κ := κ)).padded s.1
    exact tendsto_const_nhds.congr' (Eventually.of_forall fun s => (he s).symm)
  | @add P p pre U old g h aux ih =>
    rw [Circuit.Inner] at hc
    have ht := ih hc.1
    apply tendsto_pi_nhds.mpr
    rintro ⟨b,a,k⟩
    apply tendsto_pi_nhds.mpr
    rintro ⟨d,e,f⟩
    simp only [build, Apparatus.amplitude, Circuit.amplitude, clean,
      assemble_flags, pad_step]
    apply tendsto_finsetSum
    intro r _
    have hv := tendsto_pi_nhds.mp (tendsto_pi_nhds.mp ht k) (r,f)
    exact hv.mul (cut_limit hk hc.2.1 h aux z e (b,d) (a,r))

theorem Plan.response_limit (q : Plan κ c) (hk : 0 < κ) (hc : c.Inner) (z : boundary) :
    Tendsto (fun s : ℕ × boundary => ((q.build s.1).response κ).top s.2)
      (atTop ×ˢ 𝓝 z) (𝓝 (c.response.top z)) := by
  have hcont : Continuous (fun A : Matrix (history P) (history P × flags P) ℂ => A * Aᴴ) :=
    continuous_id.matrix_mul continuous_id.matrix_conjTranspose
  have h := (hcont.tendsto _).comp (q.amplitude_limit hk hc z)
  simp only [Function.comp_def, pad_gram] at h
  simp only [Apparatus.response_top, Circuit.response_top]
  exact h

theorem Plan.uniform (q : Plan κ c) (hk : 0 < κ) (hc : c.Inner) :
    TendstoUniformlyOn (fun n => ((q.build n).response κ).top)
      c.response.top atTop boundary := by
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε hε
  have he : ∀ᶠ n in atTop, ∀ z : boundary,
      dist (c.response.top z) (((q.build n).response κ).top z) < ε := by
    apply circle_eventually
    intro z
    have ht := (continuousOn_iff_continuous_domRestrict.mp hc.continuous).tendsto z
    have hd := (ht.comp
      (tendsto_snd : Tendsto Prod.snd ((atTop : Filter ℕ) ×ˢ 𝓝 z) (𝓝 z))).dist
      (q.response_limit hk hc z)
    exact hd.eventually_lt_const (by simpa using hε)
  filter_upwards [he] with n hn
  exact fun z hz => hn ⟨z,hz⟩

end QuantumLearning.CombFactor


end

end Papers.quantum_learning_and_measurement
