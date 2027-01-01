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

public import Papers.quantum_learning_and_measurement.StopBridgeNuisance

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Fixing the nominal distribution at the very first decision

An arbitrary prefix instrument chooses the first duration. Conditional
archive processing and all later rules are unconstrained. This is also
the one-block model with a specified nominal duration law.
-/

open Matrix Phase Phase.Metrology Finset
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate Kronecker

noncomputable section
namespace QuantumLearning.StopBridge


open StopTail StopHull
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- `Block.payoff` is given by `StopHull.response b.count (b.total v) q ^ 2 + ∑ i : Fin b.count, q
i * (child i).value v`. -/
def Block.payoff (b : Block E) (child : Fin b.count → Layout E) (v : E) (q : ℕ → ℝ) :=
  StopHull.response b.count (b.total v) q ^ 2 + ∑ i : Fin b.count, q i * (child i).value v

/-- Given in fixing the nominal distribution at the very first decision. -/
inductive Given (b : Block E) (child : Fin b.count → Layout E) (q : ℕ → ℝ)
    {Ω : Type} [Fintype Ω] : (Ω → E → ℝ) → Prop
  | step {A : Fin b.count → Type} [∀ i, Fintype (A i)] [∀ i, DecidableEq (A i)]
      {C : ∀ i, Operation (b.rows i) (A i)} {R : Fin b.count → Ω → E → ℝ}
      (hc : Prefix b.grid b.slice C)
      (hq : ∀ i : Fin b.count, (b.output C i 0).trace.re = q i)
      (hn : ∀ i, Archive Ω (child i) (fun x => (1 : Mat Unit) ⊗ₖ b.output C i x) (R i)) :
      Given b child q (marginal R)

theorem response_congr {n : ℕ} {w q : ℕ → ℝ} (hw : ∀ j < n, w j = q j) (a : ℕ → ℝ) :
    StopHull.response n a w = StopHull.response n a q := by
  have ht : tail n w = tail n q := funext fun _ =>
    sum_congr rfl fun j hj => hw j (mem_Ico.mp hj).2
  rw [StopHull.response, StopHull.response, ht]

variable {b : Block E} {child : Fin b.count → Layout E} {q : ℕ → ℝ}
  {Ω : Type} [Fintype Ω] {P : Ω → E → ℝ}

theorem Given.starts (h : Given b child q P) : Starts (.node b child) P := by
  cases h with
  | step hc _ hn => exact .step hc hn

theorem Given.upper (h : Given b child q P) (v : E) :
    StopFilter.information (observe v P) ≤ b.payoff child v q := by
  cases h with
  | @step A _ _ C R hc hq hn =>
    let f := line v (fun _ => (1 : Mat Unit))
    let g := fun i => line v (b.output C i)
    have hf : Regular f := ⟨fun _ => PosSemidef.one, differentiableAt_const _⟩
    have hg : ∀ i, Regular (g i) := b.output_regular C v
    have ht : ∀ t, ∑ i, mass (g i) t = 1 := b.output_normalized hc v
    have hm (i) : mass (g i) 0 = q i := by simpa only [g,mass,line,zero_smul] using hq i
    have hb := hc.quantum (f := b.input v) (s := b.speed v)
      (fun x j => (b.gates j).choi_proc v x) (fun j => (b.gates j).choi_deriv v)
      (fun j => Classical.choice ((b.gates j).lift v))
    have hw : ∀ j < b.count, weights b.grid C (b.input v 0) j = q j := by
      intro j hj
      exact (weights_apply b.grid C (b.input v) ⟨j,hj⟩).trans (hm ⟨j,hj⟩)
    have hd := hb.2
    rw [response_congr hw] at hd
    have hs (i) := (hn i).estimate (v := v) (hf.product (hg i))
    refine (merge_information fun i => (hs i).smooth).trans
      ((sum_le_sum fun i _ => (hs i).bound).trans ?_)
    change ∑ i, (qfi (attach f (g i)) + mass (attach f (g i)) 0 * (child i).value v) ≤ _
    rw [sum_add_distrib, archive_additivity hf hg ht]
    have hzero : qfi f = 0 := qfi_constant 1
    have hone : mass f 0 = 1 := by simp [f, mass, line]
    simp only [fun i => mass_attach f (hg i), hzero, hone, zero_add, one_mul, hm]
    exact add_le_add_left hd _

variable [FiniteDimensional ℝ E]

theorem Given.qubit (u : b.Controls) {t : ℕ} (ht : StopFilter.Last b.count q t)
    {Z : Fin b.count → Type} [∀ i, Fintype (Z i)] {R : ∀ i, Z i → E → ℝ}
    (hn : ∀ i, QubitTree (child i) (R i)) :
    Given b child q (b.combine u q t R) := by
  classical
  obtain ⟨C, hc, he⟩ := b.filters u ht
  let r (i : Fin b.count) (z : Σ _ : Bool, Z i) (x : E) :=
    b.prob u q t i z.1 x * R i z.2 x
  have he' (i : Fin b.count) : b.output C i = b.state u q t i := funext (he i)
  change Given b child q (fun y : Block.Labels Z => r y.1 y.2)
  rw [← merge_tags r]
  refine .step hc (fun i => ?_) (fun i => ?_)
  · rw [he']
    have hm := (b.state_deriv u ht i 0).mass_zero
    simpa only [mass, line, zero_smul] using hm
  · apply Archive.relabel
    rw [he']
    have hh := Archive.read_continue (X := fun x => (1 : Mat Unit) ⊗ₖ b.state u q t i x)
      (Ω := fun _ : Bool => Z i) (R := fun _ => R i) (Block.detector_lift t i)
      (fun x => PosSemidef.one.kronecker (b.state_psd u ht i x)) (fun _ => (hn i).starts)
    simpa only [Block.detector_eq, Block.prob, r] using hh

end QuantumLearning.StopBridge
end

end Papers.quantum_learning_and_measurement
