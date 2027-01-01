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

public import Papers.quantum_learning_and_measurement.StopBridgeLayout
public import Papers.quantum_learning_and_measurement.StopBridgeRecord

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# A finite experiment with a quantum archive

The entire outcome law is specified on parameter space before any
direction is chosen. At a boundary an instrument may process the whole
archive and choose an independent prefix rule on each result. Subsequent
instruments may act jointly on the old archive and the new output.
The external record can retain or merge the intermediate labels.
-/

open Matrix Phase Phase.Metrology Finset
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate Kronecker

noncomputable section
namespace QuantumLearning.StopBridge

open StopHull StopTail

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {Ω α : Type} [Fintype Ω] [Fintype α] [DecidableEq α]

/-- `line` is given by `f (x • v)`. -/
def line (v : E) {T : Type} (f : E → T) (x : ℝ) := f (x • v)

/-- `observe` is given by `fun y => line v (P y)`. -/
def observe (v : E) (P : Ω → E → ℝ) := fun y => line v (P y)

/-- `marginal` is given by `∑ i, P i y x`. -/
def marginal {ι : Type} [Fintype ι] (P : ι → Ω → E → ℝ) (y : Ω) (x : E) :=
  ∑ i, P i y x

namespace Block

variable (b : Block E) {A : Fin b.count → Type}
    [∀ i, Fintype (A i)] [∀ i, DecidableEq (A i)]
    {C : ∀ i, Operation (b.rows i) (A i)}

/-- `output` is given by `outputAt b.grid C (fun j => Unitary.matrix ((b.gates j).U x)) i`. -/
def output (C : ∀ i, Operation (b.rows i) (A i)) (i : Fin b.count) (x : E) :=
  outputAt b.grid C (fun j => Unitary.matrix ((b.gates j).U x)) i

omit [∀ i, Fintype (A i)] [∀ i, DecidableEq (A i)] in
theorem output_regular (C : ∀ i, Operation (b.rows i) (A i)) (v : E) (i : Fin b.count) :
    Regular (line v (b.output C i)) :=
  fresh_regular b.grid C (f := b.input v) (S := b.slice)
    (fun x j => (b.gates j).choi_proc v x) (fun j => (b.gates j).choi_deriv v) i

omit [∀ i, DecidableEq (A i)] in
theorem output_normalized (hc : Prefix b.grid b.slice C) (v : E) (t : ℝ) :
    ∑ i, mass (line v (b.output C i)) t = 1 :=
  hc.normalized (f := b.input v) (fun x j => (b.gates j).choi_proc v x) t

omit [∀ i, DecidableEq (A i)] in
theorem quantum_step (hc : Prefix b.grid b.slice C) (v : E) (next : Fin b.count → Layout E) :
    (∑ i, qfi (line v (b.output C i))) +
      ∑ i, mass (line v (b.output C i)) 0 * (next i).value v ≤
      (Layout.node b next).value v := by
  classical
  have h := hc.quantum (f := b.input v) (s := b.speed v)
    (fun x j => (b.gates j).choi_proc v x) (fun j => (b.gates j).choi_deriv v)
    (fun j => Classical.choice ((b.gates j).lift v))
  refine (add_le_add h.2 (le_of_eq ?_)).trans (Layout.upper b next v h.1)
  exact sum_congr rfl fun i _ =>
    congrArg (· * (next i).value v) (weights_apply b.grid C (b.input v) i).symm

end Block

/-- The record alphabet is common to all branches. Branch-specific
POVMs may encode the full history in it by assigning zero effects to
unused labels. -/
inductive Archive (Ω : Type) [Fintype Ω] :
    Layout E → {α : Type} → [Fintype α] → [DecidableEq α] →
    (E → Mat α) → (Ω → E → ℝ) → Prop
  | measure {α : Type} [Fintype α] [DecidableEq α] (X : E → Mat α) {H : Ω → Mat α}
      (h : POVM H) : Archive Ω .done X (fun y x => rp (H y) (X x))
  | process {α ι : Type} [Fintype α] [DecidableEq α] [Fintype ι]
      {A : ι → Type} [∀ i, Fintype (A i)] [∀ i, DecidableEq (A i)]
      {C : ∀ i, Operation α (A i)} {t : Layout E} {X : E → Mat α} {P : ι → Ω → E → ℝ}
      (hc : Complete C) (next : ∀ i, Archive Ω t ((C i).push ∘ X) (P i)) :
      Archive Ω t X (marginal P)
  | step {α : Type} [Fintype α] [DecidableEq α]
      {b : Block E} {A : Fin b.count → Type} [∀ i, Fintype (A i)] [∀ i, DecidableEq (A i)]
      {C : ∀ i, Operation (b.rows i) (A i)} {child : Fin b.count → Layout E}
      {X : E → Mat α} {P : Fin b.count → Ω → E → ℝ}
      (hc : Prefix b.grid b.slice C)
      (next : ∀ i, Archive Ω (child i) (fun x => X x ⊗ₖ b.output C i x) (P i)) :
      Archive Ω (.node b child) X (marginal P)

/-- Fields of `Estimate` for A finite experiment with a quantum archive: `smooth`, `total`,
`bound`. -/
structure Estimate (T : Layout E) (v : E) (X : E → Mat α) (P : Ω → E → ℝ) : Prop where
  /-- `Estimate.smooth` has type `Smooth (observe v P)`. -/
  smooth : Smooth (observe v P)
  /-- `Estimate.total` has type `∀ t, ∑ y, observe v P y t = mass (line v X) t`. -/
  total : ∀ t, ∑ y, observe v P y t = mass (line v X) t
  /-- `Estimate.bound` has type `StopFilter.information (observe v P) ≤ qfi (line v X) + mass
  (line v X) 0 * T.value v`. -/
  bound : StopFilter.information (observe v P) ≤ qfi (line v X) + mass (line v X) 0 * T.value v

namespace Estimate

variable {v : E} {T : Layout E} {X : E → Mat α}

theorem terminal {H : Ω → Mat α} (h : POVM H) (hx : Regular (line v X)) :
    Estimate .done v X (fun y x => rp (H y) (X x)) := by
  refine ⟨⟨fun y t => rp_nonneg (h.positive y) (hx.psd t),
    fun y => (hasDerivAt_rp hx.diff.hasDerivAt (H y)).differentiableAt⟩,
    h.read_total (line v X),?_⟩
  rw [Layout.value,mul_zero,add_zero]
  exact h.le_qfi hx

variable {ι : Type} [Fintype ι] {A : ι → Type}
  [∀ i, Fintype (A i)] [∀ i, DecidableEq (A i)]
  {C : ∀ i, Operation α (A i)} {R : ι → Ω → E → ℝ}

theorem processing (hc : Complete C) (hx : Regular (line v X))
    (ih : ∀ i, Estimate T v ((C i).push ∘ X) (R i)) :
    Estimate T v X (marginal R) := by
  have hs := fun i => (ih i).smooth
  refine ⟨merge_smooth hs,fun t => ?_,(merge_information hs).trans ?_⟩
  · change ∑ y, ∑ i, observe v (R i) y t = _
    rw [sum_comm]
    exact (sum_congr rfl fun i _ => (ih i).total t).trans (hc.mass_preserved (line v X) t)
  · refine (sum_le_sum fun i _ => (ih i).bound).trans ?_
    rw [sum_add_distrib,← Finset.sum_mul]
    exact add_le_add (hc.processing hx)
      (le_of_eq (congrArg (· * T.value v) (hc.mass_preserved (line v X) 0)))

variable {b : Block E} {child : Fin b.count → Layout E}
  {B : Fin b.count → Type} [∀ i, Fintype (B i)] [∀ i, DecidableEq (B i)]
  {D : ∀ i, Operation (b.rows i) (B i)} {Q : Fin b.count → Ω → E → ℝ}

omit [∀ i, DecidableEq (B i)] [DecidableEq α] in
theorem advance (hc : Prefix b.grid b.slice D) (hx : Regular (line v X))
    (ih : ∀ i, Estimate (child i) v (fun x => X x ⊗ₖ b.output D i x) (Q i)) :
    Estimate (.node b child) v X (marginal Q) := by
  classical
  have hs := fun i => (ih i).smooth
  let f := line v X
  let g := fun i => line v (b.output D i)
  have hg : ∀ i, Regular (g i) := b.output_regular D v
  have hn : ∀ t, ∑ i, mass (g i) t = 1 := b.output_normalized hc v
  refine ⟨merge_smooth hs,fun t => ?_,(merge_information hs).trans ?_⟩
  · change ∑ y, ∑ i, observe v (Q i) y t = _
    rw [sum_comm]
    refine (sum_congr rfl fun i _ => (ih i).total t).trans ?_
    change ∑ i, mass (attach f (g i)) t = mass f t
    simp only [fun i => mass_attach f (hg i),← Finset.mul_sum,hn,mul_one]
  · refine (sum_le_sum fun i _ => (ih i).bound).trans ?_
    change ∑ i, (qfi (attach f (g i)) + mass (attach f (g i)) 0 * (child i).value v) ≤ _
    rw [sum_add_distrib,archive_additivity hx hg hn]
    simp only [fun i => mass_attach f (hg i),mul_assoc,← Finset.mul_sum,add_assoc]
    dsimp only [f]
    rw [← mul_add]
    exact add_le_add_right (mul_le_mul_of_nonneg_left (b.quantum_step hc v child)
      (hx.mass_nonneg 0)) _

end Estimate

variable {v : E} {T : Layout E} {X : E → Mat α} {P : Ω → E → ℝ}

theorem Archive.estimate (h : Archive Ω T X P) (hx : Regular (line v X)) :
    Estimate T v X P := by
  induction h with
  | measure _ hh => exact Estimate.terminal hh hx
  | @process α ι _ _ _ A _ _ C t X P hc _ ih =>
    exact Estimate.processing hc hx fun i => ih i ((C i).regular hx)
  | @step α _ _ b A _ _ C child X P hc _ ih =>
    exact Estimate.advance hc hx fun i => ih i (hx.product (b.output_regular C v i))

/-- No analytic or full-rank assumption. Initial mixed states and all
randomizations are allowed, with a different rule at each history. -/
def Physical (T : Layout E) (P : Ω → E → ℝ) :=
  ∃ (α : Type) (_ : Fintype α) (_ : DecidableEq α) (X : Mat α),
    X.PosSemidef ∧ X.trace = 1 ∧ Archive Ω T (fun _ => X) P

theorem Physical.upper (h : Physical T P) (v : E) :
    Smooth (observe v P) ∧ (∀ t, ∑ i, observe v P i t = 1) ∧
      StopFilter.information (observe v P) ≤ T.value v := by
  obtain ⟨α,_,_,X,hx,ht,hr⟩ := h
  have he := hr.estimate (v := v) ⟨fun _ => hx,differentiableAt_const _⟩
  refine ⟨he.smooth,fun t => ?_,?_⟩
  · simpa only [mass,line,ht,Complex.one_re] using he.total t
  · have hb := he.bound
    change StopFilter.information _ ≤ qfi (fun _ => X) + (X.trace.re) * T.value v at hb
    simpa only [qfi_constant,ht,Complex.one_re,one_mul,zero_add] using hb

theorem Physical.variance_bound (h : Physical T P) (Y : Ω → ℝ) (v : E) :
    deriv (mean Y (observe v P)) 0 ^ 2 ≤ variance Y (observe v P) * T.value v := by
  obtain ⟨hs,hn,hb⟩ := h.upper v
  have hv : 0 ≤ variance Y (observe v P) :=
    sum_nonneg fun i _ => mul_nonneg (sq_nonneg _) (hs.nonneg i 0)
  exact (hs.calibration hn Y).trans (mul_le_mul_of_nonneg_left hb hv)


end QuantumLearning.StopBridge
end

end Papers.quantum_learning_and_measurement
