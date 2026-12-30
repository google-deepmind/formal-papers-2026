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

public import Papers.quantum_learning_and_measurement.StopBridgeRisk

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Independent fresh experiments on arbitrary declared paths

A label can store any part of the schedule, including a starting time
and a duration. At each boundary an instrument can choose a different
next label on every result.
-/

open Matrix Phase Phase.Metrology Finset
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate Kronecker

noncomputable section
namespace QuantumLearning.StopBridge


namespace Declared

variable {E I : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Abbreviation for `∀ (_ : I) (α : Type) [Fintype α] [DecidableEq α], (E → Mat α) → Prop`. -/
abbrev Blocks (I E : Type) := ∀ (_ : I) (α : Type) [Fintype α] [DecidableEq α],
  (E → Mat α) → Prop

/-- `after` is given by `{l : List I | i :: l ∈ S}`. -/
def after (S : Set (List I)) (i : I) := {l : List I | i :: l ∈ S}
/-- `cost` is given by `(l.map u).sum`. -/
def cost (u : I → ℝ) (l : List I) := (l.map u).sum

/-- `Bounded` is given by `∀ (i : I) {α : Type} [Fintype α] [DecidableEq α] {Y : E → Mat α}, B i α
Y → Regular (line v Y) ∧ (∀ t, mass (line v Y) t = 1) ∧ qfi (line v Y) ≤ u i`. -/
def Bounded (B : Blocks I E) (v : E) (u : I → ℝ) :=
  ∀ (i : I) {α : Type} [Fintype α] [DecidableEq α] {Y : E → Mat α},
    B i α Y → Regular (line v Y) ∧ (∀ t, mass (line v Y) t = 1) ∧ qfi (line v Y) ≤ u i

/-- Protocol in independent fresh experiments on arbitrary declared paths. -/
inductive Protocol (B : Blocks I E) (Ω : Type) [Fintype Ω] :
    Set (List I) → {α : Type} → [Fintype α] → [DecidableEq α] →
    (E → Mat α) → (Ω → E → ℝ) → Prop
  | measure {α : Type} [Fintype α] [DecidableEq α] {S : Set (List I)}
      (X : E → Mat α) {H : Ω → Mat α} (hl : [] ∈ S) (hh : POVM H) :
      Protocol B Ω S X (fun y x => rp (H y) (X x))
  | process {α ι : Type} [Fintype α] [DecidableEq α] [Fintype ι]
      {A : ι → Type} [∀ i, Fintype (A i)] [∀ i, DecidableEq (A i)]
      {C : ∀ i, Operation α (A i)} {S : Set (List I)} {X : E → Mat α} {P : ι → Ω → E → ℝ}
      (hc : Complete C) (next : ∀ i, Protocol B Ω S ((C i).push ∘ X) (P i)) :
      Protocol B Ω S X (marginal P)
  | step {α β : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
      {S : Set (List I)} {X : E → Mat α} {Y : E → Mat β} {P : Ω → E → ℝ}
      (i : I) (hy : B i β Y) (hn : Protocol B Ω (after S i) (fun x => X x ⊗ₖ Y x) P) :
      Protocol B Ω S X P

variable {Ω α β : Type} [Fintype Ω] [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
  {X : E → Mat α} {Y : E → Mat β} {P : Ω → E → ℝ} {B : Blocks I E} {S : Set (List I)}
  {v : E} {u : I → ℝ} {z : ℝ}

/-- Fields of `Assessment` for independent fresh experiments on arbitrary declared paths:
`smooth`, `total`, `bound`. -/
structure Assessment (v : E) (X : E → Mat α) (P : Ω → E → ℝ) (z : ℝ) : Prop where
  /-- `Assessment.smooth` has type `Smooth (observe v P)`. -/
  smooth : Smooth (observe v P)
  /-- `Assessment.total` has type `∀ t, ∑ y, observe v P y t = mass (line v X) t`. -/
  total : ∀ t, ∑ y, observe v P y t = mass (line v X) t
  /-- `Assessment.bound` has type `StopFilter.information (observe v P) ≤ qfi (line v X) + mass
  (line v X) 0 * z`. -/
  bound : StopFilter.information (observe v P) ≤ qfi (line v X) + mass (line v X) 0 * z

omit [DecidableEq α] [DecidableEq β] in
theorem Assessment.step (hx : Regular (line v X)) (hy : Regular (line v Y))
    (ht : ∀ t, mass (line v Y) t = 1) {a : ℝ} (hb : qfi (line v Y) ≤ a)
    (hn : Assessment v (fun x => X x ⊗ₖ Y x) P (z - a)) :
    Assessment v X P z := by
  classical
  have hd := hy.mass_deriv
  rw [show mass (line v Y) = fun _ => 1 from funext ht] at hd
  have hz := hd.unique (hasDerivAt_const 0 _)
  refine ⟨hn.smooth,fun t => (hn.total t).trans ?_, hn.bound.trans ?_⟩
  · change mass (attach (line v X) (line v Y)) t = _
    rw [mass_attach _ hy,ht,mul_one]
  · change qfi (attach (line v X) (line v Y)) +
      mass (attach (line v X) (line v Y)) 0 * _ ≤ _
    rw [qfi_attach hx hy,mass_attach _ hy, ht, mul_one, mul_one, hz, mul_zero, add_zero]
    linarith only [mul_le_mul_of_nonneg_left hb (hx.mass_nonneg 0)]

theorem Protocol.estimate (h : Protocol B Ω S X P) (hb : Bounded B v u)
    (hx : Regular (line v X)) (hs : ∀ l ∈ S, cost u l ≤ z) :
    Assessment v X P z := by
  induction h generalizing z with
  | measure _ hl hh =>
    have ht := Estimate.terminal hh hx
    have hz : 0 ≤ z := by simpa [cost] using hs [] hl
    refine ⟨ht.smooth, ht.total, ht.bound.trans ?_⟩
    exact add_le_add_right (mul_le_mul_of_nonneg_left hz (hx.mass_nonneg 0)) _
  | @process α ι _ _ _ A _ _ C S X P hc _ ih =>
    have hn := fun i => ih i ((C i).regular hx) hs
    have hr := fun i => (hn i).smooth
    refine ⟨merge_smooth hr,fun t => ?_,(merge_information hr).trans ?_⟩
    · change ∑ y, ∑ i, observe v (P i) y t = _
      rw [sum_comm]
      exact (sum_congr rfl fun i _ => (hn i).total t).trans (hc.mass_preserved (line v X) t)
    · refine (sum_le_sum fun i _ => (hn i).bound).trans ?_
      rw [sum_add_distrib,← Finset.sum_mul]
      exact add_le_add (hc.processing hx)
        (le_of_eq (congrArg (· * z) (hc.mass_preserved (line v X) 0)))
  | step i hy _ ih =>
    obtain ⟨hr,ht,hu⟩ := hb i hy
    refine Assessment.step hx hr ht hu (ih (hx.product hr) ?_)
    intro l hl
    have hh := hs (i :: l) hl
    simp only [cost,List.map_cons,List.sum_cons] at hh
    exact le_sub_iff_add_le'.mpr hh

/-- `Physical` is given by `∃ (α : Type) (_ : Fintype α) (_ : DecidableEq α) (X : Mat α),
X.PosSemidef ∧ X.trace = 1 ∧ Protocol B Ω S (fun _ => X) P`. -/
def Physical (B : Blocks I E) (S : Set (List I)) (P : Ω → E → ℝ) :=
  ∃ (α : Type) (_ : Fintype α) (_ : DecidableEq α) (X : Mat α),
    X.PosSemidef ∧ X.trace = 1 ∧ Protocol B Ω S (fun _ => X) P

theorem Physical.upper (h : Physical B S P) (hb : Bounded B v u)
    (hs : ∀ l ∈ S, cost u l ≤ z) :
    Smooth (observe v P) ∧ (∀ t, ∑ y, observe v P y t = 1) ∧
      StopFilter.information (observe v P) ≤ z := by
  obtain ⟨_,_,_,X,hx,ht,hr⟩ := h
  have he := hr.estimate hb ⟨fun _ => hx,differentiableAt_const _⟩ hs
  refine ⟨he.smooth,fun t => ?_,?_⟩
  · simpa only [mass,line,ht,Complex.one_re] using he.total t
  · have hh := he.bound
    change StopFilter.information _ ≤ qfi (fun _ => X) + X.trace.re * z at hh
    simpa only [qfi_constant,ht,Complex.one_re,one_mul,zero_add] using hh

theorem Physical.lawBound (h : Physical B S P) {u : E → I → ℝ} {F : E → ℝ}
    (hb : ∀ v, Bounded B v (u v)) (hs : ∀ v, ∀ l ∈ S, cost (u v) l ≤ F v) : LawBound P F := by
  have ht := fun v => h.upper (hb v) (hs v)
  refine ⟨⟨fun v => (ht v).1, fun x => ?_⟩, fun v => (ht v).2.2⟩
  simpa only [observe, line, one_smul] using (ht x).2.1 1

end Declared
end QuantumLearning.StopBridge
end

end Papers.quantum_learning_and_measurement
