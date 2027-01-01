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

public import Papers.quantum_learning_and_measurement.StopBridgeCircleLab

@[expose] public section

namespace Papers.quantum_learning_and_measurement
open Matrix Phase Phase.Metrology Finset Filter
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate Kronecker Topology
noncomputable section
namespace QuantumLearning.StopBridge.Circle
open WordFamily StopTail StopHull Prices

variable {Ω ι : Type} [Fintype Ω] [Fintype ι]
  {P : Ω → ℝ → ℝ} {g : Ω → ℝ} {J a b x y t θ : ℝ} {m k n L : ℕ}

open Real
variable {G : Grid n} {β : Fin n → Type} [∀ i, Fintype (β i)] [∀ i, DecidableEq (β i)]

variable {B : Multiset ℕ} {flex : Bool}
  {α : Type} [Fintype α] [DecidableEq α] {X : ℝ → Mat α}


omit [∀ i, DecidableEq (β i)] [DecidableEq α] in
theorem Score.advance {Q : Fin n → Ω → ℝ → ℝ} (p : Packet G β)
    (ha : Allowed flex B G) (hl : Cap B L) (hx : Regular (atPhase X θ))
    (ih : ∀ i, Score θ (fun x => X x ⊗ₖ p.out i x) (Q i)
      (rate flex L * energy (B.erase (duration G i)))) :
    Score θ X (marginal Q) (rate flex L * energy B) := by
  classical
  have hr := fun i => (ih i).smooth
  let f := atPhase X θ
  refine ⟨merge_smooth hr,fun t => ?_,(merge_information hr).trans ?_⟩
  · change ∑ y, ∑ i, shift (Q i) θ y t = _
    rw [sum_comm]
    refine (sum_congr rfl fun i _ => (ih i).total t).trans ?_
    change ∑ i, mass (attach f (p.path θ i)) t = mass f t
    simp only [fun i => mass_attach f (p.regular θ i),← Finset.mul_sum,p.total,mul_one]
  · refine (sum_le_sum fun i _ => (ih i).bound).trans ?_
    change ∑ i, (qfi (attach f (p.path θ i)) + mass (attach f (p.path θ i)) 0 *
      (rate flex L * energy (B.erase (duration G i)))) ≤ _
    rw [sum_add_distrib,archive_additivity hx (p.regular θ) (p.total θ)]
    simp only [fun i => mass_attach f (p.regular θ i),mul_assoc,← Finset.mul_sum,add_assoc]
    dsimp only [f]
    rw [← mul_add]
    exact add_le_add_right (mul_le_mul_of_nonneg_left (p.allowance ha hl θ)
      (hx.mass_nonneg 0)) _

theorem Lab.estimate (h : Lab flex Ω B X P) (hl : Cap B L) (hx : Regular (atPhase X θ)) :
    Score θ X P (rate flex L * energy B) := by
  induction h with
  | finish X hh =>
    refine ⟨⟨fun y t => rp_nonneg (hh.positive y) (hx.psd t),
      fun y => (hasDerivAt_rp hx.diff.hasDerivAt _).differentiableAt⟩,
      hh.read_total (atPhase X θ),?_⟩
    rw [show energy 0 = 0 by simp [Prices.energy],mul_zero,mul_zero,add_zero]
    exact hh.le_qfi hx
  | @process α ι _ _ _ γ _ _ C B X Q hc _ ih =>
    have hn := fun i => ih i hl ((C i).regular hx)
    have hr := fun i => (hn i).smooth
    refine ⟨merge_smooth hr,fun t => ?_,(merge_information hr).trans ?_⟩
    · change ∑ y, ∑ i, shift (Q i) θ y t = _
      rw [sum_comm]
      exact (sum_congr rfl fun i _ => (hn i).total t).trans (hc.mass_preserved (atPhase X θ) t)
    · refine (sum_le_sum fun i _ => (hn i).bound).trans ?_
      rw [sum_add_distrib,← Finset.sum_mul]
      exact add_le_add (hc.processing hx)
        (le_of_eq (congrArg (· * (rate flex L * energy B)) (hc.mass_preserved (atPhase X θ) 0)))
  | @step α _ _ n G β _ _ B X Q p ha _ ih =>
    exact Score.advance p ha hl hx fun i => ih i (hl.erase _) (hx.product (p.regular θ i))

theorem Performs.model (h : Performs flex B P) (hl : Cap B L) : Model P (rate flex L * energy B) :=
    by
  have hp := h.periodic
  obtain ⟨_,_,_,X,hx,ht,hr⟩ := h
  have he := fun θ => hr.estimate (θ := θ) hl ⟨fun _ => hx,differentiableAt_const _⟩
  refine ⟨fun θ => (he θ).smooth,fun θ => ?_,hp,fun θ => ?_⟩
  · simpa only [mass,atPhase,shift,ht,Complex.one_re,add_zero] using (he θ).total 0
  · have hb := (he θ).bound
    change StopFilter.information _ ≤ qfi (fun _ => X) + X.trace.re * _ at hb
    simpa only [qfi_constant,ht,Complex.one_re,one_mul,zero_add] using hb

end QuantumLearning.StopBridge.Circle
end

end Papers.quantum_learning_and_measurement
