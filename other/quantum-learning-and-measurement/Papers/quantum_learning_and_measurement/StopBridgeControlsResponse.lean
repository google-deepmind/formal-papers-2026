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

public import Papers.quantum_learning_and_measurement.StopBridgeControlsTensor

@[expose] public section

namespace Papers.quantum_learning_and_measurement
open Matrix Phase Phase.Metrology Finset MeasureTheory Filter
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate Kronecker Topology

noncomputable section
namespace QuantumLearning.StopBridge.Circle
namespace Controls
open WordFamily StopHull StopTail Prices MeasurablePolicy
open MeasurablePolicy.Schedules.Settings

variable {Ω α ι : Type} [Fintype Ω] [Fintype α] [DecidableEq α]
  {P : Ω → ℝ → ℝ} {W : Submodule ℝ (ℝ → ℝ)} {X : ℝ → Mat α}
  {n : ℕ} {G : Grid n} {B : Multiset ℕ} {flex : Bool}
  {β : Fin n → Type} [∀ i, Fintype (β i)] [∀ i, DecidableEq (β i)]
theorem response (h : Lab flex Ω B X P) (hx : Contains W X) (y : Ω) :
    P y ∈ responses B W := by
  induction h generalizing W with
  | finish Z hh =>
    rw [responses,Multiset.sum_zero,degree_zero,mul_one]
    exact hx.read _
  | @process α I _ _ _ A _ _ C t X P hc _ ih =>
    change (fun x => ∑ i, P i y x) ∈ _
    rw [show (fun x => ∑ i, P i y x) = ∑ i, P i y by funext x; rw [Finset.sum_apply]]
    exact Submodule.sum_mem _ fun i _ => ih i (hx.push (C i))
  | @step α _ _ n G β _ _ B X Q p ha _ ih =>
    change (fun x => ∑ i, Q i y x) ∈ _
    rw [show (fun x => ∑ i, Q i y x) = ∑ i, Q i y by funext x; rw [Finset.sum_apply]]
    exact Submodule.sum_mem _ fun i _ =>
      add (ha.available i) (ih i (hx.tensor (packet p i)))

theorem distribution (h : Lab flex Ω B X P) (hx : ∀ x, (X x).PosSemidef) :
    MeasurablePolicy.Distribution X P := by
  induction h with
  | finish _ hh => exact Distribution.read hh hx
  | @process α I _ _ _ A _ _ C t X P hc _ ih =>
    exact Distribution.process hc fun i => ih i fun x => (C i).push_psd (hx x)
  | @step α _ _ n G β _ _ B X Q p ha _ ih =>
    refine Distribution.step (Z:=p.out) ?_ fun i => ih i (fun x => (hx x).kronecker ?_)
    · exact fun x => p.valid _ fun _ => Unitary.physical (Repeat.gate.unitary _)
    exact (p.C i).push_psd (slots_pos p.offset i x)

theorem scale (h : Lab flex Ω B X P) (k : ℝ) :
    Lab flex Ω B (fun x => k • X x) (fun y x => k * P y x) := by
  induction h with
  | @finish α _ _ X H hh =>
    have he : (fun y x => k * rp (H y) (X x)) =
        (fun y x => rp (H y) (k • X x)) :=
      funext fun y => funext fun x => (map_smul (pairMap (H y)) k (X x)).symm
    rw [he]
    exact .finish _ hh
  | @process α I _ _ _ A _ _ C t X P hc _ ih =>
    rw [marginal_scale]
    refine .process hc fun i => ?_
    rw [push_scale]
    exact ih i
  | @step α _ _ n G β _ _ B X Q p ha _ ih =>
    rw [marginal_scale]
    refine .step p ha fun i => ?_
    simp only [smul_kronecker]
    exact ih i

end Controls
end QuantumLearning.StopBridge.Circle
end

end Papers.quantum_learning_and_measurement
