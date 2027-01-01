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

public import Papers.quantum_learning_and_measurement.LearnBridgeWireTrial

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# A zero-contrast detector supplies only private randomness
-/

open MeasureTheory Filter Finset
open scoped ENNReal Topology
noncomputable section
namespace QuantumLearning.Stationary
namespace Wire
open Calibration ProductTest Info
variable {X Y U I O : Type} [Fintype U] {S : Rule.{0, 0} X}
    {Q : Bool → Law Bool} {e d : Equiv.Perm Bool} {B : BinaryDevice} {r N : ℕ}

theorem compress {f : I → O → ℝ} {K : X → I → ℝ} (x : X) (hq : Q false = Q true)
    (h : Policy (Signal S Q e d) f r N K) (T : Menu X) : Policy T f 0 0 K := by
  induction h with
  | finish o => exact .finish o
  | lottery ν K hi h ih => exact .lottery ν K hi ih
  | step D K h ih =>
    simp_rw [fun z => batch_constant D hq z x]
    exact Policy.finiteChoice (D.run x) ih
  | cap hr hn h ih => exact ih

open Operational (Target clean)
open Lab (accepted Class receiver)
variable {ι : Type} [Fintype ι] {M s G ε p : ℝ}

/-- `Predicts` is given by `∃ K, Policy (Signal (receiver G (Class ι M s)) Q e d) (fun P : Target
ι M s => accepted G ε P.val) j N K ∧ ∀ P, p ≤ K P P`. -/
def Predicts (ι : Type) [Fintype ι] (M s G ε p : ℝ)
    (Q : Bool → Law Bool) (e d : Equiv.Perm Bool) (j N : ℕ) :=
  ∃ K, Policy (Signal (receiver G (Class ι M s)) Q e d)
    (fun P : Target ι M s => accepted G ε P.val) j N K ∧ ∀ P, p ≤ K P P

theorem Normal.predicts (h : Normal Q e d B) :
    Predicts ι M s G ε p Q e d r N ↔ Lab.Solves ι M s G ε p B r N := by
  rw [Predicts,h.same]
  rfl

theorem blind (ι : Type) [Fintype ι] [Nonempty ι] (hm : 0 < M) (hg : 0 < G)
    (hs : 0 < s) (hp : 1 / 2 < p) (hp' : p < 1) :
    ∀ᶠ ε in 𝓝[>] (0:ℝ), ∀ Q : Bool → Law Bool, Q false = Q true →
      ∀ e d r N, ¬Predicts ι M s G ε p Q e d r N := by
  obtain ⟨_,_,_,_,h⟩ := Lab.ideal_minimax ι hm hg hs hp hp'
  filter_upwards [h,self_mem_nhdsWithin] with ε hε he
  rintro Q hq e d r N ⟨K,hK,hp⟩
  let x : Target ι M s := ⟨Bands.vacuum ι hm.le,Bands.vacuum_moment ι hm.le s⟩
  have hz : Lab.Solves ι M s G ε p clean 0 0 := ⟨K,compress x hq hK _,hp⟩
  have hh := hε.2 0 0 hz.ideal
  rw [Nat.cast_zero,mul_zero] at hh
  exact (Bands.price_pos s he).not_ge hh


end Wire
end QuantumLearning.Stationary
end

end Papers.quantum_learning_and_measurement
