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

public import Papers.quantum_learning_and_measurement.StopBridgeDyadScale

@[expose] public section

namespace Papers.quantum_learning_and_measurement
open Matrix Phase Phase.Metrology Finset
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate Kronecker Topology
noncomputable section
namespace QuantumLearning.StopBridge.Dyadic
open WordFamily StopTail

variable {A B Ω : Type} [Fintype A] [Fintype B] [Fintype Ω]
  {n m k l i j N : ℕ}

open QuantumLearning.Reset.Precision
variable [DecidableEq A] [Nonempty A] {V : Submodule ℝ (Mat A)}
  {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : E → Mat A}
  {D : E →L[ℝ] Mat A} {v : E}

variable {depth : Ω → ℕ} {H : ∀ z, Mat (Fin (depth z) → A)}


/-- `prob` is given by `rp (H z) (tape (depth z) Y)`. -/
def prob {depth : Ω → ℕ} (H : ∀ z, Mat (Fin (depth z) → A)) (z : Ω) (Y : ℕ → Mat A) :=
  rp (H z) (tape (depth z) Y)

/-- Fields of `Readout` for the companion construction: `positive`, `normalized`. -/
structure Readout (V : Submodule ℝ (Mat A)) (depth : Ω → ℕ)
    (H : ∀ z, Mat (Fin (depth z) → A)) : Prop where
  /-- `Readout.positive` has type `∀ z, (H z).PosSemidef`. -/
  positive : ∀ z, (H z).PosSemidef
  /-- `Readout.normalized` has type `∀ Y : ℕ → Mat A, (∀ i, proc V (Y i)) → ∑ z, prob H z Y =
  1`. -/
  normalized : ∀ Y : ℕ → Mat A, (∀ i, proc V (Y i)) → ∑ z, prob H z Y = 1

/-- `active` is given by `if n < depth z then prob H z Y else 0`. -/
def active {depth : Ω → ℕ} (H : ∀ z, Mat (Fin (depth z) → A))
    (n : ℕ) (z : Ω) (Y : ℕ → Mat A) :=
  if n < depth z then prob H z Y else 0

/-- `reach` is given by `∑ z, active H n z (fun _ => X)`. -/
def reach {depth : Ω → ℕ} (H : ∀ z, Mat (Fin (depth z) → A)) (X : Mat A) (n : ℕ) :=
  ∑ z, active H n z (fun _ => X)

variable {X : Mat A}

omit [DecidableEq A] [Nonempty A] [Fintype Ω] in
lemma prob_early (Y : Fin m → Mat A) (z : Ω) (hz : depth z ≤ n) :
    prob H z (feed X n Y) = prob H z (fun _ => X) := by
  have he : (fun i : Fin (depth z) => feed X n Y i) = fun _ => X :=
    funext fun i => feed_before X n Y (i.isLt.trans_le hz)
  rw [prob,prob,tape,tape,he]

omit [Nonempty A] in
lemma Readout.invariant (h : Readout V depth H) (hx : proc V X) (n : ℕ)
    {Y : Fin m → Mat A} (hy : ∀ i, proc V (Y i)) :
    ∑ z, active H n z (feed X n Y) = reach H X n := by
  have he (z : Ω) : active H n z (feed X n Y) - active H n z (fun _ => X) =
      prob H z (feed X n Y) - prob H z (fun _ => X) := by
    unfold active
    split
    · rfl
    rename_i hz
    rw [prob_early Y z (le_of_not_gt hz),sub_self,sub_self]
  rw [reach,← sub_eq_zero,← sum_sub_distrib,sum_congr rfl (fun z _ => he z),sum_sub_distrib,
    h.normalized _ (feed_valid hx n hy),h.normalized _ (fun _ => hx),sub_self]

lemma Readout.segment (h : Readout V depth H) (hx : proc V X) (n m : ℕ) (z : Ω)
    (hv : traceless V) :
    ∃ G : Mat (Fin m → A), G.PosSemidef ∧
      ∀ Y : Fin m → Mat A, (∀ i, proc V (Y i)) →
        rp G (Phase.tensor Y) = active H n z (feed X n Y) := by
  by_cases hz : n < depth z
  · obtain ⟨G,hg,he⟩ := window hv hx (h.positive z) n m
    refine ⟨G,hg,fun Y hy => ?_⟩
    rw [active,ite_eq_left hz]
    exact congrArg Complex.re (he Y hy)
  exact ⟨0,PosSemidef.zero,fun _ _ => by simp [active,hz,rp]⟩

theorem Readout.restrict (h : Readout V depth H) (hx : proc V X) (n m : ℕ)
    (hv : traceless V) :
    ∃ G : Ω → Mat (Fin m → A), (∀ z, (G z).PosSemidef) ∧ Scale V G (reach H X n) ∧
      ∀ z (Y : Fin m → Mat A), (∀ i, proc V (Y i)) →
        rp (G z) (Phase.tensor Y) = active H n z (feed X n Y) := by
  choose G hg he using fun z => h.segment hx n m z hv
  exact ⟨G,hg,fun Y hy => (sum_congr rfl (fun z _ => he z Y hy)).trans
    (h.invariant hx n hy),he⟩

end QuantumLearning.StopBridge.Dyadic
end

end Papers.quantum_learning_and_measurement
