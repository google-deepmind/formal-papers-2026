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

public import Papers.quantum_learning_and_measurement.StopBridgeFiniteLaw

@[expose] public section

namespace Papers.quantum_learning_and_measurement
open Real Finset Filter MeasureTheory
open scoped Topology
noncomputable section
namespace QuantumLearning.StopBridge.Circle

variable {Ω ι : Type} [Fintype Ω] [Fintype ι]
  {P : Ω → ℝ → ℝ} {g : Ω → ℝ} {J a b x y t θ : ℝ} {m k n L : ℕ}

open Prices StopTail
variable {p : Ω → ℝ} {q : ι → ℝ} {f h : Ω → ℝ} {B : Multiset ℕ}
  {flex : Bool} {ε : ℝ}


/-- `tuple` is given by `∏ i, r i (ω i)`. -/
def tuple {n : ℕ} (r : Fin n → Ω → ℝ) (ω : Fin n → Ω) := ∏ i, r i (ω i)

/-- `batch` is given by `tuple (fun i z => Q i z x) ω`. -/
def batch {n : ℕ} (Q : Fin n → Ω → ℝ → ℝ) (ω : Fin n → Ω) (x : ℝ) :=
  tuple (fun i z => Q i z x) ω

/-- `addUp` is given by `∑ i, v i (ω i)`. -/
def addUp {n : ℕ} (v : Fin n → Ω → ℝ) (ω : Fin n → Ω) := ∑ i, v i (ω i)

/-- Abbreviation for `(Fin.consEquiv (fun _ : Fin (n+1) => Ω)).symm`. -/
abbrev split (n : ℕ) (Ω : Type) := (Fin.consEquiv (fun _ : Fin (n+1) => Ω)).symm

omit [Fintype Ω] in
theorem tuple_split (r : Fin (n + 1) → Ω → ℝ) (ω : Fin (n + 1) → Ω) :
    tuple r ω = pair (r 0) (tuple (fun i : Fin n => r i.succ)) (split n Ω ω) :=
  Fin.prod_univ_succ (fun i => r i (ω i))

omit [Fintype Ω] in
theorem addUp_split (v : Fin (n + 1) → Ω → ℝ) (ω : Fin (n + 1) → Ω) :
    addUp v ω = v 0 (split n Ω ω).1 +
      addUp (fun i : Fin n => v i.succ) (split n Ω ω).2 :=
  Fin.sum_univ_succ (fun i => v i (ω i))

theorem Distribution.tuple {r : Fin n → Ω → ℝ} (hr : ∀ i, Distribution (r i)) :
    Distribution (tuple r) := by
  refine ⟨fun _ => prod_nonneg fun i _ => (hr i).nonneg _,?_⟩
  rw [show (∑ ω, Circle.tuple r ω) = ∏ i, ∑ z, r i z from (Fintype.prod_sum r).symm]
  simp only [fun i => (hr i).mass,prod_const_one]

theorem avg_split (r : Fin (n + 1) → Ω → ℝ) (v : Fin (n + 1) → Ω → ℝ) (u : ℝ → ℝ) :
    avg (tuple r) (fun ω => u (addUp v ω)) =
      avg (r 0) (fun z => avg (tuple (fun i : Fin n => r i.succ)) (fun ω =>
        u (v 0 z + addUp (fun i : Fin n => v i.succ) ω))) := by
  rw [← avg_pair _ _ (fun z => u (v 0 z.1 + addUp (fun i : Fin n => v i.succ) z.2))]
  exact Fintype.sum_equiv (split n Ω) _ _ fun ω => by simp only [tuple_split,addUp_split]

theorem Plan.batch {Q : Fin n → Ω → ℝ → ℝ} {A : Fin n → Multiset ℕ}
    (h : ∀ i, Plan flex Ω (A i) (Q i)) :
    Plan flex (Fin n → Ω) (∑ i, A i) (batch Q) := by
  induction n with
  | zero =>
    rw [Fin.sum_univ_zero]
    let z : Fin 0 → Ω := Fin.elim0
    convert Plan.finish (flex := flex) z using 1
    funext i t
    simp [Circle.batch,tuple,atom,show i = z from Subsingleton.elim _ _]
  | succ n ih =>
    rw [Fin.sum_univ_succ]
    have ht := ih (A := fun i => A i.succ) (Q := fun i => Q i.succ) (fun _ => h _)
    convert ((h 0).independent ht).equiv (split n Ω) using 1
    funext ω t
    exact tuple_split (fun i z => Q i z t) ω

theorem Plan.copies (h : Plan flex Ω B P) (n : ℕ) :
    Plan flex (Fin n → Ω) (n • B) (fun ω t => iid n (fun z => P z t) ω) := by
  have he := Plan.batch (n := n) (Q := fun _ => P) (A := fun _ => B) (fun _ => h)
  rw [sum_const,card_univ,Fintype.card_fin] at he
  exact he

end QuantumLearning.StopBridge.Circle
end

end Papers.quantum_learning_and_measurement
