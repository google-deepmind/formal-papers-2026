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

public import Papers.quantum_learning_and_measurement.StopBridgeSmall

@[expose] public section

namespace Papers.quantum_learning_and_measurement
open Filter MeasureTheory Finset
open scoped Topology ENNReal ComplexConjugate
noncomputable section
namespace Phase.Certification.Integrated.Sampling
variable {A B C T U Ω : Type} [AddCommGroup A] [Module ℝ A]
    [AddCommGroup B] [Module ℝ B] [AddCommGroup C] [Module ℝ C]
    {n : ℕ} {f : A → B} {g : B → C}


/-- `Multi` in the companion construction. -/
def Multi : {n : ℕ} → ((Fin n → A) → B) → Prop
  | 0, _ => True
  | k+1, F => (∀ K : Fin k → A, Flat (fun J => F (Fin.cons J K))) ∧
      ∀ J : A, Multi (n := k) (fun K => F (Fin.cons J K))

theorem Multi.small [FiniteDimensional ℝ A] {F : (Fin n → A) → B}
    (h : Multi F) : Small F := by
  induction n with
  | zero => exact Submodule.fg_span (Set.finite_range F)
  | succ k ih =>
    rw [Multi] at h
    have ht := Small.flat (F := fun (J : A) (K : Fin k → A) => F (Fin.cons J K))
      (fun J => ih (h.2 J)) h.1
    simpa only [Fin.cons_self_tail] using
      ht.pull (fun K : Fin (k+1) → A => (K 0,Fin.tail K))

theorem Multi.const (b : B) : Multi (n := n) (fun _ : Fin n → A => b) := by
  induction n with
  | zero => trivial
  | succ k ih =>
    rw [Multi]
    exact ⟨fun _ _ _ _ => by dsimp;abel,fun _ => ih⟩

theorem Multi.add {F G : (Fin n → A) → B}
    (hf : Multi F) (hg : Multi G) : Multi (fun K => F K + G K) := by
  induction n with
  | zero => trivial
  | succ k ih =>
    rw [Multi] at hf hg ⊢
    refine ⟨fun K r x y => ?_,fun J => ih (hf.2 J) (hg.2 J)⟩
    have hx := hf.1 K r x y
    have hy := hg.1 K r x y
    dsimp only at hx hy ⊢
    rw [hx,hy,smul_add,smul_add]
    abel

theorem Multi.sum [Fintype T] {F : T → (Fin n → A) → B}
    (hf : ∀ t, Multi (F t)) : Multi (fun K => ∑ t, F t K) := by
  classical
  generalize (Finset.univ : Finset T) = s
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using (Multi.const (A := A) (n := n) (0 : B))
  | @insert t s ht ih =>
    simp only [Finset.sum_insert ht]
    exact (hf t).add ih

theorem Multi.pi {F : (Fin n → A) → Ω → B}
    (hf : ∀ x, Multi (fun K => F K x)) : Multi F := by
  induction n with
  | zero => trivial
  | succ k ih =>
    rw [Multi]
    have h := fun x => (Multi.eq_2 _ _).mp (hf x)
    refine ⟨fun K r X Y => ?_,fun J => ih (fun x => (h x).2 J)⟩
    funext x
    exact (h x).1 K r X Y

end Phase.Certification.Integrated.Sampling
end

end Papers.quantum_learning_and_measurement
