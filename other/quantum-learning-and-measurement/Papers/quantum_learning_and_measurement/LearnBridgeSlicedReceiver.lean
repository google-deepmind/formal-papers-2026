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

public import Papers.quantum_learning_and_measurement.LearnBridgePathLinearity

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Identification of the sliced and sorted forms of a receiver word
-/

open MeasureTheory Filter Finset
open scoped ENNReal Topology ComplexConjugate Real
noncomputable section
namespace QuantumLearning.Stationary

variable {x y t s w v : ℝ} {m n : ℤ}
variable {ι : Type} [Fintype ι] {M : ℝ}

namespace Wick
namespace During

open Control.Readout (Detector effect state)
open Control.Feedback (Instrument)


variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    {G B C a b c : ℝ} {L K : List (Stamp ι)} {d : Bool} {P Q : Spectrum ι M}

variable (R : Receiver ι H G)

open scoped Classical in
/-- `program` is given by `⟨R.field,R.strong,R.hermitian,R.small⟩`. -/
def program : Program ι H := ⟨R.field,R.strong,R.hermitian,R.small⟩

open scoped Classical in
theorem sides (h : Valid L) :
    ∃ u v, Side false u ∧ Side true v ∧
      Receiver.stock L = u ++ middle ι :: v ∧ sorted L = u ++ v := by
  obtain ⟨u,v,hp,hu,hv,he⟩ := h.split
  refine ⟨u,v,hu,hv,he,?_⟩
  have hh : (u ++ middle ι :: v).Pairwise (· ≤ ·) := by
    rw [← he]
    exact List.pairwise_insertionSort _ _
  obtain ⟨h₁,h₂,h₃⟩ := List.pairwise_append.mp hh
  rw [sorted_perm hp]
  exact List.Pairwise.insertionSort_eq (List.pairwise_append.mpr ⟨h₁,
    (List.pairwise_cons.mp h₂).2,fun x hx y hy => h₃ x hx y (List.mem_cons_of_mem _ hy)⟩)

open scoped Classical in
theorem left_eval (h : Side false L) (h' : Side true K) :
    star ((program R).slice false 0 1 (L ++ K)) = R.product L := by
  induction L with
  | nil =>
    have he : (program R).slice false 0 1 K = 1 := by
      apply Program.empty_slice
      intro u hu
      obtain ⟨i,t,_,rfl⟩ := h' u hu
      rfl
    rw [List.nil_append,he,star_one]
    rfl
  | cons u l ih =>
    obtain ⟨i,t,ht,rfl⟩ := h u List.mem_cons_self
    have hl : Side false l := fun v hv => h v (List.mem_cons_of_mem _ hv)
    change t ∈ Set.Ico 0 1 at ht
    rw [List.cons_append,Program.slice,Receiver.product_cons]
    simp only [Bool.false_eq_true,↓reduceIte,star_mul,ih hl]
    simp only [Program.single,atTime,ht,↓reduceIte,
      Receiver.factor,program,star_smul,star_neg,Complex.star_def,Complex.conj_I,neg_neg,
      (R.hermitian _ _).star_eq]

open scoped Classical in
theorem right_eval (h : Side false L) (h' : Side true K) :
    (program R).slice true 0 1 (L ++ K) = R.product K := by
  induction L with
  | nil =>
    rw [List.nil_append]
    induction K with
    | nil => rfl
    | cons u l ih =>
      obtain ⟨i,t,ht,rfl⟩ := h' u List.mem_cons_self
      have hl : Side true l := fun v hv => h' v (List.mem_cons_of_mem _ hv)
      change t ∈ Set.Ico 0 1 at ht
      rw [Program.slice,Receiver.product_cons]
      simp only [↓reduceIte,ih hl]
      simp only [Program.single,atTime,ht,↓reduceIte,Receiver.factor,program]
  | cons u l ih =>
    obtain ⟨i,t,_,rfl⟩ := h u List.mem_cons_self
    have hl : Side false l := fun v hv => h v (List.mem_cons_of_mem _ hv)
    rw [List.cons_append,Program.slice]
    simp [Program.single,atTime,ih hl]

open scoped Classical in
theorem receiver_word (h : Valid L) :
    R.word L = inner ℂ ((program R).slice false 0 1 (sorted L) R.input)
      (R.observe ((program R).slice true 0 1 (sorted L) R.input)) := by
  obtain ⟨u,v,hu,hv,he,hk⟩ := sides h
  change R.value (Receiver.stock L) = _
  rw [hk,right_eval R hu hv,he,Receiver.value,Receiver.product_append,
    Receiver.product_cons,← left_eval R hu hv,Program.prod_apply,Program.prod_apply]
  exact ContinuousLinearMap.adjoint_inner_right _ _ _


end During
end Wick
end QuantumLearning.Stationary
end

end Papers.quantum_learning_and_measurement
