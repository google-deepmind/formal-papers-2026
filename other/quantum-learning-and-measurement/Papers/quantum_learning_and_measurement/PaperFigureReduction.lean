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

public import Papers.quantum_learning_and_measurement.PaperFigureWeights

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# The sum recursion counts exactly the generated schedules at both endpoints
-/

noncomputable section
namespace Phase.MemorySchedule.Timing.Figure

open Set Filter Topology
open Phase.MemorySchedule Phase.MemorySchedule.Timing
open scoped BigOperators

lemma first_sum (f : ℕ → ℕ) (n : ℕ) :
    addFirst f n = ((List.range n).map f).sum := by
  induction n with
  | zero => simp [addFirst]
  | succ n ih => simp only [addFirst,ih,List.range_succ,List.map_append,List.sum_append,
      List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero]

lemma sum_runs {X Y : Type*} (g : X → List Y) (f : Y → ℕ) (l : List X) :
    ((l.flatMap g).map f).sum = (l.map (fun x => ((g x).map f).sum)).sum := by
  induction l with
  | nil => rfl
  | cons a l ih => simp only [List.flatMap_cons,List.map_append,List.sum_append,ih,
      List.map_cons,List.sum_cons]

lemma decompose_sum (c : ℕ → ℕ → ℕ → ℕ) (f : ℕ → List ℕ → ℕ)
    (p : ℕ → ℕ → ℕ)
    (h0 : ∀ g u, c 0 g u = f u [g])
    (hs : ∀ s g u, c (s + 1) g u = addFirst (fun a => c s (g - a) (p u a)) (g + 1))
    (hf : ∀ u a l, f u (a::l) = f (p u a) l) (s g u : ℕ) :
    c s g u = ((runs s g).map (f u)).sum := by
  induction s generalizing g u with
  | zero => simp only [h0,runs,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero]
  | succ s ih =>
    rw [hs,first_sum,runs,sum_runs]
    simp only [ih,List.map_map,Function.comp_def,hf]

lemma terminal_step (e g u : ℕ) :
    countCode e 0 g u = endpoint u e [g] := by
  rw [countCode,endpoint,sweep,sweep]

lemma advance_step (e u a : ℕ) (l : List ℕ) :
    endpoint u e (a::l) = endpoint (progress u a) e l := by
  rw [endpoint,endpoint,sweep]

theorem generated_sum (e s g u : ℕ) :
    countCode e s g u = ((runs s g).map (endpoint u e)).sum :=
  decompose_sum (countCode e) (fun x => endpoint x e) progress
    (terminal_step e) (fun _ _ _ => by rw [countCode]) (advance_step e) s g u

lemma ordered_sum {X : Type*} {l : List X} {f g : X → ℕ}
    (h : ∀ x ∈ l, f x ≤ g x) : (l.map f).sum ≤ (l.map g).sum := by
  induction l with
  | nil => exact le_rfl
  | cons x l ih =>
    simp only [List.map_cons,List.sum_cons]
    exact Nat.add_le_add (h x List.mem_cons_self)
      (ih fun i hi => h i (List.mem_cons_of_mem _ hi))

/-- `plotValues` is given by `(schedules 8 8).map (fraction 16)`. -/
def plotValues := (schedules 8 8).map (fraction 16)
/-- `tally` is given by `(l.map stampR).sum`. -/
def tally (l : List ℝ) := (l.map stampR).sum

lemma plot_transform (l : List (List ℕ)) :
    tally ((l.map (cuts 16 1)).map (fraction 16)) = (l.map (stampR ∘ actual)).sum := by
  simp only [tally,List.map_map]
  rfl

lemma bound_from_sums {a b x : ℕ} {f g : List ℕ → ℕ} {l : List (List ℕ)}
    (ha : a = (l.map f).sum) (hb : b = (l.map g).sum)
    (hx : x = (l.map (stampR ∘ actual)).sum)
    (hl : ∀ i ∈ l, f i ≤ stampR (actual i) ∧ stampR (actual i) ≤ g i) :
    a ≤ x ∧ x ≤ b := by
  rw [ha,hb,hx]
  exact ⟨ordered_sum (f:=f) (g:=stampR ∘ actual) (fun i hi => (hl i hi).1),
    ordered_sum (f:=stampR ∘ actual) (g:=g) (fun i hi => (hl i hi).2)⟩

theorem squeeze_tally :
    countCode 0 8 8 0 ≤ tally plotValues ∧ tally plotValues ≤ countCode 9 8 8 0 :=
  bound_from_sums (generated_sum 0 8 8 0) (generated_sum 9 8 8 0)
    (plot_transform (runs 8 8)) (fun _ h => weighted_bounds h)

end Phase.MemorySchedule.Timing.Figure

end

end Papers.quantum_learning_and_measurement
