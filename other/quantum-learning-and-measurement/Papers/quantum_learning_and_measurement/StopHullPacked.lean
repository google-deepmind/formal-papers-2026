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

public import Papers.quantum_learning_and_measurement.StopHullAtoms
public import Papers.quantum_learning_and_measurement.StopHullRational

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# The rational sparse output solves the real optimization

The total can also be checked directly by adding the returned rational
masses in list order, without taking any square roots.
-/

open Finset
namespace QuantumLearning.StopHull
open StopTail

variable {K : Type*} [Field K] {A B : ℕ → K} {n : ℕ} {p : Atoms K}

theorem lookup_zero (u : ℕ) (h : ∀ a ∈ p, a.1 < u + 1) : lookup u p = 0 := by
  induction p with
  | nil => rfl
  | cons a p ih =>
    obtain ⟨k,r⟩ := a
    have hk : k < u + 1 := h (k,r) List.mem_cons_self
    rw [lookup,ite_eq_right hk.ne']
    exact ih fun a ha => h a (List.mem_cons_of_mem _ ha)

variable [LinearOrder K]

theorem Listed.total (h : Listed n p) :
    ∑ i ∈ range n, lookup i p = (p.map Prod.snd).sum := by
  induction p with
  | nil => simp [lookup]
  | cons a p ih =>
    obtain ⟨k,r⟩ := a
    have hk : 0 < k ∧ k ≤ n ∧ 0 < r := h.1 _ List.mem_cons_self
    obtain ⟨hlt,hpw⟩ := List.pairwise_cons.mp h.2
    have hp : Listed n p := ⟨fun a ha => h.1 a (List.mem_cons_of_mem _ ha),hpw⟩
    have he (i) : lookup i ((k,r) :: p) =
        (if i + 1 = k then r else 0) + lookup i p := by
      rw [lookup]
      split
      next hi =>
        subst k
        rw [lookup_zero i hlt,add_zero]
      next => rw [zero_add]
    simp only [he, sum_add_distrib, ih hp, List.map_cons, List.sum_cons]
    cases k with
    | zero => exact (lt_irrefl _ hk.1).elim
    | succ k =>
      have hi : k < n := hk.2.1
      simp [hi]

theorem Verified.mass_total {r : Solution K} (h : Verified n A B r) :
    ∑ i ∈ range n, r.mass i = 1 := by
  cases h with
  | active hc => exact hc.mass_total
  | @alternative k _ hk hn _ | @empty k hk hn _ _ =>
    cases k with
    | zero => exact (lt_irrefl _ hk).elim
    | succ k =>
      have hi : k < n := hn
      simp [sure,point,hi]

theorem pack_total [IsStrictOrderedRing K] (h₀ : A 0 = 0) (ha : Monotone A)
    (B : ℕ → K) (hn : 0 < n) :
    ((pack A B n).2.map Prod.snd).sum = 1 := by
  rw [← (pack_listed h₀ ha B hn).total]
  simp only [(pack_eq h₀ ha B n).2]
  exact (solve_verified h₀ ha B hn).mass_total

/-- A sparse list of rational atoms gives a real global maximizer. -/
theorem sparse_bellman {A : ℕ → ℚ} (h₀ : A 0 = 0) (ha : Monotone A)
    (B : ℕ → ℚ) (hn : 0 < n) :
    let p := pack A B n
    Listed n p.2 ∧ (p.2.map Prod.snd).sum = 1 ∧
      Optimal n (embed A) (embed B) (p.1 : ℝ) (fun i => ↑(lookup i p.2)) := by
  refine ⟨pack_listed h₀ ha B hn, pack_total h₀ ha B hn, ?_⟩
  obtain ⟨he,hq⟩ := pack_eq h₀ ha B n
  simp only [he,hq]
  exact (rational_correct h₀ ha B hn).toOptimal


end QuantumLearning.StopHull

end Papers.quantum_learning_and_measurement
