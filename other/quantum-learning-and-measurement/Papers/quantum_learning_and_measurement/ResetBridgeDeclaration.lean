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

public import Papers.quantum_learning_and_measurement.ResetBridgeRecursion

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Optimal declared durations at arbitrary prior and storage
-/

open Matrix Phase Phase.UnitaryMemory QuantumLearning.CombFactor
open scoped Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate
  InnerProductSpace Kronecker

noncomputable section
namespace QuantumLearning.GatePair


theorem Menu.minimizer (m : Menu) (f : Fin m.L → ℝ) :
    ∃ i, m.allowed i ∧ ∀ j, m.allowed j → f i ≤ f j := by
  classical
  let S := Finset.univ.filter m.allowed
  obtain ⟨i,hi⟩ := m.available
  have hs : S.Nonempty := ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩⟩
  obtain ⟨j,hj,h⟩ := Finset.exists_min_image S f hs
  exact ⟨j,(Finset.mem_filter.mp hj).2,fun k hk => h k
    (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hk⟩)⟩

/-- `Menu.select` is given by `(m.minimizer f).choose`. -/
def Menu.select (m : Menu) (f : Fin m.L → ℝ) : Fin m.L := (m.minimizer f).choose

theorem Menu.selected (m : Menu) (f : Fin m.L → ℝ) :
    m.allowed (m.select f) ∧ ∀ j, m.allowed j → f (m.select f) ≤ f j :=
  (m.minimizer f).choose_spec

namespace Tree
variable {a d : Bool} {m : Menu} {next : Fin m.L → Tree}
variable {G H : Gram} {t : Tree}

/-- `products` in optimal declared durations at arbitrary prior and storage. -/
def products : Tree → Set ℝ
  | .done => {1}
  | .node m next => {k | ∃ i, m.allowed i ∧ ∃ z ∈ (next i).products, k = factor m.γ i * z}

/-- `overlap` is given by `fun i => factor m.γ i * (next i).overlap f (m.select f)`. -/
def overlap : Tree → ℝ
  | .done => 1
  | .node m next =>
    let f := fun i => factor m.γ i * (next i).overlap
    f (m.select f)

theorem overlap_node (m : Menu) (next : Fin m.L → Tree) :
    (∃ i, m.allowed i ∧ (node m next).overlap = factor m.γ i * (next i).overlap) ∧
    ∀ j, m.allowed j → (node m next).overlap ≤ factor m.γ j * (next j).overlap := by
  let f := fun i => factor m.γ i * (next i).overlap
  rw [overlap]
  exact ⟨⟨m.select f,(m.selected f).1,rfl⟩,(m.selected f).2⟩

theorem overlap_minimum (t : Tree) : IsLeast t.products t.overlap ∧
    t.overlap ∈ Set.Icc (0:ℝ) 1 := by
  induction t with
  | done => simp [products,overlap,isLeast_singleton]
  | node m next ih =>
    obtain ⟨⟨i,hi,he⟩,h⟩ := overlap_node m next
    refine ⟨⟨?_,?_⟩,?_⟩
    · rw [products]
      exact ⟨i,hi,_,(ih i).1.1,he⟩
    · intro k hk
      rw [products] at hk
      obtain ⟨j,hj,z,hz,rfl⟩ := hk
      exact (h j hj).trans (mul_le_mul_of_nonneg_left ((ih j).1.2 hz) (factor_nonneg _ _))
    · rw [he]
      exact ⟨mul_nonneg (factor_nonneg _ _) (ih i).2.1,
        (mul_le_of_le_one_right (factor_nonneg _ _) (ih i).2.2).trans (factor_le _ _)⟩

theorem declared (t : Tree) (a : Bool) (G : Gram) :
    t.value a true G = G.score t.overlap := by
  induction t generalizing G with
  | done => rw [terminal,overlap]
  | node m next ih =>
    have hh {p : m.Path} {i} (h : Only p.stop i) (H : Gram) :
        after next a true H p = (H.keep a).score (factor m.γ i * (next i).overlap) := by
      unfold after
      simp only [ih]
      exact p.declared_score h _ (fun i => (next i).overlap)
    obtain ⟨⟨j,hj,hj'⟩,hu⟩ := overlap_node m next
    obtain ⟨hl,hr⟩ := ((node m next).overlap_minimum).2
    apply le_antisymm
    · obtain ⟨P,p,hP,hp,he⟩ := recursion m next a true G
      rw [he]
      refine le_trans ?_ (hP.relaxed.contrast hl hr)
      apply Finset.sum_le_sum
      intro i _
      obtain ⟨k,hk,h⟩ := hp i rfl
      rw [hh h]
      exact ((P i).to_keep a).score _ |>.trans ((P i).score_anti hl (hu k hk))
    · obtain ⟨P,Q,h,hP,hQ,_,hs⟩ := G.balanced
      let p := declare m.γ hj
      have ht (H : Gram) (hh' : H.c^2 = H.a*H.b) :
          after next a true H p = H.score (node m next).overlap := by
        rw [hh (declared_only m.γ hj),Gram.keep_rank_one a hh',hj']
      have h' := finite_labels (a := a) (next := next) (p := fun _ => p)
        h.bool (fun _ => declared_restrict _ hj true)
      simpa only [Fintype.sum_bool,Bool.false_eq_true,↓reduceIte,ht P hP,ht Q hQ,
        add_comm (Q.score _),hs] using h'

/-- `prior` has type `Gram` in optimal declared durations at arbitrary prior and storage. -/
def prior : Gram := Gram.fresh.scale (1/2) (by norm_num)

theorem declared_contrast (t : Tree) (a : Bool) :
    t.value a true prior = Real.sqrt (1 - t.overlap^2) := by
  rw [declared,Gram.score]
  change Real.sqrt (((1/2)*1+(1/2)*1)^2 - (2*t.overlap*((1/2)*1))^2) = _
  ring_nf

end Tree
end QuantumLearning.GatePair

end

end Papers.quantum_learning_and_measurement
