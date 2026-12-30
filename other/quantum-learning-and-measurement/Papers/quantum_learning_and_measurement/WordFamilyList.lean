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

public import Papers.quantum_learning_and_measurement.WordFamilyOrdered

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# The one-word specialization

The adaptive supremum for a single list of unrelated devices agrees
with the existing joint Fisher supremum for a heterogeneous stream.
The same factor ten therefore holds for those two local programs.
-/

open Matrix Phase Phase.Metrology
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate

noncomputable section
namespace QuantumLearning.WordFamily

variable {ι : Type} [Fintype ι] [DecidableEq ι] {n : ι → Type}
    [∀ i, Fintype (n i)] [∀ i, DecidableEq (n i)] {S : Stream.Spaces n}
    {X D : ∀ i, Mat (n i)} {f : ℝ → ∀ i, Mat (n i)} {t l u : ℝ}

theorem list_values (S : Stream.Spaces n) (hx : ∀ i, (f t i).PosSemidef)
    (hf : ∀ i, HasDerivAt (fun x => f x i) (D i) t) :
    Ordered.values (fun _ : Unit => Function.Embedding.refl ι) S f t =
      Stream.jointValues S (f t) D := by
  ext j
  constructor
  · rintro ⟨A,a,G,hg,hn,he⟩
    let G' : A () → Mat (∀ i, n i) := G ()
    have hg' : ∀ y, (G' y).PosSemidef := hg ()
    have hn' : Stream.normalized S (∑ y, G' y) := by
      intro Y hy
      rw [Matrix.sum_mul, trace_sum]
      have h := hn Y hy
      rw [Fintype.sum_unique] at h
      exact h
    rw [Fintype.sum_unique] at he
    have h : Stream.lawInformation G' f t = j := he
    rw [Stream.lawInformation_eq hx hf hg'] at h
    exact h ▸ Stream.fisher_mem hg' hn' (f t) D
  · rintro ⟨m,G,hg,hn,rfl⟩
    refine ⟨fun _ => Fin m,fun _ => inferInstance,fun _ => G,fun _ => hg,?_,?_⟩
    · intro Y hy
      rw [Fintype.sum_unique]
      have h := hn Y hy
      rw [Matrix.sum_mul, trace_sum] at h
      exact h
    · rw [Fintype.sum_unique]
      exact Stream.lawInformation_eq hx hf hg

omit [DecidableEq ι] in
theorem list_benchmark (S : Stream.Spaces n) (X D : ∀ i, Mat (n i)) :
    benchmark (fun _ : Unit => Ordered.sites (Function.Embedding.refl ι)) S X D =
      max (∑ i, jStar (S i) (X i) (D i)) (Stream.rSigma S X D ^ 2) := by
  obtain ⟨_,he⟩ := winning_word (fun _ : Unit => Ordered.sites (Function.Embedding.refl ι))
    S X D
  exact he.trans (Ordered.score_eq (Function.Embedding.refl ι) S X D)

theorem list_ten [∀ i, Nonempty (n i)] (hv : ∀ i, traceless (S i)) (ht : t ∈ Set.Ioo l u)
    (hp : ∀ x ∈ Set.Ioo l u, ∀ i, proc (S i) (f x i))
    (hf : ∀ i, HasDerivAt (fun x => f x i) (D i) t) :
    let M₂ := max (∑ i, jStar (S i) (f t i) (D i)) (Stream.rSigma S (f t) D ^ 2)
    M₂ ≤ Stream.jAll S (f t) D ∧ Stream.jAll S (f t) D ≤ 10*M₂ := by
  have h := Ordered.ten hv ht hp hf (fun _ : Unit => Function.Embedding.refl ι)
  rw [list_values S (fun i => (hp t ht i).1) hf, list_benchmark] at h
  exact h

end QuantumLearning.WordFamily

end

end Papers.quantum_learning_and_measurement
