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

public import Papers.quantum_learning_and_measurement.WordFamilyRelabel

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Positive families indexed by ordered positions

For a word w take the position type κ w to be Fin (length w).
The embedding s w specifies the slot at each position. Arbitrary
finite position types also work. No ordering convention is needed
for the canonical tensor basis used in the proof of the upper bound.
-/

open Matrix Phase Phase.Metrology
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate

noncomputable section
namespace QuantumLearning.WordFamily.Ordered

variable {ι Ω : Type} {n : ι → Type} {κ A : Ω → Type} [Fintype Ω]
    [∀ w, Fintype (κ w)] [∀ w, DecidableEq (κ w)] [∀ i, Fintype (n i)]
    [∀ i, DecidableEq (n i)] {s : ∀ w, κ w ↪ ι} {S : Stream.Spaces n}
    {D : ∀ i, Mat (n i)} {f : ℝ → ∀ i, Mat (n i)} {t l u : ℝ}

/-- All achievable Fisher information values in the position basis. -/
def values (s : ∀ w, κ w ↪ ι) (S : Stream.Spaces n)
    (f : ℝ → ∀ i, Mat (n i)) (t : ℝ) : Set ℝ :=
  {j | ∃ (A : Ω → Type) (a : ∀ w, Fintype (A w)),
    letI := a
    ∃ G : ∀ w, A w → Mat (Basis n (s w)),
      (∀ w y, (G w y).PosSemidef) ∧
      (∀ Y : ∀ i, Mat (n i), (∀ i, proc (S i) (Y i)) →
        ∑ w, ∑ y, (G w y * Stream.tensor (fun i => Y (s w i))).trace = 1) ∧
      (∑ w, Stream.lawInformation (G w) (fun x i => f x (s w i)) t) = j}

variable [DecidableEq ι]

omit [∀ i, DecidableEq (n i)] in
theorem information_eq [∀ w, Fintype (A w)] (s : ∀ w, κ w ↪ ι)
    (G : ∀ w, A w → Mat (Basis n (s w))) (f : ℝ → ∀ i, Mat (n i)) (t : ℝ) :
    information (fun w => sites (s w)) (fun w y => pull (s w) (G w y)) f t =
      ∑ w, Stream.lawInformation (G w) (fun x i => f x (s w i)) t :=
  Finset.sum_congr rfl fun w _ => info_eq (s w) (G w) f t

/-- Equality of all attainable values, before taking any supremum. -/
theorem values_eq (s : ∀ w, κ w ↪ ι) (S : Stream.Spaces n)
    (f : ℝ → ∀ i, Mat (n i)) (t : ℝ) :
    values s S f t = WordFamily.values (fun w => sites (s w)) S f t := by
  ext j
  constructor
  · rintro ⟨A,a,G,hg,hn,he⟩
    refine ⟨A,a,fun w y => pull (s w) (G w y),⟨fun w y => (hg w y).submatrix _,?_⟩,
      (information_eq s G f t).trans he⟩
    intro Y hy
    simpa only [pairing] using hn Y hy
  · rintro ⟨A,a,H,h,he⟩
    let G := fun w y => push (s w) (H w y)
    refine ⟨A,a,G,fun w y => (h.positive w y).submatrix _,?_,?_⟩
    · intro Y hy
      rw [← h.normalized Y hy]
      exact Finset.sum_congr rfl fun w _ => Finset.sum_congr rfl fun y _ => by
        rw [← pairing (s w) (G w y) Y]
        exact congrArg (fun B => (B * Stream.tensor (onWord (sites (s w)) Y)).trace)
          (pull_push (s w) (H w y))
    · rw [← information_eq s G f t]
      simpa only [G, pull_push] using he

variable [Nonempty Ω] [∀ i, Nonempty (n i)]

omit [DecidableEq ι] in
theorem ten (hv : ∀ i, traceless (S i)) (ht : t ∈ Set.Ioo l u)
    (hp : ∀ x ∈ Set.Ioo l u, ∀ i, proc (S i) (f x i))
    (hf : ∀ i, HasDerivAt (fun x => f x i) (D i) t) (s : ∀ w, κ w ↪ ι) :
    let J := sSup (values s S f t)
    let M₂ := benchmark (fun w => sites (s w)) S (f t) D
    M₂ ≤ J ∧ J ≤ 10*M₂ := by
  classical
  rw [values_eq]
  exact WordFamily.ten hv ht hp hf (fun w => sites (s w))

omit [DecidableEq ι] in
/-- A direct bound on the information of the ordered word and outcome
records with unrestricted jointly positive measurements on each word. -/
theorem observation_le [a : ∀ w, Fintype (A w)] (hv : ∀ i, traceless (S i)) (ht : t ∈ Set.Ioo l u)
    (hp : ∀ x ∈ Set.Ioo l u, ∀ i, proc (S i) (f x i))
    (hf : ∀ i, HasDerivAt (fun x => f x i) (D i) t) (s : ∀ w, κ w ↪ ι)
    {G : ∀ w, A w → Mat (Basis n (s w))} (hg : ∀ w y, (G w y).PosSemidef)
    (hn : ∀ Y : ∀ i, Mat (n i), (∀ i, proc (S i) (Y i)) →
      ∑ w, ∑ y, (G w y * Stream.tensor (fun i => Y (s w i))).trace = 1) :
    ∑ w, Stream.lawInformation (G w) (fun x i => f x (s w i)) t ≤
      10 * benchmark (fun w => sites (s w)) S (f t) D := by
  classical
  apply bound_values hv ht hp hf (fun w => sites (s w))
  rw [← values_eq]
  exact ⟨A,a,G,hg,hn,rfl⟩

end QuantumLearning.WordFamily.Ordered

end

end Papers.quantum_learning_and_measurement
