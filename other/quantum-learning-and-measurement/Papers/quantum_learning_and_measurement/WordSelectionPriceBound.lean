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

public import Papers.quantum_learning_and_measurement.WordSelectionPrice

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# A large additive score produces a good fixed sequence
-/

noncomputable section
namespace QuantumLearning.WordSelection

open Set Filter Topology Matrix _root_.Papers.quantum_learning_and_measurement.Phase
    _root_.Papers.quantum_learning_and_measurement.Phase.Metrology
open scoped ComplexOrder MatrixOrder ComplexConjugate

open WordFamily WordArms WordContour

variable {ι Ω : Type} {n : ι → Type} [∀ i, Fintype (n i)] [∀ i, DecidableEq (n i)]
    [∀ i, Nonempty (n i)] {slots : Ω → Finset ι} {S : Stream.Spaces n}
    {X Y D : ∀ i, Mat (n i)} {α : ℝ} {s m : ℕ}

variable {V U : ∀ i, Mat (n i)}
    (hv : ∀ i, traceless (S i)) (hx : ∀ i, proc (S i) (X i))
    (hV : ∀ i, X i = V i * (V i)ᴴ)
    (hU : ∀ i, Base (S i) (X i) (D i) (V i) (U i))
    (hr : ∀ i F, tester (S i) F → rp F (D i) = 0)
    {M : ℝ}

/-- `prices` is given by `Price (S i) (V i) (U i) (1/M)`. -/
def prices (S : Stream.Spaces n) (V U : ∀ i, Mat (n i)) (M : ℝ) (i : ι) :=
  Price (S i) (V i) (U i) (1/M)

include hv hx hV hU in
lemma prices_nonneg (hM : 0 < M) (i : ι) : 0 ≤ prices S V U M i := by
  obtain ⟨_,_,_,hp,_⟩ := price_attained (hv i) (hx i) (hV i) (hU i)
    (show 0 < 1/M by positivity)
  exact hp

include hv hx hV hU hr in
theorem low_price (I : Finset ι) (hM : 0 < M) (hm : WordFamily.score S X D I ≤ M ^ 2) :
    ∑ i ∈ I, prices S V U M i ≤ 31/20 := by
  choose W d he hk hd hf hu hp using
    fun i => price_attained (hv i) (hx i) (hV i) (hU i) (show 0 < 1/M by positivity)
  have hscore := phase_of_score hv hx hM.le hm
  have h0 (i : ι) (F : Mat (n i)) (hf : tester (S i) F) : (D i * F).trace = 0 := by
    rw [trace_mul_comm, ← trace_real hf.1.isHermitian (Stream.tangent_hermitian he i),
      hr i F hf, Complex.ofReal_zero]
  apply sum_bound (d := d) hM (one_of_score hv hV he hm)
  intro l hl hl'
  choose Z y hz ho hy hy' hb hc using fun i => hp i l hl hl'
  refine ⟨y,fun i => (D i * Z i).trace.im,fun i _ => ⟨hy i,hy' i⟩,
    fun i _ => hb i,fun i _ => hc i,?_⟩
  intro a ha ha' h
  let F := fun i => ((Fintype.card (n i) : ℝ)⁻¹) • (1 : Mat (n i))
  let T := fun i => a • Z i + (1-a) • F i
  have ht (i : ι) := dilute (hx i) (uniform_tester (hv i))
    (h0 i (F i) (uniform_tester (hv i))) (hz i) (ho i) ha.le ha'
  have hb' : ∑ i ∈ I, (D i * T i).trace.im =
      a * ∑ i ∈ I, (D i * Z i).trace.im := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => (ht i).2.2
  rw [Finset.mul_sum, ← hb']
  exact hscore T (fun i => a*y i) (fun i _ => ⟨(ht i).1,(ht i).2.1⟩)
    (by rwa [← Finset.mul_sum])

end QuantumLearning.WordSelection


end

end Papers.quantum_learning_and_measurement
