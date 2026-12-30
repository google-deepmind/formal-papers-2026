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

public import Papers.quantum_learning_and_measurement.PaperAuditNineAssign
public import Papers.quantum_learning_and_measurement.WordSelectionPriceBound

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# The single-device cost for the sharper scheduling guarantee
-/

noncomputable section
namespace QuantumLearning.Nine

open _root_.Papers.quantum_learning_and_measurement.Phase
    _root_.Papers.quantum_learning_and_measurement.Phase.Metrology Matrix WordArms WordContour
    WordSelection WordFamily Set Filter Topology
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder ComplexConjugate


variable {n : Type} [Fintype n] [DecidableEq n] [Nonempty n]
    {S : Submodule ℝ (Mat n)} {V W X D Z : Mat n}
variable {r : ℝ}
theorem price_fixed (hv : traceless S) (hx : proc S X) (hV : X = V * Vᴴ)
    (hW : Base S X D V W) (hr : 0 < r) :
    ∃ (U : Mat n) (d : ℝ), D = U*Vᴴ+V*Uᴴ ∧ 0 ≤ Price S V W r ∧ 0 ≤ d ∧
      Feasible S V W r (Price S V W r) ∧
      (∀ F, tester S F → charge V U r F ≤ Price S V W r) ∧
      ∀ l, 0 < l → l < 1 →
      ∃ (Z : Mat n) (y : ℝ), cross S Z ∧ (X*Z).trace = ((1-y : ℝ) : ℂ) ∧
        0 ≤ y ∧ y ≤ loss l*d^2 ∧ 0 ≤ (D*Z).trace.im ∧
        rate r (Real.sqrt (jOne S X D)/2) l d y (Price S V W r) (D*Z).trace.im := by
  obtain ⟨hB,hw⟩ := hW
  have hx' : proc S (V*Vᴴ) := hV ▸ hx
  obtain ⟨g,K,d,hg,hK,hd,hu,hmin,ha⟩ := optimal_price hv hx' hr
    (show 0 ≤ Real.sqrt (jOne S X D)/2 by positivity) (W := W) hw
  have he : IsLeast {k | Feasible S V W r k} K := by
    refine ⟨⟨g,hg,hu⟩,?_⟩
    rintro t ⟨b,hb,ht⟩
    obtain ⟨F,hf,h⟩ := hmin b hb
    exact h.trans (ht F hf)
  have hU := hB.trans (twist_tangent V W hg).symm
  have hD : D.IsHermitian := hB.symm ▸ gram_derivative_hermitian V W
  rw [Price, he.csInf_eq]
  refine ⟨_,d,hU,hK,hd,he.1,hu,fun l hl hl' => ?_⟩
  apply face hx.1.isHermitian hD
  have haa := ha l hl hl'
  rw [← hB, ← hV] at haa
  exact haa

variable {ι Ω : Type} {n : ι → Type} [∀ i, Fintype (n i)] [∀ i, DecidableEq (n i)]
    [∀ i, Nonempty (n i)] {slots : Ω → Finset ι} {S : Stream.Spaces n}
    {X Y D : ∀ i, Mat (n i)} {α : ℝ} {s m : ℕ}

variable {V U : ∀ i, Mat (n i)}
    (hv : ∀ i, traceless (S i)) (hx : ∀ i, proc (S i) (X i))
    (hV : ∀ i, X i = V i * (V i)ᴴ)
    (hU : ∀ i, Base (S i) (X i) (D i) (V i) (U i))
    (hr : ∀ i F, tester (S i) F → rp F (D i) = 0)
    {M : ℝ}

/-- `costs` is given by `Price (S i) (V i) (U i) (radius M)`. -/
def costs (S : Stream.Spaces n) (V U : ∀ i, Mat (n i)) (M : ℝ) (i : ι) :=
  Price (S i) (V i) (U i) (radius M)

include hv hx hV hU in
lemma costs_nonneg (hM : 0 < M) (i : ι) : 0 ≤ costs S V U M i := by
  obtain ⟨_,_,_,hp,_⟩ := price_fixed (hv i) (hx i) (hV i) (hU i)
    (radius_pos hM)
  exact hp

include hv hx hV hU hr in
theorem low_cost (I : Finset ι) (hM : 0 < M) (hm : WordFamily.score S X D I ≤ M ^ 2) :
    ∑ i ∈ I, costs S V U M i ≤ 1.706 := by
  choose W d he hk hd hf hu hp using
    fun i => price_fixed (hv i) (hx i) (hV i) (hU i) (radius_pos hM)
  have hscore := phase_of_score hv hx hM.le hm
  have h0 (i : ι) (F : Mat (n i)) (hf : tester (S i) F) : (D i * F).trace = 0 := by
    rw [trace_mul_comm, ← trace_real hf.1.isHermitian (Stream.tangent_hermitian he i),
      hr i F hf, Complex.ofReal_zero]
  apply sum_estimate (d := d) hM (one_of_score hv hV he hm)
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

end QuantumLearning.Nine
end

end Papers.quantum_learning_and_measurement
