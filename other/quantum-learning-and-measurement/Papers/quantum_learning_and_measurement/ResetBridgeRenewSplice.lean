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

public import Papers.quantum_learning_and_measurement.StopBridgeDyadPrice
public import Papers.quantum_learning_and_measurement.StopBridgeDyadEmbed
public import Papers.quantum_learning_and_measurement.StopBridgeChain

@[expose] public section

namespace Papers.quantum_learning_and_measurement
open Matrix Finset _root_.Papers.quantum_learning_and_measurement.Phase
    _root_.Papers.quantum_learning_and_measurement.Phase.Metrology
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate Kronecker Topology
noncomputable section
namespace QuantumLearning.Reset.Renewal
open QuantumLearning.StopBridge
open Precision Dyadic

variable {A Ω : Type} [Fintype A] [DecidableEq A] [Nonempty A] [Fintype Ω]
  {V : Submodule ℝ (Mat A)} {k n b m : ℕ}
  {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : E → Mat A}
  {D : E →L[ℝ] Mat A} {v : E}
variable {depth : Ω → ℕ} {H : ∀ z, Mat (Fin (depth z) → A)}

omit [Nonempty A] [DecidableEq A] in
lemma stitch {U : Mat (Fin n → A)} {W : Mat (Fin m → A)}
    (hu : U.PosSemidef) (hw : W.PosSemidef) (hb : n + m = b) :
    ∃ T : Mat (Fin b → A), T.PosSemidef ∧
      ∀ Y : ℕ → Mat A, (T * tape b Y).trace =
        (U * tape n Y).trace * (W * tape m (fun i => Y (n+i))).trace := by
  subst b
  refine ⟨join U W,join_psd hu hw,fun Y => ?_⟩
  rw [tape,join_pair]
  rfl

omit [Nonempty A] in
lemma splice (h : Readout V depth H) (hb : ∀ z, depth z ≤ b)
    (Γ : Ω → Type) [∀ z, Fintype (Γ z)]
    (K : ∀ z, Γ z → Mat (Fin (b - depth z) → A))
    (hk : ∀ z i, (K z i).PosSemidef) (ht : ∀ z, normalized V (∑ i, K z i)) :
    ∃ T : Sigma Γ → Mat (Fin b → A), (∀ y, (T y).PosSemidef) ∧
      (∀ Y : ℕ → Mat A, (∀ i, proc V (Y i)) → ∑ y, (T y * tape b Y).trace = 1) ∧
      ∀ y (Y : ℕ → Mat A), (T y * tape b Y).trace =
        (H y.1 * tape (depth y.1) Y).trace *
          (K y.1 y.2 * tape (b-depth y.1) (fun i => Y (depth y.1+i))).trace := by
  choose T hp he using fun y : Sigma Γ => stitch (h.positive y.1) (hk y.1 y.2)
    (Nat.add_sub_of_le (hb _))
  refine ⟨T,hp,?_,he⟩
  intro Y hy
  have hg (z : Ω) : ∑ i, (K z i * tape (b-depth z) (fun j => Y (depth z+j))).trace = 1 := by
    rw [← trace_sum,← Matrix.sum_mul]
    exact ht z _ (fun i => hy _)
  have hr (z : Ω) : (prob H z Y : ℂ) = (H z * tape (depth z) Y).trace :=
    trace_real (h.positive z).isHermitian (Phase.tensor_psd _ (fun i => (hy _).1)).isHermitian
  rw [Fintype.sum_sigma]
  simp only [he,← Finset.mul_sum,hg,_root_.mul_one,← hr,← Complex.ofReal_sum,h.normalized Y hy,
    Complex.ofReal_one]

omit [Nonempty A] in
theorem append (h : Readout V depth H) (hb : ∀ z, depth z ≤ b)
    (s : Surface V f D) (Γ : Ω → Type) [∀ z, Fintype (Γ z)]
    (P : ∀ z, Γ z → E → ℝ)
    (hp : ∀ z, tests V f (b - depth z) (Γ z) (P z)) :
    tests V f b (Sigma Γ) (StopBridge.chain (record H f) P) := by
  choose K hk ht he using hp
  obtain ⟨T,htp,hn,hs⟩ := splice h hb Γ K hk ht
  refine ⟨T,htp,?_,?_⟩
  · intro Y hy
    have ha := hn _ (feed_valid (s.valid 0) 0 hy)
    rw [Matrix.sum_mul,trace_sum]
    have hw : (fun i : Fin b => feed (f 0) 0 Y i) = Y := by
      funext i
      simpa only [zero_add] using feed_inside (f 0) 0 Y i
    rwa [tape,hw] at ha
  funext y x
  rw [StopBridge.chain,he]
  apply Complex.ofReal_injective
  rw [Complex.ofReal_mul]
  exact (congrArg₂ (· * ·)
    (trace_real (h.positive y.1).isHermitian (copies_psd _ (s.valid x).1).isHermitian)
    (trace_real (hk y.1 y.2).isHermitian (copies_psd _ (s.valid x).1).isHermitian)).trans
      ((hs y (fun _ => f x)).symm.trans
        (trace_real (htp y).isHermitian (copies_psd _ (s.valid x).1).isHermitian).symm)

end QuantumLearning.Reset.Renewal

end

end Papers.quantum_learning_and_measurement
