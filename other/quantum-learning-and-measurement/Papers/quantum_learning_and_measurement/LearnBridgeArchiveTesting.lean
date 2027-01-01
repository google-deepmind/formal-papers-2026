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

public import Papers.quantum_learning_and_measurement.LearnBridgeLineArchive

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Extracting binary tests from a common successful fit with arbitrary records
-/

open MeasureTheory Filter Finset
open scoped ENNReal Topology ComplexConjugate Real
noncomputable section
namespace QuantumLearning.Stationary

variable {x y t s w v : ℝ} {m n : ℤ}
variable {ι : Type} [Fintype ι] {M : ℝ}

namespace Lines
open QuantumLearning.Control.Probe (Op)
open QuantumLearning.Control.Volterra
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {G r a b : ℝ} {I : Type} [Fintype I] {u : I → ℤ}

open Info ProductTest
variable {N k batches : ℕ} {p q δ ε : ℝ} {O : Type}

variable {d : Option BinaryDevice} {B : BinaryDevice}
  {f : I → O → ℝ} {K : Line → I → ℝ}

open Bands Spectrum Wick

open Wick.Readout
variable {i : ι} {z z' : Line}
variable {J : ℕ} {T : Tuning M G} {c : ℝ}

namespace Archive

open scoped Classical in
/-- `Reports` is given by `∃ W : Line → {z // admissible M s z} → ℝ, Tree G (Hit G ε i) N W ∧ ∀ z,
p ≤ W z.val z`. -/
def Reports (i : ι) (M s G ε p : ℝ) (N : ℕ) :=
  ∃ W : Line → {z // admissible M s z} → ℝ,
    Tree G (Hit G ε i) N W ∧ ∀ z, p ≤ W z.val z

open scoped Classical in
omit [Fintype I] in
theorem Reports.compare [Finite I] (hf : Reports i M s G ε p N)
    (v w : I → {z // admissible M s z})
    (h : ∀ j, 2 * ε < eventDistance G (spike i (v j).property) (spike i (w j).property)) :
    ∃ K, Policy (Physical G none) (fun j => Hit G ε i (v j)) N N K ∧
      ∀ j, 2*p-1 ≤ K (v j).val j - K (w j).val j := by
  let _ := Fintype.ofFinite I
  obtain ⟨W,P,hp⟩ := hf
  let U := Sum.elim v w
  obtain ⟨Q,hQ,hq⟩ := P.finite (fun j => (U j).val) U
  have ha (j : I ⊕ I) : p ≤ Q (U j).val j := (hp (U j)).trans_eq (hq _ _).symm
  refine ⟨_,hQ.observe (@Sum.inl I I),fun j => ?_⟩
  have ht := hQ.disjoint (.inl j) (.inr j) (Hit.exclusive (h j)) (w j).val
  have hl : p ≤ Q (v j).val (.inl j) := ha (.inl j)
  have hr : p ≤ Q (w j).val (.inr j) := ha (.inr j)
  linarith

variable (T : Tuning M G)

open scoped Classical in
omit [Fintype I] in
theorem Reports.null_compare [Finite I] (hf : Reports i M s G ε p N)
    (hm : 0 ≤ M) (hu : Located u) (hz : ∀ j, admissible M s (u j, a))
    (he : 0 < ε) (ha : multiplier T * ε ≤ a) :
    ∃ K : Line → I → ℝ, Policy (Physical G none) (fun _ => Hit G ε i (Quiet s hm))
      N N K ∧ ∀ j, 2*p-1 ≤ K quiet j - K (u j,a) j := by
  let _ := Fintype.ofFinite I
  refine hf.compare (fun _ => Quiet s hm) (atFreq hz) fun j => ?_
  exact separation_distinct T i (admissible_quiet s hm) (hz j) (hu.2 j) le_rfl
    (hu.2 j).ne he ha

open scoped Classical in
theorem Reports.weak (hf : Reports i M s G ε p N) (hp : 1 / 2 ≤ p)
    (hm : 0 ≤ M) (hu : Located u) (hz : ∀ j, admissible M s (u j, a))
    (he : 0 < ε) (ha : multiplier T * ε ≤ a) (hb : a ≤ 1) :
    Fintype.card I * (2*p-1)^2 ≤ 4 * movement G * a * (N * access none) := by
  obtain ⟨_,P,gap⟩ := hf.null_compare T hm hu hz he ha
  have hh := search P hu ⟨(mul_pos (multiplier_pos T) he).le.trans ha,hb⟩
    (fun _ => Hit.valid _ _ _ _) (by linarith) gap
  linarith

open scoped Classical in
theorem Reports.known (hf : Reports i M s G ε p N) (hp : 1 / 2 < p)
    (hn : 0 < n) (ha : 0 < a) (hz : admissible M s (n, a))
    (hz' : admissible M s (n, a + multiplier T * ε)) (he : 0 < ε) :
    a ≤ shiftFactor T p * (N * access none) * ε^2 := by
  obtain ⟨_,P,gap⟩ := hf.compare (fun _ : Unit => ⟨_,hz⟩) (fun _ => ⟨_,hz'⟩)
    (fun _ => separation_same T i hz hz' hn he (by linarith))
  have hδ : 0 < 2*p-1 := by linarith
  have hh := single_pair P hn ha (le_add_of_nonneg_right (mul_pos (multiplier_pos T) he).le)
    hz'.mass (fun _ => Hit.valid _ _ _ _) hδ.le (gap ())
  apply le_of_mul_le_mul_right _ (pow_pos hδ 2)
  refine hh.trans_eq ?_
  unfold shiftFactor
  field_simp
  ring


end Archive
end Lines
end QuantumLearning.Stationary
end

end Papers.quantum_learning_and_measurement
