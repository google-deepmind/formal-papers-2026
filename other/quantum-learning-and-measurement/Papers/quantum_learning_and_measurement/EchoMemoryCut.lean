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

public import Papers.quantum_learning_and_measurement.EchoMemoryFrame

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# The common-continuation rank obstruction

A cut means the same continuation acts on all the prefixes of one path.
Every quantum register crossing the cut belongs to its intermediate type.
-/

open Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate Kronecker

noncomputable section
namespace Phase.EchoMemory

variable {a b d ι : Type} [Fintype d]

/-- `Fits` is given by `∃ (C : Matrix b d ℂ) (L : Matrix d a ℂ) (K : ι → Matrix d a ℂ), C * L = P
∧ ∀ i, C * K i = W i`. -/
def Fits (d : Type) [Fintype d] (P : Matrix b a ℂ) (W : ι → Matrix b a ℂ) : Prop :=
  ∃ (C : Matrix b d ℂ) (L : Matrix d a ℂ) (K : ι → Matrix d a ℂ),
    C * L = P ∧ ∀ i, C * K i = W i

lemma pack_mul (C : Matrix b d ℂ) (L : Matrix d a ℂ) (K : ι → Matrix d a ℂ) :
    C * pack L K = pack (C * L) (fun i => C * K i) := by
  ext x ⟨i,y⟩
  cases i <;> rfl

variable [Fintype a] [Fintype ι] {P : Matrix b a ℂ} {W : ι → Matrix b a ℂ}

omit [Fintype a] [Fintype ι] in
theorem Fits.rank [Finite a] [Finite ι] (h : Fits d P W) : (pack P W).rank ≤ Fintype.card d := by
  let _ := Fintype.ofFinite a
  let _ := Fintype.ofFinite ι
  obtain ⟨C,L,K,he,hk⟩ := h
  have hh := pack_mul C L K
  rw [he,funext hk] at hh
  rw [← hh]
  exact (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_le_card_width _)

omit [Fintype a] [Fintype ι] in
lemma Fits.cancel {c : ℂ} (hc : c ≠ 0)
    (h : Fits d (c • P) (fun i => c • W i)) : Fits d P W := by
  obtain ⟨C,L,K,he,hk⟩ := h
  refine ⟨c⁻¹ • C,L,K,?_,fun i => ?_⟩
  · rw [Matrix.smul_mul,he,smul_smul,inv_mul_cancel₀ hc,one_smul]
  rw [Matrix.smul_mul,hk,smul_smul,inv_mul_cancel₀ hc,one_smul]

variable [Fintype b] [DecidableEq a] [Nonempty a] {ω : Type} [Fintype ω]
  {m : ℕ} {B : ω → Matrix b a ℂ} {Y : Fin m → ι → ω → Matrix b a ℂ}

/-- Any nonzero nominal path must support a full frame at every cut.
The intermediate type is allowed to depend on both the path and the cut. -/
theorem branch_obstruction (hf : Frame P W)
    (he : ∀ j, ∑ i, ∑ h, hs (Y j i h) (Y j i h) =
      (Fintype.card ι : ℂ) * Fintype.card a)
    (h0 : output B = outer P P)
    (hd : ∀ i, (∑ j, outputD B (Y j i)) = (m : ℂ) • response P (W i)) :
    (∃ h, B h ≠ 0) ∧ ∀ h, B h ≠ 0 → ∀ j, ∀ (e : Type) [Fintype e],
      Fits e (B h) (fun i => Y j i h) →
      Fintype.card a * (Fintype.card ι + 1) ≤ Fintype.card e := by
  obtain ⟨c,hc,hb,hy⟩ := rigid_insertions hf.mass hf.centered
    (fun j => (he j).trans hf.energy.symm) h0 hd
  constructor
  · obtain ⟨h,hn⟩ := nonzero_branch hc
    refine ⟨h,?_⟩
    rw [hb]
    exact smul_ne_zero hn (fun h => hf.mass (by rw [h]; simp [hs]))
  intro h hn j e _ hfit
  have hc' : c h ≠ 0 := fun he => hn (by rw [hb,he,zero_smul])
  simp only [hb,hy] at hfit
  exact hf.full.symm.trans_le (Fits.cancel hc' hfit).rank


end Phase.EchoMemory
end

end Papers.quantum_learning_and_measurement
