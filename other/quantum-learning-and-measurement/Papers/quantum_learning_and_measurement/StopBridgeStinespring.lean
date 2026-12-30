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

public import Papers.quantum_learning_and_measurement.StopBridgeMinimalChoi

@[expose] public section

namespace Papers.quantum_learning_and_measurement
open Matrix QuantumLearning.CombFactor Finset Module
open scoped Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate
  InnerProductSpace Kronecker
noncomputable section
namespace Phase.Operations
open Phase.UnitaryMemory

variable {n a b e h k s d r : Type} [Fintype n] [DecidableEq n]
  [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b] [Fintype e] [DecidableEq e]
  [Fintype h] [DecidableEq h] [Fintype k] [DecidableEq k] [Fintype s] [DecidableEq s]
  [Fintype d] [DecidableEq d] [Fintype r] [DecidableEq r]
  {m p : ℕ} {f : (Fin p → ℝ) → Mat n} {A : Option (Fin p) → Mat n}
variable {N : Matrix (b × e) a ℂ} {D : Fin p → Operation a b} {Φ : Operation n a}
  {Y : Images p a (b × e)} {K : Matrix (b × h) (Slots m n × a) ℂ}

/-- Fields of `CPTP` for the companion construction: `positive`, `trace`. -/
structure CPTP (F : Operation a b) : Prop where
  /-- `CPTP.positive` has type `(choi F).PosSemidef`. -/
  positive : (choi F).PosSemidef
  /-- `CPTP.trace` has type `∀ X, (F X).trace = X.trace`. -/
  trace : ∀ X, (F X).trace = X.trace

omit [DecidableEq b] [DecidableEq e] in
theorem channel (hn : Nᴴ * N = 1) : CPTP (cross N N) := by
  constructor
  · rw [choi_output]
    exact (Matrix.posSemidef_conjTranspose_mul_self _).transpose.submatrix _
  intro X
  rw [output_trace,hn,Matrix.one_mul]

omit [DecidableEq k] [Fintype k] in
theorem thin_gram [Finite k] {G : Mat k} (hg : G.PosSemidef) :
    ∃ R : Matrix (Fin G.rank) k ℂ, Rᴴ*R = G := by
  classical
  let _ := Fintype.ofFinite k
  obtain ⟨B,hb⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hg.nonneg
  rw [Matrix.star_eq_conjTranspose] at hb
  have hr : B.rank = G.rank := by rw [← Matrix.rank_conjTranspose_mul_self,← hb]
  obtain ⟨V,_,hv⟩ := span_embedding B hr
  refine ⟨Vᴴ*B,?_⟩
  rw [conjTranspose_mul,conjTranspose_conjTranspose,Matrix.mul_assoc,← Matrix.mul_assoc V,
    hv,← hb]

omit [DecidableEq b] in
theorem CPTP.dilate {F : Operation a b} (hf : CPTP F) :
    ∃ N : Matrix (b × Fin (choi F).rank) a ℂ, Nᴴ*N = 1 ∧ Minimal N ∧ F = cross N N := by
  classical
  obtain ⟨R,hr⟩ := thin_gram hf.positive
  let N : Matrix (b × Fin (choi F).rank) a ℂ := Matrix.of fun w x => star (R w.2 (x,w.1))
  have he : F = cross N N := by
    apply choi_injective
    ext ⟨x,i⟩ ⟨y,j⟩
    refine (Matrix.ext_iff.mpr hr.symm _ _).trans ?_
    change (Rᴴ*R) (x,i) (y,j) = cross N N (Matrix.single x y 1) i j
    rw [cross_unit,Matrix.mul_apply]
    simp [N]
  have ht := hf.trace
  rw [he] at ht
  refine ⟨N,isometry_of_trace _ ht,?_,he⟩
  rw [minimal_iff,← he,Fintype.card_fin]

/-- `Requests` is given by `∃ (h : Type) (_ : Fintype h) (K : Matrix (b × h) (Slots m n × a) ℂ),
ChannelTest K ∧ returned K (f 0) = F ∧ ∀ i X, HasDerivAt (fun x : ℝ => returned K (f (Pi.single i
x)) X) (D i X) 0`. -/
def Requests (m : ℕ) (f : (Fin p → ℝ) → Mat n) (F : Operation a b)
    (D : Fin p → Operation a b) :=
  ∃ (h : Type) (_ : Fintype h) (K : Matrix (b × h) (Slots m n × a) ℂ),
    ChannelTest K ∧ returned K (f 0) = F ∧
      ∀ i X, HasDerivAt (fun x : ℝ => returned K (f (Pi.single i x)) X) (D i X) 0

theorem requests_iff [Nonempty a] (hf : Sensor f A) (hm : 0 < m)
    {F : Operation a b} (hc : CPTP F) (D : Fin p → Operation a b) :
    ∃ N : Matrix (b × Fin (choi F).rank) a ℂ, Nᴴ*N = 1 ∧ Minimal N ∧ F = cross N N ∧
      (Requests m f F D ↔ Admissible m A N D) := by
  obtain ⟨N,hn,ht,he⟩ := hc.dilate
  refine ⟨N,hn,ht,he,?_⟩
  rw [← operation_iff hf hm hn ht]
  constructor
  · rintro ⟨_,_,K,hk,hz,hd⟩
    exact ⟨_,_,K,hk,hz.trans he,hd⟩
  rintro ⟨_,_,K,hh⟩
  exact ⟨_,_,K,hh.test,hh.nominal.trans he.symm,hh.changes⟩

end Phase.Operations
end

end Papers.quantum_learning_and_measurement
