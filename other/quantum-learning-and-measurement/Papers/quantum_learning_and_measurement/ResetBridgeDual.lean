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

public import Papers.quantum_learning_and_measurement.ResetBridgeSegments

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Dual upper certificates for two-ending windows

Both excess planes are future pointing. The second has enough squared
norm to pay for the square root of the continuation determinant.
-/

open Matrix Phase Phase.UnitaryMemory QuantumLearning.CombFactor
open scoped Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate
  InnerProductSpace Kronecker

noncomputable section
namespace QuantumLearning.GatePair


namespace Gap

variable {G H P Q : Gram} {x d p : ℝ} {γ : Angle} {t : Tree}


namespace Face
variable {f g : Face}


lemma three_coordinates {a b c d e u v w : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hl : c ^ 2 + d ^ 2 + e ^ 2 ≤ a ^ 2) (hr : u ^ 2 + v ^ 2 + w ^ 2 ≤ b ^ 2) :
    c*u+d*v+e*w ≤ a*b := by
  apply le_of_sq_le_sq _ (mul_nonneg ha hb)
  rw [mul_pow]
  refine le_trans ?_ (mul_le_mul hl hr (by positivity) (sq_nonneg a))
  linarith only [sq_nonneg (c*v-d*u),sq_nonneg (c*w-e*u),sq_nonneg (d*w-e*v)]

/-- `Dominates` is given by `g.A ≤ f.A ∧ (f.B-g.B)^2+(f.E-g.E)^2+c^2 ≤ (f.A-g.A)^2`. -/
def Dominates (f g : Face) (c : ℝ) : Prop :=
  g.A ≤ f.A ∧ (f.B-g.B)^2+(f.E-g.E)^2+c^2 ≤ (f.A-g.A)^2

lemma Dominates.bound {c : ℝ} (h : f.Dominates g c) (G : Gram) :
    g.fee G + c*G.gap ≤ f.fee G := by
  have hh := three_coordinates (sub_nonneg.mpr h.1) G.mass_nonneg h.2
    (show G.link^2+G.bias^2+G.gap^2 ≤ G.mass^2 by linarith only [G.gap_sq])
  unfold fee amount
  linarith only [hh]

/-- `pull` is given by `⟨f.A,f.B*k,f.E⟩`. -/
def pull (f : Face) (k : ℝ) : Face := ⟨f.A,f.B*k,f.E⟩

/-- `Dual` is given by `0 ≤ g.B ∧ h.Dominates f 0 ∧ h.Dominates (g.pull k) (g.B*s)`. -/
def Dual (k s : ℝ) (f g h : Face) : Prop :=
  0 ≤ g.B ∧ h.Dominates f 0 ∧ h.Dominates (g.pull k) (g.B*s)

lemma rotated (f : Face) (hg : 0 ≤ f.B) (G : Gram) {n : ℕ}
    (hn : n * γ.θ ≤ Real.pi / 2) :
    f.fee (G.calls γ n) ≤
      (f.pull (Real.cos (n*γ.θ))).fee G + f.B*Real.sin (n*γ.θ)*G.gap := by
  rw [fee,Gram.calls_mass,Gram.calls_bias,Gram.calls_link G γ n hn]
  have hh := mul_le_mul_of_nonneg_left
    (le_max_right 0 (G.link*Real.cos (n*γ.θ)-G.gap*Real.sin (n*γ.θ))) hg
  simp only [fee,amount,pull]
  linarith only [hh]

lemma Dual.split {h : Face} {n : ℕ} (hh : Dual (Real.cos (n * γ.θ)) (Real.sin (n * γ.θ)) f g h)
    (hn : n * γ.θ ≤ Real.pi / 2) (he : G.Split P Q) :
    f.fee P + g.fee (Q.calls γ n) ≤ h.fee G := by
  rw [← h.fee_split he]
  have h₁ := hh.2.1.bound P
  rw [zero_mul,add_zero] at h₁
  exact add_le_add h₁ ((rotated g hh.1 Q hn).trans (hh.2.2.bound Q))

/-- `Tangent` is given by `0 < k ∧ 0 ≤ f.A ∧ f.E = 0 ∧ k^2 + f.B^2 ≤ (f.A*k)^2`. -/
def Tangent (k : ℝ) (f : Face) : Prop :=
  0 < k ∧ 0 ≤ f.A ∧ f.E = 0 ∧ k^2 + f.B^2 ≤ (f.A*k)^2

lemma Tangent.score {k : ℝ} (h : Tangent k f) (hk : k ≤ 1) (G : Gram) :
    G.score k ≤ f.fee G := by
  have hl : 0 ≤ G.mass^2-(k*G.link)^2 := sub_nonneg.mpr (pow_le_pow_left₀
    (mul_nonneg h.1.le G.link_nonneg)
    ((mul_le_of_le_one_left G.link_nonneg hk).trans G.link_le) 2)
  have he : (G.score k)^2+(k*G.link)^2+0^2 ≤ G.mass^2 := by
    rw [Gram.score_link,Real.sq_sqrt hl]
    linarith
  have hh := three_coordinates (mul_nonneg h.2.1 h.1.le) G.mass_nonneg
    (show k^2+f.B^2+0^2 ≤ (f.A*k)^2 by simpa using h.2.2.2) he
  rw [fee,amount,h.2.2.1]
  apply le_of_mul_le_mul_left _ h.1
  linarith only [hh]

theorem Tangent.chain {l : List ℕ} (h : Tangent (Tree.product γ l) f) :
    f.Bound (Tree.chain γ l) := by
  intro G
  rw [Tree.chain_score]
  exact h.score (Tree.product_range γ l).2 _

end Face
end Gap
end QuantumLearning.GatePair

end

end Papers.quantum_learning_and_measurement
