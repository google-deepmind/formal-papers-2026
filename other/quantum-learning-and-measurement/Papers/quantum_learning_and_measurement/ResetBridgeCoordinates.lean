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

public import Papers.quantum_learning_and_measurement.ResetBridgeSmallLimit

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Mass, signed bias and twice the modulus of the overlap
-/

open Matrix Phase Phase.UnitaryMemory QuantumLearning.CombFactor
open scoped Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate
  InnerProductSpace Kronecker

noncomputable section
namespace QuantumLearning.GatePair


namespace Gram
variable {G H P Q : Gram} {p d x : ℝ}


/-- `bias` is given by `G.a-G.b`. -/
def bias (G : Gram) := G.a-G.b
/-- `link` is given by `2*G.c`. -/
def link (G : Gram) := 2*G.c
/-- `gap` is given by `Real.sqrt (G.mass^2-G.bias^2-G.link^2)`. -/
def gap (G : Gram) := Real.sqrt (G.mass^2-G.bias^2-G.link^2)

/-- `ClassicalPrior` is given by `G.c^2 = G.a*G.b`. -/
def ClassicalPrior (G : Gram) : Prop := G.c^2 = G.a*G.b

/-- `Represents` is given by `G.mass = p ∧ G.bias = d ∧ G.link = x`. -/
def Represents (G : Gram) (p d x : ℝ) : Prop :=
  G.mass = p ∧ G.bias = d ∧ G.link = x

theorem coordinates_ext (hm : G.mass = H.mass) (hd : G.bias = H.bias)
    (hx : G.link = H.link) : G = H := by
  unfold mass at hm
  unfold bias at hd
  unfold link at hx
  exact Gram.ext (by linarith) (by linarith) (by linarith)

lemma link_nonneg (G : Gram) : 0 ≤ G.link := mul_nonneg (by norm_num) G.hc
lemma link_le (G : Gram) : G.link ≤ G.mass := G.twice_le
lemma bias_le (G : Gram) : G.bias ≤ G.mass := by unfold bias mass;linarith [G.hb]
lemma bias_lower (G : Gram) : -G.mass ≤ G.bias := by unfold bias mass;linarith [G.ha]

theorem cone (G : Gram) : G.bias^2+G.link^2 ≤ G.mass^2 := by
  unfold mass bias link
  linarith only [G.bound]

theorem gap_nonneg (G : Gram) : 0 ≤ G.gap := Real.sqrt_nonneg _

theorem gap_sq (G : Gram) : G.gap^2 = G.mass^2-G.bias^2-G.link^2 :=
  Real.sq_sqrt (by linarith only [G.cone])

theorem gap_formula (G : Gram) : G.gap = 2*Real.sqrt (G.a*G.b-G.c^2) := by
  have he : G.mass^2-G.bias^2-G.link^2 = 2^2*(G.a*G.b-G.c^2) := by
    unfold mass bias link
    ring
  rw [gap,he,Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq (by norm_num : (0:ℝ) ≤ 2)]

theorem pure_iff : G.ClassicalPrior ↔ G.bias^2+G.link^2 = G.mass^2 := by
  unfold ClassicalPrior bias link mass
  constructor <;> intro h <;> linarith only [h]

lemma erase_pure (G : Gram) : (G.keep false).ClassicalPrior :=
  Real.sq_sqrt (mul_nonneg G.ha G.hb)

lemma score_link (G : Gram) (k : ℝ) : G.score k = Real.sqrt (G.mass^2-(k*G.link)^2) := by
  rw [score,link,mul_left_comm k,mul_assoc]

lemma Represents.pure (h : G.Represents p d x) (he : d ^ 2 + x ^ 2 = p ^ 2) : G.ClassicalPrior := by
  rw [pure_iff,h.1,h.2.1,h.2.2,he]

theorem make (hp : 0 ≤ p) (hx : 0 ≤ x) (hc : d ^ 2 + x ^ 2 ≤ p ^ 2) :
    ∃ G : Gram, G.Represents p d x := by
  have h := le_of_sq_le_sq (show d^2 ≤ p^2 by linarith [sq_nonneg x]) hp
  have h' := le_of_sq_le_sq (show (-d)^2 ≤ p^2 by linarith [sq_nonneg x]) hp
  refine ⟨⟨(p+d)/2,(p-d)/2,x/2,by linarith,by linarith,by linarith,
    by linarith only [hc]⟩,?_⟩
  simp only [Represents,mass,bias,link]
  constructor
  · ring
  · constructor <;> ring

lemma split_iff : G.Split P Q ↔
    G.mass = P.mass + Q.mass ∧ G.bias = P.bias + Q.bias ∧ G.link = P.link + Q.link := by
  unfold mass bias link
  constructor
  · intro h
    rw [h.left,h.right,h.cross]
    exact ⟨by ring,by ring,by ring⟩
  · rintro ⟨h,h',h''⟩
    exact ⟨by linarith,by linarith,by linarith⟩

lemma Represents.scale (h : G.Represents p d x) {r : ℝ} (hr : 0 ≤ r) :
    (G.scale r hr).Represents (r*p) (r*d) (r*x) := by
  rw [← h.1,← h.2.1,← h.2.2]
  exact ⟨G.scale_mass hr,(mul_sub ..).symm,mul_left_comm ..⟩

lemma calls_bias (G : Gram) (γ : Angle) (n : ℕ) : (G.calls γ n).bias = G.bias := by
  rw [bias,calls_left,calls_right]; rfl

lemma calls_mass (G : Gram) (γ : Angle) (n : ℕ) : (G.calls γ n).mass = G.mass := by
  rw [mass,calls_left,calls_right]; rfl

lemma calls_link (G : Gram) (γ : Angle) (n : ℕ) (hl : n * γ.θ ≤ Real.pi / 2) :
    (G.calls γ n).link = max 0 (G.link*Real.cos (n*γ.θ)-G.gap*Real.sin (n*γ.θ)) := by
  rw [link,calls_formula G γ n hl,mul_max_of_nonneg _ _ (by norm_num : (0:ℝ) ≤ 2),
    mul_zero,gap_formula,link]
  congr 1
  ring

end Gram
end QuantumLearning.GatePair

end

end Papers.quantum_learning_and_measurement
