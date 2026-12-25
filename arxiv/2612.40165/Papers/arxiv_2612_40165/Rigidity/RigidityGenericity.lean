/-
Copyright 2026 Caius Folkerts.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Caius Folkerts, The lower bound theorem for cubical polytopes.
   arXiv:2612.40165v1, 24 December 2026.
   https://arxiv.org/abs/2612.40165v1
   The author retains copyright in the paper.
   Adapted from the author's Lean project at caiusdfolkerts/research,
   4b455f80df437627864bbf3b44ccd44e03a92de8. See README.md for changes and credit.
-/

public import Papers.arxiv_2612_40165.Rigidity.BipartiteSystem
public import Papers.arxiv_2612_40165.Rigidity.GenericRank
public import Mathlib.RingTheory.AlgebraicIndependent.Defs

@[expose] public section

namespace Papers.arxiv_2612_40165

/-!
# Generic normalized bipartite rigidity over the rationals

Pin the vector at one black vertex. The resulting homogeneous matrix has
entries in a polynomial ring over ℚ. Its Gram determinant converts a single
successful real specialization to a certificate that works for every tuple
algebraically independent over ℚ, just as in the manuscript.
-/

noncomputable section

namespace Cubical.Bipartite

open Matrix

variable {B W E : Type*} {d : ℕ}

/-- The trivial motion with common black vector `u`. -/
def trivialMotion (p : W → Fin d → ℝ) (u : Fin d → ℝ) : Motion B W d :=
  (fun _ => u, fun w => -(∑ i, p w i * u i))

theorem trivialMotion_mem (black : E → B) (white : E → W) (p : W → Fin d → ℝ)
    (u : Fin d → ℝ) : trivialMotion p u ∈ solutionSpace d black white p := by
  rw [mem_solutionSpace_iff]
  intro e
  exact add_neg_cancel _

/-- At this placement all normalized bipartite motions are trivial. -/
def RigidPlacement (black : E → B) (white : E → W) (p : W → Fin d → ℝ) : Prop :=
  ∀ m ∈ solutionSpace d black white p, ∃ u, m = trivialMotion p u

/-- A nonzero rational polynomial certifies rigidity on its nonvanishing set. -/
def OneDRigid [Fintype W] (d : ℕ) (black : E → B) (white : E → W) : Prop :=
  d ≤ Fintype.card W ∧
  ∃ q : MvPolynomial (W × Fin d) ℚ, q ≠ 0 ∧
    ∀ x : W × Fin d → ℝ, MvPolynomial.aeval x q ≠ 0 →
      RigidPlacement black white (fun w i => x (w, i))

theorem OneDRigid.of_algebraicIndependent [Fintype W] {black : E → B} {white : E → W}
    (h : OneDRigid d black white) {x : W × Fin d → ℝ} (hx : AlgebraicIndependent ℚ x) :
    RigidPlacement black white (fun w i => x (w, i)) := by
  obtain ⟨_, q, hq, h⟩ := h
  exact h x fun he => hq (hx.eq_zero_of_aeval_eq_zero q he)

namespace Pinned

/-- Coordinates of a motion with vector variables at black vertices. -/
abbrev Coordinates (B W : Type*) (d : ℕ) := (B × Fin d) ⊕ W

/-- Write the vector and scalar assignments as one coordinate function. -/
def pack (m : Motion B W d) : Coordinates B W d → ℝ :=
  Sum.elim (fun bi => m.1 bi.1 bi.2) m.2

/-- Recover the vector and scalar assignments from a coordinate function. -/
def unpack (z : Coordinates B W d → ℝ) : Motion B W d :=
  (fun b i => z (.inl (b, i)), fun w => z (.inr w))

theorem unpack_pack (m : Motion B W d) : unpack (pack m) = m := rfl

theorem pack_unpack (z : Coordinates B W d → ℝ) : pack (unpack z) = z := by
  funext j
  cases j <;> rfl

variable (d) (black : E → B) (white : E → W) (b₀ : B)

attribute [local instance low] Classical.propDecidable

/-- The extra `d` rows force the black vector at `b₀` to vanish. -/
def polynomialMatrix :
    Matrix (E ⊕ Fin d) (Coordinates B W d) (MvPolynomial (W × Fin d) ℚ) :=
  fun row col => match row, col with
  | .inl e, .inl (b, i) => if b = black e then MvPolynomial.X (white e, i) else 0
  | .inl e, .inr w => if w = white e then 1 else 0
  | .inr j, .inl (b, i) => if b = b₀ then (if i = j then 1 else 0) else 0
  | .inr _, .inr _ => 0

/-- Specialize the polynomial matrix of edge and pinning constraints. -/
def matrixAt (x : W × Fin d → ℝ) : Matrix (E ⊕ Fin d) (Coordinates B W d) ℝ :=
  (polynomialMatrix d black white b₀).map (MvPolynomial.aeval x)

variable [Fintype B] [Fintype W]

theorem edge_row (x : W × Fin d → ℝ) (z : Coordinates B W d → ℝ) (e : E) :
    (matrixAt d black white b₀ x).mulVec z (.inl e) =
      (∑ i, x (white e, i) * (unpack z).1 (black e) i) + (unpack z).2 (white e) := by
  simp [matrixAt, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fintype.sum_prod_type,
    polynomialMatrix, apply_ite, ite_mul, Finset.sum_ite_irrel, unpack]

theorem pin_row (x : W × Fin d → ℝ) (z : Coordinates B W d → ℝ) (j : Fin d) :
    (matrixAt d black white b₀ x).mulVec z (.inr j) = (unpack z).1 b₀ j := by
  simp [matrixAt, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fintype.sum_prod_type,
    polynomialMatrix, apply_ite, ite_mul, Finset.sum_ite_irrel, unpack]

theorem kernel_iff (x : W × Fin d → ℝ) (z : Coordinates B W d → ℝ) :
    (matrixAt d black white b₀ x).mulVec z = 0 ↔
      unpack z ∈ solutionSpace d black white (fun w i => x (w, i)) ∧ (unpack z).1 b₀ = 0 := by
  rw [mem_solutionSpace_iff]
  constructor
  · intro h
    exact ⟨fun e => (edge_row d black white b₀ x z e).symm.trans (congrFun h (.inl e)),
      funext fun j => (pin_row d black white b₀ x z j).symm.trans (congrFun h (.inr j))⟩
  · rintro ⟨he, hp⟩
    funext row
    cases row with
    | inl e => exact (edge_row d black white b₀ x z e).trans (he e)
    | inr j => exact (pin_row d black white b₀ x z j).trans (congrFun hp j)

theorem injective_iff (x : W × Fin d → ℝ) :
    Function.Injective (matrixAt d black white b₀ x).mulVec ↔
      RigidPlacement black white (fun w i => x (w, i)) := by
  let p := fun w i => x (w, i)
  constructor
  · intro hinj m hm
    let u := m.1 b₀
    let n := m - trivialMotion p u
    have hn : n ∈ solutionSpace d black white p :=
      (solutionSpace _ _ _ _).sub_mem hm (trivialMotion_mem black white p u)
    have hpin : n.1 b₀ = 0 := sub_self _
    have hz : pack n = 0 := by
      apply hinj
      rw [Matrix.mulVec_zero, kernel_iff, unpack_pack]
      exact ⟨hn, hpin⟩
    exact ⟨u, sub_eq_zero.mp (show n = 0 from congrArg unpack hz)⟩
  · intro h u v he
    have hz := (kernel_iff d black white b₀ x (u - v)).mp (by
      rw [Matrix.mulVec_sub, he, sub_self])
    obtain ⟨t, ht⟩ := h _ hz.1
    have ht0 : t = 0 := by
      have hh := hz.2
      rw [ht] at hh
      exact hh
    subst t
    have hun : unpack (u - v) = 0 := by
      rw [ht]
      ext <;> simp [trivialMotion]
    apply sub_eq_zero.mp
    rw [← pack_unpack (u - v), hun]
    funext j
    cases j <;> rfl

variable [Fintype E]

/-- The rational polynomial used for genericity. -/
def certificate : MvPolynomial (W × Fin d) ℚ :=
  let M := polynomialMatrix d black white b₀
  (Mᵀ * M).det

theorem aeval_certificate (x : W × Fin d → ℝ) :
    MvPolynomial.aeval x (certificate d black white b₀) =
      ((matrixAt d black white b₀ x)ᵀ * matrixAt d black white b₀ x).det := by
  unfold certificate
  rw [AlgHom.map_det]
  congr 1
  ext i j
  simp [AlgHom.mapMatrix_apply, matrixAt, Matrix.mul_apply, map_sum, map_mul]

theorem certificate_iff (x : W × Fin d → ℝ) :
    MvPolynomial.aeval x (certificate d black white b₀) ≠ 0 ↔
      RigidPlacement black white (fun w i => x (w, i)) := by
  rw [aeval_certificate, gram_det_ne_zero_iff, injective_iff]

end Pinned

/-- One successful placement suffices for rigidity at every generic one. -/
theorem RigidPlacement.oneDRigid [Finite B] [Fintype W] [Finite E]
    {black : E → B} {white : E → W} {p : W → Fin d → ℝ}
    (h : RigidPlacement black white p) (b₀ : B) (hw : d ≤ Fintype.card W) :
    OneDRigid d black white := by
  let : Fintype B := Fintype.ofFinite B
  let : Fintype E := Fintype.ofFinite E
  refine ⟨hw, Pinned.certificate d black white b₀, ?_,
    fun x => (Pinned.certificate_iff d black white b₀ x).mp⟩
  intro he
  have hne := (Pinned.certificate_iff d black white b₀ (fun z => p z.1 z.2)).mpr h
  rw [he, map_zero] at hne
  exact hne rfl

/-- The nonvanishing locus in the definition has a real point. -/
theorem OneDRigid.exists_placement [Fintype W] {black : E → B} {white : E → W}
    (h : OneDRigid d black white) : ∃ p : W → Fin d → ℝ, RigidPlacement black white p := by
  obtain ⟨_, q, hq, h⟩ := h
  have hn : MvPolynomial.map (algebraMap ℚ ℝ) q ≠ 0 := by
    intro he
    exact hq (MvPolynomial.map_injective _ (FaithfulSMul.algebraMap_injective ℚ ℝ)
      (he.trans (map_zero _).symm))
  obtain ⟨x, hx⟩ := Cubical.exists_eval_ne_zero hn
  rw [MvPolynomial.eval_map, ← MvPolynomial.aeval_def] at hx
  exact ⟨_, h x hx⟩

/-- Equation (2.3) describes exactly the original motion equations after
division by the nonzero scalar at each black vertex. The equivalence holds
at every placement, with no genericity or rigidity assumption. -/
theorem normalized_equations_iff (black : E → B) (white : E → W)
    (p : W → Fin d → ℝ) (t : B → ℝ) (ht : ∀ b, t b ≠ 0)
    (x : B → Fin d → ℝ) (s : W → ℝ) :
    ((fun b i => x b i / t b), s) ∈ solutionSpace d black white p ↔
      ∀ e, (∑ i, p (white e) i * x (black e) i) + t (black e) * s (white e) = 0 := by
  rw [mem_solutionSpace_iff]
  apply forall_congr'
  intro e
  dsimp only
  simp_rw [← mul_div_assoc, ← Finset.sum_div]
  rw [← mul_right_inj' (ht (black e)), mul_add, mul_div_cancel₀ _ (ht _), mul_zero]

/-- Returning to the original Kalai–Nevo–Novik equations, every nonzero
black scale is allowed. Division occurs only after its nonvanishing proof. -/
theorem RigidPlacement.unnormalized {black : E → B} {white : E → W}
    {p : W → Fin d → ℝ} (h : RigidPlacement black white p)
    (t : B → ℝ) (ht : ∀ b, t b ≠ 0) (u : B → Fin d → ℝ) (s : W → ℝ)
    (he : ∀ e, (∑ i, p (white e) i * u (black e) i) + t (black e) * s (white e) = 0) :
    ∃ a : Fin d → ℝ, (∀ b i, u b i = t b * a i) ∧ (∀ w, s w = -(∑ i, p w i * a i)) := by
  let m : Motion B W d := (fun b i => u b i / t b, s)
  have hm : m ∈ solutionSpace d black white p :=
    (normalized_equations_iff black white p t ht u s).mpr he
  obtain ⟨a, ha⟩ := h m hm
  refine ⟨a, fun b i => ?_, fun w => congrFun (congrArg Prod.snd ha) w⟩
  have eq : u b i / t b = a i := congrFun (congrFun (congrArg Prod.fst ha) b) i
  exact ((div_eq_iff (ht b)).mp eq).trans (mul_comm _ _)

/-- At every algebraically independent tuple the original equations for a
`(1,d)`-rigid graph have precisely the trivial solutions. The scalar at each
black vertex can be prescribed arbitrarily away from zero. -/
theorem OneDRigid.unnormalized_iff [Fintype W] {black : E → B} {white : E → W}
    (h : OneDRigid d black white) {q : W × Fin d → ℝ} (hq : AlgebraicIndependent ℚ q)
    (t : B → ℝ) (ht : ∀ b, t b ≠ 0) (x : B → Fin d → ℝ) (s : W → ℝ) :
    (∀ e, (∑ i, q (white e, i) * x (black e) i) + t (black e) * s (white e) = 0) ↔
      ∃ a : Fin d → ℝ, (∀ b i, x b i = t b * a i) ∧ (∀ w, s w = -(∑ i, q (w, i) * a i)) := by
  refine ⟨(h.of_algebraicIndependent hq).unnormalized t ht x s, ?_⟩
  rintro ⟨a, hx, hs⟩ e
  simp only [hx, hs, mul_left_comm _ (t (black e)), ← Finset.mul_sum,
    mul_neg, add_neg_cancel]

/-- Rank-nullity after restriction to one black vector. -/
theorem OneDRigid.edge_count [Fintype B] [Fintype W] [Fintype E]
    {black : E → B} {white : E → W} (h : OneDRigid d black white) (b₀ : B) :
    d * Fintype.card B + Fintype.card W ≤ Fintype.card E + d := by
  obtain ⟨p, hp⟩ := h.exists_placement
  let f : solutionSpace d black white p →ₗ[ℝ] (Fin d → ℝ) := {
    toFun := fun m => m.val.1 b₀
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl }
  have hi : Function.Injective f := by
    intro x y he
    obtain ⟨u, hu⟩ := hp x.val x.property
    obtain ⟨v, hv⟩ := hp y.val y.property
    change x.val.1 b₀ = y.val.1 b₀ at he
    rw [hu, hv] at he
    have e : u = v := he
    exact Subtype.ext (hu.trans ((congrArg (trivialMotion p) e).trans hv.symm))
  exact edge_count_of_injective_restriction d d black white p f hi (by simp)

end Cubical.Bipartite

end

end Papers.arxiv_2612_40165
