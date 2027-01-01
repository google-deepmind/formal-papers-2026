/-
Copyright 2026 Caius Folkerts.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Caius Folkerts, The Heine–Shephard problem.
   Zenodo v2, 25 December 2026. https://doi.org/10.5281/zenodo.25635213
   CC BY 4.0, without warranties. https://creativecommons.org/licenses/by/4.0/
   Adapted from the author's Lean project at caiusdfolkerts/research,
   4b455f80df437627864bbf3b44ccd44e03a92de8. See README.md for changes and credit.
-/

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Papers.HeineShephard.Reduction.ShiftFrame
public import Papers.HeineShephard.VolumePolynomial.ExtraVariables

namespace Papers.HeineShephard

/-!
# Stabilization by powers of a squarefree variable

For a polynomial `F` of positive degree and of degree at most one in `t_i`,
multiplying by `t_i^k` preserves and reflects realizability. The reverse
implication is proved for arbitrary compact convex realizations, including
degenerate ones.
-/

@[expose] public section Stabilization
noncomputable section
open Module MeasureTheory Set VolumePolynomials
open scoped BigOperators Pointwise

namespace Arithmetic

variable {n d k : ℕ}

namespace Cross

/-- Projection retaining the common real coordinate and the first block. -/
def left : (ℝ × Space d × Space k) →L[ℝ] (ℝ × Space d) where
  toFun p := (p.1, p.2.1)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  cont := by fun_prop

/-- Projection retaining the common real coordinate and the second block. -/
def right : (ℝ × Space d × Space k) →L[ℝ] (ℝ × Space k) where
  toFun p := (p.1, p.2.2)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  cont := by fun_prop

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (T : E ≃L[ℝ] (ℝ × Space d × Space k))

theorem first_image (L : ConvexBody E) (hL : ∀ x ∈ L, (T x).2.2 = 0) :
    mapBody T.toContinuousLinearMap L =
      mapBody (firstPlane (Space k)) (mapBody (left.comp T.toContinuousLinearMap) L) := by
  apply ConvexBody.ext
  rw [coe_mapBody, coe_mapBody, coe_mapBody, image_image]
  apply Set.EqOn.image_eq
  intro x hx
  exact Prod.ext rfl (Prod.ext rfl (hL x hx))

theorem second_image (K : ConvexBody E) (hK : ∀ x ∈ K, (T x).2.1 = 0) :
    mapBody T.toContinuousLinearMap K =
      mapBody (secondPlane (Space d)) (mapBody (right.comp T.toContinuousLinearMap) K) := by
  apply ConvexBody.ext
  rw [coe_mapBody, coe_mapBody, coe_mapBody, image_image]
  apply Set.EqOn.image_eq
  intro x hx
  exact Prod.ext rfl (Prod.ext (hK x hx) rfl)

theorem collapse_in_frame (L K : ConvexBody E)
    (hL : ∀ x ∈ L, (T x).2.2 = 0) (hK : ∀ x ∈ K, (T x).2.1 = 0)
    {z : ℝ} (hz : 0 < z) :
    volume.real (T '' (↑(L + z • K) : Set E)) =
      z ^ k * volume.real
        ((mapBody (stretchOf (mapBody (right.comp T.toContinuousLinearMap) K))
          (mapBody (left.comp T.toContinuousLinearMap) L)
          + z • collapse (mapBody (right.comp T.toContinuousLinearMap) K) :
          ConvexBody (ℝ × Space d)) : Set (ℝ × Space d)) := by
  change volume.real (mapBody T.toContinuousLinearMap (L + z • K) :
    Set (ℝ × Space d × Space k)) = _
  rw [mapBody_add, mapBody_smul, first_image T L hL, second_image T K hK, ← mapBody_smul]
  exact collapse_formula _ _ hz

end Cross

/-- Reverse direction of the squarefree case of Lemma 4.3. -/
theorem stabilize_reverse {c : Coefficients n (d + 1)} {i : Fin n}
    (hi : SquarefreeAt i c) (hc : shifted i k c ∈ VolumeLocus n (d + 1 + k)) :
    c ∈ VolumeLocus n (d+1) := by
  obtain ⟨K₀, h₀⟩ := hc
  choose p hp using fun j => (K₀ j).nonempty
  let K := fun j => translateBody (-p j) (K₀ j)
  have hK : Realizes K (shifted i k c) := h₀.translate (fun j => -p j)
  have h0 : ∀ j, (0 : Space (d+1+k)) ∈ K j := fun j => zero_mem_translateBody_neg (hp j)
  by_cases hfull : 0 < bodyVolume (∑ j, K j)
  · obtain ⟨T, hT, hU⟩ := shifted_frame hi hK h0 hfull
    let B := mapBody (Cross.right.comp T.toContinuousLinearMap) (K i)
    let L := fun j => mapBody (Cross.left.comp T.toContinuousLinearMap) (rest K i j)
    let G := fun j => mapBody (Cross.stretchOf (d := d) B) (L j)
    let J : ℝ := LinearFrame.volumeFactor T
    have hJ : 0 < J := by exact_mod_cast LinearFrame.volumeFactor_pos T
    apply locus_of_product (by omega) (by simp [Space, add_comm])
      (fun j => G j + if j = i then Cross.collapse B else 0) hJ
    intro t ht
    have h := hK t (fun j => (ht j).le)
    rw [evaluate_shifted, volumeFunction, bodyVolume,
      LinearFrame.realVolume_eq_factor_mul_image T] at h
    change t i ^ k * evaluate c t = J * volume.real (T '' (mix K t : Set (Space (d+1+k)))) at h
    rw [mix_rest K i, Cross.collapse_in_frame T _ _ (hT t) hU (ht i), mul_left_comm J] at h
    dsimp only [G, L]
    rw [mix_add_single, mix_map, mix_map]
    exact mul_left_cancel₀ (pow_pos (ht i) k).ne' h
  · have hs := hK.sum_coefficients.trans (le_antisymm (le_of_not_gt hfull) (bodyVolume_nonneg _))
    have hz := hK.eq_zero_of_sum_eq_zero hs
    have hc0 : c = 0 := by
      funext α
      rw [← shifted_shift i k c α, hz]
      rfl
    rw [hc0]
    exact zero_mem_volumeLocus (by omega)

/-- The squarefree case of Lemma 4.3. This is equality of
realizability for the complete monomial arrays in every positive degree. -/
theorem stabilization {c : Coefficients n d} (hd : 0 < d)
    (i : Fin n) (hi : SquarefreeAt i c) (k : ℕ) :
    c ∈ VolumeLocus n d ↔ shifted i k c ∈ VolumeLocus n (d+k) := by
  refine ⟨stabilize_forward hd i (evaluate_shifted i k c), ?_⟩
  cases d with
  | zero => omega
  | succ m => exact stabilize_reverse hi

end Arithmetic

end
end Stabilization

/-! Adding point bodies as an explicit finite sum at each coefficient.
The formula works over arbitrary additive coefficient monoids, allowing
the same shift and padding for the rational and real statements. -/

@[expose] public section Padding
noncomputable section
open VolumePolynomials

namespace Arithmetic

variable {n d : ℕ}

/-- Extend a coefficient array by k unused variables, with all new monomials assigned zero. -/
def pad {R : Type*} [AddCommMonoid R] (k : ℕ) (c : MultiIndex n d → R)
    (β : MultiIndex (n + k) d) : R :=
  ∑ α : MultiIndex n d,
    if Finsupp.mapDomain (Fin.castAdd k) (exponent α) = exponent β then c α else 0

theorem pad_real (k : ℕ) (c : Coefficients n d) :
    pad k c = extraVariables k c := by
  funext β
  rw [← extraVariableCoordinate_eval]
  simp only [pad, extraVariableCoordinate, MvPolynomial.eval_sum]
  apply Finset.sum_congr rfl
  intro α _
  split <;> simp

theorem pad_iff (k : ℕ) (c : Coefficients n d) :
    pad k c ∈ VolumeLocus (n+k) d ↔ c ∈ VolumeLocus n d := by
  rw [pad_real, extraVariables_mem_iff]

theorem section_iff (m k : ℕ) {c : Coefficients n d} (hd : 0 < d)
    (i : Fin n) (hi : SquarefreeAt i c) :
    pad m (shifted i k c) ∈ VolumeLocus (n+m) (d+k) ↔ c ∈ VolumeLocus n d := by
  rw [pad_iff]
  exact (stabilization hd i hi k).symm

end Arithmetic

end
end Padding

/-! Comparison of the full ordinary coefficient array with the
four-variable shear cubic, and its stabilized section in all larger
dimensions and numbers of variables. -/

@[expose] public section ShearFormula
noncomputable section
open VolumePolynomials

namespace Arithmetic.Shear

/-- Literal formula for H in variable order b, c, s, i. -/
def formula (A V b c s i : ℝ) : ℝ :=
  (b+c)*s*i + A*((b^2+c^2)*(s+i)+b*c*(b+c)+2*b*c*i) + 2*V*b*c*s

theorem evaluate_H (A V : ℝ) (t : Fin 4 → ℝ) :
    evaluate (H A V) t = formula A V (t 0) (t 1) (t 2) (t 3) := by
  rw [H,evaluate_cubic,sum_three_functions]
  simp [Fin.sum_univ_four, Fin.prod_univ_three, coordinates, diagram, Diagram.table, formula]
  ring

/-- The four-variable cubic family shifted in degree and padded by m variables. -/
def lifted (m k : ℕ) (A V : ℝ) : Coefficients (4+m) (3+k) :=
  pad m (shifted 3 k (H A V))

theorem evaluate_lifted (m k : ℕ) (A V : ℝ) (t : Fin (4 + m) → ℝ) :
    evaluate (lifted m k A V) t =
      t (Fin.castAdd m (3 : Fin 4)) ^ k *
      formula A V (t (Fin.castAdd m (0:Fin 4))) (t (Fin.castAdd m (1:Fin 4)))
        (t (Fin.castAdd m (2:Fin 4))) (t (Fin.castAdd m (3:Fin 4))) := by
  rw [lifted, pad_real, evaluate_extraVariables, evaluate_shifted, evaluate_H]

theorem lifted_iff (m k : ℕ) {A V : ℝ} (hA : 1 / 2 < A) :
    lifted m k A V ∈ VolumeLocus (4+m) (3+k) ↔
      ∃ K : K2, ht K = 1 ∧ area K = A ∧ mixed K = V :=
  (Arithmetic.section_iff m k (by norm_num) 3 (H_squarefree _ _)).trans (section_iff hA)

end Arithmetic.Shear

end
end ShearFormula

/-!
# The finite path functional

A path of length n contains n nonnegative increments of total mass one.
Only the vertices 0 through n are used. They represent the cumulative
weights of a distribution on n consecutive integers.
-/

@[expose] public section Path
noncomputable section

open Finset

namespace Arithmetic.Shear

/-- Real sequence of vertex positions on a discrete path. -/
abbrev Vertices := ℕ → ℝ

/-- Increment from vertex j to vertex j+1. -/
def step (u : Vertices) (j : ℕ) : ℝ := u (j+1) - u j

/-- Nondecreasing n-step path from zero to one. -/
structure Path (n : ℕ) (u : Vertices) : Prop where
  start : u 0 = 0
  finish : u n = 1
  inc : ∀ j < n, 0 ≤ step u j

/-- The variation vanishes at both endpoints. -/
def EndsZero (n : ℕ) (v : Vertices) : Prop := v 0 = 0 ∧ v n = 0

/-- Sum of the vertex terms u(1−u) along the path. -/
def massArea (n : ℕ) (u : Vertices) : ℝ := ∑ j ∈ range n, u j * (1-u j)

/-- Sum of squares of the n successive increments. -/
def kinetic (n : ℕ) (u : Vertices) : ℝ := ∑ j ∈ range n, (step u j)^2

/-- Half the kinetic energy plus the weighted vertex sum. -/
def score (n : ℕ) (l : ℝ) (u : Vertices) : ℝ := kinetic n u / 2 + l * massArea n u

/-- Sum of squared vertex values before the last endpoint. -/
def normSq (n : ℕ) (v : Vertices) : ℝ := ∑ j ∈ range n, (v j)^2

/-- Quadratic variation combining half the kinetic energy and the negative mass term. -/
def quad (n : ℕ) (l : ℝ) (v : Vertices) : ℝ := kinetic n v / 2 - l * normSq n v

/-- First variation of the vertex sum in direction v. -/
def areaVariation (n : ℕ) (u v : Vertices) : ℝ :=
  ∑ j ∈ range n, (1-2*u j) * v j

/-- Directional derivative expression for the discrete path score. -/
def firstVariation (n : ℕ) (l : ℝ) (u v : Vertices) : ℝ :=
  (∑ j ∈ range n, step u j * step v j) + l * areaVariation n u v

/-- Path displaced by t times the variation v at every vertex. -/
def vary (u v : Vertices) (t : ℝ) : Vertices := fun j => u j + t * v j

theorem step_vary (u v : Vertices) (t : ℝ) (j : ℕ) :
    step (vary u v t) j = step u j + t * step v j := by
  unfold step vary
  ring

theorem step_neg (v : Vertices) (j : ℕ) : step (-v) j = -step v j := by
  simp [step]
  ring

theorem normSq_nonneg (n : ℕ) (v : Vertices) : 0 ≤ normSq n v :=
  sum_nonneg fun _ _ => sq_nonneg _

@[simp] theorem normSq_neg (n : ℕ) (v : Vertices) : normSq n (-v) = normSq n v := by
  simp [normSq]

@[simp] theorem kinetic_neg (n : ℕ) (v : Vertices) : kinetic n (-v) = kinetic n v := by
  simp [kinetic, step_neg]

@[simp] theorem quad_neg (n : ℕ) (l : ℝ) (v : Vertices) : quad n l (-v) = quad n l v := by
  simp [quad]

@[simp] theorem areaVariation_neg (n : ℕ) (u v : Vertices) :
    areaVariation n u (-v) = -areaVariation n u v := by
  simp [areaVariation]

@[simp] theorem firstVariation_neg (n : ℕ) (l : ℝ) (u v : Vertices) :
    firstVariation n l u (-v) = -firstVariation n l u v := by
  simp [firstVariation,step_neg]
  ring

theorem massArea_vary (n : ℕ) (u v : Vertices) (t : ℝ) :
    massArea n (vary u v t) =
      massArea n u + t * areaVariation n u v - t^2 * normSq n v := by
  simp only [massArea,areaVariation,normSq,vary,mul_sum,← sum_add_distrib,← sum_sub_distrib]
  apply sum_congr rfl
  intro j _
  ring

theorem kinetic_vary (n : ℕ) (u v : Vertices) (t : ℝ) :
    kinetic n (vary u v t) = kinetic n u +
      2*t * (∑ j ∈ range n, step u j * step v j) + t^2 * kinetic n v := by
  simp only [kinetic,step_vary,mul_sum,← sum_add_distrib]
  apply sum_congr rfl
  intro j _
  ring

theorem score_vary (n : ℕ) (l : ℝ) (u v : Vertices) (t : ℝ) :
    score n l (vary u v t) =
      score n l u + t * firstVariation n l u v + t^2 * quad n l v := by
  rw [score, kinetic_vary, massArea_vary, score, firstVariation, quad]
  ring

variable {n : ℕ} {u v : Vertices}

theorem Path.pos (hu : Path n u) : 0 < n := by
  by_contra! h
  have h' := hu.finish
  rw [Nat.eq_zero_of_le_zero h, hu.start] at h'
  exact zero_ne_one h'

theorem Path.monotone (hu : Path n u) {i j : ℕ} (hij : i ≤ j) (hj : j ≤ n) :
    u i ≤ u j := by
  induction j, hij using Nat.le_induction with
  | base => exact le_rfl
  | succ j hj' ih => exact (ih (by omega)).trans (sub_nonneg.mp (hu.inc j hj))

theorem Path.bounds (hu : Path n u) {j : ℕ} (hj : j ≤ n) : 0 ≤ u j ∧ u j ≤ 1 :=
  ⟨hu.start ▸ hu.monotone (Nat.zero_le j) hj, hu.finish ▸ hu.monotone hj le_rfl⟩

theorem Path.sum_steps (hu : Path n u) : ∑ j ∈ range n, step u j = 1 := by
  rw [show (∑ j ∈ range n, step u j) = u n - u 0 from sum_range_sub u n,
    hu.start,hu.finish,sub_zero]

theorem Path.vary (hu : Path n u) (hv : EndsZero n v) {t : ℝ}
    (h : ∀ j < n, 0 ≤ step u j + t * step v j) : Path n (vary u v t) := by
  refine ⟨by simp [Shear.vary,hu.start,hv.1], by simp [Shear.vary,hu.finish,hv.2], ?_⟩
  intro j hj
  rw [step_vary]
  exact h j hj

theorem EndsZero.neg (hv : EndsZero n v) : EndsZero n (-v) := by
  simp [EndsZero,hv.1,hv.2]

theorem sum_steps_parts (n : ℕ) (u v : Vertices) :
    (∑ j ∈ range (n+1), step u j * step v j) =
      step u n * v (n+1) - step u 0 * v 0 +
        ∑ j ∈ range n, (step u j-step u (j+1)) * v (j+1) := by
  have h (j : ℕ) : step v j = v (j+1)-v j := rfl
  simp only [h, mul_sub, sum_sub_distrib, sub_mul]
  rw [sum_range_succ, sum_range_succ']
  ring

end Arithmetic.Shear

end
end Path

/-! First variation, the boundary formula, and a discrete
sum-of-squares inequality. -/

@[expose] public section Stationary
noncomputable section

open Finset
namespace Arithmetic.Shear

/-- Interior difference equation for a stationary path. -/
def Stationary (n : ℕ) (l : ℝ) (u : Vertices) : Prop :=
  ∀ j, j+1 < n → step u j - step u (j+1) = l * (2*u (j+1)-1)

/-- Dirichlet mode positive on the interior and solving the stated difference equation. -/
def Mode (n : ℕ) (l : ℝ) (s : Vertices) : Prop :=
  EndsZero n s ∧ (∀ j, 0 < j → j < n → 0 < s j) ∧
    (∀ j, j+1 < n → step s j - step s (j+1) = 2*l*s (j+1))

variable {n : ℕ} {l : ℝ} {u s v : Vertices}

theorem Stationary.first (hu : Stationary n l u) (hv : EndsZero n v) :
    firstVariation n l u v = 0 := by
  cases n with
  | zero => simp [firstVariation, areaVariation]
  | succ n =>
    rw [firstVariation, sum_steps_parts, hv.1,hv.2,areaVariation,sum_range_succ'
      (f := fun j => (1-2*u j)*v j)]
    simp only [mul_zero,sub_zero,zero_add,hv.1,add_zero,mul_sum,← sum_add_distrib]
    apply sum_eq_zero
    intro j hj
    rw [hu j (by simpa using mem_range.mp hj)]
    ring

theorem Stationary.value (hu : Stationary (n + 1) l u) (hp : Path (n + 1) u) :
    score (n+1) l u = ((n : ℝ) * l + step u 0 + step u n) / 4 := by
  let v : Vertices := fun j => u j - 1/2
  have h := sum_steps_parts n u v
  have he (i : ℕ) : step v i = step u i := by unfold step v; ring
  simp only [he,v,hp.start,hp.finish] at h
  have hi : (∑ j ∈ range n, (step u j - step u (j+1)) * (u (j+1)-1/2)) =
      (n:ℝ) * l / 2 - 2*l * massArea (n+1) u := by
    rw [massArea,sum_range_succ',hp.start]
    have ht : (n:ℝ) * l / 2 = ∑ _j ∈ range n, l/2 := by
      rw [sum_const,card_range,nsmul_eq_mul]; ring
    rw [ht,zero_mul,add_zero,mul_sum,← sum_sub_distrib]
    apply sum_congr rfl
    intro j hj
    rw [hu j (by simpa using mem_range.mp hj)]
    ring
  rw [hi] at h
  rw [score, kinetic]
  simp only [sq]
  linarith

theorem Mode.pairing (hs : Mode n l s) (hv : EndsZero n v) :
    (∑ j ∈ range n, step s j * step v j) = 2*l * (∑ j ∈ range n, s j * v j) := by
  cases n with
  | zero => simp
  | succ n =>
    rw [sum_steps_parts, hv.1,hv.2,sum_range_succ' (f := fun j => s j * v j)]
    simp only [mul_zero,sub_zero,zero_add,hv.1,add_zero,mul_sum]
    apply sum_congr rfl
    intro j hj
    rw [hs.2.2 j (by simpa using mem_range.mp hj)]
    ring

theorem Mode.quad_eq (hs : Mode n l s) (w : ℝ) :
    quad n w s = (l-w) * normSq n s := by
  have h := hs.pairing hs.1
  rw [quad,kinetic,normSq]
  simp only [sq]
  linarith

theorem picone_step {x y a b : ℝ}
    (hx : 0 < x ∨ (x = 0 ∧ a = 0)) (hy : 0 < y ∨ (y = 0 ∧ b = 0)) :
    (y-x)*(b^2/y - a^2/x) ≤ (b-a)^2 := by
  rcases hx with hx|⟨rfl,rfl⟩ <;> rcases hy with hy|⟨rfl,rfl⟩
  · field_simp
    nlinarith [sq_nonneg (a*y-b*x)]
  · field_simp
    ring_nf; exact le_rfl
  · field_simp
    ring_nf; exact le_rfl
  · simp

theorem Mode.picone (hs : Mode n l s) (hv : EndsZero n v) :
    2*l * normSq n v ≤ kinetic n v := by
  have hx (j : ℕ) (hj : j ≤ n) : 0 < s j ∨ (s j = 0 ∧ v j = 0) := by
    by_cases h : j = 0
    · subst j
      exact Or.inr ⟨hs.1.1,hv.1⟩
    by_cases h' : j = n
    · subst j
      exact Or.inr ⟨hs.1.2,hv.2⟩
    exact Or.inl (hs.2.1 j (by omega) (by omega))
  let w : Vertices := fun j => v j ^ 2 / s j
  have hw : EndsZero n w := by simp [EndsZero,w,hv.1,hv.2]
  have he : normSq n v = ∑ j ∈ range n, s j * w j := by
    apply sum_congr rfl
    intro j hj
    rcases hx j (mem_range.mp hj).le with h|h
    · unfold w
      field_simp
    · rw [h.1, h.2]
      simp
  rw [he, ← hs.pairing hw]
  apply sum_le_sum
  intro j hj
  exact picone_step (hx j (mem_range.mp hj).le) (hx (j+1) (mem_range.mp hj))

theorem Mode.psd (hs : Mode n l s) (hv : EndsZero n v) {w : ℝ} (hw : w ≤ l) :
    0 ≤ quad n w v := by
  rw [quad]
  linarith [hs.picone hv,mul_le_mul_of_nonneg_right hw (normSq_nonneg n v)]

theorem Stationary.minimum (hu : Stationary n l u) (hp : Path n u)
    {r : ℝ} (hs : Mode n r s) (hl : l ≤ r) (hv : Path n v) :
    score n l u ≤ score n l v := by
  let w : Vertices := fun j => v j - u j
  have hw : EndsZero n w := by simp [EndsZero,w,hp.start,hp.finish,hv.start,hv.finish]
  have he : vary u w 1 = v := by
    funext j
    simp [vary,w]
  rw [← he,score_vary,hu.first hw,mul_zero,add_zero,one_pow,one_mul]
  exact le_add_of_nonneg_right (hs.psd hw hl)

end Arithmetic.Shear

end
end Stationary

/-! Shortening paths at zero increments and adjoining zero increments. -/

@[expose] public section PathLength
noncomputable section
open Finset

namespace Arithmetic.Shear

/-- Path with the kth vertex removed and the remaining indices shifted down. -/
def skipAt (u : Vertices) (k : ℕ) : Vertices :=
  fun i => if i < k then u i else u (i+1)

theorem sum_skip (f : Vertices) {n k : ℕ} (hk : k ≤ n) :
    (∑ i ∈ range (n+1), f i) = (∑ i ∈ range n, skipAt f k i) + f k := by
  induction n with
  | zero =>
    have hk' : k = 0 := by omega
    simp [hk']
  | succ n ih =>
    rw [sum_range_succ]
    by_cases h : k = n+1
    · subst k
      congr 1
      apply sum_congr rfl
      intro i hi
      rw [skipAt,ite_eq_left (mem_range.mp hi)]
    rw [ih (by omega),sum_range_succ (f := skipAt f k)]
    simp only [skipAt, ite_eq_right (show ¬ n < k by omega)]
    ring

theorem step_skip {u : Vertices} {k : ℕ} (h : step u k = 0) (i : ℕ) :
    step (skipAt u k) i = skipAt (step u) k i := by
  have he : u (k+1) = u k := sub_eq_zero.mp h
  by_cases hi : i < k
  · rcases lt_or_eq_of_le (show i+1 ≤ k from hi) with h'|h'
    · simp [skipAt, step, hi, h']
    · change i + 1 = k at h'
      simp [skipAt, step, hi, h', he]
  · simp [skipAt, step, hi, show ¬ i+1 < k by omega]

variable {u : Vertices} {n k : ℕ}

theorem Path.skip (hu : Path (n + 1) u) (hk : k ≤ n) (h : step u k = 0) :
    Path n (skipAt u k) := by
  constructor
  · rw [skipAt]
    split
    · exact hu.start
    · rename_i h'
      have hk₀ : k = 0 := by omega
      subst k
      exact (sub_eq_zero.mp h).trans hu.start
  · rw [skipAt,ite_eq_right (not_lt.mpr hk)]
    exact hu.finish
  · intro i hi
    rw [step_skip h,skipAt]
    split
    · exact hu.inc _ (by omega)
    · exact hu.inc _ (by omega)

theorem score_sum (n : ℕ) (l : ℝ) (u : Vertices) :
    score n l u = ∑ j ∈ range n, ((step u j)^2/2 + l*(u j*(1-u j))) := by
  rw [score,kinetic,massArea,sum_add_distrib,mul_sum]
  simp only [div_eq_mul_inv,sum_mul]

theorem Path.shorten (hu : Path (n + 1) u) (hk : k ≤ n) (h : step u k = 0)
    {l : ℝ} (hl : 0 ≤ l) :
    score n l (skipAt u k) ≤ score (n+1) l u := by
  let f (j : ℕ) := (step u j)^2/2 + l*(u j*(1-u j))
  rw [score_sum, score_sum, sum_skip f hk]
  apply le_trans _ (le_add_of_nonneg_right (show 0 ≤ f k from add_nonneg
    (by positivity) (mul_nonneg hl (mul_nonneg (hu.bounds (by omega)).1
      (sub_nonneg.mpr (hu.bounds (by omega)).2)))))
  apply le_of_eq
  apply sum_congr rfl
  intro i _
  rw [step_skip h]
  simp only [skipAt,f]
  split <;> rfl

theorem Path.extend_one (hu : Path n u) (l : ℝ) :
    ∃ v : Vertices, Path (n+1) v ∧ score (n+1) l v = score n l u := by
  let v : Vertices := fun j => if j ≤ n then u j else 1
  have he (j : ℕ) (hj : j ≤ n) : v j = u j := ite_eq_left hj
  have hstep (j : ℕ) (hj : j < n) : step v j = step u j := by
    rw [step, he _ hj, he _ hj.le, step]
  have hz : step v n = 0 := by simp [step,v,hu.finish]
  refine ⟨v, ⟨(he _ (Nat.zero_le n)).trans hu.start, by simp [v], ?_⟩, ?_⟩
  · intro j hj
    rcases lt_or_eq_of_le (Nat.le_of_lt_succ hj) with h|h
    · rw [hstep _ h]
      exact hu.inc _ h
    · rw [h,hz]
  · rw [score_sum,score_sum,sum_range_succ,hz,he _ le_rfl,hu.finish]
    norm_num
    apply sum_congr rfl
    intro j hj
    rw [hstep _ (mem_range.mp hj), he _ (mem_range.mp hj).le]

theorem Path.extend (hu : Path n u) {m : ℕ} (hle : n ≤ m) (l : ℝ) :
    ∃ v : Vertices, Path m v ∧ score m l v = score n l u := by
  induction m, hle using Nat.le_induction with
  | base => exact ⟨u,hu,rfl⟩
  | succ m _ ih =>
    obtain ⟨w,hw,he⟩ := ih
    obtain ⟨v,hv,he'⟩ := hw.extend_one l
    exact ⟨v,hv,he'.trans he⟩

end Arithmetic.Shear

end
end PathLength

/-! Following a direction of nonpositive second variation until a
weight vanishes. This finite construction replaces a compactness
argument over probability laws on all of the integers. -/

@[expose] public section BoundaryStep
noncomputable section

open Finset
namespace Arithmetic.Shear

variable {n : ℕ} {u v s : Vertices} {r l : ℝ}

theorem hit_boundary (hu : Path n u) (hp : ∀ j < n, 0 < step u j)
    (hv : EndsZero n v) (hd : ∃ j < n, step v j < 0) :
    ∃ t : ℝ, 0 < t ∧ Path n (vary u v t) ∧ ∃ j < n, step (vary u v t) j = 0 := by
  let D := (range n).filter fun j => step v j < 0
  let f (j : ℕ) := step u j / (-step v j)
  have hD : D.Nonempty := by
    obtain ⟨j,hj,hj'⟩ := hd
    exact ⟨j,mem_filter.mpr ⟨mem_range.mpr hj,hj'⟩⟩
  obtain ⟨k,hk,hm⟩ := exists_min_image D f hD
  obtain ⟨h₁,h₂⟩ := mem_filter.mp hk
  have hkn := mem_range.mp h₁
  have ht : 0 < f k := div_pos (hp _ hkn) (neg_pos.mpr h₂)
  refine ⟨f k,ht,hu.vary hv ?_,k,hkn,?_⟩
  · intro j hj
    rcases lt_or_ge (step v j) 0 with h|h
    · have h' := (le_div_iff₀ (neg_pos.mpr h)).mp
        (hm j (mem_filter.mpr ⟨mem_range.mpr hj,h⟩))
      linarith
    · exact add_nonneg (hp _ hj).le (mul_nonneg ht.le h)
  · rw [step_vary]
    have h' : f k * (-step v k) = step u k :=
      div_mul_cancel₀ _ (neg_pos.mpr h₂).ne'
    linarith

theorem Mode.falls (hs : Mode n r s) (hn : 2 ≤ n) :
    ∃ j < n, step s j < 0 := by
  refine ⟨n-1,by omega,?_⟩
  rw [step,Nat.sub_add_cancel (by omega : 1 ≤ n), hs.1.2]
  exact sub_neg.mpr (hs.2.1 _ (by omega) (by omega))

theorem Mode.rises (hs : Mode n r s) (hn : 2 ≤ n) :
    ∃ j < n, step (-s) j < 0 := by
  refine ⟨0,by omega,?_⟩
  rw [step_neg,step,hs.1.1,sub_zero]
  exact neg_neg_of_pos (hs.2.1 _ (by omega) (by omega))

theorem Mode.norm_pos (hs : Mode n r s) (hn : 2 ≤ n) : 0 < normSq n s := by
  apply sum_pos' (fun i _ => sq_nonneg _)
  exact ⟨1,mem_range.mpr (by omega),sq_pos_of_pos (hs.2.1 1 (by omega) (by omega))⟩

theorem shorten_by_mode (hu : Path (n + 1) u) (hn : 2 ≤ n + 1)
    (hs : Mode (n + 1) r s) (hr : r ≤ l) (hl : 0 ≤ l) :
    ∃ x, Path n x ∧ score n l x ≤ score (n+1) l u := by
  have short {w : Vertices} (hw : Path (n+1) w) (hc : score (n+1) l w ≤ score (n+1) l u)
      (hz : ∃ k < n+1, step w k = 0) :
      ∃ x, Path n x ∧ score n l x ≤ score (n+1) l u := by
    obtain ⟨k,hk,h₀⟩ := hz
    exact ⟨_,hw.skip (Nat.le_of_lt_succ hk) h₀,(hw.shorten (Nat.le_of_lt_succ hk) h₀ hl).trans hc⟩
  by_cases hp : ∀ j < n+1, 0 < step u j
  · have hq : quad (n+1) l s ≤ 0 := by
      rw [hs.quad_eq]
      exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hr) (normSq_nonneg _ _)
    have hdir : ∃ v, EndsZero (n+1) v ∧ (∃ j < n+1, step v j < 0) ∧
        quad (n+1) l v ≤ 0 ∧ firstVariation (n+1) l u v ≤ 0 := by
      rcases le_total (firstVariation (n+1) l u s) 0 with h|h
      · exact ⟨s,hs.1,hs.falls hn,hq,h⟩
      · exact ⟨-s,hs.1.neg,hs.rises hn,by simpa using hq,by simpa using h⟩
    obtain ⟨v,hv,hd,hQ,hF⟩ := hdir
    obtain ⟨t,ht,hp',hz⟩ := hit_boundary hu hp hv hd
    refine short hp' ?_ hz
    rw [score_vary]
    linarith [mul_nonpos_of_nonneg_of_nonpos ht.le hF,
      mul_nonpos_of_nonneg_of_nonpos (sq_nonneg t) hQ]
  · push Not at hp
    obtain ⟨j,hj,hj'⟩ := hp
    exact short hu le_rfl ⟨j,hj,le_antisymm hj' (hu.inc _ hj)⟩

/-- At a zero mode, moving in at least one of its two directions
changes the area while retaining the same price. -/
theorem area_not_unique (hu : Path n u) (hn : 2 ≤ n) (hp : ∀ j < n, 0 < step u j)
    (hs : Mode n l s) (hst : Stationary n l u) :
    ∃ x, Path n x ∧ score n l x = score n l u ∧ massArea n x ≠ massArea n u := by
  obtain ⟨t,ht,ht',-⟩ := hit_boundary hu hp hs.1 (hs.falls hn)
  obtain ⟨w,hw,hw',-⟩ := hit_boundary hu hp hs.1.neg (hs.rises hn)
  have hq : quad n l s = 0 := by rw [hs.quad_eq,sub_self,zero_mul]
  have hq' : quad n l (-s) = 0 := by rw [quad_neg,hq]
  by_cases h : massArea n (vary u s t) = massArea n u
  · refine ⟨_,hw',by simp only [score_vary,hst.first hs.1.neg,hq',mul_zero,add_zero],?_⟩
    intro h'
    rw [massArea_vary] at h
    rw [massArea_vary,areaVariation_neg,normSq_neg] at h'
    have hp' : 0 < normSq n s := hs.norm_pos hn
    have h₁ : 0 < t*areaVariation n u s := by
      linarith [mul_pos (sq_pos_of_pos ht) hp']
    have h₂ : 0 < w*(-areaVariation n u s) := by
      linarith [mul_pos (sq_pos_of_pos hw) hp']
    linarith [pos_of_mul_pos_right h₁ ht.le, pos_of_mul_pos_right h₂ hw.le]
  · exact ⟨_,ht',by simp only [score_vary,hst.first hs.1,hq,mul_zero,add_zero],h⟩

end Arithmetic.Shear

end
end BoundaryStep

end Papers.HeineShephard
