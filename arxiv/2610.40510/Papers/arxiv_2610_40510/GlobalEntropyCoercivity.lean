module

/-
Formalization of:
  Zejia Chen, Chunyang Wang, Xinyuan Zhang,
  "Zero-freeness for Random Regular Graphs up to the Replica Symmetry Breaking Threshold"
  (arXiv:2610.40510v2, 2026), https://arxiv.org/abs/2610.40510.
Source sections: Appendix B (Lemma B.1 `lem:global-entropy-coercivity`).
-/

public import Papers.arxiv_2610_40510.HardColoringLift
import Papers.arxiv_2610_40510.StabilizerAverage
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Tactic

/-!
# Global Entropy Coercivity on Products of Symmetric Groups (Lemma B.1)

Proves Lemma B.1 (`global_entropy_coercivity`) of Chen--Wang--Zhang (arXiv:2610.40510v2) with no
external hypothesis. The truncation step is the one in the source. The source's hypercontractive
operator (Keevash--Lifshitz, Keller--Lifshitz--Marcus) and the representation theory of the
symmetric group are replaced by three elementary steps:
1. split `(√f - e^{δn/8})₊` by the spectrum of the transposition generator
   (`exists_lowEnergy_split`);
2. average over permutations fixing a set of `ρ N a` points in each factor; the low-energy part
   keeps an `e^{-δn/32}` fraction of its squared norm (`exists_famAvg_norm_sq_ge`, from
   `exists_stabAvg_norm_sq_ge` in `StabilizerAverage.lean`);
3. bound that average pointwise by the restriction norms of `√f` (`norm_famAvg_sq_le`).
-/

public section
namespace Papers.arxiv_2610_40510
open scoped BigOperators Finset RealInnerProductSpace

section LowEnergy
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- Vectors orthogonal to every eigenvector of `L` with eigenvalue above `l`. -/
private def lowEnergy (L : V →ₗ[ℝ] V) (l : ℝ) : Submodule ℝ V where
  carrier := {w | ∀ μ : ℝ, l < μ → ∀ u, L u = μ • u → ⟪u, w⟫ = 0}
  add_mem' := fun ha hb μ hμ u hu ↦ by rw [inner_add_right, ha μ hμ u hu, hb μ hμ u hu, add_zero]
  zero_mem' := fun _ _ _ _ ↦ inner_zero_right _
  smul_mem' := fun c _ ha μ hμ u hu ↦ by rw [real_inner_smul_right, ha μ hμ u hu, mul_zero]

private lemma mem_lowEnergy {L : V →ₗ[ℝ] V} {l : ℝ} {w : V} : w ∈ lowEnergy L l ↔
    ∀ μ : ℝ, l < μ → ∀ u, L u = μ • u → ⟪u, w⟫ = 0 := Iff.rfl

private lemma map_mem_lowEnergy {L : V →ₗ[ℝ] V} {l : ℝ} {S S' : V →ₗ[ℝ] V}
    (hadj : ∀ u w, ⟪u, S w⟫ = ⟪S' u, w⟫) (hcomm : ∀ u, L (S' u) = S' (L u)) {w : V}
    (hw : w ∈ lowEnergy L l) : S w ∈ lowEnergy L l := fun μ hμ u hu ↦ by
  rw [hadj]
  exact hw μ hμ (S' u) (by rw [hcomm, hu, map_smul])

variable [FiniteDimensional ℝ V]

private lemma inner_eq_sum_eigen {L : V →ₗ[ℝ] V} (hL : L.IsSymmetric) (v : V) :
    ⟪v, L v⟫ = ∑ i, hL.eigenvalues rfl i * ⟪hL.eigenvectorBasis rfl i, v⟫ ^ 2 := by
  rw [← (hL.eigenvectorBasis rfl).sum_inner_mul_inner v (L v)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← hL, hL.apply_eigenvectorBasis, real_inner_comm]
  simp only [RCLike.ofReal_real_eq_id, id_eq, real_inner_smul_left]
  ring

private lemma inner_le_of_mem_lowEnergy {L : V →ₗ[ℝ] V} (hL : L.IsSymmetric) {l : ℝ} {w : V}
    (hw : w ∈ lowEnergy L l) : ⟪w, L w⟫ ≤ l * ‖w‖ ^ 2 := by
  rw [inner_eq_sum_eigen hL, ← (hL.eigenvectorBasis rfl).sum_sq_norm_inner_right w, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  rw [Real.norm_eq_abs, sq_abs]
  by_cases h : hL.eigenvalues rfl i ≤ l
  · exact mul_le_mul_of_nonneg_right h (sq_nonneg _)
  · push Not at h
    rw [hw _ h _ (hL.apply_eigenvectorBasis rfl i)]; simp

private lemma exists_lowEnergy_split {L : V →ₗ[ℝ] V} (hL : L.IsSymmetric)
    (hpos : ∀ v, 0 ≤ ⟪v, L v⟫) (l : ℝ) (h : V) :
    ∃ w w', h = w + w' ∧ w ∈ lowEnergy L l ∧ (∀ u ∈ lowEnergy L l, ⟪u, w'⟫ = 0) ∧
      l * ‖w'‖ ^ 2 ≤ ⟪h, L h⟫ := by
  set e := hL.eigenvectorBasis rfl
  set ev := hL.eigenvalues rfl
  have hev : ∀ i, L (e i) = ev i • e i := fun i ↦ hL.apply_eigenvectorBasis rfl i
  have hev0 : ∀ i, 0 ≤ ev i := fun i ↦ by
    have := hpos (e i)
    rwa [hev, real_inner_smul_right, real_inner_self_eq_norm_sq, e.norm_eq_one, one_pow,
      mul_one] at this
  set I := Finset.univ.filter fun i ↦ ev i ≤ l
  have hsplit := (e.sum_repr h).symm
  simp only [e.repr_apply_apply] at hsplit
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i ↦ ev i ≤ l)] at hsplit
  refine ⟨_, _, hsplit, ?_, ?_, ?_⟩
  · intro μ hμ u hu
    rw [inner_sum]
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    have hi' := (Finset.mem_filter.mp hi).2
    have h1 := hL u (e i)
    rw [hu, hev, real_inner_smul_left, real_inner_smul_right] at h1
    have h2 : (μ - ev i) * ⟪u, e i⟫ = 0 := by linarith
    rw [real_inner_smul_right, (mul_eq_zero.mp h2).resolve_left (by linarith), mul_zero]
  · intro u hu
    rw [inner_sum]
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    have hi' := (Finset.mem_filter.mp hi).2
    push Not at hi'
    rw [real_inner_smul_right, real_inner_comm (e i) u, hu _ hi' _ (hev i), mul_zero]
  · have hnorm : ‖∑ i with ¬ ev i ≤ l, ⟪e i, h⟫ • e i‖ ^ 2 = ∑ i with ¬ ev i ≤ l, ⟪e i, h⟫ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, e.orthonormal.inner_sum]
      simp [sq]
    rw [hnorm, inner_eq_sum_eigen hL, Finset.mul_sum]
    refine (Finset.sum_le_sum fun i hi ↦ ?_).trans (Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.filter_subset _ _) fun i _ _ ↦ mul_nonneg (hev0 i) (sq_nonneg _))
    have hi' := (Finset.mem_filter.mp hi).2
    push Not at hi'
    exact mul_le_mul_of_nonneg_right hi'.le (sq_nonneg _)

end LowEnergy
section ProdPermAverages

variable {b : ℕ} {N : Fin b → ℕ}

/-- Right translation `(T g f) ω = f (ω * g)` on functions on `ProdPerm N`. -/
private noncomputable def rightTrans (N : Fin b → ℕ) :
    ProdPerm N →* (EuclideanSpace ℝ (ProdPerm N) →ₗ[ℝ] EuclideanSpace ℝ (ProdPerm N)) where
  toFun g :=
    { toFun := fun f ↦ WithLp.toLp 2 fun ω ↦ f (ω * g)
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  map_one' := by ext f ω; simp
  map_mul' g₁ g₂ := by
    ext f ω
    change f (ω * (g₁ * g₂)) = f (ω * g₁ * g₂)
    rw [mul_assoc]

private lemma rightTrans_apply (g : ProdPerm N) (f : EuclideanSpace ℝ (ProdPerm N))
    (ω : ProdPerm N) : rightTrans N g f ω = f (ω * g) := rfl

private lemma norm_rightTrans (g : ProdPerm N) (f : EuclideanSpace ℝ (ProdPerm N)) :
    ‖rightTrans N g f‖ = ‖f‖ := by
  simp only [EuclideanSpace.norm_eq, rightTrans_apply]
  congr 1
  exact Fintype.sum_equiv (Equiv.mulRight g) _ _ fun ω ↦ rfl

/-- The action of the `a`-th factor by right translation. -/
private noncomputable def factorTrans (N : Fin b → ℕ) (a : Fin b) :
    Equiv.Perm (Fin (N a)) →*
      (EuclideanSpace ℝ (ProdPerm N) →ₗ[ℝ] EuclideanSpace ℝ (ProdPerm N)) :=
  (rightTrans N).comp (MonoidHom.mulSingle (fun a ↦ Equiv.Perm (Fin (N a))) a)

private lemma factorTrans_apply (a : Fin b) (σ : Equiv.Perm (Fin (N a)))
    (f : EuclideanSpace ℝ (ProdPerm N)) :
    factorTrans N a σ f = rightTrans N (Pi.mulSingle a σ) f := rfl

private lemma mul_mulSingle_eq_update (ω : ProdPerm N) (a : Fin b)
    (σ : Equiv.Perm (Fin (N a))) : ω * Pi.mulSingle a σ = Function.update ω a (ω a * σ) := by
  funext c
  by_cases h : c = a
  · subst h; simp
  · simp [h]

private lemma norm_factorTrans (a : Fin b) (σ : Equiv.Perm (Fin (N a)))
    (f : EuclideanSpace ℝ (ProdPerm N)) : ‖factorTrans N a σ f‖ = ‖f‖ := norm_rightTrans _ f

/-- The generator of the transposition Dirichlet form. -/
private noncomputable def swapGen (N : Fin b → ℕ) :
    EuclideanSpace ℝ (ProdPerm N) →ₗ[ℝ] EuclideanSpace ℝ (ProdPerm N) :=
  ∑ a : Fin b, ((N a : ℝ) * ((N a : ℝ) - 1))⁻¹ • ∑ x : Fin (N a), ∑ y ∈ Finset.univ.erase x,
    (LinearMap.id - factorTrans N a (Equiv.swap x y))

private lemma swapGen_apply (f : EuclideanSpace ℝ (ProdPerm N)) :
    swapGen N f = ∑ a : Fin b, ((N a : ℝ) * ((N a : ℝ) - 1))⁻¹ • ∑ x : Fin (N a),
      ∑ y ∈ Finset.univ.erase x, (f - factorTrans N a (Equiv.swap x y) f) := by
  simp [swapGen, LinearMap.sum_apply]

private lemma coeff_nonneg (a : Fin b) : 0 ≤ ((N a : ℝ) * ((N a : ℝ) - 1))⁻¹ := by
  rcases Nat.eq_zero_or_pos (N a) with h | h
  · simp [h]
  · have : (1 : ℝ) ≤ N a := by exact_mod_cast h
    exact inv_nonneg.mpr (mul_nonneg (by linarith) (by linarith))

private lemma swapGen_isSymmetric : (swapGen N).IsSymmetric := fun f g ↦ by
  simp only [swapGen_apply, sum_inner, inner_sum, real_inner_smul_left, real_inner_smul_right,
    inner_sub_left, inner_sub_right]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  congr 1
  refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ ?_
  rw [inner_swap_left (factorTrans N a) (norm_factorTrans a)]

private lemma inner_swapGen (f : EuclideanSpace ℝ (ProdPerm N)) :
    ⟪f, swapGen N f⟫ = 1 / 2 * ∑ a : Fin b, ((N a : ℝ) * ((N a : ℝ) - 1))⁻¹ *
      swapEnergy (factorTrans N a) Finset.univ f := by
  simp only [swapGen_apply, inner_sum, real_inner_smul_right, swapEnergy]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [mul_left_comm]
  refine congrArg _ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  have h1 := norm_sub_sq_real (factorTrans N a (Equiv.swap x y) f) f
  rw [norm_factorTrans, real_inner_comm] at h1
  rw [inner_sub_right, real_inner_self_eq_norm_sq, h1]; ring

private lemma swapEnergy_nonneg {ι V : Type*} [DecidableEq ι] [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] (R : Equiv.Perm ι →* (V →ₗ[ℝ] V)) (S : Finset ι) (v : V) :
    0 ≤ swapEnergy R S v :=
  Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity

private lemma inner_swapGen_nonneg (f : EuclideanSpace ℝ (ProdPerm N)) :
    0 ≤ ⟪f, swapGen N f⟫ := by
  rw [inner_swapGen]
  exact mul_nonneg (by norm_num) (Finset.sum_nonneg fun a _ ↦
    mul_nonneg (coeff_nonneg a) (swapEnergy_nonneg _ _ _))

private lemma swapGen_comm (g : ProdPerm N) (f : EuclideanSpace ℝ (ProdPerm N)) :
    swapGen N (rightTrans N g f) = rightTrans N g (swapGen N f) := by
  simp only [swapGen_apply, map_sum, map_smul, map_sub]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  congr 1
  have hconj : ∀ x y : Fin (N a), factorTrans N a (Equiv.swap (g a x) (g a y)) (rightTrans N g f) =
      rightTrans N g (factorTrans N a (Equiv.swap x y) f) := fun x y ↦ by
    rw [factorTrans_apply, factorTrans_apply, ← mul_apply_eq_comp, ← mul_apply_eq_comp,
      ← map_mul, ← map_mul]
    congr 2
    funext c
    by_cases h : c = a
    · subst h
      simp only [Pi.mul_apply, Pi.mulSingle_eq_same]
      rw [Equiv.swap_apply_apply, inv_mul_cancel_right]
    · simp [h]
  symm
  refine Fintype.sum_equiv (g a) _ _ fun x ↦ ?_
  refine Finset.sum_bij' (fun y _ ↦ g a y) (fun y _ ↦ (g a).symm y) ?_ ?_ ?_ ?_ ?_
  · intro y hy; simpa using hy
  · intro y hy
    simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hy ⊢
    exact fun h ↦ hy (by rw [← h, Equiv.apply_symm_apply])
  · intro y _; simp
  · intro y _; simp
  · intro y _; rw [hconj]

/-- Average of right translations over the product of the groups of permutations supported on
the sets `B a`. -/
private noncomputable def famAvg (B : ∀ a : Fin b, Finset (Fin (N a)))
    (f : EuclideanSpace ℝ (ProdPerm N)) : EuclideanSpace ℝ (ProdPerm N) :=
  (#(Fintype.piFinset fun a ↦ permsOn (B a)) : ℝ)⁻¹ •
    ∑ g ∈ Fintype.piFinset fun a ↦ permsOn (B a), rightTrans N g f

private lemma famAvg_empty (f : EuclideanSpace ℝ (ProdPerm N)) :
    famAvg (fun a ↦ (∅ : Finset (Fin (N a)))) f = f := by
  have h : (Fintype.piFinset fun a : Fin b ↦ permsOn (∅ : Finset (Fin (N a)))) = {1} := by
    ext g; simp [permsOn_empty, funext_iff]
  simp [famAvg, h]

private lemma famAvg_update (B : ∀ a : Fin b, Finset (Fin (N a))) {a : Fin b} (ha : B a = ∅)
    (C : Finset (Fin (N a))) (f : EuclideanSpace ℝ (ProdPerm N)) :
    famAvg (Function.update B a C) f = stabAvg (factorTrans N a) C (famAvg B f) := by
  set P := Fintype.piFinset fun c ↦ permsOn (B c)
  have hsum : ∀ {M : Type} [AddCommMonoid M] (F : ProdPerm N → M),
      ∑ g ∈ Fintype.piFinset fun c ↦ permsOn (Function.update B a C c), F g =
        ∑ σ ∈ permsOn C, ∑ g ∈ P, F (Pi.mulSingle a σ * g) := fun F ↦ by
    rw [← Finset.sum_product']
    symm
    refine Finset.sum_bij' (fun p _ ↦ Pi.mulSingle a p.1 * p.2)
      (fun g _ ↦ (g a, Function.update g a 1)) ?_ ?_ ?_ ?_ ?_
    · rintro ⟨σ, g⟩ hp
      simp only [Finset.mem_product, P, Fintype.mem_piFinset] at hp ⊢
      intro c
      by_cases hc : c = a
      · subst hc
        have := hp.2 c
        rw [ha, permsOn_empty, Finset.mem_singleton] at this
        simpa [this] using hp.1
      · simpa [hc] using hp.2 c
    · intro g hg
      simp only [Finset.mem_product, P, Fintype.mem_piFinset] at hg ⊢
      refine ⟨by simpa using hg a, fun c ↦ ?_⟩
      by_cases hc : c = a
      · subst hc; simp [one_mem_permsOn]
      · simpa [hc] using hg c
    · rintro ⟨σ, g⟩ hp
      simp only [Finset.mem_product, P, Fintype.mem_piFinset] at hp
      have := hp.2 a
      rw [ha, permsOn_empty, Finset.mem_singleton] at this
      refine Prod.ext (by simp [this]) (funext fun c ↦ ?_)
      by_cases hc : c = a
      · subst hc; simp [this]
      · simp [hc]
    · intro g _
      funext c
      by_cases hc : c = a
      · subst hc; simp
      · simp [hc]
    · rintro ⟨σ, g⟩ _; rfl
  have hcard : (#(Fintype.piFinset fun c ↦ permsOn (Function.update B a C c)) : ℝ) =
      #(permsOn C) * #P := by
    have := hsum fun _ ↦ (1 : ℝ)
    simpa using this
  rw [famAvg, hsum, hcard, stabAvg, famAvg]
  simp only [map_smul, map_sum, ← Finset.smul_sum, smul_smul, mul_inv]
  congr 1

private lemma famAvg_add (B : ∀ a : Fin b, Finset (Fin (N a)))
    (f g : EuclideanSpace ℝ (ProdPerm N)) : famAvg B (f + g) = famAvg B f + famAvg B g := by
  simp only [famAvg, map_add, Finset.sum_add_distrib, smul_add]

private lemma inner_famAvg_left (B : ∀ a : Fin b, Finset (Fin (N a)))
    (f g : EuclideanSpace ℝ (ProdPerm N)) : ⟪famAvg B f, g⟫ = ⟪f, famAvg B g⟫ := by
  have hadj : ∀ (u : ProdPerm N) (f g : EuclideanSpace ℝ (ProdPerm N)),
      ⟪rightTrans N u f, g⟫ = ⟪f, rightTrans N u⁻¹ g⟫ := fun u f g ↦ by
    simp only [PiLp.inner_apply, rightTrans_apply]
    exact Fintype.sum_equiv (Equiv.mulRight u) _ _ fun ω ↦ by simp
  simp only [famAvg, real_inner_smul_left, real_inner_smul_right, sum_inner, inner_sum]
  congr 1
  have hinv : ∀ u ∈ Fintype.piFinset fun a ↦ permsOn (B a),
      u⁻¹ ∈ Fintype.piFinset fun a ↦ permsOn (B a) := fun u hu ↦ by
    rw [Fintype.mem_piFinset] at hu ⊢
    exact fun a ↦ permsOn_inv (hu a)
  exact Finset.sum_bij' (fun u _ ↦ u⁻¹) (fun u _ ↦ u⁻¹) hinv hinv (fun u _ ↦ inv_inv u)
    (fun u _ ↦ inv_inv u) (fun u _ ↦ hadj u f g)

private lemma rightTrans_mem_lowEnergy {l : ℝ} (g : ProdPerm N)
    {w : EuclideanSpace ℝ (ProdPerm N)} (hw : w ∈ lowEnergy (swapGen N) l) :
    rightTrans N g w ∈ lowEnergy (swapGen N) l := by
  refine map_mem_lowEnergy (S' := rightTrans N g⁻¹) (fun u w ↦ ?_) (swapGen_comm g⁻¹) hw
  simp only [PiLp.inner_apply, rightTrans_apply]
  exact (Fintype.sum_equiv (Equiv.mulRight g) _ _ fun ω ↦ by simp)

private lemma famAvg_mem_lowEnergy {l : ℝ} (B : ∀ a : Fin b, Finset (Fin (N a)))
    {w : EuclideanSpace ℝ (ProdPerm N)} (hw : w ∈ lowEnergy (swapGen N) l) :
    famAvg B w ∈ lowEnergy (swapGen N) l :=
  Submodule.smul_mem _ _ (Submodule.sum_mem _ fun g _ ↦ rightTrans_mem_lowEnergy g hw)

private lemma norm_famAvg_low_le {l : ℝ} (B : ∀ a : Fin b, Finset (Fin (N a)))
    {w w' : EuclideanSpace ℝ (ProdPerm N)} (hw : w ∈ lowEnergy (swapGen N) l)
    (hw' : ∀ u ∈ lowEnergy (swapGen N) l, ⟪u, w'⟫ = 0) :
    ‖famAvg B w‖ ^ 2 ≤ ‖famAvg B (w + w')‖ ^ 2 := by
  have h0 : ⟪famAvg B w, famAvg B w'⟫ = 0 := by
    rw [← inner_famAvg_left]
    exact hw' _ (famAvg_mem_lowEnergy B (famAvg_mem_lowEnergy B hw))
  rw [famAvg_add, norm_add_sq_real, h0]
  nlinarith [sq_nonneg ‖famAvg B w'‖]

private lemma stabAvg_mem_lowEnergy {l : ℝ} (a : Fin b) (C : Finset (Fin (N a)))
    {w : EuclideanSpace ℝ (ProdPerm N)} (hw : w ∈ lowEnergy (swapGen N) l) :
    stabAvg (factorTrans N a) C w ∈ lowEnergy (swapGen N) l :=
  Submodule.smul_mem _ _ (Submodule.sum_mem _ fun _ _ ↦ rightTrans_mem_lowEnergy _ hw)

private lemma swapEnergy_le_of_mem_lowEnergy {l : ℝ} (hl : 0 ≤ l) {a : Fin b} (hN : 2 ≤ N a)
    {w : EuclideanSpace ℝ (ProdPerm N)} (hw : w ∈ lowEnergy (swapGen N) l) :
    swapEnergy (factorTrans N a) Finset.univ w ≤ 2 * l * (N a : ℝ) ^ 2 * ‖w‖ ^ 2 := by
  have hN' : (2 : ℝ) ≤ N a := by exact_mod_cast hN
  have h1 := inner_le_of_mem_lowEnergy swapGen_isSymmetric hw
  rw [inner_swapGen] at h1
  have h2 := Finset.single_le_sum (f := fun a : Fin b ↦ ((N a : ℝ) * ((N a : ℝ) - 1))⁻¹ *
    swapEnergy (factorTrans N a) Finset.univ w)
    (fun a _ ↦ mul_nonneg (coeff_nonneg a) (swapEnergy_nonneg _ _ _)) (Finset.mem_univ a)
  have hpos : 0 < (N a : ℝ) * ((N a : ℝ) - 1) := mul_pos (by linarith) (by linarith)
  have h3 : ((N a : ℝ) * ((N a : ℝ) - 1))⁻¹ * swapEnergy (factorTrans N a) Finset.univ w ≤
      2 * l * ‖w‖ ^ 2 := by
    linarith
  rw [inv_mul_le_iff₀ hpos] at h3
  refine h3.trans ?_
  have h4 : 0 ≤ l * ‖w‖ ^ 2 := by positivity
  nlinarith

/-- Iterating `exists_stabAvg_norm_sq_ge` over the factors of `ProdPerm N`. -/
private lemma exists_famAvg_norm_sq_ge {l r : ℝ} (hl : 0 ≤ l) (hr0 : 0 ≤ r) (hr : r ≤ 1 / 4)
    (hN : ∀ a, 2 ≤ N a) (k : Fin b → ℕ) (hk1 : ∀ a, 1 ≤ k a) (hkN : ∀ a, k a ≤ N a)
    (hkl : ∀ a, 8 * l * (N a : ℝ) ^ 3 ≤ r * (k a : ℝ) ^ 3)
    {w : EuclideanSpace ℝ (ProdPerm N)} (hw : w ∈ lowEnergy (swapGen N) l) :
    ∃ B : ∀ a : Fin b, Finset (Fin (N a)), (∀ a, #(B a) = N a - k a) ∧
      (1 - r) ^ (∑ a, N a) * ‖w‖ ^ 2 ≤ ‖famAvg B w‖ ^ 2 := by
  have key : ∀ s : Finset (Fin b), ∃ B : ∀ a : Fin b, Finset (Fin (N a)),
      (∀ a ∈ s, #(B a) = N a - k a) ∧ (∀ a ∉ s, B a = ∅) ∧
        (1 - r) ^ (∑ a ∈ s, N a) * ‖w‖ ^ 2 ≤ ‖famAvg B w‖ ^ 2 := by
    intro s
    induction s using Finset.induction_on with
    | empty => exact ⟨fun _ ↦ ∅, by simp, by simp, by rw [famAvg_empty]; simp⟩
    | insert a s ha ih =>
      obtain ⟨B, hB1, hB2, hB3⟩ := ih
      have hkR : (1 : ℝ) ≤ k a := by exact_mod_cast hk1 a
      have hk0 : (0 : ℝ) < k a := by linarith
      set u := famAvg B w
      have hu := famAvg_mem_lowEnergy B hw
      obtain ⟨C, hC1, hC2⟩ := exists_stabAvg_norm_sq_ge (factorTrans N a) (norm_factorTrans a)
        (w := u) (Λ := 2 * l * (N a : ℝ) ^ 2) (μ := 2 * l * (N a : ℝ) ^ 2 / (k a : ℝ) ^ 2)
        (by positivity) (hk1 a) (by rw [Fintype.card_fin]; exact hkN a)
        (by rw [div_mul_cancel₀]; positivity)
        (by
          rw [Fintype.card_fin, mul_div_assoc', div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
          have := hkl a
          have h3 : 0 ≤ (k a : ℝ) ^ 3 := by positivity
          nlinarith)
        (fun D ↦ swapEnergy_le_of_mem_lowEnergy hl (hN a) (stabAvg_mem_lowEnergy a D hu))
      rw [Fintype.card_fin] at hC1 hC2
      refine ⟨Function.update B a C, ?_, ?_, ?_⟩
      · intro c hc
        by_cases hca : c = a
        · subst hca; rw [Function.update_self, hC1]
        · rw [Function.update_of_ne hca]; exact hB1 c (Finset.mem_of_mem_insert_of_ne hc hca)
      · intro c hc
        rw [Finset.mem_insert, not_or] at hc
        rw [Function.update_of_ne hc.1]; exact hB2 c hc.2
      · rw [famAvg_update B (hB2 a ha), Finset.sum_insert ha, pow_add, mul_assoc]
        have hc : 1 - r ≤ 1 - 4 * (2 * l * (N a : ℝ) ^ 2 / (k a : ℝ) ^ 2) * (N a : ℝ) / k a := by
          have h1 : 4 * (2 * l * (N a : ℝ) ^ 2 / (k a : ℝ) ^ 2) * (N a : ℝ) / k a =
              8 * l * (N a : ℝ) ^ 3 / (k a : ℝ) ^ 3 := by field_simp; ring
          have h2 : 8 * l * (N a : ℝ) ^ 3 / (k a : ℝ) ^ 3 ≤ r := by
            rw [div_le_iff₀ (by positivity)]; exact hkl a
          linarith
        calc (1 - r) ^ N a * ((1 - r) ^ (∑ c ∈ s, N c) * ‖w‖ ^ 2)
            ≤ (1 - r) ^ N a * ‖u‖ ^ 2 :=
              mul_le_mul_of_nonneg_left hB3 (pow_nonneg (by linarith) _)
          _ ≤ (1 - r) ^ (N a - k a) * ‖u‖ ^ 2 := mul_le_mul_of_nonneg_right
              (pow_le_pow_of_le_one (by linarith) (by linarith) (Nat.sub_le _ _)) (sq_nonneg _)
          _ ≤ _ := (mul_le_mul_of_nonneg_right
              (pow_le_pow_left₀ (by linarith) hc _) (sq_nonneg _)).trans hC2
  obtain ⟨B, hB1, _, hB3⟩ := key Finset.univ
  exact ⟨B, fun a ↦ hB1 a (Finset.mem_univ a), hB3⟩

private lemma famAvg_apply (B : ∀ a : Fin b, Finset (Fin (N a)))
    (f : EuclideanSpace ℝ (ProdPerm N)) (ω : ProdPerm N) :
    famAvg B f ω = (#(Fintype.piFinset fun a ↦ permsOn (B a)) : ℝ)⁻¹ *
      ∑ g ∈ Fintype.piFinset fun a ↦ permsOn (B a), f (ω * g) := by
  simp [famAvg, WithLp.ofLp_sum, Finset.sum_apply, rightTrans_apply]

/-- The restriction fixing `ω a` off `B a`. -/
private def graphRestriction (B : ∀ a : Fin b, Finset (Fin (N a))) (ω : ProdPerm N) (a : Fin b) :
    Finset (Fin (N a) × Fin (N a)) :=
  (B a)ᶜ.image fun x ↦ (x, ω a x)

private lemma graphRestriction_consistent (B : ∀ a : Fin b, Finset (Fin (N a)))
    (ω : ProdPerm N) : IsConsistentRestriction (graphRestriction B ω) := by
  intro a p hp q hq
  simp only [graphRestriction, Finset.mem_image] at hp hq
  obtain ⟨x, _, rfl⟩ := hp
  obtain ⟨y, _, rfl⟩ := hq
  exact (ω a).injective.eq_iff.symm

private lemma restrictionSize_graphRestriction (B : ∀ a : Fin b, Finset (Fin (N a)))
    (ω : ProdPerm N) : restrictionSize (graphRestriction B ω) = ∑ a, #(B a)ᶜ :=
  Finset.sum_congr rfl fun _ _ ↦ Finset.card_image_of_injective _ fun _ _ h ↦ (Prod.ext_iff.mp h).1

private lemma sum_restrictionEvent_graphRestriction (B : ∀ a : Fin b, Finset (Fin (N a)))
    (ω : ProdPerm N) (F : ProdPerm N → ℝ) :
    ∑ ω' ∈ restrictionEvent (graphRestriction B ω), F ω' =
      ∑ g ∈ Fintype.piFinset fun a ↦ permsOn (B a), F (ω * g) := by
  symm
  refine Finset.sum_bij' (fun g _ ↦ ω * g) (fun ω' _ ↦ ω⁻¹ * ω') ?_ ?_ (fun g _ ↦ by simp)
    (fun g _ ↦ by simp) (fun _ _ ↦ rfl)
  · intro g hg
    rw [Fintype.mem_piFinset] at hg
    simp only [restrictionEvent, Finset.mem_filter, Finset.mem_univ, true_and, graphRestriction,
      Finset.mem_image, Finset.mem_compl]
    rintro a p ⟨x, hx, rfl⟩
    simp [mem_permsOn.mp (hg a) x hx]
  · intro ω' hω'
    simp only [restrictionEvent, Finset.mem_filter, Finset.mem_univ, true_and, graphRestriction,
      Finset.mem_image, Finset.mem_compl] at hω'
    rw [Fintype.mem_piFinset]
    intro a
    rw [mem_permsOn]
    intro x hx
    have := hω' a (x, ω a x) ⟨x, hx, rfl⟩
    simp only at this
    simp [this]

/-- Averages of a function dominated by a global function are uniformly bounded. -/
private lemma norm_famAvg_sq_le (B : ∀ a : Fin b, Finset (Fin (N a))) {g h : ProdPerm N → ℝ}
    (hh0 : ∀ ω, 0 ≤ h ω) (hhg : ∀ ω, h ω ≤ g ω) {M : ℝ}
    (hM : ∀ ω, prodPermCondL2 (graphRestriction B ω) g ≤ M) :
    ‖famAvg B (WithLp.toLp 2 h)‖ ^ 2 ≤ M * ∑ ω, h ω := by
  set P := Fintype.piFinset fun a ↦ permsOn (B a)
  have hP : (0 : ℝ) < #P := Nat.cast_pos.mpr (Finset.card_pos.mpr
    ⟨1, Fintype.mem_piFinset.mpr fun a ↦ one_mem_permsOn (B a)⟩)
  have hnn : ∀ ω, 0 ≤ famAvg B (WithLp.toLp 2 h) ω := fun ω ↦ by
    rw [famAvg_apply]
    exact mul_nonneg (inv_nonneg.mpr hP.le) (Finset.sum_nonneg fun _ _ ↦ hh0 _)
  have hle : ∀ ω, famAvg B (WithLp.toLp 2 h) ω ≤ M := fun ω ↦ by
    refine le_trans ?_ (hM ω)
    have hcard : (#(restrictionEvent (graphRestriction B ω)) : ℝ) = #P := by
      have := sum_restrictionEvent_graphRestriction B ω fun _ ↦ (1 : ℝ)
      simpa only [Finset.sum_const, nsmul_eq_mul, mul_one] using this
    rw [prodPermCondL2, hcard, sum_restrictionEvent_graphRestriction B ω fun ω' ↦ g ω' ^ 2]
    refine Real.le_sqrt_of_sq_le ?_
    rw [famAvg_apply, mul_pow, sq (#P : ℝ)⁻¹, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hP.le)
    rw [inv_mul_le_iff₀ hP]
    refine (sq_sum_le_card_mul_sum_sq).trans (mul_le_mul_of_nonneg_left ?_ hP.le)
    exact Finset.sum_le_sum fun u _ ↦ pow_le_pow_left₀ (hh0 _) (hhg _) 2
  have hsum : ∑ ω, famAvg B (WithLp.toLp 2 h) ω = ∑ ω, h ω := by
    simp only [famAvg_apply]
    rw [← Finset.mul_sum, Finset.sum_comm, Finset.sum_congr rfl fun g _ ↦
      Fintype.sum_equiv (Equiv.mulRight g) (fun ω ↦ h (ω * g)) h fun _ ↦ rfl, Finset.sum_const,
      nsmul_eq_mul, ← mul_assoc, inv_mul_cancel₀ hP.ne', one_mul]
  rw [EuclideanSpace.norm_sq_eq, ← hsum, Finset.mul_sum]
  refine Finset.sum_le_sum fun ω _ ↦ ?_
  rw [Real.norm_eq_abs, sq_abs, sq]
  exact mul_le_mul_of_nonneg_right (hle ω) (hnn ω)

private lemma inner_swapGen_eq_dirichlet (g : ProdPerm N → ℝ) :
    ⟪(WithLp.toLp 2 g : EuclideanSpace ℝ (ProdPerm N)), swapGen N (WithLp.toLp 2 g)⟫ =
      (Fintype.card (ProdPerm N) : ℝ) * prodPermDirichlet N g := by
  have hG : (Fintype.card (ProdPerm N) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [inner_swapGen, prodPermDirichlet, mul_left_comm]
  refine congrArg _ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [prodPermExpect, ← mul_assoc, mul_inv_cancel₀ hG, one_mul, ← Finset.mul_sum, swapEnergy]
  congr 1
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [Finset.sum_comm, ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun y ↦ x ≠ y)]
  rw [Finset.sum_eq_zero (s := Finset.univ.filter fun y ↦ ¬ x ≠ y) fun y hy ↦ by
    simp [(Finset.mem_filter.mp hy).2], add_zero]
  refine Finset.sum_congr (by ext y; simp [eq_comm]) fun y hy ↦ ?_
  have hxy : x ≠ y := (Finset.mem_filter.mp hy).2
  rw [EuclideanSpace.norm_sq_eq]
  refine Finset.sum_congr rfl fun ω _ ↦ ?_
  rw [ite_eq_left hxy, Real.norm_eq_abs, sq_abs, ← mul_mulSingle_eq_update]; rfl

private lemma dirichlet_mono {u g : ProdPerm N → ℝ}
    (h : ∀ ω ω', |u ω - u ω'| ≤ |g ω - g ω'|) : prodPermDirichlet N u ≤ prodPermDirichlet N g := by
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun a _ ↦ ?_) (by norm_num)
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun ω _ ↦ ?_) (by positivity)
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun x _ ↦ Finset.sum_le_sum fun y _ ↦ ?_)
    (coeff_nonneg a)
  split_ifs
  · exact sq_le_sq.mpr (h _ _)
  · exact le_rfl

end ProdPermAverages
section Coercivity

/-- The truncated square root `(√f - s)₊` of a high-entropy density keeps a constant fraction of
the mass and has small `L¹` norm (Step 2 of the source proof of Lemma B.1). -/
private lemma truncation_bounds {Ω : Type*} [Fintype Ω] {f : Ω → ℝ} {G E L x : ℝ}
    (hL : 0 < L) (hx : 0 < x) (hE : 0 < E) (hf0 : ∀ ω, 0 ≤ f ω)
    (hfL : ∀ ω, f ω ≤ Real.exp (L * x)) (hf1 : ∑ ω, f ω = G)
    (hent : E * x * G ≤ ∑ ω, f ω * Real.log (f ω)) (hsmall : Real.exp (-(E * x / 8)) ≤ 1 / 4) :
    E / (4 * L) * G ≤ ∑ ω, (max (√(f ω) - Real.exp (E * x / 8)) 0) ^ 2 ∧
      ∑ ω, max (√(f ω) - Real.exp (E * x / 8)) 0 ≤ Real.exp (-(E * x / 8)) * G := by
  classical
  set s := Real.exp (E * x / 8) with hs
  have hs0 : 0 < s := Real.exp_pos _
  have hsinv : Real.exp (-(E * x / 8)) = s⁻¹ := Real.exp_neg _
  constructor
  · set T : Finset Ω := Finset.univ.filter fun ω ↦ Real.exp (E * x / 2) < f ω
    have h1 : E / (2 * L) * G ≤ ∑ ω ∈ T, f ω := by
      have h2 : ∑ ω, f ω * Real.log (f ω) ≤ ∑ ω, (E * x / 2 * f ω) + ∑ ω ∈ T, L * x * f ω := by
        rw [Finset.sum_filter, ← Finset.sum_add_distrib]
        refine Finset.sum_le_sum fun ω _ ↦ ?_
        rcases (hf0 ω).eq_or_lt with h0 | h0
        · rw [← h0]; simp
        · split_ifs with hT
          · have := (Real.log_le_iff_le_exp h0).mpr (hfL ω)
            have h3 := mul_le_mul_of_nonneg_left this h0.le
            have h4 : 0 ≤ E * x / 2 * f ω := by positivity
            linarith
          · push Not at hT
            have := (Real.log_le_iff_le_exp h0).mpr hT
            have h3 := mul_le_mul_of_nonneg_left this h0.le
            linarith
      rw [← Finset.mul_sum, ← Finset.mul_sum, hf1] at h2
      have h5 : E * x / 2 * G ≤ L * x * ∑ ω ∈ T, f ω := by linarith
      have h6 : E / (2 * L) * G = E * x / 2 * G / (L * x) := by field_simp
      rw [h6, div_le_iff₀ (by positivity)]; linarith
    have h7 : ∀ ω ∈ T, f ω / 2 ≤ (max (√(f ω) - s) 0) ^ 2 := fun ω hω ↦ by
      have hω' := (Finset.mem_filter.mp hω).2
      have hsq : s ^ 2 ≤ √(f ω) := by
        refine Real.le_sqrt_of_sq_le (le_trans (le_of_eq ?_) hω'.le)
        rw [hs, ← Real.exp_nat_mul, ← Real.exp_nat_mul]; congr 1; push_cast; ring
      have hs4 : 4 ≤ s := by
        rw [hsinv] at hsmall
        have := mul_le_mul_of_nonneg_right hsmall hs0.le
        rw [inv_mul_cancel₀ hs0.ne'] at this; linarith
      have h8 : 3 / 4 * √(f ω) ≤ √(f ω) - s := by nlinarith
      have h9 : 0 ≤ √(f ω) := Real.sqrt_nonneg _
      have h10 : 3 / 4 * √(f ω) ≤ max (√(f ω) - s) 0 := h8.trans (le_max_left _ _)
      have h11 := pow_le_pow_left₀ (by positivity) h10 2
      have h12 := Real.sq_sqrt (hf0 ω)
      nlinarith [hf0 ω]
    calc E / (4 * L) * G = E / (2 * L) * G / 2 := by field_simp; ring
      _ ≤ (∑ ω ∈ T, f ω) / 2 := by linarith
      _ = ∑ ω ∈ T, f ω / 2 := by rw [Finset.sum_div]
      _ ≤ ∑ ω ∈ T, (max (√(f ω) - s) 0) ^ 2 := Finset.sum_le_sum h7
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ ↦
        sq_nonneg _
  · rw [hsinv, ← hf1, Finset.mul_sum]
    refine Finset.sum_le_sum fun ω _ ↦ max_le ?_ (mul_nonneg (inv_nonneg.mpr hs0.le) (hf0 ω))
    rw [inv_mul_eq_div, le_div_iff₀ hs0]
    nlinarith [Real.sq_sqrt (hf0 ω), sq_nonneg (√(f ω) - s)]

/-- Finite-`n` form of Lemma B.1: the energy bound from the retained-mass estimate, the truncation
bounds and the uniform bound on stabilizer averages. -/
private lemma energy_ge_of_scales {b : ℕ} {N : Fin b → ℕ} {f : ProdPerm N → ℝ}
    {L E M x l r : ℝ} (hL : 0 < L) (hE : 0 < E) (hx : 0 < x) (hl : 0 < l) (hr0 : 0 ≤ r)
    (hr : r ≤ 1 / 4) (hN : ∀ a, 2 ≤ N a) (k : Fin b → ℕ) (hk1 : ∀ a, 1 ≤ k a)
    (hkN : ∀ a, k a ≤ N a) (hkl : ∀ a, 8 * l * (N a : ℝ) ^ 3 ≤ r * (k a : ℝ) ^ 3)
    (hf : ∀ ω, 0 ≤ f ω ∧ f ω ≤ Real.exp (L * x)) (hf1 : prodPermExpect N f = 1)
    (hM : ∀ S, IsConsistentRestriction S → restrictionSize S = ∑ a, k a →
      prodPermCondL2 S (fun ω ↦ √(f ω)) ≤ M) (hent : E * x ≤ prodPermEntropy N f)
    (hsmall : Real.exp (-(E * x / 8)) ≤ 1 / 4)
    (hbig : M * Real.exp (-(E * x / 8)) < (1 - r) ^ (∑ a, N a) * (E / (8 * L))) :
    l * (E / (8 * L)) ≤ prodPermDirichlet N (fun ω ↦ √(f ω)) := by
  classical
  by_contra! hlt
  set G : ℝ := ((Fintype.card (ProdPerm N) : ℕ) : ℝ) with hGdef
  have hG : 0 < G := Nat.cast_pos.mpr Fintype.card_pos
  have hf1' : ∑ ω, f ω = G := by
    rw [prodPermExpect, inv_mul_eq_iff_eq_mul₀ hG.ne', mul_one] at hf1; exact hf1
  have hent' : E * x * G ≤ ∑ ω, f ω * Real.log (f ω) := by
    rw [prodPermEntropy, prodPermExpect, inv_mul_eq_div, le_div_iff₀ hG] at hent; exact hent
  obtain ⟨hmass, hL1⟩ := truncation_bounds hL hx hE (fun ω ↦ (hf ω).1) (fun ω ↦ (hf ω).2) hf1'
    hent' hsmall
  set s := Real.exp (E * x / 8)
  set h : ProdPerm N → ℝ := fun ω ↦ max (√(f ω) - s) 0 with hh
  have hh0 : ∀ ω, 0 ≤ h ω := fun ω ↦ le_max_right _ _
  have hhg : ∀ ω, h ω ≤ √(f ω) := fun ω ↦
    max_le (by linarith [Real.exp_pos (E * x / 8)]) (Real.sqrt_nonneg _)
  obtain ⟨w, w', hsplit, hw, hw', htail⟩ :=
    exists_lowEnergy_split swapGen_isSymmetric inner_swapGen_nonneg l
      (WithLp.toLp 2 h : EuclideanSpace ℝ (ProdPerm N))
  have hdir : prodPermDirichlet N h ≤ prodPermDirichlet N fun ω ↦ √(f ω) :=
    dirichlet_mono fun ω ω' ↦ by
      have := abs_max_sub_max_le_abs (√(f ω) - s) (√(f ω') - s) 0
      simpa [hh] using this
  rw [inner_swapGen_eq_dirichlet] at htail
  have htail' : ‖w'‖ ^ 2 ≤ E / (8 * L) * G := by
    refine le_of_mul_le_mul_left ?_ hl
    calc l * ‖w'‖ ^ 2 ≤ G * prodPermDirichlet N h := htail
      _ ≤ G * (l * (E / (8 * L))) := mul_le_mul_of_nonneg_left (hdir.trans hlt.le) hG.le
      _ = l * (E / (8 * L) * G) := by ring
  have hnorm : ‖(WithLp.toLp 2 h : EuclideanSpace ℝ (ProdPerm N))‖ ^ 2 = ∑ ω, h ω ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    exact Finset.sum_congr rfl fun ω _ ↦ by rw [Real.norm_eq_abs, sq_abs]
  have hwmass : E / (8 * L) * G ≤ ‖w‖ ^ 2 := by
    have h1 := norm_add_sq_real w w'
    rw [← hsplit, hnorm, hw' w hw] at h1
    have h2 : E / (4 * L) * G = 2 * (E / (8 * L) * G) := by field_simp; ring
    linarith
  obtain ⟨B, hB1, hB2⟩ := exists_famAvg_norm_sq_ge hl.le hr0 hr hN k hk1 hkN hkl hw
  have hup := norm_famAvg_sq_le B hh0 hhg (M := M) fun ω ↦
    hM _ (graphRestriction_consistent B ω) (by
      rw [restrictionSize_graphRestriction]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [Finset.card_compl, Fintype.card_fin, hB1 a]
      have := hkN a
      omega)
  have hM0 : 0 ≤ M := (Real.sqrt_nonneg _).trans
    (hM _ (graphRestriction_consistent B 1) (by
      rw [restrictionSize_graphRestriction]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [Finset.card_compl, Fintype.card_fin, hB1 a]
      have := hkN a
      omega))
  have hlow := norm_famAvg_low_le B hw hw'
  rw [← hsplit] at hlow
  have hc0 : 0 ≤ (1 - r) ^ (∑ a, N a) := pow_nonneg (by linarith) _
  have hchain : (1 - r) ^ (∑ a, N a) * (E / (8 * L)) * G ≤ M * Real.exp (-(E * x / 8)) * G :=
    calc (1 - r) ^ (∑ a, N a) * (E / (8 * L)) * G
        = (1 - r) ^ (∑ a, N a) * (E / (8 * L) * G) := by ring
      _ ≤ (1 - r) ^ (∑ a, N a) * ‖w‖ ^ 2 := mul_le_mul_of_nonneg_left hwmass hc0
      _ ≤ _ := hB2.trans (hlow.trans hup)
      _ ≤ M * (Real.exp (-(E * x / 8)) * G) := mul_le_mul_of_nonneg_left hL1 hM0
      _ = _ := by ring
  exact absurd (le_of_mul_le_mul_right hchain hG) (not_le.mpr hbig)

/-- **Lemma B.1 (`lem:global-entropy-coercivity`)**: global-density entropy coercivity on products
of symmetric groups. If a density `f` on `∏ₐ Sym(N a)` with `N a = Θ(n)` satisfies
`0 ≤ f ≤ exp (L n)` and `‖√f‖_{L²(U | R)} ≤ n^{K/2} A^{|R|}` for every consistent restriction `R`,
then `Ent(f) ≥ δ n` forces the transposition Dirichlet form of `√f` to be at least a constant
`η > 0` depending only on `b, c₀, C₀, L, A, K, δ`.

The source derives this from sharp hypercontractivity for global functions and the representation
theory of the symmetric group. The proof here is self-contained: the truncation `(√f - e^{δn/8})₊`
is tested against an average over a random point stabilizer, which is bounded pointwise by the
restriction norms and retains the low-energy mass by `exists_stabAvg_norm_sq_ge`. -/
theorem global_entropy_coercivity (b : ℕ) (hb : 1 ≤ b) (c₀ C₀ L A K δ : ℝ)
    (hc₀ : 0 < c₀) (hC₀ : 0 < C₀) (hL : 0 < L) (hA : 1 ≤ A) (hδ : 0 < δ) :
    ∃ η > 0, ∃ n₀ : ℕ, ∀ (n : ℕ), n₀ ≤ n → ∀ (N : Fin b → ℕ),
      (∀ a : Fin b, c₀ * (n : ℝ) ≤ (N a : ℝ) ∧ (N a : ℝ) ≤ C₀ * (n : ℝ)) →
      ∀ (f : ProdPerm N → ℝ),
        (∀ ω, 0 ≤ f ω ∧ f ω ≤ Real.exp (L * (n : ℝ))) →
        prodPermExpect N f = 1 →
        (∀ S, IsConsistentRestriction S →
          prodPermCondL2 S (fun ω ↦ Real.sqrt (f ω)) ≤
            (n : ℝ) ^ (K / 2) * A ^ (restrictionSize S)) →
        δ * (n : ℝ) ≤ prodPermEntropy N f →
        η ≤ prodPermDirichlet N (fun ω ↦ Real.sqrt (f ω)) := by
  have hbR : (1 : ℝ) ≤ b := by exact_mod_cast hb
  have hlogA : 0 ≤ Real.log A := Real.log_nonneg hA
  set D : ℝ := 32 * b * C₀ * (Real.log A + 1) with hD
  have hD0 : 0 < D := by positivity
  set ρ : ℝ := min (1 / 2) (δ / D) with hρ
  have hρ0 : 0 < ρ := lt_min (by norm_num) (by positivity)
  have hρ1 : ρ ≤ 1 / 2 := min_le_left _ _
  have hρD : ρ * D ≤ δ := by
    have : ρ ≤ δ / D := min_le_right _ _
    rwa [le_div_iff₀ hD0] at this
  set r : ℝ := min (1 / 4) (δ / (64 * b * C₀)) with hr
  have hr0 : 0 < r := lt_min (by norm_num) (by positivity)
  have hr1 : r ≤ 1 / 4 := min_le_left _ _
  have hrD : r * (64 * b * C₀) ≤ δ := by
    have : r ≤ δ / (64 * b * C₀) := min_le_right _ _
    rwa [le_div_iff₀ (by positivity)] at this
  set l : ℝ := ρ ^ 3 * r / 8 with hl
  have hl0 : 0 < l := by positivity
  refine ⟨l * (δ / (8 * L)), by positivity, ?_⟩
  -- Conditions on `n`.
  have hlim : Filter.Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (K / 2) * Real.exp (-(δ / 16) * (n : ℝ)))
      Filter.atTop (nhds 0) :=
    (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (K / 2) (δ / 16) (by positivity)).comp
      tendsto_natCast_atTop_atTop
  have hth : 0 < δ / (8 * L) / Real.exp (b * Real.log A) := by positivity
  have hlarge : ∀ c : ℝ, ∀ᶠ n : ℕ in Filter.atTop, c ≤ (n : ℝ) := fun c ↦
    tendsto_natCast_atTop_atTop.eventually_ge_atTop c
  obtain ⟨n₀, hn₀⟩ := Filter.eventually_atTop.mp ((hlim.eventually (gt_mem_nhds hth)).and
    ((hlarge (2 / c₀)).and ((hlarge (16 / δ)).and (hlarge 1))))
  refine ⟨n₀, fun n hn N hN f hf hf1 hglob hent ↦ ?_⟩
  obtain ⟨hn1, hn2, hn3, hn4⟩ := hn₀ n hn
  have hnpos : (0 : ℝ) < n := by linarith
  have hNR : ∀ a, (2 : ℝ) ≤ N a := fun a ↦ by
    rw [div_le_iff₀ hc₀] at hn2
    linarith [(hN a).1]
  have hN2 : ∀ a, 2 ≤ N a := fun a ↦ by exact_mod_cast hNR a
  have hkge : ∀ a, ρ * (N a : ℝ) ≤ (⌈ρ * (N a : ℝ)⌉₊ : ℝ) := fun a ↦ Nat.le_ceil _
  have hρN : ∀ a, 0 < ρ * (N a : ℝ) := fun a ↦ mul_pos hρ0 (by linarith [hNR a])
  have hkle : ∀ a, (⌈ρ * (N a : ℝ)⌉₊ : ℝ) ≤ ρ * (C₀ * n) + 1 := fun a ↦
    (Nat.ceil_lt_add_one (hρN a).le).le.trans
      (by linarith [mul_le_mul_of_nonneg_left (hN a).2 hρ0.le])
  have hsumk : ((∑ a, ⌈ρ * (N a : ℝ)⌉₊ : ℕ) : ℝ) ≤ b * (ρ * (C₀ * n) + 1) := by
    push_cast
    refine (Finset.sum_le_sum fun a _ ↦ hkle a).trans ?_
    simp [mul_add]
  have hsumN : ((∑ a, N a : ℕ) : ℝ) ≤ b * (C₀ * n) := by
    push_cast
    refine (Finset.sum_le_sum fun a _ ↦ (hN a).2).trans ?_
    simp
  refine energy_ge_of_scales (M := (n : ℝ) ^ (K / 2) * A ^ (∑ a, ⌈ρ * (N a : ℝ)⌉₊)) hL hδ hnpos hl0
    hr0.le hr1 hN2 (fun a ↦ ⌈ρ * (N a : ℝ)⌉₊) (fun a ↦ Nat.ceil_pos.mpr (hρN a)) (fun a ↦ ?_)
    (fun a ↦ ?_) hf hf1 (fun S hS hSk ↦ by rw [← hSk]; exact hglob S hS) hent ?_ ?_
  · refine Nat.ceil_le.mpr ?_
    nlinarith [hNR a]
  · have h1 := pow_le_pow_left₀ (hρN a).le (hkge a) 3
    calc 8 * l * (N a : ℝ) ^ 3 = r * (ρ * (N a : ℝ)) ^ 3 := by rw [hl]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left h1 hr0.le
  · rw [div_le_iff₀ hδ] at hn3
    have h1 : Real.exp (-(δ * n / 8)) ≤ Real.exp (-2) := Real.exp_le_exp.mpr (by linarith)
    have h2 : Real.exp (-2) ≤ 1 / 4 := by
      have h3 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
      have h4 : (4 : ℝ) ≤ Real.exp 2 := by
        rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]; nlinarith
      rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by norm_num)]; linarith
    exact h1.trans h2
  · have hApow : A ^ (∑ a, ⌈ρ * (N a : ℝ)⌉₊) ≤ Real.exp (b * Real.log A + δ * n / 32) := by
      rw [← Real.rpow_natCast, Real.rpow_def_of_pos (by linarith)]
      refine Real.exp_le_exp.mpr ?_
      have h1 := mul_le_mul_of_nonneg_left hsumk hlogA
      have h2 : Real.log A * (b * (ρ * (C₀ * n))) ≤ δ * n / 32 := by
        have h3 : ρ * (32 * b * C₀ * Real.log A) ≤ δ := by
          refine le_trans (mul_le_mul_of_nonneg_left ?_ hρ0.le) hρD
          rw [hD]
          have : 0 ≤ 32 * b * C₀ := by positivity
          nlinarith
        have h4 := mul_le_mul_of_nonneg_right h3 hnpos.le
        linarith
      linarith
    have hrpow : Real.exp (-(δ * n / 32)) ≤ (1 - r) ^ (∑ a, N a) := by
      have h1 : Real.exp (-(2 * r)) ≤ 1 - r := by
        have h2 : 1 + 2 * r ≤ Real.exp (2 * r) := by linarith [Real.add_one_le_exp (2 * r)]
        rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by linarith)]
        refine le_trans ?_ h2
        rw [inv_le_comm₀ (by linarith) (by linarith), ← one_div, div_le_iff₀ (by linarith)]
        nlinarith
      refine le_trans ?_ (pow_le_pow_left₀ (Real.exp_pos _).le h1 _)
      rw [← Real.exp_nat_mul]
      refine Real.exp_le_exp.mpr ?_
      have h3 := mul_le_mul_of_nonneg_left hsumN hr0.le
      have h4 := mul_le_mul_of_nonneg_right hrD hnpos.le
      linarith
    have hK0 : 0 ≤ (n : ℝ) ^ (K / 2) := Real.rpow_nonneg hnpos.le _
    rw [lt_div_iff₀ (Real.exp_pos _)] at hn1
    calc (n : ℝ) ^ (K / 2) * A ^ (∑ a, ⌈ρ * (N a : ℝ)⌉₊) * Real.exp (-(δ * n / 8))
        ≤ (n : ℝ) ^ (K / 2) * Real.exp (b * Real.log A + δ * n / 32) * Real.exp (-(δ * n / 8)) := by
          gcongr
      _ = (n : ℝ) ^ (K / 2) * Real.exp (-(δ / 16) * n) * Real.exp (b * Real.log A) *
            Real.exp (-(δ * n / 32)) := by
          simp only [mul_assoc, ← Real.exp_add]
          congr 2; ring
      _ < δ / (8 * L) * Real.exp (-(δ * n / 32)) :=
          mul_lt_mul_of_pos_right hn1 (Real.exp_pos _)
      _ ≤ _ := by
          rw [mul_comm]
          exact mul_le_mul_of_nonneg_right hrpow (by positivity)

end Coercivity
end Papers.arxiv_2610_40510
