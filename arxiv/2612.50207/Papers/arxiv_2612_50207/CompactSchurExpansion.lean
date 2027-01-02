/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2612_50207.CompactTraceExpansion
public import Papers.arxiv_2612_50207.ExteriorSchurDerivative
import Mathlib.Tactic

/-! # The uniform Schur expansion in the signed edge coordinate -/

@[expose] public section
namespace Papers.arxiv_2612_50207.SphericalDesign
open Matrix Filter Set
open scoped Topology ContDiff MatrixOrder Matrix.Norms.Elementwise
local notation "Two" => Matrix (Fin 2) (Fin 2) ℝ
private abbrev P := ℝ × ℝ
private abbrev Z := (ℝ × ℝ) × ℝ

-- An exact resolvent expansion. K is the inverse of 1+D*E, and F=E*K.
-- The quadratic term in the spectral parameter enters only through H.
private theorem resolvent_expansion (E E₀ D D₀ K F₀ C R : Two) (h : ℝ)
    (hk : (1+D*E)*K = 1) (hf₀ : F₀*(1+D₀*E₀) = E₀)
    (he : E-E₀ = h^2 • (1 : Two)) (hd : D-D₀ = -(h • C) + h^2 • R) :
    let F := E*K
    let G := F₀*C
    let H := (1-F₀*D₀)*(1-D*F)-F₀*R*F
    let Q := G*F+h • H
    F = F₀ + h • (G*F₀) + h^2 • (G*Q+H) := by
  intro F G H Q
  have hk' : 1-D*F = K := by
    change 1-D*(E*K) = K
    rw [add_mul,one_mul,Matrix.mul_assoc] at hk
    rw [← hk]
    abel
  have num : E-F₀*(1+D*E) = (1-F₀*D₀)*(E-E₀)-F₀*(D-D₀)*E := by
    calc
      _ = (1-F₀*D₀)*(E-E₀)-F₀*(D-D₀)*E + (E₀-F₀*(1+D₀*E₀)) := by noncomm_ring
      _ = _ := by rw [hf₀,sub_self,add_zero]
  have d : F-F₀ = h • (G*F) + h^2 • H := by
    calc
      _ = (E-F₀*(1+D*E))*K := by rw [sub_mul,Matrix.mul_assoc,hk,mul_one]
      _ = _ := by
        rw [num,he,hd]
        dsimp only [H,G]
        rw [hk']
        simp only [F,sub_mul,mul_add,add_mul,mul_neg,neg_mul,mul_smul_comm,smul_mul_assoc,
          mul_one,smul_sub,Matrix.mul_assoc]
        abel
  have d' : F = F₀+h • Q := by
    change F = F₀+h • (G*F+h • H)
    rw [smul_add,smul_smul,← sq]
    rw [← d]
    abel
  calc
    F = F₀+(F-F₀) := by abel
    _ = F₀ + h • (G*F) + h^2 • H := by rw [d,add_assoc]
    _ = F₀ + h • (G*(F₀+h • Q)) + h^2 • H := by rw [← d']
    _ = _ := by simp only [mul_add,mul_smul_comm,smul_add,smul_smul,pow_two]; abel

private theorem entryA {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {M : V → Two} {a : V} (hm : AnalyticAt ℝ M a) (i j : Fin 2) :
    AnalyticAt ℝ (fun z ↦ M z i j) a :=
  analyticAt_pi_iff.mp (analyticAt_pi_iff.mp hm i) j

private theorem mulA {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {M N : V → Two} {a : V} (hm : AnalyticAt ℝ M a) (hn : AnalyticAt ℝ N a) :
    AnalyticAt ℝ (fun z ↦ M z * N z) a := by
  refine AnalyticAt.pi (f := fun i z ↦ (M z * N z) i) fun i ↦ ?_
  refine AnalyticAt.pi (f := fun j z ↦ (M z * N z) i j) fun j ↦ ?_
  simpa only [Matrix.mul_apply,Fin.sum_univ_two] using
    ((entryA hm i 0).fun_mul (entryA hn 0 j)).fun_add ((entryA hm i 1).fun_mul (entryA hn 1 j))

private theorem diagA {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {u v : V → ℝ} {a : V} (hu : AnalyticAt ℝ u a) (hv : AnalyticAt ℝ v a) :
    AnalyticAt ℝ (fun z ↦ (diagonal ![u z,v z] : Two)) a := by
  refine AnalyticAt.pi (f := fun i z ↦ (diagonal ![u z,v z] : Two) i) fun i ↦ ?_
  refine AnalyticAt.pi (f := fun j z ↦ (diagonal ![u z,v z] : Two) i j) fun j ↦ ?_
  fin_cases i <;> fin_cases j
  · exact hu
  · exact analyticAt_const
  · exact analyticAt_const
  · exact hv

private theorem hadA {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {M : V → Two} {a : V} (hm : AnalyticAt ℝ M a) (N : Two) :
    AnalyticAt ℝ (fun z ↦ (M z).hadamard N) a := by
  refine AnalyticAt.pi (f := fun i z ↦ ((M z).hadamard N) i) fun i ↦ ?_
  refine AnalyticAt.pi (f := fun j z ↦ ((M z).hadamard N) i j) fun j ↦ ?_
  exact (entryA hm i j).fun_mul analyticAt_const

private theorem dysonA {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {t u v : V → ℝ} {a : V} (ht : AnalyticAt ℝ t a) (hu : AnalyticAt ℝ u a)
    (hv : AnalyticAt ℝ v a) (hD : dysonDenom (t a) (u a) (v a) ≠ 0) :
    AnalyticAt ℝ (fun z ↦ dysonTraceMatrix (t z) (u z) (v z)) a := by
  let D (z : V) := dysonDenom (t z) (u z) (v z)
  have at' : ContDiffAt ℝ ω t a := ht.contDiffAt
  have au : ContDiffAt ℝ ω u a := hu.contDiffAt
  have av : ContDiffAt ℝ ω v a := hv.contDiffAt
  have ad : ContDiffAt ℝ ω D a := by dsimp [D,dysonDenom]; fun_prop
  have hn {f : V → ℝ} (af : ContDiffAt ℝ ω f a) :
      AnalyticAt ℝ (fun z ↦ (t z+((t z)^2-1)*f z)/D z) a := by
    apply ContDiffAt.analyticAt
    fun_prop (disch := exact hD)
  have ao : AnalyticAt ℝ (fun z ↦ (-1:ℝ)/D z) a := analyticAt_const.fun_div ad.analyticAt hD
  let M (z : V) := !![(t z+((t z)^2-1)*v z)/D z,-1/D z; -1/D z,(t z+((t z)^2-1)*u z)/D z]
  have am : AnalyticAt ℝ M a := by
    refine AnalyticAt.pi (f := fun i z ↦ M z i) fun i ↦ ?_
    refine AnalyticAt.pi (f := fun j z ↦ M z i j) fun j ↦ ?_
    fin_cases i <;> fin_cases j
    · exact hn av
    · exact ao
    · exact ao
    · exact hn au
  apply am.congr
  filter_upwards [ad.continuousAt.eventually_ne (show D a ≠ 0 from hD)] with z hz
  exact (dysonTraceMatrix_entries hz).symm

/-- The matrix F at the stationary value of the scalar equations. -/
noncomputable def boundaryTraceMatrix (g k : ℝ) (p : ℝ × ℝ) : Two :=
  let E := candidateEdgeValues g k p
  dysonTraceMatrix E.1 E.2.1 E.2.2

/-- The matrix F on the signed scalar branch t=e+h². -/
noncomputable def signedBulkMatrix (g k : ℝ) (a : (ℝ × ℝ) × ℝ) : Two :=
  let uv := displacedTraces g k a.1 (signedEdgeDisplacement g k a)
  dysonTraceMatrix ((candidateEdgeValues g k a.1).1+a.2^2) uv.1 uv.2

/-- The linear coefficient T=Fₑ diag(cₓ,cᵧ) Fₑ in the expansion of F. -/
noncomputable def boundaryTraceCoefficient (g k : ℝ) (p : ℝ × ℝ) : Two :=
  let F := boundaryTraceMatrix g k p
  F * diagonal ![signedTraceSlope g k g p.1 p,signedTraceSlope g k k p.2 p] * F

/-- The coefficient of h in the signal Schur complement. -/
noncomputable def boundarySchurCoefficient (g k ρ : ℝ) (p : ℝ × ℝ) : Two :=
  (boundaryTraceCoefficient g k p).hadamard !![1,ρ;ρ,1]

/-- The signal Schur complement evaluated on the signed scalar branch. -/
noncomputable def signedSchurMatrix (g k ρ : ℝ) (a : (ℝ × ℝ) × ℝ) : Two :=
  schurFromTraces a.1.1 a.1.2 ((candidateEdgeValues g k a.1).1+a.2^2) ρ (signedBulkMatrix g k a)

private theorem regular {g k x y w : ℝ} (hg : 0 < g) (hk : 0 < k)
    (hx : 0 < x) (hy : 0 < y) (hw : 0 < w) :
    let t := scalarSpectral g k x y w
    dysonDenom t (scalarXi g x w/t) (scalarXi k y w/t) ≠ 0 := by
  intro t h
  have hp := (scalar_dyson_solution hg hk hx hy hw).2.2.2.2
  change dysonParameter t (scalarXi g x w/t) (scalarXi k y w/t) = w at hp
  unfold dysonParameter at hp
  rw [h,div_zero] at hp
  exact hw.ne' hp.symm

private theorem boundary_data {g k : ℝ} {p : P} (hg : 0 < g) (hk : 0 < k)
    (hp : p ∈ Ioi 0 ×ˢ Ioi 0) :
    let E := candidateEdgeValues g k
    let cx := fun q : P ↦ signedTraceSlope g k g q.1 q
    let cy := fun q : P ↦ signedTraceSlope g k k q.2 q
    AnalyticAt ℝ (fun q ↦ (E q).1) p ∧
      AnalyticAt ℝ (fun q ↦ (diagonal ![(E q).2.1,(E q).2.2] : Two)) p ∧
      AnalyticAt ℝ (boundaryTraceMatrix g k) p ∧
      AnalyticAt ℝ (fun q ↦ (diagonal ![cx q,cy q] : Two)) p ∧
      dysonDenom (E p).1 (E p).2.1 (E p).2.2 ≠ 0 ∧ 0 < cx p ∧ 0 < cy p := by
  intro E cx cy
  have ae := (candidateEdgeValues_analyticOnNhd hg hk) p hp
  have at' : AnalyticAt ℝ (fun q ↦ (E q).1) p := (contDiffAt_fst.comp p ae.contDiffAt).analyticAt
  have ap : ContDiffAt ℝ ω (fun q ↦ (E q).2) p := contDiffAt_snd.comp p ae.contDiffAt
  have au : AnalyticAt ℝ (fun q ↦ (E q).2.1) p := (contDiffAt_fst.comp p ap).analyticAt
  have av : AnalyticAt ℝ (fun q ↦ (E q).2.2) p := (contDiffAt_snd.comp p ap).analyticAt
  have hd : dysonDenom (E p).1 (E p).2.1 (E p).2.2 ≠ 0 :=
    regular hg hk hp.1 hp.2 (stationaryPoint_spec hg hk hp.1 hp.2).1
  obtain ⟨_,_,_,ax,ay,hx,hy,_⟩ := exists_joint_signed_traces hg hk hp.1 hp.2
  exact ⟨at',diagA au av,dysonA at' au av hd,diagA ax ay,hd,hx,hy⟩

/-- The linear coefficients of both matrix expansions are jointly analytic
in the positive ridge penalties for fixed aspect ratios and signal strength. -/
theorem boundary_matrix_coefficients_analyticOnNhd {g k : ℝ} (hg : 0 < g) (hk : 0 < k)
    (ρ : ℝ) : AnalyticOnNhd ℝ (boundaryTraceCoefficient g k) (Ioi 0 ×ˢ Ioi 0) ∧
      AnalyticOnNhd ℝ (boundarySchurCoefficient g k ρ) (Ioi 0 ×ˢ Ioi 0) := by
  have hT : AnalyticOnNhd ℝ (boundaryTraceCoefficient g k) (Ioi 0 ×ˢ Ioi 0) := by
    intro p hp
    obtain ⟨_,_,aB,aC,_⟩ := boundary_data hg hk hp
    exact mulA (mulA aB aC) aB
  exact ⟨hT,fun p hp ↦ hadA (hT p hp) _⟩

/-- Both matrix expansions at a point of the signed chart, with the diagonal
entries of the Schur matrix written in terms of the two marginal traces. -/
structure SignedMatrixExpansionAt (g k ρ : ℝ) (RF RS : (ℝ × ℝ) × ℝ → Two)
    (a : (ℝ × ℝ) × ℝ) : Prop where
  analytic_bulk : AnalyticAt ℝ (signedBulkMatrix g k) a
  analytic_schur : AnalyticAt ℝ (signedSchurMatrix g k ρ) a
  analytic_bulk_remainder : AnalyticAt ℝ RF a
  analytic_schur_remainder : AnalyticAt ℝ RS a
  bulk_eq : signedBulkMatrix g k a = boundaryTraceMatrix g k a.1 +
    a.2 • boundaryTraceCoefficient g k a.1 + a.2^2 • RF a
  schur_eq : signedSchurMatrix g k ρ a =
    schurFromTraces a.1.1 a.1.2 (candidateEdgeValues g k a.1).1 ρ (boundaryTraceMatrix g k a.1) +
    a.2 • boundarySchurCoefficient g k ρ a.1 + a.2^2 • RS a
  schur_entries :
    let uv := displacedTraces g k a.1 (signedEdgeDisplacement g k a)
    let z := ρ * signedBulkMatrix g k a 0 1
    signedSchurMatrix g k ρ a = !![g/uv.1,z;z,k/uv.2]

private theorem schur_expand {F B T R : Two} (x y e h ρ : ℝ)
    (hf : F = B + h • T + h^2 • R) :
    let P := (diagonal ![x,y] : Two)
    let N := !![(1:ℝ),ρ;ρ,1]
    schurFromTraces x y (e+h^2) ρ F = schurFromTraces x y e ρ B +
      h • (T.hadamard N) + h^2 • (P + R.hadamard N) := by
  intro P N
  rw [schurFromTraces_eq_hadamard,schurFromTraces_eq_hadamard,hf]
  simp only [Matrix.add_hadamard,Matrix.smul_hadamard,add_smul,smul_add,P,N]
  abel

/-- The scalar expansions imply both matrix expansions on the very same set.
The only denominators used are nonzero on the positive scalar branch. -/
theorem lift_signed_trace_expansions_to_matrices {g k : ℝ} (ρ : ℝ)
    {D : Set ((ℝ × ℝ) × ℝ)} {X Y : (ℝ × ℝ) × ℝ → ℝ} (hg : 0 < g) (hk : 0 < k)
    (hpos : ∀ a ∈ D, a.1 ∈ Ioi (0:ℝ) ×ˢ Ioi (0:ℝ))
    (hs : ∀ a ∈ D, SignedTraceExpansionAt g k (signedEdgeDisplacement g k) X Y a) :
    ∃ RF RS : (ℝ × ℝ) × ℝ → Two, ∀ a ∈ D, SignedMatrixExpansionAt g k ρ RF RS a := by
  let E := candidateEdgeValues g k
  let t (a : Z) := (E a.1).1+a.2^2
  let uv (a : Z) := displacedTraces g k a.1 (signedEdgeDisplacement g k a)
  let F := signedBulkMatrix g k
  let B (a : Z) := boundaryTraceMatrix g k a.1
  let dx (p : P) := signedTraceSlope g k g p.1 p
  let dy (p : P) := signedTraceSlope g k k p.2 p
  let C (a : Z) : Two := diagonal ![dx a.1,dy a.1]
  let V (a : Z) : Two := diagonal ![(uv a).1,(uv a).2]
  let V₀ (a : Z) : Two := diagonal ![(E a.1).2.1,(E a.1).2.2]
  let R (a : Z) : Two := diagonal ![X a,Y a]
  let G (a : Z) := B a*C a
  let H (a : Z) := (1-B a*V₀ a)*(1-V a*F a)-B a*R a*F a
  let Q (a : Z) := G a*F a+a.2 • H a
  let RF (a : Z) := G a*Q a+H a
  let Pn (a : Z) : Two := diagonal ![a.1.1,a.1.2]
  let N : Two := !![1,ρ;ρ,1]
  let RS (a : Z) := Pn a + (RF a).hadamard N
  refine ⟨RF,RS,?_⟩
  intro a ha
  have h := hs a ha
  have hp := hpos a ha
  obtain ⟨ae,av₀,ab,ac,hd₀,_,_⟩ := boundary_data hg hk hp
  have liftA {V' : Type} [NormedAddCommGroup V'] [NormedSpace ℝ V'] {f : P → V'}
      (hf : AnalyticAt ℝ f a.1) : AnalyticAt ℝ (fun z : Z ↦ f z.1) a :=
    hf.fun_comp (f := Prod.fst) contDiffAt_fst.analyticAt
  have ah : AnalyticAt ℝ (Prod.snd : Z → ℝ) a := contDiffAt_snd.analyticAt
  have at' : AnalyticAt ℝ t a := (liftA ae).fun_add (ah.fun_pow 2)
  have auv : ContDiffAt ℝ ω uv a := h.analytic_traces.contDiffAt
  have au : AnalyticAt ℝ (fun z ↦ (uv z).1) a := (contDiffAt_fst.comp a auv).analyticAt
  have av : AnalyticAt ℝ (fun z ↦ (uv z).2) a := (contDiffAt_snd.comp a auv).analyticAt
  have hd : dysonDenom (t a) (uv a).1 (uv a).2 ≠ 0 := by
    have hh := regular hg hk hp.1 hp.2 h.scalar_pos
    change dysonDenom _ (uv a).1 (uv a).2 ≠ 0 at hh
    change dysonDenom ((candidateEdgeValues g k a.1).1+a.2^2) (uv a).1 (uv a).2 ≠ 0
    rw [← h.level]
    exact hh
  have aF : AnalyticAt ℝ F a := dysonA at' au av hd
  have aB : AnalyticAt ℝ B a := liftA ab
  have aC : AnalyticAt ℝ C a := liftA ac
  have aG : AnalyticAt ℝ G a := mulA aB aC
  have aH : AnalyticAt ℝ H a :=
    (mulA (analyticAt_const.fun_sub (mulA aB (liftA av₀)))
      (analyticAt_const.fun_sub (mulA (diagA au av) aF))).fun_sub
        (mulA (mulA aB (diagA h.analytic_rx h.analytic_ry)) aF)
  have aQ : AnalyticAt ℝ Q a := (mulA aG aF).fun_add (ah.fun_smul aH)
  have aRF : AnalyticAt ℝ RF a := (mulA aG aQ).fun_add aH
  have aP : AnalyticAt ℝ Pn a := diagA (liftA contDiffAt_fst.analyticAt)
    (liftA contDiffAt_snd.analyticAt)
  have aSchur : AnalyticAt ℝ (signedSchurMatrix g k ρ) a := by
    apply ((at'.fun_smul aP).fun_add (hadA aF N)).congr
    exact Filter.Eventually.of_forall fun z ↦ (schurFromTraces_eq_hadamard _ _ _ _ _).symm
  let e := (E a.1).1
  let L := dysonCoefficient (t a)
  let L₀ := dysonCoefficient e
  have unit : IsUnit (1+V a*L).det :=
    isUnit_iff_ne_zero.mpr ((det_dysonDenominator _ _ _).trans_ne hd)
  have unit₀ : IsUnit (1+V₀ a*L₀).det :=
    isUnit_iff_ne_zero.mpr ((det_dysonDenominator _ _ _).trans_ne hd₀)
  have he : L-L₀ = a.2^2 • (1 : Two) := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [L,L₀,dysonCoefficient,t,e]
  have hv : V a - V₀ a = -(a.2 • C a) + a.2^2 • R a := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [V,V₀,C,R,Matrix.diagonal,smul_eq_mul]
    · linarith only [show (uv a).1 = (E a.1).2.1-dx a.1*a.2+a.2^2*X a from h.trace_x,
        mul_comm (dx a.1) a.2]
    · linarith only [show (uv a).2 = (E a.1).2.2-dy a.1*a.2+a.2^2*Y a from h.trace_y,
        mul_comm (dy a.1) a.2]
  have hf : F a = B a + a.2 • boundaryTraceCoefficient g k a.1 + a.2^2 • RF a :=
    resolvent_expansion L L₀ (V a) (V₀ a) (1+V a*L)⁻¹ (B a) (C a) (R a) a.2
      (Matrix.mul_nonsing_inv _ unit) (by
        change L₀*(1+V₀ a*L₀)⁻¹*(1+V₀ a*L₀) = L₀
        rw [Matrix.mul_assoc,Matrix.nonsing_inv_mul _ unit₀,mul_one]) he hv
  refine ⟨aF,aSchur,aRF,aP.fun_add (hadA aRF N),hf,schur_expand _ _ _ _ _ hf,?_⟩
  have hh := scalar_schurFromTraces_formula hg hk hp.1 hp.2 h.scalar_pos ρ
  change schurFromTraces _ _ _ ρ (dysonTraceMatrix _ (uv a).1 (uv a).2) =
    !![g/(uv a).1,ρ*dysonTraceMatrix _ (uv a).1 (uv a).2 0 1;
       ρ*dysonTraceMatrix _ (uv a).1 (uv a).2 0 1,k/(uv a).2] at hh
  rw [h.level] at hh
  exact hh

-- In dimension two, det(A)/tr(A) is a positive continuous lower bound
-- for both eigenvalues of a positive definite matrix.
private theorem det_div_trace_bound {M : Two} (hM : M.PosDef) :
    0 < M.trace ∧ 0 < M.det/M.trace ∧ ∀ i, M.det/M.trace ≤ hM.isHermitian.eigenvalues i := by
  let d := hM.isHermitian.eigenvalues
  have ht : M.trace = d 0+d 1 := by
    simpa only [Fin.sum_univ_two,RCLike.ofReal_real_eq_id,id_eq,d] using hM.isHermitian.trace_eq_sum_eigenvalues
  have hd : M.det = d 0*d 1 := by
    simpa only [Fin.prod_univ_two,RCLike.ofReal_real_eq_id,id_eq,d] using hM.isHermitian.det_eq_prod_eigenvalues
  have hp : 0 < M.trace := ht ▸ add_pos (hM.eigenvalues_pos 0) (hM.eigenvalues_pos 1)
  refine ⟨hp,div_pos hM.det_pos hp,fun i ↦ (div_le_iff₀ hp).mpr ?_⟩
  rw [ht,hd]
  change d 0*d 1 ≤ d i*(d 0+d 1)
  fin_cases i
  · change d 0*d 1 ≤ d 0*(d 0+d 1)
    nlinarith only [sq_nonneg (d 0)]
  · change d 0*d 1 ≤ d 1*(d 0+d 1)
    nlinarith only [sq_nonneg (d 1)]

/-- For each fixed 0 ≤ ρ < 1 both eigenvalues of the analytic Schur coefficient
are uniformly positive on a compact set of positive penalty pairs. -/
theorem compact_boundarySchurCoefficient_lower_bound {g k ρ : ℝ} {K : Set (ℝ × ℝ)}
    (hg : 0 < g) (hk : 0 < k) (hρ : 0 ≤ ρ) (hρ' : ρ < 1) (hK : IsCompact K)
    (hp : K ⊆ Ioi 0 ×ˢ Ioi 0) :
    ∃ c > 0, ∀ p ∈ K, ∃ hA : (boundarySchurCoefficient g k ρ p).PosDef,
      ∀ i, c ≤ hA.isHermitian.eigenvalues i := by
  let A := boundarySchurCoefficient g k ρ
  let f (p : P) := (A p).det/(A p).trace
  have cert (p) (h : p ∈ K) : (A p).PosDef ∧ ContinuousAt f p := by
    obtain ⟨_,_,_,_,hD,hx,hy⟩ := boundary_data hg hk (hp h)
    have hA : (A p).PosDef := dyson_schur_coefficient_posDef hD hx hy hρ hρ'
    have aa : AnalyticAt ℝ A p := (boundary_matrix_coefficients_analyticOnNhd hg hk ρ).2 p (hp h)
    have ct : ContinuousAt (fun q ↦ (A q).trace) p := by
      simpa only [Matrix.trace,Fin.sum_univ_two,diag,Pi.add_def] using
        (entryA aa 0 0).continuousAt.add (entryA aa 1 1).continuousAt
    exact ⟨hA,(continuous_id.matrix_det.continuousAt.comp aa.continuousAt).div ct
      (det_div_trace_bound hA).1.ne'⟩
  by_cases hn : K.Nonempty
  · obtain ⟨p,hp',hm⟩ := hK.exists_isMinOn hn (fun q hq ↦ (cert q hq).2.continuousWithinAt)
    refine ⟨f p,(det_div_trace_bound (cert p hp').1).2.1,fun q hq ↦ ⟨(cert q hq).1,fun i ↦ ?_⟩⟩
    exact (isMinOn_iff.mp hm q hq).trans ((det_div_trace_bound (cert q hq).1).2.2 i)
  · exact ⟨1,zero_lt_one,fun q hq ↦ (hn ⟨q,hq⟩).elim⟩

private theorem derivative_bound {D : Set Z} {R : Z → Two} (hD : IsCompact D)
    (ha : AnalyticOnNhd ℝ R D) (m : ℕ) :
    ∃ M : ℝ, ∀ a ∈ D, ‖iteratedFDeriv ℝ m R a‖ ≤ M := by
  have hc : ContinuousOn (fun a ↦ ‖iteratedFDeriv ℝ m R a‖) D := by
    intro a h
    exact (((ha a h).contDiffAt (n := ω)).continuousAt_iteratedFDeriv
      (show (m : ℕ∞ω) ≤ ω by simp)).norm.continuousWithinAt
  obtain ⟨M,hM⟩ := hD.bddAbove_image hc
  exact ⟨M,fun a h ↦ hM (mem_image_of_mem _ h)⟩

/-- Compact-set version of the deterministic signed matrix expansions in Lemma A.3.
The scalar traces, F, and the signal Schur complement use a common signed interval.
Every fixed order of the two matrix remainders is bounded on the closed strip. -/
theorem compact_signed_schur_expansions {g k ρ : ℝ} {K : Set (ℝ × ℝ)}
    (hg : 0 < g) (hk : 0 < k) (hρ : 0 ≤ ρ) (hρ' : ρ < 1) (hK : IsCompact K)
    (hp : K ⊆ Ioi 0 ×ˢ Ioi 0) :
    ∃ (U : Set (ℝ × ℝ)) (h₀ c : ℝ) (X Y : (ℝ × ℝ) × ℝ → ℝ)
      (RF RS : (ℝ × ℝ) × ℝ → Two), IsOpen U ∧ K ⊆ U ∧ U ⊆ Ioi 0 ×ˢ Ioi 0 ∧
      0 < h₀ ∧ 0 < c ∧
      (∀ p ∈ K, ∃ hA : (boundarySchurCoefficient g k ρ p).PosDef,
        ∀ i, c ≤ hA.isHermitian.eigenvalues i) ∧
      (∀ a ∈ U ×ˢ Icc (-h₀) h₀, SignedTraceExpansionAt g k (signedEdgeDisplacement g k) X Y a ∧
        SignedMatrixExpansionAt g k ρ RF RS a) ∧
      ∀ m : ℕ, ∃ M : ℝ, ∀ a ∈ K ×ˢ Icc (-h₀) h₀,
        ‖iteratedFDeriv ℝ m RF a‖ ≤ M ∧ ‖iteratedFDeriv ℝ m RS a‖ ≤ M := by
  obtain ⟨X,Y,U,h₀,_,hu,hku,hup,h₀p,_,_,hs,_⟩ := compact_signed_trace_expansions hg hk hK hp
  obtain ⟨RF,RS,hm⟩ := lift_signed_trace_expansions_to_matrices ρ
    (D := U ×ˢ Icc (-h₀) h₀) hg hk (fun _ ha ↦ hup ha.1) hs
  obtain ⟨c,hc,hl⟩ := compact_boundarySchurCoefficient_lower_bound hg hk hρ hρ' hK hp
  refine ⟨U,h₀,c,X,Y,RF,RS,hu,hku,hup,h₀p,hc,hl,fun a ha ↦ ⟨hs a ha,hm a ha⟩,?_⟩
  intro m
  have hcomp := hK.prod (isCompact_Icc (a := -h₀) (b := h₀))
  have hstrip {a : Z} (ha : a ∈ K ×ˢ Icc (-h₀) h₀) : SignedMatrixExpansionAt g k ρ RF RS a :=
    hm a ⟨hku ha.1,ha.2⟩
  obtain ⟨mf,hf⟩ := derivative_bound hcomp (fun _ ha ↦ (hstrip ha).analytic_bulk_remainder) m
  obtain ⟨ms,hs'⟩ := derivative_bound hcomp (fun _ ha ↦ (hstrip ha).analytic_schur_remainder) m
  exact ⟨max mf ms,fun a ha ↦ ⟨(hf a ha).trans (le_max_left _ _),(hs' a ha).trans (le_max_right _ _)⟩⟩

end Papers.arxiv_2612_50207.SphericalDesign
