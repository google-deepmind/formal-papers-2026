/-
Copyright (c) 2026 Haris Mekic. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Haris Mekic
-/
module

public import Papers.zk_goldilocks_poseidon2_fri.GoldilocksField
public import Papers.zk_goldilocks_poseidon2_fri.Poseidon2Permutation

/-!
# ZK-STARK FRI 2-to-1 Folding over `Fp2`, Domain-Bound Verification, and Merkle Collision Extraction

Clean-room Lean 4.36.0 formalization over `Fp2 = F_{pGl}[u]/(u^2 - 7)` and canonical `GlElem`:
- Polynomials, evaluation, even/odd decomposition, and folding challenges `beta : Fp2`
  (`|Fp2| = pGl^2 > 2^127`).
- Bit-reversed radix-2 coset evaluation domain `friCosetPoint` (`x, -x, x^2`), paired index binding
  (`leafIdxPos ≠ leafIdxNeg`), and lockstep Merkle path consistency (`friMerklePathConsistent`).
- Elimination of unconstrained external `xInv` (`2026/3184` LACUNA fix): canonical
  `friVerifyFoldStep` computes `GlElem.inv x` and enforces `x ≠ GlElem.zero`, while
  `friVerifyFoldStepWithHint` enforces `x * xInv = 1`
  (`friVerifyFoldStepWithHint_rejects_bad_xInv`).
- Zero idealized hash-injectivity assumptions: constructive `Type`-valued Merkle collision
  extraction (`MerkleCollisionWitness`) across domain-separated leaf (`FRI2_LEA`) and
  `(height, nodeIdx)`-bound internal node (`FRI2_NOD`) hashes, allowing distinct equivocating
  Merkle paths.
- Final polynomial domain degree verification (`2026/2160`) and strict Johnson-bound scoping
  `delta < 1 - sqrt(rho)` (`IsJohnsonAdmissible`, `HasQuadraticFieldMargin`, `FriRbrState`).
-/

public section

namespace Papers.zk_goldilocks_poseidon2_fri

-- Local AC instances for `Fp2` (axiom profile strictly `{propext}`)
local instance : Std.Associative fp2Add := ⟨fp2Add_assoc⟩
local instance : Std.Commutative fp2Add := ⟨fp2Add_comm⟩
local instance : Std.Associative fp2Mul := ⟨fp2Mul_assoc⟩
local instance : Std.Commutative fp2Mul := ⟨fp2Mul_comm⟩

/-- Univariate polynomial over `Fp2 = F_{pGl}[u]/(u^2 - 7)` in little-endian coefficient order. -/
abbrev PolyFp2 := List Fp2

/-- Univariate polynomial over base Goldilocks `GlElem` in little-endian coefficient order. -/
abbrev PolyGl := List GlElem

/-- Lift a base-field polynomial `PolyGl` into `PolyFp2`. -/
@[expose] def polyLift (p : PolyGl) : PolyFp2 := p.map fp2Embed

/-- Horner evaluation of `f : PolyFp2` at `x ∈ Fp2`. -/
@[expose] def evalPolyFp2 : PolyFp2 → Fp2 → Fp2
  | [], _ => fp2Zero
  | c :: cs, x => fp2Add c (fp2Mul x (evalPolyFp2 cs x))

/-- Extract the `i`-th coefficient of `f : PolyFp2` (`fp2Zero` beyond length). -/
@[expose] def polyCoeffFp2 : PolyFp2 → Nat → Fp2
  | [], _ => fp2Zero
  | c :: _, 0 => c
  | _ :: cs, i + 1 => polyCoeffFp2 cs i

/-- Degree strictly less than `d` over `Fp2` (invariant under trailing zeros). -/
@[expose] def degLtFp2 (f : PolyFp2) (d : Nat) : Prop :=
  ∀ i : Nat, d ≤ i → polyCoeffFp2 f i = fp2Zero

/-- Pointwise polynomial addition over `Fp2`. -/
@[expose] def polyAddFp2 : PolyFp2 → PolyFp2 → PolyFp2
  | [], q => q
  | p, [] => p
  | a :: as, b :: bs => fp2Add a b :: polyAddFp2 as bs

/-- Scalar multiplication of a polynomial over `Fp2`. -/
@[expose] def polyScaleFp2 (c : Fp2) (p : PolyFp2) : PolyFp2 :=
  p.map (fp2Mul c)

/-- Even-indexed coefficients `f_even(Y) = ∑ c_{2k} Y^k`. -/
@[expose] def polyEvenFp2 : PolyFp2 → PolyFp2
  | [] => []
  | [c0] => [c0]
  | c0 :: _ :: rest => c0 :: polyEvenFp2 rest

/-- Odd-indexed coefficients `f_odd(Y) = ∑ c_{2k+1} Y^k`. -/
@[expose] def polyOddFp2 : PolyFp2 → PolyFp2
  | [] => []
  | [_] => []
  | _ :: c1 :: rest => c1 :: polyOddFp2 rest

/-- Algebraic 2-to-1 FRI polynomial folding: `f_fold(Y) = f_even(Y) + β * f_odd(Y)`. -/
@[expose] def polyFoldFp2 (f : PolyFp2) (beta : Fp2) : PolyFp2 :=
  polyAddFp2 (polyEvenFp2 f) (polyScaleFp2 beta (polyOddFp2 f))

/-- Multi-round `k`-step FRI polynomial folding across challenge sequence `betas : List Fp2`. -/
@[expose] def polyFoldRoundsFp2 (f : PolyFp2) : List Fp2 → PolyFp2
  | [] => f
  | beta :: rest => polyFoldRoundsFp2 (polyFoldFp2 f beta) rest

/-- Canonical FRI 2-to-1 evaluation folding operator at paired domain points `(x, -x)`.
    Computes `xInv := fp2Embed (GlElem.inv x)` internally (no unconstrained external `xInv`). -/
@[expose] def friFoldEval (fx fnegx : Fp2) (x : GlElem) (beta : Fp2) : Fp2 :=
  let xInv := fp2Embed (GlElem.inv x)
  let evenPart := fp2Mul fp2Inv2 (fp2Add fx fnegx)
  let oddPart := fp2Mul fp2Inv2 (fp2Mul xInv (fp2Sub fx fnegx))
  fp2Add evenPart (fp2Mul beta oddPart)

/-- Hint-parameterized FRI 2-to-1 evaluation folding operator
    (safe only when `x * xInv = 1` is enforced). -/
@[expose] def friFoldEvalWithInv (fx fnegx xInv beta : Fp2) : Fp2 :=
  let evenPart := fp2Mul fp2Inv2 (fp2Add fx fnegx)
  let oddPart := fp2Mul fp2Inv2 (fp2Mul xInv (fp2Sub fx fnegx))
  fp2Add evenPart (fp2Mul beta oddPart)

/-- Authenticated FRI Merkle path step carrying `(sib, isRight, height, nodeIdx)`. -/
structure FriMerkleStep where
  /-- Sibling 4-limb digest at this tree height. -/
  sib : Digest4
  /-- `true` if the current digest is the right child, `false` if left child. -/
  isRight : Bool
  /-- Domain-separated Merkle tree height bound into `Hnode`. -/
  height : GlElem
  /-- Domain-separated Merkle node index at `height` bound into `Hnode`. -/
  nodeIdx : GlElem
deriving DecidableEq, Repr

@[ext] theorem FriMerkleStep.ext {a b : FriMerkleStep}
    (h0 : a.sib = b.sib) (h1 : a.isRight = b.isRight)
    (h2 : a.height = b.height) (h3 : a.nodeIdx = b.nodeIdx) : a = b := by
  cases a; cases b; cases h0; cases h1; cases h2; cases h3; rfl

/-- Single Merkle authentication path step binding `(height, nodeIdx)`. -/
@[expose] def friMerkleStep
    (Hnode : GlElem → GlElem → Digest4 → Digest4 → Digest4)
    (cur : Digest4) (step : FriMerkleStep) : Digest4 :=
  if step.isRight then Hnode step.height step.nodeIdx step.sib cur
  else Hnode step.height step.nodeIdx cur step.sib

/-- Compute FRI Merkle root from a starting digest and authentication path. -/
@[expose] def friMerkleRoot
    (Hnode : GlElem → GlElem → Digest4 → Digest4 → Digest4)
    (cur : Digest4) : List FriMerkleStep → Digest4
  | [] => cur
  | step :: rest => friMerkleRoot Hnode (friMerkleStep Hnode cur step) rest

/-- Concrete Goldilocks Poseidon2 Merkle leaf hash (`FRI2_LEA`). -/
@[expose] def friPoseidon2Leaf (leafIdx : GlElem) (v : Fp2) : Digest4 :=
  friHashLeaf leafIdx v

/-- Concrete Goldilocks Poseidon2 Merkle internal node hash (`FRI2_NOD`, `(height, nodeIdx)`). -/
@[expose] def friPoseidon2Node (height nodeIdx : GlElem) (left right : Digest4) : Digest4 :=
  friHashNode height nodeIdx left right

/-- Verify a single FRI oracle evaluation leaf against a committed Merkle root. -/
@[expose] def friVerifyQuery
    (Hleaf : GlElem → Fp2 → Digest4)
    (Hnode : GlElem → GlElem → Digest4 → Digest4 → Digest4)
    (root : Digest4) (leafIdx : GlElem) (v : Fp2)
    (path : List FriMerkleStep) : Bool :=
  friMerkleRoot Hnode (Hleaf leafIdx v) path == root

/-- Tail-recursive `bits`-bit reversal accumulator. -/
@[expose] def bitRevAux : Nat → Nat → Nat → Nat
  | 0, _, acc => acc
  | n + 1, k, acc => bitRevAux n (k / 2) (2 * acc + k % 2)

/-- `bits`-bit reversal of index `k` for radix-2 FRI coset ordering. -/
@[expose] def bitRev (bits k : Nat) : Nat := bitRevAux bits k 0

theorem bitRevAux_eq (n k acc : Nat) :
    bitRevAux n k acc = acc * 2 ^ n + bitRev n k := by
  induction n generalizing k acc with
  | zero => simp [bitRevAux, bitRev]
  | succ m ih =>
    change bitRevAux m (k / 2) (2 * acc + k % 2) = acc * 2 ^ (m + 1) + bitRev (m + 1) k
    rw [ih (k / 2) (2 * acc + k % 2)]
    have h0 : bitRev (m + 1) k = bitRevAux m (k / 2) (2 * 0 + k % 2) := rfl
    rw [h0, ih (k / 2) (2 * 0 + k % 2)]
    have hpow : 2 ^ (m + 1) = 2 * 2 ^ m := by rw [Nat.pow_succ, Nat.mul_comm]
    have h1 : (2 * acc + k % 2) * 2 ^ m = acc * (2 * 2 ^ m) + k % 2 * 2 ^ m := by
      rw [Nat.add_mul, Nat.mul_comm 2 acc, Nat.mul_assoc]
    rw [hpow, h1, Nat.mul_zero, Nat.zero_add, Nat.add_assoc]

theorem bitRev_even (d i : Nat) : bitRev (d + 1) (2 * i) = bitRev d i := by
  change bitRevAux d ((2 * i) / 2) (2 * 0 + (2 * i) % 2) = bitRevAux d i 0
  have hdiv : (2 * i) / 2 = i := by omega
  have hmod : (2 * i) % 2 = 0 := by omega
  rw [hdiv, hmod]

theorem bitRev_odd (d i : Nat) : bitRev (d + 1) (2 * i + 1) = 2 ^ d + bitRev d i := by
  change bitRevAux d ((2 * i + 1) / 2) (2 * 0 + (2 * i + 1) % 2) = 2 ^ d + bitRev d i
  have hdiv : (2 * i + 1) / 2 = i := by omega
  have hmod : (2 * i + 1) % 2 = 1 := by omega
  rw [hdiv, hmod, Nat.mul_zero, Nat.zero_add, bitRevAux_eq, Nat.one_mul]

/-- Radix-2 bit-reversed FRI evaluation domain point
    `offset * omega_{2^domainLog2}^{bitRev domainLog2 idx}`. -/
@[expose] def friCosetPoint (offset : GlElem) (domainLog2 idx : Nat) : GlElem :=
  GlElem.mul offset (GlElem.pow (GlElem.twoAdicRoot domainLog2) (bitRev domainLog2 idx))

private theorem glElem_pow_add (a : GlElem) (e1 e2 : Nat) :
    GlElem.pow a (e1 + e2) = GlElem.mul (GlElem.pow a e1) (GlElem.pow a e2) :=
  GlElem.ext (glPow_add a.val e1 e2)

private theorem glElem_mul_pow (a b : GlElem) (e : Nat) :
    GlElem.pow (GlElem.mul a b) e = GlElem.mul (GlElem.pow a e) (GlElem.pow b e) :=
  GlElem.ext (glMul_pow a.val b.val e)

private theorem glElem_pow_ne_zero {a : GlElem} (ha : a ≠ GlElem.zero) (k : Nat) :
    GlElem.pow a k ≠ GlElem.zero := by
  induction k with
  | zero =>
    intro h
    have h1 : GlElem.pow a 0 = GlElem.one := by
      apply GlElem.ext; change glPow a.val 0 = 1; rw [glPow_eq_natPow_mod, Nat.pow_zero]; rfl
    rw [h1] at h
    exact absurd (congrArg GlElem.val h) (by decide)
  | succ m ih =>
    intro h
    have hadd : GlElem.pow a (m + 1) = GlElem.mul (GlElem.pow a m) a := by
      rw [glElem_pow_add]
      congr 1
      apply GlElem.ext; change glPow a.val 1 =
        a.val; rw [glPow_eq_natPow_mod, Nat.pow_one, Nat.mod_eq_of_lt a.isLt]
    rw [hadd] at h
    rcases (GlElem.mul_eq_zero_iff _ _).mp h with hm | ha0
    · exact ih hm
    · exact ha ha0

theorem twoAdicRoot_sq (d : Nat) (hd : d + 1 ≤ 32) :
    GlElem.mul (GlElem.twoAdicRoot (d + 1)) (GlElem.twoAdicRoot (d + 1)) =
      GlElem.twoAdicRoot d := by
  apply GlElem.ext
  change glMul (twoAdicRoot (d + 1)) (twoAdicRoot (d + 1)) = twoAdicRoot d
  unfold twoAdicRoot
  rw [← glPow_add]
  have hadd : 2 ^ (32 - (d + 1)) + 2 ^ (32 - (d + 1)) = 2 ^ (32 - d) := by
    have hs : 32 - d = (32 - (d + 1)) + 1 := by omega
    rw [hs, Nat.pow_succ]
    omega
  rw [hadd]

theorem friCosetPoint_ne_zero (offset : GlElem) (hoff : offset ≠ GlElem.zero)
    (d idx : Nat) (hd : d ≤ 32) :
    friCosetPoint offset d idx ≠ GlElem.zero := by
  have hw_nz : GlElem.twoAdicRoot d ≠ GlElem.zero := by
    intro hw0
    have hpow := GlElem.twoAdicRoot_pow_eq_one d hd
    rw [hw0] at hpow
    have hz : GlElem.pow GlElem.zero (2 ^ d) = GlElem.zero := by
      apply GlElem.ext
      change glPow 0 (2 ^ d) = 0
      rw [glPow_eq_natPow_mod]
      have hpos : 0 < 2 ^ d := Nat.pow_pos (by decide)
      have hnz : 2 ^ d ≠ 0 := Nat.ne_of_gt hpos
      rcases Nat.exists_eq_succ_of_ne_zero hnz with ⟨m, hm⟩
      rw [hm, Nat.zero_pow (Nat.succ_pos m)]
      rfl
    rw [hz] at hpow
    exact absurd (congrArg GlElem.val hpow) (by decide)
  unfold friCosetPoint
  intro h
  rcases (GlElem.mul_eq_zero_iff _ _).mp h with ho | hp
  · exact hoff ho
  · exact glElem_pow_ne_zero hw_nz (bitRev d idx) hp

theorem friCosetPoint_pair_neg (offset : GlElem) (d i : Nat) (hd : d + 1 ≤ 32) :
    friCosetPoint offset (d + 1) (2 * i + 1) =
      GlElem.neg (friCosetPoint offset (d + 1) (2 * i)) := by
  unfold friCosetPoint
  rw [bitRev_odd, bitRev_even, glElem_pow_add]
  have hhalf := GlElem.twoAdicRoot_half_eq_neg_one (d + 1) (by omega) hd
  simp only [Nat.add_sub_cancel] at hhalf
  rw [hhalf]
  have hneg1 : GlElem.negOne = GlElem.neg GlElem.one := by decide
  rw [hneg1, GlElem.mul_neg_left, GlElem.mul_one_left, GlElem.mul_neg_right]

theorem friCosetPoint_pair_sq (offset : GlElem) (d i : Nat) (hd : d + 1 ≤ 32) :
    GlElem.mul (friCosetPoint offset (d + 1) (2 * i)) (friCosetPoint offset (d + 1) (2 * i)) =
    friCosetPoint (GlElem.mul offset offset) d i := by
  unfold friCosetPoint
  rw [bitRev_even]
  have hre :
      GlElem.mul (GlElem.mul offset (GlElem.pow (GlElem.twoAdicRoot (d + 1)) (bitRev d i)))
                 (GlElem.mul offset (GlElem.pow (GlElem.twoAdicRoot (d + 1)) (bitRev d i))) =
      GlElem.mul (GlElem.mul offset offset)
                 (GlElem.mul (GlElem.pow (GlElem.twoAdicRoot (d + 1)) (bitRev d i))
                             (GlElem.pow (GlElem.twoAdicRoot (d + 1)) (bitRev d i))) := by
    rw [GlElem.mul_assoc, ← GlElem.mul_assoc (GlElem.pow _ _) offset _,
        GlElem.mul_comm (GlElem.pow _ _) offset, GlElem.mul_assoc offset,
        ← GlElem.mul_assoc offset offset]
  rw [hre, ← glElem_mul_pow, twoAdicRoot_sq d hd]

/-- Lockstep Merkle authentication path consistency check binding depth, height,
    sibling direction `isRight`, and `nodeIdx` along the binary tree path. -/
@[expose] def friMerklePathConsistentAux (h curIdx : Nat) : Nat → List FriMerkleStep → Bool
  | 0, [] => true
  | rem + 1, step :: rest =>
      (step.height.val == h) &&
      (step.isRight == (curIdx % 2 == 1)) &&
      (step.nodeIdx.val == curIdx / 2) &&
      friMerklePathConsistentAux (h + 1) (curIdx / 2) rem rest
  | _, _ => false

/-- Merkle path consistency for leaf index `leafIdx` in a tree of depth `depth`. -/
@[expose] def friMerklePathConsistent (depth leafIdx : Nat) (path : List FriMerkleStep) : Bool :=
  friMerklePathConsistentAux 0 leafIdx depth path

theorem friMerklePathConsistentAux_length (h curIdx rem : Nat) (path : List FriMerkleStep)
    (hc : friMerklePathConsistentAux h curIdx rem path = true) :
    path.length = rem := by
  induction rem generalizing h curIdx path with
  | zero =>
    cases path with
    | nil => rfl
    | cons _ _ => simp [friMerklePathConsistentAux] at hc
  | succ m ih =>
    cases path with
    | nil => simp [friMerklePathConsistentAux] at hc
    | cons step rest =>
      simp only [friMerklePathConsistentAux, Bool.and_eq_true] at hc
      simp only [List.length_cons, ih (h + 1) (curIdx / 2) rest hc.2]

/-- Canonical FRI two-layer query verifier (`2026/3184` LACUNA-free + domain/index/path bound):
    enforces `1 ≤ domainLog2 ≤ 32`, `offset ≠ 0`, `pairIdx < 2^(domainLog2 - 1)`,
    distinct paired indices `(2*pairIdx, 2*pairIdx+1, pairIdx)`, coset domain membership
    `x = friCosetPoint offset domainLog2 (2 * pairIdx)`, `x ≠ 0`, lockstep Merkle path
    consistency, authenticated `(f(x), f(-x), f_next)` openings, and `fnext = friFoldEval`. -/
@[expose] def friVerifyFoldStep
    (Hleaf : GlElem → Fp2 → Digest4)
    (Hnode : GlElem → GlElem → Digest4 → Digest4 → Digest4)
    (rootCur rootNext : Digest4) (offset : GlElem) (domainLog2 pairIdx : Nat)
    (fx fnegx fnext : Fp2) (x : GlElem) (beta : Fp2)
    (leafIdxPos leafIdxNeg leafIdxNext : GlElem)
    (pathPos pathNeg pathNext : List FriMerkleStep) : Bool :=
  (1 <= domainLog2) && (domainLog2 <= 32) &&
  (offset != GlElem.zero) &&
  (pairIdx < 2 ^ (domainLog2 - 1)) &&
  (leafIdxPos.val == 2 * pairIdx) &&
  (leafIdxNeg.val == 2 * pairIdx + 1) &&
  (leafIdxNext.val == pairIdx) &&
  (leafIdxPos != leafIdxNeg) &&
  (x != GlElem.zero) &&
  (x == friCosetPoint offset domainLog2 (2 * pairIdx)) &&
  friMerklePathConsistent domainLog2 (2 * pairIdx) pathPos &&
  friMerklePathConsistent domainLog2 (2 * pairIdx + 1) pathNeg &&
  friMerklePathConsistent (domainLog2 - 1) pairIdx pathNext &&
  friVerifyQuery Hleaf Hnode rootCur leafIdxPos fx pathPos &&
  friVerifyQuery Hleaf Hnode rootCur leafIdxNeg fnegx pathNeg &&
  friVerifyQuery Hleaf Hnode rootNext leafIdxNext fnext pathNext &&
  (fnext == friFoldEval fx fnegx x beta)

/-- Hinted FRI two-layer query verifier enforcing `(x ≠ 0) ∧ (x * xInv = 1)` (`2026/3184` fix)
    together with full coset domain, index, and Merkle path consistency binding. -/
@[expose] def friVerifyFoldStepWithHint
    (Hleaf : GlElem → Fp2 → Digest4)
    (Hnode : GlElem → GlElem → Digest4 → Digest4 → Digest4)
    (rootCur rootNext : Digest4) (offset : GlElem) (domainLog2 pairIdx : Nat)
    (fx fnegx fnext : Fp2) (x xInv : GlElem) (beta : Fp2)
    (leafIdxPos leafIdxNeg leafIdxNext : GlElem)
    (pathPos pathNeg pathNext : List FriMerkleStep) : Bool :=
  (1 <= domainLog2) && (domainLog2 <= 32) &&
  (offset != GlElem.zero) &&
  (pairIdx < 2 ^ (domainLog2 - 1)) &&
  (leafIdxPos.val == 2 * pairIdx) &&
  (leafIdxNeg.val == 2 * pairIdx + 1) &&
  (leafIdxNext.val == pairIdx) &&
  (leafIdxPos != leafIdxNeg) &&
  (x != GlElem.zero) &&
  (GlElem.mul x xInv == GlElem.one) &&
  (x == friCosetPoint offset domainLog2 (2 * pairIdx)) &&
  friMerklePathConsistent domainLog2 (2 * pairIdx) pathPos &&
  friMerklePathConsistent domainLog2 (2 * pairIdx + 1) pathNeg &&
  friMerklePathConsistent (domainLog2 - 1) pairIdx pathNext &&
  friVerifyQuery Hleaf Hnode rootCur leafIdxPos fx pathPos &&
  friVerifyQuery Hleaf Hnode rootCur leafIdxNeg fnegx pathNeg &&
  friVerifyQuery Hleaf Hnode rootNext leafIdxNext fnext pathNext &&
  (fnext == friFoldEvalWithInv fx fnegx (fp2Embed xInv) beta)

-- ============================================================================
-- Section 1: LACUNA (`2026/3184`), Index, Domain, and Path-Consistency Rejection Proofs
-- ============================================================================

theorem friVerifyFoldStep_rejects_zero_x
    (Hleaf : GlElem → Fp2 → Digest4)
    (Hnode : GlElem → GlElem → Digest4 → Digest4 → Digest4)
    (rootCur rootNext : Digest4) (offset : GlElem) (domainLog2 pairIdx : Nat)
    (fx fnegx fnext beta : Fp2)
    (leafIdxPos leafIdxNeg leafIdxNext : GlElem)
    (pathPos pathNeg pathNext : List FriMerkleStep) :
    friVerifyFoldStep Hleaf Hnode rootCur rootNext offset domainLog2 pairIdx
      fx fnegx fnext GlElem.zero beta leafIdxPos leafIdxNeg leafIdxNext pathPos pathNeg pathNext =
        false := by
  unfold friVerifyFoldStep
  have hz : (GlElem.zero != GlElem.zero) = false := by decide
  simp only [hz, Bool.and_false, Bool.false_and]

theorem friVerifyFoldStep_rejects_same_leafIdx
    (Hleaf : GlElem → Fp2 → Digest4)
    (Hnode : GlElem → GlElem → Digest4 → Digest4 → Digest4)
    (rootCur rootNext : Digest4) (offset : GlElem) (domainLog2 pairIdx : Nat)
    (fx fnegx fnext : Fp2) (x : GlElem) (beta : Fp2)
    (leafIdx leafIdxNext : GlElem)
    (pathPos pathNeg pathNext : List FriMerkleStep) :
    friVerifyFoldStep Hleaf Hnode rootCur rootNext offset domainLog2 pairIdx
      fx fnegx fnext x beta leafIdx leafIdx leafIdxNext pathPos pathNeg pathNext = false := by
  unfold friVerifyFoldStep
  have hsame : (leafIdx != leafIdx) = false :=
    Bool.eq_false_iff.mpr (fun h => bne_iff_ne.mp h rfl)
  simp only [hsame, Bool.and_false, Bool.false_and]

theorem friVerifyFoldStep_rejects_off_domain_x
    (Hleaf : GlElem → Fp2 → Digest4)
    (Hnode : GlElem → GlElem → Digest4 → Digest4 → Digest4)
    (rootCur rootNext : Digest4) (offset : GlElem) (domainLog2 pairIdx : Nat)
    (fx fnegx fnext : Fp2) (x : GlElem) (beta : Fp2)
    (leafIdxPos leafIdxNeg leafIdxNext : GlElem)
    (pathPos pathNeg pathNext : List FriMerkleStep)
    (hoff : x ≠ friCosetPoint offset domainLog2 (2 * pairIdx)) :
    friVerifyFoldStep Hleaf Hnode rootCur rootNext offset domainLog2 pairIdx
      fx fnegx fnext x beta leafIdxPos leafIdxNeg leafIdxNext pathPos pathNeg pathNext = false := by
  unfold friVerifyFoldStep
  have hneq : (x == friCosetPoint offset domainLog2 (2 * pairIdx)) = false := beq_false_of_ne hoff
  simp only [hneq, Bool.and_false, Bool.false_and]

theorem friVerifyFoldStep_rejects_inconsistent_path
    (Hleaf : GlElem → Fp2 → Digest4)
    (Hnode : GlElem → GlElem → Digest4 → Digest4 → Digest4)
    (rootCur rootNext : Digest4) (offset : GlElem) (domainLog2 pairIdx : Nat)
    (fx fnegx fnext : Fp2) (x : GlElem) (beta : Fp2)
    (leafIdxPos leafIdxNeg leafIdxNext : GlElem)
    (pathPos pathNeg pathNext : List FriMerkleStep)
    (hbad :
      friMerklePathConsistent domainLog2 (2 * pairIdx) pathPos = false ∨
      friMerklePathConsistent domainLog2 (2 * pairIdx + 1) pathNeg = false ∨
      friMerklePathConsistent (domainLog2 - 1) pairIdx pathNext = false) :
    friVerifyFoldStep Hleaf Hnode rootCur rootNext offset domainLog2 pairIdx
      fx fnegx fnext x beta leafIdxPos leafIdxNeg leafIdxNext pathPos pathNeg pathNext = false := by
  unfold friVerifyFoldStep
  rcases hbad with h1 | h2 | h3
  · simp only [h1, Bool.and_false, Bool.false_and]
  · simp only [h2, Bool.and_false, Bool.false_and]
  · simp only [h3, Bool.and_false, Bool.false_and]

theorem friVerifyFoldStepWithHint_rejects_bad_xInv
    (Hleaf : GlElem → Fp2 → Digest4)
    (Hnode : GlElem → GlElem → Digest4 → Digest4 → Digest4)
    (rootCur rootNext : Digest4) (offset : GlElem) (domainLog2 pairIdx : Nat)
    (fx fnegx fnext : Fp2) (x xInvBad : GlElem) (beta : Fp2)
    (leafIdxPos leafIdxNeg leafIdxNext : GlElem)
    (pathPos pathNeg pathNext : List FriMerkleStep)
    (hbad : GlElem.mul x xInvBad ≠ GlElem.one) :
    friVerifyFoldStepWithHint Hleaf Hnode rootCur rootNext offset domainLog2 pairIdx
      fx fnegx fnext x xInvBad beta leafIdxPos leafIdxNeg leafIdxNext pathPos pathNeg pathNext =
        false := by
  unfold friVerifyFoldStepWithHint
  have hneq : (GlElem.mul x xInvBad == GlElem.one) = false := beq_false_of_ne hbad
  simp only [hneq, Bool.and_false, Bool.false_and]

theorem friVerifyFoldStepWithHint_eq_canonical
    (Hleaf : GlElem → Fp2 → Digest4)
    (Hnode : GlElem → GlElem → Digest4 → Digest4 → Digest4)
    (rootCur rootNext : Digest4) (offset : GlElem) (domainLog2 pairIdx : Nat)
    (fx fnegx fnext : Fp2) (x xInv : GlElem) (beta : Fp2)
    (leafIdxPos leafIdxNeg leafIdxNext : GlElem)
    (pathPos pathNeg pathNext : List FriMerkleStep)
    (hx : x ≠ GlElem.zero) (hinv : GlElem.mul x xInv = GlElem.one) :
    friVerifyFoldStepWithHint Hleaf Hnode rootCur rootNext offset domainLog2 pairIdx
      fx fnegx fnext x xInv beta leafIdxPos leafIdxNeg leafIdxNext pathPos pathNeg pathNext =
    friVerifyFoldStep Hleaf Hnode rootCur rootNext offset domainLog2 pairIdx
      fx fnegx fnext x beta leafIdxPos leafIdxNeg leafIdxNext pathPos pathNeg pathNext := by
  have hxinv_eq : xInv = GlElem.inv x := by
    have h1 : GlElem.mul x xInv = GlElem.mul x (GlElem.inv x) := by
      rw [hinv, GlElem.mul_inv_right x hx]
    exact GlElem.mul_cancel_left x xInv (GlElem.inv x) hx h1
  subst hxinv_eq
  unfold friVerifyFoldStepWithHint friVerifyFoldStep friFoldEvalWithInv friFoldEval
  have htrue : (GlElem.mul x (GlElem.inv x) == GlElem.one) = true := beq_iff_eq.mpr hinv
  rw [htrue, Bool.and_true]

-- ============================================================================
-- Section 2: `Fp2` Polynomial Evaluation, Even/Odd Split & 2-Point Interpolation
-- ============================================================================

theorem evalPolyFp2_nil (x : Fp2) : evalPolyFp2 [] x = fp2Zero := rfl

theorem evalPolyFp2_cons (c : Fp2) (cs : PolyFp2) (x : Fp2) :
    evalPolyFp2 (c :: cs) x = fp2Add c (fp2Mul x (evalPolyFp2 cs x)) := rfl

theorem evalPolyFp2_singleton (c x : Fp2) : evalPolyFp2 [c] x = c := by
  simp only [evalPolyFp2, fp2Mul_zero_right, fp2Add_zero_right]

theorem evalPolyFp2_add (p q : PolyFp2) (x : Fp2) :
    evalPolyFp2 (polyAddFp2 p q) x = fp2Add (evalPolyFp2 p x) (evalPolyFp2 q x) := by
  induction p generalizing q with
  | nil =>
    simp only [polyAddFp2, evalPolyFp2, fp2Add_zero_left]
  | cons a as ih =>
    cases q with
    | nil =>
      simp only [polyAddFp2, evalPolyFp2, fp2Add_zero_right]
    | cons b bs =>
      simp only [polyAddFp2, evalPolyFp2]
      rw [ih bs, fp2Mul_add_left]
      ac_rfl

theorem evalPolyFp2_scale (c : Fp2) (p : PolyFp2) (x : Fp2) :
    evalPolyFp2 (polyScaleFp2 c p) x = fp2Mul c (evalPolyFp2 p x) := by
  induction p with
  | nil => simp [polyScaleFp2, evalPolyFp2, fp2Mul_zero_right]
  | cons a as ih =>
    simp only [polyScaleFp2, List.map, evalPolyFp2] at ih ⊢
    rw [ih, fp2Mul_add_left]
    have hcomm : fp2Mul x (fp2Mul c (evalPolyFp2 as x)) =
      fp2Mul c (fp2Mul x (evalPolyFp2 as x)) := by
      ac_rfl
    rw [hcomm]

/-- Exact even/odd polynomial decomposition over `Fp2`: `f(x) = f_even(x^2) + x * f_odd(x^2)`. -/
theorem evalPolyFp2_even_odd_split (f : PolyFp2) (x : Fp2) :
    evalPolyFp2 f x =
    fp2Add (evalPolyFp2 (polyEvenFp2 f) (fp2Mul x x))
           (fp2Mul x (evalPolyFp2 (polyOddFp2 f) (fp2Mul x x))) := by
  match f with
  | [] =>
    simp only [polyEvenFp2, polyOddFp2, evalPolyFp2, fp2Mul_zero_right, fp2Add_zero_right]
  | [c0] =>
    simp only [polyEvenFp2, polyOddFp2, evalPolyFp2, fp2Mul_zero_right, fp2Add_zero_right]
  | c0 :: c1 :: rest =>
    have ih := evalPolyFp2_even_odd_split rest x
    simp only [polyEvenFp2, polyOddFp2, evalPolyFp2]
    rw [ih, fp2Mul_add_left, fp2Mul_add_left, fp2Mul_add_left, fp2Mul_add_left x c1]
    ac_rfl

/-- Evaluation at `-x` flips the odd branch sign while preserving `x^2`:
    `f(-x) = f_even(x^2) - x * f_odd(x^2)`. -/
theorem evalPolyFp2_even_odd_split_neg (f : PolyFp2) (x : Fp2) :
    evalPolyFp2 f (fp2Neg x) =
    fp2Sub (evalPolyFp2 (polyEvenFp2 f) (fp2Mul x x))
           (fp2Mul x (evalPolyFp2 (polyOddFp2 f) (fp2Mul x x))) := by
  have hsq : fp2Mul (fp2Neg x) (fp2Neg x) = fp2Mul x x := by
    rw [fp2Mul_neg_left, fp2Mul_neg_right, fp2Neg_neg]
  rw [evalPolyFp2_even_odd_split f (fp2Neg x), hsq, fp2Mul_neg_left, fp2Sub_eq_add_neg]

/-- Exact 2-point even-branch recovery over `Fp2`. -/
theorem fri_two_point_even_recovery (f : PolyFp2) (x : Fp2) :
    fp2Mul fp2Inv2 (fp2Add (evalPolyFp2 f x) (evalPolyFp2 f (fp2Neg x))) =
    evalPolyFp2 (polyEvenFp2 f) (fp2Mul x x) := by
  rw [evalPolyFp2_even_odd_split, evalPolyFp2_even_odd_split_neg]
  let E := evalPolyFp2 (polyEvenFp2 f) (fp2Mul x x)
  let O := fp2Mul x (evalPolyFp2 (polyOddFp2 f) (fp2Mul x x))
  have hsum : fp2Add (fp2Add E O) (fp2Sub E O) = fp2Mul fp2Two E := by
    rw [fp2Sub_eq_add_neg, fp2Add_assoc E O (fp2Add E (fp2Neg O)),
        ← fp2Add_assoc O E (fp2Neg O), fp2Add_comm O E,
        fp2Add_assoc E O (fp2Neg O), fp2Add_neg_right, fp2Add_zero_right,
        fp2Add_self_eq_mul_two]
  rw [hsum, fp2Mul_inv2_two]

/-- Exact 2-point odd-branch recovery over `Fp2` for any nonzero domain point `x : GlElem`. -/
theorem fri_two_point_odd_recovery (f : PolyFp2) (x : GlElem) (hx : x ≠ GlElem.zero) :
    fp2Mul fp2Inv2
      (fp2Mul (fp2Embed (GlElem.inv x))
        (fp2Sub (evalPolyFp2 f (fp2Embed x)) (evalPolyFp2 f (fp2Neg (fp2Embed x))))) =
    evalPolyFp2 (polyOddFp2 f) (fp2Mul (fp2Embed x) (fp2Embed x)) := by
  rw [evalPolyFp2_even_odd_split, evalPolyFp2_even_odd_split_neg]
  let E := evalPolyFp2 (polyEvenFp2 f) (fp2Mul (fp2Embed x) (fp2Embed x))
  let O := evalPolyFp2 (polyOddFp2 f) (fp2Mul (fp2Embed x) (fp2Embed x))
  let xe := fp2Embed x
  have hdiff : fp2Sub (fp2Add E (fp2Mul xe O)) (fp2Sub E (fp2Mul xe O)) =
      fp2Mul fp2Two (fp2Mul xe O) := by
    rw [fp2Sub_eq_add_neg, fp2Sub_eq_add_neg]
    have hneg_sub : fp2Neg (fp2Add E (fp2Neg (fp2Mul xe O))) = fp2Add (fp2Neg E) (fp2Mul xe O) := by
      have hc : fp2Add (fp2Add E (fp2Neg (fp2Mul xe O))) (fp2Add (fp2Neg E) (fp2Mul xe O)) =
        fp2Zero := by
        calc _ = fp2Add (fp2Add E (fp2Neg E)) (fp2Add (fp2Neg (fp2Mul xe O)) (fp2Mul xe O)) := by
              ac_rfl
          _ = fp2Zero := by rw [fp2Add_neg_right, fp2Add_neg_left, fp2Add_zero_left]
      have h1 : fp2Add (fp2Neg (fp2Add E (fp2Neg (fp2Mul xe O))))
          (fp2Add (fp2Add E (fp2Neg (fp2Mul xe O))) (fp2Add (fp2Neg E) (fp2Mul xe O))) =
          fp2Neg (fp2Add E (fp2Neg (fp2Mul xe O))) := by rw [hc, fp2Add_zero_right]
      rw [← fp2Add_assoc, fp2Add_neg_left, fp2Add_zero_left] at h1
      exact h1.symm
    rw [hneg_sub]
    calc fp2Add (fp2Add E (fp2Mul xe O)) (fp2Add (fp2Neg E) (fp2Mul xe O))
      _ = fp2Add (fp2Add E (fp2Neg E)) (fp2Add (fp2Mul xe O) (fp2Mul xe O)) := by ac_rfl
      _ = fp2Mul fp2Two (fp2Mul xe O) := by
          rw [fp2Add_neg_right, fp2Add_zero_left, fp2Add_self_eq_mul_two]
  have hinv_x : fp2Mul (fp2Embed (GlElem.inv x)) xe = fp2One := by
    dsimp only [xe]
    rw [← fp2Embed_mul, GlElem.mul_inv_left x hx]
    rfl
  rw [hdiff]
  calc fp2Mul fp2Inv2 (fp2Mul (fp2Embed (GlElem.inv x)) (fp2Mul fp2Two (fp2Mul xe O)))
    _ = fp2Mul fp2Inv2 (fp2Mul fp2Two (fp2Mul (fp2Mul (fp2Embed (GlElem.inv x)) xe) O)) := by ac_rfl
    _ = O := by rw [hinv_x, fp2Mul_one_left, fp2Mul_inv2_two]

-- ============================================================================
-- Section 3: Exact FRI Folding Soundness & Degree Halving over `Fp2`
-- ============================================================================

/-- **Core FRI Folding Identity over `Fp2`**: for every polynomial `f : PolyFp2`, nonzero domain
    element `x : GlElem`, and challenge `beta : Fp2`:
    `friFoldEval (f(x)) (f(-x)) x beta = (polyFoldFp2 f beta)(x^2)`. -/
theorem friFoldEval_eq_polyFold_eval (f : PolyFp2) (x : GlElem) (hx : x ≠
    GlElem.zero) (beta : Fp2) :
    friFoldEval (evalPolyFp2 f (fp2Embed x)) (evalPolyFp2 f (fp2Neg (fp2Embed x))) x beta =
    evalPolyFp2 (polyFoldFp2 f beta) (fp2Mul (fp2Embed x) (fp2Embed x)) := by
  unfold friFoldEval polyFoldFp2
  dsimp only
  rw [evalPolyFp2_add, evalPolyFp2_scale,
      fri_two_point_even_recovery f (fp2Embed x),
      fri_two_point_odd_recovery f x hx]

theorem polyCoeffFp2_add (p q : PolyFp2) (i : Nat) :
    polyCoeffFp2 (polyAddFp2 p q) i = fp2Add (polyCoeffFp2 p i) (polyCoeffFp2 q i) := by
  induction p generalizing q i with
  | nil =>
    simp only [polyAddFp2, polyCoeffFp2, fp2Add_zero_left]
  | cons a as ih =>
    cases q with
    | nil =>
      simp only [polyAddFp2, polyCoeffFp2, fp2Add_zero_right]
    | cons b bs =>
      cases i with
      | zero => simp [polyAddFp2, polyCoeffFp2]
      | succ k => simp [polyAddFp2, polyCoeffFp2, ih]

theorem polyCoeffFp2_scale (c : Fp2) (p : PolyFp2) (i : Nat) :
    polyCoeffFp2 (polyScaleFp2 c p) i = fp2Mul c (polyCoeffFp2 p i) := by
  induction p generalizing i with
  | nil => simp [polyScaleFp2, polyCoeffFp2, fp2Mul_zero_right]
  | cons a as ih =>
    cases i with
    | zero => simp [polyScaleFp2, polyCoeffFp2]
    | succ k =>
      change polyCoeffFp2 (polyScaleFp2 c as) k = fp2Mul c (polyCoeffFp2 as k)
      exact ih k

theorem polyCoeffFp2_even (f : PolyFp2) (k : Nat) :
    polyCoeffFp2 (polyEvenFp2 f) k = polyCoeffFp2 f (2 * k) := by
  match f, k with
  | [], _ => rfl
  | [_], 0 => rfl
  | [_], k + 1 =>
    rw [show 2 * (k + 1) = (2 * k + 1) + 1 by omega]; rfl
  | _ :: _ :: _, 0 => rfl
  | _ :: _ :: rest, k + 1 =>
    have ih := polyCoeffFp2_even rest k
    have hidx : 2 * (k + 1) = (2 * k + 1) + 1 := by omega
    rw [hidx]
    exact ih

theorem polyCoeffFp2_odd (f : PolyFp2) (k : Nat) :
    polyCoeffFp2 (polyOddFp2 f) k = polyCoeffFp2 f (2 * k + 1) := by
  match f, k with
  | [], _ => rfl
  | [_], _ => simp [polyOddFp2, polyCoeffFp2]
  | _ :: _ :: _, 0 => rfl
  | _ :: _ :: rest, k + 1 =>
    have ih := polyCoeffFp2_odd rest k
    have hidx : 2 * (k + 1) + 1 = (2 * k + 1 + 1) + 1 := by omega
    rw [hidx]
    exact ih

theorem degLtFp2_add {p q : PolyFp2} {d : Nat}
    (hp : degLtFp2 p d) (hq : degLtFp2 q d) : degLtFp2 (polyAddFp2 p q) d := by
  intro i hi
  rw [polyCoeffFp2_add, hp i hi, hq i hi, fp2Add_zero_left]

theorem degLtFp2_scale (c : Fp2) {p : PolyFp2} {d : Nat}
    (hp : degLtFp2 p d) : degLtFp2 (polyScaleFp2 c p) d := by
  intro i hi
  rw [polyCoeffFp2_scale, hp i hi, fp2Mul_zero_right]

theorem polyEvenFp2_degLt {f : PolyFp2} {d : Nat} (hf : degLtFp2 f (2 * d)) :
    degLtFp2 (polyEvenFp2 f) d := by
  intro k hk
  rw [polyCoeffFp2_even]
  exact hf (2 * k) (by omega)

theorem polyOddFp2_degLt {f : PolyFp2} {d : Nat} (hf : degLtFp2 f (2 * d)) :
    degLtFp2 (polyOddFp2 f) d := by
  intro k hk
  rw [polyCoeffFp2_odd]
  exact hf (2 * k + 1) (by omega)

/-- Degree-halving theorem over `Fp2`: if `deg(f) < 2*d`, then `deg(polyFoldFp2 f beta) < d`. -/
theorem polyFoldFp2_degLt_halving (f : PolyFp2) (d : Nat) (beta : Fp2)
    (hf : degLtFp2 f (2 * d)) : degLtFp2 (polyFoldFp2 f beta) d := by
  unfold polyFoldFp2
  exact degLtFp2_add (polyEvenFp2_degLt hf) (degLtFp2_scale beta (polyOddFp2_degLt hf))

theorem polyFoldRoundsFp2_to_constant (f : PolyFp2) (betas : List Fp2)
    (hf : degLtFp2 f (2 ^ betas.length)) :
    degLtFp2 (polyFoldRoundsFp2 f betas) 1 := by
  induction betas generalizing f with
  | nil =>
    simpa [polyFoldRoundsFp2] using hf
  | cons beta rest ih =>
    simp only [List.length_cons, polyFoldRoundsFp2] at hf ⊢
    have hpow : 2 ^ (rest.length + 1) = 2 * 2 ^ rest.length := by
      rw [Nat.pow_succ, Nat.mul_comm]
    rw [hpow] at hf
    exact ih (polyFoldFp2 f beta) (polyFoldFp2_degLt_halving f (2 ^ rest.length) beta hf)

theorem degLtFp2_one_eval_constant (f : PolyFp2) (hf : degLtFp2 f 1) (x y : Fp2) :
    evalPolyFp2 f x = evalPolyFp2 f y := by
  have hzero : ∀ g : PolyFp2, degLtFp2 g 0 → ∀ z : Fp2, evalPolyFp2 g z = fp2Zero := by
    intro g hg z
    induction g with
    | nil => rfl
    | cons a as ih =>
      simp only [evalPolyFp2]
      have ha0 : a = fp2Zero := hg 0 (Nat.zero_le 0)
      have has0 : degLtFp2 as 0 := fun i _ => hg (i + 1) (Nat.zero_le _)
      rw [ha0, ih has0, fp2Mul_zero_right, fp2Add_zero_left]
  cases f with
  | nil => rfl
  | cons c cs =>
    simp only [evalPolyFp2]
    have hcs : degLtFp2 cs 0 := fun i _ => hf (i + 1) (by omega)
    rw [hzero cs hcs x, hzero cs hcs y, fp2Mul_zero_right, fp2Mul_zero_right]

-- ============================================================================
-- Section 4: Final Polynomial Domain Check (`2026/2160`) & Johnson Scope (`2020/654`)
-- ============================================================================

/-- Final low-degree polynomial verification against domain evaluations (`2026/2160`). -/
@[expose] def friVerifyFinalPoly (domain : List GlElem) (finalPoly : PolyFp2)
    (dFinal : Nat) (evals : List Fp2) : Bool :=
  (finalPoly.length ≤ dFinal) && (evals == domain.map (fun x => evalPolyFp2 finalPoly (fp2Embed x)))

private theorem polyCoeffFp2_ge_length (f : PolyFp2) (i : Nat) (hi : f.length ≤ i) :
    polyCoeffFp2 f i = fp2Zero := by
  induction f generalizing i with
  | nil => rfl
  | cons _ cs ih =>
    cases i with
    | zero => simp at hi
    | succ k => exact ih k (Nat.succ_le_succ_iff.mp hi)

theorem friVerifyFinalPoly_implies_degLt (domain : List GlElem) (finalPoly : PolyFp2)
    (dFinal : Nat) (evals : List Fp2)
    (hok : friVerifyFinalPoly domain finalPoly dFinal evals = true) :
    degLtFp2 finalPoly dFinal ∧
    evals = domain.map (fun x => evalPolyFp2 finalPoly (fp2Embed x)) := by
  unfold friVerifyFinalPoly at hok
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hok
  rcases hok with ⟨hlen, hevals⟩
  refine ⟨fun i hi => polyCoeffFp2_ge_length finalPoly i (Nat.le_trans hlen hi), hevals⟩

/-- Rational Johnson-bound admissibility predicate (`delta < 1 - sqrt(rho)`, `2020/654` Thms. 1.2,
    8.3). Excludes unproved capacity `1 - rho` and Elias-radius conjectures (`2604.09724v1`,
    `2026/532` App. A.5). -/
@[expose] def IsJohnsonAdmissible (deltaNum deltaDen rhoNum rhoDen : Nat) : Prop :=
  0 < deltaDen ∧ 0 < rhoDen ∧ deltaNum < deltaDen ∧ 0 < rhoNum ∧ rhoNum ≤ rhoDen ∧
  (deltaDen - deltaNum) * (deltaDen - deltaNum) * rhoDen > rhoNum * deltaDen * deltaDen

/-- Every Johnson-admissible proximity parameter is strictly below capacity `1 - rho`:
    `deltaNum / deltaDen < 1 - rhoNum / rhoDen`. -/
theorem johnson_strictly_below_capacity {deltaNum deltaDen rhoNum rhoDen : Nat}
    (h : IsJohnsonAdmissible deltaNum deltaDen rhoNum rhoDen) :
    deltaNum * rhoDen < (rhoDen - rhoNum) * deltaDen := by
  rcases h with ⟨_hd0, _hr0, _hlt, _, _hrle, hsq⟩
  have hle1 : deltaDen - deltaNum ≤ deltaDen := Nat.sub_le deltaDen deltaNum
  have hmul : (deltaDen - deltaNum) * (deltaDen - deltaNum) * rhoDen ≤
      deltaDen * (deltaDen - deltaNum) * rhoDen := by
    exact Nat.mul_le_mul_right rhoDen (Nat.mul_le_mul_right (deltaDen - deltaNum) hle1)
  have hgt : rhoNum * deltaDen * deltaDen < deltaDen * (deltaDen - deltaNum) * rhoDen :=
    Nat.lt_of_lt_of_le hsq hmul
  have hlin : rhoNum * deltaDen < (deltaDen - deltaNum) * rhoDen := by
    have hrearr : rhoNum * deltaDen * deltaDen < ((deltaDen - deltaNum) * rhoDen) * deltaDen := by
      have hcomm : deltaDen * (deltaDen - deltaNum) * rhoDen =
        ((deltaDen - deltaNum) * rhoDen) * deltaDen := by
        rw [Nat.mul_comm deltaDen (deltaDen -
          deltaNum), Nat.mul_assoc, Nat.mul_comm deltaDen rhoDen, ← Nat.mul_assoc]
      rw [← hcomm]
      exact hgt
    by_cases hlt_lin : rhoNum * deltaDen < (deltaDen - deltaNum) * rhoDen
    · exact hlt_lin
    · have hge : (deltaDen - deltaNum) * rhoDen ≤ rhoNum * deltaDen := Nat.le_of_not_lt hlt_lin
      have hbad : ((deltaDen - deltaNum) * rhoDen) * deltaDen ≤ rhoNum * deltaDen * deltaDen :=
        Nat.mul_le_mul_right deltaDen hge
      exact absurd hrearr (Nat.not_lt_of_ge hbad)
  have hsub1 : (deltaDen - deltaNum) * rhoDen = deltaDen * rhoDen - deltaNum * rhoDen :=
    Nat.sub_mul deltaDen deltaNum rhoDen
  rw [hsub1] at hlin
  have h2 : deltaNum * rhoDen + rhoNum * deltaDen < deltaDen * rhoDen := by
    rw [Nat.add_comm]
    exact Nat.add_lt_of_lt_sub hlin
  have hsub2 : (rhoDen - rhoNum) * deltaDen = rhoDen * deltaDen - rhoNum * deltaDen :=
    Nat.sub_mul rhoDen rhoNum deltaDen
  rw [hsub2, Nat.mul_comm rhoDen deltaDen]
  exact Nat.lt_sub_of_add_lt h2

/-- Quadratic extension field size margin `n^2 * 2^20 < |Fp2| = pGl^2` (`2020/654` Remark 1.2). -/
@[expose] def HasQuadraticFieldMargin (domainSize : Nat) : Prop :=
  domainSize * domainSize * (2 ^ 20) < pGl * pGl

/-- Concrete kernel proof that `Fp2` (`|Fp2| = pGl^2 > 2^127`) sustains FRI domain size `n = 2^30`
    with `> 2^47` statistical margin (`(2^30)^2 * 2^20 = 2^80 < pGl^2`). -/
theorem fp2_supports_domain_2pow30 : HasQuadraticFieldMargin (2 ^ 30) := by
  unfold HasQuadraticFieldMargin
  decide

/-- Deterministic FRI round-by-round (RBR) state record (`2026/2615` Def. 2.24). -/
structure FriRbrState where
  /-- Current folding round index. -/
  round : Nat
  /-- Base-2 log of current Reed-Solomon evaluation domain size. -/
  domainLog2 : Nat
  /-- Current polynomial degree bound `d`. -/
  degBound : Nat
  /-- Number of independent FRI query repetitions `kappa`. -/
  numQueries : Nat
  /-- Rate numerator (`rho = rhoNum / rhoDen`). -/
  rhoNum : Nat
  /-- Rate denominator. -/
  rhoDen : Nat
  /-- Proximity numerator (`delta = deltaNum / deltaDen`). -/
  deltaNum : Nat
  /-- Proximity denominator. -/
  deltaDen : Nat
deriving DecidableEq, Repr

/-- Valid Johnson-regime deterministic FRI RBR state invariant (`2026/2615` Def. 2.24),
    tying rate `rho = rhoNum / rhoDen` directly to `degBound / 2^domainLog2`. -/
@[expose] def friRbrStateValid (st : FriRbrState) : Prop :=
  0 < st.degBound ∧
  st.degBound < 2 ^ st.domainLog2 ∧
  0 < st.rhoNum ∧
  st.degBound * st.rhoDen ≤ (2 ^ st.domainLog2) * st.rhoNum ∧
  HasQuadraticFieldMargin (2 ^ st.domainLog2) ∧
  IsJohnsonAdmissible st.deltaNum st.deltaDen st.rhoNum st.rhoDen ∧
  0 < st.deltaNum ∧
  0 < st.numQueries

-- ============================================================================
-- Section 5: Constructive `Type`-Valued Merkle Collision Extraction (`2026/2615` Sec. 8.2)
-- ============================================================================

/-- Constructive leaf hash collision witness in `Type` for `Hleaf`. -/
structure LeafCollisionWitness (Hleaf : GlElem → Fp2 → Digest4) : Type where
  /-- First leaf index. -/
  idx1 : GlElem
  /-- Second leaf index. -/
  idx2 : GlElem
  /-- First leaf `Fp2` evaluation value. -/
  v1 : Fp2
  /-- Second leaf `Fp2` evaluation value. -/
  v2 : Fp2
  diff : idx1 ≠ idx2 ∨ v1 ≠ v2
  eqHash : Hleaf idx1 v1 = Hleaf idx2 v2

/-- Constructive internal node hash collision witness in `Type` for `Hnode` binding
    `(height, nodeIdx)`. -/
structure NodeCollisionWitness (Hnode : GlElem → GlElem → Digest4 → Digest4 → Digest4) : Type where
  /-- First internal node height. -/
  h1 : GlElem
  /-- Second internal node height. -/
  h2 : GlElem
  /-- First internal node index. -/
  idx1 : GlElem
  /-- Second internal node index. -/
  idx2 : GlElem
  /-- First left child digest. -/
  l1 : Digest4
  /-- Second left child digest. -/
  l2 : Digest4
  /-- First right child digest. -/
  r1 : Digest4
  /-- Second right child digest. -/
  r2 : Digest4
  diff : h1 ≠ h2 ∨ idx1 ≠ idx2 ∨ l1 ≠ l2 ∨ r1 ≠ r2
  eqHash : Hnode h1 idx1 l1 r1 = Hnode h2 idx2 l2 r2

/-- Constructive `Type`-valued sum witness of a leaf or internal-node hash collision. -/
inductive MerkleCollisionWitness
    (Hleaf : GlElem → Fp2 → Digest4)
    (Hnode : GlElem → GlElem → Digest4 → Digest4 → Digest4) : Type where
  | leaf : LeafCollisionWitness Hleaf → MerkleCollisionWitness Hleaf Hnode
  | node : NodeCollisionWitness Hnode → MerkleCollisionWitness Hleaf Hnode

theorem friMerkleRoot_append
    (Hnode : GlElem → GlElem → Digest4 → Digest4 → Digest4)
    (cur : Digest4) (p1 p2 : List FriMerkleStep) :
    friMerkleRoot Hnode cur (p1 ++ p2) =
    friMerkleRoot Hnode (friMerkleRoot Hnode cur p1) p2 := by
  induction p1 generalizing cur with
  | nil => rfl
  | cons step rest ih =>
    simp only [List.cons_append, friMerkleRoot]
    exact ih (friMerkleStep Hnode cur step)

theorem friVerifyQuery_iff
    (Hleaf : GlElem → Fp2 → Digest4)
    (Hnode : GlElem → GlElem → Digest4 → Digest4 → Digest4)
    (root : Digest4) (leafIdx : GlElem) (v : Fp2) (path : List FriMerkleStep) :
    friVerifyQuery Hleaf Hnode root leafIdx v path = true ↔
    friMerkleRoot Hnode (Hleaf leafIdx v) path = root := by
  unfold friVerifyQuery
  exact beq_iff_eq

/-- Computable `Type`-level internal-node collision extractor from two distinct starting digests
    colliding along the same Merkle path. -/
@[expose] def extractNodeCollisionFromEqualPaths
    (Hnode : GlElem → GlElem → Digest4 → Digest4 → Digest4) :
    (path : List FriMerkleStep) → (d1 d2 : Digest4) →
    d1 ≠ d2 →
    friMerkleRoot Hnode d1 path = friMerkleRoot Hnode d2 path →
    NodeCollisionWitness Hnode
  | [], _, _, hne, hcol => False.elim (hne hcol)
  | step :: rest, d1, d2, hne, hcol =>
      let d1' := friMerkleStep Hnode d1 step
      let d2' := friMerkleStep Hnode d2 step
      if hstep : d1' = d2' then
        match hright : step.isRight with
        | false =>
            have heq : Hnode step.height step.nodeIdx d1 step.sib =
                Hnode step.height step.nodeIdx d2 step.sib := by
              simpa [d1', d2', friMerkleStep, hright] using hstep
            ⟨step.height, step.height, step.nodeIdx, step.nodeIdx, d1, d2, step.sib, step.sib,
              Or.inr (Or.inr (Or.inl hne)), heq⟩
        | true =>
            have heq : Hnode step.height step.nodeIdx step.sib d1 =
                Hnode step.height step.nodeIdx step.sib d2 := by
              simpa [d1', d2', friMerkleStep, hright] using hstep
            ⟨step.height, step.height, step.nodeIdx, step.nodeIdx, step.sib, step.sib, d1, d2,
              Or.inr (Or.inr (Or.inr hne)), heq⟩
      else
        extractNodeCollisionFromEqualPaths Hnode rest d1' d2' hstep hcol

/-- Computable `Type`-level internal-node collision extractor across two ARBITRARY
    `friMerklePathConsistentAux`-valid paths `p1` and `p2` for the same `idx` and depth. -/
@[expose] def extractNodeCollisionFromTwoConsistentPaths
    (Hnode : GlElem → GlElem → Digest4 → Digest4 → Digest4)
    (h idx : Nat) :
    (rem : Nat) → (p1 p2 : List FriMerkleStep) → (d1 d2 : Digest4) →
    friMerklePathConsistentAux h idx rem p1 = true →
    friMerklePathConsistentAux h idx rem p2 = true →
    d1 ≠ d2 →
    friMerkleRoot Hnode d1 p1 = friMerkleRoot Hnode d2 p2 →
    NodeCollisionWitness Hnode
  | 0, [], [], _, _, _, _, hne, hcol =>
      False.elim (hne hcol)
  | rem' + 1, s1 :: r1, s2 :: r2, d1, d2, hc1, hc2, hne, hcol =>
      let hsplit1 := (Bool.and_eq_true _ _).mp hc1
      let hsplit2 := (Bool.and_eq_true _ _).mp hc2
      let hdir1 : s1.isRight = (idx % 2 == 1) := by
        have h1 := ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp hsplit1.1).1).2
        exact beq_iff_eq.mp h1
      let hdir2 : s2.isRight = (idx % 2 == 1) := by
        have h2 := ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp hsplit2.1).1).2
        exact beq_iff_eq.mp h2
      let d1' := friMerkleStep Hnode d1 s1
      let d2' := friMerkleStep Hnode d2 s2
      if hstep : d1' = d2' then
        match hright : s1.isRight with
        | false =>
            have hright2 : s2.isRight = false := hdir2.trans (hdir1.symm.trans hright)
            have heq : Hnode s1.height s1.nodeIdx d1 s1.sib =
                Hnode s2.height s2.nodeIdx d2 s2.sib := by
              simpa [d1', d2', friMerkleStep, hright, hright2] using hstep
            ⟨s1.height, s2.height, s1.nodeIdx, s2.nodeIdx, d1, d2, s1.sib, s2.sib,
              Or.inr (Or.inr (Or.inl hne)), heq⟩
        | true =>
            have hright2 : s2.isRight = true := hdir2.trans (hdir1.symm.trans hright)
            have heq : Hnode s1.height s1.nodeIdx s1.sib d1 =
                Hnode s2.height s2.nodeIdx s2.sib d2 := by
              simpa [d1', d2', friMerkleStep, hright, hright2] using hstep
            ⟨s1.height, s2.height, s1.nodeIdx, s2.nodeIdx, s1.sib, s2.sib, d1, d2,
              Or.inr (Or.inr (Or.inr hne)), heq⟩
      else
        extractNodeCollisionFromTwoConsistentPaths Hnode (h + 1) (idx / 2) rem' r1 r2 d1' d2'
          hsplit1.2 hsplit2.2 hstep hcol
  | 0, _ :: _, _, _, _, hc1, _, _, _ => False.elim (Bool.noConfusion hc1)
  | 0, _, _ :: _, _, _, _, hc2, _, _ => False.elim (Bool.noConfusion hc2)
  | _ + 1, [], _, _, _, hc1, _, _, _ => False.elim (Bool.noConfusion hc1)
  | _ + 1, _, [], _, _, _, hc2, _, _ => False.elim (Bool.noConfusion hc2)

/-- Computable `Type`-level internal-node collision extractor from sibling tampering along
    a path. -/
@[expose] def extractNodeCollisionFromSiblingTamper
    (Hnode : GlElem → GlElem → Digest4 → Digest4 → Digest4)
    (start : Digest4) (sib1 sib2 : Digest4) (isRight : Bool) (h idx : GlElem)
    (pre suf : List FriMerkleStep)
    (hne : sib1 ≠ sib2)
    (hcol :
      friMerkleRoot Hnode start (pre ++ ⟨sib1, isRight, h, idx⟩ :: suf) =
      friMerkleRoot Hnode start (pre ++ ⟨sib2, isRight, h, idx⟩ :: suf)) :
    NodeCollisionWitness Hnode :=
  let cur := friMerkleRoot Hnode start pre
  let step1 : FriMerkleStep := ⟨sib1, isRight, h, idx⟩
  let step2 : FriMerkleStep := ⟨sib2, isRight, h, idx⟩
  let d1 := friMerkleStep Hnode cur step1
  let d2 := friMerkleStep Hnode cur step2
  if hstep : d1 = d2 then
    match hright : isRight with
    | false =>
        have heq : Hnode h idx cur sib1 = Hnode h idx cur sib2 := by
          simpa [d1, d2, step1, step2, friMerkleStep, hright] using hstep
        ⟨h, h, idx, idx, cur, cur, sib1, sib2, Or.inr (Or.inr (Or.inr hne)), heq⟩
    | true =>
        have heq : Hnode h idx sib1 cur = Hnode h idx sib2 cur := by
          simpa [d1, d2, step1, step2, friMerkleStep, hright] using hstep
        ⟨h, h, idx, idx, sib1, sib2, cur, cur, Or.inr (Or.inr (Or.inl hne)), heq⟩
  else
    have hcol' : friMerkleRoot Hnode d1 suf = friMerkleRoot Hnode d2 suf := by
      have h' := hcol
      rw [friMerkleRoot_append, friMerkleRoot_append] at h'
      simpa [d1, d2, cur, step1, step2, friMerkleRoot] using h'
    extractNodeCollisionFromEqualPaths Hnode suf d1 d2 hstep hcol'

/-- Computable `Type`-level collision extractor for two accepted queries at the same `leafIdx`
    with distinct values `v1 ≠ v2` and potentially DIFFERENT consistent Merkle paths `p1`, `p2`. -/
@[expose] def extractQueryEquivocationCollision
    (Hleaf : GlElem → Fp2 → Digest4)
    (Hnode : GlElem → GlElem → Digest4 → Digest4 → Digest4)
    (root : Digest4) (leafIdx : GlElem) (depth : Nat) (v1 v2 : Fp2)
    (p1 p2 : List FriMerkleStep)
    (hvalid1 : friVerifyQuery Hleaf Hnode root leafIdx v1 p1 = true)
    (hvalid2 : friVerifyQuery Hleaf Hnode root leafIdx v2 p2 = true)
    (hc1 : friMerklePathConsistent depth leafIdx.val p1 = true)
    (hc2 : friMerklePathConsistent depth leafIdx.val p2 = true)
    (hne : v1 ≠ v2) :
    MerkleCollisionWitness Hleaf Hnode :=
  let hl1 := Hleaf leafIdx v1
  let hl2 := Hleaf leafIdx v2
  if heq : hl1 = hl2 then
    MerkleCollisionWitness.leaf ⟨leafIdx, leafIdx, v1, v2, Or.inr hne, heq⟩
  else
    have hr1 : friMerkleRoot Hnode hl1 p1 = root :=
      (friVerifyQuery_iff Hleaf Hnode root leafIdx v1 p1).mp hvalid1
    have hr2 : friMerkleRoot Hnode hl2 p2 = root :=
      (friVerifyQuery_iff Hleaf Hnode root leafIdx v2 p2).mp hvalid2
    MerkleCollisionWitness.node
      (extractNodeCollisionFromTwoConsistentPaths Hnode 0 leafIdx.val depth p1 p2 hl1 hl2
        hc1 hc2 heq (hr1.trans hr2.symm))

/-- Acceptance soundness for `friVerifyFoldStep`: proves all domain, index, path-consistency,
    Merkle authentication, and `Fp2` 2-to-1 fold equation invariants hold. -/
theorem friVerifyFoldStep_soundness
    (Hleaf : GlElem → Fp2 → Digest4)
    (Hnode : GlElem → GlElem → Digest4 → Digest4 → Digest4)
    (rootCur rootNext : Digest4) (offset : GlElem) (domainLog2 pairIdx : Nat)
    (fx fnegx fnext : Fp2) (x : GlElem) (beta : Fp2)
    (leafIdxPos leafIdxNeg leafIdxNext : GlElem)
    (pathPos pathNeg pathNext : List FriMerkleStep)
    (hvalid :
      friVerifyFoldStep Hleaf Hnode rootCur rootNext offset domainLog2 pairIdx
        fx fnegx fnext x beta leafIdxPos leafIdxNeg leafIdxNext pathPos pathNeg pathNext = true) :
    (1 ≤ domainLog2 ∧ domainLog2 ≤ 32 ∧ offset ≠ GlElem.zero ∧ pairIdx < 2 ^ (domainLog2 - 1)) ∧
    (leafIdxPos.val = 2 * pairIdx ∧ leafIdxNeg.val = 2 * pairIdx + 1 ∧
     leafIdxNext.val = pairIdx ∧ leafIdxPos ≠ leafIdxNeg) ∧
    (x ≠ GlElem.zero ∧ x = friCosetPoint offset domainLog2 (2 * pairIdx)) ∧
    (friMerklePathConsistent domainLog2 (2 * pairIdx) pathPos = true ∧
     friMerklePathConsistent domainLog2 (2 * pairIdx + 1) pathNeg = true ∧
     friMerklePathConsistent (domainLog2 - 1) pairIdx pathNext = true) ∧
    (friVerifyQuery Hleaf Hnode rootCur leafIdxPos fx pathPos = true ∧
     friVerifyQuery Hleaf Hnode rootCur leafIdxNeg fnegx pathNeg = true ∧
     friVerifyQuery Hleaf Hnode rootNext leafIdxNext fnext pathNext = true) ∧
    fnext = friFoldEval fx fnegx x beta := by
  unfold friVerifyFoldStep at hvalid
  simp only [Bool.and_eq_true] at hvalid
  rcases hvalid with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩, h11⟩, h12⟩,
    h13⟩, h14⟩, h15⟩, h16⟩, h17⟩
  refine ⟨⟨Nat.ble_eq.mp h1, Nat.ble_eq.mp h2, bne_iff_ne.mp h3, of_decide_eq_true h4⟩,
    ⟨beq_iff_eq.mp h5, beq_iff_eq.mp h6, beq_iff_eq.mp h7, bne_iff_ne.mp h8⟩,
    ⟨bne_iff_ne.mp h9, beq_iff_eq.mp h10⟩,
    ⟨h11, h12, h13⟩,
    ⟨h14, h15, h16⟩,
    beq_iff_eq.mp h17⟩

/-- **Computable `Type`-Level FRI Fold Equivocation Collision Extractor**:
    given two accepted `friVerifyFoldStep` openings for the same committed roots, domain parameters,
    `pairIdx`, `x`, and `beta`, with ANY distinct opening triple
    `(fx, fnegx, fnext) ≠ (fx', fnegx', fnext')` (allowing arbitrary distinct Merkle paths
    `pathPos'`, `pathNeg'`, `pathNext'` and `fnext' ≠ fnext`),
    constructs an explicit `MerkleCollisionWitness Hleaf Hnode` in `Type`. -/
@[expose] def extractFoldEquivocationCollision
    (Hleaf : GlElem → Fp2 → Digest4)
    (Hnode : GlElem → GlElem → Digest4 → Digest4 → Digest4)
    (rootCur rootNext : Digest4) (offset : GlElem) (domainLog2 pairIdx : Nat)
    (x : GlElem) (beta : Fp2)
    (fx fnegx fnext : Fp2) (leafIdxPos leafIdxNeg leafIdxNext : GlElem)
    (pathPos pathNeg pathNext : List FriMerkleStep)
    (fx' fnegx' fnext' : Fp2) (leafIdxPos' leafIdxNeg' leafIdxNext' : GlElem)
    (pathPos' pathNeg' pathNext' : List FriMerkleStep)
    (hvalid1 :
      friVerifyFoldStep Hleaf Hnode rootCur rootNext offset domainLog2 pairIdx
        fx fnegx fnext x beta leafIdxPos leafIdxNeg leafIdxNext pathPos pathNeg pathNext = true)
    (hvalid2 :
      friVerifyFoldStep Hleaf Hnode rootCur rootNext offset domainLog2 pairIdx
        fx' fnegx' fnext' x beta leafIdxPos' leafIdxNeg' leafIdxNext' pathPos' pathNeg' pathNext' =
          true)
    (hne : fx ≠ fx' ∨ fnegx ≠ fnegx' ∨ fnext ≠ fnext') :
    MerkleCollisionWitness Hleaf Hnode :=
  have hs1 := friVerifyFoldStep_soundness Hleaf Hnode rootCur rootNext offset domainLog2 pairIdx
    fx fnegx fnext x beta leafIdxPos leafIdxNeg leafIdxNext pathPos pathNeg pathNext hvalid1
  have hs2 := friVerifyFoldStep_soundness Hleaf Hnode rootCur rootNext offset domainLog2 pairIdx
    fx' fnegx' fnext' x beta leafIdxPos' leafIdxNeg' leafIdxNext' pathPos' pathNeg' pathNext'
    hvalid2
  if hfx : fx = fx' then
    if hfneg : fnegx = fnegx' then
      if hfnext : fnext = fnext' then
        False.elim (by rcases hne with h | h | h <;> contradiction)
      else
        have hidxNext : leafIdxNext' = leafIdxNext :=
          GlElem.ext (hs2.2.1.2.2.1.trans hs1.2.1.2.2.1.symm)
        have hc1 : friMerklePathConsistent (domainLog2 - 1) leafIdxNext.val pathNext = true := by
          simpa [hs1.2.1.2.2.1] using hs1.2.2.2.1.2.2
        have hc2 : friMerklePathConsistent (domainLog2 - 1) leafIdxNext.val pathNext' = true := by
          simpa [hs2.2.1.2.2.1, hs1.2.1.2.2.1] using hs2.2.2.2.1.2.2
        have hq2 : friVerifyQuery Hleaf Hnode rootNext leafIdxNext fnext' pathNext' = true := by
          simpa [hidxNext] using hs2.2.2.2.2.1.2.2
        extractQueryEquivocationCollision Hleaf Hnode rootNext leafIdxNext (domainLog2 - 1)
          fnext fnext' pathNext pathNext' hs1.2.2.2.2.1.2.2 hq2 hc1 hc2 hfnext
    else
      have hidxNeg : leafIdxNeg' = leafIdxNeg :=
        GlElem.ext (hs2.2.1.2.1.trans hs1.2.1.2.1.symm)
      have hc1 : friMerklePathConsistent domainLog2 leafIdxNeg.val pathNeg = true := by
        simpa [hs1.2.1.2.1] using hs1.2.2.2.1.2.1
      have hc2 : friMerklePathConsistent domainLog2 leafIdxNeg.val pathNeg' = true := by
        simpa [hs2.2.1.2.1, hs1.2.1.2.1] using hs2.2.2.2.1.2.1
      have hq2 : friVerifyQuery Hleaf Hnode rootCur leafIdxNeg fnegx' pathNeg' = true := by
        simpa [hidxNeg] using hs2.2.2.2.2.1.2.1
      extractQueryEquivocationCollision Hleaf Hnode rootCur leafIdxNeg domainLog2
        fnegx fnegx' pathNeg pathNeg' hs1.2.2.2.2.1.2.1 hq2 hc1 hc2 hfneg
  else
    have hidxPos : leafIdxPos' = leafIdxPos :=
      GlElem.ext (hs2.2.1.1.trans hs1.2.1.1.symm)
    have hc1 : friMerklePathConsistent domainLog2 leafIdxPos.val pathPos = true := by
      simpa [hs1.2.1.1] using hs1.2.2.2.1.1
    have hc2 : friMerklePathConsistent domainLog2 leafIdxPos.val pathPos' = true := by
      simpa [hs2.2.1.1, hs1.2.1.1] using hs2.2.2.2.1.1
    have hq2 : friVerifyQuery Hleaf Hnode rootCur leafIdxPos fx' pathPos' = true := by
      simpa [hidxPos] using hs2.2.2.2.2.1.1
    extractQueryEquivocationCollision Hleaf Hnode rootCur leafIdxPos domainLog2
      fx fx' pathPos pathPos' hs1.2.2.2.2.1.1 hq2 hc1 hc2 hfx

end Papers.zk_goldilocks_poseidon2_fri
