/-
Copyright (c) 2026 Haris Mekic. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Haris Mekic
-/
module

public import Papers.zk_goldilocks_poseidon2_fri.Poseidon2SBox
public import Papers.zk_goldilocks_poseidon2_fri.RabinCertData

/-!
# Poseidon2 Permutation (`t = 4, 8, 12`), XOF Constants, Rabin Irreducibility, and Domain Separation

Clean-room Lean 4.36.0 formalization over canonical `GlElem` and `Fp2`:
- Pinned project-specific Goldilocks `SHAKE-256` XOF round constants (`t = 4, 8, 12`,
  `R_F = 8, R_P = 22`; distinct from reference Grain-LFSR tables) with `rc_non_affine`.
- Width-4 external layer preserves classic `circ(2, 3, 1, 1)` (`applyME_branch_number_ge_5`),
  whereas widths `t = 8, 12` (`applyME8`, `applyME12`) use Poseidon2 `M_4` (`2023/323` §5.1).
- Project-specific Goldilocks internal diagonals `d4Diag`, `d8Diag`, `d12Diag` with generic
  `O(t)` Sherman-Morrison inversion and 30-round bijectivity.
- Certificate-verified Rabin irreducibility and in-Lean `evalMatPoly{4,8,12}` annihilation of
  `M_I^k` for `k ∈ {1, 2, 3}` across `t ∈ {4, 8, 12}` (`2023/323` §5.3 specifies `1..2t`).
- Width-8 4-limb truncated permutation feed-forward `Tr_4(P_8(x) + x)` 2-to-1 compression,
  width-12 fixed-length sponge (`rate = 8, cap = 4`), and domain-separated `FRI2_LEAF` /
  `FRI2_NODE` Merkle hashing binding `(height, index)`.
-/

public section

namespace Papers.zk_goldilocks_poseidon2_fri

-- Local AC instances for `GlElem` (axiom profile strictly `{propext}`)
local instance : Std.Associative GlElem.add := ⟨GlElem.add_assoc⟩
local instance : Std.Commutative GlElem.add := ⟨GlElem.add_comm⟩
local instance : Std.Associative GlElem.mul := ⟨GlElem.mul_assoc⟩
local instance : Std.Commutative GlElem.mul := ⟨GlElem.mul_comm⟩

-- ============================================================================
-- Section 1: Pinned SHAKE-256 XOF Round Constants (`t = 4, 8, 12`, `R_F=8, R_P=22`)
-- ============================================================================

/-- Pinned SHAKE-256 XOF pre-round external constants (`t = 4`, `4` rounds). -/
@[expose] def rcExtPre4 : Array State4 := #[
  ⟨⟨5268425912663527652, by decide⟩, ⟨4273561761255023148, by decide⟩, ⟨3629875682466927680,
    by decide⟩, ⟨580910111044730211, by decide⟩⟩,
  ⟨⟨11319229077811917749, by decide⟩, ⟨9248076739329050421, by decide⟩, ⟨15746961851847142111,
    by decide⟩, ⟨360325231769134258, by decide⟩⟩,
  ⟨⟨5331024080404753213, by decide⟩, ⟨17766328218113474616, by decide⟩, ⟨12820396804436783092,
    by decide⟩, ⟨17347486999196487625, by decide⟩⟩,
  ⟨⟨9129964745143015054, by decide⟩, ⟨2433661276379323205, by decide⟩, ⟨12018904634533132283,
    by decide⟩, ⟨2781348550507920531, by decide⟩⟩
]

/-- Pinned SHAKE-256 XOF internal constants (`t = 4`, `22` rounds). -/
@[expose] def rcInt4 : Array GlElem := #[
  ⟨4385075981427511243, by decide⟩,
  ⟨13271454910348662918, by decide⟩,
  ⟨578987204782535605, by decide⟩,
  ⟨16336631650428104419, by decide⟩,
  ⟨11322697713864524329, by decide⟩,
  ⟨6351294541006860650, by decide⟩,
  ⟨154045709808386362, by decide⟩,
  ⟨14909075611031918197, by decide⟩,
  ⟨15848199532928451406, by decide⟩,
  ⟨11863574500712140352, by decide⟩,
  ⟨15941222152053871530, by decide⟩,
  ⟨5467000470126300184, by decide⟩,
  ⟨3224185961553699426, by decide⟩,
  ⟨11389490326851863917, by decide⟩,
  ⟨14419886001895707513, by decide⟩,
  ⟨3578118407899712016, by decide⟩,
  ⟨12909627128538058489, by decide⟩,
  ⟨14572765990100200690, by decide⟩,
  ⟨16640173389140488584, by decide⟩,
  ⟨14215654687804351143, by decide⟩,
  ⟨3028118381647080116, by decide⟩,
  ⟨2316651085671605834, by decide⟩
]

/-- Pinned SHAKE-256 XOF post-round external constants (`t = 4`, `4` rounds). -/
@[expose] def rcExtPost4 : Array State4 := #[
  ⟨⟨5615252072118850802, by decide⟩, ⟨7897705823988132021, by decide⟩, ⟨10684391990700773666,
    by decide⟩, ⟨18173854854134772747, by decide⟩⟩,
  ⟨⟨17298665364790454156, by decide⟩, ⟨15965562985992722673, by decide⟩, ⟨11366542713474083499,
    by decide⟩, ⟨11377727808488409227, by decide⟩⟩,
  ⟨⟨8975870649422052703, by decide⟩, ⟨9966261622686638629, by decide⟩, ⟨6283175314416360340,
    by decide⟩, ⟨3712923844174848122, by decide⟩⟩,
  ⟨⟨15838705475722645287, by decide⟩, ⟨14319001986173920468, by decide⟩, ⟨11016192203321012051,
    by decide⟩, ⟨5599385916357583277, by decide⟩⟩
]

theorem rcExtPre4_size : rcExtPre4.size = 4 := rfl
theorem rcInt4_size : rcInt4.size = 22 := rfl
theorem rcExtPost4_size : rcExtPost4.size = 4 := rfl

/-- Indexed lookup into `rcExtPre4`. -/
@[expose] def rcExtPre4At (i : Fin 4) : State4 :=
  rcExtPre4[i.val]'(by rw [rcExtPre4_size]; exact i.isLt)
/-- Indexed lookup into `rcInt4`. -/
@[expose] def rcInt4At (i : Fin 22) : GlElem :=
  rcInt4[i.val]'(by rw [rcInt4_size]; exact i.isLt)
/-- Indexed lookup into `rcExtPost4`. -/
@[expose] def rcExtPost4At (i : Fin 4) : State4 :=
  rcExtPost4[i.val]'(by rw [rcExtPost4_size]; exact i.isLt)

/-- Pinned SHAKE-256 XOF pre-round external constants (`t = 8`, `4` rounds). -/
@[expose] def rcExtPre8 : Array State8 := #[
  ⟨⟨17358239433927562798, by decide⟩, ⟨6757494238651528096, by decide⟩, ⟨5498391308222587464,
    by decide⟩, ⟨17771737818005787570, by decide⟩, ⟨16509423907135162468, by decide⟩,
      ⟨17597263559620855170, by decide⟩, ⟨10651873335062496496, by decide⟩, ⟨13886357487657540407,
        by decide⟩⟩,
  ⟨⟨8807068504338105020, by decide⟩, ⟨2739051096559293747, by decide⟩, ⟨10108687820837150225,
    by decide⟩, ⟨10944833229120826479, by decide⟩, ⟨12507970793154008657, by decide⟩,
      ⟨12604714434518994611, by decide⟩, ⟨18223756052839860358, by decide⟩, ⟨3442840638819916627,
        by decide⟩⟩,
  ⟨⟨9923501743158412164, by decide⟩, ⟨7479401824730088729, by decide⟩, ⟨7907636463691333261,
    by decide⟩, ⟨17403865336039819901, by decide⟩, ⟨14404592754725689379, by decide⟩,
      ⟨9301162964070215052, by decide⟩, ⟨2706315845227984519, by decide⟩, ⟨7573638786379651797,
        by decide⟩⟩,
  ⟨⟨14843550749907610398, by decide⟩, ⟨13005942917710780583, by decide⟩, ⟨18180822900117825298,
    by decide⟩, ⟨10759907266020405612, by decide⟩, ⟨17570373852251819177, by decide⟩,
      ⟨17132438478899828279, by decide⟩, ⟨9276277494179005011, by decide⟩, ⟨8681433833109561491,
        by decide⟩⟩
]

/-- Pinned SHAKE-256 XOF internal constants (`t = 8`, `22` rounds). -/
@[expose] def rcInt8 : Array GlElem := #[
  ⟨4852560439718094963, by decide⟩,
  ⟨1860225832053725622, by decide⟩,
  ⟨13524545591012163901, by decide⟩,
  ⟨11977005576480493765, by decide⟩,
  ⟨11942254081080577969, by decide⟩,
  ⟨14620520587892083036, by decide⟩,
  ⟨17661920768582006847, by decide⟩,
  ⟨7390914447626042294, by decide⟩,
  ⟨10845149020953731716, by decide⟩,
  ⟨14496171847933843633, by decide⟩,
  ⟨7409032272960629537, by decide⟩,
  ⟨4839687007888284402, by decide⟩,
  ⟨12625606727977704022, by decide⟩,
  ⟨17527481083399448668, by decide⟩,
  ⟨13267269238176337627, by decide⟩,
  ⟨18235514816354688422, by decide⟩,
  ⟨5641136893754621889, by decide⟩,
  ⟨17092732273981142347, by decide⟩,
  ⟨8185917172498973056, by decide⟩,
  ⟨3925836142677478780, by decide⟩,
  ⟨13022178245089248036, by decide⟩,
  ⟨18021038494064262640, by decide⟩
]

/-- Pinned SHAKE-256 XOF post-round external constants (`t = 8`, `4` rounds). -/
@[expose] def rcExtPost8 : Array State8 := #[
  ⟨⟨7586812881992028568, by decide⟩, ⟨14122749440610023264, by decide⟩, ⟨15495738655993961034,
    by decide⟩, ⟨2434964524897358617, by decide⟩, ⟨12141532601781744569, by decide⟩,
      ⟨4244554419972835989, by decide⟩, ⟨357622988674344240, by decide⟩, ⟨130296108499012618,
        by decide⟩⟩,
  ⟨⟨6434745372438153230, by decide⟩, ⟨13959383716081572425, by decide⟩, ⟨13185483806447215548,
    by decide⟩, ⟨11566626248224834009, by decide⟩, ⟨8945259593160251427, by decide⟩,
      ⟨8504980289124750990, by decide⟩, ⟨10411568870974756914, by decide⟩, ⟨3980541680207017169,
        by decide⟩⟩,
  ⟨⟨13637529439035858891, by decide⟩, ⟨3335780291589889884, by decide⟩, ⟨126368252368175219,
    by decide⟩, ⟨8000735210197466364, by decide⟩, ⟨9786696157235584406, by decide⟩,
      ⟨17304805407662255286, by decide⟩, ⟨16232693623435641673, by decide⟩, ⟨16211556027985212500,
        by decide⟩⟩,
  ⟨⟨5021455429176042607, by decide⟩, ⟨8433939329542878522, by decide⟩, ⟨74248954195609499,
    by decide⟩, ⟨9366409417276482103, by decide⟩, ⟨7716702316435814428, by decide⟩,
      ⟨4322929944021658981, by decide⟩, ⟨16201927502207783956, by decide⟩, ⟨11820624938122348056,
        by decide⟩⟩
]

theorem rcExtPre8_size : rcExtPre8.size = 4 := rfl
theorem rcInt8_size : rcInt8.size = 22 := rfl
theorem rcExtPost8_size : rcExtPost8.size = 4 := rfl

/-- Indexed lookup into `rcExtPre8`. -/
@[expose] def rcExtPre8At (i : Fin 4) : State8 :=
  rcExtPre8[i.val]'(by rw [rcExtPre8_size]; exact i.isLt)
/-- Indexed lookup into `rcInt8`. -/
@[expose] def rcInt8At (i : Fin 22) : GlElem :=
  rcInt8[i.val]'(by rw [rcInt8_size]; exact i.isLt)
/-- Indexed lookup into `rcExtPost8`. -/
@[expose] def rcExtPost8At (i : Fin 4) : State8 :=
  rcExtPost8[i.val]'(by rw [rcExtPost8_size]; exact i.isLt)

/-- Pinned SHAKE-256 XOF pre-round external constants (`t = 12`, `4` rounds). -/
@[expose] def rcExtPre12 : Array State12 := #[
  ⟨⟨3642599231422858621, by decide⟩, ⟨12231136813163991633, by decide⟩, ⟨15267027993942082235,
    by decide⟩, ⟨9674987454907296521, by decide⟩, ⟨14746484757089410133, by decide⟩,
      ⟨11593234457399047626, by decide⟩, ⟨17974977868889411859, by decide⟩, ⟨12702676128621313791,
        by decide⟩, ⟨14599413183472645248, by decide⟩, ⟨1017504325759882969, by decide⟩,
          ⟨4378976627727579266, by decide⟩, ⟨1700988448056515911, by decide⟩⟩,
  ⟨⟨2079923746278552977, by decide⟩, ⟨12945643857393314750, by decide⟩, ⟨8816349578462250941,
    by decide⟩, ⟨8429061887969563090, by decide⟩, ⟨6162672554092315242, by decide⟩,
      ⟨7569111007809187293, by decide⟩, ⟨4933652573684675292, by decide⟩, ⟨8392657635837172874,
        by decide⟩, ⟨12542932440939256217, by decide⟩, ⟨572136992007243853, by decide⟩,
          ⟨1989699752593372825, by decide⟩, ⟨1383978847009309770, by decide⟩⟩,
  ⟨⟨2112246602913952930, by decide⟩, ⟨9423371549867504740, by decide⟩, ⟨2031789700144096902,
    by decide⟩, ⟨13018664670427094248, by decide⟩, ⟨10969663526897296337, by decide⟩,
      ⟨12755951413130115608, by decide⟩, ⟨14780158762345693952, by decide⟩, ⟨2098723790394390184,
        by decide⟩, ⟨2868780508402815561, by decide⟩, ⟨15424535190570744255, by decide⟩,
          ⟨748171345391942675, by decide⟩, ⟨16860409478691201749, by decide⟩⟩,
  ⟨⟨17225283036072686152, by decide⟩, ⟨17630140119078172518, by decide⟩, ⟨15332250988913210991,
    by decide⟩, ⟨8426729178145607257, by decide⟩, ⟨9630899590217463456, by decide⟩,
      ⟨10311048262479862009, by decide⟩, ⟨2218945950081975455, by decide⟩, ⟨10728063425244693236,
        by decide⟩, ⟨1028643325699257550, by decide⟩, ⟨16496239366793518886, by decide⟩,
          ⟨501936620327979764, by decide⟩, ⟨1598539969731150262, by decide⟩⟩
]

/-- Pinned SHAKE-256 XOF internal constants (`t = 12`, `22` rounds). -/
@[expose] def rcInt12 : Array GlElem := #[
  ⟨7870819056114616447, by decide⟩,
  ⟨15404649716810454124, by decide⟩,
  ⟨14587228858081351862, by decide⟩,
  ⟨5133368599867663221, by decide⟩,
  ⟨3158047801858007454, by decide⟩,
  ⟨7413291939498947752, by decide⟩,
  ⟨17144611515218359161, by decide⟩,
  ⟨1521495659416826211, by decide⟩,
  ⟨9101799811374526134, by decide⟩,
  ⟨1888196948111582925, by decide⟩,
  ⟨2518662497377414595, by decide⟩,
  ⟨7841574566251850090, by decide⟩,
  ⟨91887232319370092, by decide⟩,
  ⟨7939362581252644055, by decide⟩,
  ⟨2834182001038066338, by decide⟩,
  ⟨16678109126191511332, by decide⟩,
  ⟨2243381395150224198, by decide⟩,
  ⟨6226157644970496788, by decide⟩,
  ⟨6240361656484912535, by decide⟩,
  ⟨12981915919924313111, by decide⟩,
  ⟨4034356297549893447, by decide⟩,
  ⟨3909227727801764503, by decide⟩
]

/-- Pinned SHAKE-256 XOF post-round external constants (`t = 12`, `4` rounds). -/
@[expose] def rcExtPost12 : Array State12 := #[
  ⟨⟨6369280475111728708, by decide⟩, ⟨12948096773951911235, by decide⟩, ⟨5122898391528823240,
    by decide⟩, ⟨10679414594974761233, by decide⟩, ⟨18281432422819986185, by decide⟩,
      ⟨8163496990385626625, by decide⟩, ⟨6789041589558648151, by decide⟩, ⟨2667974367671279669,
        by decide⟩, ⟨7441022981247197974, by decide⟩, ⟨14125213771774884084, by decide⟩,
          ⟨13367237566742327318, by decide⟩, ⟨7195986153820479444, by decide⟩⟩,
  ⟨⟨11493335373161400311, by decide⟩, ⟨9768070855748637361, by decide⟩, ⟨12375748096333917010,
    by decide⟩, ⟨12613067292482128826, by decide⟩, ⟨17459312937367747704, by decide⟩,
      ⟨9637628268447208774, by decide⟩, ⟨17828828437792238236, by decide⟩, ⟨8618092171127610778,
        by decide⟩, ⟨5432998739737636608, by decide⟩, ⟨6217557217430026732, by decide⟩,
          ⟨14074746289499460585, by decide⟩, ⟨7594464097517125650, by decide⟩⟩,
  ⟨⟨14062098490146720983, by decide⟩, ⟨11291039147969277174, by decide⟩, ⟨16375563410996315245,
    by decide⟩, ⟨10449810989702814933, by decide⟩, ⟨9289311112722558702, by decide⟩,
      ⟨4489345146432777379, by decide⟩, ⟨11258560923804580060, by decide⟩, ⟨6396167526835856258,
        by decide⟩, ⟨5645468646239019119, by decide⟩, ⟨5558543850339177260, by decide⟩,
          ⟨2778546881875703885, by decide⟩, ⟨12356249408268349990, by decide⟩⟩,
  ⟨⟨811808291403826594, by decide⟩, ⟨9235467166271566545, by decide⟩, ⟨15650650501861286187,
    by decide⟩, ⟨3445730857480603695, by decide⟩, ⟨4853322897519463023, by decide⟩,
      ⟨7525512818722815079, by decide⟩, ⟨5751140118609279635, by decide⟩, ⟨12324991115979560635,
        by decide⟩, ⟨4192367676669954647, by decide⟩, ⟨8705129612260990332, by decide⟩,
          ⟨2848437902304069030, by decide⟩, ⟨6312836650498022148, by decide⟩⟩
]

theorem rcExtPre12_size : rcExtPre12.size = 4 := rfl
theorem rcInt12_size : rcInt12.size = 22 := rfl
theorem rcExtPost12_size : rcExtPost12.size = 4 := rfl

/-- Indexed lookup into `rcExtPre12`. -/
@[expose] def rcExtPre12At (i : Fin 4) : State12 :=
  rcExtPre12[i.val]'(by rw [rcExtPre12_size]; exact i.isLt)
/-- Indexed lookup into `rcInt12`. -/
@[expose] def rcInt12At (i : Fin 22) : GlElem :=
  rcInt12[i.val]'(by rw [rcInt12_size]; exact i.isLt)
/-- Indexed lookup into `rcExtPost12`. -/
@[expose] def rcExtPost12At (i : Fin 4) : State12 :=
  rcExtPost12[i.val]'(by rw [rcExtPost12_size]; exact i.isLt)

theorem rcInt4_non_affine :
    GlElem.sub (rcInt4At ⟨2, by decide⟩) (rcInt4At ⟨1, by decide⟩) ≠
    GlElem.sub (rcInt4At ⟨1, by decide⟩) (rcInt4At ⟨0, by decide⟩) := by decide

theorem rcInt8_non_affine :
    GlElem.sub (rcInt8At ⟨2, by decide⟩) (rcInt8At ⟨1, by decide⟩) ≠
    GlElem.sub (rcInt8At ⟨1, by decide⟩) (rcInt8At ⟨0, by decide⟩) := by decide

theorem rcInt12_non_affine :
    GlElem.sub (rcInt12At ⟨2, by decide⟩) (rcInt12At ⟨1, by decide⟩) ≠
    GlElem.sub (rcInt12At ⟨1, by decide⟩) (rcInt12At ⟨0, by decide⟩) := by decide

theorem rcExtPre4_non_affine :
    GlElem.sub (rcExtPre4At ⟨2, by decide⟩).s0 (rcExtPre4At ⟨1, by decide⟩).s0 ≠
    GlElem.sub (rcExtPre4At ⟨1, by decide⟩).s0 (rcExtPre4At ⟨0, by decide⟩).s0 := by decide

theorem rcExtPre8_non_affine :
    GlElem.sub (rcExtPre8At ⟨2, by decide⟩).s0 (rcExtPre8At ⟨1, by decide⟩).s0 ≠
    GlElem.sub (rcExtPre8At ⟨1, by decide⟩).s0 (rcExtPre8At ⟨0, by decide⟩).s0 := by decide

theorem rcExtPre12_non_affine :
    GlElem.sub (rcExtPre12At ⟨2, by decide⟩).s0 (rcExtPre12At ⟨1, by decide⟩).s0 ≠
    GlElem.sub (rcExtPre12At ⟨1, by decide⟩).s0 (rcExtPre12At ⟨0, by decide⟩).s0 := by decide

/-- All XOF internal and external constant tables violate affine progression (`2025/932` §7.2). -/
theorem rc_non_affine :
    (GlElem.sub (rcInt4At ⟨2, by decide⟩) (rcInt4At ⟨1, by decide⟩) ≠
      GlElem.sub (rcInt4At ⟨1, by decide⟩) (rcInt4At ⟨0, by decide⟩)) ∧
    (GlElem.sub (rcInt8At ⟨2, by decide⟩) (rcInt8At ⟨1, by decide⟩) ≠
      GlElem.sub (rcInt8At ⟨1, by decide⟩) (rcInt8At ⟨0, by decide⟩)) ∧
    (GlElem.sub (rcInt12At ⟨2, by decide⟩) (rcInt12At ⟨1, by decide⟩) ≠
      GlElem.sub (rcInt12At ⟨1, by decide⟩) (rcInt12At ⟨0, by decide⟩)) :=
  ⟨rcInt4_non_affine, rcInt8_non_affine, rcInt12_non_affine⟩

theorem rcInt4_all_nonzero :
    (List.finRange 22).all (fun i => rcInt4At i != GlElem.zero) = true := by
  decide
theorem rcInt8_all_nonzero :
    (List.finRange 22).all (fun i => rcInt8At i != GlElem.zero) = true := by
  decide
theorem rcInt12_all_nonzero : (List.finRange 22).all (fun i => rcInt12At i != GlElem.zero) =
    true := by decide

-- ============================================================================
-- Section 2: `Mat4` Algebra, Width-4 `circ(2,3,1,1)` MDS Core & `M_4` Inverse
-- ============================================================================

/-- 4-element row vector over `GlElem`. -/
structure Row4 where
  /-- Column 0 entry. -/
  c0 : GlElem
  /-- Column 1 entry. -/
  c1 : GlElem
  /-- Column 2 entry. -/
  c2 : GlElem
  /-- Column 3 entry. -/
  c3 : GlElem
deriving Repr

@[ext] theorem Row4.ext {a b : Row4}
    (h0 : a.c0 = b.c0) (h1 : a.c1 = b.c1) (h2 : a.c2 = b.c2) (h3 : a.c3 = b.c3) : a = b := by
  cases a; cases b; cases h0; cases h1; cases h2; cases h3; rfl

instance : DecidableEq Row4 := fun a b =>
  if h0 : a.c0 = b.c0 then if h1 : a.c1 = b.c1 then if h2 : a.c2 = b.c2 then if h3 : a.c3 =
    b.c3 then
    isTrue (Row4.ext h0 h1 h2 h3) else isFalse (fun h => h3 (congrArg Row4.c3 h))
    else isFalse (fun h => h2 (congrArg Row4.c2 h))
    else isFalse (fun h => h1 (congrArg Row4.c1 h))
    else isFalse (fun h => h0 (congrArg Row4.c0 h))

/-- 4x4 matrix over `GlElem` stored by rows. -/
structure Mat4 where
  /-- Row 0. -/
  r0 : Row4
  /-- Row 1. -/
  r1 : Row4
  /-- Row 2. -/
  r2 : Row4
  /-- Row 3. -/
  r3 : Row4
deriving Repr

@[ext] theorem Mat4.ext {a b : Mat4}
    (h0 : a.r0 = b.r0) (h1 : a.r1 = b.r1) (h2 : a.r2 = b.r2) (h3 : a.r3 = b.r3) : a = b := by
  cases a; cases b; cases h0; cases h1; cases h2; cases h3; rfl

instance : DecidableEq Mat4 := fun a b =>
  if h0 : a.r0 = b.r0 then if h1 : a.r1 = b.r1 then if h2 : a.r2 = b.r2 then if h3 : a.r3 =
    b.r3 then
    isTrue (Mat4.ext h0 h1 h2 h3) else isFalse (fun h => h3 (congrArg Mat4.r3 h))
    else isFalse (fun h => h2 (congrArg Mat4.r2 h))
    else isFalse (fun h => h1 (congrArg Mat4.r1 h))
    else isFalse (fun h => h0 (congrArg Mat4.r0 h))

/-- 4-element inner product over `F_{pGl}`. -/
@[expose] def dot4 (r : Row4) (v : State4) : GlElem :=
  GlElem.add (GlElem.add (GlElem.mul r.c0 v.s0) (GlElem.mul r.c1 v.s1))
             (GlElem.add (GlElem.mul r.c2 v.s2) (GlElem.mul r.c3 v.s3))

/-- 4x4 matrix-vector product over `State4`. -/
@[expose] def mat4MulVec (m : Mat4) (v : State4) : State4 :=
  ⟨dot4 m.r0 v, dot4 m.r1 v, dot4 m.r2 v, dot4 m.r3 v⟩

/-- Extract column 0 of `m`. -/
@[expose] def mat4Col0 (m : Mat4) : State4 := ⟨m.r0.c0, m.r1.c0, m.r2.c0, m.r3.c0⟩
/-- Extract column 1 of `m`. -/
@[expose] def mat4Col1 (m : Mat4) : State4 := ⟨m.r0.c1, m.r1.c1, m.r2.c1, m.r3.c1⟩
/-- Extract column 2 of `m`. -/
@[expose] def mat4Col2 (m : Mat4) : State4 := ⟨m.r0.c2, m.r1.c2, m.r2.c2, m.r3.c2⟩
/-- Extract column 3 of `m`. -/
@[expose] def mat4Col3 (m : Mat4) : State4 := ⟨m.r0.c3, m.r1.c3, m.r2.c3, m.r3.c3⟩

/-- 4x4 matrix product over `F_{pGl}`. -/
@[expose] def mat4Mul (a b : Mat4) : Mat4 :=
  ⟨⟨dot4 a.r0 (mat4Col0 b), dot4 a.r0 (mat4Col1 b), dot4 a.r0 (mat4Col2 b), dot4 a.r0 (mat4Col3 b)⟩,
   ⟨dot4 a.r1 (mat4Col0 b), dot4 a.r1 (mat4Col1 b), dot4 a.r1 (mat4Col2 b), dot4 a.r1 (mat4Col3 b)⟩,
   ⟨dot4 a.r2 (mat4Col0 b), dot4 a.r2 (mat4Col1 b), dot4 a.r2 (mat4Col2 b), dot4 a.r2 (mat4Col3 b)⟩,
   ⟨dot4 a.r3 (mat4Col0 b), dot4 a.r3 (mat4Col1 b), dot4 a.r3 (mat4Col2 b), dot4 a.r3 (mat4Col3 b)⟩⟩

/-- 4x4 identity matrix over `F_{pGl}`. -/
@[expose] def mat4Id : Mat4 :=
  ⟨⟨GlElem.one, GlElem.zero, GlElem.zero, GlElem.zero⟩,
   ⟨GlElem.zero, GlElem.one, GlElem.zero, GlElem.zero⟩,
   ⟨GlElem.zero, GlElem.zero, GlElem.one, GlElem.zero⟩,
   ⟨GlElem.zero, GlElem.zero, GlElem.zero, GlElem.one⟩⟩

private theorem dot4_assoc_row (r : Row4) (b : Mat4) (v : State4) :
    dot4 r (mat4MulVec b v) =
    dot4 ⟨dot4 r (mat4Col0 b), dot4 r (mat4Col1 b), dot4 r (mat4Col2 b),
      dot4 r (mat4Col3 b)⟩ v := by
  rcases r with ⟨r0, r1, r2, r3⟩
  rcases b with ⟨⟨b00, b01, b02, b03⟩, ⟨b10, b11, b12, b13⟩, ⟨b20, b21, b22, b23⟩, ⟨b30, b31, b32,
    b33⟩⟩
  rcases v with ⟨v0, v1, v2, v3⟩
  simp only [dot4, mat4MulVec, mat4Col0, mat4Col1, mat4Col2, mat4Col3,
             GlElem.mul_add_left, GlElem.mul_add_right, GlElem.mul_assoc]
  ac_rfl

theorem mat4MulVec_assoc (a b : Mat4) (v : State4) :
    mat4MulVec a (mat4MulVec b v) = mat4MulVec (mat4Mul a b) v := by
  apply State4.ext
  · exact dot4_assoc_row a.r0 b v
  · exact dot4_assoc_row a.r1 b v
  · exact dot4_assoc_row a.r2 b v
  · exact dot4_assoc_row a.r3 b v

theorem mat4MulVec_id (v : State4) : mat4MulVec mat4Id v = v := by
  rcases v with ⟨v0, v1, v2, v3⟩
  simp only [mat4MulVec, mat4Id, dot4, GlElem.mul_one_left, GlElem.mul_zero_left,
             GlElem.add_zero_left, GlElem.add_zero_right]

/-- Width-4 classic Poseidon MDS circulant matrix `circ(2, 3, 1, 1)` (used for `t = 4`
    preserving constructive branch number `>= 5`; widths `t = 8, 12` use Poseidon2 `M_4`). -/
@[expose] def circ2311Mat : Mat4 :=
  ⟨⟨⟨2, by decide⟩, ⟨3, by decide⟩, ⟨1, by decide⟩, ⟨1, by decide⟩⟩,
   ⟨⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩, ⟨1, by decide⟩⟩,
   ⟨⟨1, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩⟩,
   ⟨⟨3, by decide⟩, ⟨1, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩⟩⟩
/-- Exact algebraic inverse of `circ(2, 3, 1, 1)` over `GlElem`. -/
@[expose] def circ2311InvMat : Mat4 :=
  ⟨⟨⟨12649195933312857820, by decide⟩, ⟨8959847119429940956, by decide⟩, ⟨16338544747195774684,
    by decide⟩, ⟨1581149491664107228, by decide⟩⟩, ⟨⟨1581149491664107228, by decide⟩,
      ⟨12649195933312857820, by decide⟩, ⟨8959847119429940956, by decide⟩, ⟨16338544747195774684,
        by decide⟩⟩, ⟨⟨16338544747195774684, by decide⟩, ⟨1581149491664107228, by decide⟩,
          ⟨12649195933312857820, by decide⟩, ⟨8959847119429940956, by decide⟩⟩,
            ⟨⟨8959847119429940956, by decide⟩, ⟨16338544747195774684, by decide⟩,
              ⟨1581149491664107228, by decide⟩, ⟨12649195933312857820, by decide⟩⟩⟩

/-- Width-4 external MDS layer `circ(2, 3, 1, 1)` (branch number `>= 5`; distinct from `M_4`). -/
@[expose] def applyME (s : State4) : State4 := mat4MulVec circ2311Mat s
/-- Inverse of width-4 external MDS layer `circ(2, 3, 1, 1)`. -/
@[expose] def applyMEInv (s : State4) : State4 := mat4MulVec circ2311InvMat s

private theorem circ2311_inv_mul_eq_id : mat4Mul circ2311InvMat circ2311Mat = mat4Id := by decide
private theorem circ2311_mul_inv_eq_id : mat4Mul circ2311Mat circ2311InvMat = mat4Id := by decide

theorem applyMEInv_applyME (s : State4) : applyMEInv (applyME s) = s := by
  unfold applyMEInv applyME
  rw [mat4MulVec_assoc, circ2311_inv_mul_eq_id, mat4MulVec_id]

theorem applyME_applyMEInv (s : State4) : applyME (applyMEInv s) = s := by
  unfold applyMEInv applyME
  rw [mat4MulVec_assoc, circ2311_mul_inv_eq_id, mat4MulVec_id]

theorem applyME_injective {a b : State4} (h : applyME a = applyME b) : a = b := by
  have h1 := congrArg applyMEInv h
  rwa [applyMEInv_applyME, applyMEInv_applyME] at h1

theorem applyME_surjective (y : State4) : ∃ x : State4, applyME x = y :=
  ⟨applyMEInv y, applyME_applyMEInv y⟩

-- Constructive MDS branch-number >= 5 helpers (`2x2` and `3x3` Cramer elimination)
private theorem gl_mul_ne_zero {a b : GlElem} (ha : a ≠ GlElem.zero) (hb : b ≠ GlElem.zero) :
    GlElem.mul a b ≠ GlElem.zero := by
  intro h
  rcases (GlElem.mul_eq_zero_iff a b).mp h with rfl | rfl
  · exact ha rfl
  · exact hb rfl

private theorem gl_neg_add (x y : GlElem) :
    GlElem.neg (GlElem.add x y) = GlElem.add (GlElem.neg x) (GlElem.neg y) := by
  have hz : GlElem.add (GlElem.add x y) (GlElem.add (GlElem.neg x) (GlElem.neg y)) =
    GlElem.zero := by
    calc _ = GlElem.add (GlElem.add x (GlElem.neg x)) (GlElem.add y (GlElem.neg y)) := by ac_rfl
      _ = GlElem.zero := by rw [GlElem.add_neg_right, GlElem.add_neg_right, GlElem.add_zero_left]
  have h0 := congrArg (GlElem.add (GlElem.neg (GlElem.add x y))) hz
  rw [← GlElem.add_assoc, GlElem.add_neg_left, GlElem.add_zero_left, GlElem.add_zero_right] at h0
  exact h0.symm

private theorem solve2x2_zero (a11 a12 a21 a22 u v : GlElem)
    (h1 : GlElem.add (GlElem.mul a11 u) (GlElem.mul a12 v) = GlElem.zero)
    (h2 : GlElem.add (GlElem.mul a21 u) (GlElem.mul a22 v) = GlElem.zero)
    (hdet : GlElem.sub (GlElem.mul a11 a22) (GlElem.mul a12 a21) ≠ GlElem.zero) :
    u = GlElem.zero ∧ v = GlElem.zero := by
  have hu_eq : GlElem.mul (GlElem.sub (GlElem.mul a11 a22) (GlElem.mul a12 a21)) u =
      GlElem.sub (GlElem.mul a22 (GlElem.add (GlElem.mul a11 u) (GlElem.mul a12 v)))
                 (GlElem.mul a12 (GlElem.add (GlElem.mul a21 u) (GlElem.mul a22 v))) := by
    have hc : GlElem.add (GlElem.mul a22 (GlElem.mul a12 v))
                         (GlElem.neg (GlElem.mul a12 (GlElem.mul a22 v))) = GlElem.zero := by
      have he : GlElem.mul a22 (GlElem.mul a12 v) = GlElem.mul a12 (GlElem.mul a22 v) := by ac_rfl
      rw [he, GlElem.add_neg_right]
    rw [GlElem.mul_sub_right]
    simp only [GlElem.mul_add_left, GlElem.sub_eq_add_neg, gl_neg_add]
    have e1 : GlElem.mul (GlElem.mul a11 a22) u = GlElem.mul a22 (GlElem.mul a11 u) := by ac_rfl
    have e2 : GlElem.mul (GlElem.mul a12 a21) u = GlElem.mul a12 (GlElem.mul a21 u) := by ac_rfl
    rw [e1, e2]
    calc GlElem.add (GlElem.mul a22 (GlElem.mul a11 u))
          (GlElem.neg (GlElem.mul a12 (GlElem.mul a21 u)))
      _ = GlElem.add
            (GlElem.add (GlElem.mul a22 (GlElem.mul a11 u))
              (GlElem.neg (GlElem.mul a12 (GlElem.mul a21 u))))
            GlElem.zero :=
          (GlElem.add_zero_right _).symm
      _ = GlElem.add
            (GlElem.add (GlElem.mul a22 (GlElem.mul a11 u))
              (GlElem.neg (GlElem.mul a12 (GlElem.mul a21 u))))
            (GlElem.add (GlElem.mul a22 (GlElem.mul a12 v))
              (GlElem.neg (GlElem.mul a12 (GlElem.mul a22 v)))) := by rw [hc]
      _ = _ := by ac_rfl
  rw [h1, h2, GlElem.mul_zero_right, GlElem.mul_zero_right, GlElem.sub_self] at hu_eq
  have hu : u = GlElem.zero := (GlElem.mul_eq_zero_iff _ u).mp hu_eq |>.resolve_left hdet
  have hv_eq : GlElem.mul (GlElem.sub (GlElem.mul a11 a22) (GlElem.mul a12 a21)) v =
      GlElem.sub (GlElem.mul a11 (GlElem.add (GlElem.mul a21 u) (GlElem.mul a22 v)))
                 (GlElem.mul a21 (GlElem.add (GlElem.mul a11 u) (GlElem.mul a12 v))) := by
    rw [GlElem.mul_sub_right, hu, GlElem.mul_zero_right, GlElem.mul_zero_right,
        GlElem.add_zero_left, GlElem.add_zero_left, GlElem.sub_eq_add_neg, GlElem.sub_eq_add_neg]
    have e1 : GlElem.mul (GlElem.mul a11 a22) v = GlElem.mul a11 (GlElem.mul a22 v) := by ac_rfl
    have e2 : GlElem.mul (GlElem.mul a12 a21) v = GlElem.mul a21 (GlElem.mul a12 v) := by ac_rfl
    rw [e1, e2]
  rw [h1, h2, GlElem.mul_zero_right, GlElem.mul_zero_right, GlElem.sub_self] at hv_eq
  have hv : v = GlElem.zero := (GlElem.mul_eq_zero_iff _ v).mp hv_eq |>.resolve_left hdet
  exact ⟨hu, hv⟩

private theorem solve3x3_zero_first (a11 a12 a13 a21 a22 a23 a31 a32 a33 u v w : GlElem)
    (h1 : GlElem.add (GlElem.mul a11 u) (GlElem.add (GlElem.mul a12 v) (GlElem.mul a13 w)) =
      GlElem.zero)
    (h2 : GlElem.add (GlElem.mul a21 u) (GlElem.add (GlElem.mul a22 v) (GlElem.mul a23 w)) =
      GlElem.zero)
    (h3 : GlElem.add (GlElem.mul a31 u) (GlElem.add (GlElem.mul a32 v) (GlElem.mul a33 w)) =
      GlElem.zero)
    (hdet : GlElem.add
      (GlElem.mul a11 (GlElem.sub (GlElem.mul a22 a33) (GlElem.mul a23 a32)))
      (GlElem.sub (GlElem.mul a13 (GlElem.mul a21 a32))
        (GlElem.add (GlElem.mul a12 (GlElem.mul a21 a33))
          (GlElem.sub (GlElem.mul a13 (GlElem.mul a22 a31))
            (GlElem.mul a12 (GlElem.mul a23 a31))))) ≠ GlElem.zero) :
    u = GlElem.zero := by
  let c1 := GlElem.sub (GlElem.mul a22 a33) (GlElem.mul a23 a32)
  let c2 := GlElem.sub (GlElem.mul a13 a32) (GlElem.mul a12 a33)
  let c3 := GlElem.sub (GlElem.mul a12 a23) (GlElem.mul a13 a22)
  have hcomb :
      GlElem.add
        (GlElem.mul c1
          (GlElem.add (GlElem.mul a11 u) (GlElem.add (GlElem.mul a12 v) (GlElem.mul a13 w))))
        (GlElem.add
          (GlElem.mul c2
            (GlElem.add (GlElem.mul a21 u) (GlElem.add (GlElem.mul a22 v) (GlElem.mul a23 w))))
          (GlElem.mul c3
            (GlElem.add (GlElem.mul a31 u)
              (GlElem.add (GlElem.mul a32 v) (GlElem.mul a33 w))))) =
      GlElem.mul (GlElem.add
        (GlElem.mul a11 (GlElem.sub (GlElem.mul a22 a33) (GlElem.mul a23 a32)))
        (GlElem.sub (GlElem.mul a13 (GlElem.mul a21 a32))
          (GlElem.add (GlElem.mul a12 (GlElem.mul a21 a33))
            (GlElem.sub (GlElem.mul a13 (GlElem.mul a22 a31))
              (GlElem.mul a12 (GlElem.mul a23 a31)))))) u := by
    dsimp only [c1, c2, c3]
    rw [GlElem.mul_sub_right (GlElem.mul a22 a33),
        GlElem.mul_sub_right (GlElem.mul a13 a32),
        GlElem.mul_sub_right (GlElem.mul a12 a23)]
    simp only [GlElem.mul_add_left, GlElem.mul_add_right,
               GlElem.sub_eq_add_neg, gl_neg_add, GlElem.mul_neg_left, GlElem.neg_neg]
    have hv_cancel : GlElem.add
        (GlElem.add (GlElem.mul (GlElem.mul a22 a33) (GlElem.mul a12 v))
          (GlElem.neg (GlElem.mul (GlElem.mul a23 a32) (GlElem.mul a12 v))))
        (GlElem.add
          (GlElem.add (GlElem.mul (GlElem.mul a13 a32) (GlElem.mul a22 v))
            (GlElem.neg (GlElem.mul (GlElem.mul a12 a33) (GlElem.mul a22 v))))
          (GlElem.add (GlElem.mul (GlElem.mul a12 a23) (GlElem.mul a32 v))
            (GlElem.neg (GlElem.mul (GlElem.mul a13 a22) (GlElem.mul a32 v))))) =
          GlElem.zero := by
      have e1 : GlElem.mul (GlElem.mul a22 a33) (GlElem.mul a12 v) =
        GlElem.mul (GlElem.mul a12 a33) (GlElem.mul a22 v) := by ac_rfl
      have e2 : GlElem.mul (GlElem.mul a23 a32) (GlElem.mul a12 v) =
        GlElem.mul (GlElem.mul a12 a23) (GlElem.mul a32 v) := by ac_rfl
      have e3 : GlElem.mul (GlElem.mul a13 a32) (GlElem.mul a22 v) =
        GlElem.mul (GlElem.mul a13 a22) (GlElem.mul a32 v) := by ac_rfl
      rw [e1, e2, e3]
      have p1 : GlElem.add (GlElem.mul (GlElem.mul a12 a33) (GlElem.mul a22 v))
        (GlElem.neg (GlElem.mul (GlElem.mul a12 a33) (GlElem.mul a22 v))) = GlElem.zero :=
          GlElem.add_neg_right _
      have p2 : GlElem.add (GlElem.mul (GlElem.mul a12 a23) (GlElem.mul a32 v))
        (GlElem.neg (GlElem.mul (GlElem.mul a12 a23) (GlElem.mul a32 v))) = GlElem.zero :=
          GlElem.add_neg_right _
      have p3 : GlElem.add (GlElem.mul (GlElem.mul a13 a22) (GlElem.mul a32 v))
        (GlElem.neg (GlElem.mul (GlElem.mul a13 a22) (GlElem.mul a32 v))) = GlElem.zero :=
          GlElem.add_neg_right _
      calc _ = GlElem.add
            (GlElem.add (GlElem.mul (GlElem.mul a12 a33) (GlElem.mul a22 v))
              (GlElem.neg (GlElem.mul (GlElem.mul a12 a33) (GlElem.mul a22 v))))
            (GlElem.add
              (GlElem.add (GlElem.mul (GlElem.mul a12 a23) (GlElem.mul a32 v))
                (GlElem.neg (GlElem.mul (GlElem.mul a12 a23) (GlElem.mul a32 v))))
              (GlElem.add (GlElem.mul (GlElem.mul a13 a22) (GlElem.mul a32 v))
                (GlElem.neg (GlElem.mul (GlElem.mul a13 a22) (GlElem.mul a32 v))))) := by ac_rfl
        _ = GlElem.zero := by rw [p1, p2, p3, GlElem.add_zero_left, GlElem.add_zero_left]
    have hw_cancel : GlElem.add
        (GlElem.add (GlElem.mul (GlElem.mul a22 a33) (GlElem.mul a13 w))
          (GlElem.neg (GlElem.mul (GlElem.mul a23 a32) (GlElem.mul a13 w))))
        (GlElem.add
          (GlElem.add (GlElem.mul (GlElem.mul a13 a32) (GlElem.mul a23 w))
            (GlElem.neg (GlElem.mul (GlElem.mul a12 a33) (GlElem.mul a23 w))))
          (GlElem.add (GlElem.mul (GlElem.mul a12 a23) (GlElem.mul a33 w))
            (GlElem.neg (GlElem.mul (GlElem.mul a13 a22) (GlElem.mul a33 w))))) =
          GlElem.zero := by
      have e1 : GlElem.mul (GlElem.mul a22 a33) (GlElem.mul a13 w) =
        GlElem.mul (GlElem.mul a13 a22) (GlElem.mul a33 w) := by ac_rfl
      have e2 : GlElem.mul (GlElem.mul a23 a32) (GlElem.mul a13 w) =
        GlElem.mul (GlElem.mul a13 a32) (GlElem.mul a23 w) := by ac_rfl
      have e3 : GlElem.mul (GlElem.mul a12 a33) (GlElem.mul a23 w) =
        GlElem.mul (GlElem.mul a12 a23) (GlElem.mul a33 w) := by ac_rfl
      rw [e1, e2, e3]
      have p1 : GlElem.add (GlElem.mul (GlElem.mul a13 a22) (GlElem.mul a33 w))
        (GlElem.neg (GlElem.mul (GlElem.mul a13 a22) (GlElem.mul a33 w))) = GlElem.zero :=
          GlElem.add_neg_right _
      have p2 : GlElem.add (GlElem.mul (GlElem.mul a13 a32) (GlElem.mul a23 w))
        (GlElem.neg (GlElem.mul (GlElem.mul a13 a32) (GlElem.mul a23 w))) = GlElem.zero :=
          GlElem.add_neg_right _
      have p3 : GlElem.add (GlElem.mul (GlElem.mul a12 a23) (GlElem.mul a33 w))
        (GlElem.neg (GlElem.mul (GlElem.mul a12 a23) (GlElem.mul a33 w))) = GlElem.zero :=
          GlElem.add_neg_right _
      calc _ = GlElem.add
            (GlElem.add (GlElem.mul (GlElem.mul a13 a22) (GlElem.mul a33 w))
              (GlElem.neg (GlElem.mul (GlElem.mul a13 a22) (GlElem.mul a33 w))))
            (GlElem.add
              (GlElem.add (GlElem.mul (GlElem.mul a13 a32) (GlElem.mul a23 w))
                (GlElem.neg (GlElem.mul (GlElem.mul a13 a32) (GlElem.mul a23 w))))
              (GlElem.add (GlElem.mul (GlElem.mul a12 a23) (GlElem.mul a33 w))
                (GlElem.neg (GlElem.mul (GlElem.mul a12 a23) (GlElem.mul a33 w))))) := by ac_rfl
        _ = GlElem.zero := by rw [p1, p2, p3, GlElem.add_zero_left, GlElem.add_zero_left]
    have hu_eq : GlElem.add
        (GlElem.add (GlElem.mul (GlElem.mul a22 a33) (GlElem.mul a11 u))
          (GlElem.neg (GlElem.mul (GlElem.mul a23 a32) (GlElem.mul a11 u))))
        (GlElem.add
          (GlElem.add (GlElem.mul (GlElem.mul a13 a32) (GlElem.mul a21 u))
            (GlElem.neg (GlElem.mul (GlElem.mul a12 a33) (GlElem.mul a21 u))))
          (GlElem.add (GlElem.mul (GlElem.mul a12 a23) (GlElem.mul a31 u))
            (GlElem.neg (GlElem.mul (GlElem.mul a13 a22) (GlElem.mul a31 u))))) =
        GlElem.add
          (GlElem.add (GlElem.mul (GlElem.mul a11 (GlElem.mul a22 a33)) u)
            (GlElem.neg (GlElem.mul (GlElem.mul a11 (GlElem.mul a23 a32)) u)))
          (GlElem.add (GlElem.mul (GlElem.mul a13 (GlElem.mul a21 a32)) u)
            (GlElem.add (GlElem.neg (GlElem.mul (GlElem.mul a12 (GlElem.mul a21 a33)) u))
              (GlElem.add (GlElem.neg (GlElem.mul (GlElem.mul a13 (GlElem.mul a22 a31)) u))
                (GlElem.mul (GlElem.mul a12 (GlElem.mul a23 a31)) u)))) := by
      have e1 : GlElem.mul (GlElem.mul a22 a33) (GlElem.mul a11 u) =
        GlElem.mul (GlElem.mul a11 (GlElem.mul a22 a33)) u := by ac_rfl
      have e2 : GlElem.mul (GlElem.mul a23 a32) (GlElem.mul a11 u) =
        GlElem.mul (GlElem.mul a11 (GlElem.mul a23 a32)) u := by ac_rfl
      have e3 : GlElem.mul (GlElem.mul a13 a32) (GlElem.mul a21 u) =
        GlElem.mul (GlElem.mul a13 (GlElem.mul a21 a32)) u := by ac_rfl
      have e4 : GlElem.mul (GlElem.mul a12 a33) (GlElem.mul a21 u) =
        GlElem.mul (GlElem.mul a12 (GlElem.mul a21 a33)) u := by ac_rfl
      have e5 : GlElem.mul (GlElem.mul a12 a23) (GlElem.mul a31 u) =
        GlElem.mul (GlElem.mul a12 (GlElem.mul a23 a31)) u := by ac_rfl
      have e6 : GlElem.mul (GlElem.mul a13 a22) (GlElem.mul a31 u) =
        GlElem.mul (GlElem.mul a13 (GlElem.mul a22 a31)) u := by ac_rfl
      rw [e1, e2, e3, e4, e5, e6]; ac_rfl
    calc _ = GlElem.add
          (GlElem.add
            (GlElem.add (GlElem.mul (GlElem.mul a22 a33) (GlElem.mul a11 u))
              (GlElem.neg (GlElem.mul (GlElem.mul a23 a32) (GlElem.mul a11 u))))
            (GlElem.add
              (GlElem.add (GlElem.mul (GlElem.mul a13 a32) (GlElem.mul a21 u))
                (GlElem.neg (GlElem.mul (GlElem.mul a12 a33) (GlElem.mul a21 u))))
              (GlElem.add (GlElem.mul (GlElem.mul a12 a23) (GlElem.mul a31 u))
                (GlElem.neg (GlElem.mul (GlElem.mul a13 a22) (GlElem.mul a31 u))))))
          (GlElem.add
            (GlElem.add
              (GlElem.add (GlElem.mul (GlElem.mul a22 a33) (GlElem.mul a12 v))
                (GlElem.neg (GlElem.mul (GlElem.mul a23 a32) (GlElem.mul a12 v))))
              (GlElem.add
                (GlElem.add (GlElem.mul (GlElem.mul a13 a32) (GlElem.mul a22 v))
                  (GlElem.neg (GlElem.mul (GlElem.mul a12 a33) (GlElem.mul a22 v))))
                (GlElem.add (GlElem.mul (GlElem.mul a12 a23) (GlElem.mul a32 v))
                  (GlElem.neg (GlElem.mul (GlElem.mul a13 a22) (GlElem.mul a32 v))))))
            (GlElem.add
              (GlElem.add (GlElem.mul (GlElem.mul a22 a33) (GlElem.mul a13 w))
                (GlElem.neg (GlElem.mul (GlElem.mul a23 a32) (GlElem.mul a13 w))))
              (GlElem.add
                (GlElem.add (GlElem.mul (GlElem.mul a13 a32) (GlElem.mul a23 w))
                  (GlElem.neg (GlElem.mul (GlElem.mul a12 a33) (GlElem.mul a23 w))))
                (GlElem.add (GlElem.mul (GlElem.mul a12 a23) (GlElem.mul a33 w))
                  (GlElem.neg (GlElem.mul (GlElem.mul a13 a22) (GlElem.mul a33 w))))))) := by
          ac_rfl
      _ = _ := by rw [hv_cancel, hw_cancel, GlElem.add_zero_right, GlElem.add_zero_right, hu_eq,
        GlElem.mul_neg_right, GlElem.mul_neg_left]
  rw [h1, h2, h3, GlElem.mul_zero_right, GlElem.mul_zero_right, GlElem.mul_zero_right,
      GlElem.add_zero_left, GlElem.add_zero_left] at hcomb
  exact (GlElem.mul_eq_zero_iff _ u).mp hcomb.symm |>.resolve_left hdet

/-- Width-4 MDS branch number of `circ(2,3,1,1)` is `>= 5`
    (`hammingWeight4 s + hammingWeight4 (applyME s) ≥ 5` for `s ≠ zero4`). -/
theorem applyME_mds_branch_number_ge_5 (s : State4) (hnez : s ≠ zero4) :
    hammingWeight4 s + hammingWeight4 (applyME s) ≥ 5 := by
  rcases s with ⟨x0, x1, x2, x3⟩
  have c1ne : (⟨1, by decide⟩ : GlElem) ≠ GlElem.zero := by decide
  have c2ne : (⟨2, by decide⟩ : GlElem) ≠ GlElem.zero := by decide
  have c3ne : (⟨3, by decide⟩ : GlElem) ≠ GlElem.zero := by decide
  by_cases h0 : x0 = GlElem.zero <;> by_cases h1 : x1 = GlElem.zero <;>
  by_cases h2 : x2 = GlElem.zero <;> by_cases h3 : x3 = GlElem.zero
  · subst h0; subst h1; subst h2; subst h3; exact absurd rfl hnez
  ·
    subst h0
    subst h1
    subst h2
    have hy0 : (applyME ⟨GlElem.zero, GlElem.zero, GlElem.zero, x3⟩).s0 ≠ GlElem.zero := by
      simp only [applyME, mat4MulVec, circ2311Mat, dot4, GlElem.mul_zero_right,
        GlElem.add_zero_left, GlElem.add_zero_right]
      exact gl_mul_ne_zero c1ne h3
    have hy1 : (applyME ⟨GlElem.zero, GlElem.zero, GlElem.zero, x3⟩).s1 ≠ GlElem.zero := by
      simp only [applyME, mat4MulVec, circ2311Mat, dot4, GlElem.mul_zero_right,
        GlElem.add_zero_left, GlElem.add_zero_right]
      exact gl_mul_ne_zero c1ne h3
    have hy2 : (applyME ⟨GlElem.zero, GlElem.zero, GlElem.zero, x3⟩).s2 ≠ GlElem.zero := by
      simp only [applyME, mat4MulVec, circ2311Mat, dot4, GlElem.mul_zero_right,
        GlElem.add_zero_left, GlElem.add_zero_right]
      exact gl_mul_ne_zero c3ne h3
    have hy3 : (applyME ⟨GlElem.zero, GlElem.zero, GlElem.zero, x3⟩).s3 ≠ GlElem.zero := by
      simp only [applyME, mat4MulVec, circ2311Mat, dot4, GlElem.mul_zero_right,
        GlElem.add_zero_left, GlElem.add_zero_right]
      exact gl_mul_ne_zero c2ne h3
    unfold hammingWeight4; dsimp only
    simp only [h3, hy0, hy1, hy2, hy3, ↓reduceIte]; decide
  ·
    subst h0
    subst h1
    subst h3
    have hy0 : (applyME ⟨GlElem.zero, GlElem.zero, x2, GlElem.zero⟩).s0 ≠ GlElem.zero := by
      simp only [applyME, mat4MulVec, circ2311Mat, dot4, GlElem.mul_zero_right,
        GlElem.add_zero_left, GlElem.add_zero_right]
      exact gl_mul_ne_zero c1ne h2
    have hy1 : (applyME ⟨GlElem.zero, GlElem.zero, x2, GlElem.zero⟩).s1 ≠ GlElem.zero := by
      simp only [applyME, mat4MulVec, circ2311Mat, dot4, GlElem.mul_zero_right,
        GlElem.add_zero_left, GlElem.add_zero_right]
      exact gl_mul_ne_zero c3ne h2
    have hy2 : (applyME ⟨GlElem.zero, GlElem.zero, x2, GlElem.zero⟩).s2 ≠ GlElem.zero := by
      simp only [applyME, mat4MulVec, circ2311Mat, dot4, GlElem.mul_zero_right,
        GlElem.add_zero_left, GlElem.add_zero_right]
      exact gl_mul_ne_zero c2ne h2
    have hy3 : (applyME ⟨GlElem.zero, GlElem.zero, x2, GlElem.zero⟩).s3 ≠ GlElem.zero := by
      simp only [applyME, mat4MulVec, circ2311Mat, dot4, GlElem.mul_zero_right,
        GlElem.add_zero_left, GlElem.add_zero_right]
      exact gl_mul_ne_zero c1ne h2
    unfold hammingWeight4; dsimp only
    simp only [h2, hy0, hy1, hy2, hy3, ↓reduceIte]; decide
  ·
    subst h0
    subst h1
    let y := applyME ⟨GlElem.zero, GlElem.zero, x2, x3⟩
    have eq_y0 : GlElem.add (GlElem.mul ⟨1, by decide⟩ x2) (GlElem.mul ⟨1, by decide⟩ x3) =
      y.s0 := by
      dsimp only [y, applyME, mat4MulVec, circ2311Mat, dot4]
      simp only [GlElem.mul_zero_right, GlElem.add_zero_left, GlElem.add_zero_right]
    have eq_y1 : GlElem.add (GlElem.mul ⟨3, by decide⟩ x2) (GlElem.mul ⟨1, by decide⟩ x3) =
      y.s1 := by
      dsimp only [y, applyME, mat4MulVec, circ2311Mat, dot4]
      simp only [GlElem.mul_zero_right, GlElem.add_zero_left, GlElem.add_zero_right]
    have eq_y2 : GlElem.add (GlElem.mul ⟨2, by decide⟩ x2) (GlElem.mul ⟨3, by decide⟩ x3) =
      y.s2 := by
      dsimp only [y, applyME, mat4MulVec, circ2311Mat, dot4]
      simp only [GlElem.mul_zero_right, GlElem.add_zero_left, GlElem.add_zero_right]
    have eq_y3 : GlElem.add (GlElem.mul ⟨1, by decide⟩ x2) (GlElem.mul ⟨2, by decide⟩ x3) =
      y.s3 := by
      dsimp only [y, applyME, mat4MulVec, circ2311Mat, dot4]
      simp only [GlElem.mul_zero_right, GlElem.add_zero_left, GlElem.add_zero_right]
    have not_0_1 : ¬(y.s0 = GlElem.zero ∧ y.s1 = GlElem.zero) := by
      rintro ⟨zr1, zr2⟩
      rw [zr1] at eq_y0; rw [zr2] at eq_y1
      have hzero := (solve2x2_zero ⟨1, by decide⟩ ⟨1, by decide⟩ ⟨3, by decide⟩ ⟨1,
        by decide⟩ x2 x3 eq_y0 eq_y1 (by decide)).1
      exact h2 hzero
    have not_0_2 : ¬(y.s0 = GlElem.zero ∧ y.s2 = GlElem.zero) := by
      rintro ⟨zr1, zr2⟩
      rw [zr1] at eq_y0; rw [zr2] at eq_y2
      have hzero := (solve2x2_zero ⟨1, by decide⟩ ⟨1, by decide⟩ ⟨2, by decide⟩ ⟨3,
        by decide⟩ x2 x3 eq_y0 eq_y2 (by decide)).1
      exact h2 hzero
    have not_0_3 : ¬(y.s0 = GlElem.zero ∧ y.s3 = GlElem.zero) := by
      rintro ⟨zr1, zr2⟩
      rw [zr1] at eq_y0; rw [zr2] at eq_y3
      have hzero := (solve2x2_zero ⟨1, by decide⟩ ⟨1, by decide⟩ ⟨1, by decide⟩ ⟨2,
        by decide⟩ x2 x3 eq_y0 eq_y3 (by decide)).1
      exact h2 hzero
    have not_1_2 : ¬(y.s1 = GlElem.zero ∧ y.s2 = GlElem.zero) := by
      rintro ⟨zr1, zr2⟩
      rw [zr1] at eq_y1; rw [zr2] at eq_y2
      have hzero := (solve2x2_zero ⟨3, by decide⟩ ⟨1, by decide⟩ ⟨2, by decide⟩ ⟨3,
        by decide⟩ x2 x3 eq_y1 eq_y2 (by decide)).1
      exact h2 hzero
    have not_1_3 : ¬(y.s1 = GlElem.zero ∧ y.s3 = GlElem.zero) := by
      rintro ⟨zr1, zr2⟩
      rw [zr1] at eq_y1; rw [zr2] at eq_y3
      have hzero := (solve2x2_zero ⟨3, by decide⟩ ⟨1, by decide⟩ ⟨1, by decide⟩ ⟨2,
        by decide⟩ x2 x3 eq_y1 eq_y3 (by decide)).1
      exact h2 hzero
    have not_2_3 : ¬(y.s2 = GlElem.zero ∧ y.s3 = GlElem.zero) := by
      rintro ⟨zr1, zr2⟩
      rw [zr1] at eq_y2; rw [zr2] at eq_y3
      have hzero := (solve2x2_zero ⟨2, by decide⟩ ⟨3, by decide⟩ ⟨1, by decide⟩ ⟨2,
        by decide⟩ x2 x3 eq_y2 eq_y3 (by decide)).1
      exact h2 hzero
    change hammingWeight4 ⟨GlElem.zero, GlElem.zero, x2, x3⟩ + hammingWeight4 y ≥ 5
    unfold hammingWeight4; dsimp only
    simp only [h2, h3, ↓reduceIte]
    by_cases zy0 : y.s0 = GlElem.zero <;> by_cases zy1 : y.s1 = GlElem.zero <;>
    by_cases zy2 : y.s2 = GlElem.zero <;> by_cases zy3 : y.s3 = GlElem.zero
    · exact absurd ⟨zy0, zy1⟩ not_0_1
    · exact absurd ⟨zy0, zy1⟩ not_0_1
    · exact absurd ⟨zy0, zy1⟩ not_0_1
    · exact absurd ⟨zy0, zy1⟩ not_0_1
    · exact absurd ⟨zy0, zy2⟩ not_0_2
    · exact absurd ⟨zy0, zy2⟩ not_0_2
    · exact absurd ⟨zy0, zy3⟩ not_0_3
    · simp only [zy0, zy1, zy2, zy3, ↓reduceIte]; decide
    · exact absurd ⟨zy1, zy2⟩ not_1_2
    · exact absurd ⟨zy1, zy2⟩ not_1_2
    · exact absurd ⟨zy1, zy3⟩ not_1_3
    · simp only [zy0, zy1, zy2, zy3, ↓reduceIte]; decide
    · exact absurd ⟨zy2, zy3⟩ not_2_3
    · simp only [zy0, zy1, zy2, zy3, ↓reduceIte]; decide
    · simp only [zy0, zy1, zy2, zy3, ↓reduceIte]; decide
    · simp only [zy0, zy1, zy2, zy3, ↓reduceIte]; decide
  ·
    subst h0
    subst h2
    subst h3
    have hy0 : (applyME ⟨GlElem.zero, x1, GlElem.zero, GlElem.zero⟩).s0 ≠ GlElem.zero := by
      simp only [applyME, mat4MulVec, circ2311Mat, dot4, GlElem.mul_zero_right,
        GlElem.add_zero_left, GlElem.add_zero_right]
      exact gl_mul_ne_zero c3ne h1
    have hy1 : (applyME ⟨GlElem.zero, x1, GlElem.zero, GlElem.zero⟩).s1 ≠ GlElem.zero := by
      simp only [applyME, mat4MulVec, circ2311Mat, dot4, GlElem.mul_zero_right,
        GlElem.add_zero_left, GlElem.add_zero_right]
      exact gl_mul_ne_zero c2ne h1
    have hy2 : (applyME ⟨GlElem.zero, x1, GlElem.zero, GlElem.zero⟩).s2 ≠ GlElem.zero := by
      simp only [applyME, mat4MulVec, circ2311Mat, dot4, GlElem.mul_zero_right,
        GlElem.add_zero_left, GlElem.add_zero_right]
      exact gl_mul_ne_zero c1ne h1
    have hy3 : (applyME ⟨GlElem.zero, x1, GlElem.zero, GlElem.zero⟩).s3 ≠ GlElem.zero := by
      simp only [applyME, mat4MulVec, circ2311Mat, dot4, GlElem.mul_zero_right,
        GlElem.add_zero_left, GlElem.add_zero_right]
      exact gl_mul_ne_zero c1ne h1
    unfold hammingWeight4; dsimp only
    simp only [h1, hy0, hy1, hy2, hy3, ↓reduceIte]; decide
  ·
    subst h0
    subst h2
    let y := applyME ⟨GlElem.zero, x1, GlElem.zero, x3⟩
    have eq_y0 : GlElem.add (GlElem.mul ⟨3, by decide⟩ x1) (GlElem.mul ⟨1, by decide⟩ x3) =
      y.s0 := by
      dsimp only [y, applyME, mat4MulVec, circ2311Mat, dot4]
      simp only [GlElem.mul_zero_right, GlElem.add_zero_left]
    have eq_y1 : GlElem.add (GlElem.mul ⟨2, by decide⟩ x1) (GlElem.mul ⟨1, by decide⟩ x3) =
      y.s1 := by
      dsimp only [y, applyME, mat4MulVec, circ2311Mat, dot4]
      simp only [GlElem.mul_zero_right, GlElem.add_zero_left]
    have eq_y2 : GlElem.add (GlElem.mul ⟨1, by decide⟩ x1) (GlElem.mul ⟨3, by decide⟩ x3) =
      y.s2 := by
      dsimp only [y, applyME, mat4MulVec, circ2311Mat, dot4]
      simp only [GlElem.mul_zero_right, GlElem.add_zero_left]
    have eq_y3 : GlElem.add (GlElem.mul ⟨1, by decide⟩ x1) (GlElem.mul ⟨2, by decide⟩ x3) =
      y.s3 := by
      dsimp only [y, applyME, mat4MulVec, circ2311Mat, dot4]
      simp only [GlElem.mul_zero_right, GlElem.add_zero_left]
    have not_0_1 : ¬(y.s0 = GlElem.zero ∧ y.s1 = GlElem.zero) := by
      rintro ⟨zr1, zr2⟩
      rw [zr1] at eq_y0; rw [zr2] at eq_y1
      have hzero := (solve2x2_zero ⟨3, by decide⟩ ⟨1, by decide⟩ ⟨2, by decide⟩ ⟨1,
        by decide⟩ x1 x3 eq_y0 eq_y1 (by decide)).1
      exact h1 hzero
    have not_0_2 : ¬(y.s0 = GlElem.zero ∧ y.s2 = GlElem.zero) := by
      rintro ⟨zr1, zr2⟩
      rw [zr1] at eq_y0; rw [zr2] at eq_y2
      have hzero := (solve2x2_zero ⟨3, by decide⟩ ⟨1, by decide⟩ ⟨1, by decide⟩ ⟨3,
        by decide⟩ x1 x3 eq_y0 eq_y2 (by decide)).1
      exact h1 hzero
    have not_0_3 : ¬(y.s0 = GlElem.zero ∧ y.s3 = GlElem.zero) := by
      rintro ⟨zr1, zr2⟩
      rw [zr1] at eq_y0; rw [zr2] at eq_y3
      have hzero := (solve2x2_zero ⟨3, by decide⟩ ⟨1, by decide⟩ ⟨1, by decide⟩ ⟨2,
        by decide⟩ x1 x3 eq_y0 eq_y3 (by decide)).1
      exact h1 hzero
    have not_1_2 : ¬(y.s1 = GlElem.zero ∧ y.s2 = GlElem.zero) := by
      rintro ⟨zr1, zr2⟩
      rw [zr1] at eq_y1; rw [zr2] at eq_y2
      have hzero := (solve2x2_zero ⟨2, by decide⟩ ⟨1, by decide⟩ ⟨1, by decide⟩ ⟨3,
        by decide⟩ x1 x3 eq_y1 eq_y2 (by decide)).1
      exact h1 hzero
    have not_1_3 : ¬(y.s1 = GlElem.zero ∧ y.s3 = GlElem.zero) := by
      rintro ⟨zr1, zr2⟩
      rw [zr1] at eq_y1; rw [zr2] at eq_y3
      have hzero := (solve2x2_zero ⟨2, by decide⟩ ⟨1, by decide⟩ ⟨1, by decide⟩ ⟨2,
        by decide⟩ x1 x3 eq_y1 eq_y3 (by decide)).1
      exact h1 hzero
    have not_2_3 : ¬(y.s2 = GlElem.zero ∧ y.s3 = GlElem.zero) := by
      rintro ⟨zr1, zr2⟩
      rw [zr1] at eq_y2; rw [zr2] at eq_y3
      have hzero := (solve2x2_zero ⟨1, by decide⟩ ⟨3, by decide⟩ ⟨1, by decide⟩ ⟨2,
        by decide⟩ x1 x3 eq_y2 eq_y3 (by decide)).1
      exact h1 hzero
    change hammingWeight4 ⟨GlElem.zero, x1, GlElem.zero, x3⟩ + hammingWeight4 y ≥ 5
    unfold hammingWeight4; dsimp only
    simp only [h1, h3, ↓reduceIte]
    by_cases zy0 : y.s0 = GlElem.zero <;> by_cases zy1 : y.s1 = GlElem.zero <;>
    by_cases zy2 : y.s2 = GlElem.zero <;> by_cases zy3 : y.s3 = GlElem.zero
    · exact absurd ⟨zy0, zy1⟩ not_0_1
    · exact absurd ⟨zy0, zy1⟩ not_0_1
    · exact absurd ⟨zy0, zy1⟩ not_0_1
    · exact absurd ⟨zy0, zy1⟩ not_0_1
    · exact absurd ⟨zy0, zy2⟩ not_0_2
    · exact absurd ⟨zy0, zy2⟩ not_0_2
    · exact absurd ⟨zy0, zy3⟩ not_0_3
    · simp only [zy0, zy1, zy2, zy3, ↓reduceIte]; decide
    · exact absurd ⟨zy1, zy2⟩ not_1_2
    · exact absurd ⟨zy1, zy2⟩ not_1_2
    · exact absurd ⟨zy1, zy3⟩ not_1_3
    · simp only [zy0, zy1, zy2, zy3, ↓reduceIte]; decide
    · exact absurd ⟨zy2, zy3⟩ not_2_3
    · simp only [zy0, zy1, zy2, zy3, ↓reduceIte]; decide
    · simp only [zy0, zy1, zy2, zy3, ↓reduceIte]; decide
    · simp only [zy0, zy1, zy2, zy3, ↓reduceIte]; decide
  ·
    subst h0
    subst h3
    let y := applyME ⟨GlElem.zero, x1, x2, GlElem.zero⟩
    have eq_y0 : GlElem.add (GlElem.mul ⟨3, by decide⟩ x1) (GlElem.mul ⟨1, by decide⟩ x2) =
      y.s0 := by
      dsimp only [y, applyME, mat4MulVec, circ2311Mat, dot4]
      simp only [GlElem.mul_zero_right, GlElem.add_zero_left, GlElem.add_zero_right]
    have eq_y1 : GlElem.add (GlElem.mul ⟨2, by decide⟩ x1) (GlElem.mul ⟨3, by decide⟩ x2) =
      y.s1 := by
      dsimp only [y, applyME, mat4MulVec, circ2311Mat, dot4]
      simp only [GlElem.mul_zero_right, GlElem.add_zero_left, GlElem.add_zero_right]
    have eq_y2 : GlElem.add (GlElem.mul ⟨1, by decide⟩ x1) (GlElem.mul ⟨2, by decide⟩ x2) =
      y.s2 := by
      dsimp only [y, applyME, mat4MulVec, circ2311Mat, dot4]
      simp only [GlElem.mul_zero_right, GlElem.add_zero_left, GlElem.add_zero_right]
    have eq_y3 : GlElem.add (GlElem.mul ⟨1, by decide⟩ x1) (GlElem.mul ⟨1, by decide⟩ x2) =
      y.s3 := by
      dsimp only [y, applyME, mat4MulVec, circ2311Mat, dot4]
      simp only [GlElem.mul_zero_right, GlElem.add_zero_left, GlElem.add_zero_right]
    have not_0_1 : ¬(y.s0 = GlElem.zero ∧ y.s1 = GlElem.zero) := by
      rintro ⟨zr1, zr2⟩
      rw [zr1] at eq_y0; rw [zr2] at eq_y1
      have hzero := (solve2x2_zero ⟨3, by decide⟩ ⟨1, by decide⟩ ⟨2, by decide⟩ ⟨3,
        by decide⟩ x1 x2 eq_y0 eq_y1 (by decide)).1
      exact h1 hzero
    have not_0_2 : ¬(y.s0 = GlElem.zero ∧ y.s2 = GlElem.zero) := by
      rintro ⟨zr1, zr2⟩
      rw [zr1] at eq_y0; rw [zr2] at eq_y2
      have hzero := (solve2x2_zero ⟨3, by decide⟩ ⟨1, by decide⟩ ⟨1, by decide⟩ ⟨2,
        by decide⟩ x1 x2 eq_y0 eq_y2 (by decide)).1
      exact h1 hzero
    have not_0_3 : ¬(y.s0 = GlElem.zero ∧ y.s3 = GlElem.zero) := by
      rintro ⟨zr1, zr2⟩
      rw [zr1] at eq_y0; rw [zr2] at eq_y3
      have hzero := (solve2x2_zero ⟨3, by decide⟩ ⟨1, by decide⟩ ⟨1, by decide⟩ ⟨1,
        by decide⟩ x1 x2 eq_y0 eq_y3 (by decide)).1
      exact h1 hzero
    have not_1_2 : ¬(y.s1 = GlElem.zero ∧ y.s2 = GlElem.zero) := by
      rintro ⟨zr1, zr2⟩
      rw [zr1] at eq_y1; rw [zr2] at eq_y2
      have hzero := (solve2x2_zero ⟨2, by decide⟩ ⟨3, by decide⟩ ⟨1, by decide⟩ ⟨2,
        by decide⟩ x1 x2 eq_y1 eq_y2 (by decide)).1
      exact h1 hzero
    have not_1_3 : ¬(y.s1 = GlElem.zero ∧ y.s3 = GlElem.zero) := by
      rintro ⟨zr1, zr2⟩
      rw [zr1] at eq_y1; rw [zr2] at eq_y3
      have hzero := (solve2x2_zero ⟨2, by decide⟩ ⟨3, by decide⟩ ⟨1, by decide⟩ ⟨1,
        by decide⟩ x1 x2 eq_y1 eq_y3 (by decide)).1
      exact h1 hzero
    have not_2_3 : ¬(y.s2 = GlElem.zero ∧ y.s3 = GlElem.zero) := by
      rintro ⟨zr1, zr2⟩
      rw [zr1] at eq_y2; rw [zr2] at eq_y3
      have hzero := (solve2x2_zero ⟨1, by decide⟩ ⟨2, by decide⟩ ⟨1, by decide⟩ ⟨1,
        by decide⟩ x1 x2 eq_y2 eq_y3 (by decide)).1
      exact h1 hzero
    change hammingWeight4 ⟨GlElem.zero, x1, x2, GlElem.zero⟩ + hammingWeight4 y ≥ 5
    unfold hammingWeight4; dsimp only
    simp only [h1, h2, ↓reduceIte]
    by_cases zy0 : y.s0 = GlElem.zero <;> by_cases zy1 : y.s1 = GlElem.zero <;>
    by_cases zy2 : y.s2 = GlElem.zero <;> by_cases zy3 : y.s3 = GlElem.zero
    · exact absurd ⟨zy0, zy1⟩ not_0_1
    · exact absurd ⟨zy0, zy1⟩ not_0_1
    · exact absurd ⟨zy0, zy1⟩ not_0_1
    · exact absurd ⟨zy0, zy1⟩ not_0_1
    · exact absurd ⟨zy0, zy2⟩ not_0_2
    · exact absurd ⟨zy0, zy2⟩ not_0_2
    · exact absurd ⟨zy0, zy3⟩ not_0_3
    · simp only [zy0, zy1, zy2, zy3, ↓reduceIte]; decide
    · exact absurd ⟨zy1, zy2⟩ not_1_2
    · exact absurd ⟨zy1, zy2⟩ not_1_2
    · exact absurd ⟨zy1, zy3⟩ not_1_3
    · simp only [zy0, zy1, zy2, zy3, ↓reduceIte]; decide
    · exact absurd ⟨zy2, zy3⟩ not_2_3
    · simp only [zy0, zy1, zy2, zy3, ↓reduceIte]; decide
    · simp only [zy0, zy1, zy2, zy3, ↓reduceIte]; decide
    · simp only [zy0, zy1, zy2, zy3, ↓reduceIte]; decide
  ·
    subst h0
    let y := applyME ⟨GlElem.zero, x1, x2, x3⟩
    have eq_y0 : GlElem.add (GlElem.mul ⟨3, by decide⟩ x1) (GlElem.add (GlElem.mul ⟨1,
      by decide⟩ x2) (GlElem.mul ⟨1, by decide⟩ x3)) = y.s0 := by
      dsimp only [y, applyME, mat4MulVec, circ2311Mat, dot4]
      simp only [GlElem.mul_zero_right, GlElem.add_zero_left]
    have eq_y1 : GlElem.add (GlElem.mul ⟨2, by decide⟩ x1) (GlElem.add (GlElem.mul ⟨3,
      by decide⟩ x2) (GlElem.mul ⟨1, by decide⟩ x3)) = y.s1 := by
      dsimp only [y, applyME, mat4MulVec, circ2311Mat, dot4]
      simp only [GlElem.mul_zero_right, GlElem.add_zero_left]
    have eq_y2 : GlElem.add (GlElem.mul ⟨1, by decide⟩ x1) (GlElem.add (GlElem.mul ⟨2,
      by decide⟩ x2) (GlElem.mul ⟨3, by decide⟩ x3)) = y.s2 := by
      dsimp only [y, applyME, mat4MulVec, circ2311Mat, dot4]
      simp only [GlElem.mul_zero_right, GlElem.add_zero_left]
    have eq_y3 : GlElem.add (GlElem.mul ⟨1, by decide⟩ x1) (GlElem.add (GlElem.mul ⟨1,
      by decide⟩ x2) (GlElem.mul ⟨2, by decide⟩ x3)) = y.s3 := by
      dsimp only [y, applyME, mat4MulVec, circ2311Mat, dot4]
      simp only [GlElem.mul_zero_right, GlElem.add_zero_left]
    have not_0_1_2 : ¬(y.s0 = GlElem.zero ∧ y.s1 = GlElem.zero ∧ y.s2 = GlElem.zero) := by
      rintro ⟨zr1, zr2, zr3⟩
      rw [zr1] at eq_y0; rw [zr2] at eq_y1; rw [zr3] at eq_y2
      have hzero := solve3x3_zero_first ⟨3, by decide⟩ ⟨1, by decide⟩ ⟨1, by decide⟩ ⟨2,
        by decide⟩ ⟨3, by decide⟩ ⟨1, by decide⟩ ⟨1, by decide⟩ ⟨2, by decide⟩ ⟨3,
          by decide⟩ x1 x2 x3 eq_y0 eq_y1 eq_y2 (by decide)
      exact h1 hzero
    have not_0_1_3 : ¬(y.s0 = GlElem.zero ∧ y.s1 = GlElem.zero ∧ y.s3 = GlElem.zero) := by
      rintro ⟨zr1, zr2, zr3⟩
      rw [zr1] at eq_y0; rw [zr2] at eq_y1; rw [zr3] at eq_y3
      have hzero := solve3x3_zero_first ⟨3, by decide⟩ ⟨1, by decide⟩ ⟨1, by decide⟩ ⟨2,
        by decide⟩ ⟨3, by decide⟩ ⟨1, by decide⟩ ⟨1, by decide⟩ ⟨1, by decide⟩ ⟨2,
          by decide⟩ x1 x2 x3 eq_y0 eq_y1 eq_y3 (by decide)
      exact h1 hzero
    have not_0_2_3 : ¬(y.s0 = GlElem.zero ∧ y.s2 = GlElem.zero ∧ y.s3 = GlElem.zero) := by
      rintro ⟨zr1, zr2, zr3⟩
      rw [zr1] at eq_y0; rw [zr2] at eq_y2; rw [zr3] at eq_y3
      have hzero := solve3x3_zero_first ⟨3, by decide⟩ ⟨1, by decide⟩ ⟨1, by decide⟩ ⟨1,
        by decide⟩ ⟨2, by decide⟩ ⟨3, by decide⟩ ⟨1, by decide⟩ ⟨1, by decide⟩ ⟨2,
          by decide⟩ x1 x2 x3 eq_y0 eq_y2 eq_y3 (by decide)
      exact h1 hzero
    have not_1_2_3 : ¬(y.s1 = GlElem.zero ∧ y.s2 = GlElem.zero ∧ y.s3 = GlElem.zero) := by
      rintro ⟨zr1, zr2, zr3⟩
      rw [zr1] at eq_y1; rw [zr2] at eq_y2; rw [zr3] at eq_y3
      have hzero := solve3x3_zero_first ⟨2, by decide⟩ ⟨3, by decide⟩ ⟨1, by decide⟩ ⟨1,
        by decide⟩ ⟨2, by decide⟩ ⟨3, by decide⟩ ⟨1, by decide⟩ ⟨1, by decide⟩ ⟨2,
          by decide⟩ x1 x2 x3 eq_y1 eq_y2 eq_y3 (by decide)
      exact h1 hzero
    change hammingWeight4 ⟨GlElem.zero, x1, x2, x3⟩ + hammingWeight4 y ≥ 5
    unfold hammingWeight4; dsimp only
    simp only [h1, h2, h3, ↓reduceIte]
    by_cases zy0 : y.s0 = GlElem.zero <;> by_cases zy1 : y.s1 = GlElem.zero <;>
    by_cases zy2 : y.s2 = GlElem.zero <;> by_cases zy3 : y.s3 = GlElem.zero
    · exact absurd ⟨zy0, zy1, zy2⟩ not_0_1_2
    · exact absurd ⟨zy0, zy1, zy2⟩ not_0_1_2
    · exact absurd ⟨zy0, zy1, zy3⟩ not_0_1_3
    · simp only [zy0, zy1, zy2, zy3, ↓reduceIte]; decide
    · exact absurd ⟨zy0, zy2, zy3⟩ not_0_2_3
    · simp only [zy0, zy1, zy2, zy3, ↓reduceIte]; decide
    · simp only [zy0, zy1, zy2, zy3, ↓reduceIte]; decide
    · simp only [zy0, zy1, zy2, zy3, ↓reduceIte]; decide
    · exact absurd ⟨zy1, zy2, zy3⟩ not_1_2_3
    · simp only [zy0, zy1, zy2, zy3, ↓reduceIte]; decide
    · simp only [zy0, zy1, zy2, zy3, ↓reduceIte]; decide
    · simp only [zy0, zy1, zy2, zy3, ↓reduceIte]; decide
    · simp only [zy0, zy1, zy2, zy3, ↓reduceIte]; decide
    · simp only [zy0, zy1, zy2, zy3, ↓reduceIte]; decide
    · simp only [zy0, zy1, zy2, zy3, ↓reduceIte]; decide
    · simp only [zy0, zy1, zy2, zy3, ↓reduceIte]; decide
  ·
    subst h1
    subst h2
    subst h3
    have hy0 : (applyME ⟨x0, GlElem.zero, GlElem.zero, GlElem.zero⟩).s0 ≠ GlElem.zero := by
      simp only [applyME, mat4MulVec, circ2311Mat, dot4, GlElem.mul_zero_right,
        GlElem.add_zero_right]
      exact gl_mul_ne_zero c2ne h0
    have hy1 : (applyME ⟨x0, GlElem.zero, GlElem.zero, GlElem.zero⟩).s1 ≠ GlElem.zero := by
      simp only [applyME, mat4MulVec, circ2311Mat, dot4, GlElem.mul_zero_right,
        GlElem.add_zero_right]
      exact gl_mul_ne_zero c1ne h0
    have hy2 : (applyME ⟨x0, GlElem.zero, GlElem.zero, GlElem.zero⟩).s2 ≠ GlElem.zero := by
      simp only [applyME, mat4MulVec, circ2311Mat, dot4, GlElem.mul_zero_right,
        GlElem.add_zero_right]
      exact gl_mul_ne_zero c1ne h0
    have hy3 : (applyME ⟨x0, GlElem.zero, GlElem.zero, GlElem.zero⟩).s3 ≠ GlElem.zero := by
      simp only [applyME, mat4MulVec, circ2311Mat, dot4, GlElem.mul_zero_right,
        GlElem.add_zero_right]
      exact gl_mul_ne_zero c3ne h0
    unfold hammingWeight4; dsimp only
    simp only [h0, hy0, hy1, hy2, hy3, ↓reduceIte]; decide
  ·
    subst h1
    subst h2
    let y := applyME ⟨x0, GlElem.zero, GlElem.zero, x3⟩
    have eq_y0 : GlElem.add (GlElem.mul ⟨2, by decide⟩ x0) (GlElem.mul ⟨1, by decide⟩ x3) =
      y.s0 := by
      dsimp only [y, applyME, mat4MulVec, circ2311Mat, dot4]
      simp only [GlElem.mul_zero_right, GlElem.add_zero_left, GlElem.add_zero_right]
    have eq_y1 : GlElem.add (GlElem.mul ⟨1, by decide⟩ x0) (GlElem.mul ⟨1, by decide⟩ x3) =
      y.s1 := by
      dsimp only [y, applyME, mat4MulVec, circ2311Mat, dot4]
      simp only [GlElem.mul_zero_right, GlElem.add_zero_left, GlElem.add_zero_right]
    have eq_y2 : GlElem.add (GlElem.mul ⟨1, by decide⟩ x0) (GlElem.mul ⟨3, by decide⟩ x3) =
      y.s2 := by
      dsimp only [y, applyME, mat4MulVec, circ2311Mat, dot4]
      simp only [GlElem.mul_zero_right, GlElem.add_zero_left, GlElem.add_zero_right]
    have eq_y3 : GlElem.add (GlElem.mul ⟨3, by decide⟩ x0) (GlElem.mul ⟨2, by decide⟩ x3) =
      y.s3 := by
      dsimp only [y, applyME, mat4MulVec, circ2311Mat, dot4]
      simp only [GlElem.mul_zero_right, GlElem.add_zero_left, GlElem.add_zero_right]
    have not_0_1 : ¬(y.s0 = GlElem.zero ∧ y.s1 = GlElem.zero) := by
      rintro ⟨zr1, zr2⟩
      rw [zr1] at eq_y0; rw [zr2] at eq_y1
      have hzero := (solve2x2_zero ⟨2, by decide⟩ ⟨1, by decide⟩ ⟨1, by decide⟩ ⟨1,
        by decide⟩ x0 x3 eq_y0 eq_y1 (by decide)).1
      exact h0 hzero
    have not_0_2 : ¬(y.s0 = GlElem.zero ∧ y.s2 = GlElem.zero) := by
      rintro ⟨zr1, zr2⟩
      rw [zr1] at eq_y0; rw [zr2] at eq_y2
      have hzero := (solve2x2_zero ⟨2, by decide⟩ ⟨1, by decide⟩ ⟨1, by decide⟩ ⟨3,
        by decide⟩ x0 x3 eq_y0 eq_y2 (by decide)).1
      exact h0 hzero
    have not_0_3 : ¬(y.s0 = GlElem.zero ∧ y.s3 = GlElem.zero) := by
      rintro ⟨zr1, zr2⟩
      rw [zr1] at eq_y0; rw [zr2] at eq_y3
      have hzero := (solve2x2_zero ⟨2, by decide⟩ ⟨1, by decide⟩ ⟨3, by decide⟩ ⟨2,
        by decide⟩ x0 x3 eq_y0 eq_y3 (by decide)).1
      exact h0 hzero
    have not_1_2 : ¬(y.s1 = GlElem.zero ∧ y.s2 = GlElem.zero) := by
      rintro ⟨zr1, zr2⟩
      rw [zr1] at eq_y1; rw [zr2] at eq_y2
      have hzero := (solve2x2_zero ⟨1, by decide⟩ ⟨1, by decide⟩ ⟨1, by decide⟩ ⟨3,
        by decide⟩ x0 x3 eq_y1 eq_y2 (by decide)).1
      exact h0 hzero
    have not_1_3 : ¬(y.s1 = GlElem.zero ∧ y.s3 = GlElem.zero) := by
      rintro ⟨zr1, zr2⟩
      rw [zr1] at eq_y1; rw [zr2] at eq_y3
      have hzero := (solve2x2_zero ⟨1, by decide⟩ ⟨1, by decide⟩ ⟨3, by decide⟩ ⟨2,
        by decide⟩ x0 x3 eq_y1 eq_y3 (by decide)).1
      exact h0 hzero
    have not_2_3 : ¬(y.s2 = GlElem.zero ∧ y.s3 = GlElem.zero) := by
      rintro ⟨zr1, zr2⟩
      rw [zr1] at eq_y2; rw [zr2] at eq_y3
      have hzero := (solve2x2_zero ⟨1, by decide⟩ ⟨3, by decide⟩ ⟨3, by decide⟩ ⟨2,
        by decide⟩ x0 x3 eq_y2 eq_y3 (by decide)).1
      exact h0 hzero
    change hammingWeight4 ⟨x0, GlElem.zero, GlElem.zero, x3⟩ + hammingWeight4 y ≥ 5
    unfold hammingWeight4; dsimp only
    simp only [h0, h3, ↓reduceIte]
    by_cases zy0 : y.s0 = GlElem.zero <;> by_cases zy1 : y.s1 = GlElem.zero <;>
    by_cases zy2 : y.s2 = GlElem.zero <;> by_cases zy3 : y.s3 = GlElem.zero
    · exact absurd ⟨zy0, zy1⟩ not_0_1
    · exact absurd ⟨zy0, zy1⟩ not_0_1
    · exact absurd ⟨zy0, zy1⟩ not_0_1
    · exact absurd ⟨zy0, zy1⟩ not_0_1
    · exact absurd ⟨zy0, zy2⟩ not_0_2
    · exact absurd ⟨zy0, zy2⟩ not_0_2
    · exact absurd ⟨zy0, zy3⟩ not_0_3
    · simp only [zy0, zy1, zy2, zy3, ↓reduceIte]; decide
    · exact absurd ⟨zy1, zy2⟩ not_1_2
    · exact absurd ⟨zy1, zy2⟩ not_1_2
    · exact absurd ⟨zy1, zy3⟩ not_1_3
    · simp only [zy0, zy1, zy2, zy3, ↓reduceIte]; decide
    · exact absurd ⟨zy2, zy3⟩ not_2_3
    · simp only [zy0, zy1, zy2, zy3, ↓reduceIte]; decide
    · simp only [zy0, zy1, zy2, zy3, ↓reduceIte]; decide
    · simp only [zy0, zy1, zy2, zy3, ↓reduceIte]; decide
  ·
    subst h1
    subst h3
    let y := applyME ⟨x0, GlElem.zero, x2, GlElem.zero⟩
    have eq_y0 : GlElem.add (GlElem.mul ⟨2, by decide⟩ x0) (GlElem.mul ⟨1, by decide⟩ x2) =
      y.s0 := by
      dsimp only [y, applyME, mat4MulVec, circ2311Mat, dot4]
      simp only [GlElem.mul_zero_right, GlElem.add_zero_right]
    have eq_y1 : GlElem.add (GlElem.mul ⟨1, by decide⟩ x0) (GlElem.mul ⟨3, by decide⟩ x2) =
      y.s1 := by
      dsimp only [y, applyME, mat4MulVec, circ2311Mat, dot4]
      simp only [GlElem.mul_zero_right, GlElem.add_zero_right]
    have eq_y2 : GlElem.add (GlElem.mul ⟨1, by decide⟩ x0) (GlElem.mul ⟨2, by decide⟩ x2) =
      y.s2 := by
      dsimp only [y, applyME, mat4MulVec, circ2311Mat, dot4]
      simp only [GlElem.mul_zero_right, GlElem.add_zero_right]
    have eq_y3 : GlElem.add (GlElem.mul ⟨3, by decide⟩ x0) (GlElem.mul ⟨1, by decide⟩ x2) =
      y.s3 := by
      dsimp only [y, applyME, mat4MulVec, circ2311Mat, dot4]
      simp only [GlElem.mul_zero_right, GlElem.add_zero_right]
    have not_0_1 : ¬(y.s0 = GlElem.zero ∧ y.s1 = GlElem.zero) := by
      rintro ⟨zr1, zr2⟩
      rw [zr1] at eq_y0; rw [zr2] at eq_y1
      have hzero := (solve2x2_zero ⟨2, by decide⟩ ⟨1, by decide⟩ ⟨1, by decide⟩ ⟨3,
        by decide⟩ x0 x2 eq_y0 eq_y1 (by decide)).1
      exact h0 hzero
    have not_0_2 : ¬(y.s0 = GlElem.zero ∧ y.s2 = GlElem.zero) := by
      rintro ⟨zr1, zr2⟩
      rw [zr1] at eq_y0; rw [zr2] at eq_y2
      have hzero := (solve2x2_zero ⟨2, by decide⟩ ⟨1, by decide⟩ ⟨1, by decide⟩ ⟨2,
        by decide⟩ x0 x2 eq_y0 eq_y2 (by decide)).1
      exact h0 hzero
    have not_0_3 : ¬(y.s0 = GlElem.zero ∧ y.s3 = GlElem.zero) := by
      rintro ⟨zr1, zr2⟩
      rw [zr1] at eq_y0; rw [zr2] at eq_y3
      have hzero := (solve2x2_zero ⟨2, by decide⟩ ⟨1, by decide⟩ ⟨3, by decide⟩ ⟨1,
        by decide⟩ x0 x2 eq_y0 eq_y3 (by decide)).1
      exact h0 hzero
    have not_1_2 : ¬(y.s1 = GlElem.zero ∧ y.s2 = GlElem.zero) := by
      rintro ⟨zr1, zr2⟩
      rw [zr1] at eq_y1; rw [zr2] at eq_y2
      have hzero := (solve2x2_zero ⟨1, by decide⟩ ⟨3, by decide⟩ ⟨1, by decide⟩ ⟨2,
        by decide⟩ x0 x2 eq_y1 eq_y2 (by decide)).1
      exact h0 hzero
    have not_1_3 : ¬(y.s1 = GlElem.zero ∧ y.s3 = GlElem.zero) := by
      rintro ⟨zr1, zr2⟩
      rw [zr1] at eq_y1; rw [zr2] at eq_y3
      have hzero := (solve2x2_zero ⟨1, by decide⟩ ⟨3, by decide⟩ ⟨3, by decide⟩ ⟨1,
        by decide⟩ x0 x2 eq_y1 eq_y3 (by decide)).1
      exact h0 hzero
    have not_2_3 : ¬(y.s2 = GlElem.zero ∧ y.s3 = GlElem.zero) := by
      rintro ⟨zr1, zr2⟩
      rw [zr1] at eq_y2; rw [zr2] at eq_y3
      have hzero := (solve2x2_zero ⟨1, by decide⟩ ⟨2, by decide⟩ ⟨3, by decide⟩ ⟨1,
        by decide⟩ x0 x2 eq_y2 eq_y3 (by decide)).1
      exact h0 hzero
    change hammingWeight4 ⟨x0, GlElem.zero, x2, GlElem.zero⟩ + hammingWeight4 y ≥ 5
    unfold hammingWeight4; dsimp only
    simp only [h0, h2, ↓reduceIte]
    by_cases zy0 : y.s0 = GlElem.zero <;> by_cases zy1 : y.s1 = GlElem.zero <;>
    by_cases zy2 : y.s2 = GlElem.zero <;> by_cases zy3 : y.s3 = GlElem.zero
    · exact absurd ⟨zy0, zy1⟩ not_0_1
    · exact absurd ⟨zy0, zy1⟩ not_0_1
    · exact absurd ⟨zy0, zy1⟩ not_0_1
    · exact absurd ⟨zy0, zy1⟩ not_0_1
    · exact absurd ⟨zy0, zy2⟩ not_0_2
    · exact absurd ⟨zy0, zy2⟩ not_0_2
    · exact absurd ⟨zy0, zy3⟩ not_0_3
    · simp only [zy0, zy1, zy2, zy3, ↓reduceIte]; decide
    · exact absurd ⟨zy1, zy2⟩ not_1_2
    · exact absurd ⟨zy1, zy2⟩ not_1_2
    · exact absurd ⟨zy1, zy3⟩ not_1_3
    · simp only [zy0, zy1, zy2, zy3, ↓reduceIte]; decide
    · exact absurd ⟨zy2, zy3⟩ not_2_3
    · simp only [zy0, zy1, zy2, zy3, ↓reduceIte]; decide
    · simp only [zy0, zy1, zy2, zy3, ↓reduceIte]; decide
    · simp only [zy0, zy1, zy2, zy3, ↓reduceIte]; decide
  ·
    subst h1
    let y := applyME ⟨x0, GlElem.zero, x2, x3⟩
    have eq_y0 : GlElem.add (GlElem.mul ⟨2, by decide⟩ x0) (GlElem.add (GlElem.mul ⟨1,
      by decide⟩ x2) (GlElem.mul ⟨1, by decide⟩ x3)) = y.s0 := by
      dsimp only [y, applyME, mat4MulVec, circ2311Mat, dot4]
      simp only [GlElem.mul_zero_right, GlElem.add_zero_right]
    have eq_y1 : GlElem.add (GlElem.mul ⟨1, by decide⟩ x0) (GlElem.add (GlElem.mul ⟨3,
      by decide⟩ x2) (GlElem.mul ⟨1, by decide⟩ x3)) = y.s1 := by
      dsimp only [y, applyME, mat4MulVec, circ2311Mat, dot4]
      simp only [GlElem.mul_zero_right, GlElem.add_zero_right]
    have eq_y2 : GlElem.add (GlElem.mul ⟨1, by decide⟩ x0) (GlElem.add (GlElem.mul ⟨2,
      by decide⟩ x2) (GlElem.mul ⟨3, by decide⟩ x3)) = y.s2 := by
      dsimp only [y, applyME, mat4MulVec, circ2311Mat, dot4]
      simp only [GlElem.mul_zero_right, GlElem.add_zero_right]
    have eq_y3 : GlElem.add (GlElem.mul ⟨3, by decide⟩ x0) (GlElem.add (GlElem.mul ⟨1,
      by decide⟩ x2) (GlElem.mul ⟨2, by decide⟩ x3)) = y.s3 := by
      dsimp only [y, applyME, mat4MulVec, circ2311Mat, dot4]
      simp only [GlElem.mul_zero_right, GlElem.add_zero_right]
    have not_0_1_2 : ¬(y.s0 = GlElem.zero ∧ y.s1 = GlElem.zero ∧ y.s2 = GlElem.zero) := by
      rintro ⟨zr1, zr2, zr3⟩
      rw [zr1] at eq_y0; rw [zr2] at eq_y1; rw [zr3] at eq_y2
      have hzero := solve3x3_zero_first ⟨2, by decide⟩ ⟨1, by decide⟩ ⟨1, by decide⟩ ⟨1,
        by decide⟩ ⟨3, by decide⟩ ⟨1, by decide⟩ ⟨1, by decide⟩ ⟨2, by decide⟩ ⟨3,
          by decide⟩ x0 x2 x3 eq_y0 eq_y1 eq_y2 (by decide)
      exact h0 hzero
    have not_0_1_3 : ¬(y.s0 = GlElem.zero ∧ y.s1 = GlElem.zero ∧ y.s3 = GlElem.zero) := by
      rintro ⟨zr1, zr2, zr3⟩
      rw [zr1] at eq_y0; rw [zr2] at eq_y1; rw [zr3] at eq_y3
      have hzero := solve3x3_zero_first ⟨2, by decide⟩ ⟨1, by decide⟩ ⟨1, by decide⟩ ⟨1,
        by decide⟩ ⟨3, by decide⟩ ⟨1, by decide⟩ ⟨3, by decide⟩ ⟨1, by decide⟩ ⟨2,
          by decide⟩ x0 x2 x3 eq_y0 eq_y1 eq_y3 (by decide)
      exact h0 hzero
    have not_0_2_3 : ¬(y.s0 = GlElem.zero ∧ y.s2 = GlElem.zero ∧ y.s3 = GlElem.zero) := by
      rintro ⟨zr1, zr2, zr3⟩
      rw [zr1] at eq_y0; rw [zr2] at eq_y2; rw [zr3] at eq_y3
      have hzero := solve3x3_zero_first ⟨2, by decide⟩ ⟨1, by decide⟩ ⟨1, by decide⟩ ⟨1,
        by decide⟩ ⟨2, by decide⟩ ⟨3, by decide⟩ ⟨3, by decide⟩ ⟨1, by decide⟩ ⟨2,
          by decide⟩ x0 x2 x3 eq_y0 eq_y2 eq_y3 (by decide)
      exact h0 hzero
    have not_1_2_3 : ¬(y.s1 = GlElem.zero ∧ y.s2 = GlElem.zero ∧ y.s3 = GlElem.zero) := by
      rintro ⟨zr1, zr2, zr3⟩
      rw [zr1] at eq_y1; rw [zr2] at eq_y2; rw [zr3] at eq_y3
      have hzero := solve3x3_zero_first ⟨1, by decide⟩ ⟨3, by decide⟩ ⟨1, by decide⟩ ⟨1,
        by decide⟩ ⟨2, by decide⟩ ⟨3, by decide⟩ ⟨3, by decide⟩ ⟨1, by decide⟩ ⟨2,
          by decide⟩ x0 x2 x3 eq_y1 eq_y2 eq_y3 (by decide)
      exact h0 hzero
    change hammingWeight4 ⟨x0, GlElem.zero, x2, x3⟩ + hammingWeight4 y ≥ 5
    unfold hammingWeight4; dsimp only
    simp only [h0, h2, h3, ↓reduceIte]
    by_cases zy0 : y.s0 = GlElem.zero <;> by_cases zy1 : y.s1 = GlElem.zero <;>
    by_cases zy2 : y.s2 = GlElem.zero <;> by_cases zy3 : y.s3 = GlElem.zero
    · exact absurd ⟨zy0, zy1, zy2⟩ not_0_1_2
    · exact absurd ⟨zy0, zy1, zy2⟩ not_0_1_2
    · exact absurd ⟨zy0, zy1, zy3⟩ not_0_1_3
    · simp only [zy0, zy1, zy2, zy3, ↓reduceIte]; decide
    · exact absurd ⟨zy0, zy2, zy3⟩ not_0_2_3
    · simp only [zy0, zy1, zy2, zy3, ↓reduceIte]; decide
    · simp only [zy0, zy1, zy2, zy3, ↓reduceIte]; decide
    · simp only [zy0, zy1, zy2, zy3, ↓reduceIte]; decide
    · exact absurd ⟨zy1, zy2, zy3⟩ not_1_2_3
    · simp only [zy0, zy1, zy2, zy3, ↓reduceIte]; decide
    · simp only [zy0, zy1, zy2, zy3, ↓reduceIte]; decide
    · simp only [zy0, zy1, zy2, zy3, ↓reduceIte]; decide
    · simp only [zy0, zy1, zy2, zy3, ↓reduceIte]; decide
    · simp only [zy0, zy1, zy2, zy3, ↓reduceIte]; decide
    · simp only [zy0, zy1, zy2, zy3, ↓reduceIte]; decide
    · simp only [zy0, zy1, zy2, zy3, ↓reduceIte]; decide
  ·
    subst h2
    subst h3
    let y := applyME ⟨x0, x1, GlElem.zero, GlElem.zero⟩
    have eq_y0 : GlElem.add (GlElem.mul ⟨2, by decide⟩ x0) (GlElem.mul ⟨3, by decide⟩ x1) =
      y.s0 := by
      dsimp only [y, applyME, mat4MulVec, circ2311Mat, dot4]
      simp only [GlElem.mul_zero_right, GlElem.add_zero_right]
    have eq_y1 : GlElem.add (GlElem.mul ⟨1, by decide⟩ x0) (GlElem.mul ⟨2, by decide⟩ x1) =
      y.s1 := by
      dsimp only [y, applyME, mat4MulVec, circ2311Mat, dot4]
      simp only [GlElem.mul_zero_right, GlElem.add_zero_right]
    have eq_y2 : GlElem.add (GlElem.mul ⟨1, by decide⟩ x0) (GlElem.mul ⟨1, by decide⟩ x1) =
      y.s2 := by
      dsimp only [y, applyME, mat4MulVec, circ2311Mat, dot4]
      simp only [GlElem.mul_zero_right, GlElem.add_zero_right]
    have eq_y3 : GlElem.add (GlElem.mul ⟨3, by decide⟩ x0) (GlElem.mul ⟨1, by decide⟩ x1) =
      y.s3 := by
      dsimp only [y, applyME, mat4MulVec, circ2311Mat, dot4]
      simp only [GlElem.mul_zero_right, GlElem.add_zero_right]
    have not_0_1 : ¬(y.s0 = GlElem.zero ∧ y.s1 = GlElem.zero) := by
      rintro ⟨zr1, zr2⟩
      rw [zr1] at eq_y0; rw [zr2] at eq_y1
      have hzero := (solve2x2_zero ⟨2, by decide⟩ ⟨3, by decide⟩ ⟨1, by decide⟩ ⟨2,
        by decide⟩ x0 x1 eq_y0 eq_y1 (by decide)).1
      exact h0 hzero
    have not_0_2 : ¬(y.s0 = GlElem.zero ∧ y.s2 = GlElem.zero) := by
      rintro ⟨zr1, zr2⟩
      rw [zr1] at eq_y0; rw [zr2] at eq_y2
      have hzero := (solve2x2_zero ⟨2, by decide⟩ ⟨3, by decide⟩ ⟨1, by decide⟩ ⟨1,
        by decide⟩ x0 x1 eq_y0 eq_y2 (by decide)).1
      exact h0 hzero
    have not_0_3 : ¬(y.s0 = GlElem.zero ∧ y.s3 = GlElem.zero) := by
      rintro ⟨zr1, zr2⟩
      rw [zr1] at eq_y0; rw [zr2] at eq_y3
      have hzero := (solve2x2_zero ⟨2, by decide⟩ ⟨3, by decide⟩ ⟨3, by decide⟩ ⟨1,
        by decide⟩ x0 x1 eq_y0 eq_y3 (by decide)).1
      exact h0 hzero
    have not_1_2 : ¬(y.s1 = GlElem.zero ∧ y.s2 = GlElem.zero) := by
      rintro ⟨zr1, zr2⟩
      rw [zr1] at eq_y1; rw [zr2] at eq_y2
      have hzero := (solve2x2_zero ⟨1, by decide⟩ ⟨2, by decide⟩ ⟨1, by decide⟩ ⟨1,
        by decide⟩ x0 x1 eq_y1 eq_y2 (by decide)).1
      exact h0 hzero
    have not_1_3 : ¬(y.s1 = GlElem.zero ∧ y.s3 = GlElem.zero) := by
      rintro ⟨zr1, zr2⟩
      rw [zr1] at eq_y1; rw [zr2] at eq_y3
      have hzero := (solve2x2_zero ⟨1, by decide⟩ ⟨2, by decide⟩ ⟨3, by decide⟩ ⟨1,
        by decide⟩ x0 x1 eq_y1 eq_y3 (by decide)).1
      exact h0 hzero
    have not_2_3 : ¬(y.s2 = GlElem.zero ∧ y.s3 = GlElem.zero) := by
      rintro ⟨zr1, zr2⟩
      rw [zr1] at eq_y2; rw [zr2] at eq_y3
      have hzero := (solve2x2_zero ⟨1, by decide⟩ ⟨1, by decide⟩ ⟨3, by decide⟩ ⟨1,
        by decide⟩ x0 x1 eq_y2 eq_y3 (by decide)).1
      exact h0 hzero
    change hammingWeight4 ⟨x0, x1, GlElem.zero, GlElem.zero⟩ + hammingWeight4 y ≥ 5
    unfold hammingWeight4; dsimp only
    simp only [h0, h1, ↓reduceIte]
    by_cases zy0 : y.s0 = GlElem.zero <;> by_cases zy1 : y.s1 = GlElem.zero <;>
    by_cases zy2 : y.s2 = GlElem.zero <;> by_cases zy3 : y.s3 = GlElem.zero
    · exact absurd ⟨zy0, zy1⟩ not_0_1
    · exact absurd ⟨zy0, zy1⟩ not_0_1
    · exact absurd ⟨zy0, zy1⟩ not_0_1
    · exact absurd ⟨zy0, zy1⟩ not_0_1
    · exact absurd ⟨zy0, zy2⟩ not_0_2
    · exact absurd ⟨zy0, zy2⟩ not_0_2
    · exact absurd ⟨zy0, zy3⟩ not_0_3
    · simp only [zy0, zy1, zy2, zy3, ↓reduceIte]; decide
    · exact absurd ⟨zy1, zy2⟩ not_1_2
    · exact absurd ⟨zy1, zy2⟩ not_1_2
    · exact absurd ⟨zy1, zy3⟩ not_1_3
    · simp only [zy0, zy1, zy2, zy3, ↓reduceIte]; decide
    · exact absurd ⟨zy2, zy3⟩ not_2_3
    · simp only [zy0, zy1, zy2, zy3, ↓reduceIte]; decide
    · simp only [zy0, zy1, zy2, zy3, ↓reduceIte]; decide
    · simp only [zy0, zy1, zy2, zy3, ↓reduceIte]; decide
  ·
    subst h2
    let y := applyME ⟨x0, x1, GlElem.zero, x3⟩
    have eq_y0 : GlElem.add (GlElem.mul ⟨2, by decide⟩ x0) (GlElem.add (GlElem.mul ⟨3,
      by decide⟩ x1) (GlElem.mul ⟨1, by decide⟩ x3)) = y.s0 := by
      dsimp only [y, applyME, mat4MulVec, circ2311Mat, dot4]
      simp only [GlElem.mul_zero_right, GlElem.add_zero_left, GlElem.add_assoc]
    have eq_y1 : GlElem.add (GlElem.mul ⟨1, by decide⟩ x0) (GlElem.add (GlElem.mul ⟨2,
      by decide⟩ x1) (GlElem.mul ⟨1, by decide⟩ x3)) = y.s1 := by
      dsimp only [y, applyME, mat4MulVec, circ2311Mat, dot4]
      simp only [GlElem.mul_zero_right, GlElem.add_zero_left, GlElem.add_assoc]
    have eq_y2 : GlElem.add (GlElem.mul ⟨1, by decide⟩ x0) (GlElem.add (GlElem.mul ⟨1,
      by decide⟩ x1) (GlElem.mul ⟨3, by decide⟩ x3)) = y.s2 := by
      dsimp only [y, applyME, mat4MulVec, circ2311Mat, dot4]
      simp only [GlElem.mul_zero_right, GlElem.add_zero_left, GlElem.add_assoc]
    have eq_y3 : GlElem.add (GlElem.mul ⟨3, by decide⟩ x0) (GlElem.add (GlElem.mul ⟨1,
      by decide⟩ x1) (GlElem.mul ⟨2, by decide⟩ x3)) = y.s3 := by
      dsimp only [y, applyME, mat4MulVec, circ2311Mat, dot4]
      simp only [GlElem.mul_zero_right, GlElem.add_zero_left, GlElem.add_assoc]
    have not_0_1_2 : ¬(y.s0 = GlElem.zero ∧ y.s1 = GlElem.zero ∧ y.s2 = GlElem.zero) := by
      rintro ⟨zr1, zr2, zr3⟩
      rw [zr1] at eq_y0; rw [zr2] at eq_y1; rw [zr3] at eq_y2
      have hzero := solve3x3_zero_first ⟨2, by decide⟩ ⟨3, by decide⟩ ⟨1, by decide⟩ ⟨1,
        by decide⟩ ⟨2, by decide⟩ ⟨1, by decide⟩ ⟨1, by decide⟩ ⟨1, by decide⟩ ⟨3,
          by decide⟩ x0 x1 x3 eq_y0 eq_y1 eq_y2 (by decide)
      exact h0 hzero
    have not_0_1_3 : ¬(y.s0 = GlElem.zero ∧ y.s1 = GlElem.zero ∧ y.s3 = GlElem.zero) := by
      rintro ⟨zr1, zr2, zr3⟩
      rw [zr1] at eq_y0; rw [zr2] at eq_y1; rw [zr3] at eq_y3
      have hzero := solve3x3_zero_first ⟨2, by decide⟩ ⟨3, by decide⟩ ⟨1, by decide⟩ ⟨1,
        by decide⟩ ⟨2, by decide⟩ ⟨1, by decide⟩ ⟨3, by decide⟩ ⟨1, by decide⟩ ⟨2,
          by decide⟩ x0 x1 x3 eq_y0 eq_y1 eq_y3 (by decide)
      exact h0 hzero
    have not_0_2_3 : ¬(y.s0 = GlElem.zero ∧ y.s2 = GlElem.zero ∧ y.s3 = GlElem.zero) := by
      rintro ⟨zr1, zr2, zr3⟩
      rw [zr1] at eq_y0; rw [zr2] at eq_y2; rw [zr3] at eq_y3
      have hzero := solve3x3_zero_first ⟨2, by decide⟩ ⟨3, by decide⟩ ⟨1, by decide⟩ ⟨1,
        by decide⟩ ⟨1, by decide⟩ ⟨3, by decide⟩ ⟨3, by decide⟩ ⟨1, by decide⟩ ⟨2,
          by decide⟩ x0 x1 x3 eq_y0 eq_y2 eq_y3 (by decide)
      exact h0 hzero
    have not_1_2_3 : ¬(y.s1 = GlElem.zero ∧ y.s2 = GlElem.zero ∧ y.s3 = GlElem.zero) := by
      rintro ⟨zr1, zr2, zr3⟩
      rw [zr1] at eq_y1; rw [zr2] at eq_y2; rw [zr3] at eq_y3
      have hzero := solve3x3_zero_first ⟨1, by decide⟩ ⟨2, by decide⟩ ⟨1, by decide⟩ ⟨1,
        by decide⟩ ⟨1, by decide⟩ ⟨3, by decide⟩ ⟨3, by decide⟩ ⟨1, by decide⟩ ⟨2,
          by decide⟩ x0 x1 x3 eq_y1 eq_y2 eq_y3 (by decide)
      exact h0 hzero
    change hammingWeight4 ⟨x0, x1, GlElem.zero, x3⟩ + hammingWeight4 y ≥ 5
    unfold hammingWeight4; dsimp only
    simp only [h0, h1, h3, ↓reduceIte]
    by_cases zy0 : y.s0 = GlElem.zero <;> by_cases zy1 : y.s1 = GlElem.zero <;>
    by_cases zy2 : y.s2 = GlElem.zero <;> by_cases zy3 : y.s3 = GlElem.zero
    · exact absurd ⟨zy0, zy1, zy2⟩ not_0_1_2
    · exact absurd ⟨zy0, zy1, zy2⟩ not_0_1_2
    · exact absurd ⟨zy0, zy1, zy3⟩ not_0_1_3
    · simp only [zy0, zy1, zy2, zy3, ↓reduceIte]; decide
    · exact absurd ⟨zy0, zy2, zy3⟩ not_0_2_3
    · simp only [zy0, zy1, zy2, zy3, ↓reduceIte]; decide
    · simp only [zy0, zy1, zy2, zy3, ↓reduceIte]; decide
    · simp only [zy0, zy1, zy2, zy3, ↓reduceIte]; decide
    · exact absurd ⟨zy1, zy2, zy3⟩ not_1_2_3
    · simp only [zy0, zy1, zy2, zy3, ↓reduceIte]; decide
    · simp only [zy0, zy1, zy2, zy3, ↓reduceIte]; decide
    · simp only [zy0, zy1, zy2, zy3, ↓reduceIte]; decide
    · simp only [zy0, zy1, zy2, zy3, ↓reduceIte]; decide
    · simp only [zy0, zy1, zy2, zy3, ↓reduceIte]; decide
    · simp only [zy0, zy1, zy2, zy3, ↓reduceIte]; decide
    · simp only [zy0, zy1, zy2, zy3, ↓reduceIte]; decide
  ·
    subst h3
    let y := applyME ⟨x0, x1, x2, GlElem.zero⟩
    have eq_y0 : GlElem.add (GlElem.mul ⟨2, by decide⟩ x0) (GlElem.add (GlElem.mul ⟨3,
      by decide⟩ x1) (GlElem.mul ⟨1, by decide⟩ x2)) = y.s0 := by
      dsimp only [y, applyME, mat4MulVec, circ2311Mat, dot4]
      simp only [GlElem.mul_zero_right, GlElem.add_zero_right, GlElem.add_assoc]
    have eq_y1 : GlElem.add (GlElem.mul ⟨1, by decide⟩ x0) (GlElem.add (GlElem.mul ⟨2,
      by decide⟩ x1) (GlElem.mul ⟨3, by decide⟩ x2)) = y.s1 := by
      dsimp only [y, applyME, mat4MulVec, circ2311Mat, dot4]
      simp only [GlElem.mul_zero_right, GlElem.add_zero_right, GlElem.add_assoc]
    have eq_y2 : GlElem.add (GlElem.mul ⟨1, by decide⟩ x0) (GlElem.add (GlElem.mul ⟨1,
      by decide⟩ x1) (GlElem.mul ⟨2, by decide⟩ x2)) = y.s2 := by
      dsimp only [y, applyME, mat4MulVec, circ2311Mat, dot4]
      simp only [GlElem.mul_zero_right, GlElem.add_zero_right, GlElem.add_assoc]
    have eq_y3 : GlElem.add (GlElem.mul ⟨3, by decide⟩ x0) (GlElem.add (GlElem.mul ⟨1,
      by decide⟩ x1) (GlElem.mul ⟨1, by decide⟩ x2)) = y.s3 := by
      dsimp only [y, applyME, mat4MulVec, circ2311Mat, dot4]
      simp only [GlElem.mul_zero_right, GlElem.add_zero_right, GlElem.add_assoc]
    have not_0_1_2 : ¬(y.s0 = GlElem.zero ∧ y.s1 = GlElem.zero ∧ y.s2 = GlElem.zero) := by
      rintro ⟨zr1, zr2, zr3⟩
      rw [zr1] at eq_y0; rw [zr2] at eq_y1; rw [zr3] at eq_y2
      have hzero := solve3x3_zero_first ⟨2, by decide⟩ ⟨3, by decide⟩ ⟨1, by decide⟩ ⟨1,
        by decide⟩ ⟨2, by decide⟩ ⟨3, by decide⟩ ⟨1, by decide⟩ ⟨1, by decide⟩ ⟨2,
          by decide⟩ x0 x1 x2 eq_y0 eq_y1 eq_y2 (by decide)
      exact h0 hzero
    have not_0_1_3 : ¬(y.s0 = GlElem.zero ∧ y.s1 = GlElem.zero ∧ y.s3 = GlElem.zero) := by
      rintro ⟨zr1, zr2, zr3⟩
      rw [zr1] at eq_y0; rw [zr2] at eq_y1; rw [zr3] at eq_y3
      have hzero := solve3x3_zero_first ⟨2, by decide⟩ ⟨3, by decide⟩ ⟨1, by decide⟩ ⟨1,
        by decide⟩ ⟨2, by decide⟩ ⟨3, by decide⟩ ⟨3, by decide⟩ ⟨1, by decide⟩ ⟨1,
          by decide⟩ x0 x1 x2 eq_y0 eq_y1 eq_y3 (by decide)
      exact h0 hzero
    have not_0_2_3 : ¬(y.s0 = GlElem.zero ∧ y.s2 = GlElem.zero ∧ y.s3 = GlElem.zero) := by
      rintro ⟨zr1, zr2, zr3⟩
      rw [zr1] at eq_y0; rw [zr2] at eq_y2; rw [zr3] at eq_y3
      have hzero := solve3x3_zero_first ⟨2, by decide⟩ ⟨3, by decide⟩ ⟨1, by decide⟩ ⟨1,
        by decide⟩ ⟨1, by decide⟩ ⟨2, by decide⟩ ⟨3, by decide⟩ ⟨1, by decide⟩ ⟨1,
          by decide⟩ x0 x1 x2 eq_y0 eq_y2 eq_y3 (by decide)
      exact h0 hzero
    have not_1_2_3 : ¬(y.s1 = GlElem.zero ∧ y.s2 = GlElem.zero ∧ y.s3 = GlElem.zero) := by
      rintro ⟨zr1, zr2, zr3⟩
      rw [zr1] at eq_y1; rw [zr2] at eq_y2; rw [zr3] at eq_y3
      have hzero := solve3x3_zero_first ⟨1, by decide⟩ ⟨2, by decide⟩ ⟨3, by decide⟩ ⟨1,
        by decide⟩ ⟨1, by decide⟩ ⟨2, by decide⟩ ⟨3, by decide⟩ ⟨1, by decide⟩ ⟨1,
          by decide⟩ x0 x1 x2 eq_y1 eq_y2 eq_y3 (by decide)
      exact h0 hzero
    change hammingWeight4 ⟨x0, x1, x2, GlElem.zero⟩ + hammingWeight4 y ≥ 5
    unfold hammingWeight4; dsimp only
    simp only [h0, h1, h2, ↓reduceIte]
    by_cases zy0 : y.s0 = GlElem.zero <;> by_cases zy1 : y.s1 = GlElem.zero <;>
    by_cases zy2 : y.s2 = GlElem.zero <;> by_cases zy3 : y.s3 = GlElem.zero
    · exact absurd ⟨zy0, zy1, zy2⟩ not_0_1_2
    · exact absurd ⟨zy0, zy1, zy2⟩ not_0_1_2
    · exact absurd ⟨zy0, zy1, zy3⟩ not_0_1_3
    · simp only [zy0, zy1, zy2, zy3, ↓reduceIte]; decide
    · exact absurd ⟨zy0, zy2, zy3⟩ not_0_2_3
    · simp only [zy0, zy1, zy2, zy3, ↓reduceIte]; decide
    · simp only [zy0, zy1, zy2, zy3, ↓reduceIte]; decide
    · simp only [zy0, zy1, zy2, zy3, ↓reduceIte]; decide
    · exact absurd ⟨zy1, zy2, zy3⟩ not_1_2_3
    · simp only [zy0, zy1, zy2, zy3, ↓reduceIte]; decide
    · simp only [zy0, zy1, zy2, zy3, ↓reduceIte]; decide
    · simp only [zy0, zy1, zy2, zy3, ↓reduceIte]; decide
    · simp only [zy0, zy1, zy2, zy3, ↓reduceIte]; decide
    · simp only [zy0, zy1, zy2, zy3, ↓reduceIte]; decide
    · simp only [zy0, zy1, zy2, zy3, ↓reduceIte]; decide
    · simp only [zy0, zy1, zy2, zy3, ↓reduceIte]; decide
  ·
    let y := applyME ⟨x0, x1, x2, x3⟩
    have hy_ne : y ≠ zero4 := by
      intro hy0
      have hback := congrArg applyMEInv hy0
      change applyMEInv (applyME ⟨x0, x1, x2, x3⟩) = applyMEInv zero4 at hback
      rw [applyMEInv_applyME] at hback
      have hz : applyMEInv zero4 = zero4 := by decide
      rw [hz] at hback
      exact h0 (congrArg State4.s0 hback)
    change hammingWeight4 ⟨x0, x1, x2, x3⟩ + hammingWeight4 y ≥ 5
    unfold hammingWeight4; dsimp only
    simp only [h0, h1, h2, h3, ↓reduceIte]
    by_cases zy0 : y.s0 = GlElem.zero <;> by_cases zy1 : y.s1 = GlElem.zero <;>
    by_cases zy2 : y.s2 = GlElem.zero <;> by_cases zy3 : y.s3 = GlElem.zero
    · exfalso; apply hy_ne; exact State4.ext zy0 zy1 zy2 zy3
    · simp only [zy0, zy1, zy2, zy3, ↓reduceIte]; decide
    · simp only [zy0, zy1, zy2, zy3, ↓reduceIte]; decide
    · simp only [zy0, zy1, zy2, zy3, ↓reduceIte]; decide
    · simp only [zy0, zy1, zy2, zy3, ↓reduceIte]; decide
    · simp only [zy0, zy1, zy2, zy3, ↓reduceIte]; decide
    · simp only [zy0, zy1, zy2, zy3, ↓reduceIte]; decide
    · simp only [zy0, zy1, zy2, zy3, ↓reduceIte]; decide
    · simp only [zy0, zy1, zy2, zy3, ↓reduceIte]; decide
    · simp only [zy0, zy1, zy2, zy3, ↓reduceIte]; decide
    · simp only [zy0, zy1, zy2, zy3, ↓reduceIte]; decide
    · simp only [zy0, zy1, zy2, zy3, ↓reduceIte]; decide
    · simp only [zy0, zy1, zy2, zy3, ↓reduceIte]; decide
    · simp only [zy0, zy1, zy2, zy3, ↓reduceIte]; decide
    · simp only [zy0, zy1, zy2, zy3, ↓reduceIte]; decide
    · simp only [zy0, zy1, zy2, zy3, ↓reduceIte]; decide

-- ============================================================================
-- Section 3: Poseidon2 `M_4`, Width-8 (`applyME8`), and Width-12 (`applyME12`)
-- ============================================================================

/-- Poseidon2 `M_4` matrix (`2023/323` §5.1). -/
@[expose] def m4Mat : Mat4 :=
  ⟨⟨⟨5, by decide⟩, ⟨7, by decide⟩, ⟨1, by decide⟩, ⟨3, by decide⟩⟩,
   ⟨⟨4, by decide⟩, ⟨6, by decide⟩, ⟨1, by decide⟩, ⟨1, by decide⟩⟩,
   ⟨⟨1, by decide⟩, ⟨3, by decide⟩, ⟨5, by decide⟩, ⟨7, by decide⟩⟩,
   ⟨⟨1, by decide⟩, ⟨1, by decide⟩, ⟨4, by decide⟩, ⟨6, by decide⟩⟩⟩
/-- Exact algebraic inverse of `M_4` over `GlElem`. -/
@[expose] def m4InvMat : Mat4 :=
  ⟨⟨⟨2305843008676823040, by decide⟩, ⟨11529215043384115201, by decide⟩, ⟨13835058052060938240,
    by decide⟩, ⟨2305843008676823041, by decide⟩⟩, ⟨⟨16140901060737761281, by decide⟩,
      ⟨2305843008676823040, by decide⟩, ⟨9223372034707292161, by decide⟩, ⟨11529215043384115200,
        by decide⟩⟩, ⟨⟨13835058052060938240, by decide⟩, ⟨2305843008676823041, by decide⟩,
          ⟨2305843008676823040, by decide⟩, ⟨11529215043384115201, by decide⟩⟩,
            ⟨⟨9223372034707292161, by decide⟩, ⟨11529215043384115200, by decide⟩,
              ⟨16140901060737761281, by decide⟩, ⟨2305843008676823040, by decide⟩⟩⟩

/-- Apply the width-4 Poseidon2 `M_4` light MDS matrix. -/
@[expose] def applyM4 (s : State4) : State4 := mat4MulVec m4Mat s
/-- Apply the inverse of the width-4 `M_4` matrix. -/
@[expose] def applyM4Inv (s : State4) : State4 := mat4MulVec m4InvMat s

private theorem m4_inv_mul_eq_id : mat4Mul m4InvMat m4Mat = mat4Id := by decide
private theorem m4_mul_inv_eq_id : mat4Mul m4Mat m4InvMat = mat4Id := by decide

theorem applyM4Inv_applyM4 (s : State4) : applyM4Inv (applyM4 s) = s := by
  unfold applyM4Inv applyM4; rw [mat4MulVec_assoc, m4_inv_mul_eq_id, mat4MulVec_id]

theorem applyM4_applyM4Inv (s : State4) : applyM4 (applyM4Inv s) = s := by
  unfold applyM4Inv applyM4; rw [mat4MulVec_assoc, m4_mul_inv_eq_id, mat4MulVec_id]

theorem applyM4_injective {a b : State4} (h : applyM4 a = applyM4 b) : a = b := by
  have h1 := congrArg applyM4Inv h
  rwa [applyM4Inv_applyM4, applyM4Inv_applyM4] at h1

/-- Lower 4 limbs of a `State8`. -/
@[expose] def state8Lo (s : State8) : State4 := ⟨s.s0, s.s1, s.s2, s.s3⟩
/-- Upper 4 limbs of a `State8`. -/
@[expose] def state8Hi (s : State8) : State4 := ⟨s.s4, s.s5, s.s6, s.s7⟩
/-- Concatenate two `State4` blocks into a `State8`. -/
@[expose] def state8Join (a b : State4) : State8 :=
  ⟨a.s0, a.s1, a.s2, a.s3, b.s0, b.s1, b.s2, b.s3⟩

/-- First 4 limbs of a `State12`. -/
@[expose] def state12Lo (s : State12) : State4 := ⟨s.s0, s.s1, s.s2, s.s3⟩
/-- Middle 4 limbs of a `State12`. -/
@[expose] def state12Mid (s : State12) : State4 := ⟨s.s4, s.s5, s.s6, s.s7⟩
/-- Final 4 limbs of a `State12`. -/
@[expose] def state12Hi (s : State12) : State4 := ⟨s.s8, s.s9, s.s10, s.s11⟩
/-- Concatenate three `State4` blocks into a `State12`. -/
@[expose] def state12Join (a b c : State4) : State12 :=
  ⟨a.s0, a.s1, a.s2, a.s3, b.s0, b.s1, b.s2, b.s3, c.s0, c.s1, c.s2, c.s3⟩

/-- Width-8 external linear layer `M_E^{(8)} = circ(2 M_4, M_4)` (`2023/323` §5.1). -/
@[expose] def applyME8 (s : State8) : State8 :=
  let u := applyM4 (state8Lo s)
  let v := applyM4 (state8Hi s)
  let sum := stateAdd u v
  state8Join (stateAdd u sum) (stateAdd v sum)

/-- Multiplicative inverse of `3` in `F_{pGl}`. -/
@[expose] def glInv3 : GlElem := ⟨12297829379609722881, by decide⟩
/-- Multiplicative inverse of `4` in `F_{pGl}`. -/
@[expose] def glInv4 : GlElem := ⟨13835058052060938241, by decide⟩

/-- Inverse of width-8 external linear layer `M_E^{(8)}`. -/
@[expose] def applyME8Inv (y : State8) : State8 :=
  let ya := state8Lo y
  let yb := state8Hi y
  let sum := stateScale glInv3 (stateAdd ya yb)
  state8Join (applyM4Inv (stateSub ya sum)) (applyM4Inv (stateSub yb sum))

private theorem gl_inv3_mul3 (a : GlElem) : GlElem.mul glInv3 (GlElem.mul ⟨3, by decide⟩ a) =
    a := by
  rw [← GlElem.mul_assoc]
  have h3 : GlElem.mul glInv3 ⟨3, by decide⟩ = GlElem.one := by decide
  rw [h3, GlElem.mul_one_left]

private theorem gl_2u_v_add_u_2v (u v : GlElem) :
    GlElem.add (GlElem.add u (GlElem.add u v)) (GlElem.add v (GlElem.add u v)) =
    GlElem.mul ⟨3, by decide⟩ (GlElem.add u v) := by
  have h3_eq : ∀ z : GlElem, GlElem.mul ⟨3, by decide⟩ z = GlElem.add z (GlElem.add z z) := by
    intro z; apply GlElem.ext
    change (3 * z.val) % pGl = (z.val + (z.val + z.val) % pGl) % pGl
    rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, show z.val + (z.val + z.val) = 3 * z.val by omega]
  rw [h3_eq]; ac_rfl

private theorem gl_me8_right_step (a b : GlElem) :
    let sum := GlElem.mul glInv3 (GlElem.add a b)
    let u := GlElem.sub a sum
    let v := GlElem.sub b sum
    GlElem.add u (GlElem.add u v) = a ∧ GlElem.add v (GlElem.add u v) = b := by
  dsimp only
  have h3m : GlElem.mul ⟨3, by decide⟩ glInv3 = GlElem.one := by decide
  have hs3 : GlElem.mul ⟨3, by decide⟩ (GlElem.mul glInv3 (GlElem.add a b)) = GlElem.add a b := by
    rw [← GlElem.mul_assoc, h3m, GlElem.mul_one_left]
  have h3_eq : ∀ z : GlElem, GlElem.mul ⟨3, by decide⟩ z = GlElem.add z (GlElem.add z z) := by
    intro z; apply GlElem.ext
    change (3 * z.val) % pGl = (z.val + (z.val + z.val) % pGl) % pGl
    rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, show z.val + (z.val + z.val) = 3 * z.val by omega]
  let s := GlElem.mul glInv3 (GlElem.add a b)
  have hs_sum : GlElem.add s (GlElem.add s s) = GlElem.add a b := by rw [← h3_eq, hs3]
  have hneg : GlElem.neg (GlElem.add s (GlElem.add s s)) =
      GlElem.add (GlElem.neg s) (GlElem.add (GlElem.neg s) (GlElem.neg s)) := by
    rw [gl_neg_add, gl_neg_add]
  constructor
  · simp only [GlElem.sub_eq_add_neg]
    have eq1 : GlElem.add (GlElem.add a (GlElem.neg s))
      (GlElem.add (GlElem.add a (GlElem.neg s)) (GlElem.add b (GlElem.neg s))) =
        GlElem.add (GlElem.add a (GlElem.add a b)) (GlElem.neg (GlElem.add s (GlElem.add s s)))
          := by
      rw [hneg]; ac_rfl
    rw [eq1, hs_sum, GlElem.add_assoc, GlElem.add_neg_right, GlElem.add_zero_right]
  · simp only [GlElem.sub_eq_add_neg]
    have eq1 : GlElem.add (GlElem.add b (GlElem.neg s))
      (GlElem.add (GlElem.add a (GlElem.neg s)) (GlElem.add b (GlElem.neg s))) =
        GlElem.add (GlElem.add b (GlElem.add a b)) (GlElem.neg (GlElem.add s (GlElem.add s s)))
          := by
      rw [hneg]; ac_rfl
    rw [eq1, hs_sum, GlElem.add_assoc, GlElem.add_neg_right, GlElem.add_zero_right]

theorem applyME8Inv_applyME8 (s : State8) : applyME8Inv (applyME8 s) = s := by
  unfold applyME8Inv applyME8
  dsimp only [state8Lo, state8Hi, state8Join]
  have hadd : stateAdd (stateAdd (applyM4 ⟨s.s0, s.s1, s.s2, s.s3⟩) (stateAdd (applyM4 ⟨s.s0, s.s1,
    s.s2, s.s3⟩) (applyM4 ⟨s.s4, s.s5, s.s6, s.s7⟩)))
                       (stateAdd (applyM4 ⟨s.s4, s.s5, s.s6, s.s7⟩) (stateAdd (applyM4 ⟨s.s0, s.s1,
                         s.s2, s.s3⟩) (applyM4 ⟨s.s4, s.s5, s.s6, s.s7⟩))) =
      stateScale ⟨3, by decide⟩ (stateAdd (applyM4 ⟨s.s0, s.s1, s.s2, s.s3⟩) (applyM4 ⟨s.s4, s.s5,
        s.s6, s.s7⟩)) := by
    apply State4.ext <;> exact gl_2u_v_add_u_2v _ _
  rw [hadd]
  have hscale : stateScale glInv3 (stateScale ⟨3, by decide⟩ (stateAdd (applyM4 ⟨s.s0, s.s1, s.s2,
    s.s3⟩) (applyM4 ⟨s.s4, s.s5, s.s6, s.s7⟩))) =
      stateAdd (applyM4 ⟨s.s0, s.s1, s.s2, s.s3⟩) (applyM4 ⟨s.s4, s.s5, s.s6, s.s7⟩) := by
    apply State4.ext <;> exact gl_inv3_mul3 _
  rw [hscale, stateSub_stateAdd_cancel, stateSub_stateAdd_cancel, applyM4Inv_applyM4,
    applyM4Inv_applyM4]

theorem applyME8_applyME8Inv (y : State8) : applyME8 (applyME8Inv y) = y := by
  unfold applyME8 applyME8Inv
  dsimp only [state8Lo, state8Hi, state8Join]
  rw [applyM4_applyM4Inv, applyM4_applyM4Inv]
  apply State8.ext
  · exact (gl_me8_right_step y.s0 y.s4).1
  · exact (gl_me8_right_step y.s1 y.s5).1
  · exact (gl_me8_right_step y.s2 y.s6).1
  · exact (gl_me8_right_step y.s3 y.s7).1
  · exact (gl_me8_right_step y.s0 y.s4).2
  · exact (gl_me8_right_step y.s1 y.s5).2
  · exact (gl_me8_right_step y.s2 y.s6).2
  · exact (gl_me8_right_step y.s3 y.s7).2

theorem applyME8_injective {a b : State8} (h : applyME8 a = applyME8 b) : a = b := by
  have h1 := congrArg applyME8Inv h
  rwa [applyME8Inv_applyME8, applyME8Inv_applyME8] at h1

/-- Width-12 external linear layer `M_E^{(12)} = circ(2 M_4, M_4, M_4)` (`2023/323` §5.1). -/
@[expose] def applyME12 (s : State12) : State12 :=
  let u := applyM4 (state12Lo s)
  let v := applyM4 (state12Mid s)
  let w := applyM4 (state12Hi s)
  let sum := stateAdd u (stateAdd v w)
  state12Join (stateAdd u sum) (stateAdd v sum) (stateAdd w sum)

/-- Inverse of width-12 external linear layer `M_E^{(12)}`. -/
@[expose] def applyME12Inv (y : State12) : State12 :=
  let ya := state12Lo y
  let yb := state12Mid y
  let yc := state12Hi y
  let sum := stateScale glInv4 (stateAdd ya (stateAdd yb yc))
  state12Join (applyM4Inv (stateSub ya sum)) (applyM4Inv (stateSub yb sum))
    (applyM4Inv (stateSub yc sum))

private theorem gl_inv4_mul4 (a : GlElem) : GlElem.mul glInv4 (GlElem.mul ⟨4, by decide⟩ a) =
    a := by
  rw [← GlElem.mul_assoc]
  have h4 : GlElem.mul glInv4 ⟨4, by decide⟩ = GlElem.one := by decide
  rw [h4, GlElem.mul_one_left]

private theorem gl_sum3_add3 (u v w : GlElem) :
    GlElem.add (GlElem.add u (GlElem.add u (GlElem.add v w)))
               (GlElem.add (GlElem.add v (GlElem.add u (GlElem.add v w)))
                           (GlElem.add w (GlElem.add u (GlElem.add v w)))) =
    GlElem.mul ⟨4, by decide⟩ (GlElem.add u (GlElem.add v w)) := by
  have h4_eq : ∀ z : GlElem, GlElem.mul ⟨4, by decide⟩ z =
    GlElem.add (GlElem.add z z) (GlElem.add z z) := by
    intro z; apply GlElem.ext
    change (4 * z.val) % pGl = ((z.val + z.val) % pGl + (z.val + z.val) % pGl) % pGl
    rw [← Nat.add_mod, show (z.val + z.val) + (z.val + z.val) = 4 * z.val by omega]
  rw [h4_eq]; ac_rfl

private theorem gl_me12_right_step (a b c : GlElem) :
    let sum := GlElem.mul glInv4 (GlElem.add a (GlElem.add b c))
    let u := GlElem.sub a sum
    let v := GlElem.sub b sum
    let w := GlElem.sub c sum
    GlElem.add u (GlElem.add u (GlElem.add v w)) = a ∧
    GlElem.add v (GlElem.add u (GlElem.add v w)) = b ∧
    GlElem.add w (GlElem.add u (GlElem.add v w)) = c := by
  dsimp only
  have h4m : GlElem.mul ⟨4, by decide⟩ glInv4 = GlElem.one := by decide
  have hs4 : GlElem.mul ⟨4, by decide⟩ (GlElem.mul glInv4 (GlElem.add a (GlElem.add b c))) =
    GlElem.add a (GlElem.add b c) := by
    rw [← GlElem.mul_assoc, h4m, GlElem.mul_one_left]
  have h4_eq : ∀ z : GlElem, GlElem.mul ⟨4, by decide⟩ z =
    GlElem.add (GlElem.add z z) (GlElem.add z z) := by
    intro z; apply GlElem.ext
    change (4 * z.val) % pGl = ((z.val + z.val) % pGl + (z.val + z.val) % pGl) % pGl
    rw [← Nat.add_mod, show (z.val + z.val) + (z.val + z.val) = 4 * z.val by omega]
  let s := GlElem.mul glInv4 (GlElem.add a (GlElem.add b c))
  have hs_sum : GlElem.add (GlElem.add s s) (GlElem.add s s) = GlElem.add a (GlElem.add b c) := by
    rw [← h4_eq, hs4]
  have hneg : GlElem.neg (GlElem.add (GlElem.add s s) (GlElem.add s s)) =
      GlElem.add (GlElem.add (GlElem.neg s) (GlElem.neg s))
        (GlElem.add (GlElem.neg s) (GlElem.neg s)) := by
    rw [gl_neg_add, gl_neg_add]
  refine ⟨?_, ?_, ?_⟩
  · simp only [GlElem.sub_eq_add_neg]
    have eq1 : GlElem.add (GlElem.add a (GlElem.neg s))
      (GlElem.add (GlElem.add a (GlElem.neg s))
        (GlElem.add (GlElem.add b (GlElem.neg s)) (GlElem.add c (GlElem.neg s)))) =
        GlElem.add (GlElem.add a (GlElem.add a (GlElem.add b c)))
          (GlElem.neg (GlElem.add (GlElem.add s s) (GlElem.add s s))) := by
      rw [hneg]; ac_rfl
    rw [eq1, hs_sum, GlElem.add_assoc, GlElem.add_neg_right, GlElem.add_zero_right]
  · simp only [GlElem.sub_eq_add_neg]
    have eq1 : GlElem.add (GlElem.add b (GlElem.neg s))
      (GlElem.add (GlElem.add a (GlElem.neg s))
        (GlElem.add (GlElem.add b (GlElem.neg s)) (GlElem.add c (GlElem.neg s)))) =
        GlElem.add (GlElem.add b (GlElem.add a (GlElem.add b c)))
          (GlElem.neg (GlElem.add (GlElem.add s s) (GlElem.add s s))) := by
      rw [hneg]; ac_rfl
    rw [eq1, hs_sum, GlElem.add_assoc, GlElem.add_neg_right, GlElem.add_zero_right]
  · simp only [GlElem.sub_eq_add_neg]
    have eq1 : GlElem.add (GlElem.add c (GlElem.neg s))
      (GlElem.add (GlElem.add a (GlElem.neg s))
        (GlElem.add (GlElem.add b (GlElem.neg s)) (GlElem.add c (GlElem.neg s)))) =
        GlElem.add (GlElem.add c (GlElem.add a (GlElem.add b c)))
          (GlElem.neg (GlElem.add (GlElem.add s s) (GlElem.add s s))) := by
      rw [hneg]; ac_rfl
    rw [eq1, hs_sum, GlElem.add_assoc, GlElem.add_neg_right, GlElem.add_zero_right]

theorem applyME12Inv_applyME12 (s : State12) : applyME12Inv (applyME12 s) = s := by
  unfold applyME12Inv applyME12
  dsimp only [state12Lo, state12Mid, state12Hi, state12Join]
  have hadd : stateAdd (stateAdd (applyM4 ⟨s.s0, s.s1, s.s2, s.s3⟩) (stateAdd (applyM4 ⟨s.s0, s.s1,
    s.s2, s.s3⟩) (stateAdd (applyM4 ⟨s.s4, s.s5, s.s6, s.s7⟩) (applyM4 ⟨s.s8, s.s9, s.s10,
      s.s11⟩))))
                       (stateAdd (stateAdd (applyM4 ⟨s.s4, s.s5, s.s6,
                         s.s7⟩) (stateAdd (applyM4 ⟨s.s0, s.s1, s.s2,
                           s.s3⟩) (stateAdd (applyM4 ⟨s.s4, s.s5, s.s6, s.s7⟩) (applyM4 ⟨s.s8, s.s9,
                             s.s10, s.s11⟩))))
                                 (stateAdd (applyM4 ⟨s.s8, s.s9, s.s10,
                                   s.s11⟩) (stateAdd (applyM4 ⟨s.s0, s.s1, s.s2,
                                     s.s3⟩) (stateAdd (applyM4 ⟨s.s4, s.s5, s.s6,
                                       s.s7⟩) (applyM4 ⟨s.s8, s.s9, s.s10, s.s11⟩))))) =
      stateScale ⟨4, by decide⟩ (stateAdd (applyM4 ⟨s.s0, s.s1, s.s2,
        s.s3⟩) (stateAdd (applyM4 ⟨s.s4, s.s5, s.s6, s.s7⟩) (applyM4 ⟨s.s8, s.s9, s.s10,
          s.s11⟩))) := by
    apply State4.ext <;> exact gl_sum3_add3 _ _ _
  rw [hadd]
  have hscale : stateScale glInv4 (stateScale ⟨4, by decide⟩ (stateAdd (applyM4 ⟨s.s0, s.s1, s.s2,
    s.s3⟩) (stateAdd (applyM4 ⟨s.s4, s.s5, s.s6, s.s7⟩) (applyM4 ⟨s.s8, s.s9, s.s10, s.s11⟩)))) =
      stateAdd (applyM4 ⟨s.s0, s.s1, s.s2, s.s3⟩) (stateAdd (applyM4 ⟨s.s4, s.s5, s.s6,
        s.s7⟩) (applyM4 ⟨s.s8, s.s9, s.s10, s.s11⟩)) := by
    apply State4.ext <;> exact gl_inv4_mul4 _
  rw [hscale, stateSub_stateAdd_cancel, stateSub_stateAdd_cancel, stateSub_stateAdd_cancel,
      applyM4Inv_applyM4, applyM4Inv_applyM4, applyM4Inv_applyM4]

theorem applyME12_applyME12Inv (y : State12) : applyME12 (applyME12Inv y) = y := by
  unfold applyME12 applyME12Inv
  dsimp only [state12Lo, state12Mid, state12Hi, state12Join]
  rw [applyM4_applyM4Inv, applyM4_applyM4Inv, applyM4_applyM4Inv]
  apply State12.ext
  · exact (gl_me12_right_step y.s0 y.s4 y.s8).1
  · exact (gl_me12_right_step y.s1 y.s5 y.s9).1
  · exact (gl_me12_right_step y.s2 y.s6 y.s10).1
  · exact (gl_me12_right_step y.s3 y.s7 y.s11).1
  · exact (gl_me12_right_step y.s0 y.s4 y.s8).2.1
  · exact (gl_me12_right_step y.s1 y.s5 y.s9).2.1
  · exact (gl_me12_right_step y.s2 y.s6 y.s10).2.1
  · exact (gl_me12_right_step y.s3 y.s7 y.s11).2.1
  · exact (gl_me12_right_step y.s0 y.s4 y.s8).2.2
  · exact (gl_me12_right_step y.s1 y.s5 y.s9).2.2
  · exact (gl_me12_right_step y.s2 y.s6 y.s10).2.2
  · exact (gl_me12_right_step y.s3 y.s7 y.s11).2.2

theorem applyME12_injective {a b : State12} (h : applyME12 a = applyME12 b) : a = b := by
  have h1 := congrArg applyME12Inv h
  rwa [applyME12Inv_applyME12, applyME12Inv_applyME12] at h1

-- ============================================================================
-- Section 4: Internal Matrices `M_I^{(t)}` & Generic `O(t)` Sherman-Morrison Inversion
-- ============================================================================

/-- Sum of a list of `GlElem` values. -/
@[expose] def glSumList : List GlElem → GlElem
  | [] => GlElem.zero
  | a :: as => GlElem.add a (glSumList as)

/-- Generic Poseidon2 internal linear layer `(diag(d) + J) * x` on lists. -/
@[expose] def applyMIList (diag x : List GlElem) : List GlElem :=
  let sum := glSumList x
  List.zipWith (fun d xi => GlElem.add (GlElem.mul d xi) sum) diag x

/-- Generic `O(t)` Sherman-Morrison inverse of `applyMIList`. -/
@[expose] def applyMIListInv (diagInv : List GlElem) (invS : GlElem) (y : List GlElem)
  : List GlElem :=
  let invDot := glSumList (List.zipWith GlElem.mul diagInv y)
  let sum := GlElem.mul invS invDot
  List.zipWith (fun di yi => GlElem.mul di (GlElem.sub yi sum)) diagInv y

private theorem glAdd_four (a b c d : GlElem) :
    GlElem.add (GlElem.add a b) (GlElem.add c d) =
    GlElem.add (GlElem.add a c) (GlElem.add b d) := by
  rw [GlElem.add_assoc, ← GlElem.add_assoc b c d, GlElem.add_comm b c,
      GlElem.add_assoc c b d, ← GlElem.add_assoc a]

private theorem glSumList_zipWith_sub_const (ds ys : List GlElem) (c : GlElem) (h : ds.length =
    ys.length) :
    glSumList (List.zipWith (fun di yi => GlElem.mul di (GlElem.sub yi c)) ds ys) =
    GlElem.sub (glSumList (List.zipWith GlElem.mul ds ys)) (GlElem.mul (glSumList ds) c) := by
  induction ds generalizing ys with
  | nil =>
    cases ys with
    | nil => simp [glSumList, GlElem.mul_zero_left, GlElem.sub_self]
    | cons _ _ => exact False.elim (Nat.noConfusion h)
  | cons d ds ih =>
    cases ys with
    | nil => exact False.elim (Nat.noConfusion h)
    | cons y ys =>
      have hlen : ds.length = ys.length := Nat.succ.inj h
      simp only [List.zipWith_cons_cons, glSumList]
      rw [ih ys hlen, GlElem.mul_sub_left, GlElem.mul_add_right,
          GlElem.sub_eq_add_neg, GlElem.sub_eq_add_neg, GlElem.sub_eq_add_neg, gl_neg_add]
      exact glAdd_four _ _ _ _

private theorem applyMIList_dot_expand (diag diagInv x : List GlElem) (sum : GlElem)
    (hinv : List.zipWith GlElem.mul diagInv diag = List.replicate diag.length GlElem.one)
    (hlen : diagInv.length = diag.length) (hx : diag.length = x.length) :
    glSumList
      (List.zipWith GlElem.mul diagInv
        (List.zipWith (fun d xi => GlElem.add (GlElem.mul d xi) sum) diag x)) =
    GlElem.add (glSumList x) (GlElem.mul (glSumList diagInv) sum) := by
  induction diag generalizing diagInv x with
  | nil =>
    cases diagInv with
    | nil =>
      cases x with
      | nil => simp [glSumList, GlElem.mul_zero_left, GlElem.add_zero_left]
      | cons _ _ => exact False.elim (Nat.noConfusion hx)
    | cons _ _ => exact False.elim (Nat.noConfusion hlen)
  | cons d ds ih =>
    cases diagInv with
    | nil => exact False.elim (Nat.noConfusion hlen)
    | cons di dis =>
      cases x with
      | nil => exact False.elim (Nat.noConfusion hx)
      | cons xi xs =>
        simp only [List.length_cons, List.zipWith_cons_cons, List.replicate_succ] at hinv
        have hhd : GlElem.mul di d = GlElem.one := (List.cons.inj hinv).1
        have htl : List.zipWith GlElem.mul dis ds = List.replicate ds.length GlElem.one :=
          (List.cons.inj hinv).2
        simp only [List.zipWith_cons_cons, glSumList, GlElem.mul_add_left, ← GlElem.mul_assoc, hhd,
          GlElem.mul_one_left, GlElem.mul_add_right]
        rw [ih dis xs htl (Nat.succ.inj hlen) (Nat.succ.inj hx)]
        exact glAdd_four _ _ _ _

private theorem applyMIList_inv_recover (diag diagInv x : List GlElem) (sum : GlElem)
    (hinv : List.zipWith GlElem.mul diagInv diag = List.replicate diag.length GlElem.one)
    (hlen : diagInv.length = diag.length) (hx : diag.length = x.length) :
    List.zipWith (fun di yi => GlElem.mul di (GlElem.sub yi sum)) diagInv
      (List.zipWith (fun d xi => GlElem.add (GlElem.mul d xi) sum) diag x) = x := by
  induction diag generalizing diagInv x with
  | nil =>
    cases diagInv with
    | nil =>
      cases x with
      | nil => rfl
      | cons _ _ => exact False.elim (Nat.noConfusion hx)
    | cons _ _ => exact False.elim (Nat.noConfusion hlen)
  | cons d ds ih =>
    cases diagInv with
    | nil => exact False.elim (Nat.noConfusion hlen)
    | cons di dis =>
      cases x with
      | nil => exact False.elim (Nat.noConfusion hx)
      | cons xi xs =>
        simp only [List.length_cons, List.zipWith_cons_cons, List.replicate_succ] at hinv
        have hhd : GlElem.mul di d = GlElem.one := (List.cons.inj hinv).1
        have htl : List.zipWith GlElem.mul dis ds = List.replicate ds.length GlElem.one :=
          (List.cons.inj hinv).2
        simp only [List.zipWith_cons_cons, GlElem.add_sub_cancel, ← GlElem.mul_assoc, hhd]
        rw [GlElem.mul_one_left, ih dis xs htl (Nat.succ.inj hlen) (Nat.succ.inj hx)]

private theorem applyMIList_right_recover (diag diagInv y : List GlElem) (s0 s1 : GlElem)
    (hs : s0 = s1)
    (hinv : List.zipWith GlElem.mul diag diagInv = List.replicate diag.length GlElem.one)
    (hlen : diagInv.length = diag.length) (hy : diag.length = y.length) :
    List.zipWith (fun d xi => GlElem.add (GlElem.mul d xi) s1) diag
      (List.zipWith (fun di yi => GlElem.mul di (GlElem.sub yi s0)) diagInv y) = y := by
  subst hs
  induction diag generalizing diagInv y with
  | nil =>
    cases diagInv with
    | nil =>
      cases y with
      | nil => rfl
      | cons _ _ => exact False.elim (Nat.noConfusion hy)
    | cons _ _ => exact False.elim (Nat.noConfusion hlen)
  | cons d ds ih =>
    cases diagInv with
    | nil => exact False.elim (Nat.noConfusion hlen)
    | cons di dis =>
      cases y with
      | nil => exact False.elim (Nat.noConfusion hy)
      | cons yi ys =>
        simp only [List.length_cons, List.zipWith_cons_cons, List.replicate_succ] at hinv
        have hhd : GlElem.mul d di = GlElem.one := (List.cons.inj hinv).1
        have htl : List.zipWith GlElem.mul ds dis = List.replicate ds.length GlElem.one :=
          (List.cons.inj hinv).2
        simp only [List.zipWith_cons_cons, ← GlElem.mul_assoc, hhd]
        rw [GlElem.mul_one_left]
        have helim : GlElem.add (GlElem.sub yi s0) s0 = yi := by
          rw [GlElem.sub_eq_add_neg, GlElem.add_assoc, GlElem.add_neg_left, GlElem.add_zero_right]
        rw [helim, ih dis ys htl (Nat.succ.inj hlen) (Nat.succ.inj hy)]

theorem applyMIListInv_applyMIList (diag diagInv : List GlElem) (invS : GlElem) (x : List GlElem)
    (hinv : List.zipWith GlElem.mul diagInv diag = List.replicate diag.length GlElem.one)
    (hS : GlElem.mul invS (GlElem.add GlElem.one (glSumList diagInv)) = GlElem.one)
    (hlen : diagInv.length = diag.length) (hx : diag.length = x.length) :
    applyMIListInv diagInv invS (applyMIList diag x) = x := by
  unfold applyMIListInv applyMIList
  dsimp only
  rw [applyMIList_dot_expand diag diagInv x (glSumList x) hinv hlen hx]
  have hfactor : GlElem.add (glSumList x) (GlElem.mul (glSumList diagInv) (glSumList x)) =
      GlElem.mul (GlElem.add GlElem.one (glSumList diagInv)) (glSumList x) := by
    rw [GlElem.mul_add_right, GlElem.mul_one_left]
  rw [hfactor, ← GlElem.mul_assoc, hS, GlElem.mul_one_left]
  exact applyMIList_inv_recover diag diagInv x (glSumList x) hinv hlen hx

theorem applyMIList_applyMIListInv (diag diagInv : List GlElem) (invS : GlElem) (y : List GlElem)
    (hinv : List.zipWith GlElem.mul diag diagInv = List.replicate diag.length GlElem.one)
    (hS : GlElem.mul (GlElem.add GlElem.one (glSumList diagInv)) invS = GlElem.one)
    (hlen : diagInv.length = diag.length) (hy : diag.length = y.length) :
    applyMIList diag (applyMIListInv diagInv invS y) = y := by
  unfold applyMIList applyMIListInv
  dsimp only
  let invDot := glSumList (List.zipWith GlElem.mul diagInv y)
  let s0 := GlElem.mul invS invDot
  have hsum : glSumList (List.zipWith (fun di yi => GlElem.mul di (GlElem.sub yi s0)) diagInv y) =
    s0 := by
    rw [glSumList_zipWith_sub_const diagInv y s0 (by omega)]
    have h1 : GlElem.sub invDot (GlElem.mul (glSumList diagInv) s0) = s0 := by
      have hdot : invDot = GlElem.mul (GlElem.add GlElem.one (glSumList diagInv)) s0 := by
        dsimp only [s0]; rw [← GlElem.mul_assoc, hS, GlElem.mul_one_left]
      rw [hdot, GlElem.mul_add_right, GlElem.mul_one_left, GlElem.sub_eq_add_neg, GlElem.add_assoc,
          GlElem.add_neg_right, GlElem.add_zero_right]
    exact h1
  exact applyMIList_right_recover diag diagInv y s0 _ hsum.symm hinv hlen hy

/-- Project-specific Goldilocks diagonal entries `d_4` for `M_I^{(4)} = diag(d_4) + J`
    (distinct from reference Grain-LFSR/Horizen parameters; inverse and irreducibility proved). -/
@[expose] def d4Diag : List GlElem :=
  [⟨1, by decide⟩, ⟨2, by decide⟩, ⟨4, by decide⟩, ⟨8, by decide⟩]
/-- Elementwise inverses of `d_4`. -/
@[expose] def d4DiagInv : List GlElem :=
  [⟨1, by decide⟩, ⟨9223372034707292161, by decide⟩, ⟨13835058052060938241, by decide⟩,
    ⟨16140901060737761281, by decide⟩]
/-- Sherman-Morrison denominator inverse `(1 + ∑ d_i⁻¹)⁻¹` for `t = 4`. -/
@[expose] def d4InvS : GlElem := ⟨16040647016882247236, by decide⟩

/-- Convert `State4` to a 4-element `List GlElem`. -/
@[expose] def state4ToList (s : State4) : List GlElem := [s.s0, s.s1, s.s2, s.s3]
/-- Convert a 4-element `List GlElem` to `State4` (defaulting to `zero4`). -/
@[expose] def state4OfList : List GlElem → State4
  | [v0, v1, v2, v3] => ⟨v0, v1, v2, v3⟩
  | _ => zero4

private theorem state4OfList_state4ToList (s : State4) : state4OfList (state4ToList s) = s := by
  rcases s with ⟨v0, v1, v2, v3⟩; rfl

/-- Width-4 Poseidon2 internal matrix `M_I^{(4)} = diag(d_4) + J`. -/
@[expose] def applyMI4 (s : State4) : State4 :=
  let sum := GlElem.add (s.s0) (GlElem.add (s.s1) (GlElem.add (s.s2) (s.s3)))
  ⟨GlElem.add (GlElem.mul ⟨1, by decide⟩ s.s0) sum, GlElem.add (GlElem.mul ⟨2, by decide⟩ s.s1) sum,
    GlElem.add (GlElem.mul ⟨4, by decide⟩ s.s2) sum, GlElem.add (GlElem.mul ⟨8,
      by decide⟩ s.s3) sum⟩

/-- Exact `O(t)` Sherman-Morrison inverse of `M_I^{(4)}`. -/
@[expose] def applyMI4Inv (y : State4) : State4 :=
  let invDot := GlElem.add (GlElem.mul ⟨1,
    by decide⟩ y.s0) (GlElem.add (GlElem.mul ⟨9223372034707292161,
      by decide⟩ y.s1) (GlElem.add (GlElem.mul ⟨13835058052060938241,
        by decide⟩ y.s2) (GlElem.mul ⟨16140901060737761281, by decide⟩ y.s3)))
  let sum := GlElem.mul d4InvS invDot
  ⟨GlElem.mul ⟨1, by decide⟩ (GlElem.sub y.s0 sum), GlElem.mul ⟨9223372034707292161,
    by decide⟩ (GlElem.sub y.s1 sum), GlElem.mul ⟨13835058052060938241,
      by decide⟩ (GlElem.sub y.s2 sum), GlElem.mul ⟨16140901060737761281,
        by decide⟩ (GlElem.sub y.s3 sum)⟩

private theorem state4ToList_applyMI4 (s : State4) :
    state4ToList (applyMI4 s) = applyMIList d4Diag (state4ToList s) := by
  rcases s with ⟨v0, v1, v2, v3⟩
  simp only [state4ToList, applyMI4, applyMIList, d4Diag, glSumList, List.zipWith_cons_cons,
    List.zipWith_nil_right, GlElem.add_zero_right]

private theorem state4ToList_applyMI4Inv (y : State4) :
    state4ToList (applyMI4Inv y) = applyMIListInv d4DiagInv d4InvS (state4ToList y) := by
  rcases y with ⟨v0, v1, v2, v3⟩
  simp only [state4ToList, applyMI4Inv, applyMIListInv, d4DiagInv, glSumList,
    List.zipWith_cons_cons, List.zipWith_nil_right, GlElem.add_zero_right]

private theorem d4_zip_inv_left : List.zipWith GlElem.mul d4DiagInv d4Diag =
    List.replicate d4Diag.length GlElem.one := by decide
private theorem d4_zip_inv_right : List.zipWith GlElem.mul d4Diag d4DiagInv =
    List.replicate d4Diag.length GlElem.one := by decide
private theorem d4_S_left : GlElem.mul d4InvS (GlElem.add GlElem.one (glSumList d4DiagInv)) =
    GlElem.one := by decide
private theorem d4_S_right : GlElem.mul (GlElem.add GlElem.one (glSumList d4DiagInv)) d4InvS =
    GlElem.one := by decide

theorem applyMI4Inv_applyMI4 (s : State4) : applyMI4Inv (applyMI4 s) = s := by
  rw [← state4OfList_state4ToList (applyMI4Inv (applyMI4 s)), ← state4OfList_state4ToList s]
  congr 1
  rw [state4ToList_applyMI4Inv, state4ToList_applyMI4]
  exact applyMIListInv_applyMIList d4Diag d4DiagInv d4InvS (state4ToList s)
    d4_zip_inv_left d4_S_left (by decide) (by rcases s with ⟨v0, v1, v2, v3⟩; rfl)

theorem applyMI4_applyMI4Inv (y : State4) : applyMI4 (applyMI4Inv y) = y := by
  rw [← state4OfList_state4ToList (applyMI4 (applyMI4Inv y)), ← state4OfList_state4ToList y]
  congr 1
  rw [state4ToList_applyMI4, state4ToList_applyMI4Inv]
  exact applyMIList_applyMIListInv d4Diag d4DiagInv d4InvS (state4ToList y)
    d4_zip_inv_right d4_S_right (by decide) (by rcases y with ⟨v0, v1, v2, v3⟩; rfl)

theorem applyMI4_injective {a b : State4} (h : applyMI4 a = applyMI4 b) : a = b := by
  have h1 := congrArg applyMI4Inv h
  rwa [applyMI4Inv_applyMI4, applyMI4Inv_applyMI4] at h1

/-- Project-specific Goldilocks diagonal entries `d_8` for `M_I^{(8)} = diag(d_8) + J`
    (distinct from reference Grain-LFSR/Horizen parameters; inverse and irreducibility proved). -/
@[expose] def d8Diag : List GlElem :=
  [⟨1, by decide⟩, ⟨2, by decide⟩, ⟨4, by decide⟩, ⟨8, by decide⟩, ⟨16, by decide⟩, ⟨32, by decide⟩,
    ⟨64, by decide⟩, ⟨262144, by decide⟩]
/-- Elementwise inverses of `d_8`. -/
@[expose] def d8DiagInv : List GlElem :=
  [⟨1, by decide⟩, ⟨9223372034707292161, by decide⟩, ⟨13835058052060938241, by decide⟩,
    ⟨16140901060737761281, by decide⟩, ⟨17293822565076172801, by decide⟩, ⟨17870283317245378561,
      by decide⟩, ⟨18158513693329981441, by decide⟩, ⟨18446673700670423041, by decide⟩]
/-- Sherman-Morrison denominator inverse `(1 + ∑ d_i⁻¹)⁻¹` for `t = 8`. -/
@[expose] def d8InvS : GlElem := ⟨15626291776667131072, by decide⟩

/-- Convert `State8` to an 8-element `List GlElem`. -/
@[expose] def state8ToList (s : State8) : List GlElem :=
  [s.s0, s.s1, s.s2, s.s3, s.s4, s.s5, s.s6, s.s7]
/-- Convert an 8-element `List GlElem` to `State8` (defaulting to `zero8`). -/
@[expose] def state8OfList : List GlElem → State8
  | [v0, v1, v2, v3, v4, v5, v6, v7] => ⟨v0, v1, v2, v3, v4, v5, v6, v7⟩
  | _ => zero8

private theorem state8OfList_state8ToList (s : State8) : state8OfList (state8ToList s) = s := by
  rcases s with ⟨v0, v1, v2, v3, v4, v5, v6, v7⟩; rfl

/-- Width-8 Poseidon2 internal matrix `M_I^{(8)} = diag(d_8) + J`. -/
@[expose] def applyMI8 (s : State8) : State8 :=
  let sum := GlElem.add (s.s0)
    (GlElem.add (s.s1)
      (GlElem.add (s.s2)
        (GlElem.add (s.s3) (GlElem.add (s.s4) (GlElem.add (s.s5) (GlElem.add (s.s6) (s.s7)))))))
  ⟨GlElem.add (GlElem.mul ⟨1, by decide⟩ s.s0) sum, GlElem.add (GlElem.mul ⟨2, by decide⟩ s.s1) sum,
    GlElem.add (GlElem.mul ⟨4, by decide⟩ s.s2) sum,
      GlElem.add (GlElem.mul ⟨8, by decide⟩ s.s3) sum,
      GlElem.add (GlElem.mul ⟨16, by decide⟩ s.s4) sum, GlElem.add (GlElem.mul ⟨32,
        by decide⟩ s.s5) sum, GlElem.add (GlElem.mul ⟨64, by decide⟩ s.s6) sum,
          GlElem.add (GlElem.mul ⟨262144, by decide⟩ s.s7) sum⟩

/-- Exact `O(t)` Sherman-Morrison inverse of `M_I^{(8)}`. -/
@[expose] def applyMI8Inv (y : State8) : State8 :=
  let invDot := GlElem.add (GlElem.mul ⟨1,
    by decide⟩ y.s0) (GlElem.add (GlElem.mul ⟨9223372034707292161,
      by decide⟩ y.s1) (GlElem.add (GlElem.mul ⟨13835058052060938241,
        by decide⟩ y.s2) (GlElem.add (GlElem.mul ⟨16140901060737761281,
          by decide⟩ y.s3) (GlElem.add (GlElem.mul ⟨17293822565076172801,
            by decide⟩ y.s4) (GlElem.add (GlElem.mul ⟨17870283317245378561,
              by decide⟩ y.s5) (GlElem.add (GlElem.mul ⟨18158513693329981441,
                by decide⟩ y.s6) (GlElem.mul ⟨18446673700670423041, by decide⟩ y.s7)))))))
  let sum := GlElem.mul d8InvS invDot
  ⟨GlElem.mul ⟨1, by decide⟩ (GlElem.sub y.s0 sum), GlElem.mul ⟨9223372034707292161,
    by decide⟩ (GlElem.sub y.s1 sum), GlElem.mul ⟨13835058052060938241,
      by decide⟩ (GlElem.sub y.s2 sum), GlElem.mul ⟨16140901060737761281,
        by decide⟩ (GlElem.sub y.s3 sum), GlElem.mul ⟨17293822565076172801,
          by decide⟩ (GlElem.sub y.s4 sum), GlElem.mul ⟨17870283317245378561,
            by decide⟩ (GlElem.sub y.s5 sum), GlElem.mul ⟨18158513693329981441,
              by decide⟩ (GlElem.sub y.s6 sum), GlElem.mul ⟨18446673700670423041,
                by decide⟩ (GlElem.sub y.s7 sum)⟩

private theorem state8ToList_applyMI8 (s : State8) :
    state8ToList (applyMI8 s) = applyMIList d8Diag (state8ToList s) := by
  rcases s with ⟨v0, v1, v2, v3, v4, v5, v6, v7⟩
  simp only [state8ToList, applyMI8, applyMIList, d8Diag, glSumList, List.zipWith_cons_cons,
    List.zipWith_nil_right, GlElem.add_zero_right]

private theorem state8ToList_applyMI8Inv (y : State8) :
    state8ToList (applyMI8Inv y) = applyMIListInv d8DiagInv d8InvS (state8ToList y) := by
  rcases y with ⟨v0, v1, v2, v3, v4, v5, v6, v7⟩
  simp only [state8ToList, applyMI8Inv, applyMIListInv, d8DiagInv, glSumList,
    List.zipWith_cons_cons, List.zipWith_nil_right, GlElem.add_zero_right]

private theorem d8_zip_inv_left : List.zipWith GlElem.mul d8DiagInv d8Diag =
    List.replicate d8Diag.length GlElem.one := by decide
private theorem d8_zip_inv_right : List.zipWith GlElem.mul d8Diag d8DiagInv =
    List.replicate d8Diag.length GlElem.one := by decide
private theorem d8_S_left : GlElem.mul d8InvS (GlElem.add GlElem.one (glSumList d8DiagInv)) =
    GlElem.one := by decide
private theorem d8_S_right : GlElem.mul (GlElem.add GlElem.one (glSumList d8DiagInv)) d8InvS =
    GlElem.one := by decide

theorem applyMI8Inv_applyMI8 (s : State8) : applyMI8Inv (applyMI8 s) = s := by
  have hlist : state8ToList (applyMI8Inv (applyMI8 s)) = state8ToList s := by
    rw [state8ToList_applyMI8Inv, state8ToList_applyMI8]
    exact applyMIListInv_applyMIList d8Diag d8DiagInv d8InvS (state8ToList s)
      d8_zip_inv_left d8_S_left (by decide)
      (by rcases s with ⟨v0, v1, v2, v3, v4, v5, v6, v7⟩; rfl)
  have h1 : applyMI8Inv (applyMI8 s) = state8OfList (state8ToList (applyMI8Inv (applyMI8 s))) :=
    (state8OfList_state8ToList _).symm
  rw [h1, hlist, state8OfList_state8ToList]

theorem applyMI8_applyMI8Inv (y : State8) : applyMI8 (applyMI8Inv y) = y := by
  have hlist : state8ToList (applyMI8 (applyMI8Inv y)) = state8ToList y := by
    rw [state8ToList_applyMI8, state8ToList_applyMI8Inv]
    exact applyMIList_applyMIListInv d8Diag d8DiagInv d8InvS (state8ToList y)
      d8_zip_inv_right d8_S_right (by decide)
      (by rcases y with ⟨v0, v1, v2, v3, v4, v5, v6, v7⟩; rfl)
  have h1 : applyMI8 (applyMI8Inv y) = state8OfList (state8ToList (applyMI8 (applyMI8Inv y))) :=
    (state8OfList_state8ToList _).symm
  rw [h1, hlist, state8OfList_state8ToList]

theorem applyMI8_injective {a b : State8} (h : applyMI8 a = applyMI8 b) : a = b := by
  have h1 := congrArg applyMI8Inv h
  rwa [applyMI8Inv_applyMI8, applyMI8Inv_applyMI8] at h1

/-- Project-specific Goldilocks diagonal entries `d_12` for `M_I^{(12)} = diag(d_12) + J`
    (distinct from reference Grain-LFSR/Horizen parameters; inverse and irreducibility proved). -/
@[expose] def d12Diag : List GlElem :=
  [⟨1, by decide⟩, ⟨2, by decide⟩, ⟨4, by decide⟩, ⟨8, by decide⟩, ⟨16, by decide⟩, ⟨32, by decide⟩,
    ⟨64, by decide⟩, ⟨128, by decide⟩, ⟨256, by decide⟩, ⟨512, by decide⟩, ⟨2048, by decide⟩,
      ⟨262144, by decide⟩]
/-- Elementwise inverses of `d_12`. -/
@[expose] def d12DiagInv : List GlElem :=
  [⟨1, by decide⟩, ⟨9223372034707292161, by decide⟩, ⟨13835058052060938241, by decide⟩,
    ⟨16140901060737761281, by decide⟩, ⟨17293822565076172801, by decide⟩, ⟨17870283317245378561,
      by decide⟩, ⟨18158513693329981441, by decide⟩, ⟨18302628881372282881, by decide⟩,
        ⟨18374686475393433601, by decide⟩, ⟨18410715272404008961, by decide⟩, ⟨18437736870161940481,
          by decide⟩, ⟨18446673700670423041, by decide⟩]
/-- Sherman-Morrison denominator inverse `(1 + ∑ d_i⁻¹)⁻¹` for `t = 12`. -/
@[expose] def d12InvS : GlElem := ⟨5795436715673207722, by decide⟩

/-- Convert `State12` to a 12-element `List GlElem`. -/
@[expose] def state12ToList (s : State12) : List GlElem :=
  [s.s0, s.s1, s.s2, s.s3, s.s4, s.s5, s.s6, s.s7, s.s8, s.s9, s.s10, s.s11]
/-- Convert a 12-element `List GlElem` to `State12` (defaulting to `zero12`). -/
@[expose] def state12OfList : List GlElem → State12
  | [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11] => ⟨v0, v1, v2, v3, v4, v5, v6, v7, v8, v9,
    v10, v11⟩
  | _ => zero12

private theorem state12OfList_state12ToList (s : State12) : state12OfList (state12ToList s) =
    s := by
  rcases s with ⟨v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11⟩; rfl

/-- Width-12 Poseidon2 internal matrix `M_I^{(12)} = diag(d_12) + J`. -/
@[expose] def applyMI12 (s : State12) : State12 :=
  let sum := GlElem.add (s.s0)
    (GlElem.add (s.s1)
      (GlElem.add (s.s2)
        (GlElem.add (s.s3)
          (GlElem.add (s.s4)
            (GlElem.add (s.s5)
              (GlElem.add (s.s6)
                (GlElem.add (s.s7)
                  (GlElem.add (s.s8) (GlElem.add (s.s9) (GlElem.add (s.s10) (s.s11)))))))))))
  ⟨GlElem.add (GlElem.mul ⟨1, by decide⟩ s.s0) sum, GlElem.add (GlElem.mul ⟨2, by decide⟩ s.s1) sum,
    GlElem.add (GlElem.mul ⟨4, by decide⟩ s.s2) sum,
      GlElem.add (GlElem.mul ⟨8, by decide⟩ s.s3) sum,
      GlElem.add (GlElem.mul ⟨16, by decide⟩ s.s4) sum, GlElem.add (GlElem.mul ⟨32,
        by decide⟩ s.s5) sum, GlElem.add (GlElem.mul ⟨64, by decide⟩ s.s6) sum,
          GlElem.add (GlElem.mul ⟨128, by decide⟩ s.s7) sum, GlElem.add (GlElem.mul ⟨256,
            by decide⟩ s.s8) sum, GlElem.add (GlElem.mul ⟨512, by decide⟩ s.s9) sum,
              GlElem.add (GlElem.mul ⟨2048, by decide⟩ s.s10) sum, GlElem.add (GlElem.mul ⟨262144,
                by decide⟩ s.s11) sum⟩

/-- Exact `O(t)` Sherman-Morrison inverse of `M_I^{(12)}`. -/
@[expose] def applyMI12Inv (y : State12) : State12 :=
  let invDot := GlElem.add (GlElem.mul ⟨1,
    by decide⟩ y.s0) (GlElem.add (GlElem.mul ⟨9223372034707292161,
      by decide⟩ y.s1) (GlElem.add (GlElem.mul ⟨13835058052060938241,
        by decide⟩ y.s2) (GlElem.add (GlElem.mul ⟨16140901060737761281,
          by decide⟩ y.s3) (GlElem.add (GlElem.mul ⟨17293822565076172801,
            by decide⟩ y.s4) (GlElem.add (GlElem.mul ⟨17870283317245378561,
              by decide⟩ y.s5) (GlElem.add (GlElem.mul ⟨18158513693329981441,
                by decide⟩ y.s6) (GlElem.add (GlElem.mul ⟨18302628881372282881,
                  by decide⟩ y.s7) (GlElem.add (GlElem.mul ⟨18374686475393433601,
                    by decide⟩ y.s8) (GlElem.add (GlElem.mul ⟨18410715272404008961,
                      by decide⟩ y.s9) (GlElem.add (GlElem.mul ⟨18437736870161940481,
                        by decide⟩ y.s10) (GlElem.mul ⟨18446673700670423041,
                          by decide⟩ y.s11)))))))))))
  let sum := GlElem.mul d12InvS invDot
  ⟨GlElem.mul ⟨1, by decide⟩ (GlElem.sub y.s0 sum), GlElem.mul ⟨9223372034707292161,
    by decide⟩ (GlElem.sub y.s1 sum), GlElem.mul ⟨13835058052060938241,
      by decide⟩ (GlElem.sub y.s2 sum), GlElem.mul ⟨16140901060737761281,
        by decide⟩ (GlElem.sub y.s3 sum), GlElem.mul ⟨17293822565076172801,
          by decide⟩ (GlElem.sub y.s4 sum), GlElem.mul ⟨17870283317245378561,
            by decide⟩ (GlElem.sub y.s5 sum), GlElem.mul ⟨18158513693329981441,
              by decide⟩ (GlElem.sub y.s6 sum), GlElem.mul ⟨18302628881372282881,
                by decide⟩ (GlElem.sub y.s7 sum), GlElem.mul ⟨18374686475393433601,
                  by decide⟩ (GlElem.sub y.s8 sum), GlElem.mul ⟨18410715272404008961,
                    by decide⟩ (GlElem.sub y.s9 sum), GlElem.mul ⟨18437736870161940481,
                      by decide⟩ (GlElem.sub y.s10 sum), GlElem.mul ⟨18446673700670423041,
                        by decide⟩ (GlElem.sub y.s11 sum)⟩

private theorem state12ToList_applyMI12 (s : State12) :
    state12ToList (applyMI12 s) = applyMIList d12Diag (state12ToList s) := by
  rcases s with ⟨v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11⟩
  simp only [state12ToList, applyMI12, applyMIList, d12Diag, glSumList, List.zipWith_cons_cons,
    List.zipWith_nil_right, GlElem.add_zero_right]

private theorem state12ToList_applyMI12Inv (y : State12) :
    state12ToList (applyMI12Inv y) = applyMIListInv d12DiagInv d12InvS (state12ToList y) := by
  rcases y with ⟨v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11⟩
  simp only [state12ToList, applyMI12Inv, applyMIListInv, d12DiagInv, glSumList,
    List.zipWith_cons_cons, List.zipWith_nil_right, GlElem.add_zero_right]

private theorem d12_zip_inv_left : List.zipWith GlElem.mul d12DiagInv d12Diag =
    List.replicate d12Diag.length GlElem.one := by decide
private theorem d12_zip_inv_right : List.zipWith GlElem.mul d12Diag d12DiagInv =
    List.replicate d12Diag.length GlElem.one := by decide
private theorem d12_S_left : GlElem.mul d12InvS (GlElem.add GlElem.one (glSumList d12DiagInv)) =
    GlElem.one := by decide
private theorem d12_S_right : GlElem.mul (GlElem.add GlElem.one (glSumList d12DiagInv)) d12InvS =
    GlElem.one := by decide

theorem applyMI12Inv_applyMI12 (s : State12) : applyMI12Inv (applyMI12 s) = s := by
  have hlist : state12ToList (applyMI12Inv (applyMI12 s)) = state12ToList s := by
    rw [state12ToList_applyMI12Inv, state12ToList_applyMI12]
    exact applyMIListInv_applyMIList d12Diag d12DiagInv d12InvS (state12ToList s)
      d12_zip_inv_left d12_S_left (by decide)
      (by rcases s with ⟨v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11⟩; rfl)
  have h1 : applyMI12Inv (applyMI12 s) =
    state12OfList (state12ToList (applyMI12Inv (applyMI12 s))) :=
    (state12OfList_state12ToList _).symm
  rw [h1, hlist, state12OfList_state12ToList]

theorem applyMI12_applyMI12Inv (y : State12) : applyMI12 (applyMI12Inv y) = y := by
  have hlist : state12ToList (applyMI12 (applyMI12Inv y)) = state12ToList y := by
    rw [state12ToList_applyMI12, state12ToList_applyMI12Inv]
    exact applyMIList_applyMIListInv d12Diag d12DiagInv d12InvS (state12ToList y)
      d12_zip_inv_right d12_S_right (by decide)
      (by rcases y with ⟨v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11⟩; rfl)
  have h1 : applyMI12 (applyMI12Inv y) =
    state12OfList (state12ToList (applyMI12 (applyMI12Inv y))) :=
    (state12OfList_state12ToList _).symm
  rw [h1, hlist, state12OfList_state12ToList]

theorem applyMI12_injective {a b : State12} (h : applyMI12 a = applyMI12 b) : a = b := by
  have h1 := congrArg applyMI12Inv h
  rwa [applyMI12Inv_applyMI12, applyMI12Inv_applyMI12] at h1

/-- Alias `applyMI = applyMI4` for width-4 compatibility. -/
abbrev applyMI : State4 → State4 := applyMI4
/-- Alias `applyMIInv = applyMI4Inv` for width-4 compatibility. -/
abbrev applyMIInv : State4 → State4 := applyMI4Inv
theorem applyMIInv_applyMI (s : State4) : applyMIInv (applyMI s) = s := applyMI4Inv_applyMI4 s
theorem applyMI_applyMIInv (y : State4) : applyMI (applyMIInv y) = y := applyMI4_applyMI4Inv y
theorem applyMI_injective {a b : State4} (h : applyMI a = applyMI b) : a = b := applyMI4_injective h

-- Re-export Rabin irreducibility theorems (`2023/323` §5.3: checked for `k ∈ {1, 2, 3}`;
-- full subspace-trail checking specifies `1..2t`) from `RabinCertData`
theorem mi4_charPoly_irreducible : IsIrreducibleOverGl mi4Pow1CharPoly :=
    mi4Pow1_charPoly_irreducible
theorem mi4_sq_charPoly_irreducible : IsIrreducibleOverGl mi4Pow2CharPoly :=
    mi4Pow2_charPoly_irreducible
theorem mi4_cube_charPoly_irreducible : IsIrreducibleOverGl mi4Pow3CharPoly :=
    mi4Pow3_charPoly_irreducible
theorem mi8_charPoly_irreducible : IsIrreducibleOverGl mi8Pow1CharPoly :=
    mi8Pow1_charPoly_irreducible
theorem mi8_sq_charPoly_irreducible : IsIrreducibleOverGl mi8Pow2CharPoly :=
    mi8Pow2_charPoly_irreducible
theorem mi8_cube_charPoly_irreducible : IsIrreducibleOverGl mi8Pow3CharPoly :=
    mi8Pow3_charPoly_irreducible
theorem mi12_charPoly_irreducible : IsIrreducibleOverGl mi12Pow1CharPoly :=
    mi12Pow1_charPoly_irreducible
theorem mi12_sq_charPoly_irreducible : IsIrreducibleOverGl mi12Pow2CharPoly :=
    mi12Pow2_charPoly_irreducible
theorem mi12_cube_charPoly_irreducible : IsIrreducibleOverGl mi12Pow3CharPoly :=
    mi12Pow3_charPoly_irreducible

-- In-Lean verification that each pinned characteristic polynomial annihilates `M_I^k`
-- across all states (`k ∈ {1, 2, 3}`, `t ∈ {4, 8, 12}`), eliminating external Faddeev-LeVerrier
-- trust.

/-- Scalar multiplication over `F_{pGl}^8`. -/
@[expose] def state8Scale (c : GlElem) (s : State8) : State8 :=
  ⟨GlElem.mul c s.s0, GlElem.mul c s.s1, GlElem.mul c s.s2, GlElem.mul c s.s3,
   GlElem.mul c s.s4, GlElem.mul c s.s5, GlElem.mul c s.s6, GlElem.mul c s.s7⟩

/-- Scalar multiplication over `F_{pGl}^12`. -/
@[expose] def state12Scale (c : GlElem) (s : State12) : State12 :=
  ⟨GlElem.mul c s.s0, GlElem.mul c s.s1, GlElem.mul c s.s2, GlElem.mul c s.s3,
   GlElem.mul c s.s4, GlElem.mul c s.s5, GlElem.mul c s.s6, GlElem.mul c s.s7,
   GlElem.mul c s.s8, GlElem.mul c s.s9, GlElem.mul c s.s10, GlElem.mul c s.s11⟩

/-- `k`-fold composition `M^k s`. -/
@[expose] def iterFn {α : Type} (f : α → α) : Nat → α → α
  | 0, x => x
  | k + 1, x => f (iterFn f k x)

/-- Horner evaluation of linear-operator polynomial `p(M)(s) = ∑ p[i] * M^i(s)` (`t = 4`). -/
@[expose] def evalMatPoly4 (M : State4 → State4) : List Nat → State4 → State4
  | [], _ => zero4
  | c :: cs, s => stateAdd (stateScale (GlElem.ofNat c) s) (M (evalMatPoly4 M cs s))

/-- Horner evaluation of linear-operator polynomial `p(M)(s)` (`t = 8`). -/
@[expose] def evalMatPoly8 (M : State8 → State8) : List Nat → State8 → State8
  | [], _ => zero8
  | c :: cs, s => state8Add (state8Scale (GlElem.ofNat c) s) (M (evalMatPoly8 M cs s))

/-- Horner evaluation of linear-operator polynomial `p(M)(s)` (`t = 12`). -/
@[expose] def evalMatPoly12 (M : State12 → State12) : List Nat → State12 → State12
  | [], _ => zero12
  | c :: cs, s => state12Add (state12Scale (GlElem.ofNat c) s) (M (evalMatPoly12 M cs s))

/-- Standard basis vector `e_j` in `State4`. -/
@[expose] def basis4 : Fin 4 → State4
  | ⟨0, _⟩ => ⟨GlElem.one, GlElem.zero, GlElem.zero, GlElem.zero⟩
  | ⟨1, _⟩ => ⟨GlElem.zero, GlElem.one, GlElem.zero, GlElem.zero⟩
  | ⟨2, _⟩ => ⟨GlElem.zero, GlElem.zero, GlElem.one, GlElem.zero⟩
  | ⟨3, _⟩ => ⟨GlElem.zero, GlElem.zero, GlElem.zero, GlElem.one⟩

/-- Standard basis vector `e_j` in `State8`. -/
@[expose] def basis8 : Fin 8 → State8
  | ⟨0, _⟩ => ⟨GlElem.one, GlElem.zero, GlElem.zero, GlElem.zero, GlElem.zero, GlElem.zero,
    GlElem.zero, GlElem.zero⟩
  | ⟨1, _⟩ => ⟨GlElem.zero, GlElem.one, GlElem.zero, GlElem.zero, GlElem.zero, GlElem.zero,
    GlElem.zero, GlElem.zero⟩
  | ⟨2, _⟩ => ⟨GlElem.zero, GlElem.zero, GlElem.one, GlElem.zero, GlElem.zero, GlElem.zero,
    GlElem.zero, GlElem.zero⟩
  | ⟨3, _⟩ => ⟨GlElem.zero, GlElem.zero, GlElem.zero, GlElem.one, GlElem.zero, GlElem.zero,
    GlElem.zero, GlElem.zero⟩
  | ⟨4, _⟩ => ⟨GlElem.zero, GlElem.zero, GlElem.zero, GlElem.zero, GlElem.one, GlElem.zero,
    GlElem.zero, GlElem.zero⟩
  | ⟨5, _⟩ => ⟨GlElem.zero, GlElem.zero, GlElem.zero, GlElem.zero, GlElem.zero, GlElem.one,
    GlElem.zero, GlElem.zero⟩
  | ⟨6, _⟩ => ⟨GlElem.zero, GlElem.zero, GlElem.zero, GlElem.zero, GlElem.zero, GlElem.zero,
    GlElem.one, GlElem.zero⟩
  | ⟨7, _⟩ => ⟨GlElem.zero, GlElem.zero, GlElem.zero, GlElem.zero, GlElem.zero, GlElem.zero,
    GlElem.zero, GlElem.one⟩

/-- Standard basis vector `e_j` in `State12`. -/
@[expose] def basis12 : Fin 12 → State12
  | ⟨0, _⟩ => ⟨GlElem.one, GlElem.zero, GlElem.zero, GlElem.zero, GlElem.zero, GlElem.zero,
    GlElem.zero, GlElem.zero, GlElem.zero, GlElem.zero, GlElem.zero, GlElem.zero⟩
  | ⟨1, _⟩ => ⟨GlElem.zero, GlElem.one, GlElem.zero, GlElem.zero, GlElem.zero, GlElem.zero,
    GlElem.zero, GlElem.zero, GlElem.zero, GlElem.zero, GlElem.zero, GlElem.zero⟩
  | ⟨2, _⟩ => ⟨GlElem.zero, GlElem.zero, GlElem.one, GlElem.zero, GlElem.zero, GlElem.zero,
    GlElem.zero, GlElem.zero, GlElem.zero, GlElem.zero, GlElem.zero, GlElem.zero⟩
  | ⟨3, _⟩ => ⟨GlElem.zero, GlElem.zero, GlElem.zero, GlElem.one, GlElem.zero, GlElem.zero,
    GlElem.zero, GlElem.zero, GlElem.zero, GlElem.zero, GlElem.zero, GlElem.zero⟩
  | ⟨4, _⟩ => ⟨GlElem.zero, GlElem.zero, GlElem.zero, GlElem.zero, GlElem.one, GlElem.zero,
    GlElem.zero, GlElem.zero, GlElem.zero, GlElem.zero, GlElem.zero, GlElem.zero⟩
  | ⟨5, _⟩ => ⟨GlElem.zero, GlElem.zero, GlElem.zero, GlElem.zero, GlElem.zero, GlElem.one,
    GlElem.zero, GlElem.zero, GlElem.zero, GlElem.zero, GlElem.zero, GlElem.zero⟩
  | ⟨6, _⟩ => ⟨GlElem.zero, GlElem.zero, GlElem.zero, GlElem.zero, GlElem.zero, GlElem.zero,
    GlElem.one, GlElem.zero, GlElem.zero, GlElem.zero, GlElem.zero, GlElem.zero⟩
  | ⟨7, _⟩ => ⟨GlElem.zero, GlElem.zero, GlElem.zero, GlElem.zero, GlElem.zero, GlElem.zero,
    GlElem.zero, GlElem.one, GlElem.zero, GlElem.zero, GlElem.zero, GlElem.zero⟩
  | ⟨8, _⟩ => ⟨GlElem.zero, GlElem.zero, GlElem.zero, GlElem.zero, GlElem.zero, GlElem.zero,
    GlElem.zero, GlElem.zero, GlElem.one, GlElem.zero, GlElem.zero, GlElem.zero⟩
  | ⟨9, _⟩ => ⟨GlElem.zero, GlElem.zero, GlElem.zero, GlElem.zero, GlElem.zero, GlElem.zero,
    GlElem.zero, GlElem.zero, GlElem.zero, GlElem.one, GlElem.zero, GlElem.zero⟩
  | ⟨10, _⟩ => ⟨GlElem.zero, GlElem.zero, GlElem.zero, GlElem.zero, GlElem.zero, GlElem.zero,
    GlElem.zero, GlElem.zero, GlElem.zero, GlElem.zero, GlElem.one, GlElem.zero⟩
  | ⟨11, _⟩ => ⟨GlElem.zero, GlElem.zero, GlElem.zero, GlElem.zero, GlElem.zero, GlElem.zero,
    GlElem.zero, GlElem.zero, GlElem.zero, GlElem.zero, GlElem.zero, GlElem.one⟩

private theorem stateAdd_assoc (a b c : State4) : stateAdd (stateAdd a b) c =
    stateAdd a (stateAdd b c) := by
  cases a; cases b; cases c; apply State4.ext <;> exact GlElem.add_assoc _ _ _
private theorem stateAdd_comm (a b : State4) : stateAdd a b = stateAdd b a := by
  cases a; cases b; apply State4.ext <;> exact GlElem.add_comm _ _
private theorem stateAdd_zero_right (a : State4) : stateAdd a zero4 = a := by
  cases a; apply State4.ext <;> exact GlElem.add_zero_right _
private theorem stateScale_add_left (c : GlElem) (a b : State4) :
    stateScale c (stateAdd a b) = stateAdd (stateScale c a) (stateScale c b) := by
  cases a; cases b; apply State4.ext <;> exact GlElem.mul_add_left _ _ _
private theorem stateScale_comm (c1 c2 : GlElem) (a : State4) :
    stateScale c1 (stateScale c2 a) = stateScale c2 (stateScale c1 a) := by
  cases a; apply State4.ext <;> (unfold stateScale; dsimp only; rw [← GlElem.mul_assoc,
    GlElem.mul_comm c1 c2, GlElem.mul_assoc])
private theorem stateScale_zero_right (c : GlElem) : stateScale c zero4 = zero4 := by
  apply State4.ext <;> exact GlElem.mul_zero_right c

private theorem state8Add_assoc (a b c : State8) : state8Add (state8Add a b) c =
    state8Add a (state8Add b c) := by
  cases a; cases b; cases c; apply State8.ext <;> exact GlElem.add_assoc _ _ _
private theorem state8Add_comm (a b : State8) : state8Add a b = state8Add b a := by
  cases a; cases b; apply State8.ext <;> exact GlElem.add_comm _ _
private theorem state8Add_zero_right (a : State8) : state8Add a zero8 = a := by
  cases a; apply State8.ext <;> exact GlElem.add_zero_right _
private theorem state8Scale_add_left (c : GlElem) (a b : State8) :
    state8Scale c (state8Add a b) = state8Add (state8Scale c a) (state8Scale c b) := by
  cases a; cases b; apply State8.ext <;> exact GlElem.mul_add_left _ _ _
private theorem state8Scale_comm (c1 c2 : GlElem) (a : State8) :
    state8Scale c1 (state8Scale c2 a) = state8Scale c2 (state8Scale c1 a) := by
  cases a; apply State8.ext <;> (unfold state8Scale; dsimp only; rw [← GlElem.mul_assoc,
    GlElem.mul_comm c1 c2, GlElem.mul_assoc])
private theorem state8Scale_zero_right (c : GlElem) : state8Scale c zero8 = zero8 := by
  apply State8.ext <;> exact GlElem.mul_zero_right c

private theorem state12Add_assoc (a b c : State12) : state12Add (state12Add a b) c =
    state12Add a (state12Add b c) := by
  cases a; cases b; cases c; apply State12.ext <;> exact GlElem.add_assoc _ _ _
private theorem state12Add_comm (a b : State12) : state12Add a b = state12Add b a := by
  cases a; cases b; apply State12.ext <;> exact GlElem.add_comm _ _
private theorem state12Add_zero_right (a : State12) : state12Add a zero12 = a := by
  cases a; apply State12.ext <;> exact GlElem.add_zero_right _
private theorem state12Scale_add_left (c : GlElem) (a b : State12) :
    state12Scale c (state12Add a b) = state12Add (state12Scale c a) (state12Scale c b) := by
  cases a; cases b; apply State12.ext <;> exact GlElem.mul_add_left _ _ _
private theorem state12Scale_comm (c1 c2 : GlElem) (a : State12) :
    state12Scale c1 (state12Scale c2 a) = state12Scale c2 (state12Scale c1 a) := by
  cases a; apply State12.ext <;> (unfold state12Scale; dsimp only; rw [← GlElem.mul_assoc,
    GlElem.mul_comm c1 c2, GlElem.mul_assoc])
private theorem state12Scale_zero_right (c : GlElem) : state12Scale c zero12 = zero12 := by
  apply State12.ext <;> exact GlElem.mul_zero_right c

local instance : Std.Associative stateAdd := ⟨stateAdd_assoc⟩
local instance : Std.Commutative stateAdd := ⟨stateAdd_comm⟩
local instance : Std.Associative state8Add := ⟨state8Add_assoc⟩
local instance : Std.Commutative state8Add := ⟨state8Add_comm⟩
local instance : Std.Associative state12Add := ⟨state12Add_assoc⟩
local instance : Std.Commutative state12Add := ⟨state12Add_comm⟩

private theorem applyMI4_add (a b : State4) : applyMI4 (stateAdd a b) =
    stateAdd (applyMI4 a) (applyMI4 b) := by
  cases a; cases b
  apply State4.ext <;>
    (unfold applyMI4 stateAdd; dsimp only; simp only [GlElem.mul_add_left]; ac_rfl)

private theorem applyMI4_scale (c : GlElem) (a : State4) : applyMI4 (stateScale c a) =
    stateScale c (applyMI4 a) := by
  cases a
  apply State4.ext <;>
    (unfold applyMI4 stateScale; dsimp only; simp only [GlElem.mul_add_left]
     congr 1 <;> (rw [← GlElem.mul_assoc, GlElem.mul_comm _ c, GlElem.mul_assoc]))

private theorem applyMI8_add (a b : State8) : applyMI8 (state8Add a b) =
    state8Add (applyMI8 a) (applyMI8 b) := by
  cases a; cases b
  apply State8.ext <;>
    (unfold applyMI8 state8Add; dsimp only; simp only [GlElem.mul_add_left]; ac_rfl)

private theorem applyMI8_scale (c : GlElem) (a : State8) : applyMI8 (state8Scale c a) =
    state8Scale c (applyMI8 a) := by
  cases a
  apply State8.ext <;>
    (unfold applyMI8 state8Scale; dsimp only; simp only [GlElem.mul_add_left]
     congr 1 <;> (rw [← GlElem.mul_assoc, GlElem.mul_comm _ c, GlElem.mul_assoc]))

private theorem applyMI12_add (a b : State12) : applyMI12 (state12Add a b) =
    state12Add (applyMI12 a) (applyMI12 b) := by
  cases a; cases b
  apply State12.ext <;>
    (unfold applyMI12 state12Add; dsimp only; simp only [GlElem.mul_add_left]; ac_rfl)

private theorem applyMI12_scale (c : GlElem) (a : State12) : applyMI12 (state12Scale c a) =
    state12Scale c (applyMI12 a) := by
  cases a
  apply State12.ext <;>
    (unfold applyMI12 state12Scale; dsimp only; simp only [GlElem.mul_add_left]
     congr 1 <;> (rw [← GlElem.mul_assoc, GlElem.mul_comm _ c, GlElem.mul_assoc]))

private theorem iterFn_add {α : Type} (add : α → α → α) (f : α → α)
    (hadd : ∀ a b, f (add a b) = add (f a) (f b)) (k : Nat) (a b : α) :
    iterFn f k (add a b) = add (iterFn f k a) (iterFn f k b) := by
  induction k with
  | zero => rfl
  | succ m ih => simp only [iterFn, ih, hadd]

private theorem iterFn_scale {α : Type} (scale : GlElem → α → α) (f : α → α)
    (hscale : ∀ c a, f (scale c a) = scale c (f a)) (k : Nat) (c : GlElem) (a : α) :
    iterFn f k (scale c a) = scale c (iterFn f k a) := by
  induction k with
  | zero => rfl
  | succ m ih => simp only [iterFn, ih, hscale]

private theorem evalMatPoly4_add (M : State4 → State4)
    (hadd : ∀ x y, M (stateAdd x y) = stateAdd (M x) (M y))
    (p : List Nat) (a b : State4) :
    evalMatPoly4 M p (stateAdd a b) = stateAdd (evalMatPoly4 M p a) (evalMatPoly4 M p b) := by
  induction p with
  | nil => simp [evalMatPoly4, stateAdd_zero_right]
  | cons c cs ih =>
    simp only [evalMatPoly4, ih, hadd, stateScale_add_left]
    ac_rfl

private theorem evalMatPoly4_scale (M : State4 → State4)
    (hscale : ∀ k x, M (stateScale k x) = stateScale k (M x))
    (p : List Nat) (k : GlElem) (a : State4) :
    evalMatPoly4 M p (stateScale k a) = stateScale k (evalMatPoly4 M p a) := by
  induction p with
  | nil => simp [evalMatPoly4, stateScale_zero_right]
  | cons c cs ih =>
    simp only [evalMatPoly4, ih, hscale, stateScale_comm, stateScale_add_left]

private theorem evalMatPoly8_add (M : State8 → State8)
    (hadd : ∀ x y, M (state8Add x y) = state8Add (M x) (M y))
    (p : List Nat) (a b : State8) :
    evalMatPoly8 M p (state8Add a b) = state8Add (evalMatPoly8 M p a) (evalMatPoly8 M p b) := by
  induction p with
  | nil => simp [evalMatPoly8, state8Add_zero_right]
  | cons c cs ih =>
    simp only [evalMatPoly8, ih, hadd, state8Scale_add_left]
    ac_rfl

private theorem evalMatPoly8_scale (M : State8 → State8)
    (hscale : ∀ k x, M (state8Scale k x) = state8Scale k (M x))
    (p : List Nat) (k : GlElem) (a : State8) :
    evalMatPoly8 M p (state8Scale k a) = state8Scale k (evalMatPoly8 M p a) := by
  induction p with
  | nil => simp [evalMatPoly8, state8Scale_zero_right]
  | cons c cs ih =>
    simp only [evalMatPoly8, ih, hscale, state8Scale_comm, state8Scale_add_left]

private def evalMatPoly8Fast (M : State8 → State8) : List Nat → State8 → State8
  | [], _ => zero8
  | c :: cs, s => state8Add (state8Scale (GlElem.ofNat c) s) (evalMatPoly8Fast M cs (M s))

private theorem evalMatPoly8_map (M : State8 → State8)
    (hadd : ∀ x y, M (state8Add x y) = state8Add (M x) (M y))
    (hscale : ∀ k x, M (state8Scale k x) = state8Scale k (M x))
    (p : List Nat) (s : State8) :
    M (evalMatPoly8 M p s) = evalMatPoly8 M p (M s) := by
  induction p with
  | nil =>
    have hz : M zero8 = zero8 := by
      calc M zero8 = M (state8Scale GlElem.zero zero8) := by rw [state8Scale_zero_right]
        _ = state8Scale GlElem.zero (M zero8) := hscale _ _
        _ = zero8 := by apply State8.ext <;> exact GlElem.mul_zero_left _
    simpa [evalMatPoly8] using hz
  | cons c cs ih =>
    simp only [evalMatPoly8, hadd, hscale, ih]

private theorem evalMatPoly8Fast_eq (M : State8 → State8)
    (hadd : ∀ x y, M (state8Add x y) = state8Add (M x) (M y))
    (hscale : ∀ k x, M (state8Scale k x) = state8Scale k (M x))
    (p : List Nat) (s : State8) :
    evalMatPoly8Fast M p s = evalMatPoly8 M p s := by
  induction p generalizing s with
  | nil => rfl
  | cons c cs ih =>
    simp only [evalMatPoly8Fast, evalMatPoly8, ih (M s), evalMatPoly8_map M hadd hscale]

private theorem evalMatPoly12_add (M : State12 → State12)
    (hadd : ∀ x y, M (state12Add x y) = state12Add (M x) (M y))
    (p : List Nat) (a b : State12) :
    evalMatPoly12 M p (state12Add a b) =
      state12Add (evalMatPoly12 M p a) (evalMatPoly12 M p b) := by
  induction p with
  | nil => simp [evalMatPoly12, state12Add_zero_right]
  | cons c cs ih =>
    simp only [evalMatPoly12, ih, hadd, state12Scale_add_left]
    ac_rfl

private theorem evalMatPoly12_scale (M : State12 → State12)
    (hscale : ∀ k x, M (state12Scale k x) = state12Scale k (M x))
    (p : List Nat) (k : GlElem) (a : State12) :
    evalMatPoly12 M p (state12Scale k a) = state12Scale k (evalMatPoly12 M p a) := by
  induction p with
  | nil => simp [evalMatPoly12, state12Scale_zero_right]
  | cons c cs ih =>
    simp only [evalMatPoly12, ih, hscale, state12Scale_comm, state12Scale_add_left]

private def evalMatPoly12Fast (M : State12 → State12) : List Nat → State12 → State12
  | [], _ => zero12
  | c :: cs, s => state12Add (state12Scale (GlElem.ofNat c) s) (evalMatPoly12Fast M cs (M s))

private theorem evalMatPoly12_map (M : State12 → State12)
    (hadd : ∀ x y, M (state12Add x y) = state12Add (M x) (M y))
    (hscale : ∀ k x, M (state12Scale k x) = state12Scale k (M x))
    (p : List Nat) (s : State12) :
    M (evalMatPoly12 M p s) = evalMatPoly12 M p (M s) := by
  induction p with
  | nil =>
    have hz : M zero12 = zero12 := by
      calc M zero12 = M (state12Scale GlElem.zero zero12) := by rw [state12Scale_zero_right]
        _ = state12Scale GlElem.zero (M zero12) := hscale _ _
        _ = zero12 := by apply State12.ext <;> exact GlElem.mul_zero_left _
    simpa [evalMatPoly12] using hz
  | cons c cs ih =>
    simp only [evalMatPoly12, hadd, hscale, ih]

private theorem evalMatPoly12Fast_eq (M : State12 → State12)
    (hadd : ∀ x y, M (state12Add x y) = state12Add (M x) (M y))
    (hscale : ∀ k x, M (state12Scale k x) = state12Scale k (M x))
    (p : List Nat) (s : State12) :
    evalMatPoly12Fast M p s = evalMatPoly12 M p s := by
  induction p generalizing s with
  | nil => rfl
  | cons c cs ih =>
    simp only [evalMatPoly12Fast, evalMatPoly12, ih (M s), evalMatPoly12_map M hadd hscale]

private theorem state4_basis_decomp (s : State4) :
    s = stateAdd (stateScale s.s0 (basis4 ⟨0, by decide⟩))
         (stateAdd (stateScale s.s1 (basis4 ⟨1, by decide⟩))
          (stateAdd (stateScale s.s2 (basis4 ⟨2, by decide⟩))
                    (stateScale s.s3 (basis4 ⟨3, by decide⟩)))) := by
  cases s; apply State4.ext <;>
    simp [basis4, stateAdd, stateScale, GlElem.mul_one_right, GlElem.mul_zero_right,
      GlElem.add_zero_left, GlElem.add_zero_right]

private theorem state8_basis_decomp (s : State8) :
    s = state8Add (state8Scale s.s0 (basis8 ⟨0, by decide⟩))
         (state8Add (state8Scale s.s1 (basis8 ⟨1, by decide⟩))
          (state8Add (state8Scale s.s2 (basis8 ⟨2, by decide⟩))
           (state8Add (state8Scale s.s3 (basis8 ⟨3, by decide⟩))
            (state8Add (state8Scale s.s4 (basis8 ⟨4, by decide⟩))
             (state8Add (state8Scale s.s5 (basis8 ⟨5, by decide⟩))
              (state8Add (state8Scale s.s6 (basis8 ⟨6, by decide⟩))
                         (state8Scale s.s7 (basis8 ⟨7, by decide⟩)))))))) := by
  cases s; apply State8.ext <;>
    simp [basis8, state8Add, state8Scale, GlElem.mul_one_right, GlElem.mul_zero_right,
      GlElem.add_zero_left, GlElem.add_zero_right]

private theorem state12_basis_decomp (s : State12) :
    s = state12Add (state12Scale s.s0 (basis12 ⟨0, by decide⟩))
         (state12Add (state12Scale s.s1 (basis12 ⟨1, by decide⟩))
          (state12Add (state12Scale s.s2 (basis12 ⟨2, by decide⟩))
           (state12Add (state12Scale s.s3 (basis12 ⟨3, by decide⟩))
            (state12Add (state12Scale s.s4 (basis12 ⟨4, by decide⟩))
             (state12Add (state12Scale s.s5 (basis12 ⟨5, by decide⟩))
              (state12Add (state12Scale s.s6 (basis12 ⟨6, by decide⟩))
               (state12Add (state12Scale s.s7 (basis12 ⟨7, by decide⟩))
                (state12Add (state12Scale s.s8 (basis12 ⟨8, by decide⟩))
                 (state12Add (state12Scale s.s9 (basis12 ⟨9, by decide⟩))
                  (state12Add (state12Scale s.s10 (basis12 ⟨10, by decide⟩))
                              (state12Scale s.s11 (basis12 ⟨11, by decide⟩)))))))))))) := by
  cases s; apply State12.ext <;>
    simp [basis12, state12Add, state12Scale, GlElem.mul_one_right, GlElem.mul_zero_right,
      GlElem.add_zero_left, GlElem.add_zero_right]

private theorem evalMatPoly4_all_of_basis (k : Nat) (p : List Nat)
    (hb : ∀ j : Fin 4, evalMatPoly4 (iterFn applyMI4 k) p (basis4 j) = zero4)
    (s : State4) : evalMatPoly4 (iterFn applyMI4 k) p s = zero4 := by
  have hadd := iterFn_add stateAdd applyMI4 applyMI4_add k
  have hscale := iterFn_scale stateScale applyMI4 applyMI4_scale k
  calc evalMatPoly4 (iterFn applyMI4 k) p s
      = evalMatPoly4 (iterFn applyMI4 k) p
          (stateAdd (stateScale s.s0 (basis4 ⟨0, by decide⟩))
           (stateAdd (stateScale s.s1 (basis4 ⟨1, by decide⟩))
            (stateAdd (stateScale s.s2 (basis4 ⟨2, by decide⟩))
                      (stateScale s.s3 (basis4 ⟨3, by decide⟩))))) :=
          congrArg (evalMatPoly4 (iterFn applyMI4 k) p) (state4_basis_decomp s)
    _ = zero4 := by
          simp only [evalMatPoly4_add _ hadd, evalMatPoly4_scale _ hscale,
            hb ⟨0, by decide⟩, hb ⟨1, by decide⟩, hb ⟨2, by decide⟩, hb ⟨3, by decide⟩,
            stateScale_zero_right, stateAdd_zero_right]

private theorem evalMatPoly8_all_of_basis (k : Nat) (p : List Nat)
    (hb : ∀ j : Fin 8, evalMatPoly8 (iterFn applyMI8 k) p (basis8 j) = zero8)
    (s : State8) : evalMatPoly8 (iterFn applyMI8 k) p s = zero8 := by
  have hadd := iterFn_add state8Add applyMI8 applyMI8_add k
  have hscale := iterFn_scale state8Scale applyMI8 applyMI8_scale k
  calc evalMatPoly8 (iterFn applyMI8 k) p s
      = evalMatPoly8 (iterFn applyMI8 k) p
          (state8Add (state8Scale s.s0 (basis8 ⟨0, by decide⟩))
           (state8Add (state8Scale s.s1 (basis8 ⟨1, by decide⟩))
            (state8Add (state8Scale s.s2 (basis8 ⟨2, by decide⟩))
             (state8Add (state8Scale s.s3 (basis8 ⟨3, by decide⟩))
              (state8Add (state8Scale s.s4 (basis8 ⟨4, by decide⟩))
               (state8Add (state8Scale s.s5 (basis8 ⟨5, by decide⟩))
                (state8Add (state8Scale s.s6 (basis8 ⟨6, by decide⟩))
                           (state8Scale s.s7 (basis8 ⟨7, by decide⟩))))))))) :=
          congrArg (evalMatPoly8 (iterFn applyMI8 k) p) (state8_basis_decomp s)
    _ = zero8 := by
          simp only [evalMatPoly8_add _ hadd, evalMatPoly8_scale _ hscale,
            hb ⟨0, by decide⟩, hb ⟨1, by decide⟩, hb ⟨2, by decide⟩, hb ⟨3, by decide⟩,
            hb ⟨4, by decide⟩, hb ⟨5, by decide⟩, hb ⟨6, by decide⟩, hb ⟨7, by decide⟩,
            state8Scale_zero_right, state8Add_zero_right]

private theorem evalMatPoly12_all_of_basis (k : Nat) (p : List Nat)
    (hb : ∀ j : Fin 12, evalMatPoly12 (iterFn applyMI12 k) p (basis12 j) = zero12)
    (s : State12) : evalMatPoly12 (iterFn applyMI12 k) p s = zero12 := by
  have hadd := iterFn_add state12Add applyMI12 applyMI12_add k
  have hscale := iterFn_scale state12Scale applyMI12 applyMI12_scale k
  calc evalMatPoly12 (iterFn applyMI12 k) p s
      = evalMatPoly12 (iterFn applyMI12 k) p
          (state12Add (state12Scale s.s0 (basis12 ⟨0, by decide⟩))
           (state12Add (state12Scale s.s1 (basis12 ⟨1, by decide⟩))
            (state12Add (state12Scale s.s2 (basis12 ⟨2, by decide⟩))
             (state12Add (state12Scale s.s3 (basis12 ⟨3, by decide⟩))
              (state12Add (state12Scale s.s4 (basis12 ⟨4, by decide⟩))
               (state12Add (state12Scale s.s5 (basis12 ⟨5, by decide⟩))
                (state12Add (state12Scale s.s6 (basis12 ⟨6, by decide⟩))
                 (state12Add (state12Scale s.s7 (basis12 ⟨7, by decide⟩))
                  (state12Add (state12Scale s.s8 (basis12 ⟨8, by decide⟩))
                   (state12Add (state12Scale s.s9 (basis12 ⟨9, by decide⟩))
                    (state12Add (state12Scale s.s10 (basis12 ⟨10, by decide⟩))
                                (state12Scale s.s11 (basis12 ⟨11, by decide⟩))))))))))))) :=
          congrArg (evalMatPoly12 (iterFn applyMI12 k) p) (state12_basis_decomp s)
    _ = zero12 := by
          simp only [evalMatPoly12_add _ hadd, evalMatPoly12_scale _ hscale,
            hb ⟨0, by decide⟩, hb ⟨1, by decide⟩, hb ⟨2, by decide⟩, hb ⟨3, by decide⟩,
            hb ⟨4, by decide⟩, hb ⟨5, by decide⟩, hb ⟨6, by decide⟩, hb ⟨7, by decide⟩,
            hb ⟨8, by decide⟩, hb ⟨9, by decide⟩, hb ⟨10, by decide⟩, hb ⟨11, by decide⟩,
            state12Scale_zero_right, state12Add_zero_right]

theorem mi4_pow1_annihilates_basis : ∀ j : Fin 4,
    evalMatPoly4 (iterFn applyMI4 1) mi4Pow1CharPoly (basis4 j) = zero4 := by decide
theorem mi4_pow2_annihilates_basis : ∀ j : Fin 4,
    evalMatPoly4 (iterFn applyMI4 2) mi4Pow2CharPoly (basis4 j) = zero4 := by decide
theorem mi4_pow3_annihilates_basis : ∀ j : Fin 4,
    evalMatPoly4 (iterFn applyMI4 3) mi4Pow3CharPoly (basis4 j) = zero4 := by decide
theorem mi8_pow1_annihilates_basis : ∀ j : Fin 8,
    evalMatPoly8 (iterFn applyMI8 1) mi8Pow1CharPoly (basis8 j) = zero8 := by decide
theorem mi8_pow2_annihilates_basis : ∀ j : Fin 8,
    evalMatPoly8 (iterFn applyMI8 2) mi8Pow2CharPoly (basis8 j) = zero8 := by decide

theorem mi8_pow3_annihilates_basis : ∀ j : Fin 8,
    evalMatPoly8 (iterFn applyMI8 3) mi8Pow3CharPoly (basis8 j) = zero8 := by
  intro j
  rw [← evalMatPoly8Fast_eq _ (iterFn_add state8Add applyMI8 applyMI8_add 3)
    (iterFn_scale state8Scale applyMI8 applyMI8_scale 3)]
  rcases j with ⟨v, hv⟩
  match v with
  | 0 => exact (by decide : evalMatPoly8Fast (iterFn applyMI8 3) mi8Pow3CharPoly (basis8 ⟨0,
    by decide⟩) = zero8)
  | 1 => exact (by decide : evalMatPoly8Fast (iterFn applyMI8 3) mi8Pow3CharPoly (basis8 ⟨1,
    by decide⟩) = zero8)
  | 2 => exact (by decide : evalMatPoly8Fast (iterFn applyMI8 3) mi8Pow3CharPoly (basis8 ⟨2,
    by decide⟩) = zero8)
  | 3 => exact (by decide : evalMatPoly8Fast (iterFn applyMI8 3) mi8Pow3CharPoly (basis8 ⟨3,
    by decide⟩) = zero8)
  | 4 => exact (by decide : evalMatPoly8Fast (iterFn applyMI8 3) mi8Pow3CharPoly (basis8 ⟨4,
    by decide⟩) = zero8)
  | 5 => exact (by decide : evalMatPoly8Fast (iterFn applyMI8 3) mi8Pow3CharPoly (basis8 ⟨5,
    by decide⟩) = zero8)
  | 6 => exact (by decide : evalMatPoly8Fast (iterFn applyMI8 3) mi8Pow3CharPoly (basis8 ⟨6,
    by decide⟩) = zero8)
  | 7 => exact (by decide : evalMatPoly8Fast (iterFn applyMI8 3) mi8Pow3CharPoly (basis8 ⟨7,
    by decide⟩) = zero8)
  | _ + 8 => exact absurd hv (by omega)

theorem mi12_pow1_annihilates_basis : ∀ j : Fin 12,
    evalMatPoly12 (iterFn applyMI12 1) mi12Pow1CharPoly (basis12 j) = zero12 := by
  intro j
  rw [← evalMatPoly12Fast_eq _ (iterFn_add state12Add applyMI12 applyMI12_add 1)
    (iterFn_scale state12Scale applyMI12 applyMI12_scale 1)]
  rcases j with ⟨v, hv⟩
  match v with
  | 0 => exact (by decide : evalMatPoly12Fast (iterFn applyMI12 1) mi12Pow1CharPoly (basis12 ⟨0,
    by decide⟩) = zero12)
  | 1 => exact (by decide : evalMatPoly12Fast (iterFn applyMI12 1) mi12Pow1CharPoly (basis12 ⟨1,
    by decide⟩) = zero12)
  | 2 => exact (by decide : evalMatPoly12Fast (iterFn applyMI12 1) mi12Pow1CharPoly (basis12 ⟨2,
    by decide⟩) = zero12)
  | 3 => exact (by decide : evalMatPoly12Fast (iterFn applyMI12 1) mi12Pow1CharPoly (basis12 ⟨3,
    by decide⟩) = zero12)
  | 4 => exact (by decide : evalMatPoly12Fast (iterFn applyMI12 1) mi12Pow1CharPoly (basis12 ⟨4,
    by decide⟩) = zero12)
  | 5 => exact (by decide : evalMatPoly12Fast (iterFn applyMI12 1) mi12Pow1CharPoly (basis12 ⟨5,
    by decide⟩) = zero12)
  | 6 => exact (by decide : evalMatPoly12Fast (iterFn applyMI12 1) mi12Pow1CharPoly (basis12 ⟨6,
    by decide⟩) = zero12)
  | 7 => exact (by decide : evalMatPoly12Fast (iterFn applyMI12 1) mi12Pow1CharPoly (basis12 ⟨7,
    by decide⟩) = zero12)
  | 8 => exact (by decide : evalMatPoly12Fast (iterFn applyMI12 1) mi12Pow1CharPoly (basis12 ⟨8,
    by decide⟩) = zero12)
  | 9 => exact (by decide : evalMatPoly12Fast (iterFn applyMI12 1) mi12Pow1CharPoly (basis12 ⟨9,
    by decide⟩) = zero12)
  | 10 => exact (by decide : evalMatPoly12Fast (iterFn applyMI12 1) mi12Pow1CharPoly (basis12 ⟨10,
    by decide⟩) = zero12)
  | 11 => exact (by decide : evalMatPoly12Fast (iterFn applyMI12 1) mi12Pow1CharPoly (basis12 ⟨11,
    by decide⟩) = zero12)
  | _ + 12 => exact absurd hv (by omega)

theorem mi12_pow2_annihilates_basis : ∀ j : Fin 12,
    evalMatPoly12 (iterFn applyMI12 2) mi12Pow2CharPoly (basis12 j) = zero12 := by
  intro j
  rw [← evalMatPoly12Fast_eq _ (iterFn_add state12Add applyMI12 applyMI12_add 2)
    (iterFn_scale state12Scale applyMI12 applyMI12_scale 2)]
  rcases j with ⟨v, hv⟩
  match v with
  | 0 => exact (by decide : evalMatPoly12Fast (iterFn applyMI12 2) mi12Pow2CharPoly (basis12 ⟨0,
    by decide⟩) = zero12)
  | 1 => exact (by decide : evalMatPoly12Fast (iterFn applyMI12 2) mi12Pow2CharPoly (basis12 ⟨1,
    by decide⟩) = zero12)
  | 2 => exact (by decide : evalMatPoly12Fast (iterFn applyMI12 2) mi12Pow2CharPoly (basis12 ⟨2,
    by decide⟩) = zero12)
  | 3 => exact (by decide : evalMatPoly12Fast (iterFn applyMI12 2) mi12Pow2CharPoly (basis12 ⟨3,
    by decide⟩) = zero12)
  | 4 => exact (by decide : evalMatPoly12Fast (iterFn applyMI12 2) mi12Pow2CharPoly (basis12 ⟨4,
    by decide⟩) = zero12)
  | 5 => exact (by decide : evalMatPoly12Fast (iterFn applyMI12 2) mi12Pow2CharPoly (basis12 ⟨5,
    by decide⟩) = zero12)
  | 6 => exact (by decide : evalMatPoly12Fast (iterFn applyMI12 2) mi12Pow2CharPoly (basis12 ⟨6,
    by decide⟩) = zero12)
  | 7 => exact (by decide : evalMatPoly12Fast (iterFn applyMI12 2) mi12Pow2CharPoly (basis12 ⟨7,
    by decide⟩) = zero12)
  | 8 => exact (by decide : evalMatPoly12Fast (iterFn applyMI12 2) mi12Pow2CharPoly (basis12 ⟨8,
    by decide⟩) = zero12)
  | 9 => exact (by decide : evalMatPoly12Fast (iterFn applyMI12 2) mi12Pow2CharPoly (basis12 ⟨9,
    by decide⟩) = zero12)
  | 10 => exact (by decide : evalMatPoly12Fast (iterFn applyMI12 2) mi12Pow2CharPoly (basis12 ⟨10,
    by decide⟩) = zero12)
  | 11 => exact (by decide : evalMatPoly12Fast (iterFn applyMI12 2) mi12Pow2CharPoly (basis12 ⟨11,
    by decide⟩) = zero12)
  | _ + 12 => exact absurd hv (by omega)

theorem mi12_pow3_annihilates_basis : ∀ j : Fin 12,
    evalMatPoly12 (iterFn applyMI12 3) mi12Pow3CharPoly (basis12 j) = zero12 := by
  intro j
  rw [← evalMatPoly12Fast_eq _ (iterFn_add state12Add applyMI12 applyMI12_add 3)
    (iterFn_scale state12Scale applyMI12 applyMI12_scale 3)]
  rcases j with ⟨v, hv⟩
  match v with
  | 0 => exact (by decide : evalMatPoly12Fast (iterFn applyMI12 3) mi12Pow3CharPoly (basis12 ⟨0,
    by decide⟩) = zero12)
  | 1 => exact (by decide : evalMatPoly12Fast (iterFn applyMI12 3) mi12Pow3CharPoly (basis12 ⟨1,
    by decide⟩) = zero12)
  | 2 => exact (by decide : evalMatPoly12Fast (iterFn applyMI12 3) mi12Pow3CharPoly (basis12 ⟨2,
    by decide⟩) = zero12)
  | 3 => exact (by decide : evalMatPoly12Fast (iterFn applyMI12 3) mi12Pow3CharPoly (basis12 ⟨3,
    by decide⟩) = zero12)
  | 4 => exact (by decide : evalMatPoly12Fast (iterFn applyMI12 3) mi12Pow3CharPoly (basis12 ⟨4,
    by decide⟩) = zero12)
  | 5 => exact (by decide : evalMatPoly12Fast (iterFn applyMI12 3) mi12Pow3CharPoly (basis12 ⟨5,
    by decide⟩) = zero12)
  | 6 => exact (by decide : evalMatPoly12Fast (iterFn applyMI12 3) mi12Pow3CharPoly (basis12 ⟨6,
    by decide⟩) = zero12)
  | 7 => exact (by decide : evalMatPoly12Fast (iterFn applyMI12 3) mi12Pow3CharPoly (basis12 ⟨7,
    by decide⟩) = zero12)
  | 8 => exact (by decide : evalMatPoly12Fast (iterFn applyMI12 3) mi12Pow3CharPoly (basis12 ⟨8,
    by decide⟩) = zero12)
  | 9 => exact (by decide : evalMatPoly12Fast (iterFn applyMI12 3) mi12Pow3CharPoly (basis12 ⟨9,
    by decide⟩) = zero12)
  | 10 => exact (by decide : evalMatPoly12Fast (iterFn applyMI12 3) mi12Pow3CharPoly (basis12 ⟨10,
    by decide⟩) = zero12)
  | 11 => exact (by decide : evalMatPoly12Fast (iterFn applyMI12 3) mi12Pow3CharPoly (basis12 ⟨11,
    by decide⟩) = zero12)
  | _ + 12 => exact absurd hv (by omega)

theorem mi4_pow1_annihilates (s : State4) : evalMatPoly4 (iterFn applyMI4 1) mi4Pow1CharPoly s =
    zero4 :=
  evalMatPoly4_all_of_basis 1 mi4Pow1CharPoly mi4_pow1_annihilates_basis s
theorem mi4_pow2_annihilates (s : State4) : evalMatPoly4 (iterFn applyMI4 2) mi4Pow2CharPoly s =
    zero4 :=
  evalMatPoly4_all_of_basis 2 mi4Pow2CharPoly mi4_pow2_annihilates_basis s
theorem mi4_pow3_annihilates (s : State4) : evalMatPoly4 (iterFn applyMI4 3) mi4Pow3CharPoly s =
    zero4 :=
  evalMatPoly4_all_of_basis 3 mi4Pow3CharPoly mi4_pow3_annihilates_basis s
theorem mi8_pow1_annihilates (s : State8) : evalMatPoly8 (iterFn applyMI8 1) mi8Pow1CharPoly s =
    zero8 :=
  evalMatPoly8_all_of_basis 1 mi8Pow1CharPoly mi8_pow1_annihilates_basis s
theorem mi8_pow2_annihilates (s : State8) : evalMatPoly8 (iterFn applyMI8 2) mi8Pow2CharPoly s =
    zero8 :=
  evalMatPoly8_all_of_basis 2 mi8Pow2CharPoly mi8_pow2_annihilates_basis s
theorem mi8_pow3_annihilates (s : State8) : evalMatPoly8 (iterFn applyMI8 3) mi8Pow3CharPoly s =
    zero8 :=
  evalMatPoly8_all_of_basis 3 mi8Pow3CharPoly mi8_pow3_annihilates_basis s
theorem mi12_pow1_annihilates (s : State12) :
    evalMatPoly12 (iterFn applyMI12 1) mi12Pow1CharPoly s = zero12 :=
  evalMatPoly12_all_of_basis 1 mi12Pow1CharPoly mi12_pow1_annihilates_basis s
theorem mi12_pow2_annihilates (s : State12) :
    evalMatPoly12 (iterFn applyMI12 2) mi12Pow2CharPoly s = zero12 :=
  evalMatPoly12_all_of_basis 2 mi12Pow2CharPoly mi12_pow2_annihilates_basis s
theorem mi12_pow3_annihilates (s : State12) :
    evalMatPoly12 (iterFn applyMI12 3) mi12Pow3CharPoly s = zero12 :=
  evalMatPoly12_all_of_basis 3 mi12Pow3CharPoly mi12_pow3_annihilates_basis s

-- ============================================================================
-- Section 5: Full 30-Round Permutations (`R_F = 8, R_P = 22`) & Bijectivity
-- ============================================================================

/-- Single external Poseidon2 round for `t = 4`. -/
@[expose] def extRound4 (rc : State4) (s : State4) : State4 :=
  applyME (sbox7State (stateAdd s rc))
/-- Inverse of single external Poseidon2 round for `t = 4`. -/
@[expose] def extRound4Inv (rc : State4) (y : State4) : State4 :=
  stateSub (sbox7InvState (applyMEInv y)) rc

theorem extRound4Inv_extRound4 (rc s : State4) :
    extRound4Inv rc (extRound4 rc s) = s := by
  unfold extRound4Inv extRound4
  rw [applyMEInv_applyME, sbox7InvState_sbox7State, stateSub_stateAdd_cancel]

theorem extRound4_extRound4Inv (rc y : State4) :
    extRound4 rc (extRound4Inv rc y) = y := by
  unfold extRound4 extRound4Inv
  rw [stateAdd_stateSub_cancel, sbox7State_sbox7InvState, applyME_applyMEInv]

/-- Single internal Poseidon2 round for `t = 4`. -/
@[expose] def intRound4 (rc0 : GlElem) (s : State4) : State4 :=
  let s1 : State4 := ⟨sbox7Gl (GlElem.add s.s0 rc0), s.s1, s.s2, s.s3⟩
  applyMI4 s1

/-- Inverse of single internal Poseidon2 round for `t = 4`. -/
@[expose] def intRound4Inv (rc0 : GlElem) (y : State4) : State4 :=
  let s1 := applyMI4Inv y
  ⟨GlElem.sub (sbox7InvGl s1.s0) rc0, s1.s1, s1.s2, s1.s3⟩

theorem intRound4Inv_intRound4 (rc0 : GlElem) (s : State4) :
    intRound4Inv rc0 (intRound4 rc0 s) = s := by
  unfold intRound4Inv intRound4
  dsimp only
  rw [applyMI4Inv_applyMI4]
  dsimp only
  rw [sbox7InvGl_sbox7Gl, GlElem.add_sub_cancel]

theorem intRound4_intRound4Inv (rc0 : GlElem) (y : State4) :
    intRound4 rc0 (intRound4Inv rc0 y) = y := by
  unfold intRound4 intRound4Inv
  dsimp only
  have hs : ∀ a : State4, (⟨sbox7Gl (GlElem.add (GlElem.sub (sbox7InvGl a.s0) rc0) rc0), a.s1, a.s2,
    a.s3⟩ : State4) = a := by
    intro a
    rw [GlElem.sub_eq_add_neg, GlElem.add_assoc, GlElem.add_neg_left, GlElem.add_zero_right,
      sbox7Gl_sbox7InvGl]
  rw [hs, applyMI4_applyMI4Inv]

/-- Apply `n` pre-round external rounds for `t = 4`. -/
@[expose] def applyPreExt4 : (n : Nat) → n ≤ 4 → State4 → State4
  | 0, _, s => s
  | k + 1, hk, s => extRound4 (rcExtPre4At ⟨k, by omega⟩) (applyPreExt4 k (by omega) s)

/-- Inverse of `applyPreExt4`. -/
@[expose] def applyPreExt4Inv : (n : Nat) → n ≤ 4 → State4 → State4
  | 0, _, y => y
  | k + 1, hk, y => applyPreExt4Inv k (by omega) (extRound4Inv (rcExtPre4At ⟨k, by omega⟩) y)

/-- Apply `n` internal rounds for `t = 4`. -/
@[expose] def applyInt4 : (n : Nat) → n ≤ 22 → State4 → State4
  | 0, _, s => s
  | k + 1, hk, s => intRound4 (rcInt4At ⟨k, by omega⟩) (applyInt4 k (by omega) s)

/-- Inverse of `applyInt4`. -/
@[expose] def applyInt4Inv : (n : Nat) → n ≤ 22 → State4 → State4
  | 0, _, y => y
  | k + 1, hk, y => applyInt4Inv k (by omega) (intRound4Inv (rcInt4At ⟨k, by omega⟩) y)

/-- Apply `n` post-round external rounds for `t = 4`. -/
@[expose] def applyPostExt4 : (n : Nat) → n ≤ 4 → State4 → State4
  | 0, _, s => s
  | k + 1, hk, s => extRound4 (rcExtPost4At ⟨k, by omega⟩) (applyPostExt4 k (by omega) s)

/-- Inverse of `applyPostExt4`. -/
@[expose] def applyPostExt4Inv : (n : Nat) → n ≤ 4 → State4 → State4
  | 0, _, y => y
  | k + 1, hk, y => applyPostExt4Inv k (by omega) (extRound4Inv (rcExtPost4At ⟨k, by omega⟩) y)

private theorem applyPreExt4_inv (n : Nat) (hn : n ≤ 4) (s : State4) :
    applyPreExt4Inv n hn (applyPreExt4 n hn s) = s := by
  induction n generalizing s with
  | zero => rfl
  | succ k ih =>
    simp only [applyPreExt4, applyPreExt4Inv, extRound4Inv_extRound4]
    exact ih (by omega) s

private theorem applyPreExt4_right_inv (n : Nat) (hn : n ≤ 4) (y : State4) :
    applyPreExt4 n hn (applyPreExt4Inv n hn y) = y := by
  induction n generalizing y with
  | zero => rfl
  | succ k ih =>
    simp only [applyPreExt4, applyPreExt4Inv]
    rw [ih (by omega), extRound4_extRound4Inv]

private theorem applyInt4_inv (n : Nat) (hn : n ≤ 22) (s : State4) :
    applyInt4Inv n hn (applyInt4 n hn s) = s := by
  induction n generalizing s with
  | zero => rfl
  | succ k ih =>
    simp only [applyInt4, applyInt4Inv, intRound4Inv_intRound4]
    exact ih (by omega) s

private theorem applyInt4_right_inv (n : Nat) (hn : n ≤ 22) (y : State4) :
    applyInt4 n hn (applyInt4Inv n hn y) = y := by
  induction n generalizing y with
  | zero => rfl
  | succ k ih =>
    simp only [applyInt4, applyInt4Inv]
    rw [ih (by omega), intRound4_intRound4Inv]

private theorem applyPostExt4_inv (n : Nat) (hn : n ≤ 4) (s : State4) :
    applyPostExt4Inv n hn (applyPostExt4 n hn s) = s := by
  induction n generalizing s with
  | zero => rfl
  | succ k ih =>
    simp only [applyPostExt4, applyPostExt4Inv, extRound4Inv_extRound4]
    exact ih (by omega) s

private theorem applyPostExt4_right_inv (n : Nat) (hn : n ≤ 4) (y : State4) :
    applyPostExt4 n hn (applyPostExt4Inv n hn y) = y := by
  induction n generalizing y with
  | zero => rfl
  | succ k ih =>
    simp only [applyPostExt4, applyPostExt4Inv]
    rw [ih (by omega), extRound4_extRound4Inv]

/-- Full 30-round (`R_F=8, R_P=22`) Poseidon2 permutation for `t = 4`. -/
@[expose] def poseidon2Permute (s : State4) : State4 :=
  applyPostExt4 4 (Nat.le_refl 4)
    (applyInt4 22 (Nat.le_refl 22) (applyPreExt4 4 (Nat.le_refl 4) (applyME s)))

/-- Exact algebraic inverse of `poseidon2Permute`. -/
@[expose] def poseidon2PermuteInv (y : State4) : State4 :=
  applyMEInv (applyPreExt4Inv 4 (Nat.le_refl 4)
    (applyInt4Inv 22 (Nat.le_refl 22) (applyPostExt4Inv 4 (Nat.le_refl 4) y)))

theorem poseidon2Permute_inv (s : State4) : poseidon2PermuteInv (poseidon2Permute s) = s := by
  unfold poseidon2PermuteInv poseidon2Permute
  rw [applyPostExt4_inv, applyInt4_inv, applyPreExt4_inv, applyMEInv_applyME]

theorem poseidon2Permute_right_inv (y : State4) : poseidon2Permute (poseidon2PermuteInv y) = y := by
  unfold poseidon2Permute poseidon2PermuteInv
  rw [applyME_applyMEInv, applyPreExt4_right_inv, applyInt4_right_inv, applyPostExt4_right_inv]

theorem poseidon2Permute_injective {a b : State4}
    (h : poseidon2Permute a = poseidon2Permute b) : a = b := by
  have h1 := congrArg poseidon2PermuteInv h
  rwa [poseidon2Permute_inv, poseidon2Permute_inv] at h1

theorem poseidon2Permute_surjective (y : State4) : ∃ x : State4, poseidon2Permute x = y :=
  ⟨poseidon2PermuteInv y, poseidon2Permute_right_inv y⟩

/-- Single external Poseidon2 round for `t = 8`. -/
@[expose] def extRound8 (rc : State8) (s : State8) : State8 :=
  applyME8 (sbox7State8 (state8Add s rc))
/-- Inverse of single external Poseidon2 round for `t = 8`. -/
@[expose] def extRound8Inv (rc : State8) (y : State8) : State8 :=
  state8Sub (sbox7InvState8 (applyME8Inv y)) rc

theorem extRound8Inv_extRound8 (rc s : State8) :
    extRound8Inv rc (extRound8 rc s) = s := by
  unfold extRound8Inv extRound8
  rw [applyME8Inv_applyME8, sbox7InvState8_sbox7State8, state8Sub_state8Add_cancel]

theorem extRound8_extRound8Inv (rc y : State8) :
    extRound8 rc (extRound8Inv rc y) = y := by
  unfold extRound8 extRound8Inv
  rw [state8Add_state8Sub_cancel, sbox7State8_sbox7InvState8, applyME8_applyME8Inv]

/-- Single internal Poseidon2 round for `t = 8`. -/
@[expose] def intRound8 (rc0 : GlElem) (s : State8) : State8 :=
  let s1 : State8 := ⟨sbox7Gl (GlElem.add s.s0 rc0), s.s1, s.s2, s.s3, s.s4, s.s5, s.s6, s.s7⟩
  applyMI8 s1

/-- Inverse of single internal Poseidon2 round for `t = 8`. -/
@[expose] def intRound8Inv (rc0 : GlElem) (y : State8) : State8 :=
  let s1 := applyMI8Inv y
  ⟨GlElem.sub (sbox7InvGl s1.s0) rc0, s1.s1, s1.s2, s1.s3, s1.s4, s1.s5, s1.s6, s1.s7⟩

theorem intRound8Inv_intRound8 (rc0 : GlElem) (s : State8) :
    intRound8Inv rc0 (intRound8 rc0 s) = s := by
  unfold intRound8Inv intRound8
  dsimp only
  rw [applyMI8Inv_applyMI8]
  dsimp only
  rw [sbox7InvGl_sbox7Gl, GlElem.add_sub_cancel]

theorem intRound8_intRound8Inv (rc0 : GlElem) (y : State8) :
    intRound8 rc0 (intRound8Inv rc0 y) = y := by
  unfold intRound8 intRound8Inv
  dsimp only
  have hs : ∀ a : State8, (⟨sbox7Gl (GlElem.add (GlElem.sub (sbox7InvGl a.s0) rc0) rc0), a.s1, a.s2,
    a.s3, a.s4, a.s5, a.s6, a.s7⟩ : State8) = a := by
    intro a
    rw [GlElem.sub_eq_add_neg, GlElem.add_assoc, GlElem.add_neg_left, GlElem.add_zero_right,
      sbox7Gl_sbox7InvGl]
  rw [hs, applyMI8_applyMI8Inv]

/-- Apply `n` pre-round external rounds for `t = 8`. -/
@[expose] def applyPreExt8 : (n : Nat) → n ≤ 4 → State8 → State8
  | 0, _, s => s
  | k + 1, hk, s => extRound8 (rcExtPre8At ⟨k, by omega⟩) (applyPreExt8 k (by omega) s)

/-- Inverse of `applyPreExt8`. -/
@[expose] def applyPreExt8Inv : (n : Nat) → n ≤ 4 → State8 → State8
  | 0, _, y => y
  | k + 1, hk, y => applyPreExt8Inv k (by omega) (extRound8Inv (rcExtPre8At ⟨k, by omega⟩) y)

/-- Apply `n` internal rounds for `t = 8`. -/
@[expose] def applyInt8 : (n : Nat) → n ≤ 22 → State8 → State8
  | 0, _, s => s
  | k + 1, hk, s => intRound8 (rcInt8At ⟨k, by omega⟩) (applyInt8 k (by omega) s)

/-- Inverse of `applyInt8`. -/
@[expose] def applyInt8Inv : (n : Nat) → n ≤ 22 → State8 → State8
  | 0, _, y => y
  | k + 1, hk, y => applyInt8Inv k (by omega) (intRound8Inv (rcInt8At ⟨k, by omega⟩) y)

/-- Apply `n` post-round external rounds for `t = 8`. -/
@[expose] def applyPostExt8 : (n : Nat) → n ≤ 4 → State8 → State8
  | 0, _, s => s
  | k + 1, hk, s => extRound8 (rcExtPost8At ⟨k, by omega⟩) (applyPostExt8 k (by omega) s)

/-- Inverse of `applyPostExt8`. -/
@[expose] def applyPostExt8Inv : (n : Nat) → n ≤ 4 → State8 → State8
  | 0, _, y => y
  | k + 1, hk, y => applyPostExt8Inv k (by omega) (extRound8Inv (rcExtPost8At ⟨k, by omega⟩) y)

private theorem applyPreExt8_inv (n : Nat) (hn : n ≤ 4) (s : State8) :
    applyPreExt8Inv n hn (applyPreExt8 n hn s) = s := by
  induction n generalizing s with
  | zero => rfl
  | succ k ih =>
    simp only [applyPreExt8, applyPreExt8Inv, extRound8Inv_extRound8]
    exact ih (by omega) s

private theorem applyPreExt8_right_inv (n : Nat) (hn : n ≤ 4) (y : State8) :
    applyPreExt8 n hn (applyPreExt8Inv n hn y) = y := by
  induction n generalizing y with
  | zero => rfl
  | succ k ih =>
    simp only [applyPreExt8, applyPreExt8Inv]
    rw [ih (by omega), extRound8_extRound8Inv]

private theorem applyInt8_inv (n : Nat) (hn : n ≤ 22) (s : State8) :
    applyInt8Inv n hn (applyInt8 n hn s) = s := by
  induction n generalizing s with
  | zero => rfl
  | succ k ih =>
    simp only [applyInt8, applyInt8Inv, intRound8Inv_intRound8]
    exact ih (by omega) s

private theorem applyInt8_right_inv (n : Nat) (hn : n ≤ 22) (y : State8) :
    applyInt8 n hn (applyInt8Inv n hn y) = y := by
  induction n generalizing y with
  | zero => rfl
  | succ k ih =>
    simp only [applyInt8, applyInt8Inv]
    rw [ih (by omega), intRound8_intRound8Inv]

private theorem applyPostExt8_inv (n : Nat) (hn : n ≤ 4) (s : State8) :
    applyPostExt8Inv n hn (applyPostExt8 n hn s) = s := by
  induction n generalizing s with
  | zero => rfl
  | succ k ih =>
    simp only [applyPostExt8, applyPostExt8Inv, extRound8Inv_extRound8]
    exact ih (by omega) s

private theorem applyPostExt8_right_inv (n : Nat) (hn : n ≤ 4) (y : State8) :
    applyPostExt8 n hn (applyPostExt8Inv n hn y) = y := by
  induction n generalizing y with
  | zero => rfl
  | succ k ih =>
    simp only [applyPostExt8, applyPostExt8Inv]
    rw [ih (by omega), extRound8_extRound8Inv]

/-- Full 30-round (`R_F=8, R_P=22`) Poseidon2 permutation for `t = 8`. -/
@[expose] def poseidon2Permute8 (s : State8) : State8 :=
  applyPostExt8 4 (Nat.le_refl 4)
    (applyInt8 22 (Nat.le_refl 22) (applyPreExt8 4 (Nat.le_refl 4) (applyME8 s)))

/-- Exact algebraic inverse of `poseidon2Permute8`. -/
@[expose] def poseidon2Permute8Inv (y : State8) : State8 :=
  applyME8Inv (applyPreExt8Inv 4 (Nat.le_refl 4)
    (applyInt8Inv 22 (Nat.le_refl 22) (applyPostExt8Inv 4 (Nat.le_refl 4) y)))

theorem poseidon2Permute8_inv (s : State8) : poseidon2Permute8Inv (poseidon2Permute8 s) = s := by
  unfold poseidon2Permute8Inv poseidon2Permute8
  rw [applyPostExt8_inv, applyInt8_inv, applyPreExt8_inv, applyME8Inv_applyME8]

theorem poseidon2Permute8_right_inv (y : State8) : poseidon2Permute8 (poseidon2Permute8Inv y) =
    y := by
  unfold poseidon2Permute8 poseidon2Permute8Inv
  rw [applyME8_applyME8Inv, applyPreExt8_right_inv, applyInt8_right_inv, applyPostExt8_right_inv]

theorem poseidon2Permute8_injective {a b : State8} (h : poseidon2Permute8 a =
    poseidon2Permute8 b) : a = b := by
  have h1 := congrArg poseidon2Permute8Inv h
  rwa [poseidon2Permute8_inv, poseidon2Permute8_inv] at h1

theorem poseidon2Permute8_surjective (y : State8) : ∃ x : State8, poseidon2Permute8 x = y :=
  ⟨poseidon2Permute8Inv y, poseidon2Permute8_right_inv y⟩

/-- Single external Poseidon2 round for `t = 12`. -/
@[expose] def extRound12 (rc : State12) (s : State12) : State12 :=
  applyME12 (sbox7State12 (state12Add s rc))
/-- Inverse of single external Poseidon2 round for `t = 12`. -/
@[expose] def extRound12Inv (rc : State12) (y : State12) : State12 :=
  state12Sub (sbox7InvState12 (applyME12Inv y)) rc

theorem extRound12Inv_extRound12 (rc s : State12) :
    extRound12Inv rc (extRound12 rc s) = s := by
  unfold extRound12Inv extRound12
  rw [applyME12Inv_applyME12, sbox7InvState12_sbox7State12, state12Sub_state12Add_cancel]

theorem extRound12_extRound12Inv (rc y : State12) :
    extRound12 rc (extRound12Inv rc y) = y := by
  unfold extRound12 extRound12Inv
  rw [state12Add_state12Sub_cancel, sbox7State12_sbox7InvState12, applyME12_applyME12Inv]

/-- Single internal Poseidon2 round for `t = 12`. -/
@[expose] def intRound12 (rc0 : GlElem) (s : State12) : State12 :=
  let s1 : State12 :=
    ⟨sbox7Gl (GlElem.add s.s0 rc0), s.s1, s.s2, s.s3, s.s4, s.s5, s.s6, s.s7, s.s8, s.s9, s.s10,
      s.s11⟩
  applyMI12 s1

/-- Inverse of single internal Poseidon2 round for `t = 12`. -/
@[expose] def intRound12Inv (rc0 : GlElem) (y : State12) : State12 :=
  let s1 := applyMI12Inv y
  ⟨GlElem.sub (sbox7InvGl s1.s0) rc0, s1.s1, s1.s2, s1.s3, s1.s4, s1.s5, s1.s6, s1.s7, s1.s8, s1.s9,
    s1.s10, s1.s11⟩

theorem intRound12Inv_intRound12 (rc0 : GlElem) (s : State12) :
    intRound12Inv rc0 (intRound12 rc0 s) = s := by
  unfold intRound12Inv intRound12
  dsimp only
  rw [applyMI12Inv_applyMI12]
  dsimp only
  rw [sbox7InvGl_sbox7Gl, GlElem.add_sub_cancel]

theorem intRound12_intRound12Inv (rc0 : GlElem) (y : State12) :
    intRound12 rc0 (intRound12Inv rc0 y) = y := by
  unfold intRound12 intRound12Inv
  dsimp only
  have hs : ∀ a : State12,
      (⟨sbox7Gl (GlElem.add (GlElem.sub (sbox7InvGl a.s0) rc0) rc0), a.s1, a.s2,
        a.s3, a.s4, a.s5, a.s6, a.s7, a.s8, a.s9, a.s10, a.s11⟩ : State12) = a := by
    intro a
    rw [GlElem.sub_eq_add_neg, GlElem.add_assoc, GlElem.add_neg_left, GlElem.add_zero_right,
      sbox7Gl_sbox7InvGl]
  rw [hs, applyMI12_applyMI12Inv]

/-- Apply `n` pre-round external rounds for `t = 12`. -/
@[expose] def applyPreExt12 : (n : Nat) → n ≤ 4 → State12 → State12
  | 0, _, s => s
  | k + 1, hk, s => extRound12 (rcExtPre12At ⟨k, by omega⟩) (applyPreExt12 k (by omega) s)

/-- Inverse of `applyPreExt12`. -/
@[expose] def applyPreExt12Inv : (n : Nat) → n ≤ 4 → State12 → State12
  | 0, _, y => y
  | k + 1, hk, y => applyPreExt12Inv k (by omega) (extRound12Inv (rcExtPre12At ⟨k, by omega⟩) y)

/-- Apply `n` internal rounds for `t = 12`. -/
@[expose] def applyInt12 : (n : Nat) → n ≤ 22 → State12 → State12
  | 0, _, s => s
  | k + 1, hk, s => intRound12 (rcInt12At ⟨k, by omega⟩) (applyInt12 k (by omega) s)

/-- Inverse of `applyInt12`. -/
@[expose] def applyInt12Inv : (n : Nat) → n ≤ 22 → State12 → State12
  | 0, _, y => y
  | k + 1, hk, y => applyInt12Inv k (by omega) (intRound12Inv (rcInt12At ⟨k, by omega⟩) y)

/-- Apply `n` post-round external rounds for `t = 12`. -/
@[expose] def applyPostExt12 : (n : Nat) → n ≤ 4 → State12 → State12
  | 0, _, s => s
  | k + 1, hk, s => extRound12 (rcExtPost12At ⟨k, by omega⟩) (applyPostExt12 k (by omega) s)

/-- Inverse of `applyPostExt12`. -/
@[expose] def applyPostExt12Inv : (n : Nat) → n ≤ 4 → State12 → State12
  | 0, _, y => y
  | k + 1, hk, y => applyPostExt12Inv k (by omega) (extRound12Inv (rcExtPost12At ⟨k, by omega⟩) y)

private theorem applyPreExt12_inv (n : Nat) (hn : n ≤ 4) (s : State12) :
    applyPreExt12Inv n hn (applyPreExt12 n hn s) = s := by
  induction n generalizing s with
  | zero => rfl
  | succ k ih =>
    simp only [applyPreExt12, applyPreExt12Inv, extRound12Inv_extRound12]
    exact ih (by omega) s

private theorem applyPreExt12_right_inv (n : Nat) (hn : n ≤ 4) (y : State12) :
    applyPreExt12 n hn (applyPreExt12Inv n hn y) = y := by
  induction n generalizing y with
  | zero => rfl
  | succ k ih =>
    simp only [applyPreExt12, applyPreExt12Inv]
    rw [ih (by omega), extRound12_extRound12Inv]

private theorem applyInt12_inv (n : Nat) (hn : n ≤ 22) (s : State12) :
    applyInt12Inv n hn (applyInt12 n hn s) = s := by
  induction n generalizing s with
  | zero => rfl
  | succ k ih =>
    simp only [applyInt12, applyInt12Inv, intRound12Inv_intRound12]
    exact ih (by omega) s

private theorem applyInt12_right_inv (n : Nat) (hn : n ≤ 22) (y : State12) :
    applyInt12 n hn (applyInt12Inv n hn y) = y := by
  induction n generalizing y with
  | zero => rfl
  | succ k ih =>
    simp only [applyInt12, applyInt12Inv]
    rw [ih (by omega), intRound12_intRound12Inv]

private theorem applyPostExt12_inv (n : Nat) (hn : n ≤ 4) (s : State12) :
    applyPostExt12Inv n hn (applyPostExt12 n hn s) = s := by
  induction n generalizing s with
  | zero => rfl
  | succ k ih =>
    simp only [applyPostExt12, applyPostExt12Inv, extRound12Inv_extRound12]
    exact ih (by omega) s

private theorem applyPostExt12_right_inv (n : Nat) (hn : n ≤ 4) (y : State12) :
    applyPostExt12 n hn (applyPostExt12Inv n hn y) = y := by
  induction n generalizing y with
  | zero => rfl
  | succ k ih =>
    simp only [applyPostExt12, applyPostExt12Inv]
    rw [ih (by omega), extRound12_extRound12Inv]

/-- Full 30-round (`R_F=8, R_P=22`) Poseidon2 permutation for `t = 12`. -/
@[expose] def poseidon2Permute12 (s : State12) : State12 :=
  applyPostExt12 4 (Nat.le_refl 4)
    (applyInt12 22 (Nat.le_refl 22) (applyPreExt12 4 (Nat.le_refl 4) (applyME12 s)))

/-- Exact algebraic inverse of `poseidon2Permute12`. -/
@[expose] def poseidon2Permute12Inv (y : State12) : State12 :=
  applyME12Inv (applyPreExt12Inv 4 (Nat.le_refl 4)
    (applyInt12Inv 22 (Nat.le_refl 22) (applyPostExt12Inv 4 (Nat.le_refl 4) y)))

theorem poseidon2Permute12_inv (s : State12) : poseidon2Permute12Inv (poseidon2Permute12 s) =
    s := by
  unfold poseidon2Permute12Inv poseidon2Permute12
  rw [applyPostExt12_inv, applyInt12_inv, applyPreExt12_inv, applyME12Inv_applyME12]

theorem poseidon2Permute12_right_inv (y : State12) : poseidon2Permute12 (poseidon2Permute12Inv y) =
    y := by
  unfold poseidon2Permute12 poseidon2Permute12Inv
  rw [applyME12_applyME12Inv, applyPreExt12_right_inv, applyInt12_right_inv,
    applyPostExt12_right_inv]

theorem poseidon2Permute12_injective {a b : State12} (h : poseidon2Permute12 a =
    poseidon2Permute12 b) : a = b := by
  have h1 := congrArg poseidon2Permute12Inv h
  rwa [poseidon2Permute12_inv, poseidon2Permute12_inv] at h1

theorem poseidon2Permute12_surjective (y : State12) : ∃ x : State12, poseidon2Permute12 x = y :=
  ⟨poseidon2Permute12Inv y, poseidon2Permute12_right_inv y⟩

-- ============================================================================
-- Section 6: Width-8 Feed-Forward Compression, Width-12 Fixed-Length Sponge & FRI Tags
-- ============================================================================

/-- Width-8 4-limb (`256`-bit) 2-to-1 truncated permutation feed-forward compression
    `Tr_4(P_8(x) + x)` (`2023/323` §3.1). -/
@[expose] def poseidon2Compress2to1 (left right : Digest4) : Digest4 :=
  let x : State8 := ⟨left.d0, left.d1, left.d2, left.d3, right.d0, right.d1, right.d2, right.d3⟩
  let y := state8Add (poseidon2Permute8 x) x
  ⟨y.s0, y.s1, y.s2, y.s3⟩

/-- Width-12 sponge (`rate = 8, capacity = 4`) initialized with domain tag, height, and index. -/
@[expose] def sponge12Init (tag height index : GlElem) : State12 :=
  ⟨GlElem.zero, GlElem.zero, GlElem.zero, GlElem.zero,
   GlElem.zero, GlElem.zero, GlElem.zero, GlElem.zero,
   tag, height, index, GlElem.zero⟩

/-- Absorb one 8-limb rate block into the width-12 sponge and permute. -/
@[expose] def sponge12AbsorbBlock (st : State12)
    (b0 b1 b2 b3 b4 b5 b6 b7 : GlElem) : State12 :=
  let st1 : State12 := ⟨
    GlElem.add st.s0 b0, GlElem.add st.s1 b1, GlElem.add st.s2 b2, GlElem.add st.s3 b3,
    GlElem.add st.s4 b4, GlElem.add st.s5 b5, GlElem.add st.s6 b6, GlElem.add st.s7 b7,
    st.s8, st.s9, st.s10, st.s11⟩
  poseidon2Permute12 st1

/-- Fixed-length sponge absorption (`rate = 8`). Note: empty input `[]` skips the permutation and
    short final blocks are zero-padded; callers must pass fixed-length inputs (e.g., `friHashLeaf`
    uses length `2` and `friHashNode` uses length `8`) or explicit length framing. -/
@[expose] def sponge12Absorb (st : State12) : List GlElem → State12
  | [] => st
  | b0 :: b1 :: b2 :: b3 :: b4 :: b5 :: b6 :: b7 :: rest =>
      sponge12Absorb (sponge12AbsorbBlock st b0 b1 b2 b3 b4 b5 b6 b7) rest
  | [b0] =>
      sponge12AbsorbBlock st b0 GlElem.zero GlElem.zero GlElem.zero GlElem.zero GlElem.zero
        GlElem.zero GlElem.zero
  | [b0, b1] =>
      sponge12AbsorbBlock st b0 b1 GlElem.zero GlElem.zero GlElem.zero GlElem.zero GlElem.zero
        GlElem.zero
  | [b0, b1, b2] =>
      sponge12AbsorbBlock st b0 b1 b2 GlElem.zero GlElem.zero GlElem.zero GlElem.zero GlElem.zero
  | [b0, b1, b2,
    b3] => sponge12AbsorbBlock st b0 b1 b2 b3 GlElem.zero GlElem.zero GlElem.zero GlElem.zero
  | [b0, b1, b2, b3,
    b4] => sponge12AbsorbBlock st b0 b1 b2 b3 b4 GlElem.zero GlElem.zero GlElem.zero
  | [b0, b1, b2, b3, b4, b5] => sponge12AbsorbBlock st b0 b1 b2 b3 b4 b5 GlElem.zero GlElem.zero
  | [b0, b1, b2, b3, b4, b5, b6] => sponge12AbsorbBlock st b0 b1 b2 b3 b4 b5 b6 GlElem.zero

/-- Squeeze the first 4 limbs (`256`-bit `Digest4`) from a width-12 sponge state. -/
@[expose] def sponge12Squeeze (st : State12) : Digest4 := ⟨st.s0, st.s1, st.s2, st.s3⟩

/-- Fixed-length domain-separated width-12 Poseidon2 sponge hash (`rate = 8, capacity = 4`). -/
@[expose] def poseidon2SpongeHash (tag height index : GlElem) (elems : List GlElem) : Digest4 :=
  sponge12Squeeze (sponge12Absorb (sponge12Init tag height index) elems)

/-- Canonical FRI leaf Merkle domain separation tag (`FRI2_LEA` = `0x465249325F4C4541`). -/
@[expose] def friLeafDomainTag : GlElem := ⟨0x465249325F4C4541, by decide⟩

/-- Canonical FRI internal node Merkle domain separation tag (`FRI2_NOD` = `0x465249325F4E4F44`). -/
@[expose] def friNodeDomainTag : GlElem := ⟨0x465249325F4E4F44, by decide⟩

theorem friLeafDomainTag_ne_node : friLeafDomainTag ≠ friNodeDomainTag := by decide

/-- Full post-permutation 12-limb state of `friHashLeaf`. -/
@[expose] def friHashLeafState (leafIdx : GlElem) (v : Fp2) : State12 :=
  sponge12Absorb (sponge12Init friLeafDomainTag GlElem.zero leafIdx) [v.c0, v.c1]

/-- Full post-permutation 12-limb state of `friHashNode`. -/
@[expose] def friHashNodeState (height nodeIdx : GlElem) (left right : Digest4) : State12 :=
  sponge12Absorb (sponge12Init friNodeDomainTag height nodeIdx)
    [left.d0, left.d1, left.d2, left.d3, right.d0, right.d1, right.d2, right.d3]

/-- Domain-separated FRI Merkle leaf hash binding `leafIdx` and `Fp2` evaluation `(c0, c1)`. -/
@[expose] def friHashLeaf (leafIdx : GlElem) (v : Fp2) : Digest4 :=
  poseidon2SpongeHash friLeafDomainTag GlElem.zero leafIdx [v.c0, v.c1]

/-- Domain-separated FRI Merkle internal node hash binding `(height, nodeIdx)` and two digests. -/
@[expose] def friHashNode (height nodeIdx : GlElem) (left right : Digest4) : Digest4 :=
  poseidon2SpongeHash friNodeDomainTag height nodeIdx
    [left.d0, left.d1, left.d2, left.d3, right.d0, right.d1, right.d2, right.d3]

theorem friHashLeaf_eq_squeeze (leafIdx : GlElem) (v : Fp2) :
    friHashLeaf leafIdx v = sponge12Squeeze (friHashLeafState leafIdx v) := rfl

theorem friHashNode_eq_squeeze (height nodeIdx : GlElem) (left right : Digest4) :
    friHashNode height nodeIdx left right =
      sponge12Squeeze (friHashNodeState height nodeIdx left right) := rfl

theorem friHashLeaf_domain_tag_distinct (h idx1 idx2 : GlElem) :
    sponge12Init friLeafDomainTag GlElem.zero idx1 ≠ sponge12Init friNodeDomainTag h idx2 := by
  intro heq
  exact friLeafDomainTag_ne_node (congrArg State12.s8 heq)

/-- Full 12-limb post-permutation state separation between leaf and internal node hashes. -/
theorem friHashLeaf_state_ne_friHashNode_state
    (leafIdx height nodeIdx : GlElem) (v : Fp2) (left right : Digest4) :
    friHashLeafState leafIdx v ≠ friHashNodeState height nodeIdx left right := by
  intro heq
  unfold friHashLeafState friHashNodeState sponge12Absorb sponge12AbsorbBlock sponge12Init at heq
  dsimp only at heq
  have hpre := poseidon2Permute12_injective heq
  exact friLeafDomainTag_ne_node (congrArg State12.s8 hpre)

end Papers.zk_goldilocks_poseidon2_fri
