module

public import LeanVM.ZkMode.MaskRank
public import LeanVM.Protocol.EndToEnd.Front.LayoutStack

/-!
# Lemma E's predicates hold: rank witnesses

`Run.Good`'s rank conditions are satisfiable at every stack and key size. With the OOD points'
high coordinates the bits of the mask's 16-word block (`oodWeight_on_mask`), a weight on the mask
words is the 4-variable `eq(j, z_low)`, so the rank is that of a `3r × 16` core matrix of the low
points alone (`maskMatrix_eq_core`). For one choice of the low points (below, sampled) the kernel
checks the core matrix's entries and a right inverse (`decide +kernel`), so its rank is full
(`rank_of_mul_eq_one`):

* `stack_rank_witness`: for `n ≥ 4` variables and a mask at `16 a < 2^n`, and any plain weights
  vanishing before it, there are OOD points and a mask point `p` (with `λ = 1`) of rank 9;
* `key_rank_witness`: likewise, two OOD points of rank 6.
-/

@[expose] public section

namespace ZkMode

open LeanVM.Parameters LeanVM.Protocol.Verifier LeanVM.Protocol.EndToEnd LeanVM.Protocol.Whir.Complete

/-! ## The weights on the mask -/

theorem eqEval_boolPoint_self : ∀ (m a : Nat), eqEval (boolPoint m a) (boolPoint m a) = 1
  | 0, _ => rfl
  | m + 1, a => by
    rw [boolPoint_succ, eqEval_cons, eqEval_boolPoint_self m (a / 2), mul_one]
    split_ifs <;> simp [show (1 : E) + 1 = 0 from CharTwo.add_self_eq_zero 1]

/-- **An OOD weight on the mask words**: with the point's high coordinates the bits of the
block `a`, word `16 a + j` weighs `eq(j, z_low)`. -/
theorem oodWeight_on_mask (n a : Nat) (hn : 4 ≤ n) (zl : List E) (hzl : zl.length = 4) (j : Fin 16) :
    oodWeight n (zl ++ boolPoint (n - 4) a) (16 * a + j) = eqEval (boolPoint 4 j) zl := by
  have h := LeanVM.Protocol.EndToEnd.Front.boolPoint_add_two_pow_mul 4 (n - 4) j a j.isLt
  rw [Nat.add_sub_cancel' hn] at h
  rw [oodWeight, show 16 * a + j.val = j.val + 2 ^ 4 * a by omega, h,
    eqEval_append _ _ _ _ (by rw [length_boolPoint, hzl]), eqEval_boolPoint_self, mul_one]

/-! ## Full rank from a right inverse -/

theorem rank_of_mul_eq_one {r : Nat} (A : Matrix (Fin r × Fin 3) (Fin 16) K)
    (B : Matrix (Fin 16) (Fin r × Fin 3) K) (h : A * B = 1) : A.rank = 3 * r := by
  refine le_antisymm ?_ ?_
  · refine A.rank_le_card_height.trans_eq ?_
    simp [mul_comm]
  · have := Matrix.rank_mul_le_left A B
    rw [h, Matrix.rank_one] at this
    simpa [mul_comm] using this

/-- A `3r × 16` matrix from rows of numbers, row `3k + l`. -/
def matOf {r : Nat} (rows : List (List Nat)) : Matrix (Fin r × Fin 3) (Fin 16) K :=
  fun i j ↦ K.ofBits ((rows.getD (3 * i.1 + i.2) []).getD j 0)

/-- A `16 × 3r` matrix from rows of numbers, column `3k + l`. -/
def invOf {r : Nat} (rows : List (List Nat)) : Matrix (Fin 16) (Fin r × Fin 3) K :=
  fun j k ↦ K.ofBits ((rows.getD j []).getD (3 * k.1 + k.2) 0)

/-- `A B = 1`, checked as lists. -/
theorem mul_eq_one_of_check {r : Nat} (A : Matrix (Fin r × Fin 3) (Fin 16) K)
    (B : Matrix (Fin 16) (Fin r × Fin 3) K)
    (h : ∀ k : Fin r, ∀ l : Fin 3, ∀ k' : Fin r, ∀ l' : Fin 3,
      (List.ofFn fun j ↦ A (k, l) j * B j (k', l')).sum = if k = k' ∧ l = l' then 1 else 0) :
    A * B = 1 := by
  ext ⟨k, l⟩ ⟨k', l'⟩
  rw [Matrix.mul_apply, ← List.sum_ofFn, h, Matrix.one_apply]
  simp only [Prod.mk.injEq]

/-- The core weights: the low points' `eq(j, ·)` on mask word `j`. -/
def coreWeights {r : Nat} (pts : Fin r → List E) : Fin r → Nat → E :=
  fun k j ↦ eqEval (boolPoint 4 j) (pts k)

/-! ## The stack's witness -/

/-- Witness point 0. -/
def stackPoint0 : List E :=
  [E.ofLimbs (K.ofBits 8805) (K.ofBits 37303) (K.ofBits 55537), E.ofLimbs (K.ofBits 52577) (K.ofBits 50054) (K.ofBits 4135), E.ofLimbs (K.ofBits 16716) (K.ofBits 7727) (K.ofBits 32468), E.ofLimbs (K.ofBits 49870) (K.ofBits 29457) (K.ofBits 30949)]

/-- Witness point 1. -/
def stackPoint1 : List E :=
  [E.ofLimbs (K.ofBits 42702) (K.ofBits 24878) (K.ofBits 51689), E.ofLimbs (K.ofBits 13759) (K.ofBits 6151) (K.ofBits 31972), E.ofLimbs (K.ofBits 1857) (K.ofBits 58544) (K.ofBits 54772), E.ofLimbs (K.ofBits 25546) (K.ofBits 28361) (K.ofBits 39809)]

/-- Witness point 2. -/
def stackPoint2 : List E :=
  [E.ofLimbs (K.ofBits 49956) (K.ofBits 50276) (K.ofBits 138), E.ofLimbs (K.ofBits 45602) (K.ofBits 29188) (K.ofBits 17454), E.ofLimbs (K.ofBits 47286) (K.ofBits 52548) (K.ofBits 14992), E.ofLimbs (K.ofBits 38741) (K.ofBits 61949) (K.ofBits 6699)]

/-- The core matrix's entries, row `3k + l`. -/
def stackA : List (List Nat) :=
  [[1032370114173959903, 1032364985468332778, 1032355753602068350, 1032361483036106919, 1032316604564575547, 1032312918132704423, 1032339489346375852, 1032342538479638547, 1032356346566176927, 1032362230389665951, 1032370569306421369, 1032365321145721560, 1032340253718532536, 1032343183931808113, 1032316955682680588, 1032313425767153578], [38233289700880376, 38245225904036783, 38213560134060751, 38219205577112915, 38239798783735143, 38229784155373792, 38224633805376374, 38217064385252907, 38242698359802422, 38235130039316502, 38221732664544521, 38211720341252813, 38231761911153765, 38237406960303123, 38215087444789707, 38227024948797256], [676849858967865588, 676868128358117024, 676859192220817391, 676876387072816629, 676856449852869581, 676874748061582089, 676848223836866863, 676865379903176000, 676874337440262349, 676856309401500308, 676864969602857394, 676848084322505073, 676867712411956461, 676849723054757891, 676875972202078362, 676859057086942731], [604318950726231588, 604315027676862132, 604258931818429864, 604273993338947356, 604297852409098749, 604300401280545436, 604290626591789143, 604276941953579737, 604302811235001516, 604299863739726000, 604274662593850312, 604288465203641008, 604317322527117912, 604321094973671435, 604271563865768405, 604256938031805736], [390005427476430904, 389990991821004940, 390039482656847080, 390027237643399004, 389991273286707961, 390005141370250581, 390027517985831034, 390039196307907103, 389987352279806128, 390007826361624760, 390021406297511564, 390044070673535284, 390008111394800523, 389987070753729692, 390044358036939466, 390021126088621220], [162135510405018184, 162134203832622696, 162174512056477020, 162175269424128580, 162146367815715991, 162145062125965214, 162168052715863496, 162168810185444984, 162148613550662812, 162147307670143140, 162196593347534928, 162197349804833444, 162159746365159007, 162158440789524906, 162189858497797425, 162190615689826185], [933457911306366984, 933506424577685558, 933447701841700138, 933495948678423108, 933478554838520492, 933465508968443652, 933489185012974228, 933475837292783416, 933482651358163797, 933460792245595434, 933493332744207636, 933471208539214988, 933453814087637742, 933511140370219812, 933443552739791504, 933500578506222568], [482909423511133193, 482935043472683664, 482908623159611290, 482935775477647708, 482909081144378374, 482934174733521472, 482907819675484924, 482935506956569880, 482922335443355001, 482929819175595752, 482920987795400842, 482931100183619072, 482922555879148850, 482930604531199096, 482921844861530572, 482931384536433760], [1286466610583715003, 1286436189228745438, 1286416933354630676, 1286447398282578740, 1286443055351146970, 1286474034882437196, 1286458114009664512, 1286427109455824120, 1286443621150211799, 1286474634816587032, 1286457580254528718, 1286426608146636500, 1286466108739734402, 1286435653411046288, 1286417533280388708, 1286447962110244232]]

/-- A right inverse, row `j`. -/
def stackB : List (List Nat) :=
  [[2532253186069726370, 12517957011635648888, 12157936489095007587, 13842144200379902555, 17044096819495915163, 3199051591778044310, 13156328393433817015, 15562932052450642299, 3962922370740406089], [1685673423813827094, 18412137213974656247, 11223975128019114059, 5246642909181387702, 4993971723900130314, 4621574581738462376, 13700150304753500923, 938838421987873603, 8909969588970563327], [11208053942415095899, 12047168826806438290, 12734245154865342377, 11323452408247090676, 17713901857823647798, 17051735466270319896, 12182562771868317633, 18096106099721762748, 6812288713683728923], [5622505402884845226, 16240303762547413316, 13773295832883770079, 11576920947389794178, 11070055247059217019, 18101202135573117564, 1280442300499996380, 9925450962954485115, 7473394234452571339], [13828996541389744478, 16668069942218318578, 17278381012676783008, 6380206242707705127, 11311845519404509393, 3223411485786970952, 6391238267970553490, 6102867161566264452, 14002744911017829008], [10044344088691829857, 7183112294904554474, 13131145860150976749, 14172552570987294509, 1327822603884093198, 2875895564505091879, 591054420106282627, 13366413410687492297, 3996404141756101229], [10238578646844834185, 2711697346704419980, 1229773489782414717, 12188828764092259043, 17166816732706781420, 15213807766710444396, 7457553118747661936, 215331488626441968, 5205088006084818965], [1854763766312084596, 18347613430516635754, 9412348037327364519, 5266412435416081746, 16172311913074565922, 7288501711767209139, 9733864125068616103, 17398468390919732769, 15536932791740980252], [16008660830512932457, 11014708553633068050, 2333965206234285092, 1189652340507102628, 11014739300522673486, 7392785107657322251, 7965450475168909532, 17775167129151714931, 18203648843835030061], [0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0]]

set_option maxHeartbeats 0 in
/-- `stackB` is a right inverse of the stack's core matrix. -/
theorem stack_core_inv :
    maskMatrix 16 (coreWeights ![stackPoint0, stackPoint1, stackPoint2]) 0 * invOf (r := 3) stackB = 1 := by
  have hA : maskMatrix 16 (coreWeights ![stackPoint0, stackPoint1, stackPoint2]) 0 = matOf stackA := by
    have : ∀ k : Fin 3, ∀ l : Fin 3, ∀ j : Fin 16,
        (coreWeights ![stackPoint0, stackPoint1, stackPoint2] k (0 + j)).limb l =
          matOf (r := 3) stackA (k, l) j := by decide +kernel
    exact Matrix.ext fun i j ↦ this i.1 i.2 j
  rw [hA]
  exact mul_eq_one_of_check _ _ (by decide +kernel)

theorem stack_core_rank :
    (maskMatrix 16 (coreWeights ![stackPoint0, stackPoint1, stackPoint2]) 0).rank = 9 :=
  rank_of_mul_eq_one _ _ stack_core_inv

/-! ## The key's witness -/

/-- Witness point 0. -/
def keyPoint0 : List E :=
  [E.ofLimbs (K.ofBits 62654) (K.ofBits 56564) (K.ofBits 62116), E.ofLimbs (K.ofBits 55643) (K.ofBits 3706) (K.ofBits 6002), E.ofLimbs (K.ofBits 5562) (K.ofBits 23662) (K.ofBits 54755), E.ofLimbs (K.ofBits 11081) (K.ofBits 48232) (K.ofBits 53016)]

/-- Witness point 1. -/
def keyPoint1 : List E :=
  [E.ofLimbs (K.ofBits 43891) (K.ofBits 55956) (K.ofBits 20194), E.ofLimbs (K.ofBits 16487) (K.ofBits 39711) (K.ofBits 13907), E.ofLimbs (K.ofBits 39767) (K.ofBits 2341) (K.ofBits 38089), E.ofLimbs (K.ofBits 44646) (K.ofBits 10379) (K.ofBits 65517)]

/-- The core matrix's entries, row `3k + l`. -/
def keyA : List (List Nat) :=
  [[856160258479964640, 856111636440646656, 856158757337224176, 856134856160858144, 856156793194258288, 856136749707930592, 856159964391146008, 856111865041935344, 856134513876050036, 856154566121393016, 856114040126756137, 856162114110401966, 856113720560887762, 856162370574656756, 856132557254830408, 856156449994855084], [1235459463388889760, 1235455054977003072, 1235397716366104760, 1235410890634850000, 1235462534260761488, 1235449356048188064, 1235401207844137424, 1235405628759649792, 1235454448249197338, 1235458835549251564, 1235410427936224684, 1235397214028482492, 1235448859535247228, 1235462069364404256, 1235404987078405478, 1235400612148519092], [1686121867682984592, 1686147616372403552, 1686168099776780232, 1686123376301281424, 1686145950790121040, 1686119198357043552, 1686126211620052832, 1686169725367502816, 1686136741017421918, 1686163596610548156, 1686152185992825887, 1686108569935214774, 1686165154689157144, 1686139508860843592, 1686105832812425877, 1686150453423214230], [490783650387359622, 490801169297541205, 490769960887083670, 490787479381215693, 490801780123149782, 490784259701662369, 490786885940575882, 490769366811542290, 490820677065462224, 490768111750882159, 490807983769016402, 490755418604643635, 490767501975877134, 490820068445224051, 490756010131823282, 490808576744206711], [1110328402095812802, 1110347048817671496, 1110312315802070872, 1110291402399255724, 1110298494126664436, 1110279796657933288, 1110313774141917548, 1110334603779485317, 1110305000861082522, 1110290735458294799, 1110324652518329262, 1110341187670397792, 1110321827923959390, 1110336180161992258, 1110301368445686012, 1110284885759596336], [1941962550539396702, 1941919153015008659, 1941962168741035494, 1941919800749475400, 1941932195154269118, 1941905218783995930, 1941933117415012388, 1941905111879486478, 1941950976135413322, 1941926201262410563, 1941951891180843082, 1941926085699658217, 1941948312951692954, 1941902716591893929, 1941947922464763482, 1941903355532854830]]

/-- A right inverse, row `j`. -/
def keyB : List (List Nat) :=
  [[14053372488774119441, 9519294553259571511, 18333461189180537984, 155029492729911817, 3315029963051808459, 6396143066180538305], [17826213276633672030, 2618687816883840984, 11713118262452299756, 3374918176100751849, 6784871347139616894, 11525792000162425704], [9541923540009264736, 2369988827352268828, 8078170881053746740, 8746759693396673133, 7972333973877764606, 1017925531601910421], [8709076617507088655, 11068556493354384173, 17234597803414727113, 12508085441571670736, 4037308776103754919, 13173899471868750850], [18301868655606880802, 9665653680586715915, 11750960260833577217, 18041922201372603366, 14753749573608682563, 1582175406145673349], [3572651708316568773, 15663756318071493548, 10901590582740762860, 11990004397852060233, 15979579433572419347, 17219004725194179169], [0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0]]

set_option maxHeartbeats 0 in
/-- `keyB` is a right inverse of the key's core matrix. -/
theorem key_core_inv : maskMatrix 16 (coreWeights ![keyPoint0, keyPoint1]) 0 * invOf (r := 2) keyB = 1 := by
  have hA : maskMatrix 16 (coreWeights ![keyPoint0, keyPoint1]) 0 = matOf keyA := by
    have : ∀ k : Fin 2, ∀ l : Fin 3, ∀ j : Fin 16,
        (coreWeights ![keyPoint0, keyPoint1] k (0 + j)).limb l = matOf (r := 2) keyA (k, l) j := by
      decide +kernel
    exact Matrix.ext fun i j ↦ this i.1 i.2 j
  rw [hA]
  exact mul_eq_one_of_check _ _ (by decide +kernel)

theorem key_core_rank : (maskMatrix 16 (coreWeights ![keyPoint0, keyPoint1]) 0).rank = 6 :=
  rank_of_mul_eq_one _ _ key_core_inv

/-! ## At every size -/

/-- **Rank 9 is reached** at every stack of `n ≥ 4` variables with its mask at word `16 a`, for any
plain claims vanishing before the mask: the OOD points `stackPoint0`, `stackPoint1` (their high
coordinates the bits of `a`) and the mask point `stackPoint2`, with `λ = 1`. -/
theorem stack_rank_witness (n a : Nat) (hn : 4 ≤ n) {J : Nat} (w : Fin J → Nat → E) {placementsEnd : Nat}
    (hw : ∀ t i, placementsEnd ≤ i → w t i = 0) (hend : placementsEnd ≤ 16 * a) :
    (maskMatrix 16 (stackWeights n (stackPoint0 ++ boolPoint (n - 4) a) (stackPoint1 ++ boolPoint (n - 4) a)
      (claimWeight 1 w stackPoint2 (16 * a))) (16 * a)).rank = 9 := by
  have e : maskMatrix 16 (stackWeights n (stackPoint0 ++ boolPoint (n - 4) a)
      (stackPoint1 ++ boolPoint (n - 4) a) (claimWeight 1 w stackPoint2 (16 * a))) (16 * a) =
      maskMatrix 16 (coreWeights ![stackPoint0, stackPoint1, stackPoint2]) 0 := by
    ext ⟨k, l⟩ j
    fin_cases k <;>
      simp [maskMatrix, stackWeights, coreWeights, oodWeight_on_mask n a hn stackPoint0 rfl,
        oodWeight_on_mask n a hn stackPoint1 rfl, claimWeight_on_mask 1 w stackPoint2 hw hend]
  rw [e, stack_core_rank]

/-- **Rank 6 is reached** at every key vector of `n ≥ 4` variables with its mask at word `16 a`. -/
theorem key_rank_witness (n a : Nat) (hn : 4 ≤ n) :
    (maskMatrix 16 (keyWeights n (keyPoint0 ++ boolPoint (n - 4) a) (keyPoint1 ++ boolPoint (n - 4) a))
      (16 * a)).rank = 6 := by
  have e : maskMatrix 16 (keyWeights n (keyPoint0 ++ boolPoint (n - 4) a) (keyPoint1 ++ boolPoint (n - 4) a))
      (16 * a) = maskMatrix 16 (coreWeights ![keyPoint0, keyPoint1]) 0 := by
    ext ⟨k, l⟩ j
    fin_cases k <;> simp [maskMatrix, keyWeights, coreWeights, oodWeight_on_mask n a hn keyPoint0 rfl,
      oodWeight_on_mask n a hn keyPoint1 rfl]
  rw [e, key_core_rank]

end ZkMode

end
