/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.V14CP98Proof012Part03

@[expose] public section

/- V14FitPathAnchor -/
section

namespace Wits.Gaussian.V14.FitPath.Anchor
open Local Local.Numbers Local.Table
set_option maxHeartbeats 120000
set_option Elab.async false
variable {s j i p n m k u v : ℕ}

theorem horner_eq (x : ℕ) : horner x = expUpper x (1250*512*512) := by
  rw [horner,Diagonal.equal_power,Diagonal.equal_horner];rfl

theorem node_eq (s i : ℕ) : node s i = Table.node s 512 i := by
  rw [node,horner_eq];rfl

end Wits.Gaussian.V14.FitPath.Anchor
end

/- V14FitPathAnchorBound -/
section

namespace Wits.Gaussian.V14.FitPath.Anchor
open Local Local.Numbers Local.Table
set_option maxHeartbeats 120000
set_option Elab.async false
variable {s j i p n m k u v : ℕ}

theorem upper_factor (hs : 0 < s) (i : ℕ) : factorM s 512 i ≤ unit := by
  refine (min_le_left _ _).trans ?_
  apply Nat.le_of_mul_le_mul_right _ (pow_pos hs 3)
  exact (Nat.div_mul_le_self _ _).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.sub_le _ _) _))

theorem upper_mixed (hs : 0 < s) (hj : j ≤ 128) : mixedValue s j < radix := by
  have hb (i : ℕ) : cellPay true s 64 j 512 i (factorM s 512 i) ≤ unit*unit*(128*128) :=
    (Nat.div_le_self _ _).trans (Nat.mul_le_mul (Nat.mul_le_mul_left _ (upper_factor hs i))
      (Nat.mul_le_mul hj hj))
  unfold mixedValue value
  refine lt_of_le_of_lt (Finset.sum_le_sum (s:=Finset.range 512) (fun i _ => hb i)) ?_
  rw [Finset.sum_const,Finset.card_range,smul_eq_mul]
  decide


end Wits.Gaussian.V14.FitPath.Anchor
end

/- V14FitPathAnchorNodes -/
section

namespace Wits.Gaussian.V14.FitPath.Anchor
open Local Local.Numbers Local.Table
set_option maxHeartbeats 120000
set_option Elab.async false
variable {s j i p n m k u v : ℕ}

theorem left_eq (s i : ℕ) : left s i = Table.charged s 512 i := by
  simp only [left,Table.charged,valueAt,node_eq,Bare.up,Numbers.up]
  rfl

theorem right_eq (s i : ℕ) : right s i = Table.unweighted s 512 (512-1-i) := by
  simp only [right,Table.unweighted,valueAt,node_eq,Bare.up,Numbers.up]

theorem factor_eq (s i : ℕ) : factor s i = factorM s 512 i := by
  simp only [factor,factorM,exponentN,exponentD,Table.top,horner_eq,Bare.unit,unit]

theorem cell_eq (s i j : ℕ) : cell (left s i) (right s i) (factor s i) j =
    cellPay true s 64 j 512 i (factorM s 512 i) := by
  simp only [left_eq,right_eq,factor_eq,cellPay,denB,if_true,cell,Table.cell,Bare.unit,unit]

end Wits.Gaussian.V14.FitPath.Anchor
end

/- V14FitPathAnchorBlock -/
section

namespace Wits.Gaussian.V14.FitPath.Anchor
open Local Local.Numbers Local.Table
set_option maxHeartbeats 120000
set_option Elab.async false
variable {s j i p n m k u v : ℕ}

def total (s j m : ℕ) := ∑ i ∈ Finset.range 512, layer s j m i

theorem lower (s j m : ℕ) : total s j (m+1) = total s j m*radix+mixedValue s (j+m) := by
  simp only [total,layer,word,cell_eq,Finset.sum_add_distrib,←Finset.sum_mul,mixedValue,value]

theorem folded (s j m : ℕ) : block s j m 0 512 = total s j m := by
  have h (d : ℕ) : block s j m 0 d = ∑ i ∈ Finset.range d, layer s j m i := by
    induction d with
    | zero => simp [block]
    | succ d ih => rw [block,ih,Nat.zero_add,Finset.sum_range_succ]
  exact h 512

theorem merge (h : block s j m 0 n = u) (g : block s j m n k = v) :
    block s j m 0 (n+k) = u+v := by
  have ht : block s j m 0 (n+k) = block s j m 0 n + block s j m n k := by
    clear h g
    induction k with
    | zero => rw [Nat.add_zero,block.eq_1,Nat.add_zero]
    | succ k ih => rw [←Nat.add_assoc,block.eq_2,ih,block.eq_2,Nat.zero_add,add_assoc]
  exact ht.trans (congrArg₂ (·+·) h g)


end Wits.Gaussian.V14.FitPath.Anchor
end

/- V14FitPathAnchorRead -/
section

namespace Wits.Gaussian.V14.FitPath.Anchor
open Local Local.Numbers Local.Table
set_option maxHeartbeats 120000
set_option Elab.async false
variable {s j i p n m k u v : ℕ}

def get (w i : ℕ) := w / radix^i % radix

theorem low (u : ℕ) (hv : v < radix) : get (u*radix+v) 0 = v := by
  rw [get,pow_zero,Nat.div_one,add_comm,Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt hv]

theorem high (u d : ℕ) (hv : v < radix) : get (u*radix+v) (d+1) = get u d := by
  rw [get,pow_succ',←Nat.div_div_eq_div_mul,add_comm,
    Nat.add_mul_div_right _ _ (show 0 < radix by decide),Nat.div_eq_of_lt hv,zero_add,get]

theorem read (hs : 0 < s) (hm : j+m ≤ 129) (hk : j ≤ k) (hK : k < j+m) :
    get (total s j m) (j+m-1-k) = mixedValue s k := by
  induction m with
  | zero => omega
  | succ m ih =>
    have hh := upper_mixed hs (show j+m ≤ 128 by omega)
    rw [lower]
    rcases eq_or_lt_of_le (show k ≤ j+m by omega) with he|he
    · rw [he,show j+(m+1)-1-(j+m)=0 by omega,low _ hh]
    rw [show j+(m+1)-1-k=(j+m-1-k)+1 by omega,high _ _ hh]
    exact ih (by omega) he

end Wits.Gaussian.V14.FitPath.Anchor
end

/- V14FitPathAnchorQuote -/
section

namespace Wits.Gaussian.V14.FitPath.Anchor
open Local Local.Numbers Local.Table
set_option maxHeartbeats 310000
set_option Elab.async false
variable {s j m row z : ℕ}

def Supported (s row : ℕ) :=
  ∀ t : Fin 19, cost row t.val ≤ mixedEntry s (16+t.val)

theorem quote (he : block s j m 0 512 = z) (ha : audit s j m z row) : Supported s row := by
  obtain ⟨hs,hj,hm,hh⟩ := ha
  intro t
  have h := hh t
  dsimp only at h
  obtain ⟨hl,hu,hb⟩ := h
  have hp := read hs hm hl hu
  rw [folded] at he
  rw [he] at hp
  unfold get at hp
  rw [hp] at hb
  have hpick : pick row t.val ∈ Finset.Icc 1 128 := Finset.mem_Icc.mpr ⟨by omega,by omega⟩
  refine hb.trans ?_
  exact Finset.le_sup' (mixedRow s (16+t.val)) hpick

end Wits.Gaussian.V14.FitPath.Anchor
end

/- V14FitPathAnchor102 -/
section

namespace Wits.Gaussian.V14.FitPath.Anchor
set_option maxHeartbeats 6000000
set_option maxRecDepth 3400
set_option Elab.async false

private theorem c98_2206_whole102 : block 102 27 14 0 512 = 0x27358e0936fef879e37b5000000000000000000000000000285ce408530e940a79a07000000000000000000000000000297bcaf319bd415bbcab10000000000000000000000000002a929873a6c4a788c50410000000000000000000000000002ba1a21c9fa993bf0f66d0000000000000000000000000002ca93c8d1519e7471a62f0000000000000000000000000002da9bac601380802aa2680000000000000000000000000002ea36da9007c224fbc0e50000000000000000000000000002f96a3990f264d51b92750000000000000000000000000003083a8372385b6ea6ca24000000000000000000000000000316ac4356d39ad3322133000000000000000000000000000324c3d3cd400e43fe51f3000000000000000000000000000332855e1077b2ef8d5a9800000000000000000000000000033ff4da00ec06f079e225 :=
  merge (merge (merge (amount102_0) amount102_1) amount102_2) amount102_3

theorem rate102 : Supported 102 0x1b902cd81c92f6a01c95e24e1d98d8f41d9bfafe1e9f2a141ea284631fa5f77e1fa98bf920ad4ea721b12e6d21b53cfa22b9816523bdf41024c29c7f25c7822726ccac6b27d2229928d7ebee := quote c98_2206_whole102 (by unfold audit;decide +kernel)

private theorem c98_2206_whole103 : block 103 27 14 0 512 = 0x259cd8e3e26185b84854600000000000000000000000000026bca6d8761f7b1bc5c5a00000000000000000000000000027d46910adb665981650b00000000000000000000000000028e46a8bd7b405ea5bb0300000000000000000000000000029ecf71a2e11f33c42b300000000000000000000000000002aee5a7a07a16d033f4df0000000000000000000000000002be8dfa35d82e66db4e0f0000000000000000000000000002cdcd03a618e786ef51fd0000000000000000000000000002dca7422cf26a34202f480000000000000000000000000002eb2112e7971274c34b1b0000000000000000000000000002f93eae25eca628ffa1f70000000000000000000000000003070424e391f2b831cd0d000000000000000000000000000314755f31e39693a8168f000000000000000000000000000321961b64b1310562bd6a :=
  merge (merge (merge (amount103_0) amount103_1) amount103_2) amount103_3

theorem rate103 : Supported 103 0x1b8d40171c9010131c92fbc21d95f9841d991b8e1e9c52771e9facc51fa3283a1fa6bcb520aa881c21ae70d721b27f6422b6cce123bb489f24bffa0d25c4e88d26ca1b7027cf99f728d56b55 := quote c98_2206_whole103 (by unfold audit;decide +kernel)

private theorem c98_2206_whole104 : block 104 27 14 0 512 = 0x2403f65c1a3a9cd63eb02000000000000000000000000000251b6569d344041305da5000000000000000000000000000262b2cfed9a16903be9f400000000000000000000000000027338ea8e4a12d11744060000000000000000000000000002834cd7ca1e1bf8cfb5ec000000000000000000000000000292f2d3135e275ea6d4db0000000000000000000000000002a22f166b2eab3d782ae50000000000000000000000000002b105d1141db86f7618f20000000000000000000000000002bf7b2037103fadc8bcb80000000000000000000000000002cd93092ca98f4ad7fde20000000000000000000000000002db5175274bb6266bb0070000000000000000000000000002e8ba2e02ed9a78e0b9070000000000000000000000000002f5d0dc0835f26abb3afb000000000000000000000000000302990477953d9bcaf4ad :=
  merge (merge (merge (amount104_0) amount104_1) amount104_2) amount104_3

theorem rate104 : Supported 104 0x1b89ded31c8cadda1c8f99881d9297611d95b96b1e98f1471e9c4b961f9fc8b01fa35d2b20a72ac321ab161a22af269b22b3750d23b7f3e724bca88e25c19a4f26c6d06c27cc521728d22676 := quote c98_2206_whole104 (by unfold audit;decide +kernel)

private theorem c98_2206_whole105 : block 105 27 14 0 512 = 0x227fb2e95678ac24962d5000000000000000000000000000238f73a2f050f0828091e0000000000000000000000000002497efb9bc71aaf6f9c5a00000000000000000000000000025995f5988f1ee51c77b70000000000000000000000000002693fce27a91456a87c990000000000000000000000000002788040467ae7a2e0bde50000000000000000000000000002875b101b499388d30c54000000000000000000000000000295d40146221099446e200000000000000000000000000002a3eecf087fa3720708610000000000000000000000000002b1af25ff952c4b14b7150000000000000000000000000002bf189f34ff96413980fb0000000000000000000000000002cc2ebc50ff54982739ce0000000000000000000000000002d8f4e4c0155991ec82440000000000000000000000000002e56e63a3fe162b41b2a4 :=
  merge (merge (merge (amount105_0) amount105_1) amount105_2) amount105_3

theorem rate105 : Supported 105 0x1b868f521c895fdc1c8c4b8a1d8f4c061d926e111e95a97f1e9903cd1f9c853b20a01baa20a3ec3a21a7dcf222abf32722b0419a23b4c66124b9811325be78ea26c3b51227c93cb128cf16dc := quote c98_2206_whole105 (by unfold audit;decide +kernel)

private theorem c98_2206_whole106 : block 106 27 14 0 512 = 0x20fe1c66b03f876c3d60a0000000000000000000000000002205fe1c534ce2e2da73e00000000000000000000000000023070744cdded166dd539000000000000000000000000000240166eb0680c5654053c00000000000000000000000000024f54ecee58e5f3403ed000000000000000000000000000025e2f28814a92ffb786d800000000000000000000000000026ca86cc1d4d0e623cb6b00000000000000000000000000027ac40d3803a50647660f000000000000000000000000000288855d9c2ebf208a259f000000000000000000000000000295efab4d3afd7a51ece60000000000000000000000000002a30638085a256864b69d0000000000000000000000000002afcc35b41e21ed101d270000000000000000000000000002bc44c31618a4485cae030000000000000000000000000002c872e94f39b82229a965 :=
  merge (merge (merge (amount106_0) amount106_1) amount106_2) amount106_3

theorem rate106 : Supported 106 0x1b82de751c85ad451c8898f31d8b99341d8ebb3e1e91f7bc1e95520a1f98d5a3209c6f2d20a03fbd21a4345622a84f1022ac9d8323b1275024b5e76d25bae4f926c0270a27c5b4ae28cb94ec := quote c98_2206_whole106 (by unfold audit;decide +kernel)

private theorem c98_2206_whole107 : block 107 27 14 0 512 = 0x1f8ae9051066d9fc028a6000000000000000000000000000208b28bec0712d344c7320000000000000000000000000002184f9ee1069b16b28540000000000000000000000000000227882e08842b47e42d910000000000000000000000000002365ed0a67dc094930fe2000000000000000000000000000244d64326809da9a636ed000000000000000000000000000252f15bcac3b3c5f8f779000000000000000000000000000260b30115cea2d3c7569200000000000000000000000000026e1e21ba58227b15945e00000000000000000000000000027b35ade15833fd2ea052000000000000000000000000000287fc919aa2934c2c173800000000000000000000000000029475b050a08931b3107e0000000000000000000000000002a0a3e11bd9568232c1ae0000000000000000000000000002ac89ebd6d6f06ddb3358 :=
  merge (merge (merge (amount107_0) amount107_1) amount107_2) amount107_3

theorem rate107 : Supported 107 0x1b7f1c5b1c81e9071c84d4b61d87d4681d8af6721e8e33c01e918e0f1f9513a72098b032209c80c221a0793522a4987c22a8e6ee23ad75d924b23b8725b73ef926bc872f27c21b2028c801c0 := quote c98_2206_whole107 (by unfold audit;decide +kernel)

private theorem c98_2206_whole108 : block 108 27 14 0 512 = 0x1e093506c02789ef277520000000000000000000000000001efff221f866ffeedd4bd0000000000000000000000000001ff0ab3a51808a3c9934500000000000000000000000000020db802136a00b24f687a00000000000000000000000000021c093f463316435db44700000000000000000000000000022a00c57592c4afd62dce000000000000000000000000000237a10c8701e7e1aa4927000000000000000000000000000244eca0e8a4d0c7428c53000000000000000000000000000251e61bcafa9f9436cff000000000000000000000000000025e901c90364dfa00d10400000000000000000000000000026aed434bef1c2f775718000000000000000000000000000277002c31322ca914e0ee000000000000000000000000000282cb6bd0446e5fd0990500000000000000000000000000028e518c08853496c1aeaf :=
  merge (merge (merge (amount108_0) amount108_1) amount108_2) amount108_3

theorem rate108 : Supported 108 0x1b7a7c691c7d37491c8022f71d8312971d8634a21e8963721e8cbdc11f90364a1f93cac5209797a0219b8577229f9b2b22a3e99e23a86fe224ad2dbb25b22a0f26b76bc827bcf9c928c2daf1 := quote c98_2206_whole108 (by unfold audit;decide +kernel)

private theorem c98_2206_whole109 : block 109 27 14 0 512 = 0x1caf71134705274f0a1250000000000000000000000000001d9eeef01d934fa36e2280000000000000000000000000001e88d32167e64cc9214700000000000000000000000000001f6d35ab9c7b532d61a0c000000000000000000000000000204c32224c056786ca4a60000000000000000000000000002125e6ef1e53142aae5aa00000000000000000000000000021fa74b05f06273515bfb00000000000000000000000000022c9fdacd6559823f5a6a0000000000000000000000000002394a55ac8d07bf386152000000000000000000000000000245a8ff81ac0fa8b0e464000000000000000000000000000251be231b768222f0094a00000000000000000000000000025d8c0d880e1f8b202810000000000000000000000000000269150a232370ad9fdf460000000000000000000000000002745b5f4c13b4cb6faacb :=
  merge (merge (merge (amount109_0) amount109_1) amount109_2) amount109_3

theorem rate109 : Supported 109 0x1b7687471b793e821c7c29f91d7f179d1d8239a71e8568271e88c2751f8c3c271f8fd0a220939ff321979161229baba5229ffa1823a485c024a949ad25ae4caa26b3958227b92afe28bf13e6 := quote c98_2206_whole109 (by unfold audit;decide +kernel)


end Wits.Gaussian.V14.FitPath.Anchor
end
