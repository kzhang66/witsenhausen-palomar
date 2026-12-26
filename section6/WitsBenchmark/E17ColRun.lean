/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.E17ColFin

@[expose] public section

/-! E.17, force columns: the kernel test of a block proves its columns. -/
open MeasureTheory ProbabilityTheory Set
noncomputable section
namespace Wits.Gaussian.V14.Inward.Reach.Joint.CutData.Sweep.Light.Col
open Parameters Reference Remote Trace Gain MatrixProof Adjacent Transfer Central Local TableBound
open PacketEstimate Saving.Near Adjacent.OneSided Geo.OuterTrial.FineGate V13.Discrete
open Real (exp)
set_option maxHeartbeats 1000000
set_option autoImplicit false
set_option exponentiation.threshold 600

/-- Scale of an error slot, with the scale of the weights. -/
def qE : ℝ := 340282366920938463463374607431768211456*(16777216*T70)
theorem qE_nn : 0 ≤ qE := by unfold qE;positivity

def tailT (e : ℕ) : ℕ := Nat.shiftLeft (Nat.mul (Nat.add (Nat.shiftRight (Nat.mul e 18) 128) 7702) T70) 112
theorem tail_ok {e : ℕ} {t : ℝ}
    (he : |(e:ℝ)-340282366920938463463374607431768211456*exp t| ≤ 268435456) : qE*tailMass t ≤ tailT e := by
  obtain ⟨h₁,_⟩ := abs_le.mp he
  have h : ((e*18:ℕ):ℝ)/340282366920938463463374607431768211456 ≤ (((e*18) >>> 128:ℕ):ℝ)+1 := by
    rw [div_le_iff₀ (by norm_num),Nat.shiftRight_eq_div_pow]
    have := (Nat.lt_div_mul_add (a:=e*18) (b:=2^128) (by positivity)).le
    have h : ((e*18:ℕ):ℝ) ≤ ((e*18/2^128*2^128+2^128:ℕ):ℝ) := by exact_mod_cast this
    push_cast at h ⊢
    norm_num at h ⊢
    linarith only [h]
  have ht : (tailT e:ℝ) = ((((e*18) >>> 128:ℕ):ℝ)+7702)*T70*5192296858534827628530496329220096 := by
    unfold tailT
    rw [show ∀ a b : ℕ, Nat.shiftLeft a b = a*2^b from fun a b => Nat.shiftLeft_eq a b]
    simp only [Nat.mul_eq,Nat.add_eq]
    change ((((e*18) >>> 128+7702)*T70*2^112:ℕ):ℝ) = _
    push_cast
    norm_num
  rw [ht]
  have hT : (0:ℝ) ≤ T70 := Nat.cast_nonneg _
  have h₂ : 1099511627776*tailMass t ≤ (((e*18) >>> 128:ℕ):ℝ)+7702 := by
    rw [div_le_iff₀ (by norm_num)] at h
    push_cast at h
    unfold tailMass
    have := Real.exp_pos t
    linarith only [h,h₁,this]
  have := mul_le_mul_of_nonneg_right h₂ (mul_nonneg hT (by norm_num : (0:ℝ) ≤ 5192296858534827628530496329220096))
  refine le_trans (le_of_eq ?_) (this.trans (le_of_eq ?_))
  · unfold qE;ring
  ring

theorem err_ok {D : ℕ} {A : ℕ → ℝ} (h : Digits D A) {i : ℕ} (hi : i < 14) (hs : scl i = 16777216*T70) {τ : ℝ} {T : ℕ}
    (hT : qE*τ ≤ T) : qE*(A i+τ) ≤ ((Nat.add (Nat.sub (digF D i) (digF D 5)) (Nat.add EPS T):ℕ):ℝ) := by
  have h₁ := (abs_le.mp (h.near i hi)).1
  rw [hs] at h₁
  have h₂ : (digF D i:ℝ) ≤ ((digF D i-digF D 5:ℕ):ℝ)+(digF D 5:ℝ) := by
    exact_mod_cast (by omega : digF D i ≤ (digF D i-digF D 5)+digF D 5)
  change _ ≤ (((digF D i-digF D 5)+(EPS+T):ℕ):ℝ)
  push_cast
  unfold qE at hT ⊢
  linarith only [h₁,h₂,hT]

theorem scl_err : scl 10 = 16777216*T70 ∧ scl 11 = 16777216*T70 ∧ scl 12 = 16777216*T70 ∧ scl 13 = 16777216*T70 := by
  refine ⟨?_,?_,?_,?_⟩ <;> rw [T70_real] <;> simp only [scl] <;> norm_num

theorem dist_ok {D : ℕ} {A : ℕ → ℝ} (h : Digits D A) {i : ℕ} (hi : i < 14) :
    |((zd (digF D i) (digF D 5):ℤ):ℝ)-340282366920938463463374607431768211456*scl i*A i| ≤ EPS := by
  rw [zd_sub]
  have := h.near i hi
  push_cast
  rwa [mul_assoc]

/-- All bounds of one node. -/
theorem finF_ok {l u V D T : ℕ} {A : ℕ → ℝ} (hD : Digits D A) {F τ : ℝ}
    (h : finF T (2097152000*l) (2097152000*u) V D = true) (hT : qE*τ ≤ T) (hF : 0 < F)
    (hl : (l:ℝ)/1152921504606846976 ≤ F) (hu : F ≤ (u:ℝ)/1152921504606846976) :
    (rd (claim V 0) ≤ F*(A 1-(A 10+τ)) ∧ F*(A 1+(A 10+τ)) ≤ rd (claim V 1)) ∧
    F*(A 13+τ) ≤ rd (claim V 6) ∧
    (∀ {a b c : ℝ}, Mom a b c → rd (claim V 2) ≤ F*(a*0+mix a b c (fun i => A (if i = 3 then 0 else i+2))-(A 11+τ)) ∧
      F*(a*0+mix a b c (fun i => A (if i = 3 then 0 else i+2))+(A 11+τ)) ≤ rd (claim V 3)) ∧
    (∀ {a b c : ℝ}, Mom a b c → rd (claim V 4) ≤ F*(mix a b c (fun i => A (i+6))-(A 12+τ)) ∧
      F*(mix a b c (fun i => A (i+6))+(A 12+τ)) ≤ rd (claim V 5)) := by
  unfold finF at h
  simp only [seqN_eq,seqZ_eq] at h
  obtain ⟨t₀,h⟩ := cond_true h
  obtain ⟨t₁,h⟩ := cond_true h
  obtain ⟨t₆,h⟩ := cond_true h
  obtain ⟨tL,tR⟩ := cond_true h
  obtain ⟨s₁₀,s₁₁,s₁₂,s₁₃⟩ := scl_err
  have e₁₀ := err_ok hD (i:=10) (by norm_num) s₁₀ hT
  have e₁₁ := err_ok hD (i:=11) (by norm_num) s₁₁ hT
  have e₁₂ := err_ok hD (i:=12) (by norm_num) s₁₂ hT
  have e₁₃ := err_ok hD (i:=13) (by norm_num) s₁₃ hT
  have x₁ := dist_ok hD (i:=1) (by norm_num)
  obtain ⟨a₁,b₁⟩ := abs_le.mp x₁
  have s₁ : scl 1 = 50000000*T70 := by rw [T70_real];simp only [scl];norm_num
  rw [s₁] at a₁ b₁
  have vP : (dP:ℝ) = 50000000*qE*1152921504606846976 := by unfold qE;rw [T70_real];unfold dP;norm_num
  have vK : (dK:ℝ) = qE*1152921504606846976 := by unfold qE;rw [T70_real];unfold dK;norm_num
  have pP : 0 < dP := by unfold dP;norm_num
  have pK : 0 < dK := by unfold dK;norm_num
  have pA : 0 < dA := by unfold dA;norm_num
  have pB : 0 < dB := by unfold dB;norm_num
  set E₁₀ := Nat.add (Nat.sub (digF D 10) (digF D 5)) (Nat.add EPS T) with hE₁₀
  have cE : ((Nat.mul 50000000 E₁₀:ℕ):ℝ) = 50000000*(E₁₀:ℝ) := by rw [Nat.mul_eq];push_cast;ring
  refine ⟨⟨?_,?_⟩,?_,?_,?_⟩
  · refine under_ok t₀ pP hl hu ?_ hF
    simp only [zsub_eq,zm_eq,Int.ofNat_eq_coe]
    rw [Int.cast_sub,Int.cast_natCast,cE,vP]
    push_cast
    unfold qE at e₁₀ ⊢
    linarith only [a₁,b₁,e₁₀]
  · refine above_ok t₁ pP hl hu ?_ hF
    simp only [za_eq,zm_eq,Int.ofNat_eq_coe]
    rw [Int.cast_add,Int.cast_natCast,cE,vP]
    push_cast
    unfold qE at e₁₀ ⊢
    linarith only [a₁,b₁,e₁₀]
  · refine above_ok t₆ pK hl hu ?_ hF
    rw [Int.ofNat_eq_coe,Int.cast_natCast,vK]
    linarith only [mul_le_mul_of_nonneg_right e₁₃ (by norm_num : (0:ℝ) ≤ 1152921504606846976)]
  · intro a b c hm
    rw [mul_zero,zero_add]
    have sL : (0:ℝ) ≤ 340282366920938463463374607431768211456*34359738368000000000000000000 := by norm_num
    refine sideOK_ok tL pA (s:=340282366920938463463374607431768211456*34359738368000000000000000000) (q:=qE)
      (e:=A 11+τ) sL (L:=fun i => A (if i = 3 then 0 else i+2)) hF hl hu ?_ ?_ ?_ ?_ e₁₁ ?_ ?_ hm
    · exact dist_ok hD (i:=2) (by norm_num)
    · exact dist_ok hD (i:=3) (by norm_num)
    · exact dist_ok hD (i:=4) (by norm_num)
    · exact dist_ok hD (i:=0) (by norm_num)
    · rw [T70_real];unfold dA;norm_num
    unfold qE
    push_cast
    ring
  intro a b c hm
  have sR : (0:ℝ) ≤ 340282366920938463463374607431768211456*1677721600000000000000000000000 := by norm_num
  refine sideOK_ok tR pB (s:=340282366920938463463374607431768211456*1677721600000000000000000000000) (q:=qE)
    (e:=A 12+τ) sR (L:=fun i => A (i+6)) hF hl hu ?_ ?_ ?_ ?_ e₁₂ ?_ ?_ hm
  · exact dist_ok hD (i:=6) (by norm_num)
  · exact dist_ok hD (i:=7) (by norm_num)
  · exact dist_ok hD (i:=8) (by norm_num)
  · exact dist_ok hD (i:=9) (by norm_num)
  · rw [T70_real];unfold dB;norm_num
  unfold qE
  push_cast
  ring

/-- The claims of node `i` in a block literal. -/
def colV (V i : ℕ) : ℕ := Nat.land (Nat.shiftRight V (Nat.mul 336 i)) M336
def colOf (V i : ℕ) : IC :=
  ⟨claim (colV V i) 0,claim (colV V i) 1,claim (colV V i) 2,claim (colV V i) 3,claim (colV V i) 4,claim (colV V i) 5,
    claim (colV V i) 6⟩
/-- The gaps `|1000 g-G| ≤ R`. -/
def gapOf (R G : ℕ) : IS := ⟨((G:ℤ)-R)*2097152,((G:ℤ)+R)*2097152⟩

theorem nodesF_ok {l : Cells} {n₀ V : ℕ} : ∀ {k : ℕ}, nodesF l n₀ V k = true → ∀ i < k,
    finF (tailT (nodX (n₀+i))) (2097152000*nodL (n₀+i)) (2097152000*nodH (n₀+i)) (colV V i) (tot (nodX (n₀+i)) l) = true
  | 0,_,i,hi => absurd hi (Nat.not_lt_zero _)
  | k+1,h,i,hi => by
    have h' : cond (seqN (nodE (Nat.add n₀ k)) fun N => seqN (Nat.land N M160) fun e =>
      seqN (Nat.mul 2097152000 (Nat.land (Nat.shiftRight N 160) M64)) fun u₁ =>
      seqN (Nat.mul 2097152000 (Nat.land (Nat.shiftRight N 224) M64)) fun u₂ =>
      seqN (Nat.shiftLeft (Nat.mul (Nat.add (Nat.shiftRight (Nat.mul e 18) 128) 7702) T70) 112) fun T =>
      seqN (Nat.land (Nat.shiftRight V (Nat.mul 336 k)) M336) fun v =>
      foldF e l 0 (finF T u₁ u₂ v)) (nodesF l n₀ V k) false = true := h
    obtain ⟨h₁,h₂⟩ := cond_true h'
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with h₃|rfl
    · exact nodesF_ok h₂ i h₃
    simp only [seqN_eq,foldF_eq,zero_add] at h₁
    exact h₁

theorem exp_node {n : ℕ} (hn : n < 180) : exp (tn n) ≤ 9000000 := by
  have h := Real.exp_one_lt_d9.le
  have h' := pow_le_pow_left₀ (Real.exp_pos 1).le h 16
  rw [←Real.exp_nat_mul] at h'
  have hn' : (n:ℝ) ≤ 179 := by exact_mod_cast (by omega : n ≤ 179)
  refine (Real.exp_le_exp.mpr (?_ : tn n ≤ ((16:ℕ):ℝ)*1)).trans (h'.trans (by norm_num))
  unfold tn
  norm_num
  linarith only [hn']

theorem box_in {x c e F l h : ℝ} (b : |x-F*c| ≤ F*e) (h₁ : l ≤ F*(c-e)) (h₂ : F*(c+e) ≤ h) : x ∈ Icc l h := by
  obtain ⟨u,v⟩ := abs_le.mp b
  exact ⟨by linarith only [h₁,u],by linarith only [h₂,v]⟩

theorem pieceF_ok {R G : ℕ} {lo : ℤ} {m n₀ V k : ℕ} (h : pieceF R G lo m n₀ V k = true) :
    ∀ i < k, ColOK (gapOf R G) (n₀+i) (colOf V i) := by
  unfold pieceF at h
  obtain ⟨hr,h⟩ := cond_true h
  obtain ⟨r₁,r₂,r₃,r₄,r₅,r₆,r₇,r₈,r₉⟩ := of_decide_eq_true hr
  obtain ⟨hs,h⟩ := rowF_ok m lo .nil _ h
  have hZ : ∀ i < m, (lo+(i:ℕ)).natAbs ≤ 800 ∧ (ordS (Int.ofNat G) (lo+(i:ℕ))).natAbs ≤ 16000 := by
    intro i hi
    unfold ordS
    rw [Int.ofNat_eq_coe]
    constructor <;> omega
  have hq : ∀ i < m, gau (ordS (Int.ofNat G) (lo+(i:ℕ))).natAbs ≤ 2^129 := by
    intro i hi
    have a := (gau_bounds (hZ i hi).2).2
    have b := E_le_one (((ordS (Int.ofNat G) (lo+(i:ℕ))).natAbs:ℝ)/1000)
    have : (gau (ordS (Int.ofNat G) (lo+(i:ℕ))).natAbs:ℝ) ≤ ((2^129:ℕ):ℝ) := by
      rw [show ((2^129:ℕ):ℝ) = 680564733841876926926749214863536422912 by norm_num]
      linarith only [a,b]
    exact_mod_cast this
  intro i hi ρ ξ _ _ hρ hξ g hg
  have hn : n₀+i < 180 := by omega
  have fin := nodesF_ok h i hi
  have he := nodX_ok hn
  have ht := exp_node hn
  set t := tn (n₀+i)
  set e := nodX (n₀+i)
  have hD : Digits (tot e (cellsOf R (Int.ofNat G) m lo .nil)) (asum R (Int.ofNat G) lo m t) := by
    refine ⟨fun j hj => ?_⟩
    rw [digits r₂ hs hq hj,digits r₂ hs hq (by norm_num : 5 < 14),EPS_real]
    exact digit_real r₂ ht he hs hZ hj
  obtain ⟨f₁,f₂⟩ := nodF_ok hn
  have hF := front_pos t
  obtain ⟨⟨c₀,c₁⟩,c₆,cL,cR⟩ := finF_ok hD fin (tail_ok he) hF f₁ f₂
  have hB : Block ((R:ℝ)/1000) (((Int.ofNat G:ℤ):ℝ)/1000) (span lo m) (siteZ R (Int.ofNat G)) := by
    constructor
    · intro n hn
      obtain ⟨m₁,m₂⟩ := mem_span.mp hn
      rw [ordS_real]
      refine site_fits (by unfold ordS;ring) ?_ ?_ ?_
      · unfold dXz ordS
        rw [Int.ofNat_eq_coe]
        have : (2*((G:ℤ)-20*n).natAbs+R) ≤ 40000 := by omega
        exact (Nat.mul_le_mul r₁ this).trans (by norm_num)
      · exact cap_ok (by omega)
      have hi : (ordS (Int.ofNat G) n).natAbs+R ≤ 11900 := by unfold ordS;rw [Int.ofNat_eq_coe];omega
      have hc := cap_ok (i:=((ordS (Int.ofNat G) n).natAbs+R)/20+1) (by omega)
      intro x hx
      refine hc x (hx.trans ?_)
      rw [div_le_div_iff₀ (by norm_num) (by norm_num)]
      exact_mod_cast (by omega : ((ordS (Int.ofNat G) n).natAbs+R)*50 ≤ (((ordS (Int.ofNat G) n).natAbs+R)/20+1)*1000)
    · intro n hn
      obtain ⟨m₁,m₂⟩ := mem_span.mp hn
      refine ⟨Finset.mem_Icc.mpr ⟨by omega,by omega⟩,?_⟩
      have hi : (ordS (Int.ofNat G) n).natAbs+R ≤ 14000 := by unfold ordS;rw [Int.ofNat_eq_coe];omega
      have hi' : ((ordS (Int.ofNat G) n).natAbs:ℝ)+(R:ℝ) ≤ 14000 := by exact_mod_cast hi
      rw [ordS_real,abs_div,←abs_cast,abs_of_pos (by norm_num : (0:ℝ) < 1000)]
      linarith only [hi']
    intro n hn
    rw [mem_span,not_and_or,not_le,not_lt] at hn
    have : 575 ≤ n.natAbs ∨ 10980+R ≤ (ordS (Int.ofNat G) n).natAbs := by
      unfold ordS;rw [Int.ofNat_eq_coe];omega
    refine this.imp (fun h => ?_) (fun h => ?_)
    · have h' : (575:ℝ) ≤ (n.natAbs:ℝ) := by exact_mod_cast h
      rw [abs_div,←abs_cast,abs_of_pos (by norm_num : (0:ℝ) < 50)]
      linarith only [h']
    have h' : (10980:ℝ)+R ≤ ((ordS (Int.ofNat G) n).natAbs:ℝ) := by exact_mod_cast h
    rw [ordS_real,abs_div,←abs_cast,abs_of_pos (by norm_num : (0:ℝ) < 1000)]
    linarith only [h']
  have hg' : |g-((Int.ofNat G:ℤ):ℝ)/1000| ≤ (R:ℝ)/1000 := by
    obtain ⟨g₁,g₂⟩ := hg
    change rd (((G:ℤ)-R)*2097152) ≤ g at g₁
    change g ≤ rd (((G:ℤ)+R)*2097152) at g₂
    unfold rd at g₁ g₂
    rw [Int.ofNat_eq_coe]
    push_cast at g₁ g₂ ⊢
    exact abs_le.mpr ⟨by linarith only [g₁],by linarith only [g₂]⟩
  obtain ⟨b₁,b₂,b₃,b₄⟩ := hB.sums hρ hξ hg' t
  have s₁ : ∑ n ∈ span lo m, (one (((Int.ofNat G:ℤ):ℝ)/1000) t n+nul (((Int.ofNat G:ℤ):ℝ)/1000) t n)*(siteZ R (Int.ofNat G) n).P =
      asum R (Int.ofNat G) lo m t 1 := by
    unfold asum
    exact Finset.sum_congr rfl fun n _ => by rw [add_mul];rfl
  rw [s₁] at b₁
  change |_-front t*_| ≤ front t*(asum R (Int.ofNat G) lo m t 10+tailMass t) at b₁
  change |_-front t*_| ≤ front t*(asum R (Int.ofNat G) lo m t 11+tailMass t) at b₂
  change |_-front t*_| ≤ front t*(asum R (Int.ofNat G) lo m t 12+tailMass t) at b₃
  change _ ≤ front t*(asum R (Int.ofNat G) lo m t 13+tailMass t) at b₄
  obtain ⟨l₁,l₂⟩ := cL (moments hρ)
  obtain ⟨q₁,q₂⟩ := cR (moments hξ)
  rw [mul_zero,zero_add] at l₁ l₂
  exact ⟨box_in b₁ c₀ c₁,box_in b₂ l₁ l₂,box_in b₃ q₁ q₂,b₄.trans c₆⟩
end Wits.Gaussian.V14.Inward.Reach.Joint.CutData.Sweep.Light.Col
