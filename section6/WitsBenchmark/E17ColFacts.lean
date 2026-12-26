/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.E17ColInt

@[expose] public section

/-! E.17, force columns: the integers of one ordinate satisfy `Facts`. -/
open MeasureTheory ProbabilityTheory Set
noncomputable section
namespace Wits.Gaussian.V14.Inward.Reach.Joint.CutData.Sweep.Light.Col
open Parameters Reference Remote Trace Gain MatrixProof Adjacent Transfer Central Local TableBound
open PacketEstimate Saving.Near Adjacent.OneSided Geo.OuterTrial.FineGate V13.Discrete
open Real (exp)
set_option maxHeartbeats 1000000
set_option autoImplicit false

/-- `a 0, a 1, a 2` bound the remainders and `a 3` the crest for `|x| ≤ u`, in units `2^-24`. -/
def Cap (u : ℝ) (a : ℕ → ℕ) : Prop :=
  ∀ x, |x| ≤ u → (∀ k < 3, Rem k x ((a k:ℝ)/16777216)) ∧ crest x ≤ (a 3:ℝ)/16777216

/-- Quotient rounded up. -/
def cdN (n d : ℕ) : ℕ := n/d+1
theorem cdN_ok (n : ℕ) {d : ℕ} (hd : 0 < d) : (n:ℝ)/d ≤ (cdN n d:ℝ) := by
  have hd' : (0:ℝ) < d := by exact_mod_cast hd
  rw [div_le_iff₀ hd',mul_comm]
  exact_mod_cast (Nat.lt_mul_div_succ n hd).le

section
variable (R : ℕ) (G Z S : ℤ) (a b : ℕ → ℕ)
def Pm : ℕ := (Pz G Z S).natAbs+dPz R G Z S
def sz₁ : ℕ := up24 (wL fun i => (hz Z (i+3)).natAbs) 15000000000000+a 1
def sz₂ : ℕ := up24 (wL fun i => (hz Z (i+4)).natAbs) 750000000000000+a 2
def ss₁ : ℕ := up24 (wR fun i => (hs S (i+3)).natAbs+rdN R S (i+3)) 960000000000000000000+b 1
def ss₂ : ℕ := up24 (wR fun i => (hs S (i+4)).natAbs+rdN R S (i+4)) 960000000000000000000000+b 2
def kap : ℕ := cdN (55*(sz₁ Z a*ss₂ R S b+sz₂ Z a*ss₁ R S b)) 167772160000
def epsL (β : ℕ) : ℕ :=
  cdN (50*(a 1*((Xz S).natAbs+dXz R S))+50000*(a 2*(S.natAbs+R))+β*(a 0*Pm R G Z S)) 50000000
def epsR (β : ℕ) : ℕ :=
  cdN (20000*(b 1*(Yz Z).natAbs)+1000000*(b 2*Z.natAbs)+β*(b 0*Pm R G Z S)) 50000000
def VL (β : ℕ) : ℕ := up24 (wL fun i => (Lz G Z S β i).natAbs) 15000000000000000000
def VR (β : ℕ) : ℕ := up24 (wR fun i => (Rz G Z S β i).natAbs) 48000000000000000000000000
def dL (β : ℕ) : ℕ := up24 (wL (dLz R G Z S β)) 15000000000000000000+epsL R G Z S a β+kap R Z S a b
def dR (β : ℕ) : ℕ := up24 (wR (dRz R G Z S β)) 48000000000000000000000000+epsR R G Z S b β+kap R Z S a b
def loN : ℕ := 281474976710656/max (a 3) (b 3)
def midN : ℕ := loN a b+16870002
def rhoN : ℕ := 16870002-loN a b
def e₁N : ℕ := cdN ((2000000+dXz R S)*dXz R S*16777216) 4000000000000
def e₀N : ℕ := cdN ((1000000+dXz R S)*dXz R S*16777216) 1000000000000
def thN (e : ℕ) : ℕ := rhoN a b+cdN (e*33740004) 16777216
def dsN (e : ℕ) : ℕ := cdN (e*(Pz G Z S).natAbs+(16777216+e)*dPz R G Z S) 50000000
def ddN (θ V d : ℕ) : ℕ := cdN (θ*V+(midN a b+θ)*d) 33554432
def ckN (e θ V d U c : ℕ) : ℕ := cdN ((16777216+e)*Pm R G Z S) 50000000+
  cdN (102*((midN a b+θ)*(V+d+(U+c)))) 335544320000
end

section
variable {R : ℕ} {G Z S : ℤ} {a b : ℕ → ℕ}

theorem Pm_ok (hG : G = 20*Z+S) {y : ℝ} (hy : |y-(S:ℝ)/1000| ≤ (R:ℝ)/1000) :
    |Adjacent.poly ((Z:ℝ)/50) y| ≤ (Pm R G Z S:ℝ)/50000000 := by
  have h₁ := dPz_ok hG hy
  have h₂ := abs_sub_abs_le_abs_sub (Adjacent.poly ((Z:ℝ)/50) y) (Adjacent.poly ((Z:ℝ)/50) ((S:ℝ)/1000))
  rw [Pz_abs hG] at h₂
  unfold Pm
  push_cast
  rw [add_div]
  linarith only [h₁,h₂]

theorem ball_abs {y : ℝ} (hy : |y-(S:ℝ)/1000| ≤ (R:ℝ)/1000) :
    |y| ≤ ((S.natAbs+R:ℕ):ℝ)/1000 := by
  have h := abs_sub_abs_le_abs_sub y ((S:ℝ)/1000)
  rw [abs_div,←abs_cast,abs_of_pos (by norm_num : (0:ℝ) < 1000)] at h
  push_cast
  rw [add_div]
  linarith only [h,hy]

theorem sizeZ₁ : size 1 ((Z:ℝ)/50) ((a 1:ℝ)/16777216) ≤ (sz₁ Z a:ℝ)/16777216 := by
  unfold size sz₁
  push_cast
  rw [add_div]
  refine add_le_add_left (up24_le (by norm_num) (le_of_eq ?_)) _
  have h := wL_eq (fun i => (hz Z (i+3)).natAbs) (50^3)
  rw [show ((15000000000000:ℕ):ℝ) = 960*125000*50^3 by norm_num,←h]
  congr 1
  funext i
  rw [show 1+2+i = i+3 by omega,hz_abs,pow_add,div_div]
theorem sizeZ₂ : size 2 ((Z:ℝ)/50) ((a 2:ℝ)/16777216) ≤ (sz₂ Z a:ℝ)/16777216 := by
  unfold size sz₂
  push_cast
  rw [add_div]
  refine add_le_add_left (up24_le (by norm_num) (le_of_eq ?_)) _
  have h := wL_eq (fun i => (hz Z (i+4)).natAbs) (50^4)
  rw [show ((750000000000000:ℕ):ℝ) = 960*125000*50^4 by norm_num,←h]
  congr 1
  funext i
  rw [show 2+2+i = i+4 by omega,hz_abs,pow_add,div_div]

theorem hs_ball {y : ℝ} (hy : |y-(S:ℝ)/1000| ≤ (R:ℝ)/1000) (n : ℕ) :
    |hermite n y| ≤ (((hs S n).natAbs+rdN R S n:ℕ):ℝ)/1000^n := by
  have h₁ := hermite_ball (by positivity) n y hy
  have h₂ := abs_sub_abs_le_abs_sub (hermite n y) (hermite n ((S:ℝ)/1000))
  rw [rdN_eq] at h₁
  rw [hs_abs] at h₂
  push_cast
  rw [add_div]
  linarith only [h₁,h₂]
theorem sizeS₁ {y : ℝ} (hy : |y-(S:ℝ)/1000| ≤ (R:ℝ)/1000) :
    size 1 y ((b 1:ℝ)/16777216) ≤ (ss₁ R S b:ℝ)/16777216 := by
  unfold size ss₁
  push_cast
  rw [add_div]
  refine add_le_add_left (up24_le (by norm_num) ?_) _
  have h := wR_eq (fun i => (hs S (i+3)).natAbs+rdN R S (i+3)) (1000^3)
  rw [show ((960000000000000000000:ℕ):ℝ) = 960*1000000000*1000^3 by norm_num,←h]
  refine wt_mono fun i _ => ?_
  rw [show 1+2+i = i+3 by omega,div_div,←pow_add]
  exact hs_ball hy (i+3)
theorem sizeS₂ {y : ℝ} (hy : |y-(S:ℝ)/1000| ≤ (R:ℝ)/1000) :
    size 2 y ((b 2:ℝ)/16777216) ≤ (ss₂ R S b:ℝ)/16777216 := by
  unfold size ss₂
  push_cast
  rw [add_div]
  refine add_le_add_left (up24_le (by norm_num) ?_) _
  have h := wR_eq (fun i => (hs S (i+4)).natAbs+rdN R S (i+4)) (1000^4)
  rw [show ((960000000000000000000000:ℕ):ℝ) = 960*1000000000*1000^4 by norm_num,←h]
  refine wt_mono fun i _ => ?_
  rw [show 2+2+i = i+4 by omega,div_div,←pow_add]
  exact hs_ball hy (i+4)

theorem size_nonneg {k : ℕ} {x e : ℝ} (h : 0 ≤ e) : 0 ≤ size k x e := by
  unfold size wt
  positivity

theorem kap_ok {y : ℝ} (hy : |y-(S:ℝ)/1000| ≤ (R:ℝ)/1000) :
    0.0055*(size 1 ((Z:ℝ)/50) ((a 1:ℝ)/16777216)*size 2 y ((b 2:ℝ)/16777216)+
      size 2 ((Z:ℝ)/50) ((a 2:ℝ)/16777216)*size 1 y ((b 1:ℝ)/16777216)) ≤
      (kap R Z S a b:ℝ)/16777216 := by
  have h₁ := mul_le_mul (sizeZ₁ (Z:=Z) (a:=a)) (sizeS₂ (b:=b) hy) (size_nonneg (by positivity)) (by positivity)
  have h₂ := mul_le_mul (sizeZ₂ (Z:=Z) (a:=a)) (sizeS₁ (b:=b) hy) (size_nonneg (by positivity)) (by positivity)
  have h₃ := cdN_ok (55*(sz₁ Z a*ss₂ R S b+sz₂ Z a*ss₁ R S b)) (d:=167772160000) (by norm_num)
  have h₄ := div_le_div_of_nonneg_right h₃ (by norm_num : (0:ℝ) ≤ 16777216)
  refine le_trans (le_trans (mul_le_mul_of_nonneg_left (add_le_add h₁ h₂) (by norm_num))
    (le_of_eq ?_)) h₄
  push_cast
  ring

theorem sideL (hG : G = 20*Z+S) (β : ℕ) (ha : Cap ((Z.natAbs:ℝ)/50) a) :
    Side ((Z:ℝ)/50) ((S:ℝ)/1000) ((kap R Z S a b:ℝ)/16777216) β ((VL G Z S β:ℝ)/16777216)
      ((dL R G Z S a b β:ℝ)/16777216) (fun x y => x = (Z:ℝ)/50 ∧ |y-(S:ℝ)/1000| ≤ (R:ℝ)/1000)
      (fun k => (a k:ℝ)/16777216) where
  size := by
    refine up24_le (by norm_num) (le_of_eq ?_)
    have h := wL_eq (fun i => (Lz G Z S β i).natAbs) 125000000000
    rw [show ((15000000000000000000:ℕ):ℝ) = 960*125000*125000000000 by norm_num,←h]
    congr 1
    funext i
    have h' := Lz_eq hG (β:=(β:ℤ)) i
    rw [Int.cast_natCast] at h'
    rw [h',abs_div,abs_div,abs_cast,abs_of_pos (by positivity : (0:ℝ) < 50^i),
      abs_of_pos (by norm_num : (0:ℝ) < 125000000000)]
  move := by
    rintro x y ⟨rfl,hy⟩
    have h₁ : wt (fun i => |num ((Z:ℝ)/50) y β i-num ((Z:ℝ)/50) ((S:ℝ)/1000) β i|) ≤
        (up24 (wL (dLz R G Z S β)) 15000000000000000000:ℝ)/16777216 := by
      refine up24_le (by norm_num) ?_
      have h := wL_eq (dLz R G Z S β) 125000000000
      rw [show ((15000000000000000000:ℕ):ℝ) = 960*125000*125000000000 by norm_num,←h]
      exact wt_mono fun i _ => dLz_ok hG hy β i
    have h₂ : |y^2-1| ≤ (((Xz S).natAbs+dXz R S:ℕ):ℝ)/1000000 := by
      have h := square_move hy
      have h' := abs_sub_abs_le_abs_sub (y^2-1) (((S:ℝ)/1000)^2-1)
      rw [show y^2-1-(((S:ℝ)/1000)^2-1) = y^2-((S:ℝ)/1000)^2 by ring] at h'
      have h'' : |((S:ℝ)/1000)^2-1| = ((Xz S).natAbs:ℝ)/1000000 := by
        rw [abs_cast,show ((S:ℝ)/1000)^2-1 = (Xz S:ℝ)/1000000 by unfold Xz;push_cast;ring,abs_div]
        norm_num
      rw [h''] at h'
      push_cast
      rw [add_div]
      linarith only [h,h']
    have h₃ := ball_abs hy
    have h₄ := Pm_ok hG hy
    have h₅ := cdN_ok (50*(a 1*((Xz S).natAbs+dXz R S))+50000*(a 2*(S.natAbs+R))+β*(a 0*Pm R G Z S))
      (d:=50000000) (by norm_num)
    change _ ≤ (epsL R G Z S a β:ℝ) at h₅
    have h₆ := div_le_div_of_nonneg_right h₅ (by norm_num : (0:ℝ) ≤ 16777216)
    have a₁ := mul_le_mul_of_nonneg_left h₂ (show 0 ≤ (a 1:ℝ)/16777216 by positivity)
    have a₂ := mul_le_mul_of_nonneg_left h₃ (show 0 ≤ (a 2:ℝ)/16777216 by positivity)
    have a₃ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h₄
      (show 0 ≤ (a 0:ℝ)/16777216 by positivity)) (Nat.cast_nonneg (α:=ℝ) β)
    unfold dL
    push_cast at h₆ a₁ a₂ a₃ ⊢
    rw [add_div,add_div]
    refine add_le_add_left (add_le_add h₁ (le_trans (add_le_add (add_le_add a₁ a₂) a₃)
      (le_trans (le_of_eq ?_) h₆))) _
    ring
  rem := by
    rintro x y ⟨rfl,_⟩ k hk
    exact (ha _ (by rw [abs_div,←abs_cast];norm_num)).1 k hk

theorem sideR (hG : G = 20*Z+S) (β : ℕ) (hb : Cap (((S.natAbs+R:ℕ):ℝ)/1000) b) :
    Side ((S:ℝ)/1000) ((Z:ℝ)/50) ((kap R Z S a b:ℝ)/16777216) β ((VR G Z S β:ℝ)/16777216)
      ((dR R G Z S a b β:ℝ)/16777216) (fun x y => y = (Z:ℝ)/50 ∧ |x-(S:ℝ)/1000| ≤ (R:ℝ)/1000)
      (fun k => (b k:ℝ)/16777216) where
  size := by
    refine up24_le (by norm_num) (le_of_eq ?_)
    have h := wR_eq (fun i => (Rz G Z S β i).natAbs) 50000000000000
    rw [show ((48000000000000000000000000:ℕ):ℝ) = 960*1000000000*50000000000000 by norm_num,←h]
    congr 1
    funext i
    have h' := Rz_eq hG (β:=(β:ℤ)) i
    rw [Int.cast_natCast] at h'
    rw [h',abs_div,abs_div,abs_cast,abs_of_pos (by positivity : (0:ℝ) < 1000^i),
      abs_of_pos (by norm_num : (0:ℝ) < 50000000000000)]
  move := by
    rintro x y ⟨rfl,hy⟩
    have h₁ : wt (fun i => |num x ((Z:ℝ)/50) β i-num ((S:ℝ)/1000) ((Z:ℝ)/50) β i|) ≤
        (up24 (wR (dRz R G Z S β)) 48000000000000000000000000:ℝ)/16777216 := by
      refine up24_le (by norm_num) ?_
      have h := wR_eq (dRz R G Z S β) 50000000000000
      rw [show ((48000000000000000000000000:ℕ):ℝ) = 960*1000000000*50000000000000 by norm_num,←h]
      exact wt_mono fun i _ => dRz_ok hG hy β i
    have h₂ : |((Z:ℝ)/50)^2-1| = ((Yz Z).natAbs:ℝ)/2500 := by
      rw [abs_cast,show ((Z:ℝ)/50)^2-1 = (Yz Z:ℝ)/2500 by unfold Yz;push_cast;ring,abs_div]
      norm_num
    have h₃ : |(Z:ℝ)/50| = (Z.natAbs:ℝ)/50 := by rw [abs_div,abs_cast];norm_num
    have h₄ := Pm_ok hG hy
    rw [poly_comm] at h₄
    have h₅ := cdN_ok (20000*(b 1*(Yz Z).natAbs)+1000000*(b 2*Z.natAbs)+β*(b 0*Pm R G Z S))
      (d:=50000000) (by norm_num)
    change _ ≤ (epsR R G Z S b β:ℝ) at h₅
    have h₆ := div_le_div_of_nonneg_right h₅ (by norm_num : (0:ℝ) ≤ 16777216)
    have a₃ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h₄
      (show 0 ≤ (b 0:ℝ)/16777216 by positivity)) (Nat.cast_nonneg (α:=ℝ) β)
    rw [h₂,h₃]
    unfold dR
    push_cast at h₆ a₃ ⊢
    rw [add_div,add_div]
    refine add_le_add_left (add_le_add h₁ (le_trans (add_le_add_right a₃ _)
      (le_trans (le_of_eq ?_) h₆))) _
    ring
  rem := by
    rintro x y ⟨rfl,hy⟩ k hk
    exact (hb _ (ball_abs hy)).1 k hk

theorem Cap.one_le {u : ℝ} (h : Cap u a) (hu : 0 ≤ u) : 16777216 ≤ a 3 := by
  have h' := (h 0 (by rw [abs_zero];exact hu)).2
  unfold crest at h'
  rw [le_div_iff₀ (by norm_num)] at h'
  norm_num at h'
  exact_mod_cast h'

theorem lo_le (ha : 16777216 ≤ a 3) : loN a b ≤ 16777216 := by
  unfold loN
  refine Nat.div_le_of_le_mul ?_
  have := le_max_left (a 3) (b 3)
  omega

theorem norm_ok {u v x y : ℝ} (ha : Cap u a) (hb : Cap v b) (hx : |x| ≤ u) (hy : |y| ≤ v) {N : ℝ}
    (hN : N ∈ Icc (0.9945:ℝ) (max (crest x) (crest y))) :
    |1/N-(midN a b:ℝ)/33554432| ≤ (rhoN a b:ℝ)/33554432 := by
  have h₁ := ha.one_le ((abs_nonneg _).trans hx)
  have h₂ := lo_le (b:=b) h₁
  have hp : 0 < N := lt_of_lt_of_le (by norm_num) hN.1
  have hm : 0 < max (a 3) (b 3) := lt_of_lt_of_le (by omega) (le_max_left _ _)
  have hm' : (0:ℝ) < (max (a 3) (b 3):ℕ) := by exact_mod_cast hm
  have h₃ : N ≤ ((max (a 3) (b 3):ℕ):ℝ)/16777216 := by
    refine hN.2.trans (max_le ((ha x hx).2.trans ?_) ((hb y hy).2.trans ?_)) <;>
      refine div_le_div_of_nonneg_right ?_ (by norm_num)
    · exact_mod_cast le_max_left (a 3) (b 3)
    exact_mod_cast le_max_right (a 3) (b 3)
  have h₄ : (loN a b:ℝ)/16777216 ≤ 1/N := by
    have h₅ : (loN a b:ℝ)*(max (a 3) (b 3):ℕ) ≤ 281474976710656 := by
      exact_mod_cast Nat.div_mul_le_self 281474976710656 (max (a 3) (b 3))
    rw [le_div_iff₀ hp]
    have h₆ := mul_le_mul_of_nonneg_left h₃ (show 0 ≤ (loN a b:ℝ)/16777216 by positivity)
    linarith only [h₅,h₆]
  have h₅ : 1/N ≤ 16870002/16777216 := by
    rw [div_le_iff₀ hp]
    linarith only [hN.1]
  have h₆ : ((rhoN a b:ℕ):ℝ) = 16870002-(loN a b:ℝ) := by
    unfold rhoN
    rw [Nat.cast_sub (by omega)]
    norm_num
  rw [h₆]
  unfold midN
  push_cast
  exact abs_le.mpr ⟨by linarith only [h₄],by linarith only [h₅]⟩

/-- The real data of the ordinate. -/
def siteR (R : ℕ) (G Z S : ℤ) (a b : ℕ → ℕ) : Site where
  P := (Pz G Z S:ℝ)/50000000
  l₁ := fun i => (midN a b:ℝ)/33554432*num ((Z:ℝ)/50) ((S:ℝ)/1000) 1 i
  l₀ := fun i => (midN a b:ℝ)/33554432*num ((Z:ℝ)/50) ((S:ℝ)/1000) 0 i
  r₁ := fun i => (midN a b:ℝ)/33554432*num ((S:ℝ)/1000) ((Z:ℝ)/50) 0 i
  r₀ := fun i => (midN a b:ℝ)/33554432*num ((S:ℝ)/1000) ((Z:ℝ)/50) 1 i
  s₁ := (dsN R G Z S (e₁N R S):ℝ)/16777216
  s₀ := (dsN R G Z S (e₀N R S):ℝ)/16777216
  p₁ := (ddN a b (thN a b (e₁N R S)) (VL G Z S 1) (dL R G Z S a b 1):ℝ)/16777216
  p₀ := (ddN a b (thN a b (e₀N R S)) (VL G Z S 0) (dL R G Z S a b 0):ℝ)/16777216
  q₁ := (ddN a b (thN a b (e₁N R S)) (VR G Z S 0) (dR R G Z S a b 0):ℝ)/16777216
  q₀ := (ddN a b (thN a b (e₀N R S)) (VR G Z S 1) (dR R G Z S a b 1):ℝ)/16777216
  k₁ := (ckN R G Z S a b (e₁N R S) (thN a b (e₁N R S)) (VL G Z S 1) (dL R G Z S a b 1)
    (VR G Z S 0) (dR R G Z S a b 0):ℝ)/16777216
  k₀ := (ckN R G Z S a b (e₀N R S) (thN a b (e₀N R S)) (VL G Z S 0) (dL R G Z S a b 0)
    (VR G Z S 1) (dR R G Z S a b 1):ℝ)/16777216

theorem ddN_ok (θ V d : ℕ) : (θ:ℝ)/33554432*((V:ℝ)/16777216)+
    ((midN a b:ℝ)/33554432+(θ:ℝ)/33554432)*((d:ℝ)/16777216) ≤ (ddN a b θ V d:ℝ)/16777216 := by
  have h₁ := cdN_ok (θ*V+(midN a b+θ)*d) (d:=33554432) (by norm_num)
  have h₂ := div_le_div_of_nonneg_right h₁ (by norm_num : (0:ℝ) ≤ 16777216)
  refine le_trans (le_of_eq ?_) h₂
  push_cast
  ring

theorem dsN_ok (hG : G = 20*Z+S) (e : ℕ) :
    (e:ℝ)/16777216*|Adjacent.poly ((Z:ℝ)/50) ((S:ℝ)/1000)|+
      (1+(e:ℝ)/16777216)*((dPz R G Z S:ℝ)/50000000) ≤ (dsN R G Z S e:ℝ)/16777216 := by
  have h₁ := cdN_ok (e*(Pz G Z S).natAbs+(16777216+e)*dPz R G Z S) (d:=50000000) (by norm_num)
  have h₂ := div_le_div_of_nonneg_right h₁ (by norm_num : (0:ℝ) ≤ 16777216)
  refine le_trans (le_of_eq ?_) h₂
  rw [Pz_abs hG]
  push_cast
  ring

theorem ckN_ok (hG : G = 20*Z+S) (e θ V d U c : ℕ) :
    (1+(e:ℝ)/16777216)*(|Adjacent.poly ((Z:ℝ)/50) ((S:ℝ)/1000)|+(dPz R G Z S:ℝ)/50000000)+
      0.0102*(((midN a b:ℝ)/33554432+(θ:ℝ)/33554432)*((V:ℝ)/16777216+(d:ℝ)/16777216)+
        ((midN a b:ℝ)/33554432+(θ:ℝ)/33554432)*((U:ℝ)/16777216+(c:ℝ)/16777216)) ≤
      (ckN R G Z S a b e θ V d U c:ℝ)/16777216 := by
  have h₁ := cdN_ok ((16777216+e)*Pm R G Z S) (d:=50000000) (by norm_num)
  have h₂ := cdN_ok (102*((midN a b+θ)*(V+d+(U+c)))) (d:=335544320000) (by norm_num)
  have h₃ := div_le_div_of_nonneg_right (add_le_add h₁ h₂) (by norm_num : (0:ℝ) ≤ 16777216)
  unfold ckN
  push_cast at h₃ ⊢
  refine le_trans (le_of_eq ?_) h₃
  rw [Pz_abs hG]
  unfold Pm
  push_cast
  ring

theorem thN_ok (e : ℕ) (h : loN a b ≤ 16777216) :
    (rhoN a b:ℝ)/33554432+(e:ℝ)/16777216*((midN a b:ℝ)/33554432+(rhoN a b:ℝ)/33554432) ≤
      (thN a b e:ℝ)/33554432 := by
  have h₁ := cdN_ok (e*33740004) (d:=16777216) (by norm_num)
  have h₂ : (midN a b:ℝ)+(rhoN a b:ℝ) = 33740004 := by
    have : midN a b+rhoN a b = 33740004 := by unfold midN rhoN;omega
    exact_mod_cast this
  rw [←add_div,h₂]
  unfold thN
  push_cast at h₁ ⊢
  rw [add_div]
  refine add_le_add_right ?_ _
  have h₃ := div_le_div_of_nonneg_right h₁ (by norm_num : (0:ℝ) ≤ 33554432)
  refine le_trans (le_of_eq ?_) h₃
  ring

theorem site_fits (hG : G = 20*Z+S) (hd : dXz R S ≤ 1000000) (ha : Cap ((Z.natAbs:ℝ)/50) a)
    (hb : Cap (((S.natAbs+R:ℕ):ℝ)/1000) b) :
    (siteR R G Z S a b).Fits ((R:ℝ)/1000) ((Z:ℝ)/50) ((S:ℝ)/1000) := by
  have hl := lo_le (b:=b) (ha.one_le (by positivity))
  have hd' : (dXz R S:ℝ) ≤ 1000000 := by exact_mod_cast hd
  have c0 : ((0:ℕ):ℝ) = 0 := Nat.cast_zero
  have c1 : ((1:ℕ):ℝ) = 1 := Nat.cast_one
  have L₁ := sideL (R:=R) (b:=b) hG 1 ha
  have L₀ := sideL (R:=R) (b:=b) hG 0 ha
  have R₁ := sideR (R:=R) (a:=a) hG 0 hb
  have R₀ := sideR (R:=R) (a:=a) hG 1 hb
  rw [c1] at L₁ R₀
  rw [c0] at L₀ R₁
  exact Facts.fits (L:=(dXz R S:ℝ)/2000000) (dP:=(dPz R G Z S:ℝ)/50000000)
    { drift := by
        rw [abs_div,←abs_cast,abs_of_pos (by norm_num : (0:ℝ) < 1000)]
        refine le_of_eq ?_
        unfold dXz
        push_cast
        ring
      small := by linarith only [hd']
      grow₁ := by
        have h₁ := cdN_ok ((2000000+dXz R S)*dXz R S*16777216) (d:=4000000000000) (by norm_num)
        have h₂ := div_le_div_of_nonneg_right h₁ (by norm_num : (0:ℝ) ≤ 16777216)
        refine le_trans (le_of_eq ?_) h₂
        push_cast
        ring
      grow₀ := by
        have h₁ := cdN_ok ((1000000+dXz R S)*dXz R S*16777216) (d:=1000000000000) (by norm_num)
        have h₂ := div_le_div_of_nonneg_right h₁ (by norm_num : (0:ℝ) ≤ 16777216)
        refine le_trans (le_of_eq ?_) h₂
        push_cast
        ring
      slope := fun y hy => dPz_ok hG hy
      mid := by positivity
      norm := fun y N hy hN => norm_ok ha hb (by rw [abs_div,←abs_cast];norm_num) (ball_abs hy) hN
      mix₁ := thN_ok _ hl
      mix₀ := thN_ok _ hl
      cross := fun y hy => kap_ok hy
      left₁ := L₁
      left₀ := L₀
      right₁ := R₁
      right₀ := R₀
      value := (Pz_eq hG).symm
      row₁ := rfl
      row₀ := rfl
      col₁ := rfl
      col₀ := rfl
      main₁ := dsN_ok hG _
      main₀ := dsN_ok hG _
      fst₁ := ddN_ok _ _ _
      fst₀ := ddN_ok _ _ _
      snd₁ := ddN_ok _ _ _
      snd₀ := ddN_ok _ _ _
      cost₁ := ckN_ok hG _ _ _ _ _ _
      cost₀ := ckN_ok hG _ _ _ _ _ _ }
end
end Wits.Gaussian.V14.Inward.Reach.Joint.CutData.Sweep.Light.Col
