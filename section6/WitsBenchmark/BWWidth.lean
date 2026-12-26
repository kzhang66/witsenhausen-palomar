/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.PracInTiles
public import WitsBenchmark.BWRaw

@[expose] public section

/-! Fast form of `Incoming.valid`: 560 cells of the reward slope test. All arithmetic in raw `Nat`; a signed number is a
pair (positive part, negative part). Statement: `valid_of`. Used for the tables PracWidth and V14CP93Cash. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 48000
set_option exponentiation.threshold 100000
namespace BW.Width
open Wits.Gaussian.Local.Low Wits.Gaussian.Local.Low.Incoming
def D : Nat := 0x1000000010000000100000001000000020000000200000003000000030000000400000005000000050000000600000008000000090000000b0000000d0000000f0000001100000014000000180000001c00000021000000260000002c000000340000003c00000046000000510000005f0000006e0000007f00000093000000aa000000c5000000e400000107000001300000015f00000195000001d2000002190000026a000002c600000331000003aa00000434000004d30000058800000656000007410000084d0000097e00000ad800000c6300000e230000102000001262000014f1000017d700001b2000001ed70000230c000027cd00002d2c0000333c00003a13000041c900004a790000544200005f4500006ba7000079910000893200009abc0000ae690000c4760000dd2a0000f8d1000117c100013a57000160fb00018c1f0001bc430001f1f000022dc00002705c0002ba7c00030cec0003688c0003ce4f00043f420004bc8c0005476d0005e14500068b95000747ff0008184e0008fe730009fc8e000b14ef000c4a17000d9ec3000f15e80010b2be001278c000146bb600168fb60018e92a001b7cdb001e4fef002167f70024caf400287f59002c8c1c0030f8b60035cd30003b12290040d0e200471344004de3ec00554e37005d5e4800662117006fa47a0079f733008528f900914a85009e6da100aca53300bc054900cca32800de955800f1f3b50106d776011d5b4301359b3c014fb509016bc7e90189f4be01aa5e1801cd284701f27963021a795a024551fb02732eff02a43e1602d8aef00310b343034c7ed2038c477703d045250418b1ea0465c9f304b7cb8f050ef727056b8f4105cdd8760636197006a49ada0719a75b07958b80081895b308a3162309355eac09cfc2c20a7297520b1e32a50bd2ec390c911ca10d591d560e2b48910f07f9150fef8a0110e2569611e0b9fe12eb0f101401b00c1524f65c16553a471792d2ab18de14ab1a3753651b9edf991d1507541e9a159d202e521221d20095238560e62548ae47271c1f1d28ffe48a2af42a102cf9152a2f0ec4ee313551a9336ccc8035b53f11380eab153a790a073cf44cc83f805b4f421d145644ca4d0b4787d0cb4a5560d94d32b429501f771d531b4b5e5625c7a9593e77b15c64dc015f9869e962d88b7266249f5c697bf9276cdde11d7049947473be4569773b1b777abf33837e49a02a81d96a05856d9003890507ca8c9ebe219039976593d4700d976e1d2a9b056d029e9927a9a2280fa0a5b0e28ba93259ddacab2b98b01a0b11b37da9b4b6d4b7d7ba1de58cbd57e378c08163afc3991a8fc69dbfa5c98e0e89cc68c7c3cf2cb1a6d1d89937d46b5301d6e3bbf8d940ba45db813e20dda44293dfa8ce43e18df430e352d462e4f69c9be67888f9e7d7e48ee91409ebea2c63a4eb206cc8ebefb142ec99ce40ed1e7278ed7d5e6dedb664a3edc969c0
def U : Nat := 0x1000000010000000100000001000000010000000100000001000000010000000100000001000000010000000100000001000000010000000100000001000000010000000100000001000000010000000100000001000000010000000100000001000000010000000100000001000000010000000100000001000000010000000100000001000000020000000200000002000000020000000300000003000000040000000400000005000000060000000600000007000000090000000a0000000c0000000e000000100000001200000015000000190000001d00000022000000270000002d000000350000003d0000004700000052000000600000006f0000008000000094000000ab000000c6000000e500000108000001310000016000000196000001d30000021a0000026b000002c700000332000003ab00000435000004d40000058900000657000007420000084e0000097f00000ad900000c6400000e240000102100001263000014f2000017d800001b2100001ed90000230d000027ce00002d2d0000333d00003a14000041ca00004a7b0000544400005f4700006ba8000079930000893400009abe0000ae6b0000c4790000dd2d0000f8d4000117c400013a5a000160fe00018c230001bc470001f1f400022dc5000270610002ba8200030cf2000368920003ce5600043f4a0004bc95000547770005e15000068ba10007480c0008185c0008fe830009fca0000b1502000c4a2d000d9eda000f16020010b2da001278e000146bd900168fdc0018e954001b7d09001e50220021682f0024cb3100287f9d002c8c660030f9080035cd8a003b128b0040d14d004713b9004de46d00554ec4005d5ee2006621c0006fa5330079f7fc008529d400914b74009e6ea600aca65000bc067f00cca47900de96c700f1f5430106d927011d5d1901359d3a014fb732016bca400189f74601aa60d501cd2b3e01f27c97021a7cd0024555b70273330602a4426e02d8b39e0310b84d034c843e038c4d4d03d04b6a0418b8a50465d12e04b7d350050eff77056b982905cde200063623a506a4a5c50719b306079597f70818a30108a3245409356dcd09cfd2e10a72a87d0b1e44ea0bd2ffa70c9131470d5933450e2b5fd90f0811c70fefa43010e2725311e0d75d12eb2e251401d0eb1525191916555ef81792f96518de3d861a377e771b9f0cf91d15371c1e9a47e3202e86f121d2382523859b412548eb87271c5f5d290027e52af470a12cf95f0c2f0f123c3135a280336d20fc35b5974d380f072d3a796a163cf4b0eb3f80c3a1421d80f344cabe0e4788464d4a55daf74d3332fb501ffabe531bd3e55626552f593f0a4d5c6573ca5f9906f462d92dd466254729697ca6706cde93f5704a4cea73bf038e773bdf557abffd297e4a6fa181da3f56856e6b358905e8e28c9fa523903a845393d562e7976f15ee9b066bad9e9a2c33a2291a03a5b1f2bca9336fd0acac4740b01b2c5cb37ed091b6d5e431ba1f174cbd591a85c0829fedc39a5be2c69f05edc98f59a5cc6a178fcf2e05fdd1d9f1f1d46caff6d6e51cfcd9421f2bdb82a6b8dda5aeaedfaa3dafe18f66b9e35449d2e4f814bde67a0395e7d9616be91588d0ea2de456eb21ef0aebf134d9ec9b52eeed1ff800ed7ee491edb7eb25edcaf061
/-! ### The functions. `J = 280+j`, `t = 25 j`, knot `x` is the point `25 (x-280)` -/
def dg (T n : Nat) : Nat := raw% (T >>> (32*n)) &&& 4294967295
def ab (J x : Nat) : Nat := raw% (x-J)+(J-x)
def mF (J x : Nat) : Nat := raw% 25*ab J x+50
def nF (x : Nat) : Nat := raw% 25*ab 280 x+25
def s2 (J x : Nat) : Nat := raw% 625*(ab J x*ab J x)
def a2F (m : Nat) : Nat := raw% m*m+1000000
def a3F (m : Nat) : Nat := raw% m*(m*m+3000000)
def a4F (m : Nat) : Nat := raw% (m*m)*(m*m)+3000000000000
def y0F (k u x : Nat) : Nat := raw% (k*1000+u*nF x)*nF x
def y1F (k u x : Nat) : Nat := raw% k*1000+3*(u*nF x)
def y2F (k u : Nat) : Nat := raw% 400*k+4000*u
def dTwoF (J k u x : Nat) : Nat := raw% 1000000000*y2F k u+2000000*(mF J x*y1F k u x)+a2F (mF J x)*y0F k u x
def dThreeF (J k u x : Nat) : Nat := raw% 1200000000000000*u+3000000000*(mF J x*y2F k u)+3000000*(a2F (mF J x)*y1F k u x)+a3F (mF J x)*y0F k u x
def p0F (k u x : Nat) : Nat := raw% (25*ab 280 x)*((5000-25*ab 280 x)*(1000*k+u*(25*ab 280 x)))
def xP (J x : Nat) : Nat := raw% 16000000000000000*s2 J x
def xN (J k u x : Nat) : Nat := raw% 16000000000000000000000+6400000000*p0F k u x+(5000000*a4F (mF J x)+5000*dTwoF J k u x)
def yP (J t x : Nat) : Nat := raw% 32000000000000*(50000000*(J-x)+1000000*t)
def yN (J t x : Nat) : Nat := raw% 32000000000000*(50000000*(x-J)+t*s2 J x)
def rest (J x : Nat) : Nat := raw% 30000000000*a3F (mF J x)+6000000*a4F (mF J x)
def zP (J t g k u x : Nat) : Nat := raw% yN J t x+6400000000000*(5000000*k+250000*(u*ab 280 x))+6400000*((25*(x-J)+g)*p0F k u x)
def zN (J t g k u x : Nat) : Nat := raw% yP J t x+6400000000000*((50000*k+1875*(u*ab 280 x))*ab 280 x)+6400000*((25*(J-x))*p0F k u x)+
  (rest J x+5*(dThreeF J k u x+g*dTwoF J k u x))
def aP (hp hn x : Nat) : Nat := raw% 800000000000000000*(hp*(x-280)+hn*(280-x))
def aN (hp hn x : Nat) : Nat := raw% 800000000000000000*(hp*(280-x)+hn*(x-280))+5000000*((hp+hn)*a3F (nF x))
def bR (hp hn x : Nat) : Nat := raw% 10000000000*((hp+hn)*a2F (nF x))
def mix (d _u p n d' _u' p' n' : Nat) : Nat := raw% d*(p-n)+d'*(p'-n')
/-- curvature, positive and negative part -/
def Ap (J hp hn k u x : Nat) : Nat := mix (dg D (ab J x)) 0 (xP J x) (xN J k u x) (dg D (ab 280 x)) 0 (aP hp hn x) (aN hp hn x)
def An (J hp hn k u x : Nat) : Nat := mix (dg U (ab J x)) 0 (xN J k u x) (xP J x) (dg U (ab 280 x)) 0 (aN hp hn x) (aP hp hn x)
/-- slope to the right -/
def Bp (J t hp hn x : Nat) : Nat := raw% dg D (ab J x)*(yP J t x-(yN J t x+rest J x))+
  dg D (ab 280 x)*(64000000000000000000*hn-(64000000000000000000*hp+bR hp hn x))
def Bn (J t hp hn x : Nat) : Nat := raw% dg U (ab J x)*(yN J t x+rest J x-yP J t x)+
  dg U (ab 280 x)*(64000000000000000000*hp+bR hp hn x-64000000000000000000*hn)
/-- slope to the left -/
def Cp (J t g hp hn k u x : Nat) : Nat := raw% dg D (ab J x)*(zP J t g k u x-zN J t g k u x)+
  dg D (ab 280 x)*(64000000000000000000*hp-(64000000000000000000*hn+bR hp hn x))
def Cn (J t g hp hn k u x : Nat) : Nat := raw% dg U (ab J x)*(zN J t g k u x-zP J t g k u x)+
  dg U (ab 280 x)*(64000000000000000000*hn+bR hp hn x-64000000000000000000*hp)
def quG (a b p n q r l : Nat) : Nat :=
  pick (Nat.ble (raw% b*10000+(1-a)) (raw% 2*(a*l))) (raw% (b*b*25000000+(a-1))/a) (raw% (n*(l*l)+r*(l*10000))-(p*(l*l)+q*(l*10000)))
def quF (p n q r l : Nat) : Nat := quG (raw% p-n) (raw% r-q) p n q r l
def mx (a b : Nat) : Nat := raw% a+(b-a)
/-- knot `y` with the lengths of cell `x` -/
def knot (H W J t g hp hn k u y x : Nat) : Nat := mx (quF (Ap J hp hn 0 0 y) (An J hp hn 0 0 y) (Bp J t hp hn y) (Bn J t hp hn y) (dg H x))
  (quF (Ap J hp hn k u y) (An J hp hn k u y) (Cp J t g hp hn k u y) (Cn J t g hp hn k u y) (dg W x))
def cell (H W J t g hp hn k u x : Nat) : Nat := Nat.add (knot H W J t g hp hn k u x x)
  (force (Nat.succ x) fun y => knot H W J t g hp hn k u y x)
def total (H W J t g hp hn k u : Nat) : Nat := raw% sum (cell H W J t g hp hn 0 0) 0 80+sum (cell H W J t g hp hn k u) 80 200+sum (cell H W J t g hp hn 0 0) 280 280
/-- the whole test -/
def test (H W : Nat) (b : Region) (c : Tune) (j : Nat) (v : Int) : Bool :=
  force (total H W (280+j) (25*j) b.jump.toNat c.eta.toNat (-c.eta).toNat c.k.toNat c.u.toNat) fun S =>
    decide (0 ≤ b.jump ∧ -700 ≤ c.eta ∧ c.eta ≤ 700 ∧ 0 ≤ c.k ∧ 0 ≤ c.u ∧ j ≤ 19 ∧
      (v + 1 - 10000)*800*Incoming.total ≤ 100000*(-(S:Int)) + 64*min (b.lo*c.eta) (b.hi*c.eta)*Incoming.total)
/-! ### Tables -/
def leadOK (A : List Int) (H : Nat) : Bool := (List.range 560).all fun x => decide (lead A ((x:Int)-280) = (dg H x : Int))
def rearOK (g q : Int) (W : Nat) : Bool := (List.range 560).all fun x => decide (rear ⟨g,q,0,0⟩ ((x:Int)-280) = (dg W x : Int))
theorem down_tab : ((List.range 300).all fun x => decide (downPdf (x:Int) = (dg D x : Int))) = true := by decide +kernel
theorem up_tab : ((List.range 300).all fun x => decide (upPdf (x:Int) = (dg U x : Int))) = true := by decide +kernel
theorem le_tab : ((List.range 300).all fun x => Nat.ble (dg D x) (dg U x)) = true := by decide +kernel
theorem of_range {n : Nat} {p : Nat → Bool} (h : (List.range n).all p = true) {i : Nat} (hi : i < n) : p i = true :=
  List.all_eq_true.mp h i (List.mem_range.mpr hi)
theorem ab_abs (J x : Nat) : ((ab J x : Nat) : Int) = (((x:Int)-J).natAbs : Int) := by
  show (((x-J)+(J-x) : Nat) : Int) = _
  omega
theorem down_eq {i : Int} {n : Nat} (h : i.natAbs = n) (hn : n < 300) : downPdf i = (dg D n : Int) := by
  have e := of_decide_eq_true (of_range down_tab hn)
  rw [← e]; subst h; unfold downPdf pdfArg; rw [Int.natAbs_sq]
theorem up_eq {i : Int} {n : Nat} (h : i.natAbs = n) (hn : n < 300) : upPdf i = (dg U n : Int) := by
  have e := of_decide_eq_true (of_range up_tab hn)
  rw [← e]; subst h; unfold upPdf pdfArg; rw [Int.natAbs_sq]
theorem dig_le {n : Nat} (hn : n < 300) : dg D n ≤ dg U n := ble_iff.mp (of_range le_tab hn)
/-! ### Algebra -/
theorem sub_cast (a b : Nat) : ((a-b : Nat) : Int) = max ((a:Int)-b) 0 := by omega
theorem weigh_eq {d u p n : Nat} (h : d ≤ u) {c : Int} (hc : c = (p:Int)-n) :
    weigh d u c = ((d*(p-n) : Nat) : Int) - ((u*(n-p) : Nat) : Int) := by
  subst hc
  unfold weigh
  have hd : (d:Int) ≤ u := by exact_mod_cast h
  rcases le_total n p with k | k
  · rw [Nat.sub_eq_zero_of_le k,Nat.mul_zero,Nat.cast_zero,sub_zero,Nat.cast_mul,Nat.cast_sub k]
    exact min_eq_left (mul_le_mul_of_nonneg_right hd (by have : (n:Int) ≤ p := by exact_mod_cast k
                                                         linarith))
  · rw [Nat.sub_eq_zero_of_le k,Nat.mul_zero,Nat.cast_zero,zero_sub,Nat.cast_mul,Nat.cast_sub k,← mul_neg,neg_sub]
    exact min_eq_right (mul_le_mul_of_nonpos_right hd (by have : (p:Int) ≤ n := by exact_mod_cast k
                                                          linarith))
theorem mx_eq (a b : Nat) : mx a b = max a b := by show a+(b-a) = _; omega
theorem quad_eq (p n q r l : Nat) : quad ((p:Int)-n) ((q:Int)-r) l = -((quF p n q r l : Nat) : Int) := by
  unfold quF quG
  rw [pick_ble]
  show _ = -(((if (r-q)*10000+(1-(p-n)) ≤ 2*((p-n)*l) then ((r-q)*(r-q)*25000000+((p-n)-1))/(p-n)
    else (n*(l*l)+r*(l*10000))-(p*(l*l)+q*(l*10000)) : Nat)) : Int)
  unfold quad
  by_cases ha : n < p
  · obtain ⟨a,rfl⟩ : ∃ a, p = n+(a+1) := ⟨p-n-1,by omega⟩
    rw [show n+(a+1)-n = a+1 by omega,show (((n+(a+1) : Nat) : Int)-n) = ((a+1 : Nat) : Int) by push_cast; ring]
    by_cases hb : r ≤ q
    · rw [if_neg (by omega),Nat.sub_eq_zero_of_le hb]
      have e : (0:Int) ≤ ((a+1 : Nat) : Int)*(l:Int)^2+((q:Int)-r)*l*10000 := by
        have : (0:Int) ≤ (q:Int)-r := by omega
        positivity
      rw [min_eq_left e]
      have z : (if 0*10000+(1-(a+1)) ≤ 2*((a+1)*l) then (0*0*25000000+(a+1-1))/(a+1)
        else n*(l*l)+r*(l*10000)-((n+(a+1))*(l*l)+q*(l*10000))) = 0 := by
        rw [if_pos (by omega)]; exact Nat.div_eq_of_lt (by omega)
      rw [z]; rfl
    · obtain ⟨b,rfl⟩ : ∃ b, r = q+(b+1) := ⟨r-q-1,by omega⟩
      rw [show q+(b+1)-q = b+1 by omega,show ((q:Int)-((q+(b+1) : Nat) : Int)) = -((b+1 : Nat) : Int) by push_cast; ring]
      have key : (0 < ((a+1 : Nat) : Int) ∧ -((b+1 : Nat) : Int) < 0 ∧ - -((b+1 : Nat) : Int)*10000 ≤ 2*((a+1 : Nat) : Int)*l) ↔
          (b+1)*10000+(1-(a+1)) ≤ 2*((a+1)*l) := by
        rw [neg_neg]
        constructor
        · rintro ⟨_,_,h⟩
          have h' : (((b+1)*10000 : Nat) : Int) ≤ ((2*((a+1)*l) : Nat) : Int) := by push_cast at h ⊢; linarith
          have := Int.ofNat_le.mp h'; omega
        · intro h
          refine ⟨by omega,by omega,?_⟩
          have h' : (((b+1)*10000 : Nat) : Int) ≤ ((2*((a+1)*l) : Nat) : Int) := by exact_mod_cast (by omega : (b+1)*10000 ≤ 2*((a+1)*l))
          push_cast at h' ⊢; linarith
      by_cases h : (b+1)*10000+(1-(a+1)) ≤ 2*((a+1)*l)
      · rw [if_pos (key.mpr h),if_pos h,show a+1-1 = a by omega]
        generalize hc : (b+1)*(b+1)*25000000 = N
        have hN : (((b+1 : Nat) : Int))^2*100000000 = 4*(N:Int) := by rw [← hc]; push_cast; ring
        have d1 := Nat.div_mul_le_self (N+a) (a+1)
        have d2 := Nat.lt_div_mul_add (a:=N+a) (b:=a+1) (by omega)
        generalize (N+a)/(a+1) = Q at d1 d2 ⊢
        have d1' : (Q:Int)*(a+1) ≤ N+a := by exact_mod_cast d1
        have d2' : (N:Int)+a < Q*(a+1)+(a+1) := by exact_mod_cast d2
        rw [show -(-((b+1 : Nat) : Int))^2*100000000 = -(4*(N:Int)) by rw [← hN]; ring]
        refine le_antisymm ?_ ?_
        · refine Int.lt_add_one_iff.mp (Int.ediv_lt_of_lt_mul (by push_cast; positivity) ?_)
          push_cast; nlinarith
        · refine Int.le_ediv_of_mul_le (by push_cast; positivity) ?_
          push_cast; nlinarith
      · rw [if_neg (fun k => h (key.mp k)),if_neg h,sub_cast]
        have e : ((n*(l*l)+(q+(b+1))*(l*10000) : Nat) : Int)-(((n+(a+1))*(l*l)+q*(l*10000) : Nat) : Int) = -((((a+1 : Nat) : Int))*(l:Int)^2+(-((b+1 : Nat) : Int))*l*10000) := by push_cast; ring
        rw [e]
        generalize (((a+1 : Nat) : Int))*(l:Int)^2+(-((b+1 : Nat) : Int))*l*10000 = w
        omega
  · have hp : p ≤ n := by omega
    rw [if_neg (by omega),Nat.sub_eq_zero_of_le hp,if_neg (by omega),sub_cast]
    have e : ((n*(l*l)+r*(l*10000) : Nat) : Int)-((p*(l*l)+q*(l*10000) : Nat) : Int) = -((((p:Int)-n)*(l:Int)^2+((q:Int)-r)*l*10000)) := by push_cast; ring
    rw [e]
    generalize ((p:Int)-n)*(l:Int)^2+((q:Int)-r)*l*10000 = w
    omega
/-! ### The bounds of one knot -/
section Knot
variable {x j : Nat} {s z : Int}
theorem s_eq (hs : s = ((x:Int)-280-j)*25) : s = 25*(((x-(280+j) : Nat) : Int)-((280+j-x : Nat) : Int)) := by omega
theorem s_abs (hs : s = ((x:Int)-280-j)*25) : (s.natAbs : Int) = 25*(ab (280+j) x : Nat) := by have := ab_abs (280+j) x; omega
theorem z_abs (hz : z = ((x:Int)-280)*25) : (z.natAbs : Int) = 25*(ab 280 x : Nat) := by have := ab_abs 280 x; omega
theorem s_sq (hs : s = ((x:Int)-280-j)*25) : s^2 = ((s2 (280+j) x : Nat) : Int) := by
  rw [show s2 (280+j) x = 625*(ab (280+j) x*ab (280+j) x) from rfl,← Int.natAbs_sq,s_abs hs]; push_cast; ring
theorem m_cast (hs : s = ((x:Int)-280-j)*25) : (s.natAbs : Int)+50 = (mF (280+j) x : Nat) := by
  rw [s_abs hs,show mF (280+j) x = 25*ab (280+j) x+50 from rfl]; push_cast; ring
theorem n_cast (hz : z = ((x:Int)-280)*25) : (z.natAbs : Int)+25 = (nF x : Nat) := by
  rw [z_abs hz,show nF x = 25*ab 280 x+25 from rfl]; push_cast; ring
theorem a2_cast (m : Nat) : a2 (m:Int) = (a2F m : Nat) := by
  rw [show a2F m = m*m+1000000 from rfl]; unfold a2; push_cast; ring
theorem a3_cast (m : Nat) : a3 (m:Int) = (a3F m : Nat) := by
  rw [show a3F m = m*(m*m+3000000) from rfl]; unfold a3; push_cast; ring
theorem a4_cast (m : Nat) : a4 (m:Int) = (a4F m : Nat) := by
  rw [show a4F m = (m*m)*(m*m)+3000000000000 from rfl]; unfold a4; push_cast; ring
theorem two_cast (J k u x : Nat) : dTwo k u (mF J x : Nat) (nF x : Nat) = (dTwoF J k u x : Nat) := by
  rw [show dTwoF J k u x = 1000000000*(400*k+4000*u)+2000000*(mF J x*(k*1000+3*(u*nF x)))+a2F (mF J x)*((k*1000+u*nF x)*nF x) from rfl]
  unfold dTwo; rw [a2_cast]; unfold y2 y1 y0; push_cast; ring
theorem three_cast (J k u x : Nat) : dThree k u (mF J x : Nat) (nF x : Nat) = (dThreeF J k u x : Nat) := by
  rw [show dThreeF J k u x = 1200000000000000*u+3000000000*(mF J x*(400*k+4000*u))+3000000*(a2F (mF J x)*(k*1000+3*(u*nF x)))+a3F (mF J x)*((k*1000+u*nF x)*nF x) from rfl]
  unfold dThree; rw [a2_cast,a3_cast]; unfold y3 y2 y1 y0; push_cast; ring
/-- outside the patch both numbers vanish; inside, the knot is on the left within 5000 -/
def Flag (k u x : Nat) : Prop := (k = 0 ∧ u = 0) ∨ (80 ≤ x ∧ x ≤ 280)
theorem p0_cast {k u : Nat} (hf : Flag k u x) (hz : z = ((x:Int)-280)*25) : p0 k u z = (p0F k u x : Nat) := by
  rw [show p0F k u x = (25*ab 280 x)*((5000-25*ab 280 x)*(1000*k+u*(25*ab 280 x))) from rfl]
  unfold p0
  rcases hf with ⟨rfl,rfl⟩ | ⟨h,h'⟩
  · push_cast; ring
  · have e : z = -(25*(ab 280 x : Nat) : Int) := by have := z_abs hz; omega
    have l : 25*ab 280 x ≤ 5000 := by have := ab_abs 280 x; omega
    rw [e]; push_cast [Nat.cast_sub l]; ring
theorem p1_cast {k u : Nat} (hf : Flag k u x) (hz : z = ((x:Int)-280)*25) :
    p1 k u z = (((50000*k+1875*(u*ab 280 x))*ab 280 x : Nat) : Int)-((5000000*k+250000*(u*ab 280 x) : Nat) : Int) := by
  unfold p1
  rcases hf with ⟨rfl,rfl⟩ | ⟨h,h'⟩
  · push_cast; ring
  · have e : z = -(25*(ab 280 x : Nat) : Int) := by have := z_abs hz; omega
    rw [e]; push_cast; ring
theorem polyA_cast {k u : Nat} (hf : Flag k u x) (hs : s = ((x:Int)-280-j)*25) (hz : z = ((x:Int)-280)*25) :
    polyA s k u z = ((xP (280+j) x : Nat) : Int)-((xN (280+j) k u x : Nat) : Int) := by
  have h2 := s_sq hs
  unfold polyA
  simp only [m_cast hs,n_cast hz,a4_cast,two_cast,p0_cast hf hz]
  rw [show xP (280+j) x = 16000000000000000*s2 (280+j) x from rfl,
    show xN (280+j) k u x = 16000000000000000000000+6400000000*p0F k u x+(5000000*a4F (mF (280+j) x)+5000*dTwoF (280+j) k u x) from rfl]
  push_cast
  linear_combination 16000000000000000*h2
theorem right_cast {t : Nat} {g : Int} (hs : s = ((x:Int)-280-j)*25) (hz : z = ((x:Int)-280)*25) :
    polyB s t 1 0 0 z g = ((yP (280+j) t x : Nat) : Int)-((yN (280+j) t x+rest (280+j) x : Nat) : Int) := by
  have h2 := s_sq hs
  have h1 := s_eq hs
  unfold polyB
  simp only [m_cast hs,n_cast hz,a4_cast,a3_cast]
  rw [show yP (280+j) t x = 32000000000000*(50000000*(280+j-x)+1000000*t) from rfl,
    show yN (280+j) t x = 32000000000000*(50000000*(x-(280+j))+t*s2 (280+j) x) from rfl,
    show rest (280+j) x = 30000000000*a3F (mF (280+j) x)+6000000*a4F (mF (280+j) x) from rfl]
  have t2 : dTwo 0 0 ((mF (280+j) x : Nat) : Int) ((nF x : Nat) : Int) = 0 := by unfold dTwo y0 y1 y2; ring
  have t3 : dThree 0 0 ((mF (280+j) x : Nat) : Int) ((nF x : Nat) : Int) = 0 := by unfold dThree y0 y1 y2 y3; ring
  rw [t2,t3]
  unfold p1 p0
  push_cast
  linear_combination (-32000000000000*(t:Int))*h2-64000000000000000000*h1
theorem left_cast {k u t g : Nat} (hf : Flag k u x) (hs : s = ((x:Int)-280-j)*25) (hz : z = ((x:Int)-280)*25) :
    polyB s t (-1) k u z g = ((zP (280+j) t g k u x : Nat) : Int)-((zN (280+j) t g k u x : Nat) : Int) := by
  have h2 := s_sq hs
  have h1 := s_eq hs
  unfold polyB
  simp only [m_cast hs,n_cast hz,a4_cast,a3_cast,two_cast,three_cast,p0_cast hf hz,p1_cast hf hz]
  rw [show zP (280+j) t g k u x = 32000000000000*(50000000*(x-(280+j))+t*s2 (280+j) x)+6400000000000*(5000000*k+250000*(u*ab 280 x))+6400000*((25*(x-(280+j))+g)*p0F k u x) from rfl,
    show zN (280+j) t g k u x = 32000000000000*(50000000*(280+j-x)+1000000*t)+6400000000000*((50000*k+1875*(u*ab 280 x))*ab 280 x)+6400000*((25*(280+j-x))*p0F k u x)+
      (30000000000*a3F (mF (280+j) x)+6000000*a4F (mF (280+j) x)+5*(dThreeF (280+j) k u x+g*dTwoF (280+j) k u x)) from rfl]
  push_cast
  linear_combination (32000000000000*(t:Int))*h2+(64000000000000000000+6400000*((p0F k u x : Nat) : Int))*h1
variable {h : Int}
theorem baseA_cast (hz : z = ((x:Int)-280)*25) :
    baseA h z = ((aP h.toNat (-h).toNat x : Nat) : Int)-((aN h.toNat (-h).toNat x : Nat) : Int) := by
  unfold baseA
  rw [n_cast hz,a3_cast]
  rw [show aP h.toNat (-h).toNat x = 800000000000000000*(h.toNat*(x-280)+(-h).toNat*(280-x)) from rfl,
    show aN h.toNat (-h).toNat x = 800000000000000000*(h.toNat*(280-x)+(-h).toNat*(x-280))+5000000*((h.toNat+(-h).toNat)*a3F (nF x)) from rfl]
  have e₁ : h = (h.toNat:Int)-(-h).toNat := by omega
  have e₂ : (h.natAbs:Int) = (h.toNat:Int)+(-h).toNat := by omega
  have e₃ : z = 25*(((x-280 : Nat) : Int)-((280-x : Nat) : Int)) := by omega
  rw [e₂,e₃]
  push_cast
  linear_combination (800000000000000000*(((x-280 : Nat) : Int)-((280-x : Nat) : Int)))*e₁
theorem baseB_right (hz : z = ((x:Int)-280)*25) :
    baseB 1 h z = ((64000000000000000000*(-h).toNat : Nat) : Int)-((64000000000000000000*h.toNat+bR h.toNat (-h).toNat x : Nat) : Int) := by
  unfold baseB
  rw [n_cast hz,a2_cast,show bR h.toNat (-h).toNat x = 10000000000*((h.toNat+(-h).toNat)*a2F (nF x)) from rfl]
  have e₁ : h = (h.toNat:Int)-(-h).toNat := by omega
  have e₂ : (h.natAbs:Int) = (h.toNat:Int)+(-h).toNat := by omega
  rw [e₂]
  push_cast
  linear_combination (-64000000000000000000)*e₁
theorem baseB_left (hz : z = ((x:Int)-280)*25) :
    baseB (-1) h z = ((64000000000000000000*h.toNat : Nat) : Int)-((64000000000000000000*(-h).toNat+bR h.toNat (-h).toNat x : Nat) : Int) := by
  unfold baseB
  rw [n_cast hz,a2_cast,show bR h.toNat (-h).toNat x = 10000000000*((h.toNat+(-h).toNat)*a2F (nF x)) from rfl]
  have e₁ : h = (h.toNat:Int)-(-h).toNat := by omega
  have e₂ : (h.natAbs:Int) = (h.toNat:Int)+(-h).toNat := by omega
  rw [e₂]
  push_cast
  linear_combination 64000000000000000000*e₁
end Knot
theorem weigh_pdf {i : Int} {n p q : Nat} {c : Int} (hi : i.natAbs = n) (hn : n < 300) (hc : c = (p:Int)-q) :
    weigh (downPdf i) (upPdf i) c = ((dg D n*(p-q) : Nat) : Int)-((dg U n*(q-p) : Nat) : Int) := by
  rw [down_eq hi hn,up_eq hi hn]; exact weigh_eq (dig_le hn) hc
section Bound
variable {c : Tune} {g k u j y l : Nat} (hy : y ≤ 560) (hj : j ≤ 19)
include hy hj
theorem bound_right : bound c g ((y:Int)-280) j 1 0 0 l = -((quF (Ap (280+j) c.eta.toNat (-c.eta).toNat 0 0 y) (An (280+j) c.eta.toNat (-c.eta).toNat 0 0 y)
    (Bp (280+j) (25*j) c.eta.toNat (-c.eta).toNat y) (Bn (280+j) (25*j) c.eta.toNat (-c.eta).toNat y) l : Nat) : Int) := by
  have hm : ((y:Int)-280-j).natAbs = ab (280+j) y := by have := ab_abs (280+j) y; omega
  have hn : ((y:Int)-280).natAbs = ab 280 y := by have := ab_abs 280 y; omega
  have hm' : ab (280+j) y < 300 := by have := ab_abs (280+j) y; omega
  have hn' : ab 280 y < 300 := by have := ab_abs 280 y; omega
  have pA : polyA (((y:Int)-280-j)*25) 0 0 (((y:Int)-280)*25) = ((xP (280+j) y : Nat) : Int)-((xN (280+j) 0 0 y : Nat) : Int) :=
    polyA_cast (k:=0) (u:=0) (.inl ⟨rfl,rfl⟩) rfl rfl
  unfold bound
  simp only
  rw [weigh_pdf hm hm' pA,weigh_pdf hn hn' (baseA_cast rfl),
    show ((j:Int)*25) = ((25*j : Nat) : Int) by push_cast; ring,
    weigh_pdf hm hm' (right_cast rfl rfl),weigh_pdf hn hn' (baseB_right rfl),← quad_eq]
  congr 1
  · rw [show Ap (280+j) c.eta.toNat (-c.eta).toNat 0 0 y = dg D (ab (280+j) y)*(xP (280+j) y-xN (280+j) 0 0 y)+
        dg D (ab 280 y)*(aP c.eta.toNat (-c.eta).toNat y-aN c.eta.toNat (-c.eta).toNat y) from rfl,
      show An (280+j) c.eta.toNat (-c.eta).toNat 0 0 y = dg U (ab (280+j) y)*(xN (280+j) 0 0 y-xP (280+j) y)+
        dg U (ab 280 y)*(aN c.eta.toNat (-c.eta).toNat y-aP c.eta.toNat (-c.eta).toNat y) from rfl,Nat.cast_add,Nat.cast_add]
    ring
  · rw [show Bp (280+j) (25*j) c.eta.toNat (-c.eta).toNat y = dg D (ab (280+j) y)*(yP (280+j) (25*j) y-(yN (280+j) (25*j) y+rest (280+j) y))+
        dg D (ab 280 y)*(64000000000000000000*(-c.eta).toNat-(64000000000000000000*c.eta.toNat+bR c.eta.toNat (-c.eta).toNat y)) from rfl,
      show Bn (280+j) (25*j) c.eta.toNat (-c.eta).toNat y = dg U (ab (280+j) y)*(yN (280+j) (25*j) y+rest (280+j) y-yP (280+j) (25*j) y)+
        dg U (ab 280 y)*(64000000000000000000*c.eta.toNat+bR c.eta.toNat (-c.eta).toNat y-64000000000000000000*(-c.eta).toNat) from rfl,Nat.cast_add,Nat.cast_add]
    ring
theorem bound_left (hf : Flag k u y) : bound c g ((y:Int)-280) j (-1) k u l = -((quF (Ap (280+j) c.eta.toNat (-c.eta).toNat k u y) (An (280+j) c.eta.toNat (-c.eta).toNat k u y)
    (Cp (280+j) (25*j) g c.eta.toNat (-c.eta).toNat k u y) (Cn (280+j) (25*j) g c.eta.toNat (-c.eta).toNat k u y) l : Nat) : Int) := by
  have hm : ((y:Int)-280-j).natAbs = ab (280+j) y := by have := ab_abs (280+j) y; omega
  have hn : ((y:Int)-280).natAbs = ab 280 y := by have := ab_abs 280 y; omega
  have hm' : ab (280+j) y < 300 := by have := ab_abs (280+j) y; omega
  have hn' : ab 280 y < 300 := by have := ab_abs 280 y; omega
  unfold bound
  simp only
  rw [weigh_pdf hm hm' (polyA_cast hf rfl rfl),weigh_pdf hn hn' (baseA_cast rfl),
    show ((j:Int)*25) = ((25*j : Nat) : Int) by push_cast; ring,
    weigh_pdf hm hm' (left_cast hf rfl rfl),weigh_pdf hn hn' (baseB_left rfl),← quad_eq]
  congr 1
  · rw [show Ap (280+j) c.eta.toNat (-c.eta).toNat k u y = dg D (ab (280+j) y)*(xP (280+j) y-xN (280+j) k u y)+
        dg D (ab 280 y)*(aP c.eta.toNat (-c.eta).toNat y-aN c.eta.toNat (-c.eta).toNat y) from rfl,
      show An (280+j) c.eta.toNat (-c.eta).toNat k u y = dg U (ab (280+j) y)*(xN (280+j) k u y-xP (280+j) y)+
        dg U (ab 280 y)*(aN c.eta.toNat (-c.eta).toNat y-aP c.eta.toNat (-c.eta).toNat y) from rfl,Nat.cast_add,Nat.cast_add]
    ring
  · rw [show Cp (280+j) (25*j) g c.eta.toNat (-c.eta).toNat k u y = dg D (ab (280+j) y)*(zP (280+j) (25*j) g k u y-zN (280+j) (25*j) g k u y)+
        dg D (ab 280 y)*(64000000000000000000*c.eta.toNat-(64000000000000000000*(-c.eta).toNat+bR c.eta.toNat (-c.eta).toNat y)) from rfl,
      show Cn (280+j) (25*j) g c.eta.toNat (-c.eta).toNat k u y = dg U (ab (280+j) y)*(zN (280+j) (25*j) g k u y-zP (280+j) (25*j) g k u y)+
        dg U (ab 280 y)*(64000000000000000000*(-c.eta).toNat+bR c.eta.toNat (-c.eta).toNat y-64000000000000000000*c.eta.toNat) from rfl,Nat.cast_add,Nat.cast_add]
    ring
end Bound
/-! ### Cells and the sum -/
theorem knot_eq {b : Region} {c : Tune} {H W j k u y x : Nat} {i : Int} (hb : 0 ≤ b.jump) (hy : y ≤ 560) (hj : j ≤ 19) (hf : Flag k u y)
    (hk : (if patch i then c.k else 0) = (k:Int)) (hu : (if patch i then c.u else 0) = (u:Int)) :
    knotCost b c i j ((y:Int)-280) (dg H x : Nat) (dg W x : Nat) =
      -((knot H W (280+j) (25*j) b.jump.toNat c.eta.toNat (-c.eta).toNat k u y x : Nat) : Int) := by
  unfold knotCost
  rw [hk,hu,show b.jump = (b.jump.toNat : Int) by omega,bound_right hy hj,bound_left hy hj hf]
  rw [show ((b.jump.toNat : Int)).toNat = b.jump.toNat by omega]
  unfold knot
  rw [mx_eq,Nat.cast_max,min_neg_neg]
theorem cell_eq {A : List Int} {b : Region} {c : Tune} {H W j k u x : Nat} (hb : 0 ≤ b.jump) (hj : j ≤ 19) (hx : x < 560)
    (hH : leadOK A H = true) (hW : rearOK b.jump b.q W = true)
    (h : ((80 ≤ x ∧ x < 280) ∧ (k:Int) = c.k ∧ (u:Int) = c.u) ∨ (¬(80 ≤ x ∧ x < 280) ∧ k = 0 ∧ u = 0)) :
    area A b c j x = -((cell H W (280+j) (25*j) b.jump.toNat c.eta.toNat (-c.eta).toNat k u x : Nat) : Int) := by
  have e₁ : lead A ((x:Int)-280) = (dg H x : Int) := of_decide_eq_true (of_range hH hx)
  have e₂ : rear b ((x:Int)-280) = (dg W x : Int) := of_decide_eq_true (of_range hW hx)
  have hk : (if patch ((x:Int)-280) then c.k else 0) = (k:Int) := by
    unfold patch
    rcases h with ⟨h,e,_⟩ | ⟨h,e,_⟩
    · rw [if_pos (decide_eq_true (by omega)),e]
    · rw [if_neg (by rw [decide_eq_true_eq]; omega),e]; rfl
  have hu : (if patch ((x:Int)-280) then c.u else 0) = (u:Int) := by
    unfold patch
    rcases h with ⟨h,_,e⟩ | ⟨h,_,e⟩
    · rw [if_pos (decide_eq_true (by omega)),e]
    · rw [if_neg (by rw [decide_eq_true_eq]; omega),e]; rfl
  have f₁ : Flag k u x := by rcases h with ⟨h,_⟩ | ⟨_,h⟩; exacts [.inr (by omega),.inl h]
  have f₂ : Flag k u (x+1) := by rcases h with ⟨h,_⟩ | ⟨_,h⟩; exacts [.inr (by omega),.inl h]
  unfold area
  simp only [Int.ofNat_eq_natCast]
  rw [e₁,e₂,knot_eq hb (by omega) hj f₁ hk hu,show (x:Int)-280+1 = ((x+1 : Nat) : Int)-280 by push_cast; ring,knot_eq hb (by omega) hj f₂ hk hu]
  rw [show cell H W (280+j) (25*j) b.jump.toNat c.eta.toNat (-c.eta).toNat k u x = knot H W (280+j) (25*j) b.jump.toNat c.eta.toNat (-c.eta).toNat k u x x+
    knot H W (280+j) (25*j) b.jump.toNat c.eta.toNat (-c.eta).toNat k u (x+1) x from rfl]
  push_cast; ring
theorem sum_eq {F : Nat → Int} {f : Nat → Nat} (a n : Nat) (h : ∀ x, a ≤ x → x < a+n → F x = -((f x : Nat) : Int)) :
    tile F a n = -((sum f a n : Nat) : Int) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [sum_succ]
    unfold tile at ih ⊢
    rw [List.range_succ,List.map_append,List.sum_append,ih fun x p q => h x p (by omega)]
    simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero]
    rw [h _ (by omega) (by omega)]; push_cast; ring
/-- The fast test implies the old one. -/
theorem valid_of {A : List Int} {b : Region} {c : Tune} {j : Nat} {v : Int} {H W : Nat} (hH : leadOK A H = true)
    (hW : rearOK b.jump b.q W = true) (h : test H W b c j v = true) : valid A b c j v = true := by
  unfold test at h
  rw [force_eq,decide_eq_true_eq] at h
  obtain ⟨hb,h₁,h₂,hk,hu,hj,h⟩ := h
  refine end_tile (y:=-((total H W (280+j) (25*j) b.jump.toNat c.eta.toNat (-c.eta).toNat c.k.toNat c.u.toNat : Nat) : Int)) ?_
    (decide_eq_true ⟨h₁,h₂,hk,hu,h⟩)
  rw [show (560:Nat) = 80+200+280 from rfl,← split_tile,← split_tile]
  rw [show total H W (280+j) (25*j) b.jump.toNat c.eta.toNat (-c.eta).toNat c.k.toNat c.u.toNat =
    sum (cell H W (280+j) (25*j) b.jump.toNat c.eta.toNat (-c.eta).toNat 0 0) 0 80+
    sum (cell H W (280+j) (25*j) b.jump.toNat c.eta.toNat (-c.eta).toNat c.k.toNat c.u.toNat) 80 200+
    sum (cell H W (280+j) (25*j) b.jump.toNat c.eta.toNat (-c.eta).toNat 0 0) 280 280 from rfl]
  rw [sum_eq 0 80 fun x p q => cell_eq (k:=0) (u:=0) hb hj (by omega) hH hW (.inr ⟨by omega,rfl,rfl⟩),
    sum_eq 80 200 fun x p q => cell_eq (k:=c.k.toNat) (u:=c.u.toNat) hb hj (by omega) hH hW (.inl ⟨by omega,by omega,by omega⟩),
    sum_eq (80+200) 280 fun x p q => cell_eq (k:=0) (u:=0) hb hj (by omega) hH hW (.inr ⟨by omega,rfl,rfl⟩)]
  push_cast; ring
/-- the statement for the packed table -/
theorem rear_any {g q a d : Int} {W : Nat} (h : rearOK g q W = true) : rearOK (Region.mk g q a d).jump (Region.mk g q a d).q W = true := h
end BW.Width
end
