/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.V14CP98Pure005

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 20000
set_option exponentiation.threshold 100000
/-! Fast forms of the exponential nodes of V14CP98Pure (Hot.block, Anchor.block, Polar.post, Bare/Wedge/Clip.passes). -/
namespace Wits.Gaussian.V14.FitPath.Fast98
noncomputable section
def both (a b : Bool) : Bool := Bool.rec false b a
def hH (a : Nat) : Nat := (Nat.add 1000000000000000000000000 (Nat.div (Nat.add (Nat.mul (Nat.add 1000000000000000000000000 (Nat.div (Nat.add (Nat.mul (Nat.add 1000000000000000000000000 (Nat.div (Nat.add (Nat.mul (Nat.add 1000000000000000000000000 (Nat.div (Nat.add (Nat.mul (Nat.add 1000000000000000000000000 (Nat.div (Nat.add (Nat.mul (Nat.add 1000000000000000000000000 (Nat.div (Nat.add (Nat.mul (Nat.add 1000000000000000000000000 (Nat.div (Nat.add (Nat.mul (Nat.add 1000000000000000000000000 (Nat.div (Nat.add (Nat.mul (Nat.add 1000000000000000000000000 (Nat.div (Nat.add (Nat.mul (Nat.add 1000000000000000000000000 (Nat.div (Nat.add (Nat.mul (Nat.add 1000000000000000000000000 (Nat.div (Nat.add (Nat.mul (Nat.add 1000000000000000000000000 (Nat.div (Nat.add (Nat.mul (Nat.add 1000000000000000000000000 (Nat.div (Nat.add (Nat.mul (Nat.add 1000000000000000000000000 (Nat.div (Nat.add (Nat.mul (Nat.add 1000000000000000000000000 (Nat.div (Nat.add (Nat.mul (Nat.add 1000000000000000000000000 (Nat.div (Nat.add (Nat.mul (Nat.add 1000000000000000000000000 (Nat.div (Nat.add (Nat.mul (Nat.add 1000000000000000000000000 (Nat.div (Nat.add (Nat.mul 2000000000000000000000000 a) 25401599999999) 25401600000000)) a) 23990399999999) 23990400000000)) a) 22579199999999) 22579200000000)) a) 21167999999999) 21168000000000)) a) 19756799999999) 19756800000000)) a) 18345599999999) 18345600000000)) a) 16934399999999) 16934400000000)) a) 15523199999999) 15523200000000)) a) 14111999999999) 14112000000000)) a) 12700799999999) 12700800000000)) a) 11289599999999) 11289600000000)) a) 9878399999999) 9878400000000)) a) 8467199999999) 8467200000000)) a) 7055999999999) 7056000000000)) a) 5644799999999) 5644800000000)) a) 4233599999999) 4233600000000)) a) 2822399999999) 2822400000000)) a) 1411199999999) 1411200000000))
def hA (a : Nat) : Nat := (Nat.add 1000000000000000000000000 (Nat.div (Nat.add (Nat.mul (Nat.add 1000000000000000000000000 (Nat.div (Nat.add (Nat.mul (Nat.add 1000000000000000000000000 (Nat.div (Nat.add (Nat.mul (Nat.add 1000000000000000000000000 (Nat.div (Nat.add (Nat.mul (Nat.add 1000000000000000000000000 (Nat.div (Nat.add (Nat.mul (Nat.add 1000000000000000000000000 (Nat.div (Nat.add (Nat.mul (Nat.add 1000000000000000000000000 (Nat.div (Nat.add (Nat.mul (Nat.add 1000000000000000000000000 (Nat.div (Nat.add (Nat.mul (Nat.add 1000000000000000000000000 (Nat.div (Nat.add (Nat.mul (Nat.add 1000000000000000000000000 (Nat.div (Nat.add (Nat.mul (Nat.add 1000000000000000000000000 (Nat.div (Nat.add (Nat.mul (Nat.add 1000000000000000000000000 (Nat.div (Nat.add (Nat.mul (Nat.add 1000000000000000000000000 (Nat.div (Nat.add (Nat.mul (Nat.add 1000000000000000000000000 (Nat.div (Nat.add (Nat.mul (Nat.add 1000000000000000000000000 (Nat.div (Nat.add (Nat.mul (Nat.add 1000000000000000000000000 (Nat.div (Nat.add (Nat.mul (Nat.add 1000000000000000000000000 (Nat.div (Nat.add (Nat.mul (Nat.add 1000000000000000000000000 (Nat.div (Nat.add (Nat.mul 2000000000000000000000000 a) 377487359999) 377487360000)) a) 356515839999) 356515840000)) a) 335544319999) 335544320000)) a) 314572799999) 314572800000)) a) 293601279999) 293601280000)) a) 272629759999) 272629760000)) a) 251658239999) 251658240000)) a) 230686719999) 230686720000)) a) 209715199999) 209715200000)) a) 188743679999) 188743680000)) a) 167772159999) 167772160000)) a) 146800639999) 146800640000)) a) 125829119999) 125829120000)) a) 104857599999) 104857600000)) a) 83886079999) 83886080000)) a) 62914559999) 62914560000)) a) 41943039999) 41943040000)) a) 20971519999) 20971520000))
def hP (a : Nat) : Nat := (Nat.add 1000000000000000000000000 (Nat.succ (Nat.div (Nat.add (Nat.mul (Nat.add 1000000000000000000000000 (Nat.succ (Nat.div (Nat.add (Nat.mul (Nat.add 1000000000000000000000000 (Nat.succ (Nat.div (Nat.add (Nat.mul (Nat.add 1000000000000000000000000 (Nat.succ (Nat.div (Nat.add (Nat.mul (Nat.add 1000000000000000000000000 (Nat.succ (Nat.div (Nat.add (Nat.mul (Nat.add 1000000000000000000000000 (Nat.succ (Nat.div (Nat.add (Nat.mul (Nat.add 1000000000000000000000000 (Nat.succ (Nat.div (Nat.add (Nat.mul (Nat.add 1000000000000000000000000 (Nat.succ (Nat.div (Nat.add (Nat.mul (Nat.add 1000000000000000000000000 (Nat.succ (Nat.div (Nat.add (Nat.mul (Nat.add 1000000000000000000000000 (Nat.succ (Nat.div (Nat.add (Nat.mul (Nat.add 1000000000000000000000000 (Nat.succ (Nat.div (Nat.add (Nat.mul (Nat.add 1000000000000000000000000 (Nat.succ (Nat.div (Nat.add (Nat.mul (Nat.add 1000000000000000000000000 (Nat.succ (Nat.div (Nat.add (Nat.mul (Nat.add 1000000000000000000000000 (Nat.succ (Nat.div (Nat.add (Nat.mul (Nat.add 1000000000000000000000000 (Nat.succ (Nat.div (Nat.add (Nat.mul (Nat.add 1000000000000000000000000 (Nat.succ (Nat.div (Nat.add (Nat.mul (Nat.add 1000000000000000000000000 (Nat.succ (Nat.div (Nat.add (Nat.mul (Nat.add 1000000000000000000000000 (Nat.succ (Nat.div (Nat.add (Nat.mul 2000000000000000000000000 a) 25401599999999) 25401600000000))) a) 23990399999999) 23990400000000))) a) 22579199999999) 22579200000000))) a) 21167999999999) 21168000000000))) a) 19756799999999) 19756800000000))) a) 18345599999999) 18345600000000))) a) 16934399999999) 16934400000000))) a) 15523199999999) 15523200000000))) a) 14111999999999) 14112000000000))) a) 12700799999999) 12700800000000))) a) 11289599999999) 11289600000000))) a) 9878399999999) 9878400000000))) a) 8467199999999) 8467200000000))) a) 7055999999999) 7056000000000))) a) 5644799999999) 5644800000000))) a) 4233599999999) 4233600000000))) a) 2822399999999) 2822400000000))) a) 1411199999999) 1411200000000)))
def sq (n : Nat) : Nat := Nat.div (Nat.add (Nat.mul n n) 999999999999999999999999) 1000000000000000000000000
def sqP (n : Nat) : Nat := Nat.succ (sq n)
def six (n : Nat) : Nat := sq (sq (sq (sq (sq (sq n)))))
def sixP (n : Nat) : Nat := sqP (sqP (sqP (sqP (sqP (sqP n)))))
def nodeF (s i : Nat) : Nat := six (hH (Nat.mul (Nat.mul (Nat.mul s s) i) i))
def nodeA (s i : Nat) : Nat := six (hA (Nat.mul (Nat.mul (Nat.mul s s) i) i))
def nodeP (s i : Nat) : Nat := sixP (hP (Nat.mul (Nat.mul (Nat.mul s s) i) i))
def upF (n b : Nat) : Nat := Nat.div (Nat.sub (Nat.add n b) 1) b
def maxF (a b : Nat) : Nat := Nat.add a (Nat.sub b a)
def hunX (a b c d e x : Nat) : Nat :=
  Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec 10 27 (Nat.ble e x)) 52 (Nat.ble d x)) 76 (Nat.ble c x)) 95 (Nat.ble b x)) 100 (Nat.ble a x)
def hunF (s i : Nat) : Nat := hunX 1176000 1092000 1008000 945000 840000 (Nat.mul (Nat.mul 4 (Nat.sub s 1)) i)
def hunA (s i : Nat) : Nat := hunX 143360 133120 122880 115200 102400 (Nat.mul (Nat.mul 4 (Nat.sub s 1)) i)
/-! Hot -/
def denX (x : Nat) : Nat := Nat.mul 5000 (Nat.mul x x)
def denF (s : Nat) : Nat := denX (Nat.mul (Nat.mul (Nat.mul 25 (Nat.sub s 1)) (Nat.succ s)) 17640000)
def numX (s p m : Nat) : Nat := maxF (Nat.mul (Nat.mul 1875 p) 17640000)
  (Nat.sub (Nat.mul (Nat.mul (Nat.mul p p) (Nat.mul m m)) (Nat.sub s 1)) (Nat.mul 33075000000 (Nat.sub s 1)))
def numF (s i : Nat) : Nat := numX s (Nat.succ s) (maxF (Nat.succ i) (Nat.sub 4200 i))
def facX (d n : Nat) : Nat := Nat.div (Nat.mul 1000000000000000000000000 (Nat.sub d (Nat.mul n n))) d
def facF (s i : Nat) : Nat := facX (denF s) (numF s i)
def bothX (a b g q : Nat) : Nat :=
  Nat.add (Nat.div (Nat.mul g q) (Nat.add (Nat.mul a q) (Nat.mul 65536 b))) (Nat.div (Nat.mul g q) (Nat.add (Nat.mul b q) (Nat.mul 65536 a)))
def rowG (j a b g : Nat) : Nat :=
  Nat.add (Nat.add (bothX a b g (Nat.mul j j)) (Nat.mul 1606938044258990275541962092341162602522202993782792835301376 (bothX a b g (Nat.mul (Nat.succ j) (Nat.succ j)))))
    (Nat.mul 2582249878086908589655919172003011874329705792829223512830659356540647622016841194629645353280137831435903171972747493376 (bothX a b g 65536))
def rowF (s j i v w v' w' : Nat) : Nat :=
  rowG j (upF (Nat.mul (Nat.add v' v) 50) (hunF s i)) (upF (Nat.mul (Nat.add w w') 50) (hunF s (Nat.sub 4199 i))) (Nat.mul 1000000000000000000000000 (facF s i))
/-- from above; `v = node (n+k)`, `w = node (4200-(n+k))` of the next index -/
def blockF (s j n k : Nat) : Nat → Nat → Nat :=
  Nat.rec (fun _ _ => 0) (fun k ih v w => Nat.add (rowF s j (Nat.add n k) v w (nodeF s (Nat.add n k)) (nodeF s (Nat.sub 4200 (Nat.add n k))))
    (ih (nodeF s (Nat.add n k)) (nodeF s (Nat.sub 4200 (Nat.add n k))))) k
/-! Anchor -/
def cube (x : Nat) : Nat := Nat.mul (Nat.mul x x) x
def fexA (s m : Nat) : Nat :=
  Bool.rec (Nat.div (Nat.mul 1000000000000000000000000000000000000000000000000 (cube (Nat.succ s))) (Nat.mul (six (hA (Nat.mul (Nat.mul (Nat.succ (Nat.mul 2 s)) m) m))) (cube s)))
    (Nat.div (Nat.mul 1000000000000000000000000 (cube (Nat.sub s 1))) (cube s))
    (Nat.ble (Nat.div (Nat.mul 1000000000000000000000000 (cube (Nat.sub s 1))) (cube s))
      (Nat.div (Nat.mul 1000000000000000000000000000000000000000000000000 (cube (Nat.succ s))) (Nat.mul (six (hA (Nat.mul (Nat.mul (Nat.succ (Nat.mul 2 s)) m) m))) (cube s))))
def cellF (a b g q : Nat) : Nat := Nat.div (Nat.mul g q) (Nat.add (Nat.mul a q) (Nat.mul 4096 b))
def wordF (a b g j m : Nat) : Nat := Nat.rec 0 (fun n v => Nat.add (Nat.mul v 6277101735386680763835789423207666416102355444464034512896)
  (cellF a b g (Nat.mul (Nat.add j n) (Nat.add j n)))) m
def layF (s j m i v w v' w' : Nat) : Nat :=
  wordF (upF (Nat.mul (Nat.add v' v) 50) (hunA s i)) (Nat.div (Nat.succ (Nat.add w w')) 2) (Nat.mul 1000000000000000000000000 (fexA s (maxF (Nat.succ i) (Nat.sub 512 i)))) j m
def blockA (s j m p k : Nat) : Nat → Nat → Nat :=
  Nat.rec (fun _ _ => 0) (fun k ih v w => Nat.add (layF s j m (Nat.add p k) v w (nodeA s (Nat.add p k)) (nodeA s (Nat.sub 512 (Nat.add p k))))
    (ih (nodeA s (Nat.add p k)) (nodeA s (Nat.sub 512 (Nat.add p k))))) k
/-! Polar -/
def angF (a b g q : Nat) : Nat := Nat.sub (Nat.div (Nat.mul 2 (Nat.mul g q)) (Nat.add (Nat.mul a q) (Nat.mul 65536 b))) 1
def prcF (a b g j : Nat) : Nat := Nat.add (angF a b g (Nat.mul j j)) (angF b a g (Nat.mul j j))
def codF (a b g m : Nat) : Nat → Nat :=
  Nat.rec (fun _ => 0) (fun _ ih c => Nat.add (prcF a b g (Nat.succ (Nat.land c 255)))
    (Nat.mul 1606938044258990275541962092341162602522202993782792835301376 (ih (Nat.shiftRight c 8)))) m
def capF (v w h : Nat) : Nat := Nat.add (upF (Nat.mul (Nat.add v w) 100) h) 2
/-- piece from `p` to `r = p+n` -/
def pieF (s c m p n r : Nat) : Nat :=
  Nat.mul n (codF (capF (nodeP s p) (nodeP s r) (hunF s p)) (capF (nodeP s (Nat.sub 4200 r)) (nodeP s (Nat.sub 4200 p)) (hunF s (Nat.sub 4200 r)))
    (Nat.mul 1000000000000000000000000 (facF s p)) m c)
def batF (s c m k : Nat) : Nat → Nat → Nat :=
  Nat.rec (fun _ _ => 0) (fun _ ih p w => Nat.add (pieF s c m p (Nat.land w 255) (Nat.add p (Nat.land w 255)))
    (ih (Nat.add p (Nat.land w 255)) (Nat.shiftRight w 8))) k
def spaF (k : Nat) : Nat → Nat := Nat.rec (fun _ => 0) (fun _ ih w => Nat.add (Nat.land w 255) (ih (Nat.shiftRight w 8))) k
def postF (s c m p q w k x : Nat) : Bool :=
  both (both (Nat.ble q 4200) (Nat.ble (Nat.succ w) (Nat.pow 256 k))) (both (Nat.beq (Nat.add p (spaF k w)) q) (Nat.beq (batF s c m k p w) x))
/-! Bare, Wedge -/
def uppF (s n d : Nat) : Nat := upF (Nat.mul (Nat.mul 2 (nodeF s (Nat.add n d))) 50) (hunF s n)
def totB (s n : Nat) : Nat := Nat.rec 0 (fun t v => Nat.add v (Nat.div 980000000000000000000000000000000000000000000000
  (Nat.add (uppF s (Nat.mul 7 t) 7) (uppF s (Nat.sub (Nat.sub 4200 (Nat.mul 7 t)) 7) 7)))) n
def totW (s n : Nat) : Nat := Nat.rec 0 (fun t v => Nat.add v (Nat.div 980000000000000000000000000000000000000000000000
  (Nat.add (uppF s (Nat.mul 42 t) 42) (Nat.mul 16 (uppF s (Nat.sub (Nat.sub 4200 (Nat.mul 42 t)) 42) 42))))) n
def priF (s k v : Nat) : Nat := Nat.mul (Nat.mul 3989422804014300000000 (cube s)) (Nat.mul k v)
def pasB (s a : Nat) : Bool := Nat.ble (Nat.mul (Nat.succ (Nat.mul 74752 a)) 6562500000000000000000000000000000000000000000) (priF s 14 (totB s 300))
def pasW (s : Nat) : Bool := Nat.ble (Nat.mul (Nat.succ (Nat.mul 4096 (Wedge.coupon s))) 6562500000000000000000000000000000000000000000) (priF s 42 (totW s 100))
/-! Curve -/
def lowF (a b k n : Nat) : Nat := Nat.div (Nat.mul (Nat.mul 2 (nodeF a n)) 50) (hunF b (Nat.add n k))
def higF (a b k n : Nat) : Nat := upF (Nat.mul (Nat.mul 2 (nodeF b (Nat.add n k))) 50) (hunF a n)
def cubF (c1 c2 c3 c4 x y : Nat) : Nat :=
  Nat.add (Nat.add (Nat.add (Nat.mul c1 (cube x)) (Nat.mul (Nat.mul c2 (Nat.mul x x)) y)) (Nat.mul (Nat.mul c3 x) (Nat.mul y y))) (Nat.mul c4 (cube y))
def resF (c1 c2 c3 c4 a b k n n' : Nat) : Nat :=
  Nat.div (Nat.mul (Nat.mul 980000000000000000000000000000000000000000000000000000000000 (lowF a b k n)) (Nat.mul 65536 (lowF a b k n')))
    (cubF c1 c2 c3 c4 (higF a b k n) (Nat.mul 65536 (higF a b k n')))
def totC (c1 c2 c3 c4 a b k n : Nat) : Nat := Nat.rec 0 (fun t v => Nat.add v (resF c1 c2 c3 c4 a b k (Nat.mul k t) (Nat.sub (Nat.sub 4200 (Nat.mul k t)) k))) n
def pasC (c1 c2 c3 c4 a b k n : Nat) : Bool :=
  Nat.ble (Nat.add 6562500000000000000000000000000000000000000000 (Nat.mul 31915382432114400000000000000 4200)) (priF a k (totC c1 c2 c3 c4 a b k n))
end
/-! ### Equality -/
theorem land_mask (x n : Nat) : x &&& (2^n-1) = x % 2^n := Nat.and_two_pow_sub_one_eq_mod x n
theorem ble_iff {a b : Nat} : Nat.ble a b = true ↔ a ≤ b := by rw [Nat.ble_eq]
theorem beq_iff {a b : Nat} : Nat.beq a b = true ↔ a = b := by rw [Nat.beq_eq]
theorem both_iff {a b : Bool} : both a b = true ↔ a = true ∧ b = true := by cases a <;> cases b <;> simp [both]
theorem maxF_eq (a b : Nat) : maxF a b = max a b := by show a+(b-a) = _; omega
theorem st_eq {v a b j j' B B' : Nat} (h : v = Bare.horner a b j) (hB : b*(18-j) = B) (hB' : B = B'+1) (hj : j+1 = j') :
    Nat.add 1000000000000000000000000 (Nat.div (Nat.add (Nat.mul v a) B') B) = Bare.horner a b j' := by
  subst h hj
  show _ = Bare.unit + Bare.up (Bare.horner a b j*a) (b*(18-j))
  rw [hB,hB']
  generalize Bare.horner a b j = v
  rfl
theorem stP_eq {v a b j j' B B' : Nat} (h : v = Affine.Polar.polynomial a b j) (hB : b*(18-j) = B) (hB' : B = B'+1) (hj : j+1 = j') :
    Nat.add 1000000000000000000000000 (Nat.succ (Nat.div (Nat.add (Nat.mul v a) B') B)) = Affine.Polar.polynomial a b j' := by
  subst h hj
  show _ = Bare.unit + (Bare.up (Affine.Polar.polynomial a b j*a) (b*(18-j))+1)
  rw [hB,hB']
  generalize Affine.Polar.polynomial a b j = v
  rfl
theorem hH_eq (a : Nat) : hH a = Bare.horner a 1411200000000 18 := (st_eq (j := 17) (j' := 18) (B := 1411200000000) (B' := 1411199999999) (st_eq (j := 16) (j' := 17) (B := 2822400000000) (B' := 2822399999999) (st_eq (j := 15) (j' := 16) (B := 4233600000000) (B' := 4233599999999) (st_eq (j := 14) (j' := 15) (B := 5644800000000) (B' := 5644799999999) (st_eq (j := 13) (j' := 14) (B := 7056000000000) (B' := 7055999999999) (st_eq (j := 12) (j' := 13) (B := 8467200000000) (B' := 8467199999999) (st_eq (j := 11) (j' := 12) (B := 9878400000000) (B' := 9878399999999) (st_eq (j := 10) (j' := 11) (B := 11289600000000) (B' := 11289599999999) (st_eq (j := 9) (j' := 10) (B := 12700800000000) (B' := 12700799999999) (st_eq (j := 8) (j' := 9) (B := 14112000000000) (B' := 14111999999999) (st_eq (j := 7) (j' := 8) (B := 15523200000000) (B' := 15523199999999) (st_eq (j := 6) (j' := 7) (B := 16934400000000) (B' := 16934399999999) (st_eq (j := 5) (j' := 6) (B := 18345600000000) (B' := 18345599999999) (st_eq (j := 4) (j' := 5) (B := 19756800000000) (B' := 19756799999999) (st_eq (j := 3) (j' := 4) (B := 21168000000000) (B' := 21167999999999) (st_eq (j := 2) (j' := 3) (B := 22579200000000) (B' := 22579199999999) (st_eq (j := 1) (j' := 2) (B := 23990400000000) (B' := 23990399999999) (st_eq (j := 0) (j' := 1) (B := 25401600000000) (B' := 25401599999999) (rfl : 2000000000000000000000000 = Bare.horner a 1411200000000 0) rfl rfl rfl) rfl rfl rfl) rfl rfl rfl) rfl rfl rfl) rfl rfl rfl) rfl rfl rfl) rfl rfl rfl) rfl rfl rfl) rfl rfl rfl) rfl rfl rfl) rfl rfl rfl) rfl rfl rfl) rfl rfl rfl) rfl rfl rfl) rfl rfl rfl) rfl rfl rfl) rfl rfl rfl) rfl rfl rfl)
theorem hA_eq (a : Nat) : hA a = Bare.horner a 20971520000 18 := (st_eq (j := 17) (j' := 18) (B := 20971520000) (B' := 20971519999) (st_eq (j := 16) (j' := 17) (B := 41943040000) (B' := 41943039999) (st_eq (j := 15) (j' := 16) (B := 62914560000) (B' := 62914559999) (st_eq (j := 14) (j' := 15) (B := 83886080000) (B' := 83886079999) (st_eq (j := 13) (j' := 14) (B := 104857600000) (B' := 104857599999) (st_eq (j := 12) (j' := 13) (B := 125829120000) (B' := 125829119999) (st_eq (j := 11) (j' := 12) (B := 146800640000) (B' := 146800639999) (st_eq (j := 10) (j' := 11) (B := 167772160000) (B' := 167772159999) (st_eq (j := 9) (j' := 10) (B := 188743680000) (B' := 188743679999) (st_eq (j := 8) (j' := 9) (B := 209715200000) (B' := 209715199999) (st_eq (j := 7) (j' := 8) (B := 230686720000) (B' := 230686719999) (st_eq (j := 6) (j' := 7) (B := 251658240000) (B' := 251658239999) (st_eq (j := 5) (j' := 6) (B := 272629760000) (B' := 272629759999) (st_eq (j := 4) (j' := 5) (B := 293601280000) (B' := 293601279999) (st_eq (j := 3) (j' := 4) (B := 314572800000) (B' := 314572799999) (st_eq (j := 2) (j' := 3) (B := 335544320000) (B' := 335544319999) (st_eq (j := 1) (j' := 2) (B := 356515840000) (B' := 356515839999) (st_eq (j := 0) (j' := 1) (B := 377487360000) (B' := 377487359999) (rfl : 2000000000000000000000000 = Bare.horner a 20971520000 0) rfl rfl rfl) rfl rfl rfl) rfl rfl rfl) rfl rfl rfl) rfl rfl rfl) rfl rfl rfl) rfl rfl rfl) rfl rfl rfl) rfl rfl rfl) rfl rfl rfl) rfl rfl rfl) rfl rfl rfl) rfl rfl rfl) rfl rfl rfl) rfl rfl rfl) rfl rfl rfl) rfl rfl rfl) rfl rfl rfl)
theorem hP_eq (a : Nat) : hP a = Affine.Polar.polynomial a 1411200000000 18 := (stP_eq (j := 17) (j' := 18) (B := 1411200000000) (B' := 1411199999999) (stP_eq (j := 16) (j' := 17) (B := 2822400000000) (B' := 2822399999999) (stP_eq (j := 15) (j' := 16) (B := 4233600000000) (B' := 4233599999999) (stP_eq (j := 14) (j' := 15) (B := 5644800000000) (B' := 5644799999999) (stP_eq (j := 13) (j' := 14) (B := 7056000000000) (B' := 7055999999999) (stP_eq (j := 12) (j' := 13) (B := 8467200000000) (B' := 8467199999999) (stP_eq (j := 11) (j' := 12) (B := 9878400000000) (B' := 9878399999999) (stP_eq (j := 10) (j' := 11) (B := 11289600000000) (B' := 11289599999999) (stP_eq (j := 9) (j' := 10) (B := 12700800000000) (B' := 12700799999999) (stP_eq (j := 8) (j' := 9) (B := 14112000000000) (B' := 14111999999999) (stP_eq (j := 7) (j' := 8) (B := 15523200000000) (B' := 15523199999999) (stP_eq (j := 6) (j' := 7) (B := 16934400000000) (B' := 16934399999999) (stP_eq (j := 5) (j' := 6) (B := 18345600000000) (B' := 18345599999999) (stP_eq (j := 4) (j' := 5) (B := 19756800000000) (B' := 19756799999999) (stP_eq (j := 3) (j' := 4) (B := 21168000000000) (B' := 21167999999999) (stP_eq (j := 2) (j' := 3) (B := 22579200000000) (B' := 22579199999999) (stP_eq (j := 1) (j' := 2) (B := 23990400000000) (B' := 23990399999999) (stP_eq (j := 0) (j' := 1) (B := 25401600000000) (B' := 25401599999999) (rfl : 2000000000000000000000000 = Affine.Polar.polynomial a 1411200000000 0) rfl rfl rfl) rfl rfl rfl) rfl rfl rfl) rfl rfl rfl) rfl rfl rfl) rfl rfl rfl) rfl rfl rfl) rfl rfl rfl) rfl rfl rfl) rfl rfl rfl) rfl rfl rfl) rfl rfl rfl) rfl rfl rfl) rfl rfl rfl) rfl rfl rfl) rfl rfl rfl) rfl rfl rfl) rfl rfl rfl)
theorem sq_eq (n : Nat) : sq n = Bare.up (n*n) Bare.unit := by
  show (n*n+999999999999999999999999)/1000000000000000000000000 = (n*n+Bare.unit-1)/Bare.unit
  rw [show Bare.unit = 1000000000000000000000000 from rfl]
  generalize n*n = x
  exact congrArg (· / 1000000000000000000000000) (by omega)
theorem pw {n v j j' : Nat} (h : v = Bare.power n j) (hj : j+1 = j') : sq v = Bare.power n j' := by
  subst h hj; exact sq_eq _
theorem pwP {n v j j' : Nat} (h : v = Affine.Polar.squareUp n j) (hj : j+1 = j') : sqP v = Affine.Polar.squareUp n j' := by
  subst h hj; exact congrArg Nat.succ (sq_eq _)
theorem six_eq (n : Nat) : six n = Bare.power n 6 :=
  pw (j := 5) (pw (j := 4) (pw (j := 3) (pw (j := 2) (pw (j := 1) (pw (j := 0) (rfl : n = Bare.power n 0) rfl) rfl) rfl) rfl) rfl) rfl
theorem sixP_eq (n : Nat) : sixP n = Affine.Polar.squareUp n 6 :=
  pwP (j := 5) (pwP (j := 4) (pwP (j := 3) (pwP (j := 2) (pwP (j := 1) (pwP (j := 0) (rfl : n = Affine.Polar.squareUp n 0) rfl) rfl) rfl) rfl) rfl) rfl
theorem upF_eq (n b : Nat) : upF n b = Bare.up n b := rfl
theorem half_eq (x y : Nat) : Nat.div (Nat.succ (Nat.add x y)) 2 = Bare.up (x+y) 2 := rfl
theorem node_eq (s i : Nat) : nodeF s i = Bare.node s i := by
  unfold nodeF; rw [six_eq,hH_eq]; rfl
theorem nodeP_eq (s i : Nat) : nodeP s i = Affine.Polar.bound s i := by
  unfold nodeP; rw [sixP_eq,hP_eq]; rfl
theorem rec_ble {α : Type} (a b : Nat) (x y : α) : (Bool.rec y x (Nat.ble a b) : α) = if a ≤ b then x else y := by
  by_cases h : a ≤ b
  · rw [if_pos h,ble_iff.mpr h]
  · rw [if_neg h,show Nat.ble a b = false from by rw [Bool.eq_false_iff]; exact fun k => h (ble_iff.mp k)]
theorem hun_eq (s i : Nat) : hunF s i = Bare.hundred s i := by
  unfold hunF hunX; simp only [rec_ble]; rfl
theorem den_eq (s : Nat) : denF s = Hot.denominator s := by
  unfold denF denX Hot.denominator; rw [Nat.pow_two]; rfl
theorem num_eq (s i : Nat) : numF s i = Hot.numerator s i := by
  unfold numF numX Hot.numerator
  rw [maxF_eq,maxF_eq,Nat.pow_two (s+1),Nat.pow_two (max (i+1) (4200-i))]
  rfl
theorem fac_eq (s i : Nat) : facF s i = Hot.factor s i := by
  unfold facF facX Hot.factor
  rw [den_eq,num_eq,Nat.pow_two]
  rfl
theorem both_eq (a b f j : Nat) : bothX a b (Nat.mul 1000000000000000000000000 f) (Nat.mul j j) = Hot.both a b f j := rfl
theorem rowG_eq (j a b f : Nat) : rowG j a b (Nat.mul 1000000000000000000000000 f) = Hot.pack (Hot.both a b f j) (Hot.both a b f (j+1)) (Hot.both a b f 256) := by
  unfold rowG
  rw [show (65536 : Nat) = Nat.mul 256 256 from rfl,both_eq,both_eq,both_eq]
  rfl
theorem row_eq {s j i : Nat} (h : i < 4200) : rowF s j i (nodeF s (i+1)) (nodeF s (4200-(i+1))) (nodeF s i) (nodeF s (4200-i)) = Hot.row s j i := by
  unfold rowF Hot.row
  simp only [node_eq,hun_eq,fac_eq]
  rw [rowG_eq]
  unfold Hot.cost
  rw [show 4200-1-i+1 = 4200-i by omega,show 4200-(i+1) = 4200-1-i by omega]
  rfl
theorem block_eq {s j n : Nat} (k : Nat) (h : n+k ≤ 4200) : blockF s j n k (nodeF s (n+k)) (nodeF s (4200-(n+k))) = Hot.block s j n k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    unfold Hot.block
    rw [← ih (by omega),← row_eq (i := n+k) (by omega)]
    exact Nat.add_comm _ _
/-- `Hot.block` from the fast test. -/
theorem hot_of {s j n k x : Nat} (h : both (Nat.ble (Nat.add n k) 4200) (Nat.beq (blockF s j n k (nodeF s (Nat.add n k)) (nodeF s (Nat.sub 4200 (Nat.add n k)))) x) = true) :
    Hot.block s j n k = x := by
  rw [both_iff,ble_iff,beq_iff] at h
  exact (block_eq k h.1).symm.trans h.2
theorem cube_eq (x : Nat) : cube x = x^3 := by unfold cube; rw [Nat.pow_succ,Nat.pow_two]; rfl
open Affine
theorem byte (w : Nat) : Nat.land w 255 = w%256 := land_mask w 8
theorem shift8 (w : Nat) : Nat.shiftRight w 8 = w/256 := Nat.shiftRight_eq_div_pow w 8
theorem price_eq (a b f j : Nat) : prcF a b (Nat.mul 1000000000000000000000000 f) j = Polar.price a b f j := rfl
theorem code_eq (a b f m : Nat) : ∀ c, codF a b (Nat.mul 1000000000000000000000000 f) m c = Polar.code a b f c m := by
  induction m with
  | zero => intro c; rfl
  | succ m ih =>
    intro c
    unfold Polar.code Polar.angleAt
    rw [← ih,← shift8,← byte,← price_eq]
    rfl
theorem piece_eq {s c m p n : Nat} (h : p+n ≤ 4200) : pieF s c m p n (Nat.add p n) = Polar.piece s c m p n := by
  unfold pieF Polar.piece capF Polar.cap
  simp only [nodeP_eq,hun_eq,fac_eq]
  rw [code_eq,show Nat.sub 4200 (Nat.add p n) = 4200-p-n by show 4200-(p+n) = _; omega,show Nat.sub 4200 p = 4200-p-n+n by show 4200-p = _; omega]
  rfl
theorem span_eq (k : Nat) : ∀ w, spaF k w = Polar.span w k := by
  induction k with
  | zero => intro w; rfl
  | succ k ih => intro w; unfold Polar.span; rw [← ih,← shift8,← byte]; rfl
theorem batch_eq (s c m k : Nat) : ∀ p w, p+Polar.span w k ≤ 4200 → batF s c m k p w = Polar.batch s c m p w k := by
  induction k with
  | zero => intro p w _; rfl
  | succ k ih =>
    intro p w h
    unfold Polar.span at h
    unfold Polar.batch
    rw [← ih (p+w%256) (w/256) (by omega),← piece_eq (by omega),← shift8,← byte]
    rfl
/-- `post` from the fast test. -/
theorem post_of {s c m p q w k x : Nat} (h : postF s c m p q w k x = true) : Polar.post s c m p q w k x = true := by
  unfold postF at h
  simp only [both_iff,ble_iff,beq_iff,span_eq] at h
  obtain ⟨⟨a,b⟩,c₁,d⟩ := h
  replace c₁ : p+Polar.span w k = q := c₁
  rw [batch_eq _ _ _ _ _ _ (by omega)] at d
  exact decide_eq_true ⟨b,c₁,d⟩
theorem upp_eq (s n d : Nat) : uppF s n d = Bare.up (2*Bare.node s (n+d)*50) (Bare.hundred s n) := by
  unfold uppF; rw [node_eq,hun_eq]; rfl
theorem totB_eq (s n : Nat) : totB s n = Bare.total s n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    unfold Bare.total
    rw [← ih]
    show totB s n + Nat.div _ (Nat.add (uppF s (7*n) 7) (uppF s (4200-7*n-7) 7)) = _
    rw [upp_eq,upp_eq]
    rfl
theorem totW_eq (s n : Nat) : totW s n = Wedge.total s n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    unfold Wedge.total
    rw [← ih]
    show totW s n + Nat.div _ (Nat.add (uppF s (42*n) 42) (Nat.mul 16 (uppF s (4200-42*n-42) 42))) = _
    rw [upp_eq,upp_eq]
    rfl
theorem pri_eq (s k v : Nat) : priF s k v = 10^8*39894228040143*s^3*(k*v) := by unfold priF; rw [cube_eq]; rfl
theorem bare_of {s a : Nat} (h : pasB s a = true) : Bare.passes s a = true := by
  unfold pasB at h
  rw [ble_iff,pri_eq,totB_eq] at h
  exact decide_eq_true h
theorem wedge_of {s : Nat} (h : pasW s = true) : Wedge.passes s = true := by
  unfold pasW at h
  rw [ble_iff,pri_eq,totW_eq] at h
  exact decide_eq_true h
theorem low_eq (a b k n : Nat) : lowF a b k n = Curve.lower a b k n := by unfold lowF; rw [node_eq,hun_eq]; rfl
theorem hig_eq (a b k n : Nat) : higF a b k n = Curve.upper a b k n := by unfold higF; rw [node_eq,hun_eq]; rfl
theorem cub_eq (r : Fin 4) (x y : Nat) : cubF (Curve.m1 r) (Curve.m2 r) (Curve.m3 r) (Curve.m4 r) x y = Curve.Q r x y := by
  unfold cubF Curve.Q; rw [cube_eq,cube_eq,Nat.pow_two x,Nat.pow_two y]; rfl
theorem totC_eq (a b k n : Nat) (r : Fin 4) : totC (Curve.m1 r) (Curve.m2 r) (Curve.m3 r) (Curve.m4 r) a b k n = Curve.total a b k r n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    unfold Curve.total
    rw [← ih]
    show totC _ _ _ _ a b k n + resF _ _ _ _ a b k (k*n) (4200-k*n-k) = _
    unfold resF
    rw [cub_eq,low_eq,low_eq,hig_eq,hig_eq]
    rfl
theorem curve_of {a b k n : Nat} {r : Fin 4} (h : pasC (Curve.m1 r) (Curve.m2 r) (Curve.m3 r) (Curve.m4 r) a b k n = true) : Curve.passes a b k r n = true := by
  unfold pasC at h
  rw [ble_iff,pri_eq,totC_eq] at h
  exact decide_eq_true h
end Wits.Gaussian.V14.FitPath.Fast98
