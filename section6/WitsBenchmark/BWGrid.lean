/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.BWDebitA
public import WitsBenchmark.CP85TallyTrialBins_M
public import Mathlib.Tactic.Ring

@[expose] public section

/-! Fast form of `GridBound.checkGrid`: the same integers with raw operations and shared parts. -/
set_option autoImplicit false
set_option maxRecDepth 100000
set_option exponentiation.threshold 100000
namespace BW.Grid
open Wits.Gaussian.Local.Low.GridBound
open BW BW.Debit
noncomputable section
theorem dv (a b : Nat) : Nat.div a b = a/b := rfl
theorem pw (a b : Nat) : Nat.pow a b = a^b := rfl
/-! constants -/
def bs : Nat := raw% 2*120000^2
def sc : Nat := 10000000000
def a1 : Nat := raw% 6*(8*(2*120000^2))^3
def a2 : Nat := raw% 3*(8*(2*120000^2))
def a3 : Nat := raw% 6*(8*(2*120000^2))^2
def a4 : Nat := raw% 2*(8*(2*120000^2))
def un : Nat := raw% (6*(8*(2*120000^2))^3)^8
def ou : Nat := raw% (12*(8*(2*120000^2))^4)^8
def bu : Nat := raw% (2*120000^2)*(6*(8*(2*120000^2))^3)^8
def bc : Nat := raw% (2*120000^2)*10000000000
def h1 : Nat := raw% 6*(32*(2*120000^2))^3
def h2 : Nat := raw% 3*(32*(2*120000^2))
def h3 : Nat := raw% 6*(32*(2*120000^2))^2
def h0 : Nat := raw% 39895*10000000000*(6*(32*(2*120000^2))^3)^32
def tt : Nat := raw% 240000^2
def ff : Nat := raw% 120000^2*240000^2*100000000
theorem consts : (((bs = base ∧ sc = scale) ∧ (a1 = 6*arg^3 ∧ a2 = 3*arg)) ∧ ((a3 = 6*arg^2 ∧ a4 = 2*arg) ∧ (un = unit ∧ ou = overUnit))) ∧
   (((bu = base*unit ∧ bc = base*scale) ∧ (h1 = 6*(32*base)^3 ∧ h2 = 3*(32*base))) ∧ ((h3 = 6*(32*base)^2 ∧ h0 = 39895*scale*(6*(32*base)^3)^32) ∧ (tt = twice^2 ∧ ff = mesh^2*twice^2*(scale/100)))) := by decide +kernel
def cu (u : Nat) : Nat := force (raw% u*u) fun v => raw% a1+a2*v+(a3*u+v*u)
def rv (u : Nat) : Nat := force (raw% u*u) fun v => raw% a1+a2*v-(a3*u+v*u)
theorem cu_eq (u : Nat) : cu u = cubed arg u := by
  obtain ⟨⟨⟨_,e1,e2⟩,⟨e3,_⟩,_⟩,_⟩ := consts
  unfold cu; rw [fe]; simp only [Nat.mul_eq,Nat.add_eq]; rw [e1,e2,e3]
  unfold cubed cubeNum cubeOdd; generalize arg = m; ring
theorem rv_eq (u : Nat) : rv u = rev arg u := by
  obtain ⟨⟨⟨_,e1,e2⟩,⟨e3,_⟩,_⟩,_⟩ := consts
  unfold rv; rw [fe]; simp only [Nat.mul_eq,Nat.add_eq,Nat.sub_eq]; rw [e1,e2,e3]
  unfold rev cubeNum cubeOdd; generalize arg = m
  rw [show u*u*u = u^3 by ring,show u*u = u^2 by ring]
def fst (l r : Nat) : Nat := pick (Nat.ble l r) (pick (Nat.ble r l) sc (force (raw% r-l) fun u => raw% (un-(rv u)^8)*bc/(un*u)+1))
  (force (raw% l-r) fun u => raw% ((force (raw% u*u) fun v => raw% a4*cu u+v*v)^8-ou)*bc/(ou*u)+1)
theorem fst_eq (l r : Nat) : fst l r = first l r := by
  obtain ⟨⟨⟨⟨_,e0⟩,_⟩,⟨_,e4⟩,e5,e6⟩,⟨⟨_,e7⟩,_⟩,_⟩ := consts
  unfold fst; rw [fe,fe,fe,pick_ble,pick_ble,rv_eq,cu_eq]
  simp only [Nat.mul_eq,Nat.add_eq,Nat.sub_eq,dv,pw]
  rw [e0,e4,e5,e6,e7]
  unfold first before over
  generalize unit = U; generalize overUnit = V; generalize base = b; generalize scale = s; generalize arg = m
  (try dsimp only)
  rcases Nat.lt_trichotomy l r with h | h | h
  · rw [if_pos (by omega),if_neg (by omega),if_neg (by omega),if_pos h,Nat.mul_assoc _ b s]
  · rw [if_pos (by omega),if_pos (by omega),if_neg (by omega),if_neg (by omega)]
  · rw [if_neg (by omega),if_pos h,Nat.mul_assoc _ b s,show (l-r)*(l-r)*((l-r)*(l-r)) = (l-r)^4 by ring]
def hf : Nat := 5000000000
theorem hf_eq : hf = scale/2 := by decide +kernel
def snd (l r : Nat) : Nat := pick (Nat.ble l r) (pick (Nat.ble r l) hf (force (raw% r-l) fun u => raw% ((rv u)^8*bs+u*un-bu)*bc/(un*(u*u))))
  (force (raw% l-r) fun u => raw% ((cu u)^8*bs-(bs+u)*un)*bc/(un*(u*u)))
theorem snd_eq (l r : Nat) : snd l r = second l r := by
  obtain ⟨⟨⟨⟨e1,_⟩,_⟩,_,e5,_⟩,⟨⟨e6,e7⟩,_⟩,_⟩ := consts
  unfold snd; rw [fe,fe,pick_ble,pick_ble,rv_eq,cu_eq]
  simp only [Nat.mul_eq,Nat.add_eq,Nat.sub_eq,dv,pw]
  rw [e1,e5,e6,e7,hf_eq]
  unfold second before below
  generalize unit = U; generalize base = b; generalize scale = s; generalize arg = m
  (try dsimp only)
  rcases Nat.lt_trichotomy l r with h | h | h
  · rw [if_pos (by omega),if_neg (by omega),if_neg (by omega),if_pos h,Nat.mul_assoc _ b s,Nat.pow_two]
  · rw [if_pos (by omega),if_pos (by omega),if_neg (by omega),if_neg (by omega)]
  · rw [if_neg (by omega),if_pos h,Nat.mul_assoc _ b s,Nat.pow_two]
def ht (j : Nat) : Nat := force (raw% j*j) fun u => force (raw% u*u) fun v => raw% h0/(100000*(h1+h2*v+(h3*u+v*u))^32)+1
theorem ht_eq (j : Nat) : ht j = height j := by
  obtain ⟨_,⟨_,e1,e2⟩,⟨e3,e4⟩,_⟩ := consts
  unfold ht; rw [fe,fe]
  simp only [Nat.mul_eq,Nat.add_eq,dv,pw]
  rw [e1,e2,e3,e4]
  unfold height cubed cubeNum cubeOdd
  generalize scale = s
  (try dsimp only)
  generalize 32*base = m
  rw [show 6*m^3+3*m*(j*j*(j*j))+(6*m^2*(j*j)+j*j*(j*j)*(j*j)) = 6*m^3+3*m*(j^2)^2+(6*m^2*j^2+(j^2)^3) by ring]
def sw (j : Nat) : Nat := pick (Nat.ble 312000 j) (pick (Nat.ble 336000 j) 100 95) (pick (Nat.ble 270000 j) (pick (Nat.ble 288000 j) 76 52) (pick (Nat.ble 240000 j) 27 10))
theorem sw_eq (j : Nat) : sw j = stepW j := by
  unfold sw stepW; simp only [pick_ble]; split_ifs <;> omega
def bl (b2 bt q w lo hi s t r : Nat) : Nat := force (raw% (100-w)*ff+b2*(lo*lo)*s-bt*(5000000000+q*w*1000000)) fun d =>
  pick (Nat.ble 1 d) (raw% b2*(hi*hi)*(t*t)*r/(10000000000*d)+1) 1200000000000000
theorem nums : (scale/2 = 5000000000 ∧ scale/10000 = 1000000) ∧ (scale = 10000000000 ∧ scale*mesh = 1200000000000000) := by decide +kernel
theorem bl_eq (b q w lo hi s t r : Nat) : bl (b^2) (b^2*twice^2) q w lo hi s t r = bill b q w lo hi s t r := by
  obtain ⟨_,_,_,_,e1⟩ := consts
  obtain ⟨⟨n1,n2⟩,n3,n4⟩ := nums
  unfold bl; rw [fe,pick_ble]
  simp only [Nat.mul_eq,Nat.add_eq,Nat.sub_eq,dv]
  rw [e1,←n1,←n2,←n4,←n3]
  unfold bill front back
  (try dsimp only)
  generalize scale = sc'; generalize mesh = M; generalize twice = T
  have e : (100-w)*(M^2*T^2*(sc'/100))+b^2*(lo*lo)*s-b^2*T^2*(sc'/2+q*w*(sc'/10000)) = (100-w)*M^2*T^2*(sc'/100)+b^2*lo^2*s-b^2*T^2*(sc'/2+q*w*(sc'/10000)) := by
    congr 1; ring
  rw [e,show b^2*(hi*hi)*(t*t)*r = b^2*hi^2*t^2*r by ring]
  generalize (100-w)*M^2*T^2*(sc'/100)+b^2*lo^2*s-b^2*T^2*(sc'/2+q*w*(sc'/10000)) = d
  by_cases h : d = 0
  · rw [if_neg (by omega),if_pos h]
  · rw [if_pos (by omega),if_neg h]
def mxx (a b : Nat) : Nat := force a fun a => force b fun b => pick (Nat.ble a b) b a
theorem mxx_eq (a b : Nat) : mxx a b = max a b := by unfold mxx; rw [fe,fe,pick_ble]; split <;> omega
def st (a b q a2 b2 bt h j : Nat) : Nat := force (raw% j+h) fun k => force (sw j) fun w => force (ht j) fun r =>
  raw% (bl b2 bt q w ((2*j-b)+(a-2*k)) (mxx (2*k-a) (b-2*j)) (force (raw% 2*a*j) fun x => snd x b2) (force (raw% 2*b*k) fun y => fst y a2) r)+
    (bl b2 bt q w (2*j+a) (2*k+b) (force (raw% 2*b*k+b2) fun y => snd 0 y) (force (raw% 2*a*j+a2) fun x => fst 0 x) r)
theorem st_eq (a b q h i : Nat) : st a b q (a*a) (b*b) (b*b*twice^2) h (i*h) = plus a b q (i*h) ((i+1)*h)+minus a b q (i*h) ((i+1)*h) := by
  unfold st plus minus
  rw [fe,fe,fe,fe,fe,fe,fe,snd_eq,fst_eq,snd_eq,fst_eq,mxx_eq,sw_eq,ht_eq,←Nat.pow_two b,bl_eq,bl_eq]
  simp only [Nat.mul_eq,Nat.add_eq,Nat.sub_eq]
  rw [Nat.add_mul i 1 h,Nat.one_mul]
def ck (a b q h n cap : Nat) : Bool := force (raw% a*a) fun a2 => force (raw% b*b) fun b2 => force (raw% b2*tt) fun bt =>
  Nat.ble (raw% (BW.sum (fun i => force (raw% i*h) (st a b q a2 b2 bt h)) 0 n)*h) (raw% cap*120000000)
theorem num3 : mesh*(scale/10000000) = 120000000 := by decide +kernel
theorem check {a b q h n cap : Nat} (hc : ck a b q h n cap = true) : checkGrid a b q h n cap = true := by
  obtain ⟨_,_,_,e1,_⟩ := consts
  unfold ck at hc
  rw [fe,fe,fe,ble_iff,e1] at hc
  have e : ∀ n, BW.sum (fun i => force (Nat.mul i h) (st a b q (a*a) (b*b) (b*b*twice^2) h)) 0 n = Wits.Gaussian.Local.Low.GridBound.sum a b q h n := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [sum_succ,ih,fe,Nat.zero_add]
      have := st_eq a b q h n
      rw [Wits.Gaussian.Local.Low.GridBound.sum,Nat.add_assoc]
      exact congrArg _ this
  unfold checkGrid
  rw [decide_eq_true_eq,←e n,Nat.mul_assoc cap,num3]
  exact hc
end
end BW.Grid
