/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.BWWide48

@[expose] public section

/-! Fast form of `EndBand.rows`: the same integers with raw operations. -/
set_option autoImplicit false
set_option maxRecDepth 100000
set_option exponentiation.threshold 100000
namespace BW.Band48
open Wits.Gaussian.V14 EndBand
open BW BW.Debit BW.Wide48
noncomputable section
def s1 : Nat := raw% 100*10^23
def h8 : Nat := 100000000
def tb : Nat := 20000000000
def tn : Nat := 10000000000
theorem h8_eq : (h8 = H ∧ tb = 200*H) ∧ tn = 10^10 := by decide +kernel
def m72 : Nat := raw% 2^72-1
theorem mask0 (d m j : Nat) (hm : m = 2^72-1) : Nat.land (Nat.shiftRight d (Nat.mul 72 j)) m = (d >>> (72*j)) % 2^72 := by
  subst hm; exact Nat.and_two_pow_sub_one_eq_mod (d >>> (72*j)) 72
theorem m72_eq : m72 = 2^72-1 := by decide +kernel
theorem mask (j : Nat) : Nat.land (Nat.shiftRight digits (Nat.mul 72 j)) m72 = load j := (mask0 digits m72 j m72_eq).trans (by unfold load; rfl)
/-- `e = ((x-89236-1202)*100+119000)*H`, `e'` the same with 126, `q = 1600+L*b`, `LH = 400*L*H`, `C = 25*L*L*H*H` -/
def est (p e c : Nat) : Nat := raw% p*e/(2000*(s1+p*c))
theorem est_eq (d p c : Nat) : est p (((d-1202)*c+119000)*H) c = estimate d p c := by
  unfold est estimate
  have e : s1 = 100*S := by decide +kernel
  rw [e]; simp only [Nat.mul_eq,Nat.add_eq,dv]; rw [Nat.mul_assoc p]
def lp (e e' L LH C m : Nat) (n : Nat) : Nat → Nat → Nat := Nat.rec (motive := fun _ => Nat → Nat → Nat) (fun _ s => s)
  (fun i ih v s => inl% let j := 859-i; let p := 13290000*v; let a := mn (est p e 100) (est p e' 126); let b := 1159-j;
    force (pick (Nat.ble tb (b*a)) (s+((1600+L*b)*a*a+C-LH*a)*((digits >>> (72*j)) &&& m72)) s) (ih (v*m/ss))) n
def nx (L LH C a b s l : Nat) : Nat := pick (Nat.ble tb (raw% b*a)) (raw% s+((1600+L*b)*a*a+C-LH*a)*l) s
theorem lp_succ (e e' L LH C m n j v s : Nat) (hj : 859-n = j) : lp e e' L LH C m (n+1) v s =
    lp e e' L LH C m n (v*m/ss) (nx L LH C (mn (est (13290000*v) e 100) (est (13290000*v) e' 126)) (1159-j) s (load j)) := by
  have h : lp e e' L LH C m (n+1) v s = (inl% let j := 859-n; let p := 13290000*v; let a := mn (est p e 100) (est p e' 126); let b := 1159-j;
    force (pick (Nat.ble tb (b*a)) (s+((1600+L*b)*a*a+C-LH*a)*((digits >>> (72*j)) &&& m72)) s) (lp e e' L LH C m n (v*m/ss))) := Eq.refl _
  rw [h,fe]
  simp only [Nat.sub_eq]
  rw [hj,mask]
  unfold nx
  simp only [Nat.mul_eq,Nat.sub_eq,Nat.add_eq,dv,Nat.succ_eq_add_one]
theorem lp_eq (x L m n : Nat) : ∀ j v s, j+n = 860 → lp (((x-89236-1202)*100+119000)*H) (((x-89236-1202)*126+119000)*H) L (400*L*H) (25*L*L*H*H) m n v s = s+run x L m n j v := by
  induction n with
  | zero => intro j v s _; rfl
  | succ n ih =>
    intro j v s hj
    rw [lp_succ _ _ _ _ _ _ _ j _ _ (by omega),ih (j+1) _ _ (by omega),mn_eq,est_eq (x-89236) _ 100,est_eq (x-89236) _ 126,ss_eq]
    unfold nx
    rw [pick_ble]
    simp only [Nat.mul_eq,Nat.add_eq,Nat.sub_eq]
    have hg : min (estimate (x-89236) (13290000*v) 100) (estimate (x-89236) (13290000*v) 126) = gap x v := by unfold gap; exact Eq.refl _
    rw [hg,run]
    rw [←Nat.add_assoc]
    refine congrArg (fun z => z+run x L m n (j+1) (v*m/S)) ?_
    unfold tariff
    rw [h8_eq.1.2]
    have hB : 1159-j = B j := by unfold B; exact Eq.refl _
    rw [hB]
    generalize gap x v = a
    generalize load j = l
    generalize B j = b
    generalize H = H'
    by_cases h : 200*H' ≤ b*a
    · rw [if_pos h,if_pos h,show 400*L*H'*a = 400*L*a*H' by ring]
    · rw [if_neg h,if_neg h,Nat.zero_mul,Nat.add_zero]
def w1 : Nat := raw% 8000000*2^30
def w2 : Nat := raw% 400000*2^30
theorem ww : w1 = 8000000*2^30 ∧ w2 = 400000*2^30 := by decide +kernel
def bl (x h L c : Nat) : Nat → Bool := fun T => force (raw% x-98800) fun y => force (raw% x+h-89198) fun z => force (raw% x-89236-1202) fun d =>
  force (raw% (d*100+119000)*h8) fun e => force (raw% (d*126+119000)*h8) fun e' => force (nE w2 z) fun m => force (pE w1 (raw% z*(23180-z))) fun v =>
  Nat.ble (raw% (c+50000*L*y+11093750*L*L)*T) (raw% (100*y*y)*T+tn*lp e e' L (400*L*h8) (25*L*L*h8*h8) m 860 v 0)
theorem bl_ok {x h L c : Nat} (hc : bl x h L c (S*1600*H^2) = true) : bill x h L c = true := by
  unfold bl at hc
  rw [fe,fe,fe,fe,fe,fe,fe,ble_iff,ww.1,ww.2,nE_eq,pE_eq,h8_eq.1.1,h8_eq.2] at hc
  simp only [Nat.mul_eq,Nat.add_eq,Nat.sub_eq] at hc
  have e := lp_eq x L (ratio (x+h-89198)) 860 0 (EndBand.start (x+h-89198)) 0 rfl
  rw [Nat.zero_add] at e
  unfold ratio EndBand.start at e
  rw [e] at hc
  unfold bill EndBand.code ratio EndBand.start
  exact decide_eq_true hc
def rw' (x h L c T k n : Nat) : Bool := all (fun k => force (raw% x+k*h) fun x => bl x h L c T) k n
theorem rows_all (x h L c n : Nat) : ∀ k, (∀ i < n, bill (x+(k+i)*h) h L c = true) → rows x h L c k n = true := by
  induction n with
  | zero => intro k _; rfl
  | succ n ih =>
    intro k hk
    rw [rows,Bool.and_eq_true]
    refine ⟨hk 0 (Nat.succ_pos n),ih (k+1) fun i hi => ?_⟩
    have := hk (i+1) (Nat.succ_lt_succ hi)
    rwa [show k+(i+1) = k+1+i by omega] at this
def T0 : Nat := raw% 10^23*1600*100000000^2
theorem T0_eq : T0 = S*1600*H^2 := by decide +kernel
theorem rows_of {x h L c k n : Nat} (hc : rw' x h L c T0 k n = true) : rows x h L c k n = true := by
  refine rows_all x h L c n k fun i hi => ?_
  have := (all_iff _ _ _).mp hc i hi
  rw [fe,T0_eq] at this
  exact bl_ok this
end
end BW.Band48
