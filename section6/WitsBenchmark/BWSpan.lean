/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.BWInl
public import WitsBenchmark.P94Bare
public import Mathlib.Tactic.Ring

@[expose] public section

/-! Fast exact form of `sweep A j t` (family P94Span), for every book `A`. -/
set_option autoImplicit false
set_option maxRecDepth 100000
set_option exponentiation.threshold 10000
namespace BW.Span
open BW Wits.Gaussian.V14 Wits.Gaussian.V14.P1B94.Isolated Wits.Gaussian.V14.Geo.Bare
noncomputable section
def retF (j t k : Nat) : Bool := inl% let s := j+t; let j1 := j+1; let t1 := t+1;
  both (both (Nat.ble 184 (s+2)) (Nat.ble s 326)) (both (Nat.ble (958*(j*j)) (1000*(400*(k+1)+t1*t1))) (Nat.ble (400*k+t*t) (6400+j1*j1)))
def spF (i : Nat) : Nat := pick (Nat.ble (Nat.succ i) 12) 6134 (pick (Nat.ble (Nat.succ i) 25) 5800 (pick (Nat.ble (Nat.succ i) 40) 5600 4600))
/-- `start u k ≤ t+1` -/
def stF (u k t : Nat) : Bool := pick (Nat.ble u 0) true (force (inl% u*u) fun x => force (inl% x*x) fun y =>
  inl% Nat.ble (1+(2*u*(34-k)*((29711202567519375000000000000000000+1692295132500000000000*y)-(12946057763625000000000000000*x+105340500000000*(x*y)))-1)/(153*((29711202567519375000000000000000000+8461475662500000000000*y+34425000*(y*y))-(38838173290875000000000000000*x+737383500000000*(x*y))))) (t+1))
def scrF (i j t k : Nat) : Bool := inl% let s := j+t+2; let t1 := t+1; let c := 4972+100*(i+1)+25*s; let d := 35-k; let r := 10000*(d*d)+153*(t1*t1); let u := spF i-25*s;
  both (Nat.ble (Nat.succ u) 972) (both (pick (Nat.ble c 11400) (Nat.ble 3610001 r) true) (both (pick (Nat.ble c 11800) (Nat.ble 3240001 r) true)
    (both (pick (Nat.ble c 12920) (Nat.ble 1690001 r) true) (stF u k t))))
def chkF (i j t k : Nat) : Bool := pick (Nat.ble (raw% j+t) 210) true (pick (Nat.ble j 98) true (pick (Nat.ble 24 k) true
  (both (Nat.ble 22 k) (Nat.ble 25840000 (raw% (8200+200*i+50*(j+t+2))*1000+5150*(t+1))))))
def matR (r : Route) (t k : Nat) : Bool := both (both (Nat.ble r.a t) (Nat.ble t r.b)) (both (Nat.ble r.c k) (Nat.ble k r.e))
def matB (x : BillSet) (w i j t k : Nat) : Bool := both (both (both (Nat.beq w x.w) (Nat.ble x.l i)) (both (Nat.ble (Nat.succ i) x.z) (Nat.ble x.j₀ j)))
  (both (both (Nat.ble j x.j₁) (Nat.ble x.d (raw% j+t))) (both (Nat.ble (raw% j+t) x.D) (Nat.ble k x.K)))
def opF (h i j t k : Nat) : Bool := both (Nat.ble (Nat.succ h) 11963) (force (Saving.Hard.row h) fun v => inl% let q := v >>> 37;
  both (both (Nat.beq (v >>> 57) i) (Nat.beq ((q >>> 12)%256) j)) (both (Nat.beq ((q >>> 5)%128) t) (Nat.beq (q%32) k)))
def spanF (A : Book) (j t k l : Nat) (N : Nat) : Nat → Bool := Nat.rec (motive := fun _ => Nat → Bool) (fun n => Nat.ble n l)
  (fun _ ih n => pick (Nat.ble n l) true (force (Nat.sub n 1) fun i => pick (scrF i j t k) (pick (chkF i j t k)
    (force (A.planId i j t k) fun e => pick (Nat.ble (Nat.succ e) A.plans)
      (force (A.routeId j t k) fun r => force (A.floorIndex j) fun f => both (both (both (Nat.ble (Nat.succ r) A.routes) (Nat.ble f i)) (both (matR (A.r r) t k) (matB (A.b e) (A.r r).w i j t k)))
        (force (A.b e).l fun b => ih (pick (Nat.ble b f) f b)))
      (both (opF (Nat.sub e A.plans) i j t k) (ih i))) true) true)) N
def swF (A : Book) (j t : Nat) : Bool := all (fun k => pick (retF j t k) (both (both (spanF A j t k 0 12 12) (spanF A j t k 12 13 25))
  (both (spanF A j t k 25 15 40) (spanF A j t k 40 34 74))) true) 0 32
theorem ret_iff (j t k : Nat) : retF j t k = retains j t k := by
  rw [Bool.eq_iff_iff]; unfold retF retains
  simp only [both_iff,ble_iff,decide_eq_true_iff,Nat.mul_eq,Nat.add_eq,Nat.pow_two,and_assoc]
theorem sp_eq (i : Nat) : spF i = spacing i := by unfold spF spacing; simp only [pick_ble,Nat.succ_le]
theorem pk {c : Bool} {a b : Bool} : pick c a b = true ↔ (c = true → a = true) ∧ (c = false → b = true) := by
  cases c <;> cases a <;> cases b <;> decide
theorem st_iff (u k t : Nat) : stF u k t = true ↔ start u k ≤ t+1 := by
  unfold stF start
  rw [pick_ble]
  by_cases h : u = 0
  · rw [if_pos (by omega),if_pos h]; simp
  · rw [if_neg (by omega),if_neg h]
    have e : ∀ {α : Type} (n : Nat) (f : Nat → α), force n f = f n := fun _ _ => rfl
    rw [e,e,ble_iff]
    have hp : sineP u = 29711202567519375000000000000000000+1692295132500000000000*(u*u*(u*u)) := by
      unfold sineP; rw [show u^4 = u*u*(u*u) from by ring,show P1B94.Isolated.den = 29711202567519375000000000000000000 from by decide +kernel,show 30240*382500^3 = 1692295132500000000000 from by decide +kernel]
    have hm : sineM u = 12946057763625000000000000000*(u*u)+105340500000000*(u*u*(u*u*(u*u))) := by
      unfold sineM; rw [show u^6 = u*u*(u*u*(u*u)) from by ring,show u^2 = u*u from by ring,show 604800*382500^4 = 12946057763625000000000000000 from by decide +kernel,show 720*382500^2 = 105340500000000 from by decide +kernel]
    have hc : cosP u = 29711202567519375000000000000000000+8461475662500000000000*(u*u*(u*u))+34425000*(u*u*(u*u)*(u*u*(u*u))) := by
      unfold cosP; rw [show u^4 = u*u*(u*u) from by ring,show u^8 = u*u*(u*u)*(u*u*(u*u)) from by ring,show P1B94.Isolated.den = 29711202567519375000000000000000000 from by decide +kernel,show 151200*382500^3 = 8461475662500000000000 from by decide +kernel,show 90*382500 = 34425000 from by decide +kernel]
    have hd : cosM u = 38838173290875000000000000000*(u*u)+737383500000000*(u*u*(u*u*(u*u))) := by
      unfold cosM; rw [show u^6 = u*u*(u*u*(u*u)) from by ring,show u^2 = u*u from by ring,show 1814400*382500^4 = 38838173290875000000000000000 from by decide +kernel,show 5040*382500^2 = 737383500000000 from by decide +kernel]
    rw [hp,hm,hc,hd]
    simp only [Nat.mul_eq,Nat.add_eq,Nat.sub_eq]
    exact Iff.rfl
theorem scr_eq (i j t k : Nat) (h : retains j t k = true) : scrF i j t k = screens i j t k := by
  rw [Bool.eq_iff_iff]; unfold scrF screens cap risk
  rw [decide_eq_true_iff]
  simp only [both_iff,pk,ble_iff,st_iff,sp_eq,Nat.mul_eq,Nat.add_eq,Nat.sub_eq,Nat.succ_eq_add_one,h,true_and,implies_true,and_true]
  have e : ∀ x : Nat, x*x = x^2 := fun x => (Nat.pow_two x).symm
  simp only [e]
  unfold width
  constructor
  · rintro ⟨a,b,c,d,f⟩; exact ⟨by omega,f,fun g => by have := b (by omega); omega,fun g => by have := c (by omega); omega,fun g => by have := d (by omega); omega⟩
  · rintro ⟨a,f,b,c,d⟩; exact ⟨by omega,fun g => by have := b (by omega); omega,fun g => by have := c (by omega); omega,fun g => by have := d (by omega); omega,f⟩
theorem chk_eq (i j t k : Nat) : chkF i j t k = checks i j t k := by
  rw [Bool.eq_iff_iff]; unfold chkF checks
  simp only [pick_ble,decide_eq_true_iff,Nat.mul_eq,Nat.add_eq]
  split
  · simp; omega
  · split
    · simp; omega
    · split
      · simp; omega
      · simp only [both_iff,ble_iff]; omega
theorem mr_eq (r : Route) (t k : Nat) : matR r t k = r.matches t k := by
  rw [Bool.eq_iff_iff]; unfold matR Route.matches; simp only [both_iff,ble_iff,decide_eq_true_iff,and_assoc]
theorem beq_iff {a b : Nat} : Nat.beq a b = true ↔ a = b := ⟨Nat.eq_of_beq_eq_true,fun h => by subst h; exact Nat.beq_refl a⟩
theorem mb_eq (x : BillSet) (w i j t k : Nat) : matB x w i j t k = x.matches w i j t k := by
  rw [Bool.eq_iff_iff]; unfold matB BillSet.matches; simp only [both_iff,ble_iff,beq_iff,decide_eq_true_iff,and_assoc,Nat.succ_le,Nat.add_eq]
theorem op_eq (h i j t k : Nat) : opF h i j t k = opens h i j t k := by
  rw [Bool.eq_iff_iff]; unfold opF opens Saving.Hard.I Saving.Hard.J Saving.Hard.D Saving.Hard.V
  have e : ∀ {α : Type} (n : Nat) (f : Nat → α), force n f = f n := fun _ _ => rfl
  rw [e]
  have s (a b c : Nat) : Nat.shiftRight (Nat.shiftRight a b) c = a >>> (b+c) := (Nat.shiftRight_add a b c).symm
  have s' (a b : Nat) : Nat.shiftRight a b = a >>> b := rfl
  have m' (a b : Nat) : Nat.mod a b = a % b := rfl
  simp only [both_iff,ble_iff,beq_iff,decide_eq_true_iff,and_assoc,Nat.succ_le,s,m']
  rfl
theorem span_eq (A : Book) (j t k l : Nat) (h : retains j t k = true) (N : Nat) : ∀ n, spanF A j t k l N n = A.span j t k l N n := by
  induction N with
  | zero => intro n; show Nat.ble n l = decide (n ≤ l); rw [Bool.eq_iff_iff,ble_iff,decide_eq_true_iff]
  | succ N ih =>
    intro n
    have e : spanF A j t k l (N+1) n = pick (Nat.ble n l) true (force (Nat.sub n 1) fun i => pick (scrF i j t k) (pick (chkF i j t k)
      (force (A.planId i j t k) fun e => pick (Nat.ble (Nat.succ e) A.plans)
      (force (A.routeId j t k) fun r => force (A.floorIndex j) fun f => both (both (both (Nat.ble (Nat.succ r) A.routes) (Nat.ble f i)) (both (matR (A.r r) t k) (matB (A.b e) (A.r r).w i j t k)))
        (force (A.b e).l fun b => spanF A j t k l N (pick (Nat.ble b f) f b)))
      (both (opF (Nat.sub e A.plans) i j t k) (spanF A j t k l N i))) true) true) := rfl
    have fe : ∀ {α : Type} (n : Nat) (f : Nat → α), force n f = f n := fun _ _ => rfl
    rw [e]
    simp only [fe,ih,scr_eq _ _ _ _ h,chk_eq,mr_eq,mb_eq,op_eq,Nat.sub_eq]
    rw [Book.span,pick_ble]
    split
    · rfl
    · unfold chosen
      cases screens (n-1) j t k
      · rfl
      · cases checks (n-1) j t k
        · rfl
        · show pick (Nat.ble (Nat.succ (A.planId (n-1) j t k)) A.plans) _ _ = _
          rw [pick_ble]
          simp only [Bool.and_self,if_true,Nat.succ_le,pick_ble]
          split
          · have hm : (if (A.b (A.planId (n-1) j t k)).l ≤ A.floorIndex j then A.floorIndex j else (A.b (A.planId (n-1) j t k)).l) = max (A.b (A.planId (n-1) j t k)).l (A.floorIndex j) := by
              split <;> omega
            rw [hm,Bool.eq_iff_iff]
            simp only [both_iff,ble_iff,Bool.and_eq_true,decide_eq_true_iff,Nat.succ_le,and_assoc]
          · rw [Bool.eq_iff_iff]; simp only [both_iff,Bool.and_eq_true]
theorem inspect_of {f : Nat → Bool} {n : Nat} (h : ∀ k < n, f k = true) : inspectAll f n = true := by
  induction n with
  | zero => rfl
  | succ n ih => rw [inspectAll,h n (by omega),ih (fun k hk => h k (by omega))]; rfl
theorem sweep_of {A : Book} {j t : Nat} (h : swF A j t = true) : sweep A j t = true := by
  unfold sweep; apply inspect_of; intro k hk
  have := (all_iff _ _ _).mp h k hk
  rw [Nat.zero_add] at this
  unfold Book.crossing
  rw [ret_iff] at this
  cases hr : retains j t k
  · rfl
  · rw [hr] at this
    have p : ∀ {x : Bool}, pick true x true = x := fun {x} => rfl
    rw [p] at this
    simp only [both_iff,span_eq A j t k _ hr,and_assoc] at this
    simp only [this.1,this.2.1,this.2.2.1,this.2.2.2]; rfl
/-- the form used in the family -/
theorem run {A : Book} {j a c n : Nat} (h : all (fun x => swF A j (Nat.add a (Nat.add c x))) 0 n = true) :
    inspectAll (fun x => ((fun x => sweep A j (a+x))) (c+x)) n = true := by
  apply inspect_of; intro k hk
  have := (all_iff _ _ _).mp h k hk
  rw [Nat.zero_add] at this
  exact sweep_of this
theorem run0 {A : Book} {j a n : Nat} (h : all (fun x => swF A j (Nat.add a x)) 0 n = true) : inspectAll (fun x => sweep A j (a+x)) n = true := by
  apply inspect_of; intro k hk
  have := (all_iff _ _ _).mp h k hk
  rw [Nat.zero_add] at this
  exact sweep_of this
end
end BW.Span
