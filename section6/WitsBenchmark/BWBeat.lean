/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.BWFee
public import WitsBenchmark.V14CP57Band

@[expose] public section

/-! Fast exact test for `CutBills.Primal.Test` and `Room` (families V14CP56Strip, V14CP58Wide). -/
set_option autoImplicit false
set_option maxRecDepth 100000
namespace BW.Fee
open Wits.Gaussian.V14 Wits.Gaussian.V14.Geo.OuterTrial
open Wits.Gaussian.V14.Outer.Gap (ar unit)
open Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved
open BW BW.Debit BW.Verify
open Calc (F g k frac hiH loH common charge)
open Gain.Rows60Rapid Gain.Rows60Rapid.FirstGrid CutBills.Primal
noncomputable section
def th (x : P) : Nat := raw% (1000*x.1)/x.2
def dcy {α : Type} (i j : Nat) (c : P → α) : α := fr (force (raw% (j*j-i*i)/25+1) lE) QQ c
theorem dcy_eq {α : Type} (i j : Nat) (c : P → α) : dcy i j c = c (rp (Calc.Rebate.decay i j)) := by unfold dcy; rw [fr_eq,fe,lE_eq,QQ_eq]; rfl
def crt (i j t e : Nat) : Bool := gg t fun a => both
  (gg j fun b => ml (25,1) b fun b => ad a b fun b => hH j fun c => ml b c fun b => com j fun c => ml (25,1) c fun c => Nat.ble (raw% b.1*c.2) (raw% c.1*b.2))
  (gg e fun b => ml (25,1) b fun b => lH i fun c => ml a c fun c => dcy i j fun d => ml c d fun c => Nat.ble (raw% b.1*c.2) (raw% c.1*b.2))
theorem crt_ok {i j t e : Nat} (h : crt i j t e = true) : Calc.Rebate.Cert i j t e := by
  unfold crt at h
  simp only [gg_eq,k_eq,ml_eq,ad_eq,hH_eq,com_eq,lH_eq,dcy_eq,both_iff,ble_iff] at h
  exact h
def bt (r d n Q B b i G e z : Nat) : Bool := hH r fun hr => chg r (raw% r+d) hr fun c => chg r r hr fun c0 => chg r (raw% r+8000) hr fun c8 =>
  gg (raw% th hr+1-r) fun x1 => gg (raw% th c0+1) fun x2 => gg (raw% th c8+1) fun x3 =>
  fr 8 10000 fun f => ml f x1 fun s1 => fr Q (raw% 10^5) fun f => ml f x2 fun s2 => ad s1 s2 fun s => fr B (raw% 10^9) fun f => fr 25 (raw% 10^6) fun f' => ad f f' fun f => ad s f fun s =>
  fr 1 10 fun f => ml f x3 fun f => ad s f fun cst =>
  gg r fun gr => gg d fun gd => ml (2,1) gd fun gd => ad gr gd fun gr => ml hr gr fun a => gg e fun ge => ad ge a fun a => ad a c fun a => ml (25,1) cst fun cst => ad a cst fun a => fr 1 4 fun f => ad a f fun lhs =>
  gg G fun g' => ml g' g' fun g2 => fr (sumF z b i i) U fun f => ml g2 f fun p => ml (25,1) p fun p => gg n fun gn => com (raw% r+d) fun w => ad gn w fun q => ad q p fun rhs =>
  Nat.ble (Nat.succ (raw% lhs.1*rhs.2)) (raw% rhs.1*lhs.2)
theorem th1 (r : Nat) : Nat.sub (Nat.add (th (rp (hiH r))) 1) r = leftRate r := rfl
theorem th2 (r : Nat) : Nat.add (th (rp (charge r r))) 1 = firstCost r := rfl
theorem th3 (r : Nat) : Nat.add (th (rp (charge r (Nat.add r 8000)))) 1 = lastCost r := rfl
theorem p5 : (raw% 10^5) = 10^5 := by decide
theorem p9 : (raw% 10^9) = 10^9 := by decide
theorem p6 : (raw% 10^6) = 10^6 := by decide
theorem bt_ok {r d n Q B b i j e z G : Nat} {H : Gain.Early.Band} (hQ : H.Q = Q) (hB : H.B = B) (hG : 5*(5*i-(j+1)+CutBills.Affine.extra j) = G)
    (h : bt r d n Q B b i G e z = true) : Beats r d n H (debit b i j z) (g e) := by
  subst hQ hB hG
  unfold bt at h
  rw [hH_eq,chg_eq,chg_eq,chg_eq,th1,th2,th3,gg_eq,gg_eq,gg_eq,fr_eq,ml_eq,fr_eq,ml_eq,ad_eq,fr_eq,fr_eq,ad_eq,ad_eq,fr_eq,ml_eq,ad_eq,
    gg_eq,gg_eq,k_eq,ml_eq,ad_eq,ml_eq,gg_eq,ad_eq,ad_eq,k_eq,ml_eq,ad_eq,fr_eq,ad_eq,gg_eq,ml_eq,sumF_eq,U_eq,fr_eq,ml_eq,ml_eq,gg_eq,com_eq,ad_eq,ad_eq,ble_iff] at h
  exact h
/-- the whole test; the numbers `r d G Q B` are given as literals -/
def tst (r d Q B b i G e t n z : Nat) : Bool := both (crt (raw% r+275) (raw% r+275+(d+25)) t n) (bt r d n Q B b i G e z)
theorem test_of {s b j i z e t n Q B : Nat} {H : Gain.Early.Band} (hQ : H.Q = Q) (hB : H.B = B)
    (h : tst (raw% 10000+250*s+25*j) (raw% 25*(i-j)) Q B b i (raw% 5*(5*i-(j+1)+CutBills.Affine.extra j)) e t n z = true) : Test s b j i z e t n H := by
  unfold tst at h; rw [both_iff] at h
  exact ⟨crt_ok h.1,bt_ok hQ hB rfl h.2⟩
/-! the room and the raised bands -/
def rmT (l A q L v m n e : Nat) : Bool := both (gd l A q L v) (both (wn A q v m n) (hH (raw% l+q-25) fun hr => alw l A q L v m n hr fun a => gg e fun b => Nat.ble (raw% a.1*b.2) (raw% b.1*a.2)))
def roomT (s b j A B z e : Nat) : Bool := force (CutBills.width b) fun w => both (both (Nat.ble (Nat.succ w) (org s)) (Nat.ble 1 z))
  (both (cert (raw% 25*(org s-w)) (raw% 25*(org s+j)) z)
    (rmT (Calc.start s) (raw% Calc.start s+250) (Calc.BackRoof.endpoint j) (CutBills.Fee.len s b) (Calc.BackRoof.signal s j (CutBills.Fee.delta b)) A B e))
theorem rmT_ok {l A q L v m n e : Nat} (h : rmT l A q L v m n e = true) :
    (Calc.Guarded l A q L v ∧ Calc.BackWide.Window A q v m n) ∧ Calc.Rebate.Below (Calc.BackWide.allowance l A q L v m n) (g e) := by
  unfold rmT at h
  rw [both_iff,both_iff,show Nat.sub (Nat.add l q) 25 = l+q-25 from rfl,hH_eq,alw_eq,gg_eq,ble_iff] at h
  have e : Calc.Quick.allowance l A q L v m n = Calc.BackWide.allowance l A q L v m n := by
    unfold Calc.Quick.allowance Calc.BackWide.allowance Calc.Quick.fineTable Calc.BackWide.fineTable; rfl
  rw [e] at h
  exact ⟨⟨gd_ok h.1,wn_ok h.2.1⟩,h.2.2⟩
theorem room_of {s b j A B z e : Nat} (h : roomT s b j A B z e = true) : Room s b j A B z e := by
  unfold roomT at h
  rw [fe,both_iff,both_iff,both_iff,ble_iff,ble_iff] at h
  obtain ⟨⟨h₁,h₂⟩,h₃,h₄⟩ := h
  obtain ⟨h₅,h₆⟩ := rmT_ok h₄
  exact ⟨⟨h₁,h₂,cert_ok h₃⟩,h₅,h₆⟩
def rsd (L K P Q B : Nat) : Bool := both (both (Nat.ble K 48) (both (Nat.ble 16000000 (raw% P*Q)) (Nat.ble Q 4000)))
  (both (all (fun j => inl% let t := P*j*j-B; pick (Nat.ble t 0) true (pick (Nat.ble ((t+1308*(K-35)*Nat.pow (j+1) 2)*1000000000) (2*L*Saving.Hard.Price.Acc.sinLo j+4000000000000*j*j)) true
      (both (Nat.ble K 35) (Nat.ble (t*1000000000) (10*(35-K)*Saving.Hard.Price.Acc.cosLo j+2*L*Saving.Hard.Price.Acc.sinLo j+4000000000000*j*j))))) 0 194)
    (all (fun j => inl% Nat.ble ((P*j*j-B)+10000000*K+101+320000*j) (4000*j*(5*L+j)+166400000)) 194 607))
theorem raised_of {H : Gain.Early.Band} (h : rsd H.L H.K H.P H.Q H.B = true) : Gain.Early.Rows40Advanced.Raised H := by
  unfold rsd at h
  simp only [both_iff,all_iff,ble_iff] at h
  obtain ⟨⟨h₁,h₂,h₃⟩,h₄,h₅⟩ := h
  refine ⟨h₁,h₂,h₃,fun j => ?_,fun j => h₅ j.val j.isLt⟩
  have h := h₄ j.val j.isLt
  rw [Nat.zero_add] at h
  rcases pick_or h with h | h
  · rw [ble_iff] at h; exact Or.inr (Or.inl (Nat.le_zero.mp h))
  rcases pick_or h with h | h
  · rw [ble_iff] at h; exact Or.inr (Or.inr h)
  rw [both_iff,ble_iff,ble_iff] at h
  exact Or.inl ⟨h.1,h.2⟩
end
end BW.Fee
