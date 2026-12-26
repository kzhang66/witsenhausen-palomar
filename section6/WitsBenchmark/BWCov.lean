/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.BWInl
public import WitsBenchmark.BWDebitB
public import WitsBenchmark.P94Cover

@[expose] public section

/-! Fast form of `settled` of P94Cover (families P94Covered147 ... ): middle sum in raw operations, tail costs and stage price from BWDebitB. -/
set_option autoImplicit false
set_option maxRecDepth 100000
namespace BW.Cov
open Wits.Gaussian.V14.P1B94.Debit Wits.Gaussian.V14.Geo.Bare Wits.Gaussian.V14.Geo.OuterTrial.Calc Wits.Gaussian.V14.Geo.Opening.FrontObs
open BW BW.Debit
noncomputable section
def Sm (f : Nat → Nat) (n : Nat) : Nat := Nat.rec (motive := fun _ => Nat) 0 (fun i v => Nat.add v (f i)) n
theorem Sm_eq (f : Nat → Nat) (n : Nat) : sumN f n = Sm f n := by
  induction n with
  | zero => rfl
  | succ n ih => show _ = Nat.add (Sm f n) (f n); rw [← ih]; rfl
def tm (r s a b W i : Nat) : Nat := inl%
  let y := 3500+5*i; let p := r*look y+s*look (y-a); let z := 1000000*look (b-(y+5)); (W*p*z)/(p+z)+1
theorem tm_eq (r s a b i : Nat) : tm r s a b (Nat.mul (Nat.add b 177) (Nat.add b 177)) i = swiftTerm r s a b i := by
  unfold tm swiftTerm; (try dsimp only)
def endD (r s a b : Nat) : F := force (raw% b-3500) fun x₁ => force (raw% 4700-a) fun x₂ => force (raw% b-1500) fun x₃ => force (raw% 14000-(b+1)) fun x₄ => force (raw% b+177) fun c =>
  g c*g c*(capC x₁ + frac r 1000000*capC 4700 + frac s 1000000*capC x₂) + debC x₃ + debC x₄
theorem endD_eq (r s a b : Nat) : endD r s a b = Wits.Gaussian.V14.P1B94.Debit.endsCost r s a b := by
  unfold endD Wits.Gaussian.V14.P1B94.Debit.endsCost
  rw [fe,fe,fe,fe,fe,capC_eq,capC_eq,capC_eq,debC_eq,debC_eq]; rfl
def test (i j r₀ s₀ a₀ b₀ u : Nat) : Bool := force r₀ fun r => force s₀ fun s => force a₀ fun a => force b₀ fun b =>
  both (both (both (Nat.ble i 80) (Nat.ble j 200)) (both (Nat.ble a 1100) (both (Nat.ble 7100 b) (Nat.ble b 8204))))
    (force (Nat.mul (Nat.add b 177) (Nat.add b 177)) fun W => force (Sm (tm r s a b W) 240) fun T => force (stage (raw% i+40) j) fun S =>
      F.rec (motive := fun _ => Bool) (fun top bot _ => force top fun top => force bot fun bot => fin S u top bot) (frac T (200000000*denom) + endD r s a b))
theorem test_ok {i j r s a b u : Nat} (h : test i j r s a b u = true) : settled i j r s a b u := by
  unfold test at h
  rw [fe,fe,fe,fe] at h
  have H := both_iff.mp h
  have H₁ := both_iff.mp H.1
  have H₂ := both_iff.mp H₁.1
  have H₃ := both_iff.mp H₁.2
  have H₄ := both_iff.mp H₃.2
  have hi := ble_iff.mp H₂.1
  have hj := ble_iff.mp H₂.2
  have h' := H.2
  rw [fe,fe,fe,funext (tm_eq r s a b),← Sm_eq,← total240_eq,endD_eq] at h'
  have e₅ : stage (Nat.add i 40) j = stagePrice (i+40) j := stage_eq _ _ (Nat.add_le_add_right hi 40) hj
  have e₆ : swiftMidCost r s a b = frac (total240 (swiftTerm r s a b)) (200000000*denom) := by
    unfold swiftMidCost; rw [if_pos ⟨ble_iff.mp H₃.1,ble_iff.mp H₄.1,ble_iff.mp H₄.2⟩]; rfl
  rw [e₅,← e₆] at h'
  unfold settled
  change F.rec (motive := fun _ => Bool) (fun top bot _ => force top fun top => force bot fun bot => fin (stagePrice (i+40) j) u top bot) (shortFull r s a b) = true at h'
  revert h'
  generalize shortFull r s a b = K
  obtain ⟨top,bot,hb⟩ := K
  intro h'
  replace h' : force top (fun top => force bot fun bot => fin (stagePrice (i+40) j) u top bot) = true := h'
  rw [fe,fe] at h'
  unfold fin at h'
  rw [ble_iff,tB_eq] at h'
  exact h'
end
end BW.Cov
