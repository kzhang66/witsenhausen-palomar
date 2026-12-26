/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.BWInl
public import WitsBenchmark.V14OuterRowCheck

@[expose] public section

/-! `bound` and `deficit` of V14OuterExpRatio with the sum of degree 55 unrolled in raw operations (family V14Outer, row tests) -/
set_option autoImplicit false
set_option maxRecDepth 100000
set_option exponentiation.threshold 100000
namespace BW.Row
open Wits.Gaussian.V14.Outer Wits.Gaussian.V14.Outer.Rows
open BW
theorem frc {α : Type} (n : Nat) (k : Nat → α) : force n k = k n := by cases n <;> rfl
def fC : Nat := 45743613929984741762045187511667452512380089785043681472178696974230263693312000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
theorem fC_eq : fac 55*units = fC := by decide +kernel
theorem st {x k a c e : Nat} (hc : 20000*(k+1) = c) (he : k+1 = e) (h : power x k = a) : power x e = Nat.add (Nat.mul a c) (Nat.pow x e) := by
  subst hc he; rw [power,h]; rfl
noncomputable def pw (x : Nat) : Nat := raw% Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (1) 20000) (Nat.pow x 1)) 40000) (Nat.pow x 2)) 60000) (Nat.pow x 3)) 80000) (Nat.pow x 4)) 100000) (Nat.pow x 5)) 120000) (Nat.pow x 6)) 140000) (Nat.pow x 7)) 160000) (Nat.pow x 8)) 180000) (Nat.pow x 9)) 200000) (Nat.pow x 10)) 220000) (Nat.pow x 11)) 240000) (Nat.pow x 12)) 260000) (Nat.pow x 13)) 280000) (Nat.pow x 14)) 300000) (Nat.pow x 15)) 320000) (Nat.pow x 16)) 340000) (Nat.pow x 17)) 360000) (Nat.pow x 18)) 380000) (Nat.pow x 19)) 400000) (Nat.pow x 20)) 420000) (Nat.pow x 21)) 440000) (Nat.pow x 22)) 460000) (Nat.pow x 23)) 480000) (Nat.pow x 24)) 500000) (Nat.pow x 25)) 520000) (Nat.pow x 26)) 540000) (Nat.pow x 27)) 560000) (Nat.pow x 28)) 580000) (Nat.pow x 29)) 600000) (Nat.pow x 30)) 620000) (Nat.pow x 31)) 640000) (Nat.pow x 32)) 660000) (Nat.pow x 33)) 680000) (Nat.pow x 34)) 700000) (Nat.pow x 35)) 720000) (Nat.pow x 36)) 740000) (Nat.pow x 37)) 760000) (Nat.pow x 38)) 780000) (Nat.pow x 39)) 800000) (Nat.pow x 40)) 820000) (Nat.pow x 41)) 840000) (Nat.pow x 42)) 860000) (Nat.pow x 43)) 880000) (Nat.pow x 44)) 900000) (Nat.pow x 45)) 920000) (Nat.pow x 46)) 940000) (Nat.pow x 47)) 960000) (Nat.pow x 48)) 980000) (Nat.pow x 49)) 1000000) (Nat.pow x 50)) 1020000) (Nat.pow x 51)) 1040000) (Nat.pow x 52)) 1060000) (Nat.pow x 53)) 1080000) (Nat.pow x 54)) 1100000) (Nat.pow x 55)
theorem pw_eq (x : Nat) : power x 55 = pw x := by
  have hz : power x 0 = 1 := rfl
  have h1 := st (c := 20000) (e := 1) (by decide +kernel) (by decide +kernel) hz
  have h2 := st (c := 40000) (e := 2) (by decide +kernel) (by decide +kernel) h1
  have h3 := st (c := 60000) (e := 3) (by decide +kernel) (by decide +kernel) h2
  have h4 := st (c := 80000) (e := 4) (by decide +kernel) (by decide +kernel) h3
  have h5 := st (c := 100000) (e := 5) (by decide +kernel) (by decide +kernel) h4
  have h6 := st (c := 120000) (e := 6) (by decide +kernel) (by decide +kernel) h5
  have h7 := st (c := 140000) (e := 7) (by decide +kernel) (by decide +kernel) h6
  have h8 := st (c := 160000) (e := 8) (by decide +kernel) (by decide +kernel) h7
  have h9 := st (c := 180000) (e := 9) (by decide +kernel) (by decide +kernel) h8
  have h10 := st (c := 200000) (e := 10) (by decide +kernel) (by decide +kernel) h9
  have h11 := st (c := 220000) (e := 11) (by decide +kernel) (by decide +kernel) h10
  have h12 := st (c := 240000) (e := 12) (by decide +kernel) (by decide +kernel) h11
  have h13 := st (c := 260000) (e := 13) (by decide +kernel) (by decide +kernel) h12
  have h14 := st (c := 280000) (e := 14) (by decide +kernel) (by decide +kernel) h13
  have h15 := st (c := 300000) (e := 15) (by decide +kernel) (by decide +kernel) h14
  have h16 := st (c := 320000) (e := 16) (by decide +kernel) (by decide +kernel) h15
  have h17 := st (c := 340000) (e := 17) (by decide +kernel) (by decide +kernel) h16
  have h18 := st (c := 360000) (e := 18) (by decide +kernel) (by decide +kernel) h17
  have h19 := st (c := 380000) (e := 19) (by decide +kernel) (by decide +kernel) h18
  have h20 := st (c := 400000) (e := 20) (by decide +kernel) (by decide +kernel) h19
  have h21 := st (c := 420000) (e := 21) (by decide +kernel) (by decide +kernel) h20
  have h22 := st (c := 440000) (e := 22) (by decide +kernel) (by decide +kernel) h21
  have h23 := st (c := 460000) (e := 23) (by decide +kernel) (by decide +kernel) h22
  have h24 := st (c := 480000) (e := 24) (by decide +kernel) (by decide +kernel) h23
  have h25 := st (c := 500000) (e := 25) (by decide +kernel) (by decide +kernel) h24
  have h26 := st (c := 520000) (e := 26) (by decide +kernel) (by decide +kernel) h25
  have h27 := st (c := 540000) (e := 27) (by decide +kernel) (by decide +kernel) h26
  have h28 := st (c := 560000) (e := 28) (by decide +kernel) (by decide +kernel) h27
  have h29 := st (c := 580000) (e := 29) (by decide +kernel) (by decide +kernel) h28
  have h30 := st (c := 600000) (e := 30) (by decide +kernel) (by decide +kernel) h29
  have h31 := st (c := 620000) (e := 31) (by decide +kernel) (by decide +kernel) h30
  have h32 := st (c := 640000) (e := 32) (by decide +kernel) (by decide +kernel) h31
  have h33 := st (c := 660000) (e := 33) (by decide +kernel) (by decide +kernel) h32
  have h34 := st (c := 680000) (e := 34) (by decide +kernel) (by decide +kernel) h33
  have h35 := st (c := 700000) (e := 35) (by decide +kernel) (by decide +kernel) h34
  have h36 := st (c := 720000) (e := 36) (by decide +kernel) (by decide +kernel) h35
  have h37 := st (c := 740000) (e := 37) (by decide +kernel) (by decide +kernel) h36
  have h38 := st (c := 760000) (e := 38) (by decide +kernel) (by decide +kernel) h37
  have h39 := st (c := 780000) (e := 39) (by decide +kernel) (by decide +kernel) h38
  have h40 := st (c := 800000) (e := 40) (by decide +kernel) (by decide +kernel) h39
  have h41 := st (c := 820000) (e := 41) (by decide +kernel) (by decide +kernel) h40
  have h42 := st (c := 840000) (e := 42) (by decide +kernel) (by decide +kernel) h41
  have h43 := st (c := 860000) (e := 43) (by decide +kernel) (by decide +kernel) h42
  have h44 := st (c := 880000) (e := 44) (by decide +kernel) (by decide +kernel) h43
  have h45 := st (c := 900000) (e := 45) (by decide +kernel) (by decide +kernel) h44
  have h46 := st (c := 920000) (e := 46) (by decide +kernel) (by decide +kernel) h45
  have h47 := st (c := 940000) (e := 47) (by decide +kernel) (by decide +kernel) h46
  have h48 := st (c := 960000) (e := 48) (by decide +kernel) (by decide +kernel) h47
  have h49 := st (c := 980000) (e := 49) (by decide +kernel) (by decide +kernel) h48
  have h50 := st (c := 1000000) (e := 50) (by decide +kernel) (by decide +kernel) h49
  have h51 := st (c := 1020000) (e := 51) (by decide +kernel) (by decide +kernel) h50
  have h52 := st (c := 1040000) (e := 52) (by decide +kernel) (by decide +kernel) h51
  have h53 := st (c := 1060000) (e := 53) (by decide +kernel) (by decide +kernel) h52
  have h54 := st (c := 1080000) (e := 54) (by decide +kernel) (by decide +kernel) h53
  have h55 := st (c := 1100000) (e := 55) (by decide +kernel) (by decide +kernel) h54
  exact h55
noncomputable def bF (u v x : Nat) : Nat := raw% (u*fC)/(v*force x pw)+1
theorem bF_eq : bound = bF := by
  funext u v x
  unfold bound bF
  rw [Nat.mul_assoc u,fC_eq,pw_eq,frc]; rfl
noncomputable def dF (d w z : Nat) : Nat := raw% Nat.pow (d-z) 2-Nat.pow (z+w) 2
theorem dF_eq : deficit = dF := by funext d w z; rfl
/-- unfold a row test with the fast bound, then decide it in the kernel -/
macro "row_decide" "[" ds:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| (simp (config := { decide := false }) only [Input.passed,Input.safe,Input.test,Input.H,Input.acceptNarrow,Input.acceptWide,Input.O,Input.B,bF_eq,dF_eq,$ds,*]; decide +kernel))
end BW.Row
