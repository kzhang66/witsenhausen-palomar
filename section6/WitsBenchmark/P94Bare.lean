/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14GeoBareBase
public import WitsBenchmark.V14SavingHardData_M

@[expose] public section

namespace Wits.Gaussian.V14.P1B94.Isolated
open Wits.Gaussian.V14.Geo.Bare
local notation "ℕ" => Nat
set_option maxRecDepth 55000
set_option maxHeartbeats 300000000
set_option Elab.async false
def width40 (i j : ℕ) := qUpper40 i-qLower40 j
def Locks (P : ℕ → ℕ) := ∀ t, ticketOK (P t) = true
def fold (f : Nat → Nat) (n : Nat) : Nat := Nat.rec 0 (fun i v => Nat.add v (f i)) n
def ticket (W N i : ℕ) := (W >>> (80*(i%N))) % 2^80

def verify (P : ℕ → ℕ) (w H A k K m q : ℕ) :=
  decide (H ≤ 319 ∧ A ≤ 319 ∧ K ≤ 95 ∧
    ValidNodes w ∧ admitsNodes w (lowWord (5*H+1000))) &&
  walk P w H A k K m 0 q

def lagFee (i n : ℕ) := 42*(n+1)*width40 (4*i-4*(n+1)) (4*i-4*n)
def priorTest (i b m s : ℕ) :=
  (m+1000000000)*qUpper40 (4*i+b) ≤ 1000000000*qLower40 (4*i-108) ∧
  fold (lagFee i) 27 + s*qUpper40 (4*i+b) ≤ s*qLower40 (4*i-108)
instance (i b m s : ℕ) : Decidable (priorTest i b m s) := by unfold priorTest; infer_instance

def billed (f : ℕ → ℕ → ℕ) (j₀ j₁ l n u m s : ℕ) :=
  ∀ z : Fin (n-l), priorTest (l+z.val+40) j₀ m s ∧
    f (l+z.val) j₀ ≤ u ∧ f (l+z.val) j₁ ≤ u
instance (f : ℕ → ℕ → ℕ) (j₀ j₁ l n u m s : ℕ) : Decidable (billed f j₀ j₁ l n u m s) := by
  unfold billed
  infer_instance

def stepTop (B : ℕ) := B%128
def stepBill (B : ℕ) := (B>>>7)%1048576
def stepMass (B : ℕ) := (B>>>27)%68719476736
def stepLag (B : ℕ) := (B>>>63)%1024
def stepRate (B : ℕ) := (B>>>73)%17179869184

def salary (w j₀ j₁ l n : ℕ) :=
  fold (fun r => wordAt w r * leafValue slim (4*(l+40)+j₀) (r40 (n+39) j₁) r) 81

namespace Fine
def centerNat (D n : ℕ) := max (D+200*n-4900) (4900-(D+200*n))

def meetCode (D T n : ℕ) :=
  tightMeet T (sheetLo (centerNat D n)) (sheetLo (centerNat D (49-n)))

def overlapCode (D T : ℕ) :=
  natDown ((9596000000-D*D)*serial (meetCode D T) 50) 96000000000

def reach (s D : ℕ) := (250*(D+2)+s+9)/10
def rebate (m s d D K T : ℕ) :=
  m*((2500*d-17500)^2*(overlapCode (reach s D) T*1000000000-T*tailBound d)-
    T*(K+1)*10^23)/10^26

def meter (w j₀ j₁ l n u m s d D K T : ℕ) :=
  n ≤ 74 ∧ 126 ≤ d ∧ reach s D ≤ 10000 ∧ 0 < T ∧
  (10*u+6002)*10000000000 < salary w j₀ j₁ l n + rebate m s d D K T
instance (w j₀ j₁ l n u m s d D K T : ℕ) : Decidable (meter w j₀ j₁ l n u m s d D K T) := by
  unfold meter
  infer_instance

end Fine
namespace Quick
def lagTab (i : ℕ) := (0x4b24410b07dc66004dfec3deb1f5360050ecd8b3b1e8620053eea18baad0ae0057043b9b898e64005a2dbf11f262d6005d6b3ede23303c0060bcc87771bf1400642263a58e62e200679c1249b45fd4006b29d028f26088006ecb92b7b57e8c00728148e6c2996200764adaf1c9e0ac007a282a2fc081f4007e1910e52d3c3000821d6218946552008634e9692f8606008a5f6ae81d3f24008e9ca2f434ff4e0092ec4618aa42b600974e00eea9da3a009bc178021b438400a04647b9af16d600a4dc0442623b6400a982397e9c728800ae386af90f3bc400b2fe13db78a06a00b7d2a6e96b7c9c00bcb58e7f3cdd6e00c1a62c953456ba00c6a3dac71a886200cbadea603ecc0600d0c3a46c0a980c00d5e449cb36783600db0f134db1456600e04331d14820be00e57fce6519bb4c00eac40a71dd4ab800f00effe70150c400f55fc16ca3b16c00fab55a9a6100f801000ed032f525c601056b2064a441ba010ac9430e5f04760110282a0991d820011586c1788ac242011ae3f0195e5db001203e979d2feee00125959503bdf2d0012ae7c0fb0fd84e013033f0431eb2fc013578f4154eeb04013ab59a8f8d64c8013fe8af22df2836014510fb052fb260014a2d45a6261f2c014f3c5526c7421801543ceed3a6c9e601592dd7a167b4a6015e0dd4ab4911940162dbabb379dab201679623a4ec7738016c3c0516601b0e0170cc1ace54d93e01754532479cf49c0179a61c363d0a30017dedad0c4b4a9e01821abd7e7ccc3401862c2b080fd864018a20d86dc0cc5c018df7ae3f77969e0191af9b585bc9ec019547955cfd05c0 >>> (64*i))%18446744073709551616

def due (f : ℕ → ℕ → ℕ) (j₀ j₁ i u m s : ℕ) :=
  decide ((m+1000000000)*qUpper40 (4*(i+40)+j₀) ≤ 1000000000*qLower40 (4*(i+40)-108) ∧
    lagTab i + s*qUpper40 (4*(i+40)+j₀) ≤ s*qLower40 (4*(i+40)-108) ∧
    f i j₀ ≤ u ∧ f i j₁ ≤ u)

def quickBilled (f : ℕ → ℕ → ℕ) (j₀ j₁ l n u m s : ℕ) :=
  Nat.rec (motive:=fun _ => Bool) true (fun z b => b && due f j₀ j₁ (l+z) u m s) (n-l)

def meterBands (f : ℕ → ℕ → ℕ) (w j₀ j₁ d D K z : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0,l,_ => decide (z ≤ l)
  | N+1,l,B =>
    (quickBilled f j₀ j₁ l (stepTop B) (stepBill B) (stepMass B) (stepLag B) &&
      decide (Fine.meter w j₀ j₁ l (stepTop B) (stepBill B) (stepMass B) (stepLag B) d D K (stepRate B))) &&
    meterBands f w j₀ j₁ d D K z N (stepTop B) (B>>>107)

end Quick
namespace Tiny
def centerNat (D n : ℕ) := max (D+50*n-4975) (4975-(D+50*n))

def meetCode (D T n : ℕ) :=
  tightMeet T (sheetLo (centerNat D n)) (sheetLo (centerNat D (199-n)))

def overlapCode (D T : ℕ) :=
  natDown ((153596000000-D*D)*serial (meetCode D T) 200) 6144000000000

def reach (s D : ℕ) := (250*(D+2)+s+9)/10
def rebate (m s d D K T : ℕ) :=
  m*((2500*d-17500)^2*(overlapCode (reach s D) T*1000000000-T*tailBound d)-
    T*(K+1)*10^23)/10^26

def meter (w j₀ j₁ l n u m s d D K T : ℕ) :=
  n ≤ 74 ∧ 126 ≤ d ∧ reach s D ≤ 10000 ∧ 0 < T ∧
  (10*u+6002)*10000000000 < salary w j₀ j₁ l n + rebate m s d D K T
instance (w j₀ j₁ l n u m s d D K T : ℕ) : Decidable (meter w j₀ j₁ l n u m s d D K T) := by
  unfold meter
  infer_instance

def meterBands (f : ℕ → ℕ → ℕ) (w j₀ j₁ d D K z : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0,l,_ => decide (z ≤ l)
  | N+1,l,B =>
    decide (billed f j₀ j₁ l (stepTop B) (stepBill B) (stepMass B) (stepLag B) ∧
      meter w j₀ j₁ l (stepTop B) (stepBill B) (stepMass B) (stepLag B) d D K (stepRate B)) &&
    meterBands f w j₀ j₁ d D K z N (stepTop B) (B>>>107)

end Tiny
structure Route where
  w : ℕ
  a : ℕ
  b : ℕ
  c : ℕ
  e : ℕ
  steps : ℕ
  code : ℕ

def Route.approved (r : Route) (P : ℕ → ℕ) :=
  verify P r.w (r.a+120) (r.b+120) r.c r.e r.steps r.code

def Route.matches (r : Route) (t k : ℕ) :=
  decide (r.a ≤ t ∧ t ≤ r.b ∧ r.c ≤ k ∧ k ≤ r.e)

structure BillSet where
  w : ℕ
  j₀ : ℕ
  j₁ : ℕ
  d : ℕ
  D : ℕ
  K : ℕ
  l : ℕ
  z : ℕ
  n : ℕ
  B : ℕ
  fine : Bool

def BillSet.approved (x : BillSet) (f : ℕ → ℕ → ℕ) :=
  decide (60 ≤ x.j₀ ∧ x.j₁ ≤ 167 ∧ x.j₁ ≤ x.j₀+1) &&
    (if x.fine then Tiny.meterBands f x.w x.j₀ x.j₁ x.d x.D x.K x.z x.n x.l x.B
     else Quick.meterBands f x.w x.j₀ x.j₁ x.d x.D x.K x.z x.n x.l x.B)

def BillSet.matches (x : BillSet) (w i j t k : ℕ) :=
  decide (w = x.w ∧ x.l ≤ i ∧ i < x.z ∧ x.j₀ ≤ j ∧ j ≤ x.j₁ ∧
    x.d ≤ j+t ∧ j+t ≤ x.D ∧ k ≤ x.K)

def opens (h i j t k : ℕ) :=
  let v := Saving.Hard.row h
  decide (h < 11963 ∧ Saving.Hard.I v = i ∧ Saving.Hard.J v = j ∧
    Saving.Hard.D v = t ∧ Saving.Hard.V v = k)

structure Book where
  W : ℕ
  tokens : ℕ
  routes : ℕ
  plans : ℕ
  r : ℕ → Route
  b : ℕ → BillSet
  floorIndex : ℕ → ℕ
  routeId : ℕ → ℕ → ℕ → ℕ
  planId : ℕ → ℕ → ℕ → ℕ → ℕ

def Book.locked (A : Book) :=
  decide (0 < A.tokens) &&
    inspectAll (fun h => ticketOK (ticket A.W A.tokens h)) A.tokens

def Book.routesOK (A : Book) :=
  inspectAll (fun h => (A.r h).approved (ticket A.W A.tokens)) A.routes

def Book.paymentsOK (A : Book) (f : ℕ → ℕ → ℕ) :=
  inspectAll (fun h => (A.b h).approved f) A.plans

def den : ℕ := 3628800*382500^5
def sineP (u : ℕ) : ℕ := den + 30240*382500^3*u^4
def sineM (u : ℕ) : ℕ := 604800*382500^4*u^2 + 720*382500^2*u^6
def sineHi (u : ℕ) : ℕ := sineP u + 10*382500*u^8
def cosP (u : ℕ) : ℕ := den + 151200*382500^3*u^4 + 90*382500*u^8
def cosM (u : ℕ) : ℕ := 1814400*382500^4*u^2 + 5040*382500^2*u^6
def cosLo (u : ℕ) : ℕ := cosM u + u^10

/-- Candidate first admissible value of t+1. Its derivation is not trusted. -/
def start (u k : ℕ) : ℕ :=
  if u=0 then 0 else
    1 + (2*u*(34-k)*(sineP u - sineM u)-1)/(153*(cosP u - cosM u))

def risk (k t : ℕ) := 10000*(35-k)^2+153*(t+1)^2

def cap (i j t : ℕ) := 4972+100*(i+1)+25*(j+t+2)

def spacing (i : ℕ) := if i < 12 then 6134 else if i < 25 then 5800 else if i < 40 then 5600 else 4600
def width (i j t : ℕ) := spacing i - 25*(j+t+2)

def retains (j t k : ℕ) : Bool := decide
  (184 ≤ j+t+2 ∧ j+t ≤ 326 ∧ 958*j^2 ≤ 1000*(400*(k+1)+(t+1)^2) ∧
    400*k+t^2 ≤ 6400+(j+1)^2)

def checks (i j t k : ℕ) : Bool := decide
  (j+t ≤ 210 ∨ j ≤ 98 ∨ 24 ≤ k ∨
    (22 ≤ k ∧ 25840000 ≤ (8200+200*i+50*(j+t+2))*1000+103*50*(t+1)))

def screens (i j t k : ℕ) : Bool := decide
  (retains j t k = true ∧ width i j t < 972 ∧ start (width i j t) k ≤ t+1 ∧
    (cap i j t ≤ 11400 → 10000*(35-16)^2 < risk k t) ∧
    (cap i j t ≤ 11800 → 10000*(35-17)^2 < risk k t) ∧
    (cap i j t ≤ 12920 → 10000*(35-22)^2 < risk k t))

def chosen (i j t k : ℕ) := screens i j t k && checks i j t k

def Book.span (A : Book) (j t k l : ℕ) : ℕ → ℕ → Bool
  | 0,n => decide (n ≤ l)
  | N+1,n =>
    if n ≤ l then true else
    if chosen (n-1) j t k then
      let e := A.planId (n-1) j t k
      let r := A.routeId j t k
      if e < A.plans then
        decide (r < A.routes ∧ A.floorIndex j ≤ n-1) && (A.r r).matches t k && (A.b e).matches (A.r r).w (n-1) j t k &&
          A.span j t k l N (max (A.b e).l (A.floorIndex j))
      else opens (e-A.plans) (n-1) j t k && A.span j t k l N (n-1)
    else true

def Book.crossing (A : Book) (j t k : ℕ) :=
  !retains j t k || (A.span j t k 0 12 12 && A.span j t k 12 13 25 &&
    A.span j t k 25 15 40 && A.span j t k 40 34 74)

def sweep (A : Book) (j t : ℕ) := inspectAll (fun k => A.crossing j t k) 32

theorem combine {f : Nat → Bool} {n : Nat} (h : f n = true)
    (h' : inspectAll f n = true) : inspectAll f (n+1) = true := by
  rw [inspectAll,h,h'];rfl
theorem join {f : Nat → Bool} (a b : Nat) (h : inspectAll f a = true)
    (h' : inspectAll (fun x => f (a+x)) b = true) : inspectAll f (a+b) = true := by
  induction b with
  | zero => exact h
  | succ b ih =>
    rw [inspectAll,Bool.and_eq_true] at h'
    exact combine h'.1 (ih h'.2)
end Wits.Gaussian.V14.P1B94.Isolated
