/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.EPa
public import WitsBenchmark.EL
public import WitsBenchmark.EQt
public import WitsBenchmark.EB_M

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 2000000
/-! Endpoint matrix, part 31: integer checks of the final tables. -/
open Finset
namespace Wits.Gaussian.V14.Red.EP
/-- sum with continuation; every summand is evaluated once -/
def sumK (g : Nat → P2) (n : Nat) (k : P2 → Nat) (acc : P2) : Nat := Nat.rec (motive := fun _ => P2 → Nat) k (fun j ih a => fp (g j) fun x => fp (pad2 a x) ih) n acc
def horK (g : Nat → P2) (e : P2) (m n : Nat) (k : P2 → Nat) (acc : P2) : Nat :=
  Nat.rec (motive := fun _ => P2 → Nat) k (fun j ih a => fp (pad2 (pmu a e) (psc (Nat.pow S (Nat.sub m j)) (g j))) ih) n acc
theorem sumK_eq (g : ℕ → P2) (k : P2 → ℕ) : ∀ n acc, sumK g n k acc = k (sumP g n acc)
  | 0,_ => rfl
  | n+1,acc => by
    have h₁ : sumK g (n+1) k acc = sumK g n k (pad2 acc (g n)) := by change fp (g n) (fun x => fp (pad2 acc x) (sumK g n k)) = _; rw [fp_eq,fp_eq]
    have h₂ : sumP g (n+1) acc = sumP g n (pad2 acc (g n)) := by change fp _ (sumP g n) = _; rw [fp_eq]
    rw [h₁,h₂,sumK_eq g k n]
theorem horK_eq (g : ℕ → P2) (e : P2) (m : ℕ) (k : P2 → ℕ) : ∀ n acc, horK g e m n k acc = k (hor g e m n acc)
  | 0,_ => rfl
  | n+1,acc => by
    have h₁ : horK g e m (n+1) k acc = horK g e m n k (pad2 (pmu acc e) (psc (Nat.pow S (Nat.sub m n)) (g n))) := by
      change fp _ (horK g e m n k) = _; rw [fp_eq]
    have h₂ : hor g e m (n+1) acc = hor g e m n (pad2 (pmu acc e) (psc (Nat.pow S (Nat.sub m n)) (g n))) := by
      change fp _ (hor g e m n) = _; rw [fp_eq]
    rw [h₁,h₂,horK_eq g e m k n]
def O190 : Nat := 1569275433846670190958947355801916604025588861116008628224
def O120 : Nat := 1329227995784915872903807060280344576
def O135 : Nat := 43556142965880123323311949751266331066368
def O143 : Nat := 11150372599265311570767859136324180752990208
def PU : Nat := 5192296858534827628530496329220096
def NN0 : Nat := 9782036252449034628494333247067728762765872484915947270
def D4 : Nat := 24519928653854221733733552434404946937899825954937634816
def T36 : Nat := 68719476736
def T40 : Nat := 1099511627776
def T64 : Nat := 18446744073709551616
def T80 : Nat := 1208925819614629174706176
def T105 : Nat := 40564819207303340847894502572032
def Ad (l : Nat) : Nat := Nat.add l (Nat.sub 1 (Nat.sub 6 l))
def eqN (a b : Nat) : Nat := Nat.sub 1 (adN a b)
def cin (n : Nat) : Nat := Nat.sub 1 (Nat.sub n 12)
def MM (l : Nat) : Nat := Nat.mul (Mn (Ad l)) (Mn (Nat.add (Ad l) 1))
def DD (l : Nat) : Nat := Nat.mul T105 (MM l)
/-- coefficient of the functional k of the cell n, times DD l -/
def Xc (i l n k : Nat) : P2 := Nat.rec (motive := fun _ => P2) (psc (MM l) ⟨QT (Nat.add (Nat.mul 11 n) l),QT (Nat.add (Nat.mul 11 i) l)⟩)
  (fun k _ => Nat.rec (motive := fun _ => P2) ⟨0,Nat.mul (eqN n (Nat.add (Ad l) 1)) (Nat.mul (Nat.mul (LNt l) (LNt l)) (Nat.mul T105 (Mn (Ad l))))⟩
    (fun _ _ => ⟨Nat.mul (eqN n (Ad l)) (Nat.mul (Nat.mul (LNt l) (LNt l)) (Nat.mul T105 (Mn (Nat.add (Ad l) 1)))),0⟩) k) k
def cem (i m : Nat) : Nat := cel (Nat.add (Nat.mul 2 i) (Nat.div m 6)) (Nat.mod (Nat.div m 3) 2)
def Xh (i l m : Nat) : P2 := psc (cin (cem i m)) (Xc i l (cem i m) (Nat.mod m 3))
def fix' (m : Nat) : Nat := Nat.add (Nat.mul 3 (Nat.mod (Nat.div m 3) 2)) (Nat.mod m 3)
def TTi (i m r : Nat) : P2 := ⟨TTt (Nat.add (Nat.mul 54 (Nat.add (Nat.mul 2 i) (Nat.div m 6))) (Nat.add (Nat.mul 9 (fix' m)) r)),H95⟩
def TEi (i m ed : Nat) : P2 := ⟨TEt (Nat.add (Nat.mul 12 (Nat.add (Nat.mul 2 i) (Nat.div m 6))) (Nat.add (Nat.mul 2 (fix' m)) ed)),H95⟩
def RTi (i m t : Nat) : Nat := RTt (Nat.add (Nat.mul 18 (Nat.add (Nat.mul 2 i) (Nat.div m 6))) (Nat.add (Nat.mul 3 (fix' m)) t))
def absN (a : P2) : Nat := adN a.p a.n
def LcN (i m : Nat) : Nat := Nat.add (Nat.div (runN (fun r => Nat.mul (absN (TTi i m r)) (Nat.mul (Nat.pow 11 r) (Nat.pow 80 (Nat.sub 8 r)))) 9) 1677721600000000) 1
def kapN (k : Nat) : Nat := Nat.add 10000 (Nat.mul 42 (Nat.sub 1 (Nat.sub 1 k)))
def muN (k : Nat) : Nat := Nat.mul 42 (Nat.sub 1 (Nat.sub 1 k))
def farN (i l : Nat) : Nat := runN (fun c => runN (fun k => Nat.mul (absN (Xc i l c k)) (Nat.mul (kapN k) (FTt (Nat.add (Nat.mul 39 i) (Nat.add (Nat.mul 3 c) k))))) 3) 13
/-- radius and size of a combination -/
def rrN (i l : Nat) (ρ L : Nat → Nat) : Nat := Nat.add (farN i l) (runN (fun m => Nat.mul (absN (Xh i l m)) (Nat.mul (Nat.add (Nat.mul (kapN (Nat.mod m 3)) (ρ m)) (Nat.mul (muN (Nat.mod m 3)) (L m))) T36)) 12)
def wwN (i l : Nat) (L : Nat → Nat) : Nat := runN (fun m => Nat.mul (absN (Xh i l m)) (L m)) 12
def gP (i l r : Nat) : P2 := ⟨gTt (Nat.add (Nat.mul 9 (Nat.add (Nat.mul 11 i) l)) r),O190⟩
def qP (i l : Nat) : P2 := ⟨q0t (Nat.add (Nat.mul 11 i) l),O190⟩
def QP (i l : Nat) : P2 := ⟨QT (Nat.add (Nat.mul 11 i) l),O120⟩
def Dl1 (l : Nat) : Nat := Nat.mul (Nat.mul (Nat.mul (Nat.mul D4 125) (LNt l)) (DD l)) T64
def chk1 (i l : Nat) : Nat := bnd (Dl1 l) fun Dl =>
  Nat.add (Nat.add (runN (fun r => sumK (fun m => fp (Xh i l m) fun x => fp (TTi i m r) fun y => pmu x y) 12 (fun G => nearN (psc Dl (gP i l r)) (psc (Nat.mul (Nat.mul NN0 PU) (Nat.mul T80 T40)) G) Dl) ⟨0,0⟩) 9)
    (nearN (psc (Nat.mul (Nat.mul 25 T105) (LNt l)) (qP i l)) (psc (Nat.mul PU (Nat.mul T80 T40)) (QP i l)) (Nat.mul (Nat.mul 25 T105) (LNt l))))
   (Nat.sub (Nat.add (Nat.add (Nat.mul (Nat.mul (Nat.mul (Nat.add NN0 1) PU) T80) (rrN i l (fun m => Nat.add (RTi i m 0) 2) (LcN i)))
      (Nat.mul (Nat.mul (Nat.mul (Nat.mul PU T80) (wwN i l (LcN i))) T36) 10000)) (Nat.mul 2 (Nat.mul (Nat.mul Dl T36) 10000))) (Nat.mul (GR (Nat.add (Nat.mul 11 i) l)) (Nat.mul (Nat.mul Dl T36) 10000)))
def S12 : Nat := Nat.mul 8 (Nat.pow S 12)
def ZP (i j l : Nat) : P2 := ⟨GZ (Nat.add (Nat.mul 11 (Nat.add (Nat.mul 48 i) j)) l),O135⟩
def chk2 (i j : Nat) : Nat := fp (dP2 i j) fun d => fp (c8 d) fun a => runN (fun l =>
  horK (gP i l) d 8 9 (fun b => fp (pmu a b) fun v => nearN (psc (Nat.mul T40 S12) (ZP i j l)) (pad2 (psc S12 (qP i l)) (png v)) (Nat.mul T40 S12)) ⟨0,0⟩) 11
end Wits.Gaussian.V14.Red.EP
