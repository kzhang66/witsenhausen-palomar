/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14SavingPureCheckMills
public import WitsBenchmark.V14SavingPureExp

@[expose] public section

namespace Wits.Gaussian.V14.Geo.OuterTrial.Calc
open Saving.Hard.Price Saving.Hard.Price.Acc
set_option maxHeartbeats 240000000
set_option maxRecDepth 16000
set_option Elab.async false

structure F where
  top : Nat
  bot : Nat
  pos : 0 < bot

def frac (n d : Nat) : F := ⟨n,max 1 d,Nat.le_max_left 1 d⟩
def k (n : Nat) : F := ⟨n,1,by decide⟩
def g (n : Nat) := frac n 1000
def plus (a b : F) : F :=
  ⟨a.top*b.bot+b.top*a.bot,a.bot*b.bot,Nat.mul_pos a.pos b.pos⟩
def minus (a b : F) : F :=
  ⟨a.top*b.bot-b.top*a.bot,a.bot*b.bot,Nat.mul_pos a.pos b.pos⟩
def times (a b : F) : F :=
  ⟨a.top*b.top,a.bot*b.bot,Nat.mul_pos a.pos b.pos⟩
def below (a b : F) : Prop := a.top*b.bot < b.top*a.bot
instance (a b : F) : Decidable (below a b) := by unfold below;infer_instance
instance : Mul F := ⟨times⟩
instance : Add F := ⟨plus⟩
instance : Sub F := ⟨minus⟩

def coeff (r i : Nat) := (convertPair (2*r) i).1
def loH (r : Nat) := frac (coeff r 71).1 (coeff r 71).2
def hiH (r : Nat) := frac (coeff r 70).1 (coeff r 70).2
def hiM (r : Nat) := frac (25*(coeff r 71).2) (coeff r 71).1
def jump (r w : Nat) := (w*w-r*r)/25
def fall (r w : Nat) := frac (hiE (jump r w)) Q
def rise (r w : Nat) := frac Q (loE (jump r w+1))
def ratio (r w : Nat) := hiM r * hiH w * rise r w * frac 1 25
def common (w : Nat) := k 25 + g w*g w
def charge (r w : Nat) :=
  (common w * hiM w - k 25 * g w) * hiH r * fall r w * frac 1 25
def reward (r w : Nat) := loH r * g (2*w-r)
def payment (r w : Nat) := hiH r * g (2*w-r)

def density (x : Nat) := g 399 * frac (hiE (x*x)) Q
def tailPrice (x : Nat) := (g 10 + frac 1000 x)*density x
def side (x : Nat) := density x *
  (frac 14400000 x + frac 480000000 (x*x) + frac 8000000000 (x*x*x))
def zone (R S : F) (d m : Nat) :=
  R*tailPrice m + S*tailPrice (m-d)
def triple (R S : F) (d v m n : Nat) :=
  g 750*tailPrice (v-m) + g 250*tailPrice (v-n) +
  g 250*zone R S d m + g 750*zone R S d n
def table (A q L v m n : Nat) :=
  let R := g 1001*ratio (A-L) (A+q)
  let S := ratio A (A+q)
  let price := triple R S (q/5) v m n
  g (v+460)*g (v+460)*price + side (v-1500) + side (18000-v)

def source (a b d e f h : Nat) (price : F) :=
  below (g 40*(charge a b + common e + payment f h + charge f h) + price)
        (g 40*(common h + reward d e))

def amount (l A q L v t m n : Nat) :=
  source (l+q-25) (l+v-25) (A+q) (A+v+25) (l+q) (l+q+t)
    (table A q L v m n)

end Wits.Gaussian.V14.Geo.OuterTrial.Calc
