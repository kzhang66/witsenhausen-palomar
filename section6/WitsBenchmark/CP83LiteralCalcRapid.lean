/- Toolchain port of an existing v14 module; statements unchanged. -/
module

@[expose] public section

-- V14NewFeesFast.lean
section
/- Integer subroutines for the two sharp later rows.  The interpretation
    in V14NewFeesInterpret proves agreement with Fixed.Grid. -/
namespace Wits.Gaussian.V14.Adjacent.OneSided.Fees.Fixed.Precise.Fast
set_option maxHeartbeats 0
set_option maxRecDepth 32000
set_option Elab.async false

def scale : Nat := 10^18
def repeats : Nat := 22

def raise (n : Nat) : Nat → Nat
| 0 => n
| j+1 => let y := raise n j; y*y/scale

def scatter (n : Nat) : Int := ((n:Int)-scale)*(2^repeats:Nat)
def scaledExp (n : Nat) := raise n repeats
def s : Int := scale
def twice (x : Int) := x+x
def four (x : Int) := twice (twice x)
def eight (x : Int) := twice (four x)
def zz (t z : Int) := (t+t)*z-t^2
def roundUp (x y : Int) : Int := -((-x)/y)
def vertex (a k x : Int) : Int :=
  let z := max 0 (roundUp ((a*x+k)*x) (s*s))
  if 0 ≤ a ∨ k ≤ 0 ∨ 0 ≤ twice (a*x)+k then z
  else max z (roundUp (k^2) (-four (a*s)*s))

structure Strip where
  l : Int
  r : Int
  X : Int
  L : Int
  U : Int
  P : Int

def fee (g : Strip) (A B K J : Int) :=
  let Q := max (vertex B (J*s-twice (min A 0*g.X)) g.L)
    (vertex B (twice (max B 0*g.X)-K*s) g.U)
  roundUp (((g.r-g.l)*g.P)*Q) (s*s)

def seed (x d : Int) : Nat := (s+x/(d*(2^repeats:Nat))).toNat
def invScale (n : Nat) := scale*scale / n+1
def start₀ (l t u : Int) := seed (min (zz t l) (zz u l)) (s+s)
def start₁ (r t u : Int) := seed (-(four (max (zz t r) (zz u r))+(u-t)^2)) (eight s)
def val₀ (l t u : Int) := scaledExp (start₀ l t u)
def val₁ (r t u : Int) := invScale (scaledExp (start₁ r t u))

def ready (l r t u : Int) : Prop :=
  twice (scatter (start₀ l t u)*s) ≤ min (zz t l) (zz u l) ∧
  eight (scatter (start₁ r t u)*s) ≤ -(four (max (zz t r) (zz u r))+(u-t)^2) ∧
  scale*scale ≤ val₁ r t u * scaledExp (start₁ r t u)

instance (l r t u : Int) : Decidable (ready l r t u) := by unfold ready; infer_instance

def loC (x y : Int) := ((max x 0)^2+(min y 0)^2-s*s)/(s+s)
def hiC (x y : Int) := roundUp (max (x^2) (y^2)-s*s) (s+s)
def loA (l e C E F : Int) := (min (C*E) (C*F)+e*l)/s
def hiA (r e D E F : Int) := roundUp (max (D*E) (D*F)+e*r) s
def loY (x t u C : Int) := (x*s+min (C*t) (C*u))/s
def hiY (y t u D : Int) := roundUp (y*s+max (D*t) (D*u)) s
def loJ (Y E F e : Int) := (twice (min (Y*E) (Y*F))+twice (e*s))/s
def hiJ (U E F e : Int) := roundUp (twice (max (U*E) (U*F))+twice (e*s)) s

def charge (t u e : Int) (g : Strip) :=
  let x := g.l-u
  let y := g.r-t
  let C := loC x y
  let D := hiC x y
  let E := val₀ g.l t u
  let F := val₁ g.r t u
  let Y := loY x t u C
  let U := hiY y t u D
  fee g (loA g.l e C E F) (hiA g.r e D E F) (loJ Y E F e) (hiJ U E F e)

inductive Grid where
| tile (g : Strip) (q : Int) (mode : Bool)
| pair (a b : Grid)

namespace Grid
def left : Grid → Int
| tile g _ _ => g.l
| pair a _ => a.left

def right : Grid → Int
| tile g _ _ => g.r
| pair _ b => b.right

def test (t u : Int) : Grid → Bool
| tile g _ _ => decide (ready g.l g.r t u)
| pair a b => a.test t u && b.test t u

def due (t u e : Int) : Grid → Int
| tile g _ _ => charge t u e g
| pair a b => a.due t u e + b.due t u e

end Grid

def arg (z : Int) := seed z (s+s)
def low (z : Int) := scaledExp (arg z)
def high (z : Int) := (scale*scale-1)/low (-z)+1
def lowerOK (z : Int) := twice (scatter (arg z)*s) ≤ z
def upperOK (z : Int) := lowerOK (-z) ∧ scale*scale ≤ high z*low (-z)
instance (z : Int) : Decidable (lowerOK z) := by unfold lowerOK; infer_instance
instance (z : Int) : Decidable (upperOK z) := by unfold upperOK; infer_instance
def bell : Int := 398944000000000000
def normal (l r p : Int) : Prop :=
  upperOK (-min (l^2) (r^2)) ∧ bell * high (-min (l^2) (r^2)) ≤ p*s
instance (l r p : Int) : Decidable (normal l r p) := by unfold normal; infer_instance
def floorTerm (B r : Int) := min 0 (zz B r)
def wide (B k l r L : Int) : Prop :=
  max (B-l) 0 ≤ L ∧ (max (max l (-l)) (max r (-r))+B)^2+twice (k*s) ≤ (L-max (B-l) 0)^2
instance (B k l r L : Int) : Decidable (wide B k l r L) := by unfold wide;infer_instance
def near : Int := 1900000000000000000
def mid : Int := 2300000000000000000
def gap : Int := 4200000000000000000
def leftArg (B H l : Int) := -(twice (gap*(l+near)))+H*max (B-(l+l)) 0
def narrow (B m H l L : Int) : Prop :=
  0 ≤ l+near ∧ upperOK (leftArg B H l) ∧
    mid*(gap+B)*high (leftArg B H l) ≤ gap*(s-m)*L
instance (B m H l L : Int) : Decidable (narrow B m H l L) := by unfold narrow;infer_instance
def first : Int := 4600000000000000000
def directTest (m r U q E F : Int) : Prop :=
  q = first ∧ 0 ≤ U ∧ U ≤ q ∧ s*s ≤ (q-U)*(q-r) ∧ m*(q-U)*E ≤ U*(s-m)*F
def inverseTest (m r U q E F : Int) : Prop :=
  r < q ∧ s*s ≤ q*(q-r) ∧ q*(q-r)-s*s ≤ U*(q-r) ∧
    s*s*(m*E) ≤ (q*(q-r)-s*s)*((s-m)*F)
instance (m r U q E F : Int) : Decidable (directTest m r U q E F) := by
  unfold directTest;infer_instance
instance (m r U q E F : Int) : Decidable (inverseTest m r U q E F) := by
  unfold inverseTest;infer_instance

def rightTest (B m r U q : Int) (mode : Bool) : Prop :=
  upperOK (zz q r) ∧ lowerOK (floorTerm B r) ∧
    if mode then inverseTest m r U q (high (zz q r)) (low (floorTerm B r))
    else directTest m r U q (high (zz q r)) (low (floorTerm B r))
instance (B m r U q : Int) (mode : Bool) : Decidable (rightTest B m r U q mode) := by
  unfold rightTest;infer_instance
def review (B m H k : Int) (g : Strip) (q : Int) (mode : Bool) : Prop :=
  g.l ≤ g.r ∧ normal g.l g.r g.P ∧ (g.r ≤ 0 ∨ 0 ≤ g.l) ∧
  (B ≤ g.X ∨ g.r ≤ 0 ∧ H ≤ g.X) ∧
  (wide B k g.l g.r g.L ∨ narrow B m H g.l g.L) ∧
  rightTest B m g.r g.U q mode
instance (B m H k : Int) (g : Strip) (q : Int) (mode : Bool) :
    Decidable (review B m H k g q mode) := by unfold review;infer_instance

namespace Grid
def survey (B m H k : Int) : Grid → Bool
| .tile g q mode => decide (review B m H k g q mode)
| .pair a b => (a.survey B m H k && b.survey B m H k) && decide (a.right = b.left)

end Grid

def Reviewed (g : Grid) (B m H k l r : Int) :=
  g.survey B m H k = true ∧ g.left = l ∧ g.right = r
def Amount (g : Grid) (t u e n : Int) :=
  g.test t u = true ∧ g.due t u e ≤ n

instance (g : Grid) (B m H k l r : Int) : Decidable (Reviewed g B m H k l r) := by
  unfold Reviewed
  infer_instance
instance (g : Grid) (t u e n : Int) : Decidable (Amount g t u e n) := by
  unfold Amount
  infer_instance

end Wits.Gaussian.V14.Adjacent.OneSided.Fees.Fixed.Precise.Fast

end
-- V14NewFeesDualFast.lean
section
namespace Wits.Gaussian.V14.Adjacent.OneSided.Fees.Fixed.Precise.Fast
set_option maxRecDepth 32000
set_option Elab.async false

def dualCharge (t u e d : Int) (g : Strip) :=
  let x := g.l-u
  let y := g.r-t
  let C := loC x y
  let D := hiC x y
  let E := val₀ g.l t u
  let F := val₁ g.r t u
  let Y := loY x t u C
  let U := hiY y t u D
  fee g (loA g.l e C E F - d) (hiA g.r e D E F - d) (loJ Y E F e) (hiJ U E F e)

def Grid.dualDue (t u e d : Int) : Grid → Int
| .tile g _ _ => dualCharge t u e d g
| .pair a b => a.dualDue t u e d + b.dualDue t u e d

def DualAmount (g : Grid) (t u e d n : Int) :=
  g.test t u = true ∧ g.dualDue t u e d ≤ n
instance (g : Grid) (t u e d n : Int) : Decidable (DualAmount g t u e d n) := by
  unfold DualAmount
  infer_instance

end Wits.Gaussian.V14.Adjacent.OneSided.Fees.Fixed.Precise.Fast

end
-- V14LiteralRapid.lean
section
/- Direct primitive Nat division for all 22 downward squarings.
Every final predicate is the one used in the original integer tables.
The equalities to the recursive functions are by definitional equality,
with a structural induction for each of the four grid traversals. -/
namespace Wits.Gaussian.V14.Adjacent.OneSided.Fees.Fixed.Precise.Fast.Unroll
set_option maxHeartbeats 0
set_option maxRecDepth 32000
set_option Elab.async false

def sq1 (m : Nat) := Nat.div (Nat.mul m m) 1000000000000000000
def sq2 (m : Nat) := sq1 (sq1 m)
def sq4 (m : Nat) := sq2 (sq2 m)
def sq8 (m : Nat) := sq4 (sq4 m)
def exp22 (m : Nat) := sq2 (sq4 (sq8 (sq8 m)))
def inverse (m : Nat) := Nat.add (Nat.div 1000000000000000000000000000000000000 m) 1
def lower (z : Int) := exp22 (arg z)
def upper (z : Int) := Nat.add (Nat.div 999999999999999999999999999999999999 (lower (-z))) 1

theorem sameExp (m : Nat) : exp22 m = scaledExp m := rfl
theorem sameUpper (z : Int) : upper z = high z := rfl

def support (l r t u : Int) : Prop :=
  twice (scatter (start₀ l t u)*s) ≤ min (zz t l) (zz u l) ∧
  eight (scatter (start₁ r t u)*s) ≤ -(four (max (zz t r) (zz u r))+(u-t)^2) ∧
  1000000000000000000000000000000000000 ≤ inverse (exp22 (start₁ r t u))*exp22 (start₁ r t u)

instance (l r t u : Int) : Decidable (support l r t u) := by unfold support; infer_instance

def test (t u : Int) : Grid → Bool
| .tile g _ _ => decide (support g.l g.r t u)
| .pair a b => test t u a && test t u b

theorem sameTest (g : Grid) (t u : Int) : test t u g = g.test t u := by
  induction g with
  | tile d q b => rfl
  | pair a b ha hb => rw [test,Grid.test,ha,hb]

def cost (t u e d : Int) (g : Strip) :=
  let x := g.l-u
  let y := g.r-t
  let C := loC x y
  let D := hiC x y
  let E : Int := exp22 (start₀ g.l t u)
  let F : Int := inverse (exp22 (start₁ g.r t u))
  let Y := loY x t u C
  let U := hiY y t u D
  fee g (loA g.l e C E F - d) (hiA g.r e D E F - d) (loJ Y E F e) (hiJ U E F e)

def sum (t u e d : Int) : Grid → Int
| .tile g _ _ => cost t u e d g
| .pair a b => sum t u e d a + sum t u e d b

theorem sameDual (g : Grid) (t u e d : Int) : sum t u e d g = g.dualDue t u e d := by
  induction g with
  | tile => rfl
  | pair a b ha hb => rw [sum,Grid.dualDue,ha,hb]

theorem sameDue (g : Grid) (t u e : Int) : sum t u e 0 g = g.due t u e := by
  induction g with
  | tile g q b =>
    rw [sum,cost,Grid.due,charge]
    simp only [Int.sub_zero]
    rfl
  | pair a b ha hb => rw [sum,Grid.due,ha,hb]

def accepted (z : Int) := lowerOK (-z) ∧ 1000000000000000000000000000000000000 ≤ upper z * lower (-z)
instance (z : Int) : Decidable (accepted z) := by unfold accepted; infer_instance

def gaussian (l r p : Int) : Prop :=
  accepted (-min (l^2) (r^2)) ∧ bell * upper (-min (l^2) (r^2)) ≤ p*s
instance (l r p : Int) : Decidable (gaussian l r p) := by unfold gaussian; infer_instance
def thin (B m H l L : Int) : Prop :=
  0 ≤ l+near ∧ accepted (leftArg B H l) ∧
    mid*(gap+B)*upper (leftArg B H l) ≤ gap*(s-m)*L
instance (B m H l L : Int) : Decidable (thin B m H l L) := by unfold thin;infer_instance

def right (B m r U q : Int) (mode : Bool) : Prop :=
  accepted (zz q r) ∧ lowerOK (floorTerm B r) ∧
    if mode then inverseTest m r U q (upper (zz q r)) (lower (floorTerm B r))
    else directTest m r U q (upper (zz q r)) (lower (floorTerm B r))
instance (B m r U q : Int) (mode : Bool) : Decidable (right B m r U q mode) := by
  unfold right;infer_instance

def leaf (B m H k : Int) (g : Strip) (q : Int) (mode : Bool) : Prop :=
  g.l ≤ g.r ∧ gaussian g.l g.r g.P ∧ (g.r ≤ 0 ∨ 0 ≤ g.l) ∧
  (B ≤ g.X ∨ g.r ≤ 0 ∧ H ≤ g.X) ∧
  (wide B k g.l g.r g.L ∨ thin B m H g.l g.L) ∧
  right B m g.r g.U q mode
instance (B m H k : Int) (g : Strip) (q : Int) (mode : Bool) :
    Decidable (leaf B m H k g q mode) := by unfold leaf;infer_instance

def boxes (B m H k : Int) : Grid → Bool
| .tile g q mode => decide (leaf B m H k g q mode)
| .pair a b => (boxes B m H k a && boxes B m H k b) && decide (a.right = b.left)

theorem sameSurvey (g : Grid) (B m H k : Int) : boxes B m H k g = g.survey B m H k := by
  induction g with
  | tile => rfl
  | pair a b ha hb => rw [boxes,Grid.survey,ha,hb]

theorem reviewed {g : Grid} {B m H k l r : Int}
    (h : boxes B m H k g = true ∧ g.left=l ∧ g.right=r) : Reviewed g B m H k l r :=
  ⟨(sameSurvey _ _ _ _ _).symm.trans h.1,h.2⟩

theorem dualAmount {g : Grid} {t u e d n : Int}
    (h : test t u g = true ∧ sum t u e d g ≤ n) : DualAmount g t u e d n :=
  ⟨(sameTest _ _ _).symm.trans h.1,by rw [←sameDual];exact h.2⟩

theorem amount {g : Grid} {t u e n : Int}
    (h : test t u g = true ∧ sum t u e 0 g ≤ n) : Amount g t u e n :=
  ⟨(sameTest _ _ _).symm.trans h.1,by rw [←sameDue];exact h.2⟩

end Wits.Gaussian.V14.Adjacent.OneSided.Fees.Fixed.Precise.Fast.Unroll

end
