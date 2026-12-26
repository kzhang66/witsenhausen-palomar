/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.V14CP98Pure007_F
public import WitsBenchmark.V14CP98Pure008_F
public import WitsBenchmark.V14CP98Pure009_F
public import WitsBenchmark.V14CP98Pure010_F

@[expose] public section

namespace Wits.Gaussian.V14.FitPath.Affine.Polar.Masked
open Wits.Gaussian.V14.FitPath.Affine Wits.Gaussian.V14.FitPath.Affine.Polar Wits.Gaussian.V14.FitPath.Affine.Polar.Pocket
set_option maxRecDepth 8800
set_option maxHeartbeats 24000000
set_option exponentiation.threshold 270000
set_option Elab.async false
set_option simprocs false

/-! The band test of `V14CP98Pure006_F_M` with bit masks in place of remainders by powers of two. -/

/-- `x % 2^k`, computed with a mask. -/
def low (x k : Nat) : Nat := Nat.land x (Nat.sub (Nat.shiftLeft 1 k) 1)
theorem low_eq (x k : Nat) : low x k = x % (1 <<< k) := by
  show x &&& ((1 <<< k) - 1) = _
  rw [Nat.one_shiftLeft]; exact Nat.and_two_pow_sub_one_eq_mod x k

def dbl : Nat → Nat
  | 0 => 1
  | n+1 => let y := dbl n; y ||| (y <<< (128*2^n))

def ones : Nat := low (dbl 11) (128*1203)
theorem ones_eq : ones = Wide.ones := by decide +kernel

def mask : Nat := Wide.top*ones
theorem mask_eq : mask = Wide.mask := by unfold mask Wide.mask; rw [ones_eq]

def test (x y : Nat) : Bool := ((mask-y+x) &&& mask) == mask
theorem test_eq : test = Wide.test := by funext x y; unfold test Wide.test; rw [mask_eq]

def sign (x y : Nat) : Nat := ((mask + low y (128*1203) - low x (128*1203)) >>> 127) &&& ones
theorem sign_eq : sign = Wide.sign := by
  funext x y; unfold sign Wide.sign Wide.modulus; rw [mask_eq,ones_eq,low_eq,low_eq]

def select (x y : Nat) : Nat := (x ^^^ y) &&& ((Wide.base-1)*sign x y)
theorem select_eq : select = Wide.select := by funext x y; unfold select Wide.select; rw [sign_eq]

def minimum (x y : Nat) : Nat := y ^^^ select x y
theorem minimum_eq : minimum = Wide.minimum := by funext x y; unfold minimum Wide.minimum; rw [select_eq]

def maximum (x y : Nat) : Nat := x ^^^ select x y
theorem maximum_eq : maximum = Wide.maximum := by funext x y; unfold maximum Wide.maximum; rw [select_eq]

def read (x j : Nat) : Nat := low (x >>> (128*j)) 128
theorem read_eq : read = Wide.read := by
  funext x j; unfold read Wide.read Wide.base; rw [low_eq,Nat.one_shiftLeft]

def spread (x : Nat) : Nat → Nat
  | 0 => low x (64*2048)
  | n+1 =>
    let h := 2^(10-n)
    let y := spread x n
    (y ||| (y <<< (64*h))) &&& Wide.weave h (n+1)
theorem spread_eq (x n : Nat) : spread x n = Wide.spread x n := by
  induction n with
  | zero => exact low_eq _ _
  | succ n ih => unfold spread Wide.spread; rw [ih]

def expand (x : Nat) : Nat := spread x 11
theorem expand_eq : expand = Wide.expand := by funext x; exact spread_eq x 11

def fixed (x : Nat) := x*ones
theorem fixed_eq : fixed = Polar.fixed := by funext x; unfold fixed Polar.fixed; rw [ones_eq]

def free (x : Nat) := low x (128*1201)
theorem free_eq : free = Polar.free := by funext x; exact low_eq _ _

def shifted (v i x : Nat) := v ^^^ digit (read v i ^^^ x) i
theorem shifted_eq : shifted = Polar.shifted := by
  funext v i x; unfold shifted Polar.shifted; rw [read_eq]

def addRows (x : Nat) := free x ||| digit (read x 700) 1201 ||| digit (read x 763) 1202
theorem addRows_eq : addRows = Polar.addRows := by
  funext x; unfold addRows Polar.addRows; rw [free_eq,read_eq]

def switchOne (v : Nat) := shifted v 700 (read v 1201)
theorem switchOne_eq : switchOne = Polar.switchOne := by
  funext x; unfold switchOne Polar.switchOne; rw [shifted_eq,read_eq]

def switchTwo (v : Nat) := shifted v 763 (read v 1202)
theorem switchTwo_eq : switchTwo = Polar.switchTwo := by
  funext x; unfold switchTwo Polar.switchTwo; rw [shifted_eq,read_eq]

def adjusted (v r : Nat) :=
  if r < 40 then v else if r < 42 then switchTwo v else switchOne (switchTwo v)
theorem adjusted_eq : adjusted = Polar.adjusted := by
  funext v r; unfold adjusted Polar.adjusted; rw [switchTwo_eq,switchOne_eq]

def shadow (v : Nat) := switchOne (switchTwo v)
theorem shadow_eq : shadow = Polar.shadow := by
  funext v; unfold shadow Polar.shadow; rw [switchTwo_eq,switchOne_eq]

def invert (x : Nat) := low (mirrorWord x 2) (128*1201)
theorem invert_eq : invert = Polar.invert := by funext x; exact low_eq _ _

def segment (l r v : Nat) := (low (fixed v) (128*(r+1-l))) <<< (128*l)
theorem segment_eq : segment = Polar.segment := by
  funext l r v; unfold segment Polar.segment; rw [low_eq,fixed_eq]

def targets (s : Nat) := maximum
  (maximum (segment 500 (700+s) (inner s)) (segment 470 (730+s) (outer s)))
  (maximum (segment (730+s) (763+s) (if s ≤ 145 then 16722773451 else 0))
    (segment (763+s) (800+s) (if s ≤ 140 then 16715569584 else 0)))
theorem targets_eq : targets = Polar.targets := by
  funext s; unfold targets Polar.targets; rw [maximum_eq,segment_eq]

def threshold (s x : Nat) := low (fixed x) (128*(1201-s))
theorem threshold_eq : threshold = Polar.threshold := by
  funext s x; unfold threshold Polar.threshold; rw [low_eq,fixed_eq]

def advance (x s : Nat) := (low x (128*1203)) >>> (128*s)
theorem advance_eq : advance = Polar.advance := by
  funext x s; unfold advance Polar.advance Wide.modulus; rw [low_eq]

def disc (q : Bool) (r : Nat) := expand ((if q then rateA else rateB) >>> (64*(38+r)))
theorem disc_eq : disc = Polar.disc := by funext q r; unfold disc Polar.disc; rw [expand_eq]

def floorPage (f : Nat → Nat) : Nat → Nat
  | 0 => f 0
  | k+1 => minimum (floorPage f k) (f (k+1))
theorem floorPage_eq : floorPage = Polar.floorPage := by
  funext f k
  induction k with
  | zero => rfl
  | succ k ih => unfold floorPage Polar.floorPage; rw [ih,minimum_eq]

def sides (f : Nat → Nat) := minimum (minimum (f 0) (f 1)) (minimum (f 2) (f 3))
theorem sides_eq : sides = Polar.sides := by funext f; unfold sides Polar.sides; rw [minimum_eq]

def massSeed : Nat := expand Gallop.stations
theorem massSeed_eq : massSeed = Polar.massSeed := by unfold massSeed Polar.massSeed; rw [expand_eq]

def massMove (b : Bool) (d : Nat) := if b then massSeed <<< (128*d) else massSeed >>> (128*d)
theorem massMove_eq : massMove = Polar.massMove := by
  funext b d; unfold massMove Polar.massMove; rw [massSeed_eq]

def grain (b : Bool) (t d : Nat) := (100000000+480*Gallop.tilt b t d) * massMove b d
theorem grain_eq : grain = Polar.grain := by
  funext b t d; unfold grain Polar.grain; rw [massMove_eq]

def bag (b : Bool) (t : Nat) : Nat → Nat
  | 0 => if b then grain b t 0 else 0
  | d+1 => bag b t d + grain b t (d+1)
theorem bag_eq : bag = Polar.bag := by
  funext b t d
  induction d with
  | zero => unfold bag Polar.bag; rw [grain_eq]
  | succ d ih => unfold bag Polar.bag; rw [ih,grain_eq]

def liftFast (b : Bool) (t n : Nat) := if t<4 ∧ n<51 then bag b t (38+n) else grams b t n
theorem lift_eq : liftFast = Pocket.liftFast := by
  funext b t n; unfold liftFast Pocket.liftFast gramsFast; rw [bag_eq]

def deposit (ol : Nat → Nat) (g : Bool → Nat → Nat → Nat) (C a t l : Nat) :=
  C * ol l + a * addRows (g true t l)
theorem deposit_eq : deposit = Pocket.deposit := by
  funext ol g C a t l; unfold deposit Pocket.deposit; rw [addRows_eq]

def payment (br : Nat → Nat) (g : Bool → Nat → Nat → Nat) (C a t r : Nat) :=
  addRows (C * br r + a * g false t r) + gateword r
theorem payment_eq : payment = Pocket.payment := by
  funext br g C a t r; unfold payment Pocket.payment; rw [addRows_eq]

def savings (ol orr : Nat → Nat) (g : Bool → Nat → Nat → Nat) (C a r : Nat) :=
  sides (fun t => adjusted (floorPage (deposit ol g C a t) 50) r +
    (C * orr r + a * g false t r))
theorem savings_eq : savings = Pocket.savings := by
  funext ol orr g C a r; unfold savings Pocket.savings
  rw [sides_eq,adjusted_eq,floorPage_eq,deposit_eq]

def spending (bl br : Nat → Nat) (g : Bool → Nat → Nat → Nat) (C a l : Nat) :=
  let y := sides (fun t => floorPage (payment br g C a t) 50 +
    (C * bl l + a * addRows (g true t l)))
  minimum y (shadow y)
theorem spending_eq : spending = Pocket.spending := by
  funext bl br g C a l; unfold spending Pocket.spending
  rw [sides_eq,shadow_eq,floorPage_eq,payment_eq,addRows_eq,minimum_eq]

def debt (f h : Nat → Nat → Nat → Nat) (C b s l : Nat) :=
  minimum (h C b l + fixed (C*(2*bias)))
    (invert (f C b l) + C*(fixed (2*bias) - (low (targets s) (128*1203))))
theorem debt_eq : debt = Pocket.debt := by
  funext f h C b s l; unfold debt Pocket.debt Wide.modulus
  rw [minimum_eq,invert_eq,fixed_eq,targets_eq,low_eq]

def close (f h : Nat → Nat → Nat → Nat) (s C a b r : Nat) :=
  if r ≤ s-77 ∧ s-77-r ≤ 50 ∧ s-77-r ≤ r+31 ∧ r ≤ s-77-r+31 then
    test (f C a r + advance (debt f h C b s (s-77-r)) s)
      (threshold s (6*bias*C+(a+b)*100000000))
  else true
theorem close_eq : close = Pocket.close := by
  funext f h s C a b r; unfold close Pocket.close
  rw [test_eq,advance_eq,debt_eq,threshold_eq]

def remote (f h : Nat → Nat → Nat → Nat) (s C a b : Nat) (q : Bool) (r : Nat) :=
  if 27 ≤ r ∧ r+27+78 ≤ s then
    test (f C a r + C*disc q r +
      advance (floorPage (fun j => debt f h C b s (j+27) + C * invert (disc (!q) (j+27)))
        (min 23 (s-r-105))) s)
      (threshold s ((6*bias+bridgeTax)*C+(a+b)*100000000))
  else true
theorem remote_eq : remote = Pocket.remote := by
  funext f h s C a b q r; unfold remote Pocket.remote
  rw [test_eq,advance_eq,floorPage_eq,debt_eq,invert_eq,disc_eq,threshold_eq]

def success (f h : Nat → Nat → Nat → Nat) (s C a b : Nat) (q : Bool) : Nat → Bool
  | 0 => true
  | n+1 => close f h s C a b n && remote f h s C a b q n && success f h s C a b q n
theorem success_eq : success = Pocket.success := by
  funext f h s C a b q n
  induction n with
  | zero => rfl
  | succ n ih => unfold success Pocket.success; rw [ih,close_eq,remote_eq]

def combined (f h : Nat → Nat → Nat → Nat) (s p q u v : Nat) (d : Bool) :=
  if d then success f h s (scale p q) (little u v) (large p q u v) true 51
  else success f h s (scale p q) (large p q u v) (little u v) false 51
theorem combined_eq : combined = Pocket.combined := by
  funext f h s p q u v d; unfold combined Pocket.combined; rw [success_eq]

def slip := combined (savings openL openR liftFast) (spending backL backR liftFast)
theorem slip_eq : slip = fullCharge openL openR backL backR Pocket.liftFast := by
  unfold slip fullCharge; rw [combined_eq,savings_eq,spending_eq,lift_eq]

end Wits.Gaussian.V14.FitPath.Affine.Polar.Masked
