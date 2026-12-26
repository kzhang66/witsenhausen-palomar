/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.CP75Rapid
public import WitsBenchmark.CP85TallyBase

@[expose] public section

/-! Import the Init integer predicates without trusting a computation.
The two APIs are connected by the identities below on arbitrary inputs. -/
namespace Wits.Gaussian.V14.Adjacent.OneSided.LaterVerified.Restored
set_option maxHeartbeats 15000000
set_option maxRecDepth 65000
set_option autoImplicit false
set_option Elab.async false

def Trial.tally (r : Trial) : Tally.Trial :=
  ⟨r.w,r.W,r.S,r.T,r.U,r.t,r.A,r.α,r.l,r.β,r.m₁,r.m₂,r.V,r.F,r.v,r.d,r.vl,r.vr,r.fl,r.fr⟩

theorem tally_balance (a l U : ℤ) (g : ℕ → ℤ) (n : ℕ) :
    Tally.rapidBalance a l U g n = rapidBalance a l U g n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Tally.rapidBalance,rapidBalance,ih]; rfl

theorem Trial.from_tally {r : Trial} (h : r.Small) (q : r.tally.Fast) : r.Likelihood := by
  apply Trial.fast_sound h
  simp only [Tally.Trial.Fast,tally_balance] at q
  exact q

def CenterRange.tally : CenterRange → Tally.CenterRange
  | .early => .early
  | .middle => .middle
  | .late => .late

def Offer.tally (p : Offer) : Tally.Offer :=
  ⟨p.k.tally,p.w,p.W,p.X,p.Y,p.m₁,p.m₂,p.V,p.F,p.D⟩

theorem tally_side (B D e l h u v : ℤ) :
    Tally.sideAmount B D e l h u v = sideAmount B D e l h u v := by
  rw [Tally.sideAmount,sideAmount,Tally.smallAmount,smallAmount,abs_eq_max_neg]
  rfl

theorem Offer.tally_percent (p : Offer) : p.tally.k.percent = p.k.percent := by
  cases p with
  | mk k => cases k <;> rfl

theorem Offer.tally_gap (p : Offer) : p.tally.k.leftGap = p.k.leftGap := by
  cases p with
  | mk k => cases k <;> rfl

theorem Offer.tally_radius (p : Offer) : p.tally.radius = p.radius := by
  rw [Tally.Offer.radius,Offer.radius,abs_eq_max_neg,abs_eq_max_neg]
  rfl

theorem Offer.tally_right (p : Offer) (z h : ℤ) : p.tally.quickR z h = p.quickR z h := by
  rw [Tally.Offer.quickR,Offer.quickR,p.tally_radius,p.tally_percent]
  rfl

theorem Offer.tally_left (p : Offer) (z h : ℤ) : p.tally.quickL z h = p.quickL z h := by
  rw [Tally.Offer.quickL,Offer.quickL,p.tally_percent]
  rfl

theorem Offer.tally_price (p : Offer) (l h : ℤ) :
    p.tally.quickPrice l h = p.quickPrice l h := by
  rw [Tally.Offer.quickPrice,Offer.quickPrice,tally_side,tally_side,
    p.tally_right,p.tally_right,p.tally_left,p.tally_left,p.tally_gap]
  rfl

theorem Offer.tally_slab (p : Offer) (a b : ℕ) : p.tally.quickSlab a b = p.quickSlab a b := by
  rw [Tally.Offer.quickSlab,Offer.quickSlab,p.tally_price]
  rfl

theorem Offer.tally_bill (p : Offer) (a : ℕ) (xs : List ℕ) :
    p.tally.quickBill a xs = p.quickBill a xs := by
  induction xs generalizing a with
  | nil => rfl
  | cons b xs ih => rw [Tally.Offer.quickBill,Offer.quickBill,p.tally_slab,ih]

theorem Offer.from_tally {p : Offer} {a : ℕ} {xs : List ℕ} {v : ℤ}
    (h : p.tally.quickBill a xs ≤ v) : p.bill a xs ≤ v :=
  Offer.quick_le ((p.tally_bill a xs).symm.trans_le h)

end Wits.Gaussian.V14.Adjacent.OneSided.LaterVerified.Restored
