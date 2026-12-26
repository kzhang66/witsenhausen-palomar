/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.CP62NoiseJoint

@[expose] public section

-- V14StableRapid.lean
section

/-! Verify common exponent ranges just once. The specialized evaluator uses
the identical 22 downward-rounded squares of the old source calculation. -/
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Adjacent.OneSided.LaterVerified.Restored
open Parameters Fees.Fixed
set_option maxHeartbeats 3600000
set_option maxRecDepth 60000
set_option autoImplicit false
set_option Elab.async false

theorem raise_increasing {u v : ℕ} (h : u ≤ v) (n : ℕ) :
    Fees.Fixed.raise u n ≤ Fees.Fixed.raise v n := by
  induction n with
  | zero => exact h
  | succ n ih =>
    rw [Fees.Fixed.raise,Fees.Fixed.raise]
    exact Nat.div_le_div_right (Nat.mul_le_mul ih ih)

theorem arbitrary_lower {z : ℤ} (hz : -(32*s*s) ≤ z) :
    lowerOK z ∧ 0 < Fees.Fixed.low z := by
  let d := (s+s)*(2^repeats:ℕ)
  have hp : 0 < d := by decide
  have hu : -4000000000000 ≤ z/d := (Int.le_ediv_iff_mul_le hp).mpr
    ((by decide : (-4000000000000:ℤ)*d ≤ -(32*s*s)).trans hz)
  have hl : 999996000000000000 ≤ s+z/d := by
    have hs : s = 1000000000000000000 := by decide
    linarith only [hs,hu]
  have ht : (arg z:ℤ) = s+z/d := Int.toNat_of_nonneg (by linarith only [hl] : 0 ≤ s+z/d)
  constructor
  · unfold lowerOK Fees.Fixed.scatter twice
    rw [ht]
    have he := Int.ediv_mul_le z hp.ne'
    unfold d at he ⊢
    unfold Fees.Fixed.s at he ⊢
    linarith only [he]
  have ha : 999996000000000000 ≤ arg z := by omega
  exact lt_of_lt_of_le (by decide +kernel : 0 < scaledExp 999996000000000000)
    (raise_increasing ha repeats)

theorem arbitrary_upper {z : ℤ} (hz : z ≤ 32*s*s) : upperOK z := by
  obtain ⟨hl,hp⟩ := arbitrary_lower (neg_le_neg hz)
  refine ⟨hl,?_⟩
  have hh := (Nat.div_lt_iff_lt_mul hp).mp
    (Nat.lt_succ_self ((Fees.Fixed.scale*Fees.Fixed.scale-1)/Fees.Fixed.low (-z)))
  change Fees.Fixed.scale*Fees.Fixed.scale-1 < high z*Fees.Fixed.low (-z) at hh
  omega

theorem permit_range {a l : ℤ} {n : ℕ} (ha : 0 ≤ a ∧ a ≤ 4100) (hl : 0 ≤ l ∧ l ≤ 610)
    (hn : (n:ℤ) ≤ l+575) : permits a l n=true := by
  have h (i : ℕ) (hi : i ≤ n) : |argW a l i| ≤ 32*s*s := by
    have h₀ : |(i:ℤ)-l| ≤ 610 := abs_le.mpr (by omega)
    have h₁ : |2*a+((i:ℤ)-l)| ≤ 8810 := abs_le.mpr (by omega)
    rw [argW,abs_mul,abs_mul,abs_neg]
    have hh := mul_le_mul (mul_le_mul_of_nonneg_left h₀ (abs_nonneg (4*10^30))) h₁
      (abs_nonneg _) (by positivity)
    exact hh.trans (by decide +kernel)
  clear hn
  induction n with
  | zero => rfl
  | succ i ih =>
    have h₀ := (abs_le.mp (h i (Nat.le_succ i))).2
    have h₁ := (abs_le.mp (h (i+1) le_rfl)).1
    rw [permits,Bool.and_eq_true,decide_eq_true_eq]
    exact ⟨ih (fun j hj => h _ (hj.trans (Nat.le_succ i))),
      arbitrary_upper h₀,(arbitrary_lower h₁).1⟩

def Trial.Small (r : Trial) :=
  (0 ≤ r.A ∧ r.A ≤ 4100) ∧ (0 ≤ r.α ∧ r.α ≤ 4100) ∧
  ((r.β:ℤ) ≤ 610 ∧ (r.l:ℤ) ≤ 610) ∧
  (0 ≤ r.m₁ ∧ r.m₁ ≤ s) ∧ (0 ≤ r.m₂ ∧ r.m₂ ≤ s) ∧
  (0 ≤ inScale r.w ∧ inScale r.w ≤ s) ∧
  (0 ≤ inScale r.t ∧ inScale r.t ≤ s) ∧
  (0 ≤ inScale r.U ∧ inScale r.U ≤ s) ∧ (0 ≤ r.S ∧ inScale r.W ≤ s)
instance (r : Trial) : Decidable (r.Small) := by unfold Trial.Small;infer_instance

theorem tilt_small {r : Trial} (h : r.Small) (n : ℕ) :
    tiltTest r.l r.S r.T r.W (inScale r.w) (inScale r.t) (inScale r.U) r.m₁ r.m₂ n = true := by
  induction n with
  | zero => rfl
  | succ i hi =>
    rw [tiltTest,Bool.and_eq_true,decide_eq_true_eq]
    refine ⟨hi,arbitrary_upper ?_⟩
    obtain ⟨_,_,_,ha,hb,hw,ht,hu,hs⟩ := h
    have hp : 0 < s := by decide
    have h₀ := mul_le_mul ha.2 (add_le_add ht.2 ha.2) (add_nonneg ht.1 ha.1) hp.le
    have h₁ := mul_le_mul (add_le_add hw.2 hb.2) (add_le_add hu.2 hb.2)
      (add_nonneg hu.1 hb.1) (add_nonneg hp.le hp.le)
    have hm : motion r.S r.T r.W ((i:ℤ)+1-r.l) ≤ s :=
      add_le_of_nonpos_of_le (mul_nonpos_of_nonneg_of_nonpos
        (mul_nonneg hs.1 (by norm_num)) (min_le_right _ _))
          ((min_le_left _ _).trans hs.2)
    have h₂ := mul_le_mul (add_le_add ha.2 hm) (add_le_add ht.2 ha.2)
      (add_nonneg ht.1 ha.1) (add_nonneg hp.le hp.le)
    have h₃ : tiltInt (inScale r.w) (inScale r.t) (inScale r.U) r.m₁ r.m₂
        (motion r.S r.T r.W ((i:ℤ)+1-r.l)) ≤ 4*s*s := by
      exact max_le (max_le (by linarith only [h₀,sq_nonneg s]) (by linarith only [h₁]))
        (by linarith only [h₂])
    unfold tiltArg twice
    linarith only [h₃,sq_nonneg s]

def square₁ (n : ℕ) := Nat.div (Nat.mul n n) 1000000000000000000
def square₂ (n : ℕ) := square₁ (square₁ n)
def square₄ (n : ℕ) := square₂ (square₂ n)
def square₈ (n : ℕ) := square₄ (square₄ n)
def rapidLow (z : ℤ) := square₂ (square₄ (square₈ (square₈ (arg z))))
def rapidHigh (z : ℤ) := Nat.add (Nat.div 999999999999999999999999999999999999 (rapidLow (-z))) 1

theorem rapid_low (z : ℤ) : rapidLow z = Fees.Fixed.low z := rfl
theorem rapid_high (z : ℤ) : rapidHigh z = high z := rfl

def rapidBalance (a l U : ℤ) (g : ℕ → ℤ) : ℕ → ℤ
  | 0 => 0
  | i+1 => rapidBalance a l U g i+U*rapidLow (argW a l (i+1))-g i*rapidHigh (argW a l i)

theorem rapid_balance (a l U : ℤ) (g : ℕ → ℤ) (n : ℕ) :
    rapidBalance a l U g n = balance a l U g n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [rapidBalance,balance,ih,rapid_low,rapid_high]

def Trial.Fast (r : Trial) :=
  0 ≤ rapidBalance r.A r.β r.m₁ (negMean r.β r.S) (r.β+230) ∧
  0 ≤ rapidBalance r.α r.l r.m₂ (posMean r.l r.T r.W) (r.l+575) ∧
  0 ≤ rapidBalance r.A r.β (r.vl*s) (negPower r.β r.S r.T r.W r.v) (r.β+230) ∧
  0 ≤ rapidBalance r.α r.l (r.vr*s) (posPower r.l r.S r.T r.W r.v) (r.l+575) ∧
  0 ≤ rapidBalance r.A r.β (r.fl*s) (negPower r.β r.S r.T r.W r.d) (r.β+230) ∧
  0 ≤ rapidBalance r.α r.l (r.fr*(s*s))
    (fun i => posPower r.l r.S r.T r.W r.d i *
      (rapidHigh (tiltArg r.l r.S r.T r.W (inScale r.w) (inScale r.t) (inScale r.U) r.m₁ r.m₂ i):ℤ))
    (r.l+575)
instance (r : Trial) : Decidable (r.Fast) := by unfold Trial.Fast;infer_instance

theorem Trial.fast_sound {r : Trial} (h : r.Small) (q : r.Fast) : r.Likelihood := by
  simp only [Trial.Fast,rapid_balance,rapid_high] at q
  exact ⟨permit_range h.1 ⟨Int.natCast_nonneg _,h.2.2.1.1⟩ (by omega),
    permit_range h.2.1 ⟨Int.natCast_nonneg _,h.2.2.1.2⟩ (by omega),
    q.1,q.2.1,q.2.2.1,q.2.2.2.1,q.2.2.2.2.1,tilt_small h _,q.2.2.2.2.2⟩

end Wits.Gaussian.V14.Adjacent.OneSided.LaterVerified.Restored

end
end
-- V14StableRapidOffers.lean
section

/-! The support tests depend only on the range of each exponent and the
location of the unit knot. The invoice is still exactly the original bill. -/
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Adjacent.OneSided.LaterVerified.Restored
open Parameters Fees.Fixed
set_option maxHeartbeats 3600000
set_option maxRecDepth 80000
set_option autoImplicit false
set_option Elab.async false
variable {p : Offer} {a : ℕ} {xs : List ℕ}

def Offer.Ranges (p : Offer) := p.width ≤ 2*s ∧ p.w+p.m₂ ≤ 2*s
instance (p : Offer) : Decidable (p.Ranges) := by unfold Offer.Ranges;infer_instance

theorem Offer.allow_all (h : p.Ranges) (z H : ℤ) : p.allowed z H := by
  constructor
  · unfold rightAllowed
    exact (lt_or_ge (32*s*s) _).imp_right arbitrary_upper
  rcases lt_or_ge (near+p.t) z with hz|hz
  · exact Or.inl hz
  refine Or.inr (arbitrary_upper ?_)
  have hs : 0 ≤ s := by decide
  have hd := mul_nonneg (show 0 ≤ Fees.Fixed.gap by decide) (sub_nonneg.mpr hz)
  have hu : max (twice z + p.width - twice p.t) 0 ≤ 6*s := by
    unfold twice
    exact max_le (by linarith only [hz,h.1,show near ≤ 2*s by decide])
      (mul_nonneg (by norm_num) hs)
  have hq := mul_le_mul h.2 hu (le_max_right _ _) (mul_nonneg (by norm_num) hs)
  unfold leftArgument
  unfold twice at hq ⊢
  linarith only [hd,hq,sq_nonneg s]

def validNodes (a : ℕ) : List ℕ → Bool
  | [] => true
  | b::js => decide (a < b ∧ (noiseInt b ≤ s ∨ s ≤ noiseInt a)) && validNodes b js

theorem Offer.valid_nodes (h : p.Ranges) (hx : validNodes a xs=true) : p.grid a xs=true := by
  induction xs generalizing a with
  | nil => rfl
  | cons b xs ih =>
    rw [validNodes,Bool.and_eq_true,decide_eq_true_eq] at hx
    rw [Offer.grid,Bool.and_eq_true,decide_eq_true_eq]
    exact ⟨⟨hx.1.1,hx.1.2,arbitrary_upper ((neg_nonpos.mpr (sq_nonneg _)).trans (by decide)),
      Offer.allow_all h _ _,Or.inr (Offer.allow_all h _ _)⟩,ih hx.2⟩

def quickRight (P D B V v z H : ℤ) :=
  let ξ := rightArg D V v z H
  if 32*s*s < ξ then clip H else
    min (clip H) (ceilDiv ((s-P)*(max D (z+s)+B)*(rapidHigh ξ:ℤ)) (P*s))
def quickLeft (P B U t z H : ℤ) :=
  if z ≤ near+t then min (clip H)
    (ceilDiv (mid*(Fees.Fixed.gap+B)*(rapidHigh (leftArgument B U t z):ℤ)) (Fees.Fixed.gap*P))
  else clip H
def Offer.quickR (p : Offer) (z h : ℤ) :=
  quickRight p.k.percent p.D p.width p.V p.radius z h
def Offer.quickL (p : Offer) (z h : ℤ) :=
  quickLeft p.k.percent p.width (p.w+p.m₂) p.t z h
def Offer.quickPrice (p : Offer) (l h : ℤ) :=
  max (sideAmount p.width p.D (p.Y+p.w) l h (p.quickR h h) (p.quickR (-l) h)+
       sideAmount p.width (p.k.leftGap+p.t) (p.m₂-p.X) l h (p.quickL h h) (p.quickL (-l) h)) 0
def Offer.quickSlab (p : Offer) (a b : ℕ) :=
  2000000000000000*ceilDiv (bell*(rapidHigh (-((noiseInt a)^2)):ℤ)) s*
    p.quickPrice (noiseInt a) (noiseInt b)
def Offer.quickBill (p : Offer) (a : ℕ) : List ℕ → ℤ
  | [] => 0
  | b::rest => ((b-a:ℕ):ℤ)*p.quickSlab a b + p.quickBill b rest

theorem Offer.quick_slab (p : Offer) (a b : ℕ) : p.quickSlab a b = p.slab a b := by
  simp only [Offer.quickSlab,Offer.slab,density,Offer.quickPrice,Offer.addPrice,
    Offer.quickR,Offer.quickL,Offer.R,Offer.L,quickLeft,quickRight,boundRight,boundLeft,rapid_high]

theorem Offer.quick_bill (p : Offer) (a : ℕ) (xs : List ℕ) : p.quickBill a xs = p.bill a xs := by
  induction xs generalizing a with
  | nil => rfl
  | cons b xs ih => rw [Offer.quickBill,Offer.bill,ih,Offer.quick_slab]

theorem Offer.quick_le {v : ℤ} (h : p.quickBill a xs ≤ v) : p.bill a xs ≤ v :=
  (p.quick_bill a xs).symm.trans_le h

end Wits.Gaussian.V14.Adjacent.OneSided.LaterVerified.Restored

end
end
