/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14CP98Proof006_T
public import WitsBenchmark.V14CP98Pure012_F

@[expose] public section

/- V14ChainGallopPWidths -/
section

namespace Wits.Gaussian.V14.FitPath.Affine
open Local Local.Numbers Local.Route Local.Table Local.Chain Local.Location Local.Marked
set_option maxHeartbeats 4000000
set_option maxRecDepth 7000
set_option Elab.async false
namespace Polar
open Local.Chain.Envelope Pool
variable {s j i p n k m : ℕ}
set_option exponentiation.threshold 270000
variable {x y z h w A B D : ℕ}


theorem left_flat (hk : k < 51) :
    Flat (Wide.expand (leftPage k)) 68719476736 := by
  intro j hj
  rw [Wide.expanded _ _ hj]
  exact (left_bound hk hj).trans (by decide)

theorem right_flat (hk : k < 51) :
    Flat (Wide.expand (rightPage k)) 68719476736 := by
  intro j hj
  rw [Wide.expanded _ _ hj]
  exact (right_bound hk hj).trans (by decide)

theorem unit_flat (hk : k < 51) :
    Flat (Wide.expand (Ends.cost k)) 4500000000 := by
  intro j hj
  rw [Wide.expanded _ _ hj]
  exact Ends.bound_cost hk hj

theorem deduction (hx : Flat x 4500000000) (hy : Flat y 68719476736)
    (hi : i < 1203) :
    Wide.read (fixed (2*bias) + x - (y % Wide.modulus)) i =
      2*bias + Wide.read x i - Wide.read y i := by
  have he {j : ℕ} (hj : j < 1203) : Wide.read (fixed (2*bias)+x) j =
      2*bias + Wide.read x j := by
    rw [(Flat.fixed (by decide : 2*bias ≤ 10^37)).sum_eq hx (by decide) hj]
    rw [fixed,Wide.same (by decide) hj]
  rw [Wide.sub _ (Nat.mod_lt _ (by decide)) hi,he hi,Wide.cast _ hi]
  intro j hj
  rw [he hj,Wide.cast _ hj]
  exact (hy _ hj).trans (Nat.le_add_right _ _)

theorem credit_L (hk : k < 51) : Flat (creditLeft k) 74000000000 := by
  intro j hj
  have hx := (unit_flat hk).mirror.padded
  rw [creditLeft,deduction hx (left_flat hk) hj]
  exact le_trans (Nat.sub_le _ _) (le_trans (Nat.add_le_add_left (hx _ hj) _) (by decide))

theorem credit_R (hk : k < 51) : Flat (creditRight k) 74000000000 := by
  intro j hj
  rw [creditRight,deduction (unit_flat hk) (right_flat hk) hj]
  exact le_trans (Nat.sub_le _ _) (le_trans (Nat.add_le_add_left (unit_flat hk _ hj) _) (by decide))

theorem gate_flat (n : ℕ) : Flat (gateword n) (2*barrier) := by
  have h (r : ℕ) : Flat (digit barrier r) barrier := by
    intro j _
    rw [digit_read (by decide)]
    split <;> omega
  rw [gateword]
  exact (h _).plus (h _) (by decide) (by decide)

theorem reduced (x : ℕ) : Flat (Wide.expand x) (2^64) := by
  intro j hj
  rw [Wide.expanded _ _ hj]
  exact Nat.le_of_lt (Nat.mod_lt _ (by decide : 0 < base))

theorem gram_read (b : Bool) (t k : ℕ) (hi : i < 1203) :
    Wide.read (grams b t k) i = Gallop.actual b t (38+k) i := by
  have h0 := reduced (Gallop.inclusive b (fun _ => 1) (38+k))
  have h1 := reduced (Gallop.inclusive b (Gallop.tilt b t) (38+k))
  have hx := h0.scaled (m:=100000000) (D:=10^28) (by decide) (by decide)
  have hy := h1.scaled (m:=480) (D:=10^28) (by decide) (by decide)
  rw [grams,hx.sum_eq hy (by decide) hi,h0.prod_eq (by decide) hi,h1.prod_eq (by decide) hi,
      Wide.expanded _ _ hi,Wide.expanded _ _ hi]
  rfl

theorem gram_flat (b : Bool) (t : ℕ) (hk : k < 51) : Flat (grams b t k) (4*10^18) := by
  intro j hj
  rw [gram_read _ _ _ hj,Gallop.actual_read _ _ (by omega) hj]
  have hu := Gallop.sum_cap (a:=1) b (fun _ => 1) (by omega : 38+k ≤ 88) (fun _ _ => le_rfl) j
  have hv := Gallop.sum_cap b _ (by omega : 38+k ≤ 88) (Gallop.tilt_limit b t) j
  have hw := point_max ((j:ℤ)-600)
  have hz := Nat.mul_le_mul (Gallop.tilt_limit b t 0 (by decide)) hw
  unfold Gallop.inclusiveSum
  split
  · simp only [one_mul];omega
  omega

end Polar
end Wits.Gaussian.V14.FitPath.Affine
end

/- V14ChainGallopPAccounts -/
section

namespace Wits.Gaussian.V14.FitPath.Affine
open Local Local.Numbers Local.Route Local.Table Local.Chain Local.Location Local.Marked
set_option maxHeartbeats 4000000
set_option maxRecDepth 7000
set_option Elab.async false
namespace Polar
open Local.Chain.Envelope Pool
variable {s j i p n k m : ℕ}
set_option exponentiation.threshold 270000
variable {x y z h w A B D : ℕ}


variable {C a b t r l : ℕ}

structure Size (C a : ℕ) : Prop where
  denom : C ≤ 10^21
  rate : a ≤ 10^13

theorem Size.money (h : Size C a) (hx : Flat x 74000000000) :
    Flat (C*x) (10^32) := hx.scaled (by have hd := h.denom;omega) (by decide)

theorem Size.mass (h : Size C a) (hx : Flat x (4*10^18)) :
    Flat (a*x) (10^32) := hx.scaled (by have hd := h.rate;omega) (by decide)

theorem Size.column (h : Size C a) (hx : Flat x 74000000000) (hy : Flat y (4*10^18)) :
    Flat (C*x+a*y) (10^33) :=
  (h.money hx).plus (h.mass hy) (by decide) (by decide)

theorem Size.column_read (h : Size C a) (hx : Flat x 74000000000)
    (hy : Flat y (4*10^18)) (hi : i < 1203) :
    Wide.read (C*x+a*y) i = C*Wide.read x i+a*Wide.read y i := by
  have hd := h.denom
  have hr := h.rate
  rw [(h.money hx).sum_eq (h.mass hy) (by decide) hi,
    hx.prod_eq (by omega) hi,hy.prod_eq (by omega) hi]

theorem Size.entry_limit (h : Size C a) (t : ℕ) :
    ∀ l ≤ 50, Flat (entry C a t l) (10^33) :=
  fun _ hl => h.column ((left_flat (Nat.lt_succ_of_le hl)).weaken (by decide))
    (gram_flat true t (Nat.lt_succ_of_le hl)).padded

theorem Size.pre_limit (h : Size C a) (hr : r < 51) (t : ℕ) :
    Flat (pre C a t r) (10^34) := by
  have hx := (floor_bound (h.entry_limit t) (by decide)).adjust r
  have hy := h.column ((right_flat hr).weaken (by decide)) (gram_flat false t hr)
  exact hx.plus hy (by decide) (by decide)

theorem Size.forward_limit (h : Size C a) (hr : r < 51) : Flat (forward C a r) (10^34) :=
  four (f:=fun t => pre C a t r) (fun t _ => h.pre_limit hr t) (by decide)

theorem Size.refund_limit (h : Size C a) (t : ℕ) :
    ∀ r ≤ 50, Flat (refundR C a t r) (3*10^34) := by
  intro r hr
  have hx := h.column (credit_R (Nat.lt_succ_of_le hr)) (gram_flat false t (Nat.lt_succ_of_le hr))
  exact hx.padded.plus (gate_flat r) (by decide) (by decide)

theorem Size.post_limit (h : Size C a) (hl : l < 51) (t : ℕ) :
    Flat (postPage C a t l) (4*10^34) := by
  have hx := floor_bound (h.refund_limit t) (by decide)
  have hy := h.column (credit_L hl) (gram_flat true t hl).padded
  exact hx.plus hy (by decide) (by decide)

theorem Size.reverse_limit (h : Size C a) (hl : l < 51) :
    Flat (reversePage C a l) (4*10^34) := by
  have hy := four (f:=fun t => postPage C a t l) (fun t _ => h.post_limit hl t) (by decide)
  exact hy.minimum hy.shadowed (by decide)

theorem zone_size (hi : i ≤ 1200) (r : ℕ) : zone i r < 1203 := by
  unfold zone;split_ifs <;> omega

theorem source_zone (hi : i ≤ 1200) (r : ℕ) : source (zone i r) = i := by
  unfold zone source
  split_ifs <;> omega

theorem gate_punch (hi : i ≤ 1200) (r : ℕ) : Wide.read (gateword r) (zone i r) = 0 := by
  have h (j : ℕ) : Flat (digit barrier j) barrier := by
    intro n _
    rw [digit_read (by decide)]
    split <;> omega
  rw [gateword,(h _).sum_eq (h _) (by decide) (zone_size hi r),
    digit_read (by decide),digit_read (by decide)]
  by_cases h1 : 42 ≤ r
  · rw [if_neg (by omega : ¬r < 42),if_neg (by omega : ¬r < 40)]
    unfold zone;split_ifs <;> omega
  rw [if_pos (by omega : r < 42)]
  by_cases h2 : 40 ≤ r
  · rw [if_neg (by omega : ¬r < 40)]
    unfold zone;split_ifs <;> omega
  rw [if_pos (by omega : r < 40)]
  unfold zone;split_ifs <;> omega

end Polar
end Wits.Gaussian.V14.FitPath.Affine
end

/- V14ChainGallopPBills -/
section

namespace Wits.Gaussian.V14.FitPath.Affine
open Local Local.Numbers Local.Route Local.Table Local.Chain Local.Location Local.Marked
set_option maxHeartbeats 4000000
set_option maxRecDepth 7000
set_option Elab.async false
namespace Polar
open Local.Chain.Envelope Pool
variable {s j i p n k m : ℕ}
set_option exponentiation.threshold 270000
variable {x y z h w A B D : ℕ}

variable {C a b t r l : ℕ}

def massNumerator (i l r t : ℕ) :=
  Gallop.actual true t (38+l) i + Gallop.actual false t (38+r) i

theorem Size.pre_bound (h : Size C a) (hi : i ≤ 1200) (hl : l < 51) (hr : r < 51) (t : ℕ) :
    Wide.read (pre C a t r) i ≤ C*(leftRaw (zone i r) l + rightRaw i r) + a*massNumerator i l r t := by
  have hz := zone_size hi r
  have hp : i < 1203 := by omega
  have h1 := h.entry_limit t
  have h2 := (right_flat hr).weaken (by decide : 68719476736 ≤ 74000000000)
  have h3 := (left_flat hl).weaken (by decide : 68719476736 ≤ 74000000000)
  have hm := (gram_flat true t hl).padded
  have hn := gram_flat false t hr
  rw [pre,((floor_bound h1 (by decide)).adjust r).sum_eq (h.column h2 hn) (by decide) hp,
    adjusted_read,h.column_read h2 hn hp,Wide.expanded _ _ hp,gram_read _ _ _ hp]
  apply le_trans (Nat.add_le_add_right (floor_le h1 (by decide) hz (Nat.le_of_lt_succ hl)) _)
  rw [entry,h.column_read h3 hm hz,Wide.expanded _ _ hz,addRows_read _ hz,source_zone hi,
      gram_read _ _ _ hp]
  change C*leftRaw (zone i r) l + _ + (C*rightRaw i r + _) ≤ _
  unfold massNumerator
  exact le_of_eq (by ring)

theorem Size.forward_price (h : Size C a) (i : Fin 1201) (l r : Fin 51) (t : Fin 4) :
    (Wide.read (forward C a r.val) i.val:ℤ) ≤
       (C:ℤ)*(potential (greenAt i l r) + 2*(bias:ℤ)) +
       (a:ℤ)*massNumerator i.val l.val r.val t.val := by
  have hp := four_le (f:=fun t => pre C a t r.val) (fun t _ => h.pre_limit r.isLt t)
    (by decide) (show i.val < 1203 by omega) t
  have hs := h.pre_bound (Nat.le_of_lt_succ i.isLt) l.isLt r.isLt t.val
  have hu : potential (greenAt i l r) + 2*(bias:ℤ) =
      ((leftRaw (zone i.val r.val) l.val + rightRaw i.val r.val:ℕ):ℤ) := by
    simp only [affine_green,greenBill,lhs,rhs,Int.ofNat_eq_natCast];omega
  rw [hu]
  exact_mod_cast hp.trans hs

theorem Size.post_bound (h : Size C a) (hi : i ≤ 1200) (hl : l < 51) (hr : r < 51) (t : ℕ) :
    Wide.read (postPage C a t l) (zone i r) ≤
      C*(Wide.read (creditLeft l) (zone i r) + Wide.read (creditRight r) i) +
        a*massNumerator i l r t := by
  have hz := zone_size hi r
  have hp : i < 1203 := by omega
  have h1 := h.refund_limit t
  have hm := (gram_flat true t hl).padded
  have hn := gram_flat false t hr
  rw [postPage,(floor_bound h1 (by decide)).sum_eq (h.column (credit_L hl) hm) (by decide) hz,
    h.column_read (credit_L hl) hm hz,addRows_read _ hz,source_zone hi,gram_read _ _ _ hp]
  apply le_trans (Nat.add_le_add_right (floor_le h1 (by decide) hz (Nat.le_of_lt_succ hr)) _)
  rw [refundR,(h.column (credit_R hr) hn).padded.sum_eq (gate_flat r) (by decide) hz,
    gate_punch hi,add_zero,addRows_read _ hz,source_zone hi,h.column_read (credit_R hr) hn hp,
    gram_read _ _ _ hp]
  unfold massNumerator
  exact le_of_eq (by ring)

theorem credit_sum (i : Fin 1201) (l r : Fin 51) :
    redCost potential (greenAt i l r) + 2*(bias:ℤ) =
    ((Wide.read (creditLeft l.val) (zone i.val r.val) +
      Wide.read (creditRight r.val) i.val:ℕ):ℤ) := by
  have hi : i.val ≤ 1200 := by omega
  have hp : i.val < 1203 := by omega
  have hz := zone_size hi r.val
  rw [redCost,Ends.price_eq,affine_green,greenBill,lhs,rhs,creditLeft,creditRight,
    deduction (unit_flat l.isLt).mirror.padded (left_flat l.isLt) hz,
    deduction (unit_flat r.isLt) (right_flat r.isLt) hp,addRows_read _ hz,source_zone hi,
    reflected _ hi,Wide.expanded _ _ (by omega),Wide.expanded _ _ hz,
    Wide.expanded _ _ hp,Wide.expanded _ _ hp]
  have h1 := left_bound l.isLt hz
  have h2 := right_bound r.isLt hp
  change leftRaw (zone i.val r.val) l.val ≤ _ at h1
  change rightRaw i.val r.val ≤ _ at h2
  simp only [leftRaw,rightRaw,Ends.bus,Pool.read,base,bias,Int.ofNat_eq_natCast,
    show (2:ℕ)^64=18446744073709551616 by decide] at *
  omega

theorem Size.reverse_price (h : Size C a) (i : Fin 1201) (l r : Fin 51) (t : Fin 4) :
    (Wide.read (reversePage C a l.val) i.val:ℤ) ≤
       (C:ℤ)*(redCost potential (greenAt i l r) + 2*(bias:ℤ)) +
       (a:ℤ)*massNumerator i.val l.val r.val t.val := by
  let y := sides (fun j => postPage C a j l.val)
  have hy : Flat y (4*10^34) :=
    four (f:=fun j => postPage C a j l.val) (fun j _ => h.post_limit l.isLt j) (by decide)
  have hi : i.val ≤ 1200 := by omega
  have hz := zone_size hi r.val
  have hw : Wide.read (reversePage C a l.val) i.val ≤ Wide.read y (zone i.val r.val) := by
    change Wide.read (Wide.minimum y (shadow y)) i.val ≤ _
    rw [hy.min_eq hy.shadowed (by decide) (by omega)]
    have he : Wide.read (shadow y) i.val = Wide.read y (zone i.val 42) := by
      have e : adjusted y 42 = shadow y := by
        rw [adjusted,shadow,if_neg (by decide),if_neg (by decide)]
      rw [←e,adjusted_read]
    rw [he,zone,zone]
    split_ifs <;> omega
  have hp := four_le (f:=fun j => postPage C a j l.val) (fun j _ => h.post_limit l.isLt j)
    (by decide) hz t
  have hs := h.post_bound hi l.isLt r.isLt t.val
  rw [credit_sum]
  exact_mod_cast hw.trans (hp.trans hs)

end Polar
end Wits.Gaussian.V14.FitPath.Affine
end

/- V14ChainGallopPTaxModel -/
section

namespace Wits.Gaussian.V14.FitPath.Affine.Polar
open Local Local.Numbers Local.Route Local.Table Local.Chain Local.Location Local.Marked Local.Chain.Envelope Pool
set_option maxHeartbeats 28000000
set_option maxRecDepth 7200
set_option Elab.async false

set_option exponentiation.threshold 270000

theorem graded : Duplex.scan (fun k => decide (
    read rateA k ≤ 50000000000 ∧ read rateB k ≤ 50000000000 ∧
    20 * read rateA k + 9 * Duplex.prefixMass k ≤ 1000000000019 ∧
    20 * read rateB k + 9 * Duplex.prefixMass k ≤ 1000000000008)) 1201 = true := by
  decide +kernel

theorem reflected_prefix : Duplex.scan (fun k => decide (
    Duplex.prefixMass k + Duplex.prefixMass (1199-k) = 99993771192)) 1200 = true := by
  decide +kernel

def rate (q : Bool) := if q then rateA else rateB

theorem global_rate (q : Bool) (k : ℕ) : read (rate q) k ≤ 50000000000 := by
  by_cases hk : k < 1201
  · obtain ⟨ha,hb,_⟩ := of_decide_eq_true (Duplex.tested graded hk)
    cases q
    · exact hb
    exact ha
  have hs : rate q < base^1201 := by cases q <;> decide +kernel
  have ht : rate q < base^k := hs.trans_le (Nat.pow_le_pow_right (by decide) (by omega))
  rw [digits,Nat.div_eq_of_lt ht,Nat.zero_mod]
  exact Nat.zero_le _

theorem prefix_mass (n : ℕ) (hn : n ≤ 1200) :
    Duplex.prefixMass n = zMass (Finset.Icc (-600:ℤ) (n-600)) pointMass := by
  have he := shell_eq 0 n
  rw [standard100,← Finset.mul_sum,← Nat.cast_sum] at he
  rw [Duplex.prefix_eq hn,zMass]
  norm_num only [Nat.cast_zero,zero_sub] at he
  omega

theorem spread_mass (i j : Fin 1201) (l r L R : Fin 51)
    (h : i.val+r.val+L.val+77 ≤ j.val) :
    99993771192 ≤ Duplex.prefixMass (38+r.val+i.val) +
      Duplex.prefixMass (38+L.val+(1200-j.val)) +
      zMass (betweenSet (greenAt i l r) (greenAt j L R)) pointMass := by
  let a := 38+r.val+i.val
  let b := j.val-39-L.val
  let S := betweenSet (greenAt i l r) (greenAt j L R)
  let span := fun k : ℕ => Finset.Icc (-600:ℤ) (k-600)
  have hc : span b ⊆ span a ∪ S := by
    intro k hk
    simp only [span,S,Finset.mem_union,Finset.mem_Icc,betweenSet,Finset.mem_Ioo,hi,lo,
        spaceL,spaceR,coord,greenAt,a,b] at *
    omega
  have hd : Disjoint (span a) S := by
    rw [Finset.disjoint_left]
    intro k hk he
    simp only [span,S,Finset.mem_Icc,betweenSet,Finset.mem_Ioo,hi,lo,spaceL,spaceR,
      coord,greenAt,a] at hk he
    omega
  have hb : b < 1200 := by unfold b;omega
  have hz := of_decide_eq_true (Duplex.tested reflected_prefix hb)
  have he : 1199-b = 38+L.val+(1200-j.val) := by unfold b;omega
  rw [he] at hz
  have hg : Duplex.prefixMass b ≤ Duplex.prefixMass a + zMass S pointMass := by
    rw [prefix_mass b (by omega),prefix_mass a (by unfold a;omega),zMass,zMass,zMass,
      ← Finset.sum_union hd]
    exact Finset.sum_le_sum_of_subset hc
  change _ ≤ Duplex.prefixMass a + _ + zMass S pointMass
  omega

theorem graded_price (q : Bool) {a b m : ℕ} (ha : a < 1201) (hb : b < 1201)
    (hm : 99993771192 ≤ Duplex.prefixMass a + Duplex.prefixMass b + m) :
    (read (rate q) a : ℤ) + read (rate (!q)) b - (bridgeTax : ℤ) ≤
      (Route.pay m 45000000:ℤ) := by
  obtain ⟨_,_,ha₁,ha₂⟩ := of_decide_eq_true (Duplex.tested graded ha)
  obtain ⟨_,_,hb₁,hb₂⟩ := of_decide_eq_true (Duplex.tested graded hb)
  have he : Route.pay m 45000000 = 9*m/20 := by
    rw [pay,show 45000000 = 9*5000000 by decide,show (10:ℕ)^8 = 20*5000000 by decide,
      ← mul_assoc,Nat.mul_div_mul_right _ _ (by decide),mul_comm m]
  rw [he,show bridgeTax = 55002802965 by decide]
  cases q
  · change (read rateB a:ℤ) + read rateA b - 55002802965 ≤ ((9*m/20:ℕ):ℤ)
    omega
  change (read rateA a:ℤ) + read rateB b - 55002802965 ≤ ((9*m/20:ℕ):ℤ)
  omega

end Wits.Gaussian.V14.FitPath.Affine.Polar
end

/- V14ChainGallopPTax -/
section

namespace Wits.Gaussian.V14.FitPath.Affine.Polar
open Local Local.Numbers Local.Route Local.Table Local.Chain Local.Location Local.Marked Local.Chain.Envelope Pool
set_option maxHeartbeats 28000000
set_option maxRecDepth 7200
set_option Elab.async false

theorem disc_read (q : Bool) (r i : ℕ) (hi : i < 1203) :
    Wide.read (disc q r) i = read (rate q) (38+r+i) := by
  rw [disc,Wide.expanded _ _ hi,Lane.shift,rate]

theorem disc_cap (q : Bool) (r i : ℕ) (hi : i < 1203) :
    Wide.read (disc q r) i ≤ 50000000000 := by
  rw [disc_read _ _ _ hi]
  exact global_rate _ _

theorem bridge_tax (i j : Fin 1201) (l r L R : Fin 51) (q : Bool)
    (h : i.val+r.val+L.val+77 ≤ j.val) :
    (Wide.read (disc q r.val) i.val:ℤ) + Wide.read (disc (!q) L.val) (1200-j.val) -
      (bridgeTax:ℤ) ≤ (baseline (betweenSet (greenAt i l r) (greenAt j L R)) 45000000:ℤ) := by
  rw [disc_read _ _ _ (by omega),disc_read _ _ _ (by omega),baseline]
  exact graded_price q (by omega) (by omega) (spread_mass i j l r L R h)

end Wits.Gaussian.V14.FitPath.Affine.Polar
end

/- V14ChainGallopPTiers -/
section

namespace Wits.Gaussian.V14.FitPath.Affine.Polar
open Local Local.Numbers Local.Route Local.Table Local.Chain Local.Location Local.Marked Local.Chain.Envelope Pool
set_option maxHeartbeats 28000000
set_option maxRecDepth 7200
set_option Elab.async false

variable {i s x y u v : ℕ}

def Fits (x : ℕ) := ∀ i < 1203, Wide.read x i ≤ 20000000000

theorem Fits.small (hx : Fits x) {i : ℕ} (hi : i < 1203) :
    Wide.read x i < 2^127 :=
  (hx i hi).trans_lt (by decide)

theorem Fits.read (hx : Fits x) (hy : Fits y) (hi : i < 1203) :
    Wide.read (Wide.maximum x y) i = max (Wide.read x i) (Wide.read y i) :=
  Wide.maximal (fun _ h => hx.small h) (fun _ h => hy.small h) hi

theorem Fits.max (hx : Fits x) (hy : Fits y) : Fits (Wide.maximum x y) := by
  intro i hi
  rw [hx.read hy hi]
  exact max_le (hx i hi) (hy i hi)

theorem segment_read {l r v : ℕ} (hv : v ≤ 20000000000) (hi : i < 1203) :
    Wide.read (segment l r v) i = if l ≤ i ∧ i ≤ r then v else 0 := by
  unfold segment
  by_cases h : i < l
  · rw [Wide.blank _ h,if_neg (by omega)]
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (le_of_not_gt h)
  rw [Wide.lift,cutoff,fixed,Wide.same (hv.trans_lt (by decide)) (by omega)]
  split_ifs <;> first | rfl | omega

theorem segment_cap {l r v : ℕ} (hv : v ≤ 20000000000) : Fits (segment l r v) := by
  intro i hi
  rw [segment_read hv hi]
  split <;> omega

theorem listed (s : ℕ) :
    inner s ≤ 20000000000 ∧ outer s ≤ 20000000000 ∧
    (if s ≤ 145 then 16722773451 else 0) ≤ (20000000000:ℕ) ∧
    (if s ≤ 140 then 16715569584 else 0) ≤ (20000000000:ℕ) := by
  refine ⟨?_,?_,?_,?_⟩
  · unfold inner
    split_ifs <;> decide
  · unfold outer
    split_ifs <;> decide
  · split <;> decide
  split <;> decide

theorem target_cap (s : ℕ) (_hs : s ≤ 199) (i : ℕ) (hi : i < 1203) :
    Wide.read (targets s) i ≤ 20000000000 := by
  obtain ⟨ha,hb,hc,hd⟩ := listed s
  unfold targets
  exact (Fits.max (Fits.max (segment_cap ha) (segment_cap hb))
    (Fits.max (segment_cap hc) (segment_cap hd))) i hi

theorem target_read (s i : ℕ) (hi : i < 1203) :
    Wide.read (targets s) i = max
      (max (if 500 ≤ i ∧ i ≤ 700+s then inner s else 0)
        (if 470 ≤ i ∧ i ≤ 730+s then outer s else 0))
      (max (if 730+s ≤ i ∧ i ≤ 763+s then if s ≤ 145 then 16722773451 else 0 else 0)
        (if 763+s ≤ i ∧ i ≤ 800+s then if s ≤ 140 then 16715569584 else 0 else 0)) := by
  obtain ⟨ha,hb,hc,hd⟩ := listed s
  rw [targets,Fits.read (Fits.max (segment_cap ha) (segment_cap hb))
    (Fits.max (segment_cap hc) (segment_cap hd)) hi,
    Fits.read (segment_cap ha) (segment_cap hb) hi,
    Fits.read (segment_cap hc) (segment_cap hd) hi,
    segment_read ha hi,segment_read hb hi,segment_read hc hi,segment_read hd hi]

end Wits.Gaussian.V14.FitPath.Affine.Polar
end

/- V14ChainGallopPTariffs -/
section

namespace Wits.Gaussian.V14.FitPath.Affine.Polar
open Local Local.Numbers Local.Route Local.Table Local.Chain Local.Location Local.Marked Local.Chain.Envelope Pool
set_option maxHeartbeats 28000000
set_option maxRecDepth 7200
set_option Elab.async false

set_option backward.isDefEq.respectTransparency false in
theorem inner_floor (s : ℕ) :
    ⌊central.floor (s:ℤ)⌋ = (inner s:ℤ) := by
  simp only [Marked.Band.floor,central,inner]
  split_ifs <;> first | omega | norm_num

set_option backward.isDefEq.respectTransparency false in
theorem outer_floor (s : ℕ) :
    ⌊extended.floor (s:ℤ)⌋ = (outer s:ℤ) := by
  simp only [Marked.Band.floor,extended,outer]
  split_ifs <;> first | omega | norm_num

set_option backward.isDefEq.respectTransparency false in
theorem target_exact (i j : Fin 1201) (l r L R : Fin 51) (s : ℕ)
    (he : i.val+s=j.val) :
    edgeTarget (greenAt i l r) (greenAt j L R) = (Wide.read (targets s) j.val : ℤ) := by
  have hu : green (greenAt i l r) := ⟨l,r,rfl⟩
  have hv : green (greenAt j L R) := ⟨L,R,rfl⟩
  have hd : coord (greenAt j L R) - coord (greenAt i l r) = (s:ℤ) := by
    simp only [coord,greenAt]
    omega
  rw [edgeTarget,target_read s _ (by omega),Nat.cast_max,Nat.cast_max,Nat.cast_max]
  refine congrArg₂ max (congrArg₂ max ?_ ?_) (congrArg₂ max ?_ ?_)
  · rw [gate,if_pos (And.intro hu hv),hd,inner_floor,
      show central.span = 100 by rfl]
    simp only [coord,greenAt]
    split_ifs <;> omega
  · rw [gate,if_pos (And.intro hu hv),hd,outer_floor,
      show extended.span = 130 by rfl]
    simp only [coord,greenAt]
    split_ifs <;> omega
  · simp only [outerA,hu,true_and]
    simp only [coord,greenAt]
    split_ifs <;> omega
  simp only [outerB,hu,true_and]
  simp only [coord,greenAt]
  split_ifs <;> omega

theorem target_lower (i j : Fin 1201) (l r L R : Fin 51) (s : ℕ)
    (_hs : s ≤ 199) (he : i.val+s=j.val) :
    edgeTarget (greenAt i l r) (greenAt j L R) ≤ (Wide.read (targets s) j.val : ℤ) :=
  (target_exact i j l r L R s he).le

end Wits.Gaussian.V14.FitPath.Affine.Polar
end

/- V14ChainGallopPTerms -/
section

namespace Wits.Gaussian.V14.FitPath.Affine
open Local Local.Numbers Local.Route Local.Table Local.Chain Local.Location Local.Marked
set_option maxHeartbeats 4000000
set_option maxRecDepth 7000
set_option Elab.async false
namespace Polar
open Local.Chain.Envelope Pool
variable {s j i p n k m : ℕ}
set_option exponentiation.threshold 270000
variable {x y z h w A B D : ℕ}

variable {C a b t r l : ℕ}

theorem target_price (hs : s ≤ 199) (hi : i < 1203) :
    Wide.read (fixed (2*bias) - (targets s % Wide.modulus)) i =
      2*bias - Wide.read (targets s) i := by
  rw [Wide.sub _ (Nat.mod_lt _ (by decide)) hi,Wide.cast _ hi,fixed,Wide.same (by decide) hi]
  intro j hj
  rw [fixed,Wide.same (by decide) hj,Wide.cast _ hj]
  exact (target_cap _ hs _ hj).trans (by decide)

theorem target_flat (hs : s ≤ 199) :
    Flat (fixed (2*bias) - (targets s % Wide.modulus)) 74000000000 := by
  intro i hi
  rw [target_price hs hi]
  exact (Nat.sub_le _ _).trans (by decide)

theorem Size.fund (h : Size C b) (hl : l < 51) :
    Flat (reversePage C b l + fixed (C*(2*bias))) (5*10^34) := by
  have ht : C*(2*bias) ≤ 10^32 :=
    (Nat.mul_le_mul_right _ h.denom).trans (by decide)
  exact (h.reverse_limit hl).plus ((Flat.fixed (ht.trans (by decide))).weaken ht)
    (by decide) (by decide)

theorem Size.support (h : Size C b) (hl : l < 51) (hs : s ≤ 199) :
    Flat (invert (forward C b l) + C*(fixed (2*bias) - (targets s % Wide.modulus))) (5*10^34) :=
  (h.forward_limit hl).mirror.plus (h.money (target_flat hs)) (by decide) (by decide)

theorem Size.due_limit (h : Size C b) (hl : l < 51) (hs : s ≤ 199) :
    Flat (due C b s l) (5*10^34) :=
  (h.fund hl).minimum (h.support hl hs) (by decide)

theorem Size.usual (h : Size C b) (i : Fin 1201) (l r : Fin 51) (hs : s ≤ 199) :
    ∃ n : ℕ, n / 100000000 ≤ massKey (greenAt i l r) ∧
       (Wide.read (due C b s l.val) i.val:ℤ) ≤
       (C:ℤ)*(redCost potential (greenAt i l r) + 4*(bias:ℤ)) + (b:ℤ)*n := by
  obtain ⟨t,ht⟩ := Gallop.exact_oriented i l r
  refine ⟨massNumerator i.val l.val r.val t.val,ht,?_⟩
  have hi : i.val < 1203 := by omega
  have ht' : C*(2*bias) ≤ 10^32 := (Nat.mul_le_mul_right _ h.denom).trans (by decide)
  have hu : C*(2*bias) ≤ 10^37 := ht'.trans (by decide)
  rw [due,(h.fund l.isLt).min_eq (h.support l.isLt hs) (by decide) hi,
    (h.reverse_limit l.isLt).sum_eq ((Flat.fixed hu).weaken ht') (by decide) hi,
    fixed,Wide.same (tall hu) hi,Nat.cast_min]
  apply min_le_of_left_le
  have hh := h.reverse_price i l r t
  push_cast
  linarith only [hh]

theorem Size.flipped (h : Size C b) (i j : Fin 1201) (l r L R : Fin 51)
    (hs : s ≤ 199) (he : i.val+s=j.val) :
    ∃ n : ℕ, n / 100000000 ≤ massKey (greenAt j L R) ∧
       (Wide.read (due C b s L.val) j.val:ℤ) ≤
       (C:ℤ)*(potential (mirror (greenAt j L R)) - edgeTarget (greenAt i l r) (greenAt j L R)
          + 4*(bias:ℤ)) + (b:ℤ)*n := by
  let y : Fin 1201 := ⟨1200-j.val,by omega⟩
  have hy : greenAt y R L = mirror (greenAt j L R) := rfl
  obtain ⟨t,ht⟩ := Gallop.exact_oriented y R L
  rw [hy,mass_mirror] at ht
  refine ⟨massNumerator y.val R.val L.val t.val,ht,?_⟩
  have hh := h.forward_price y R L t
  rw [hy] at hh
  have hj : j.val < 1203 := by omega
  have hu := target_lower i j l r L R s hs he
  have hcap : Wide.read (targets s) j.val ≤ 2*bias := (target_cap _ hs _ hj).trans (by decide)
  have h1 := h.denom
  rw [due,(h.fund L.isLt).min_eq (h.support L.isLt hs) (by decide) hj,
    (h.forward_limit L.isLt).mirror.sum_eq (h.money (target_flat hs)) (by decide) hj,
    reflected _ (Nat.le_of_lt_succ j.isLt),
    (target_flat hs).prod_eq (by omega) hj,target_price hs hj,Nat.cast_min]
  apply min_le_of_right_le
  rw [Nat.cast_add,Nat.cast_mul,Nat.cast_sub hcap,Nat.cast_mul,Nat.cast_ofNat]
  exact le_trans (add_le_add hh (le_refl _)) (by
    have h2 := mul_le_mul_of_nonneg_left hu (Int.natCast_nonneg C)
    linarith only [h2])

theorem Size.due_price (h : Size C b) (i j : Fin 1201) (l r L R : Fin 51)
    (hs : s ≤ 199) (he : i.val+s=j.val) :
    ∃ n : ℕ, n / 100000000 ≤ massKey (greenAt j L R) ∧
       (Wide.read (due C b s L.val) j.val:ℤ) ≤
       (C:ℤ)*(complement potential (greenAt i l r) (greenAt j L R) + 4*(bias:ℤ)) + (b:ℤ)*n := by
  unfold complement
  rcases le_total (redCost potential (greenAt j L R))
    (potential (mirror (greenAt j L R)) - edgeTarget (greenAt i l r) (greenAt j L R)) with hp|hp
  · rw [min_eq_left hp];exact h.usual j L R hs
  rw [min_eq_right hp]
  exact h.flipped i j l r L R hs he

end Polar
end Wits.Gaussian.V14.FitPath.Affine
end

/- V14ChainGallopPTesting -/
section

namespace Wits.Gaussian.V14.FitPath.Affine
open Local Local.Numbers Local.Route Local.Table Local.Chain Local.Location Local.Marked
set_option maxHeartbeats 4000000
set_option maxRecDepth 7000
set_option Elab.async false
namespace Polar
open Local.Chain.Envelope Pool
variable {s j i p n k m : ℕ}
set_option exponentiation.threshold 270000
variable {x y z h w A B D : ℕ}


theorem threshold_bound (s x : ℕ) : threshold s x < Wide.modulus := by
  rw [threshold,pow_eq,Wide.equal]
  exact (Nat.mod_lt _ (pow_pos (by decide) _)).trans_le
    (Nat.pow_le_pow_right (by decide) (by omega))

theorem thread {t : ℕ} (hf : ∀ j < 1203, Wide.read x j < 2^127) (ht : t ≤ 10^37)
    (hk : i+s ≤ 1200) (h : Wide.test x (threshold s t) = true) : t ≤ Wide.read x i := by
  have hi : i < 1203 := by omega
  have ht' := low ht
  have hm (j : ℕ) (hj : j < 1203) :
      Wide.read (Wide.mask - threshold s t) j =
        2^127 - (if j < 1201-s then t else 0) := by
    have hv (r : ℕ) (hr : r < 1203) :
        Wide.read (threshold s t) r = if r < 1201-s then t else 0 := by
      rw [threshold,cutoff,fixed,Wide.same (tall ht) hr]
    rw [Wide.sub _ (threshold_bound s t) hj,hv j hj,Wide.mask,Wide.same (by decide) hj]
    · rfl
    intro r hr
    rw [hv r hr,Wide.mask,Wide.same (by decide) hr,Wide.top]
    split <;> omega
  have hw (j : ℕ) (hj : j < 1203) : Wide.read (Wide.mask-threshold s t) j +
      Wide.read x j < Wide.base := by
    have hu := hf j hj
    rw [hm j hj,Wide.base]
    omega
  rw [Wide.test,beq_iff_eq] at h
  have hs := congrArg (fun z => Wide.read z i) h
  rw [Wide.and_read,Wide.add hw hi,hm i hi,if_pos (by omega),Wide.mask,
      Wide.same (by decide) hi,Wide.top] at hs
  have hz := (le_of_eq hs.symm).trans Nat.and_le_left
  omega

theorem advance_eq (x : ℕ) (h : i+s ≤ 1200) :
    Wide.read (advance x s) i = Wide.read x (i+s) := by
  rw [advance,Wide.shift,add_comm s,Wide.cast _ (by omega)]

theorem advance_cap (hx : Flat x A) (s : ℕ) : Flat (advance x s) A := by
  intro j _
  rw [advance,Wide.shift]
  by_cases h : s+j < 1203
  · rw [Wide.cast _ h];exact hx _ h
  rw [Wide.digits,Wide.equal,Nat.div_eq_of_lt (lt_of_lt_of_le (Nat.mod_lt _ (pow_pos (by decide) _))
      (Nat.pow_le_pow_right (by decide) (by omega))),Nat.zero_mod]
  exact Nat.zero_le _

theorem passes_sum (hx : Flat x A) (hy : Flat y B) (ha : A+B ≤ 10^37) (ht : n ≤ 10^37)
    (hk : i+s ≤ 1200) (h : Wide.test (x+advance y s) (threshold s n) = true) :
    n ≤ Wide.read x i + Wide.read y (i+s) := by
  have hu := advance_cap hy s
  have hs := thread ((hx.plus hu le_rfl ha).small ha) ht hk h
  rw [hx.sum_eq hu ha (by omega), advance_eq _ hk] at hs
  exact hs

end Polar
end Wits.Gaussian.V14.FitPath.Affine
end

/- V14ChainGallopPCostsBounds -/
section

namespace Wits.Gaussian.V14.FitPath.Affine
open Local Local.Numbers Local.Route Local.Table Local.Chain Local.Location Local.Marked
set_option maxHeartbeats 4000000
set_option maxRecDepth 7000
set_option Elab.async false
namespace Polar
open Local.Chain.Envelope Pool
variable {s j i p n k m : ℕ}
set_option exponentiation.threshold 270000
variable {x y z h w A B D : ℕ}


variable {C a b r l : ℕ} {q : Bool}

theorem find_bill (hc : pricedCounts s C a b q n = true) (hr : r < n) :
    meets s C a b r = true ∧ past s C a b q r = true := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [pricedCounts,Bool.and_eq_true,Bool.and_eq_true] at hc
    rcases eq_or_lt_of_le (Nat.le_of_lt_succ hr) with rfl | ht
    · exact hc.1
    exact ih hc.2 ht

theorem sized_disc (q : Bool) (r : ℕ) : Flat (disc q r) 74000000000 :=
  fun i hi => (disc_cap q r i hi).trans (by decide)

theorem Size.rebate_limit (h : Size C b) (hl : l < 51) (hs : s ≤ 199) (q : Bool) :
    Flat (rebate s C b q l) (10^35) :=
  (h.due_limit hl hs).plus (h.money (sized_disc (!q) l).mirror) (by decide) (by decide)

theorem Size.right_debit (h : Size C b) (hl : l < 51) (hs : s ≤ 199) (q : Bool)
    (hj : j ≤ 1200) :
    Wide.read (rebate s C b q l) j = Wide.read (due C b s l) j +
      C*Wide.read (disc (!q) l) (1200-j) := by
  have hd := h.denom
  rw [rebate,(h.due_limit hl hs).sum_eq (h.money (sized_disc (!q) l).mirror)
    (by decide) (by omega), (sized_disc (!q) l).mirror.prod_eq (by omega) (by omega),
    reflected _ hj]

theorem direct_test (ha : Size C a) (hb : Size C b)
    (hs : s ≤ 199) (he : i+s=j) (hj : j ≤ 1200) (hr : r < 51) (hl : l < 51)
    (hc : meets s C a b r = true) (ht : r+l+77=s) (hf : l ≤ r+31 ∧ r ≤ l+31) :
    6*bias*C + (a+b)*100000000 ≤
      Wide.read (forward C a r) i + Wide.read (due C b s l) j := by
  rw [meets,if_pos (by omega),show s-77-r=l by omega] at hc
  have hd := ha.denom
  have hx := ha.rate
  have hy := hb.rate
  rw [← he]
  exact passes_sum (ha.forward_limit hr) (hb.due_limit hl hs) (by decide)
    (by unfold bias; omega) (by omega) hc

theorem split_test (ha : Size C a) (hb : Size C b)
    (hs : s ≤ 199) (he : i+s=j) (hj : j ≤ 1200) (hr : r < 51) (hl : l < 51)
    (hc : past s C a b q r = true) (ht : r+l+77<s) (hf : 27 ≤ r ∧ 27 ≤ l) :
    (6*bias+bridgeTax)*C + (a+b)*100000000 ≤
      Wide.read (forward C a r) i + C*Wide.read (disc q r) i +
        (Wide.read (due C b s l) j + C*Wide.read (disc (!q) l) (1200-j)) := by
  rw [past,if_pos (by omega)] at hc
  have hd := ha.denom
  have hx := ha.rate
  have hy := hb.rate
  have hm (k : ℕ) (hk : k ≤ min 23 (s-r-105)) :
      Flat (rebate s C b q (k+27)) (10^35) := hb.rebate_limit (by omega) hs q
  have ht' : (6*bias+bridgeTax)*C + (a+b)*100000000 ≤ 10^37 := by
    have hz : 6*bias+bridgeTax ≤ 10^12 := by decide
    exact (Nat.add_le_add (Nat.mul_le_mul hz hd)
      (Nat.mul_le_mul_right _ (Nat.add_le_add hx hy))).trans (by decide)
  have hh := passes_sum
    ((ha.forward_limit hr).plus (ha.money (sized_disc q r)) le_rfl (by decide))
    (floor_bound (f:=fun k => rebate s C b q (k+27)) hm (by decide)) (by decide)
    ht' (show i+s ≤ 1200 by omega) hc
  have h1 := floor_le (f:=fun k => rebate s C b q (k+27)) hm (by decide)
    (show j < 1203 by omega) (show l-27 ≤ min 23 (s-r-105) by omega)
  rw [show l-27+27=l by omega,hb.right_debit hl hs q hj] at h1
  rw [he,(ha.forward_limit hr).sum_eq (ha.money (sized_disc q r)) (by decide) (by omega),
    (sized_disc q r).prod_eq (by omega) (by omega)] at hh
  exact hh.trans (Nat.add_le_add_left h1 _)

end Polar
end Wits.Gaussian.V14.FitPath.Affine
end

/- V14FitPathHotSum -/
section

namespace Wits.Gaussian.V14.FitPath.Hot
open Local Local.Table Local.Numbers
set_option maxHeartbeats 2100000
set_option Elab.async false

variable {i s j : ℕ}

theorem cost_eq (s i : ℕ) : cost s i = Table.charged s 4200 i := by
  rw [cost,Diagonal.equal_node,Diagonal.equal_node];rfl

def pair (s j i : ℕ) := Diagonal.raw s j i + Diagonal.raw s j (4200-1-i)

theorem pair_eq (s j : ℕ) (hi : i < 4200) :
    both (cost s i) (cost s (4200-1-i)) (factor s i) j = pair s j i := by
  simp only [pair,Diagonal.raw,cellPay,denB,Bool.false_eq_true,if_false,
    Diagonal.reverse_factor s hi,show 4200-1-(4200-1-i)=i by omega,cost_eq]
  rfl

theorem packed (s j n : ℕ) (hn : n ≤ 2100) :
    block s j 0 n = pack (run (pair s j) n) (run (pair s (j+1)) n) (run (pair s 256) n) := by
  induction n with
  | zero => simp [block,run,pack]
  | succ n ih =>
    rw [block,ih (by omega),Nat.zero_add,run,run,run]
    simp only [row,pair_eq _ _ (show n < 4200 by omega),pack]
    ring

theorem fold (f : ℕ → ℕ) :
    run (fun i => f i + f (4200-1-i)) 2100 = ∑ i ∈ Finset.range 4200, f i := by
  rw [←run_eq,Finset.sum_add_distrib,show 4200=2100+2100 by decide,Finset.sum_range_add]
  apply congrArg ((∑ i ∈ Finset.range 2100, f i) + ·)
  refine Finset.sum_bij (fun i _ => 2100-1-i) ?_ ?_ ?_ ?_
  · intro i hi; rw [Finset.mem_range] at hi ⊢; omega
  · intro i hi k hk; rw [Finset.mem_range] at hi hk; omega
  · intro i hi; rw [Finset.mem_range] at hi
    refine ⟨2100-1-i,Finset.mem_range.mpr (by omega),?_⟩; omega
  intro i hi
  rw [Finset.mem_range] at hi
  rw [show 2100+2100-1-i=2100+(2100-1-i) by omega]

theorem assembled (s j : ℕ) : block s j 0 2100 =
    pack (Diagonal.rawSum s j) (Diagonal.rawSum s (j+1)) (Diagonal.rawSum s 256) := by
  rw [packed _ _ _ le_rfl]
  have hh (k : ℕ) : run (pair s k) 2100 = Diagonal.rawSum s k := fold (Diagonal.raw s k)
  rw [hh,hh,hh]

theorem append (s j n k : ℕ) :
    block s j 0 (n+k) = block s j 0 n + block s j n k := by
  induction k with
  | zero => rw [Nat.add_zero,block.eq_1,Nat.add_zero]
  | succ k ih =>
    rw [←Nat.add_assoc,block.eq_2,ih,block.eq_2,Nat.zero_add,add_assoc]

end Wits.Gaussian.V14.FitPath.Hot
end

/- V14ChainPolarRateHarmonic -/
section

namespace Wits.Gaussian.V14.FitPath.Affine.Polar
open Local Local.Table
set_option maxHeartbeats 28000000
set_option maxRecDepth 7200
set_option Elab.async false

variable {p q a b x y u v s i j : ℕ}

/-- Reciprocal sum bounded from below by the arithmetic mean of the denominators.
Both divisions on the right of the final comparison are rounded down. -/
theorem harmonic {z t : ℕ} (hp : 0 < p) (hq : 0 < q) (hs : p+q ≤ t)
    (hx : z ≤ x) (hy : z ≤ y) :
    2*(2*z/t - 1) ≤ x/p + y/q := by
  have hh : 4*(p*q) ≤ (p+q)^2 := by
    rw [← Nat.cast_le (α:=ℝ)]
    push_cast
    nlinarith [sq_nonneg ((p:ℝ)-q)]
  let r := 2*z/t
  have hr : r*(p+q) ≤ 2*z :=
    (Nat.mul_le_mul_left r hs).trans (Nat.div_mul_le_self _ _)
  have hl : z ≤ (x/p+1)*p := hx.trans ((Nat.div_lt_iff_lt_mul hp).mp (Nat.lt_succ_self _)).le
  have hu : z ≤ (y/q+1)*q := hy.trans ((Nat.div_lt_iff_lt_mul hq).mp (Nat.lt_succ_self _)).le
  have hw : 2*r ≤ x/p + y/q + 2 := by
    apply Nat.le_of_mul_le_mul_right _ (Nat.mul_pos (by decide : 0 < 2) (Nat.mul_pos hp hq))
    calc
      _ = r*(4*(p*q)) := by ring
      _ ≤ r*(p+q)^2 := Nat.mul_le_mul_left _ hh
      _ = r*(p+q)*(p+q) := by ring
      _ ≤ 2*z*(p+q) := Nat.mul_le_mul_right _ hr
      _ = 2*(z*q+z*p) := by ring
      _ ≤ 2*((x/p+1)*p*q+(y/q+1)*q*p) :=
        Nat.mul_le_mul_left _ (Nat.add_le_add (Nat.mul_le_mul_right _ hl) (Nat.mul_le_mul_right _ hu))
      _ = _ := by ring
  have dec (a b : ℕ) (h : 2*a ≤ b+2) : 2*(a-1) ≤ b := by omega
  exact dec r _ hw

theorem single_angle {f g h : ℕ} (hp : 0 < p) (hq : 0 < q) (ha : p+q ≤ a)
    (hb : u+v ≤ b) (hf : f ≤ g) (hf' : f ≤ h) (j : ℕ) :
    2*angled b a f j ≤ Bare.unit*g*(j*j)/(u*(j*j)+256*256*p) +
      Bare.unit*h*(j*j)/(v*(j*j)+256*256*q) := by
  apply harmonic (t:=b*(j*j)+65536*a) (z:=Bare.unit*f*(j*j)) (by positivity) (by positivity)
  · calc
      _ = (u+v)*(j*j)+65536*(p+q) := by ring
      _ ≤ _ := Nat.add_le_add (Nat.mul_le_mul_right _ hb) (Nat.mul_le_mul_left _ ha)
  · exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hf)
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hf')

theorem angle {f g h : ℕ} (hp : 0 < p) (hq : 0 < q) (hu : 0 < u) (hv : 0 < v)
    (ha : p+q ≤ a) (hb : u+v ≤ b) (hf : f ≤ g) (hf' : f ≤ h) (j : ℕ) :
    2*price a b f j ≤ Hot.both p u g j + Hot.both q v h j := by
  have h₁ := single_angle hp hq ha hb hf hf' j
  have h₂ := single_angle hu hv hb ha hf hf' j
  unfold price Hot.both
  rw [mul_add]
  exact (Nat.add_le_add h₂ h₁).trans_eq (by ac_rfl)

theorem increases (s : ℕ) (h : p ≤ i) (hi : i < 2100) : Hot.factor s p ≤ Hot.factor s i := by
  have ht : max (i+1) (4200-i) ≤ max (p+1) (4200-p) := by omega
  have hm : Hot.numerator s i ≤ Hot.numerator s p := by
    unfold Hot.numerator
    exact max_le_max le_rfl (Nat.sub_le_sub_right (Nat.mul_le_mul_right _
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left ht _))) _)
  unfold Hot.factor
  exact Nat.div_le_div_right (Nat.mul_le_mul_left _ (Nat.sub_le_sub_left
    (Nat.pow_le_pow_left hm _) _))

end Wits.Gaussian.V14.FitPath.Affine.Polar
end

/- V14FitPathClipBound -/
section

namespace Wits.Gaussian.V14.FitPath.Clip
open Local Local.Table Local.Numbers
set_option maxHeartbeats 2100000
set_option Elab.async false

variable {s a n i t : ℕ}

theorem node_right (hs : a ≤ s) (hn : n ≤ i) : node a 4200 n ≤ node s 4200 i :=
  Ramp.emono _ (Ramp.four hs hn)

theorem hundred_upper (s i : ℕ) : hundred s 4200 i ≤ 100 := by
  unfold hundred;split_ifs <;> decide

theorem hundred_inc (hs : a ≤ s) (hn : n ≤ i) : hundred a 4200 n ≤ hundred s 4200 i := by
  have hh : 4*(a-1)*n ≤ 4*(s-1)*i :=
    Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.sub_le_sub_right hs _)) hn
  unfold hundred
  split_ifs <;> omega

theorem upper_charge (hs : a ≤ s) (hS : s ≤ a+5) (hn : n ≤ i) (hi : i < n+100) :
    Table.charged s 4200 i ≤ upper a n := by
  rw [Table.charged,upper,Diagonal.equal_node]
  apply (Location.up_anti _ (hundred_pos _ _ _) (hundred_inc hs hn)).trans
  apply Ramp.increasing _
  apply Nat.mul_le_mul_right
  rw [valueAt,two_mul]
  exact Nat.add_le_add (node_right hS hi.le) (node_right hS hi)

theorem lower_charge (hs : a ≤ s) (hn : n ≤ i) :
    Bare.node a n ≤ Table.charged s 4200 i := by
  have hh := hundred_upper s i
  have hp := hundred_pos s 4200 i
  rw [Diagonal.equal_node,Table.charged]
  apply Nat.le_of_mul_le_mul_right _ hp
  refine le_trans ?_ (Numbers.round _ hp)
  have hb := Nat.mul_le_mul_left (node a 4200 n) hh
  have ha := node_right hs hn
  have hw := node_right (i:=i+1) hs (hn.trans (Nat.le_succ i))
  rw [valueAt]
  omega

theorem divisor_mono {x y X Y : ℕ} (hx : x ≤ X) (hy : y ≤ Y) :
    divisor x y ≤ divisor X Y :=
  Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul (Nat.mul_le_mul_left _ hx) hx)
    (Nat.mul_le_mul (Nat.mul_le_mul_left _ hx) hy)) (Nat.mul_le_mul hy hy)

theorem offset_bound (hl : 117 ≤ a) (hs : a ≤ s) (hS : s ≤ a+5) (hc : s ≤ 200)
    (ht : 100*t ≤ i) (hu : i < 100*t+100) (hi : i < 4200) :
    offset a t * divisor (Table.charged s 4200 i)
      (65536*Table.charged s 4200 (4200-1-i)) ≤
      3*(unit*intFactor s 4200 i)*Table.charged s 4200 i := by
  have ha := upper_charge hs hS ht hu
  have hb := upper_charge hs hS (n:=4200-100*t-100) (i:=4200-1-i) (by omega) (by omega)
  have h₁ := divisor_mono ha (Nat.mul_le_mul_left 65536 hb)
  have h₂ := Nat.mul_le_mul (Nat.mul_le_mul_left 3 (Nat.mul_le_mul_left unit
    (Diagonal.minimum_factor (show 88 ≤ s by omega) hc hi))) (lower_charge hs ht)
  exact (Nat.mul_le_mul_left _ h₁).trans ((Nat.div_mul_le_self _ _).trans h₂)

end Wits.Gaussian.V14.FitPath.Clip
end

/- V14ChainPolarRateMajor -/
section

namespace Wits.Gaussian.V14.FitPath.Affine.Polar
open Local Local.Table
set_option maxHeartbeats 28000000
set_option maxRecDepth 7200
set_option Elab.async false

variable {x y a b u v c d w : ℕ}

/-- A two-term weak majorization with the two bounding terms in increasing order. -/
structure PairBound (x y a b : ℕ) : Prop where
  order : a ≤ b
  left : x ≤ b
  right : y ≤ b
  total : x+y ≤ a+b

theorem PairBound.flip (h : PairBound x y a b) : PairBound y x a b :=
  ⟨h.order,h.right,h.left,by rw [add_comm];exact h.total⟩

theorem PairBound.add (h : PairBound x y a b) (w : ℕ) :
    PairBound (w+x) (w+y) (w+a) (w+b) := by
  obtain ⟨_,_,_,_⟩ := h
  constructor <;> omega

theorem PairBound.scale (h : PairBound x y a b) (w : ℕ) :
    PairBound (w*x) (w*y) (w*a) (w*b) := by
  refine ⟨Nat.mul_le_mul_left _ h.order,Nat.mul_le_mul_left _ h.left,
    Nat.mul_le_mul_left _ h.right,?_⟩
  rw [←mul_add,←mul_add]
  exact Nat.mul_le_mul_left _ h.total

theorem PairBound.dot (h : PairBound x y a b) (k : PairBound u v c d)
    (hx : x ≤ y) : x*u+y*v ≤ a*c+b*d := by
  obtain ⟨m,hm⟩ := Nat.exists_eq_add_of_le hx
  obtain ⟨n,hn⟩ := Nat.exists_eq_add_of_le k.order
  calc
    x*u+y*v = x*(u+v)+m*v := by rw [hm];ring
    _ ≤ x*(c+d)+m*d :=
      Nat.add_le_add (Nat.mul_le_mul_left _ k.total) (Nat.mul_le_mul_left _ k.right)
    _ = (x+y)*c+y*n := by rw [hn,hm];ring
    _ ≤ (a+b)*c+b*n :=
      Nat.add_le_add (Nat.mul_le_mul_right _ h.total) (Nat.mul_le_mul_right _ h.right)
    _ = a*c+b*d := by rw [hn];ring

theorem PairBound.mul (h : PairBound x y a b) (k : PairBound u v c d) :
    PairBound (x*u) (y*v) (a*c) (b*d) := by
  refine ⟨Nat.mul_le_mul h.order k.order,Nat.mul_le_mul h.left k.left,
    Nat.mul_le_mul h.right k.right,?_⟩
  rcases le_total x y with hl|hl
  · exact h.dot k hl
  rw [add_comm]
  exact h.flip.dot k.flip hl

theorem up_mono (h : x ≤ y) (w : ℕ) : Bare.up x w ≤ Bare.up y w :=
  Ramp.increasing w h

theorem up_lt (n : ℕ) (hw : 0 < w) : Bare.up n w*w < n+w := by
  have he := Nat.div_mul_le_self (n+w-1) w
  unfold Bare.up
  omega

theorem up_pair (hw : 0 < w) (h : x+y ≤ a+b) :
    Bare.up x w + Bare.up y w ≤ Bare.up a w + Bare.up b w + 1 := by
  by_contra! hc
  have hs := Nat.mul_le_mul_right w hc
  have ha : a ≤ Bare.up a w*w := Numbers.round _ hw
  have hb : b ≤ Bare.up b w*w := Numbers.round _ hw
  linarith only [hs,ha,hb,h,up_lt x hw,up_lt y hw]

theorem PairBound.next (h : PairBound x y a b) (hw : 0 < w) :
    PairBound (Bare.up x w) (Bare.up y w) (Bare.up a w+1) (Bare.up b w+1) := by
  have ho := up_mono h.order w
  have hl := up_mono h.left w
  have hr := up_mono h.right w
  have ht := up_pair hw h.total
  constructor <;> omega

end Wits.Gaussian.V14.FitPath.Affine.Polar
end

/- V14ChainPolarRateNode -/
section

namespace Wits.Gaussian.V14.FitPath.Affine.Polar
open Local Local.Table
set_option maxHeartbeats 28000000
set_option maxRecDepth 7200
set_option Elab.async false

variable {x y a b m s i j p n : ℕ}

theorem poly (h : PairBound x y a b) (hm : 0 < m) {k : ℕ} (hk : k ≤ 18) :
    PairBound (Bare.horner x m k) (Bare.horner y m k) (polynomial a m k) (polynomial b m k) := by
  induction k with
  | zero =>
    simp only [Bare.horner,polynomial]
    exact ⟨le_rfl,le_rfl,le_rfl,le_rfl⟩
  | succ k ih =>
    rw [Bare.horner,Bare.horner,polynomial,polynomial]
    exact (((ih (by omega)).mul h).next (Nat.mul_pos hm (by omega))).add Bare.unit

theorem powers (h : PairBound x y a b) (k : ℕ) :
    PairBound (Bare.power x k) (Bare.power y k) (squareUp a k) (squareUp b k) := by
  induction k with
  | zero => exact h
  | succ k ih =>
    rw [Bare.power,Bare.power,squareUp,squareUp]
    exact (ih.mul ih).next (show 0 < Bare.unit by decide)

theorem nodes (s : ℕ) (h : PairBound i j p n) :
    PairBound (Bare.node s i) (Bare.node s j) (bound s p) (bound s n) :=
  powers (poly ((h.scale (s*s)).mul h) (by decide : 0 < 64*(1250*4200*4200)) (by decide)) 6

theorem sum_cap (hw : 0 < m) (h : x+y ≤ a) :
    Bare.up x m + Bare.up y m ≤ Bare.up a m + 2 := by
  have ha : a ≤ Bare.up a m*m := Numbers.round _ hw
  apply Nat.le_of_mul_le_mul_right _ hw
  linarith only [ha,h,up_lt x hw,up_lt y hw]

theorem pair_cost (s : ℕ) (hi : p ≤ i) (hj : p ≤ j) (h : i+j+1 = p+(p+n)) :
    Hot.cost s i + Hot.cost s j ≤ cap s p n := by
  have hx := (nodes (i:=i) (j:=j+1) (p:=p) (n:=p+n) s
    ⟨by omega,by omega,by omega,by omega⟩).total
  have hy := (nodes (i:=i+1) (j:=j) (p:=p) (n:=p+n) s
    ⟨by omega,by omega,by omega,by omega⟩).total
  have hm : 0 < Bare.hundred s p := Table.hundred_pos s 4200 p
  have hi' : Bare.hundred s p ≤ Bare.hundred s i := Clip.hundred_inc le_rfl hi
  have hj' : Bare.hundred s p ≤ Bare.hundred s j := Clip.hundred_inc le_rfl hj
  unfold Hot.cost cap
  refine (Nat.add_le_add (Location.up_anti _ hm hi') (Location.up_anti _ hm hj')).trans ?_
  apply sum_cap hm
  omega

end Wits.Gaussian.V14.FitPath.Affine.Polar
end

/- V14ChainPolarRate -/
section

namespace Wits.Gaussian.V14.FitPath.Affine.Polar
open Local Local.Table
set_option maxHeartbeats 28000000
set_option maxRecDepth 7200
set_option Elab.async false

variable {s i j p n k : ℕ}

theorem hot_pos (hs : s ≤ 200) (hi : i < 4200) : 0 < Hot.cost s i := by
  rw [Hot.cost_eq]
  exact Location.charge_positive hs hi

theorem cell_pair (ht : s ≤ 200) (hp : p+n ≤ 2100) (hi : p ≤ i) (hk : p ≤ k)
    (h : i+k+1 = p+(p+n)) (j : ℕ) :
    2*price (cap s p n) (cap s (4200-p-n) n) (Hot.factor s p) j ≤
      Hot.pair s j i + Hot.pair s j k := by
  have h₁ : i < 2100 := by omega
  have h₂ : k < 2100 := by omega
  rw [←Hot.pair_eq _ _ (show i < 4200 by omega),←Hot.pair_eq _ _ (show k < 4200 by omega)]
  exact angle (hot_pos ht (by omega)) (hot_pos ht (by omega)) (hot_pos ht (by omega))
    (hot_pos ht (by omega)) (pair_cost s hi hk h) (pair_cost s (by omega) (by omega) (by omega))
    (increases s hi h₁) (increases s hk h₂) j

theorem reflect (n : ℕ) (f : ℕ → ℕ) :
    (∑ t ∈ Finset.range n, f (n-1-t)) = ∑ t ∈ Finset.range n, f t := by
  refine Finset.sum_bij (fun t _ => n-1-t) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro t ht;rw [Finset.mem_range] at ht ⊢;omega
  · intro a ha b hb;rw [Finset.mem_range] at ha hb;omega
  intro t ht;rw [Finset.mem_range] at ht
  exact ⟨n-1-t,Finset.mem_range.mpr (by omega),by omega⟩

theorem aggregate (ht : s ≤ 200) (j : ℕ) (hp : p+n ≤ 2100) :
    lump s j p n ≤ ∑ i ∈ Finset.range n, Hot.pair s j (p+i) := by
  have he := Finset.sum_le_sum (s:=Finset.range n) fun i hi =>
    cell_pair (i:=p+i) (k:=p+(n-1-i)) ht hp (by omega) (by omega)
      (by rw [Finset.mem_range] at hi;omega) j
  have hr := reflect n (fun i => Hot.pair s j (p+i))
  rw [Finset.sum_add_distrib,hr,Finset.sum_const,Finset.card_range,smul_eq_mul] at he
  unfold lump
  rw [mul_left_comm] at he
  omega

theorem lump_le {s j p n : ℕ} (_hs : 117 ≤ s) (ht : s ≤ 200) (_hj : j ≤ 256) (hp : p+n ≤ 2100) :
    lump s j p n ≤ ∑ i ∈ Finset.range n, Hot.pair s j (p+i) := by
  exact aggregate ht _ hp

end Wits.Gaussian.V14.FitPath.Affine.Polar
end

/- V14FitPathClipScalar -/
section

namespace Wits.Gaussian.V14.FitPath.Clip
open Local Local.Table Local.Numbers
set_option maxHeartbeats 2100000
set_option Elab.async false

variable {w d x y f n m p q r j : ℕ}

/-- Coefficients of the product (x w+y)(x(w+d)+y), normalized by w d. -/
theorem coefficients : ∀ k : Fin 255,
    let i := k.val + 1
    3*i^2*(i+1)^2 ≤ i^2*(2*i+1)*387 ∧ 3*(i^2+(i+1)^2) ≤ i^2*(2*i+1)*6 ∧
    3 ≤ i^2*(2*i+1) := by decide +kernel

theorem product_bound (h1 : 3*w*(w+d) ≤ w*d*387)
    (h2 : 3*(w+(w+d)) ≤ w*d*6) (h3 : 3 ≤ w*d) (x y : ℕ) :
    3*((x*w+y)*(x*(w+d)+y)) ≤ w*d*divisor x y := by
  have h := Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_right (x*x) h1)
    (Nat.mul_le_mul_right (x*y) h2)) (Nat.mul_le_mul_right (y*y) h3)
  unfold divisor
  linarith only [h]

theorem weighted (hd : 3*(p*q) ≤ w*d*divisor x y) (hr : r*divisor x y ≤ 3*f*x) :
    r*(p*q) ≤ w*d*f*x := by
  have h := (Nat.mul_le_mul_left r hd).trans_eq (show r*(w*d*divisor x y) =
    w*d*(r*divisor x y) by ring)
  linarith only [h.trans (Nat.mul_le_mul_left _ hr)]

theorem integer_step (hp : 0 < p) (hq : 0 < q) (he : q=p+x*d)
    (ha : f*w ≤ (n+1)*p) (hb : m*q ≤ f*(w+d)) (hc : r*(p*q) ≤ w*d*f*x) :
    m*w + r*(w+d) ≤ (n+1)*(w+d) := by
  apply Nat.le_of_mul_le_mul_right _ (Nat.mul_pos hp hq)
  calc
    _ = m*q*w*p + r*(p*q)*(w+d) := by ring
    _ ≤ f*(w+d)*w*p + w*d*f*x*(w+d) :=
      Nat.add_le_add (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hb))
        (Nat.mul_le_mul_right _ hc)
    _ = f*w*(w+d)*q := by rw [he];ring
    _ ≤ (n+1)*p*(w+d)*q := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ ha)
    _ = _ := by ring

theorem ratio (hj : 1 ≤ j) (hJ : j < 256) (hy : 0 < y) (hr : r*divisor x y ≤ 3*f*x) :
    (f*((j+1)^2)/(x*(j+1)^2+y))*j^2 + r*(j+1)^2 ≤
      (f*j^2/(x*j^2+y)+1)*(j+1)^2 := by
  have hh := coefficients ⟨j-1,by omega⟩
  dsimp only at hh
  rw [show j-1+1=j by omega] at hh
  have he : (j+1)^2 = j^2 + (2*j+1) := by ring
  rw [he] at hh ⊢
  have hv := product_bound hh.1 hh.2.1 hh.2.2 x y
  have hp : 0 < x*j^2+y := by omega
  have hq : 0 < x*(j^2+(2*j+1))+y := by omega
  exact integer_step hp hq (by ring)
    ((Nat.div_lt_iff_lt_mul hp).mp (Nat.lt_succ_self _)).le (Nat.div_mul_le_self _ _)
    (weighted hv hr)

end Wits.Gaussian.V14.FitPath.Clip
end

/- V14FitPathClipSum -/
section

namespace Wits.Gaussian.V14.FitPath.Clip
open Local Local.Table Local.Numbers
set_option maxHeartbeats 2350000
set_option Elab.async false

variable {s a i j : ℕ}

theorem step (hl : 117 ≤ a) (hs : a ≤ s) (hS : s ≤ a+5) (hc : s ≤ 200)
    (hj : 1 ≤ j) (hJ : j < 256) (hi : i < 4200) :
    Diagonal.raw s (j+1) i*j^2 + offset a (i/100)*(j+1)^2 ≤
      (Diagonal.raw s j i+1)*(j+1)^2 := by
  have hh := offset_bound (t:=i/100) hl hs hS hc (by omega) (by omega) hi
  have hy := Nat.mul_pos (show 0 < 65536 by decide)
    (Location.charge_positive hc (show 4200-1-i < 4200 by omega))
  have hp := ratio hj hJ hy hh
  simp only [pow_two] at hp ⊢
  exact hp

theorem block (a n : ℕ) :
    (∑ i ∈ Finset.range (100*n), offset a (i/100)) = 100*total a n := by
  induction n with
  | zero => simp [total]
  | succ n ih =>
    have he : (∑ i ∈ Finset.range 100, offset a ((100*n+i)/100)) = 100*offset a n := by
      rw [Finset.sum_congr rfl (g:=fun _ => offset a n) (by
        intro k hk
        rw [Finset.mem_range] at hk
        rw [show (100*n+k)/100=n by omega]), Finset.sum_const,Finset.card_range,smul_eq_mul]
    rw [show 100*(n+1)=100*n+100 by omega,Finset.sum_range_add,ih,he,total,Nat.mul_add]

theorem row (hl : 117 ≤ a) (hs : a ≤ s) (hS : s ≤ a+5) (hc : s ≤ 200)
    (hj : 1 ≤ j) (hJ : j < 256) :
    Diagonal.rawSum s (j+1)*j^2 + 100*total a 42*(j+1)^2 ≤
      (Diagonal.rawSum s j+4200)*(j+1)^2 := by
  have h := Finset.sum_le_sum (s:=Finset.range 4200)
    (fun i hi => step hl hs hS hc hj hJ (Finset.mem_range.mp hi))
  have hh := block a 42
  rw [show 100*42=4200 by decide] at hh
  simp only [Finset.sum_add_distrib,←Finset.sum_mul,hh,Finset.sum_const,
    Finset.card_range,smul_eq_mul,mul_one] at h
  exact h

theorem price (hs : a ≤ s) (hc : s ≤ 200) (ht : passes a = true) :
    denominator 4200 + Table.pref s * 4200 ≤ Table.pref s * (100*total a 42) := by
  have h₁ : Table.pref a ≤ Table.pref s := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hs _)
  have h₂ : Table.pref s ≤ Table.pref 200 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hc _)
  rw [passes,decide_eq_true_eq] at ht
  change denominator 4200 + Table.pref 200 * 4200 ≤ Table.pref a * (100*total a 42) at ht
  exact (Nat.add_le_add_left (Nat.mul_le_mul_right _ h₂) _).trans
    (ht.trans (Nat.mul_le_mul_right _ h₁))

end Wits.Gaussian.V14.FitPath.Clip
end

/- V14FitPathClipExact -/
section

namespace Wits.Gaussian.V14.FitPath.Clip
open Local Local.Table Local.Route Local.Numbers
set_option maxHeartbeats 2600000
set_option Elab.async false

variable {s j p q : ℕ}

theorem slope (hs : 117 ≤ s) (hc : s ≤ 200) (hj : 1 ≤ j) (hJ : j < 256) :
    intGrid s (j+1) * j^2 ≤ intGrid s j * (j+1)^2 := by
  let k : Fin 14 := ⟨(s-117)/6,by omega⟩
  let a := 117+6*k.val
  have h₀ : 117 ≤ a := by unfold a;omega
  have h₁ : a ≤ s := by unfold a k; dsimp only; omega
  have h₂ : s ≤ a+5 := by unfold a k; dsimp only; omega
  have he := price h₁ hc (trial k)
  have hr := row h₀ h₁ h₂ hc hj hJ
  have hd := den_positive (by decide : 0 < 4200)
  have hl : intGrid s (j+1)*denominator 4200 ≤ Table.pref s*Diagonal.rawSum s (j+1) :=
    Nat.div_mul_le_self _ _
  have hu : Table.pref s*Diagonal.rawSum s j ≤ (intGrid s j+1)*denominator 4200 :=
    ((Nat.div_lt_iff_lt_mul hd).mp (Nat.lt_succ_self _)).le
  apply Nat.le_of_mul_le_mul_right _ hd
  linarith only [Nat.mul_le_mul_left (Table.pref s) hr, Nat.mul_le_mul_right (j^2) hl,
    Nat.mul_le_mul_right ((j+1)^2) he,Nat.mul_le_mul_right ((j+1)^2) hu]

theorem zero (s : ℕ) : intGrid s 0 = 0 := by
  simp [intGrid,value,cellPay,Table.cell]

/-- The recurrence in the released procedure never changes an entry at
    any spacing permitted between two green vertices. -/
theorem identity (hs : 117 ≤ s) (hc : s ≤ 200) (hj : j ≤ 256) :
    prepared s j = intGrid s j := by
  rw [prepared]
  induction j with
  | zero => exact (zero s).symm
  | succ j ih =>
    rw [clipped]
    split
    · rfl
    next ht =>
      rw [ih (by omega)]
      exact min_eq_left ((Nat.le_div_iff_mul_le (pow_pos (Nat.pos_of_ne_zero ht) _)).mpr
        (slope hs hc (by omega) hj))

theorem exact_row (hs : 117 ≤ s) (hc : s ≤ 200) (hj : j ≤ 256) :
    entry (0::tableList s) j = intGrid s j := by
  rw [from_prepared s hj,identity hs hc hj]

def localPayment (s p q : ℕ) :=
  if q=0 then 0 else if q=p then p*intGrid s 256/10^8 else
    let i := address p q
    tabCharge p q i (intGrid s i) (intGrid s (i+1))

theorem two_samples (hs : 117 ≤ s) (hc : s ≤ 200) (hp : q ≤ p) :
    payment (tableList s) p q = localPayment s p q := by
  unfold payment localPayment
  split
  · rfl
  split
  · rw [exact_row hs hc (le_refl _)]
  next hh =>
    have hu := (exact_band (lt_of_le_of_ne hp hh)).1
    dsimp only
    rw [exact_row hs hc hu.le,exact_row hs hc hu]

theorem direct (hs : 117 ≤ s) (hc : s ≤ 200) (p q : ℕ) :
    charge (tableList s) p q = localPayment s (max p q) (min p q) :=
  two_samples hs hc min_le_max

end Wits.Gaussian.V14.FitPath.Clip
end

/- V14FitPathHotRead -/
section

namespace Wits.Gaussian.V14.FitPath.Hot
open Local Local.Table Local.Numbers Local.Route
set_option maxHeartbeats 1850000
set_option Elab.async false
variable {s j i n k x y z : ℕ}

theorem merge (h : block s j 0 n=x) (g : block s j n k=y) :
    block s j 0 (n+k) = x+y :=
  (append _ _ _ _).trans (congrArg₂ (·+·) h g)

theorem bounded (hs : 117 ≤ s) (hj : j ≤ 256) :
    Diagonal.rawSum s j < radix := by
  have hi (i : ℕ) : intFactor s 4200 i ≤ unit := by
    have hd : 0 < fullDen s 4200 := Nat.mul_pos (by decide)
      (pow_pos (denom_nonzero (by omega) (by decide)) _)
    apply Nat.le_of_mul_le_mul_right _ hd
    unfold intFactor
    exact (Nat.div_mul_le_self _ _).trans (Nat.mul_le_mul_left _ (Nat.sub_le _ _))
  have hb (i : ℕ) : Diagonal.raw s j i ≤ unit*unit*(256*256) :=
    (Nat.div_le_self _ _).trans (Nat.mul_le_mul (Nat.mul_le_mul_left _ (hi i)) (Nat.mul_le_mul hj hj))
  refine lt_of_le_of_lt (Finset.sum_le_sum (s:=Finset.range 4200) (fun i _ => hb i)) ?_
  rw [Finset.sum_const,Finset.card_range,smul_eq_mul]
  decide

def scale (s n : ℕ) := Table.pref s*n/Table.denominator 4200
def project (s n : ℕ) := (scale s (n%radix),scale s (n/radix%radix),scale s (n/radix/radix))

theorem read (s z : ℕ) (hx : x < radix) (hy : y < radix) :
    project s (pack x y z) = (scale s x, scale s y, scale s z) := by
  have hr : 0 < radix := by decide
  rw [project,show pack x y z = x+(y+z*radix)*radix by unfold pack;ring,
    Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt hx,
    Nat.add_mul_div_right _ _ hr,Nat.div_eq_of_lt hx,zero_add,
    Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt hy,
    Nat.add_mul_div_right _ _ hr,Nat.div_eq_of_lt hy,zero_add]

theorem project_rates (hs : 117 ≤ s) (hj : j < 256) (h : block s j 0 2100=n) :
    project s n = (intGrid s j,intGrid s (j+1),intGrid s 256) := by
  rw [←h,assembled,read _ _ (bounded hs hj.le) (bounded hs hj)]
  rfl

theorem exact_points (hs : 117 ≤ s) (hc : s ≤ 200) (hj : j < 256) (h : block s j 0 2100=n)
    (hz : project s n = (x,y,z)) :
    ordinateRow (tableList s) j = x ∧ ordinateRow (tableList s) (j+1) = y ∧
    ordinateRow (tableList s) 256 = z := by
  rw [project_rates hs hj h,Prod.mk.injEq,Prod.mk.injEq] at hz
  unfold ordinateRow
  rw [Clip.exact_row hs hc hj.le,Clip.exact_row hs hc hj,Clip.exact_row hs hc le_rfl,
    hz.1,hz.2.1,hz.2.2]
  exact ⟨rfl,rfl,rfl⟩

end Wits.Gaussian.V14.FitPath.Hot
end

/- V14ChainGallopPCount -/
section

namespace Wits.Gaussian.V14.FitPath.Affine
open Local Local.Numbers Local.Route Local.Table Local.Chain Local.Location Local.Marked
set_option maxHeartbeats 4000000
set_option maxRecDepth 7000
set_option Elab.async false
namespace Polar
open Local.Chain.Envelope Pool
variable {s j i p n k m : ℕ}

variable {w c x y : ℕ}

def scalar (s j p w : ℕ) : ℕ → ℕ
  | 0 => 0
  | k+1 => lump s j p (w%256) + scalar s j (p+w%256) (w/256) k

theorem scalar_le (ht : s ≤ 200) (j : ℕ) (hp : p+span w k ≤ 2100) :
    scalar s j p w k ≤ ∑ i ∈ Finset.range (span w k), Hot.pair s j (p+i) := by
  induction k generalizing p w with
  | zero => simp [scalar,span]
  | succ k ih =>
    rw [span] at hp ⊢
    rw [scalar,Finset.sum_range_add]
    simp only [←Nat.add_assoc]
    exact Nat.add_le_add (aggregate ht _ (by omega)) (ih (by omega))

theorem reduced_scalar (ht : s ≤ 200) (j : ℕ) (hp : p+span w k ≤ 2100) :
    scalar s j p w k ≤ Diagonal.rawSum s j := by
  have h : Diagonal.rawSum s j = run (Hot.pair s j) 2100 := (Hot.fold (Diagonal.raw s j)).symm
  apply le_trans (scalar_le ht j hp)
  rw [h,←run_eq]
  have he := Finset.sum_le_sum_of_subset (f:=Hot.pair s j)
    (Finset.range_mono hp)
  rw [Finset.sum_range_add] at he
  exact le_trans (Nat.le_add_left ..) he

theorem batch_eq : batch s c (m+1) p w k =
    scalar s (angleAt c) p w k + Hot.radix * batch s (c/256) m p w k := by
  induction k generalizing p w with
  | zero => simp [batch,scalar]
  | succ k ih =>
    rw [batch,scalar,ih,batch]
    unfold piece lump
    rw [code]
    ring

theorem projection (hs : 117 ≤ s) (ht : s ≤ 200)
    (hp : p+span w k ≤ 2100) (hi : i < m) :
    project (batch s c m p w k) i = scalar s (view c i) p w k := by
  induction m generalizing i c with
  | zero => omega
  | succ m ih =>
    have ha : scalar s (angleAt c) p w k < Hot.radix :=
      lt_of_le_of_lt (reduced_scalar ht _ hp) (Hot.bounded hs (by unfold angleAt;omega))
    rw [batch_eq,project]
    cases i with
    | zero =>
      rw [pow_zero,Nat.div_one,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt ha,view,pow_zero,Nat.div_one]
    | succ i =>
      rw [pow_succ',←Nat.div_div_eq_div_mul,Nat.add_mul_div_left _ _ (by decide),
        Nat.div_eq_of_lt ha,zero_add,←project,ih (by omega),view,view,pow_succ',
        Nat.div_div_eq_div_mul]

theorem audit (hs : 117 ≤ s) (ht : s ≤ 200)
    (hp : p+span w k ≤ 2100) (hi : i < m) (hx : batch s c m p w k = x) :
    bill s x i ≤ ordinateRow (tableList s) (view c i) := by
  rw [←hx,bill,projection hs ht hp hi,ordinateRow,
    Clip.exact_row hs ht (by unfold view angleAt;omega)]
  apply Nat.cast_le.mpr
  exact Nat.div_le_div_right (Nat.mul_le_mul_left (Table.pref s) (reduced_scalar ht (view c i) hp))

end Polar
end Wits.Gaussian.V14.FitPath.Affine
end

/- V14ChainShieldUSecant -/
section

noncomputable section
namespace Wits.Gaussian.V14.FitPath.Pool.Shield
open Local Local.Route Local.Table
set_option maxHeartbeats 4000000
set_option maxRecDepth 4800
set_option Elab.async false
variable {Y : ℕ → ℝ} {a b i j p q : ℕ} {x y r s : ℝ} {n : ℕ} {z : ℤ}


theorem knot_le_line (h : Slopes Y) (hi : i ≤ 256) (hj : j < 256) :
    Y i ≤ fee Y j 1 (axis i) := by
  rcases lt_or_eq_of_le hi with hi | rfl
  · have hf : Fits i 1 (axis i) :=
      ⟨hi,zero_le_one,by unfold axis;positivity,by simp,by simpa using (axis_step i).le⟩
    have ht := h.optimize hf hj
    simpa only [fee_lower Y i,one_mul,sub_self,zero_mul,add_zero] using ht
  have hf : Fits 255 1 (axis 256) :=
    ⟨by decide,zero_le_one,by unfold axis;positivity,by simpa using (axis_step 255).le,by simp⟩
  have ht := h.optimize hf hj
  rw [fee_upper Y 255] at ht
  simpa only [one_mul,sub_self,zero_mul,add_zero] using ht

theorem secant (h : Slopes Y) (ha : a ≤ 256) (hb : b ≤ 256)
    (hl : r + axis a * s ≤ Y a) (hr : r + axis b * s ≤ Y b)
    (hx : 0 ≤ x) (hy : x*axis a ≤ y) (hz : y ≤ x*axis b) (hj : j < 256) :
    x*r+y*s ≤ fee Y j x y := by
  rcases le_total s (gradient Y j) with ht|ht
  · have hu := mul_le_mul_of_nonneg_left (hl.trans (knot_le_line h ha hj)) hx
    have hv := mul_le_mul_of_nonneg_left ht (sub_nonneg.mpr hy)
    unfold fee at hu ⊢
    linarith only [hu,hv]
  have hu := mul_le_mul_of_nonneg_left (hr.trans (knot_le_line h hb hj)) hx
  have hv := mul_le_mul_of_nonneg_left ht (sub_nonneg.mpr hz)
  unfold fee at hu ⊢
  linarith only [hu,hv]

theorem charge_secant (hd : Slopes (ordinateRow (tableList n)))
    (ha : a ≤ 256) (hb : b ≤ 256)
    (hl : r + axis a * s ≤ ordinateRow (tableList n) a)
    (hr : r + axis b * s ≤ ordinateRow (tableList n) b)
    (hy : (max (p:ℝ) q)*axis a ≤ 65536*min (p:ℝ) q)
    (hz : 65536*min (p:ℝ) q ≤ (max (p:ℝ) q)*axis b)
    (hn : (z:ℝ)*10^8 ≤ (max (p:ℝ) q)*r + (65536*min (p:ℝ) q)*s) :
    z ≤ (charge (tableList n) p q:ℤ) := by
  have hf := band_fits (min_le_max : min p q ≤ max p q)
  rw [charge,bill_formula n min_le_max,Price,Int.le_floor]
  have hm : ((min p q:ℕ):ℝ) ≤ max p q := by exact_mod_cast (min_le_max : min p q ≤ max p q)
  rw [max_eq_left hm,min_eq_right hm]
  rw [Nat.cast_max,Nat.cast_min] at hf ⊢
  exact (le_div_iff₀ (by norm_num : (0:ℝ) < 10^8)).mpr
    (hn.trans (secant hd ha hb hl hr hf.2.1 hy hz hf.1))

end Wits.Gaussian.V14.FitPath.Pool.Shield
end
end

/- V14ChainShieldVLines -/
section

noncomputable section
namespace Wits.Gaussian.V14.FitPath.Pool.Shield
open Local Local.Route Local.Table
set_option maxHeartbeats 4000000
set_option maxRecDepth 4800
set_option Elab.async false
variable {Y : ℕ → ℝ} {a b i j p q : ℕ} {x y r s : ℝ} {n : ℕ} {z : ℤ}



variable {A B C : ℕ}

def linePrice (a b A B p q : ℕ) : ℕ :=
  let m := max p q
  let n := min p q
  (m*A*(b^2-a^2)+(65536*n-m*a^2)*(B-A))/((b^2-a^2)*10^8)

theorem line_bound (hd : Slopes (ordinateRow (tableList n)))
    (ha : a < b) (hb : b ≤ 256)
    (hu : A ≤ B) (hl : A ≤ ordinateRow (tableList n) a) (hr : B ≤ ordinateRow (tableList n) b)
    (hy : max p q * a^2 ≤ 65536*min p q) (hz : 65536*min p q ≤ max p q * b^2) :
    linePrice a b A B p q ≤ charge (tableList n) p q := by
  let t := ((B:ℝ)-A)/(axis b-axis a)
  have hq : a^2 < b^2 := Nat.pow_lt_pow_left ha (by decide)
  have hd' : 0 < axis b-axis a := sub_pos.mpr (by unfold axis;exact_mod_cast hq)
  have h1 : (A:ℝ)-axis a*t+axis a*t ≤ ordinateRow (tableList n) a := by rw [sub_add_cancel];exact hl
  have h2 : (A:ℝ)-axis a*t+axis b*t ≤ ordinateRow (tableList n) b := by
    have hu' : (axis b-axis a)*t = (B:ℝ)-A := by rw [mul_comm];exact div_mul_cancel₀ _ hd'.ne'
    linarith only [hu',hr]
  have h3 : (max (p:ℝ) q)*axis a ≤ 65536*min (p:ℝ) q := by unfold axis;exact_mod_cast hy
  have h4 : 65536*min (p:ℝ) q ≤ (max (p:ℝ) q)*axis b := by unfold axis;exact_mod_cast hz
  apply Int.ofNat_le.mp
  apply charge_secant hd (by omega : a ≤ 256) hb h1 h2 h3 h4
  have hn := Nat.div_mul_le_self
    (max p q*A*(b^2-a^2)+(65536*min p q-max p q*a^2)*(B-A)) ((b^2-a^2)*10^8)
  change linePrice a b A B p q*((b^2-a^2)*10^8) ≤ _ at hn
  have hw := Nat.cast_le (α:=ℝ) |>.mpr hn
  simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_sub hy,Nat.cast_sub hq.le,Nat.cast_sub hu,
    Nat.cast_pow,Nat.cast_ofNat,Nat.cast_min,Nat.cast_max] at hw
  rw [Int.cast_natCast]
  apply le_of_mul_le_mul_right _ hd'
  have ht : t*(axis b-axis a) = (B:ℝ)-A := div_mul_cancel₀ _ hd'.ne'
  unfold axis at *
  have hm := congrArg (fun x => ((65536:ℝ)*min (p:ℝ) q-max (p:ℝ) q*(a:ℝ)^2)*x) ht
  linarith only [hw,hm]

def trio (a A B C p q : ℕ) :=
  min (linePrice 0 a 0 A p q)
    (min (linePrice a (a+1) A B p q) (linePrice (a+1) 256 B C p q))

theorem trio_bound (hd : Slopes (ordinateRow (tableList n)))
    (ha : 0 < a) (hb : a+1 < 256) (h1 : A ≤ B) (h2 : B ≤ C)
    (hA : A ≤ ordinateRow (tableList n) a) (hB : B ≤ ordinateRow (tableList n) (a+1)) (hC : C ≤ ordinateRow (tableList n) 256)
    (p q : ℕ) : trio a A B C p q ≤ charge (tableList n) p q := by
  unfold trio
  rcases le_total (65536*min p q) (max p q*a^2) with hy|hy
  · exact min_le_of_left_le (line_bound hd ha (by omega) (Nat.zero_le _)
      (by simp [ordinateRow,entry]) hA (by simp) hy)
  apply min_le_of_right_le
  rcases le_total (65536*min p q) (max p q*(a+1)^2) with hz|hz
  · exact min_le_of_left_le (line_bound hd (by omega) hb.le h1 hA hB hy hz)
  exact min_le_of_right_le (line_bound hd hb le_rfl h2 hB hC hz
    (by have h : min p q ≤ max p q := min_le_max;omega))

end Wits.Gaussian.V14.FitPath.Pool.Shield
end
end

/- V14FitPathCurveReady -/
section

namespace Wits.Gaussian.V14.FitPath.Curve
set_option maxHeartbeats 4000000
set_option maxRecDepth 2600
set_option Elab.async false

theorem ready {s : ℕ} (hs : 117 ≤ s) (hc : s ≤ 200) (r : Fin 4) :
    ∃ a b k n : ℕ, a ≤ s ∧ s ≤ b ∧ k*n = 4200 ∧ passes a b k r n = true := by
  by_cases h117 : s ≤ 128
  · refine ⟨117,128,100,42,by omega,by omega,by decide,?_⟩
    fin_cases r
    · exact fee117_0
    · exact fee117_1
    · exact fee117_2
    · exact fee117_3
  by_cases h129 : s ≤ 140
  · refine ⟨129,140,100,42,by omega,by omega,by decide,?_⟩
    fin_cases r
    · exact fee129_0
    · exact fee129_1
    · exact fee129_2
    · exact fee129_3
  by_cases h141 : s ≤ 150
  · refine ⟨141,150,100,42,by omega,by omega,by decide,?_⟩
    fin_cases r
    · exact fee141_0
    · exact fee141_1
    · exact fee141_2
    · exact fee141_3
  by_cases h151 : s ≤ 158
  · refine ⟨151,158,100,42,by omega,by omega,by decide,?_⟩
    fin_cases r
    · exact fee151_0
    · exact fee151_1
    · exact fee151_2
    · exact fee151_3
  by_cases h159 : s ≤ 164
  · refine ⟨159,164,100,42,by omega,by omega,by decide,?_⟩
    fin_cases r
    · exact fee159_0
    · exact fee159_1
    · exact fee159_2
    · exact fee159_3
  by_cases h165 : s ≤ 169
  · refine ⟨165,169,100,42,by omega,by omega,by decide,?_⟩
    fin_cases r
    · exact fee165_0
    · exact fee165_1
    · exact fee165_2
    · exact fee165_3
  by_cases h170 : s ≤ 174
  · refine ⟨170,174,100,42,by omega,by omega,by decide,?_⟩
    fin_cases r
    · exact fee170_0
    · exact fee170_1
    · exact fee170_2
    · exact fee170_3
  by_cases h175 : s ≤ 178
  · refine ⟨175,178,50,84,by omega,by omega,by decide,?_⟩
    fin_cases r
    · exact fee175_0
    · exact fee175_1
    · exact fee175_2
    · exact fee175_3
  by_cases h179 : s ≤ 182
  · refine ⟨179,182,50,84,by omega,by omega,by decide,?_⟩
    fin_cases r
    · exact fee179_0
    · exact fee179_1
    · exact fee179_2
    · exact fee179_3
  by_cases h183 : s ≤ 186
  · refine ⟨183,186,50,84,by omega,by omega,by decide,?_⟩
    fin_cases r
    · exact fee183_0
    · exact fee183_1
    · exact fee183_2
    · exact fee183_3
  by_cases h187 : s ≤ 189
  · refine ⟨187,189,50,84,by omega,by omega,by decide,?_⟩
    fin_cases r
    · exact fee187_0
    · exact fee187_1
    · exact fee187_2
    · exact fee187_3
  by_cases h190 : s ≤ 192
  · refine ⟨190,192,25,168,by omega,by omega,by decide,?_⟩
    fin_cases r
    · exact fee190_0
    · exact fee190_1
    · exact fee190_2
    · exact fee190_3
  by_cases h193 : s ≤ 195
  · refine ⟨193,195,25,168,by omega,by omega,by decide,?_⟩
    fin_cases r
    · exact fee193_0
    · exact fee193_1
    · exact fee193_2
    · exact fee193_3
  by_cases h196 : s ≤ 197
  · refine ⟨196,197,25,168,by omega,by omega,by decide,?_⟩
    fin_cases r
    · exact fee196_0
    · exact fee196_1
    · exact fee196_2
    · exact fee196_3
  by_cases h198 : s ≤ 199
  · refine ⟨198,199,25,168,by omega,by omega,by decide,?_⟩
    fin_cases r
    · exact fee198_0
    · exact fee198_1
    · exact fee198_2
    · exact fee198_3
  · refine ⟨200,200,25,168,by omega,by omega,by decide,?_⟩
    fin_cases r
    · exact fee200_0
    · exact fee200_1
    · exact fee200_2
    · exact fee200_3

end Wits.Gaussian.V14.FitPath.Curve
end

/- V14FitPathCurveCharge -/
section

namespace Wits.Gaussian.V14.FitPath.Curve
open Local Local.Table Local.Numbers
set_option maxHeartbeats 1700000
set_option Elab.async false

variable {s a b n i t k : ℕ}

theorem upper_charge (hs : a ≤ s) (hS : s ≤ b) (hn : n ≤ i) (hi : i < n+k) :
    Table.charged s 4200 i ≤ upper a b k n := by
  rw [Table.charged,upper,Diagonal.equal_node]
  apply (Location.up_anti _ (hundred_pos _ _ _) (Clip.hundred_inc hs hn)).trans
  apply Ramp.increasing _
  apply Nat.mul_le_mul_right
  rw [valueAt,two_mul]
  exact Nat.add_le_add (Clip.node_right hS hi.le) (Clip.node_right hS hi)

theorem lower_charge (hs : a ≤ s) (hS : s ≤ b) (hn : n ≤ i) (hi : i < n+k) :
    lower a b k n ≤ Table.charged s 4200 i := by
  have hu := Clip.hundred_inc hS hi.le
  rw [lower,Diagonal.equal_node,Table.charged]
  apply Nat.le_of_mul_le_mul_right _ (hundred_pos s 4200 i)
  refine (Nat.mul_le_mul_left _ hu).trans ((Nat.div_mul_le_self _ _).trans
    (le_trans ?_ (Numbers.round _ (hundred_pos s 4200 i))))
  rw [valueAt,two_mul]
  exact Nat.mul_le_mul_right _ (Nat.add_le_add (Clip.node_right hs hn)
    (Clip.node_right hs (hn.trans (Nat.le_succ i))))

theorem Q_mono {x y X Y : ℕ} (r : Fin 4) (hx : x ≤ X) (hy : y ≤ Y) :
    Q r x y ≤ Q r X Y :=
  Nat.add_le_add (Nat.add_le_add (Nat.add_le_add
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hx _))
    (Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hx _)) hy))
    (Nat.mul_le_mul (Nat.mul_le_mul_left _ hx) (Nat.pow_le_pow_left hy _)))
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hy _))

theorem budget (hs : a ≤ s) (hS : s ≤ b) (hl : 117 ≤ s) (hc : s ≤ 200)
    (hn : k*n=4200) (r : Fin 4) (hi : i < 4200) :
    residual a b k r (i/k) * Q r (Table.charged s 4200 i)
      (65536*Table.charged s 4200 (4200-1-i)) ≤
      C*(unit*intFactor s 4200 i)*Table.charged s 4200 i*
        (65536*Table.charged s 4200 (4200-1-i)) := by
  have hk : 0 < k := Nat.pos_of_ne_zero (by intro h;rw [h,zero_mul] at hn; contradiction)
  have ht : i/k < n := (Nat.div_lt_iff_lt_mul hk).mpr (by rw [mul_comm,hn]; exact hi)
  have hh : k*(i/k)+k ≤ 4200 := by rw [←Nat.mul_succ,←hn];exact Nat.mul_le_mul_left _ ht
  have ht₁ : k*(i/k) ≤ i := by rw [mul_comm];exact Nat.div_mul_le_self _ _
  have ht₂ : i < k*(i/k)+k := by
    have hm := Nat.mod_add_div i k
    have hrem := Nat.mod_lt i hk
    omega
  have hl₁ : 4200-k*(i/k)-k ≤ 4200-1-i := by omega
  have hl₂ : 4200-1-i < 4200-k*(i/k)-k+k := by omega
  have h₁ := Q_mono r (upper_charge hs hS ht₁ ht₂)
    (Nat.mul_le_mul_left 65536 (upper_charge hs hS hl₁ hl₂))
  have h₂ := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left C
    (Nat.mul_le_mul_left unit (Diagonal.minimum_factor (show 88 ≤ s by omega) hc hi)))
    (lower_charge hs hS ht₁ ht₂)) (Nat.mul_le_mul_left 65536 (lower_charge hs hS hl₁ hl₂))
  exact (Nat.mul_le_mul_left _ h₁).trans ((Nat.div_mul_le_self _ _).trans h₂)

end Wits.Gaussian.V14.FitPath.Curve
end

/- V14FitPathCurveCompare -/
section

namespace Wits.Gaussian.V14.FitPath.Curve
set_option maxHeartbeats 1600000
set_option Elab.async false

variable {a b x y z h t f w r : ℕ} {u : Fin 4}

/-- Polynomial envelope of the three denominators in a second difference. -/
theorem envelope (h1 : C*(x*y*z) ≤ t*m1 u)
    (h2 : C*(x*y+x*z+y*z) ≤ t*m2 u)
    (h3 : C*(x+y+z) ≤ t*m3 u) (h4 : C ≤ t*m4 u) (a b : ℕ) :
    C*((a*x+b)*(a*y+b)*(a*z+b)) ≤ t*Q u a b := by
  have h₀ := Nat.add_le_add (Nat.add_le_add (Nat.add_le_add
    (Nat.mul_le_mul_right (a^3) h1) (Nat.mul_le_mul_right (a^2*b) h2))
    (Nat.mul_le_mul_right (a*b^2) h3)) (Nat.mul_le_mul_right (b^3) h4)
  unfold Q
  linarith only [h₀]

theorem normalize (h1 : C*w ≤ t*Q u a b) (h2 : r*Q u a b ≤ C*f*a*b) :
    r*w ≤ t*f*a*b := by
  apply Nat.le_of_mul_le_mul_right _ (by decide : 0 < C)
  linarith only [Nat.mul_le_mul_left r h1,Nat.mul_le_mul_left t h2]

theorem reflected (a b : ℕ) :
    C*(65536^3*(a+b)^3) ≤ 511^2*Q 3 a (65536*b) := by
  have h₀ := Nat.add_le_add (Nat.add_le_add (Nat.add_le_add
    (Nat.mul_le_mul_right (a^3) join.1) (Nat.mul_le_mul_right (a^2*(65536*b)) join.2.1))
    (Nat.mul_le_mul_right (a*(65536*b)^2) join.2.2.1))
    (Nat.mul_le_mul_right ((65536*b)^3) join.2.2.2)
  unfold Q
  linarith only [h₀]

set_option maxRecDepth 200000 in
theorem reflected_bound (hr : r*Q 3 a (65536*b) ≤ C*f*a*(65536*b)) :
    r*((a+b)*(a*65025+65536*b)*(b*65025+65536*a)) ≤ 511^2*f*a*b := by
  have h₀ := normalize (reflected a b) hr
  have h₁ : a*65025+65536*b ≤ 65536*(a+b) := by omega
  have h₂ : b*65025+65536*a ≤ 65536*(a+b) := by omega
  refine le_trans (Nat.mul_le_mul_left r (Nat.mul_le_mul (Nat.mul_le_mul_left _ h₁) h₂)) ?_
  linarith only [h₀]

end Wits.Gaussian.V14.FitPath.Curve
end

/- V14FitPathCurveFall -/
section

namespace Wits.Gaussian.V14.FitPath.Curve
set_option maxHeartbeats 1900000
set_option Elab.async false
variable {a b x y z h d p q t f u v w r j : ℕ}

/-- At three adjacent knots, the exact loss after linear interpolation is
    a positive rational multiple of both charges. The center floor costs ≤1. -/
theorem second (hp : 0 < p) (hq : 0 < q) (ht : 0 < t)
    (ep : p=a*x+b) (eq : q=a*y+b) (et : t=a*z+b)
    (ey : y=x+h) (ez : z=y+d)
    (hu : u*p ≤ f*x) (hw : w*t ≤ f*z) (hv : f*y ≤ (v+1)*q)
    (hr : r*(p*q*t) ≤ h*d*f*a*b) :
    d*u+h*w+(h+d)*r ≤ (h+d)*(v+1) := by
  apply Nat.le_of_mul_le_mul_right _ (Nat.mul_pos (Nat.mul_pos hp hq) ht)
  calc
    _ = u*p*(d*q*t)+w*t*(h*p*q)+r*(p*q*t)*(h+d) := by ring
    _ ≤ f*x*(d*q*t)+f*z*(h*p*q)+h*d*f*a*b*(h+d) :=
      Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_right _ hu) (Nat.mul_le_mul_right _ hw))
        (Nat.mul_le_mul_right _ hr)
    _ = f*y*((h+d)*p*t) := by rw [ep,eq,et,ez,ey];ring
    _ ≤ (v+1)*q*((h+d)*p*t) := Nat.mul_le_mul_right _ hv
    _ = _ := by ring

def raw (a b f j : ℕ) := f*(j*j)/(a*(j*j)+b)

theorem fall (hb : 0 < b) (hj : j+1 < 256) (hr : r*Q (mode j) a b ≤ C*f*a*b) :
    (2*j+3)*raw a b f j + (2*j+1)*raw a b f (j+2) + (2*j+1+(2*j+3))*r ≤
      (2*j+1+(2*j+3))*(raw a b f (j+1)+1) := by
  have hm := bounds ⟨j,by omega⟩
  dsimp only at hm
  have hs := normalize (envelope hm.1 hm.2.1 hm.2.2.1 hm.2.2.2 a b) hr
  have hp (i : ℕ) : 0 < a*(i*i)+b := by omega
  exact second (hp j) (hp (j+1)) (hp (j+2)) rfl rfl rfl (by ring) (by ring)
    (Nat.div_mul_le_self _ _) (Nat.div_mul_le_self _ _)
    ((Nat.div_lt_iff_lt_mul (hp (j+1))).mp (Nat.lt_succ_self _)).le hs

end Wits.Gaussian.V14.FitPath.Curve
end

/- V14FitPathCurveMeet -/
section

namespace Wits.Gaussian.V14.FitPath.Curve
open Local Local.Table Local.Numbers
set_option maxHeartbeats 1700000
set_option Elab.async false
variable {a b p q f u v w r : ℕ}

/-- Reflection switches the denominator charges. Pairing both orientations
    gives an exact endpoint remainder proportional to 511 squared. -/
theorem endpoint (hm : 0 < a+b) (hp : 0 < p) (hq : 0 < q)
    (ep : p=a*65025+65536*b) (eq : q=b*65025+65536*a)
    (hu : u*p ≤ f*65025) (hv : v*q ≤ f*65025) (hw : f ≤ (w+1)*(a+b))
    (hr : r*((a+b)*p*q) ≤ 511^2*f*a*b) :
    65536*(u+v)+130561*r ≤ 130561*(w+1) := by
  apply Nat.le_of_mul_le_mul_right _ (Nat.mul_pos (Nat.mul_pos hm hp) hq)
  calc
    _ = u*p*(65536*(a+b)*q)+v*q*(65536*(a+b)*p)+r*((a+b)*p*q)*130561 := by ring
    _ ≤ f*65025*(65536*(a+b)*q)+f*65025*(65536*(a+b)*p)+511^2*f*a*b*130561 :=
      Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_right _ hu) (Nat.mul_le_mul_right _ hv))
        (Nat.mul_le_mul_right _ hr)
    _ = f*(130561*p*q) := by rw [ep,eq];ring
    _ ≤ (w+1)*(a+b)*(130561*p*q) := Nat.mul_le_mul_right _ hw
    _ = _ := by ring

set_option maxRecDepth 200000 in
theorem meet (ha : 0 < a) (hb : 0 < b)
    (hr : r*Q 3 a (65536*b) ≤ C*(unit*f)*a*(65536*b)) :
    65536*(Table.cell a b 256 255 f + Table.cell b a 256 255 f) + 130561*r ≤
      130561*(Table.cell a b 256 256 f + 1) := by
  have hm : 0 < a+b := by omega
  have hp : 0 < a*65025+65536*b := by omega
  have hq : 0 < b*65025+65536*a := by omega
  refine endpoint hm hp hq rfl rfl (Nat.div_mul_le_self _ _) (Nat.div_mul_le_self _ _) ?_
    (reflected_bound hr)
  apply Nat.le_of_mul_le_mul_right _ (by decide : 0 < 256*256)
  rw [mul_assoc _ (a+b),show (a+b)*(256*256)=a*(256*256)+256*256*b by ring]
  have he : 0 < a*(256*256)+256*256*b := by norm_num; omega
  exact ((Nat.div_lt_iff_lt_mul he).mp (Nat.lt_succ_self _)).le

end Wits.Gaussian.V14.FitPath.Curve
end

/- V14FitPathCurveRows -/
section

namespace Wits.Gaussian.V14.FitPath.Curve
open Local Local.Table Local.Numbers
set_option maxHeartbeats 1900000
set_option Elab.async false
variable {a b k s j i n : ℕ}

theorem chunks (f : ℕ → ℕ) (n : ℕ) (hk : 0 < k) :
    (∑ i ∈ Finset.range (k*n), f (i/k)) = k * ∑ t ∈ Finset.range n, f t := by
  induction n with
  | zero => simp
  | succ n ih =>
    have he : (∑ i ∈ Finset.range k, f ((k*n+i)/k)) = k*f n := by
      rw [Finset.sum_congr rfl (g:=fun _ => f n) (by
        intro t ht
        rw [Finset.mem_range] at ht
        rw [add_comm (k*n),mul_comm k n,Nat.add_mul_div_right _ _ hk,Nat.div_eq_of_lt ht,zero_add]),
        Finset.sum_const,Finset.card_range,smul_eq_mul]
    rw [Nat.mul_succ,Finset.sum_range_add,ih,he,Finset.sum_range_succ,mul_add]

theorem amount (a b : ℕ) (r : Fin 4) (hn : k*n=4200) :
    (∑ i ∈ Finset.range 4200, residual a b k r (i/k)) = k*total a b k r n := by
  have hk : 0 < k := Nat.pos_of_ne_zero (by intro h;rw [h,zero_mul] at hn; contradiction)
  rw [←hn,chunks _ _ hk]
  congr 1
  clear hn
  induction n with
  | zero => simp [total]
  | succ n ih => rw [Finset.sum_range_succ,ih,total]

theorem fall_row (hs : a ≤ s) (hS : s ≤ b) (hl : 117 ≤ s) (hc : s ≤ 200)
    (hn : k*n=4200) (hj : j+1 < 256) :
    (2*j+3)*Diagonal.rawSum s j + (2*j+1)*Diagonal.rawSum s (j+2) +
      (2*j+1+(2*j+3))*(k*total a b k (mode j) n) ≤
      (2*j+1+(2*j+3))*(Diagonal.rawSum s (j+1)+4200) := by
  have hu (i : ℕ) (h : i ∈ Finset.range 4200) :=
    fall (Nat.mul_pos (by decide : 0 < 65536)
      (Location.charge_positive hc (show 4200-1-i < 4200 by omega))) hj
      (budget hs hS hl hc hn (mode j) (Finset.mem_range.mp h))
  have hp := Finset.sum_le_sum hu
  simp only [Finset.sum_add_distrib,←Finset.mul_sum,amount a b _ hn,Finset.sum_const,
    Finset.card_range,smul_eq_mul,mul_one] at hp
  exact hp

theorem meet_cell (hs : a ≤ s) (hS : s ≤ b) (hl : 117 ≤ s) (hc : s ≤ 200)
    (hn : k*n=4200) (hi : i < 4200) :
    65536*(Diagonal.raw s 255 i + Diagonal.raw s 255 (4200-1-i)) +
      130561*residual a b k 3 (i/k) ≤ 130561*(Diagonal.raw s 256 i + 1) := by
  simp only [Diagonal.raw,cellPay,denB,Bool.false_eq_true,if_false,Diagonal.reverse_factor s hi,
    show 4200-1-(4200-1-i)=i by omega]
  exact meet (Location.charge_positive hc hi) (Location.charge_positive hc (by omega))
    (budget hs hS hl hc hn 3 hi)

theorem meet_row (hs : a ≤ s) (hS : s ≤ b) (hl : 117 ≤ s) (hc : s ≤ 200)
    (hn : k*n=4200) :
    65536*Diagonal.rawSum s 255 + 65536*Diagonal.rawSum s 255 +
      130561*(k*total a b k 3 n) ≤ 130561*(Diagonal.rawSum s 256+4200) := by
  have hp := Finset.sum_le_sum (s:=Finset.range 4200)
    (fun i hi => meet_cell hs hS hl hc hn (Finset.mem_range.mp hi))
  simp only [Finset.sum_add_distrib,←Finset.mul_sum,amount a b _ hn,Finset.sum_const,
    Finset.card_range,smul_eq_mul,mul_one,Diagonal.reverse_sum] at hp
  rw [←mul_add]
  exact hp

end Wits.Gaussian.V14.FitPath.Curve
end

/- V14FitPathCurveValid -/
section

namespace Wits.Gaussian.V14.FitPath.Curve
open Local Local.Table Local.Numbers Local.Route
set_option maxHeartbeats 2100000
set_option Elab.async false
variable {a b k s j n u v w p q t : ℕ} {r : Fin 4}

theorem price (hs : a ≤ s) (hc : s ≤ 200) (ht : passes a b k r n = true) :
    denominator 4200 + Table.pref s * 4200 ≤ Table.pref s * (k*total a b k r n) := by
  have h₁ : Table.pref a ≤ Table.pref s := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hs _)
  have h₂ : Table.pref s ≤ Table.pref 200 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hc _)
  rw [passes,decide_eq_true_eq] at ht
  change denominator 4200 + Table.pref 200 * 4200 ≤ Table.pref a * (k*total a b k r n) at ht
  exact (Nat.add_le_add_left (Nat.mul_le_mul_right _ h₂) _).trans
    (ht.trans (Nat.mul_le_mul_right _ h₁))

theorem restore {m : ℕ} (he : denominator 4200 + Table.pref s * 4200 ≤ Table.pref s * m)
    (h : p*Diagonal.rawSum s u + q*Diagonal.rawSum s v + t*m ≤
      t*(Diagonal.rawSum s w + 4200)) :
    p*intGrid s u + q*intGrid s v ≤ t*intGrid s w := by
  have hd := den_positive (show 0 < 4200 by decide)
  have hl (i : ℕ) : intGrid s i*denominator 4200 ≤ Table.pref s*Diagonal.rawSum s i :=
    Nat.div_mul_le_self _ _
  have hu : Table.pref s*Diagonal.rawSum s w ≤ (intGrid s w+1)*denominator 4200 :=
    ((Nat.div_lt_iff_lt_mul hd).mp (Nat.lt_succ_self _)).le
  apply Nat.le_of_mul_le_mul_right _ hd
  linarith only [Nat.mul_le_mul_left (Table.pref s) h,Nat.mul_le_mul_left p (hl u),
    Nat.mul_le_mul_left q (hl v),Nat.mul_le_mul_left t he,Nat.mul_le_mul_left t hu]

theorem adjacent (hs : 117 ≤ s) (hc : s ≤ 200) (hj : j+1 < 256) :
    (2*j+3)*intGrid s j + (2*j+1)*intGrid s (j+2) ≤
      (2*j+1+(2*j+3))*intGrid s (j+1) := by
  obtain ⟨a,b,k,n,hl,hr,hn,ht⟩ := ready hs hc (mode j)
  exact restore (price hl hc ht) (fall_row hl hr hs hc hn hj)

theorem symmetry (hs : 117 ≤ s) (hc : s ≤ 200) :
    65536*intGrid s 255 + 65536*intGrid s 255 ≤ 130561*intGrid s 256 := by
  obtain ⟨a,b,k,n,hl,hr,hn,ht⟩ := ready hs hc 3
  exact restore (price hl hc ht) (meet_row hl hr hs hc hn)

/-- Uniform concavity at all spacings admitted for green-to-green transitions.
    These are the actual generated integral grids, including the clipping pass. -/
theorem valid (hs : 117 ≤ s) (hc : s ≤ 200) :
    Slopes (ordinateRow (tableList s)) := by
  constructor
  · intro i hi
    have hn := (Nat.cast_le (α := ℝ)).mpr (adjacent hs hc hi)
    rw [gradient,gradient,div_le_div_iff₀ (sub_pos.mpr (axis_step _)) (sub_pos.mpr (axis_step _)),
      axis_inc,axis_inc]
    unfold ordinateRow
    rw [Clip.exact_row hs hc (show i+1+1 ≤ 256 by omega),Clip.exact_row hs hc hi.le,
      Clip.exact_row hs hc (show i ≤ 256 by omega)]
    push_cast at hn ⊢
    linarith only [hn]
  have hn := (Nat.cast_le (α := ℝ)).mpr (symmetry hs hc)
  rw [offset_next,gradient,axis_inc]
  unfold axis ordinateRow
  rw [Clip.exact_row hs hc (show 255+1 ≤ 256 by decide),Clip.exact_row hs hc (show 255 ≤ 256 by decide)]
  push_cast at hn ⊢
  linarith only [hn]

end Wits.Gaussian.V14.FitPath.Curve
end

/- V14ChainGallopPCredit -/
section

namespace Wits.Gaussian.V14.FitPath.Affine
open Local Local.Numbers Local.Route Local.Table Local.Chain Local.Location Local.Marked
set_option maxHeartbeats 4000000
set_option maxRecDepth 7000
set_option Elab.async false
namespace Polar
open Local.Chain.Envelope Pool
variable {s j i p n k m : ℕ}

variable {a b u v x y z w q r : ℕ} {L : ℤ}

theorem scale_pos (h : balance a b u v) : 0 < cover a b :=
  Nat.mul_pos (Nat.sub_pos_of_lt (Nat.pow_lt_pow_left h.1 (by decide))) (by decide)

theorem bridge (h : balance a b u v) (hi : max p q * a^2 ≤ 65536*min p q) :
    Pool.Shield.linePrice a b u v p q =
      (large a b u v*max p q + little u v*min p q)/cover a b := by
  rw [Pool.Shield.linePrice,large,little,cover]
  congr 1
  apply Int.ofNat_inj.mp
  rw [Nat.cast_add,Nat.cast_add,Nat.cast_mul,Nat.cast_mul,Nat.cast_mul,Nat.cast_mul,
      Nat.cast_sub (Nat.pow_le_pow_left h.1.le 2),Nat.cast_sub hi,Nat.cast_sub h.2.2.1,
      Nat.cast_sub h.2.2.2.2]
  push_cast
  rw [Nat.cast_sub h.2.2.1]
  ring

theorem compare_integers (hd : 0 < z) (hc : z*L ≤ (x:ℤ)) : L ≤ ((x/z:ℕ):ℤ) := by
  by_cases ht : 0 ≤ L
  · obtain ⟨n,rfl⟩ := Int.eq_ofNat_of_zero_le ht
    have hm : z*n ≤ x := by exact_mod_cast hc
    exact_mod_cast (Nat.le_div_iff_mul_le hd).mpr (by rw [mul_comm];exact hm)
  exact le_trans (le_of_not_ge ht) (Int.natCast_nonneg _)

theorem refund (hp : x/100000000 ≤ p) (hq : y/100000000 ≤ q)
    (ha : ((z * 100000000:ℕ):ℤ) * L + (100000000:ℤ)*(w+r) ≤
      ((w*x:ℕ):ℤ)+(r*y:ℕ)) :
    (z:ℤ)*L ≤ (↑(w*p+r*q):ℤ) := by
  have h1 := Nat.mul_le_mul_left w (show x ≤ 100000000*p+100000000 by omega)
  have h2 := Nat.mul_le_mul_left r (show y ≤ 100000000*q+100000000 by omega)
  have h3 := Nat.cast_le (α:=ℤ) |>.mpr h1
  have h4 := Nat.cast_le (α:=ℤ) |>.mpr h2
  push_cast at h3 h4 ha ⊢
  linarith only [h3,h4,ha]

theorem direct_price (hs : 117 ≤ s) (ht : s ≤ 200)
    (hu : u ≤ ordinateRow (tableList s) a) (hv : v ≤ ordinateRow (tableList s) b)
    (h : balance a b u v) (hi : max p q * a^2 ≤ 65536*min p q)
    (hj : 65536*min p q ≤ max p q * b^2)
    (hm : x/100000000 ≤ max p q) (hn : y/100000000 ≤ min p q)
    (hg : (scale a b:ℤ)*L + (100000000:ℤ)*(large a b u v + (little u v:ℤ)) ≤
      ((large a b u v*x:ℕ):ℤ)+(little u v*y:ℕ)) :
    L ≤ (charge (tableList s) p q:ℤ) := by
  have hx := Pool.Shield.line_bound (Curve.valid hs ht) h.1 h.2.1 h.2.2.1 hu hv hi hj
  rw [bridge h hi] at hx
  exact le_trans (compare_integers (scale_pos h) (refund hm hn hg)) (Int.ofNat_le.mpr hx)

end Polar
end Wits.Gaussian.V14.FitPath.Affine
end

/- V14ChainGallopPSettle -/
section

namespace Wits.Gaussian.V14.FitPath.Affine
open Local Local.Numbers Local.Route Local.Table Local.Chain Local.Location Local.Marked
set_option maxHeartbeats 4000000
set_option maxRecDepth 7000
set_option Elab.async false
namespace Polar
open Local.Chain.Envelope Pool
variable {s j i p n k m : ℕ}
set_option exponentiation.threshold 270000
variable {x y z h w A B D : ℕ}


variable {C a b : ℕ} {q : Bool}

noncomputable def wanted (u v : Vertex) : ℤ :=
  -(potential u + (baseline (betweenSet u v) 45000000:ℤ) + complement potential u v)

def Ticket (C a b : ℕ) (u v : Vertex) :=
  ∃ x y : ℕ, x/100000000 ≤ massKey u ∧ y/100000000 ≤ massKey v ∧
    (C:ℤ)*wanted u v + (100000000:ℤ)*(a+(b:ℤ)) ≤ ((a*x:ℕ):ℤ)+(b*y:ℕ)

theorem settle (ha : Size C a) (hb : Size C b)
    (i j : Fin 1201) (l r L R : Fin 51) (hs : s ≤ 199) (he : i.val+s=j.val)
    (hc : pricedCounts s C a b q 51 = true) (hf : legal (greenAt i l r) (greenAt j L R)) :
    ((6*bias*C + (a+b)*100000000:ℕ):ℤ) ≤
      ((Wide.read (forward C a r.val) i.val + Wide.read (due C b s L.val) j.val:ℕ):ℤ) +
      (C:ℤ)*baseline (betweenSet (greenAt i l r) (greenAt j L R)) 45000000 := by
  have hd : coord (greenAt j L R) - coord (greenAt i l r) = (s:ℤ) := by
    simp only [coord,greenAt]
    omega
  have h0 := (hf.2 (by omega)).2
  change FitsShort (coord (greenAt i l r)) (coord (greenAt j L R))
    ((r.val:ℤ)+38) ((L.val:ℤ)+38) at h0
  rw [FitsShort,hd] at h0
  obtain ⟨hm,hp⟩ := find_bill hc r.isLt
  obtain ⟨_,hcol,h0⟩ := h0
  split at h0
  · rw [abs_le] at h0
    have h1 := direct_test ha hb hs he (Nat.le_of_lt_succ j.isLt) r.isLt L.isLt hm
      (by omega) (by omega)
    exact le_add_of_le_of_nonneg (Int.ofNat_le.mpr h1) (by positivity)
  have h1 := split_test ha hb hs he (Nat.le_of_lt_succ j.isLt) r.isLt L.isLt hp
    (by omega) (by omega)
  have h2 := mul_le_mul_of_nonneg_left (bridge_tax i j l r L R q (by omega))
    (Int.natCast_nonneg C)
  have h3 := (Nat.cast_le (α:=ℤ)).mpr h1
  push_cast at h3 ⊢
  linarith only [h2,h3]

theorem ticket (ha : Size C a) (hb : Size C b)
    (i j : Fin 1201) (l r L R : Fin 51) (hs : s ≤ 199) (he : i.val+s=j.val)
    (hc : pricedCounts s C a b q 51 = true) (hf : legal (greenAt i l r) (greenAt j L R)) :
    Ticket C a b (greenAt i l r) (greenAt j L R) := by
  obtain ⟨t,ht⟩ := Gallop.exact_oriented i l r
  obtain ⟨y,hy,hr⟩ := hb.due_price i j l r L R hs he
  refine ⟨massNumerator i.val l.val r.val t.val,y,ht,hy,?_⟩
  have hh := ha.forward_price i l r t
  have hw := settle ha hb i j l r L R hs he hc hf
  unfold wanted
  push_cast at hw ⊢
  linarith only [hh,hr,hw]

end Polar
end Wits.Gaussian.V14.FitPath.Affine
end

/- V14ChainGallopPSegment -/
section

namespace Wits.Gaussian.V14.FitPath.Affine
open Local Local.Numbers Local.Route Local.Table Local.Chain Local.Location Local.Marked
set_option maxHeartbeats 4000000
set_option maxRecDepth 7000
set_option Elab.async false
namespace Polar
open Local.Chain.Envelope Pool
variable {s j i p n k m : ℕ}
set_option exponentiation.threshold 270000
variable {x y z h w A B D : ℕ}


variable {a b u v r : ℕ}

theorem small_rates (h : balance a b u v) :
    Size (scale a b) (large a b u v) ∧ Size (scale a b) (little u v) := by
  obtain ⟨_,hb,hu,hv,_⟩ := h
  have h1 := Nat.pow_le_pow_left hb 2
  have h2 := Nat.mul_le_mul (hu.trans hv) h1
  unfold scale cover large little
  constructor <;> constructor <;> omega

def Segment (s a b : ℕ) :=
  ∀ (i j : Fin 1201) (l r L R : Fin 51), i.val+s=j.val →
    legal (greenAt i l r) (greenAt j L R) →
    max (massKey (greenAt i l r)) (massKey (greenAt j L R)) * a^2 ≤
      65536*min (massKey (greenAt i l r)) (massKey (greenAt j L R)) →
    65536*min (massKey (greenAt i l r)) (massKey (greenAt j L R)) ≤
      max (massKey (greenAt i l r)) (massKey (greenAt j L R)) * b^2 →
    smallTest potential (greenAt i l r) (greenAt j L R)

theorem Segment.join (h : Segment s a r) (h' : Segment s r b) : Segment s a b := by
  intro i j l x L R he hf h1 h2
  rcases le_total (65536*min (massKey (greenAt i l x)) (massKey (greenAt j L R)))
    (max (massKey (greenAt i l x)) (massKey (greenAt j L R)) * r^2) with hp|hp
  · exact h i j l x L R he hf h1 hp
  exact h' i j l x L R he hf hp h2

theorem guarded (hs : 117 ≤ s) (ht : s ≤ 199)
    (hu : u ≤ ordinateRow (tableList s) a) (hv : v ≤ ordinateRow (tableList s) b)
    (h : balance a b u v) (h0 : covers s a b u v false = true)
    (h1 : covers s a b u v true = true) : Segment s a b := by
  intro i j l r L R he hf hi hj
  have hd : coord (greenAt j L R) - coord (greenAt i l r) = (s:ℤ) := by
    simp only [coord,greenAt]
    omega
  suffices hz : wanted (greenAt i l r) (greenAt j L R) ≤
      (charge (tableList s) (massKey (greenAt i l r)) (massKey (greenAt j L R)):ℤ) by
    change 0 ≤ potential (greenAt i l r) +
      (↑(baseline (betweenSet (greenAt i l r) (greenAt j L R)) 45000000 +
        pairFee (greenAt i l r) (greenAt j L R)):ℤ) +
      complement potential (greenAt i l r) (greenAt j L R)
    rw [pairFee,hd,Int.toNat_natCast,Nat.cast_add]
    unfold wanted at hz
    omega
  obtain ⟨ha,hb⟩ := small_rates h
  rcases le_total (massKey (greenAt j L R)) (massKey (greenAt i l r)) with hm|hm
  · change pricedCounts s (scale a b) (large a b u v) (little u v) false 51 = true at h0
    obtain ⟨x,y,hx,hy,hq⟩ := ticket ha hb i j l r L R ht he h0 hf
    exact direct_price (x:=x) (y:=y) hs (ht.trans (by decide)) hu hv h hi hj
      (by rw [max_eq_left hm]; exact hx) (by rw [min_eq_right hm]; exact hy) hq
  change pricedCounts s (scale a b) (little u v) (large a b u v) true 51 = true at h1
  obtain ⟨x,y,hx,hy,hq⟩ := ticket hb ha i j l r L R ht he h1 hf
  rw [add_comm (little u v:ℤ),add_comm (↑(little u v*x:ℕ):ℤ)] at hq
  exact direct_price (x:=y) (y:=x) hs (ht.trans (by decide)) hu hv h hi hj
    (by rw [max_eq_right hm]; exact hy) (by rw [min_eq_left hm]; exact hx) hq

theorem proof_of_segments (h : ∀ k : Fin 83, Segment (117+k.val) 0 256) : GG := by
  intro u v he ht hu hv
  have hs := Wedge.gap he hu hv
  obtain ⟨l,r,hu⟩ := hu
  obtain ⟨L,R,hv⟩ := hv
  obtain ⟨i,ui⟩ := u
  obtain ⟨j,vj⟩ := v
  change ui = _ at hu
  change vj = _ at hv
  subst ui vj
  change legal (greenAt i l r) (greenAt j L R) at he
  simp only [coord] at hs ht
  have hp := h ⟨j.val-i.val-117,by omega⟩
  refine hp i j l r L R (by dsimp only;omega) he (by simp) ?_
  rw [mul_comm _ (256^2)]
  exact Nat.mul_le_mul_left _ (min_le_max ..)

end Polar
end Wits.Gaussian.V14.FitPath.Affine
end

/- V14ChainGallopPTotals -/
section

namespace Wits.Gaussian.V14.FitPath.Affine
open Local Local.Numbers Local.Route Local.Table Local.Chain Local.Location Local.Marked
set_option maxHeartbeats 4000000
set_option maxRecDepth 7000
set_option Elab.async false
namespace Polar
open Local.Chain.Envelope Pool
variable {s j i p n k m : ℕ}

variable {w c x y q t z u : ℕ}

def manifest (s c m p q x : ℕ) := ∃ w k, post s c m p q w k x = true

theorem certify (h : post s c m p q w k x = true) : manifest s c m p q x := ⟨w,k,h⟩

theorem append (hw : w < 256^k) (v r : ℕ) :
    span (w+256^k*v) (k+r) = span w k + span v r ∧
    batch s c m p (w+256^k*v) (k+r) =
      batch s c m p w k + batch s c m (p+span w k) v r := by
  induction k generalizing w p with
  | zero =>
    have hz : w = 0 := by simpa using hw
    simp [hz,span,batch]
  | succ k ih =>
    rw [pow_succ'] at hw
    rw [pow_succ',mul_assoc,Nat.succ_add]
    simp only [span,batch]
    rw [Nat.add_mul_mod_self_left,Nat.add_mul_div_left _ _ (by decide)]
    have hn : w/256 < 256^k := (Nat.div_lt_iff_lt_mul (by decide)).mpr (by
      rw [mul_comm];exact hw)
    rw [(ih (p:=p+w%256) hn).1,(ih (p:=p+w%256) hn).2]
    simp only [add_assoc,and_self]

theorem join (ha : manifest s c m p q x) (hb : manifest s c m q t y) :
    manifest s c m p t (x+y) := by
  obtain ⟨w,k,hw⟩ := ha
  obtain ⟨v,r,hv⟩ := hb
  rw [post,decide_eq_true_eq] at hw hv
  refine ⟨w+256^k*v,k+r,?_⟩
  have hh := append (s:=s) (p:=p) (c:=c) (m:=m) hw.1 v r
  rw [post,decide_eq_true_eq,hh.1,hh.2,hw.2.2,←add_assoc,hw.2.1,hv.2.1,hv.2.2]
  refine ⟨?_,rfl,rfl⟩
  rw [pow_add]
  exact lt_of_lt_of_le (Nat.add_lt_add_right hw.1 _) (by
    rw [add_comm,←Nat.mul_succ]; exact Nat.mul_le_mul_left _ hv.1)

def priced (s j v : ℕ) := v ≤ ordinateRow (tableList s) j

theorem sampled (hs : 117 ≤ s) (ht : s ≤ 200) (h : manifest s c m 0 2100 x)
    (hi : i < m) (he : view c i = j) (hv : y ≤ bill s x i) : priced s j y := by
  obtain ⟨w,k,hw⟩ := h
  rw [post,decide_eq_true_eq] at hw
  rw [priced,←he]
  exact le_trans (Nat.cast_le.mpr hv) (audit hs ht (le_of_eq hw.2.1) hi hw.2.2)

end Polar
end Wits.Gaussian.V14.FitPath.Affine
end

/- V14ChainGallopPProof -/
section

namespace Wits.Gaussian.V14.FitPath.Affine
open Local Local.Numbers Local.Route Local.Table Local.Chain Local.Location Local.Marked
set_option maxHeartbeats 4000000
set_option maxRecDepth 7000
set_option Elab.async false
namespace Polar
open Local.Chain.Envelope Pool
variable {s j i p n k m : ℕ}
set_option exponentiation.threshold 270000
variable {x y z h w A B D : ℕ}


variable {a b u v : ℕ}

theorem start_price (s : ℕ) : priced s 0 0 := by
  unfold priced ordinateRow
  simp [Local.Route.entry]

theorem priced.smaller (h : priced s j u) (hv : v ≤ u) : priced s j v :=
  le_trans (Nat.cast_le.mpr hv) h

theorem secured (hs : 117 ≤ s) (ht : s ≤ 199)
    (hu : priced s a u) (hv : priced s b v)
    (h : balance a b u v) (h0 : covers s a b u v false = true)
    (h1 : covers s a b u v true = true) : Segment s a b :=
  guarded hs ht hu hv h h0 h1

end Polar
end Wits.Gaussian.V14.FitPath.Affine
end

/- V14ChainPolarBundle117 -/
section

namespace Wits.Gaussian.V14.FitPath.Affine.Polar
set_option maxHeartbeats 24000000
set_option maxRecDepth 4000
set_option Elab.async false

theorem sealed117_0 : manifest 117 0xff7f3f1f 4 0 2100 0xfb205096be8cf87bd9b2e000000000000000000000000000006c71678c3e6c77a22f7be00000000000000000000000000000268c545cc452a0ba59c4d000000000000000000000000000000cd22d8236d5eb69c529a :=
  (certify payment0)

theorem point117_32 : priced 117 32 936459 :=
  sampled (by decide) (by decide) sealed117_0 (i:=0) (by decide) (by decide +kernel) (by decide +kernel)

theorem point117_64 : priced 117 64 2835839 :=
  sampled (by decide) (by decide) sealed117_0 (i:=1) (by decide) (by decide +kernel) (by decide +kernel)

theorem point117_128 : priced 117 128 7977732 :=
  sampled (by decide) (by decide) sealed117_0 (i:=2) (by decide) (by decide +kernel) (by decide +kernel)

theorem point117_256 : priced 117 256 18365672 :=
  sampled (by decide) (by decide) sealed117_0 (i:=3) (by decide) (by decide +kernel) (by decide +kernel)


end Wits.Gaussian.V14.FitPath.Affine.Polar
end

/- V14ChainPolarPath117 -/
section

namespace Wits.Gaussian.V14.FitPath.Affine.Polar
set_option maxHeartbeats 24000000
set_option maxRecDepth 4000
set_option Elab.async false

theorem guarantee117x0 : Segment 117 0 32 :=
  secured (by decide) (by decide) (start_price 117) point117_32 (by decide)
    sample117 (Pocket.settled band117x0x1)

theorem guarantee117x32 : Segment 117 32 64 :=
  secured (by decide) (by decide) point117_32 (point117_64.smaller (by decide)) (by decide)
    (Pocket.settled band117x32x0) (Pocket.settled band117x32x1)

theorem guarantee117x64 : Segment 117 64 128 :=
  secured (by decide) (by decide) point117_64 point117_128 (by decide)
    (Pocket.settled band117x64x0) (Pocket.settled band117x64x1)

theorem guarantee117x128 : Segment 117 128 256 :=
  secured (by decide) (by decide) (point117_128.smaller (by decide)) point117_256 (by decide)
    (Pocket.settled band117x128x0) (Pocket.settled band117x128x1)

theorem sweep117 : Segment 117 0 256 :=
  (Segment.join (Segment.join guarantee117x0 guarantee117x32) (Segment.join guarantee117x64 guarantee117x128))

end Wits.Gaussian.V14.FitPath.Affine.Polar
end

/- V14ChainPolarBundle118 -/
section

namespace Wits.Gaussian.V14.FitPath.Affine.Polar
set_option maxHeartbeats 24000000
set_option maxRecDepth 4000
set_option Elab.async false

theorem sealed118_0 : manifest 118 0xff7f3f1f 4 0 2100 0xf31619ac5c1b5ea78ff38000000000000000000000000000006895bc8e6623f167462390000000000000000000000000000024f99ab7b0260c4666de6000000000000000000000000000000c43a420b293dbd37e734 :=
  (certify payment69)

theorem point118_32 : priced 118 32 925564 :=
  sampled (by decide) (by decide) sealed118_0 (i:=0) (by decide) (by decide +kernel) (by decide +kernel)

theorem point118_64 : priced 118 64 2790453 :=
  sampled (by decide) (by decide) sealed118_0 (i:=1) (by decide) (by decide +kernel) (by decide +kernel)

theorem point118_128 : priced 118 128 7892879 :=
  sampled (by decide) (by decide) sealed118_0 (i:=2) (by decide) (by decide +kernel) (by decide +kernel)

theorem point118_256 : priced 118 256 18345391 :=
  sampled (by decide) (by decide) sealed118_0 (i:=3) (by decide) (by decide +kernel) (by decide +kernel)


end Wits.Gaussian.V14.FitPath.Affine.Polar
end

/- V14ChainPolarPath118 -/
section

namespace Wits.Gaussian.V14.FitPath.Affine.Polar
set_option maxHeartbeats 24000000
set_option maxRecDepth 4000
set_option Elab.async false

theorem guarantee118x0 : Segment 118 0 32 :=
  secured (by decide) (by decide) (start_price 118) point118_32 (by decide)
    (Pocket.settled band118x0x0) (Pocket.settled band118x0x1)

theorem guarantee118x32 : Segment 118 32 64 :=
  secured (by decide) (by decide) point118_32 point118_64 (by decide)
    (Pocket.settled band118x32x0) (Pocket.settled band118x32x1)

theorem guarantee118x64 : Segment 118 64 128 :=
  secured (by decide) (by decide) point118_64 point118_128 (by decide)
    (Pocket.settled band118x64x0) (Pocket.settled band118x64x1)

theorem guarantee118x128 : Segment 118 128 256 :=
  secured (by decide) (by decide) point118_128 point118_256 (by decide)
    (Pocket.settled band118x128x0) (Pocket.settled band118x128x1)

theorem sweep118 : Segment 118 0 256 :=
  (Segment.join (Segment.join guarantee118x0 guarantee118x32) (Segment.join guarantee118x64 guarantee118x128))

end Wits.Gaussian.V14.FitPath.Affine.Polar
end

/- V14ChainPolarBundle119 -/
section

namespace Wits.Gaussian.V14.FitPath.Affine.Polar
set_option maxHeartbeats 24000000
set_option maxRecDepth 4000
set_option Elab.async false

theorem sealed119_0 : manifest 119 0xff7f3f1f 4 0 2100 0xec58b11765008a45669f400000000000000000000000000000656839397a6f3b0af59480000000000000000000000000000023b23dae4aa7dec868916000000000000000000000000000000bcf62f6e87617e9445a1 :=
  (certify payment70)

theorem point119_32 : priced 119 32 914144 :=
  sampled (by decide) (by decide) sealed119_0 (i:=0) (by decide) (by decide +kernel) (by decide +kernel)

theorem point119_64 : priced 119 64 2763019 :=
  sampled (by decide) (by decide) sealed119_0 (i:=1) (by decide) (by decide +kernel) (by decide +kernel)

theorem point119_128 : priced 119 128 7849279 :=
  sampled (by decide) (by decide) sealed119_0 (i:=2) (by decide) (by decide +kernel) (by decide +kernel)

theorem point119_256 : priced 119 256 18294072 :=
  sampled (by decide) (by decide) sealed119_0 (i:=3) (by decide) (by decide +kernel) (by decide +kernel)


end Wits.Gaussian.V14.FitPath.Affine.Polar
end

/- V14ChainPolarPath119 -/
section

namespace Wits.Gaussian.V14.FitPath.Affine.Polar
set_option maxHeartbeats 24000000
set_option maxRecDepth 4000
set_option Elab.async false

theorem guarantee119x0 : Segment 119 0 32 :=
  secured (by decide) (by decide) (start_price 119) point119_32 (by decide)
    (Pocket.settled band119x0x0) (Pocket.settled band119x0x1)

theorem guarantee119x32 : Segment 119 32 64 :=
  secured (by decide) (by decide) point119_32 point119_64 (by decide)
    (Pocket.settled band119x32x0) (Pocket.settled band119x32x1)

theorem guarantee119x64 : Segment 119 64 128 :=
  secured (by decide) (by decide) point119_64 point119_128 (by decide)
    (Pocket.settled band119x64x0) (Pocket.settled band119x64x1)

theorem guarantee119x128 : Segment 119 128 256 :=
  secured (by decide) (by decide) point119_128 point119_256 (by decide)
    (Pocket.settled band119x128x0) (Pocket.settled band119x128x1)

theorem sweep119 : Segment 119 0 256 :=
  (Segment.join (Segment.join guarantee119x0 guarantee119x32) (Segment.join guarantee119x64 guarantee119x128))

end Wits.Gaussian.V14.FitPath.Affine.Polar
end

/- V14ChainPolarBundle120 -/
section

namespace Wits.Gaussian.V14.FitPath.Affine.Polar
set_option maxHeartbeats 24000000
set_option maxRecDepth 4000
set_option Elab.async false

theorem sealed120_0 : manifest 120 0xff7f3f1f 4 0 2100 0xe6d929d51d388c48af2740000000000000000000000000000062f7cd7dc07ca1201cc5e0000000000000000000000000000022c14464ed796b20fd9e9000000000000000000000000000000b78fad3143b2605043e1 :=
  (certify payment71)

theorem point120_32 : priced 120 32 903100 :=
  sampled (by decide) (by decide) sealed120_0 (i:=0) (by decide) (by decide +kernel) (by decide +kernel)

theorem point120_64 : priced 120 64 2758549 :=
  sampled (by decide) (by decide) sealed120_0 (i:=1) (by decide) (by decide +kernel) (by decide +kernel)

theorem point120_128 : priced 120 128 7855229 :=
  sampled (by decide) (by decide) sealed120_0 (i:=2) (by decide) (by decide +kernel) (by decide +kernel)

theorem point120_256 : priced 120 256 18200675 :=
  sampled (by decide) (by decide) sealed120_0 (i:=3) (by decide) (by decide +kernel) (by decide +kernel)


end Wits.Gaussian.V14.FitPath.Affine.Polar
end

/- V14ChainPolarPath120 -/
section

namespace Wits.Gaussian.V14.FitPath.Affine.Polar
set_option maxHeartbeats 24000000
set_option maxRecDepth 4000
set_option Elab.async false

theorem guarantee120x0 : Segment 120 0 32 :=
  secured (by decide) (by decide) (start_price 120) point120_32 (by decide)
    (Pocket.settled band120x0x0) (Pocket.settled band120x0x1)

theorem guarantee120x32 : Segment 120 32 64 :=
  secured (by decide) (by decide) point120_32 (point120_64.smaller (by decide)) (by decide)
    (Pocket.settled band120x32x0) (Pocket.settled band120x32x1)

theorem guarantee120x64 : Segment 120 64 128 :=
  secured (by decide) (by decide) point120_64 point120_128 (by decide)
    (Pocket.settled band120x64x0) (Pocket.settled band120x64x1)

theorem guarantee120x128 : Segment 120 128 256 :=
  secured (by decide) (by decide) (point120_128.smaller (by decide)) point120_256 (by decide)
    (Pocket.settled band120x128x0) (Pocket.settled band120x128x1)

theorem sweep120 : Segment 120 0 256 :=
  (Segment.join (Segment.join guarantee120x0 guarantee120x32) (Segment.join guarantee120x64 guarantee120x128))

end Wits.Gaussian.V14.FitPath.Affine.Polar
end
