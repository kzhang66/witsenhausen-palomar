/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.V14CP98Proof005_T

@[expose] public section

/- V14FitPathHarmonic -/
section

namespace Wits.Gaussian.V14.FitPath.Diagonal
open Local Local.Numbers Local.Table
set_option maxHeartbeats 2600000
set_option Elab.async false

variable {a b p q w d u v z s i : ℕ}

/-- The two denominators in a reversed pair have a fixed sum. Each cell
    is floored, so the sum of its two integer outputs loses at most two. -/
theorem harmonize (hp : 0 < p) (hq : 0 < q)
    (ht : p+q=(65536+w)*(a+b)) (hd : d*(a+b) ≤ z)
    (hu : z*w ≤ (u+1)*p) (hv : z*w ≤ (v+1)*q) :
    4*w*d ≤ (65536+w)*(u+v+2) := by
  have hs : 4*(p*q) ≤ (p+q)^2 := by
    rw [← Nat.cast_le (α := ℝ)]
    push_cast
    nlinarith [sq_nonneg ((p:ℝ)-q)]
  apply Nat.le_of_mul_le_mul_right _ (Nat.mul_pos hp hq)
  calc
    _ = w*d*(4*(p*q)) := by ring
    _ ≤ w*d*(p+q)^2 := Nat.mul_le_mul_left _ hs
    _ = (65536+w)*(d*(a+b)*w*(p+q)) := by rw [pow_two]; nth_rw 1 [ht]; ring
    _ ≤ (65536+w)*(z*w*(p+q)) := Nat.mul_le_mul_left _
      (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hd))
    _ = (65536+w)*(z*w*q + z*w*p) := by ring
    _ ≤ (65536+w)*((u+1)*p*q + (v+1)*q*p) :=
      Nat.mul_le_mul_left _ (Nat.add_le_add (Nat.mul_le_mul_right _ hu) (Nat.mul_le_mul_right _ hv))
    _ = _ := by ring

theorem reverse_factor (s : ℕ) (hi : i < 4200) :
    intFactor s 4200 (4200-1-i) = intFactor s 4200 i := by
  have hh : top 4200 (4200-1-i) = top 4200 i := by unfold top; omega
  unfold intFactor numerator numRight
  rw [hh]

def raw (s j i : ℕ) := cellPay false s 256 j 4200 i (intFactor s 4200 i)

theorem cell (ha : 0 < a) (hb : 0 < b) (f j : ℕ) :
    4*j^2*Table.cell a b 256 256 f ≤ (65536+j^2)*
      (Table.cell a b 256 j f + Table.cell b a 256 j f + 2) := by
  let p := a*(j*j)+256*256*b
  let q := b*(j*j)+256*256*a
  have hp : 0 < p := by unfold p; positivity
  have hq : 0 < q := by unfold q; positivity
  apply harmonize (a:=a) (b:=b) (z:=unit*f) hp hq (by unfold p q;ring)
  · apply Nat.le_of_mul_le_mul_right _ (by decide : 0 < 256*256)
    rw [mul_assoc,show (a+b)*(256*256)=a*(256*256)+256*256*b by ring]
    exact Nat.div_mul_le_self _ _
  · rw [pow_two]; exact (Nat.div_lt_iff_lt_mul hp).mp (Nat.lt_succ_self _) |>.le
  · rw [pow_two]; exact (Nat.div_lt_iff_lt_mul hq).mp (Nat.lt_succ_self _) |>.le

theorem reversed_pair (hs : s ≤ 200) (hi : i < 4200) (j : ℕ) :
    4*j^2*raw s 256 i ≤ (65536+j^2)*(raw s j i + raw s j (4200-1-i)+2) := by
  simp only [raw,cellPay,denB,Bool.false_eq_true,if_false,reverse_factor s hi,
    show 4200-1-(4200-1-i)=i by omega]
  exact cell (Location.charge_positive hs hi) (Location.charge_positive hs (by omega)) _ _

end Wits.Gaussian.V14.FitPath.Diagonal
end

/- V14FitPathHarmonicSum -/
section

namespace Wits.Gaussian.V14.FitPath.Diagonal
open Local Local.Numbers Local.Table
set_option maxHeartbeats 2600000
set_option Elab.async false
variable {s j w a : ℕ}

def rawSum (s j : ℕ) := ∑ i ∈ Finset.range 4200, raw s j i

theorem reverse_sum (s j : ℕ) :
    (∑ i ∈ Finset.range 4200, raw s j (4200-1-i)) = rawSum s j := by
  unfold rawSum
  refine Finset.sum_bij (fun i _ => 4200-1-i) ?_ ?_ ?_ (by intros;rfl)
  · intro i hi; rw [Finset.mem_range] at hi ⊢; (try dsimp only); omega
  · intro i hi k hk; rw [Finset.mem_range] at hi hk; (try dsimp only); omega
  · intro i hi; rw [Finset.mem_range] at hi
    refine ⟨4200-1-i, Finset.mem_range.mpr (by omega),?_⟩
    (try dsimp only); omega

theorem summed (hs : s ≤ 200) (j : ℕ) :
    2*j^2*rawSum s 256 ≤ (65536+j^2)*(rawSum s j + 4200) := by
  have hh := Finset.sum_le_sum (s:=Finset.range 4200)
    (fun i hi => reversed_pair hs (Finset.mem_range.mp hi) j)
  simp only [←Finset.mul_sum,Finset.sum_add_distrib,Finset.sum_const,Finset.card_range,
    smul_eq_mul,reverse_sum] at hh
  unfold rawSum at *
  linarith only [hh]

def barrier (w : ℕ) := min (2*w) (w+9216)

theorem chord (hw : w ≤ 65536) :
    (65536+w) * barrier w ≤ 2*w*74752 := by
  unfold barrier
  rcases le_total w 9216 with hh|hh
  · rw [min_eq_left (by omega)]
    nlinarith only [Nat.mul_le_mul_left w hh]
  rw [min_eq_right (by omega)]
  rw [← Nat.cast_le (α := ℝ)]
  push_cast
  have h₁ : (9216:ℝ) ≤ w := by exact_mod_cast hh
  have h₂ : (w:ℝ) ≤ 65536 := by exact_mod_cast hw
  nlinarith only [mul_nonneg (sub_nonneg.mpr h₁) (sub_nonneg.mpr h₂)]

theorem tiny (hs : s ≤ 200) (hw : 1 ≤ w) (hW : w ≤ 65536) :
    (65536+w)*4200*pref s ≤ 2*w*denominator 4200 := by
  have hv : 65536+w ≤ 131072 := by omega
  have hp : pref s ≤ pref 200 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hs _)
  exact (Nat.mul_le_mul (Nat.mul_le_mul_right _ hv) hp).trans
    ((by decide : 131072*4200*pref 200 ≤ 2*1*denominator 4200).trans
      (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hw)))

theorem grid_transfer (hs : s ≤ 200) (h : 74752*a+1 ≤ intGrid s 256) (hj : j ≤ 256) :
    barrier (j^2)*a ≤ intGrid s j := by
  rcases Nat.eq_zero_or_pos j with hj'|hj'
  · subst j;simp [barrier]
  have hz := den_positive (by decide : 0 < 4200)
  have hw : j^2 ≤ 65536 := (Nat.pow_le_pow_left hj 2)
  change 74752*a+1 ≤ pref s * rawSum s 256 / denominator 4200 at h
  change _ ≤ pref s * rawSum s j / denominator 4200
  rw [Nat.le_div_iff_mul_le hz] at h ⊢
  have ea := Nat.mul_le_mul_right (a*denominator 4200) (chord hw)
  have eb := Nat.mul_le_mul_left (2*j^2) h
  have ec := Nat.mul_le_mul_left (pref s) (summed hs j)
  have ed := tiny hs (pow_pos hj' 2) hw
  apply Nat.le_of_mul_le_mul_left _ (by omega : 0 < 65536+j^2)
  linarith only [ea,eb,ec,ed]

end Wits.Gaussian.V14.FitPath.Diagonal
end

/- V14FitPathHarmonicClip -/
section

namespace Wits.Gaussian.V14.FitPath.Diagonal
open Local Local.Numbers Local.Table Local.Route
set_option maxHeartbeats 2600000
set_option Elab.async false
variable {s i j w z a : ℕ}

theorem falling (h : w ≤ z) : barrier z * w ≤ barrier w * z := by
  rw [barrier,barrier,min_mul_of_nonneg _ _ (Nat.zero_le _),
    min_mul_of_nonneg _ _ (Nat.zero_le _)]
  exact min_le_min (le_of_eq (by ring)) (by nlinarith)

theorem preserved (hs : s ≤ 200) (h : 74752*a+1 ≤ intGrid s 256) (hj : j ≤ 256) :
    barrier (j^2)*a ≤ prepared s j := by
  rw [prepared]
  induction j with
  | zero => simp [barrier]
  | succ j ih =>
    rw [clipped]
    have hh := grid_transfer hs h hj
    split
    · exact hh
    next hn =>
      refine le_min hh ((Nat.le_div_iff_mul_le (pow_pos (Nat.pos_of_ne_zero hn) _)).mpr ?_)
      have hp := falling (Nat.pow_le_pow_left (Nat.le_succ j) 2)
      calc
        _ = (barrier ((j+1)^2)*j^2)*a := by ring
        _ ≤ (barrier (j^2)*(j+1)^2)*a := Nat.mul_le_mul_right _ hp
        _ = (barrier (j^2)*a)*(j+1)^2 := by ring
        _ ≤ _ := Nat.mul_le_mul_right _ (ih (by omega))

theorem lifted (hs : s ≤ 200) (h : 74752*a+1 ≤ intGrid s 256)
    (hl : 96 ≤ j) (hu : j ≤ 256) :
    (axis j+9216)*a ≤ ordinateRow (tableList s) j := by
  have hh := preserved hs h hu
  have hx : 9216 ≤ j^2 := Nat.pow_le_pow_left hl 2
  rw [barrier,min_eq_right (by omega)] at hh
  rw [axis,ordinateRow,from_prepared s hu]
  exact_mod_cast hh

theorem blend {m n : ℝ} (hs : s ≤ 200) (h : 74752*a+1 ≤ intGrid s 256)
    (hF : Fits i m n) (hR : 9216*m < n) :
    (n + 9216*m)*a ≤ fee (ordinateRow (tableList s)) i m n := by
  obtain ⟨hi,hm,_,h1,h2⟩ := hF
  have hl : 96 ≤ i := by
    by_contra! hn
    have hc : axis (i+1) ≤ 9216 := by
      rw [axis]
      exact_mod_cast (show (i+1)^2 ≤ 9216 from Nat.pow_le_pow_left hn 2)
    linarith only [hR,h2,mul_le_mul_of_nonneg_left hc hm]
  rw [fee]
  rcases le_total (a:ℝ) (gradient (ordinateRow (tableList s)) i) with hg|hg
  · have hv := mul_le_mul_of_nonneg_left (lifted hs h hl hi.le) hm
    rw [offset]
    linarith only [hv,mul_nonneg (sub_nonneg.mpr h1) (sub_nonneg.mpr hg)]
  have hv := mul_le_mul_of_nonneg_left (lifted hs h (by omega) hi) hm
  rw [offset_next]
  linarith only [hv,mul_nonneg (sub_nonneg.mpr h2) (sub_nonneg.mpr hg)]

end Wits.Gaussian.V14.FitPath.Diagonal
end

/- V14FitPathHarmonicCharge -/
section

namespace Wits.Gaussian.V14.FitPath.Diagonal
open Local Local.Numbers Local.Table Local.Route
set_option maxHeartbeats 2500000
set_option Elab.async false
variable {s a m n p q : ℕ}

theorem bill (hs : s ≤ 200) (h : 74752*a+1 ≤ intGrid s 256)
    (hm : 9216*max m n < 65536*min m n) :
    (65536*min m n+9216*max m n)*a / 10^8 ≤ charge (tableList s) m n := by
  have hp : min m n ≤ max m n := min_le_max
  have hf := band_fits hp
  have hv := blend hs h hf (by exact_mod_cast hm)
  have hv' : ((min m n:ℕ):ℝ) ≤ max m n := by exact_mod_cast hp
  rw [← Nat.cast_le (α := ℤ),charge,bill_formula _ hp,Price,
    max_eq_left hv',min_eq_right hv',Int.le_floor]
  have hi := Nat.div_mul_le_self ((65536*min m n+9216*max m n)*a) (10^8)
  rw [le_div_iff₀ (by norm_num : (0:ℝ) < 10^8)]
  exact le_trans (by exact_mod_cast hi) hv

def cash (a m n : ℕ) :=
  ((m+n)*(9216*a-1450000) + min m n*(56320*a))/100000000

theorem cash_mono (a : ℕ) (hp : m ≤ p) (hq : n ≤ q) : cash a m n ≤ cash a p q :=
  Nat.div_le_div_right (Nat.add_le_add (Nat.mul_le_mul_right _ (Nat.add_le_add hp hq))
    (Nat.mul_le_mul_right _ (min_le_min hp hq)))

theorem net (hs : s ≤ 200) (h : 74752*a+1 ≤ intGrid s 256)
    (hm : 9216*max p q < 65536*min p q) (ha : 1450000 ≤ 9216*a)
    (hp : m ≤ p) (hq : n ≤ q) :
    cash a m n + (p*1450000/10^8) + (q*1450000/10^8) ≤ charge (tableList s) p q := by
  refine le_trans (Nat.add_le_add_right (Nat.add_le_add_right (cash_mono a hp hq) _) _)
    (le_trans ?_ (bill hs h hm))
  rw [Nat.le_div_iff_mul_le (by decide : 0 < 10^8),cash]
  have hv := Nat.div_mul_le_self ((p+q)*(9216*a-1450000) + min p q*(56320*a)) 100000000
  have hu := Nat.div_mul_le_self (p*1450000) (10^8)
  have hw := Nat.div_mul_le_self (q*1450000) (10^8)
  have ht := congrArg (fun y => (p+q)*y) (Nat.sub_add_cancel ha)
  (try dsimp only at ht)
  have he : min p q + max p q = p+q := min_add_max _ _
  have hd := congrArg (fun y => y*(9216*a)) he
  try dsimp only at hd
  linarith only [hv,hu,hw,ht,hd]

end Wits.Gaussian.V14.FitPath.Diagonal
end

/- V14FitPathDiagonalCost -/
section

namespace Wits.Gaussian.V14.FitPath.Diagonal
open Local Local.Route Local.Table Local.Chain Local.Chain.Envelope Local.Location Local.Marked
set_option maxHeartbeats 3600000
set_option maxRecDepth 2900
set_option Elab.async false

def radius (s : ℕ) := (s-31)/2
def light (s i : ℕ) := Red.cells (i+radius s-99) - Red.cells (i-138)
def safe (s i : ℕ) :=
  500 ≤ i ∧ i ≤ 600 ∧ i + radius s ≤ 632 ∧ 15000000000 ≤ light s i

def paid (s i k : ℕ) :=
  safe s i ∧ safe s k ∧
  cap (i+1) + cap (k+1) + 16713461007 + 200 ≤
    34997819917 + cash (Bare.coupon s) (light s i) (light s k)

def test (s t : ℕ) : Bool :=
  let i := 600-(s+1)/2-t
  let k := 1200-i-s
  decide (500 ≤ i ∧ i ≤ 600 ∧ i + radius s ≤ 632 ∧ 15000000000 ≤ light s i ∧
    500 ≤ k ∧ k ≤ 600 ∧ k + radius s ≤ 632 ∧ 15000000000 ≤ light s k ∧
    cap (i+1) + cap (k+1) + 16713461007 + 200 ≤
      34997819917 + cash (Bare.coupon s) (light s i) (light s k))

theorem checked : ∀ j : Fin 20, Bare.width (119+j.val) ≤ 35 ∧
    1450000 ≤ 9216*Bare.coupon (119+j.val) ∧ ∀ t : Fin 35, t.val < Bare.width (119+j.val) →
    test (119+j.val) t.val = true := by decide +kernel

theorem total : (∑ j : Fin 20, Bare.width (119+j.val)) = 513 := by
  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero,Finset.sum_empty]
  decide +kernel

theorem funded {s t : ℕ} (hs : 119 ≤ s) (hS : s ≤ 138) (ht : t < Bare.width s) :
    1450000 ≤ 9216*Bare.coupon s ∧
      paid s (600-(s+1)/2-t) (1200-(600-(s+1)/2-t)-s) := by
  have hh := checked ⟨s-119,by omega⟩
  try dsimp only at hh
  rw [show 119+(s-119)=s by omega] at hh
  have hn := hh.2.2 ⟨t,by omega⟩ ht
  simp only [test,decide_eq_true_eq] at hn
  unfold paid safe
  tauto

end Wits.Gaussian.V14.FitPath.Diagonal
end

/- V14FitPathDiagonalMass -/
section

namespace Wits.Gaussian.V14.FitPath.Diagonal
open Local Local.Route Local.Table Local.Chain Local.Chain.Envelope Local.Location Local.Marked
set_option maxHeartbeats 2200000
set_option Elab.async false
variable {s i j : ℕ} {u v : Vertex} {l r : Fin 51}

theorem run_split (f : ℕ → ℕ) (k n : ℕ) :
    run f (k+n) = run f k + run (fun j => f (k+j)) n := by
  induction n with
  | zero => simp [run]
  | succ n ih => rw [←Nat.add_assoc,run,ih,run,add_assoc]

theorem base_mass (h : safe s i) : light s i = nAt i 38 (radius s) := by
  rcases h with ⟨hi,_,hr,_⟩
  rw [light,Red.cells_eq (by omega),Red.cells_eq (by omega),shell,shell,
    show i+radius s-99+99+1-100 = (i-138)+(38+radius s+1) by omega,
    show i-138+99+1-100 = i-138 by omega,run_split,Nat.add_sub_cancel_left]
  rw [nAt,block]
  congr 1
  funext k
  rw [one_mul,show 100+(i-138+k) = i+k-38 by omega]

end Wits.Gaussian.V14.FitPath.Diagonal
end

/- V14FitPathHarmonicCell -/
section

namespace Wits.Gaussian.V14.FitPath.Diagonal
open Local Local.Numbers Local.Table
set_option maxHeartbeats 2300000
set_option Elab.async false
variable {a s i t : ℕ}

theorem equal_horner (a b k : ℕ) : Bare.horner a b k = horner a b k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Bare.horner,horner,ih];rfl

theorem equal_power (x k : ℕ) : Bare.power x k = power x k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Bare.power,power,ih];rfl

theorem equal_node (s i : ℕ) : Bare.node s i = node s 4200 i := by
  rw [Bare.node,equal_power,equal_horner];rfl

theorem minimum_factor (hs : 88 ≤ s) (hS : s ≤ 200) (hi : i < 4200) :
    unit*98/100 ≤ intFactor s 4200 i := by
  have hp := (cutoff_cap hs hS hi).2
  have hd := denom_nonzero (show 1 < s by omega) (show 0 < 4200 by decide)
  rw [cutoff_cast (by omega) hi,div_le_iff₀
    (by exact_mod_cast hd : (0:ℝ)<divisor s 4200)] at hp
  have hn : numerator s 4200 i ≤ 10*divisor s 4200 := by exact_mod_cast hp
  have hq := Nat.pow_le_pow_left hn 2
  rw [mul_pow] at hq
  rw [intFactor,Nat.le_div_iff_mul_le (show 0 < fullDen s 4200 from
    Nat.mul_pos (by decide) (pow_pos hd _))]
  unfold fullDen unit
  omega

theorem envelope (hl : a ≤ i) (hr : i < a+7) :
    Table.charged s 4200 i ≤ Bare.upper s a := by
  have he : hundred s 4200 a ≤ hundred s 4200 i := by
    have hh := Nat.mul_le_mul_left (4*(s-1)) hl
    unfold hundred
    split_ifs <;> omega
  rw [Table.charged,Bare.upper,equal_node]
  apply (Location.up_anti _ (hundred_pos _ _ _) he).trans
  apply Ramp.increasing _
  apply Nat.mul_le_mul_right
  rw [valueAt,two_mul]
  exact Nat.add_le_add (Ramp.emono _ (Ramp.four le_rfl hr.le))
    (Ramp.emono _ (Ramp.four le_rfl hr))

theorem lower_cell (hs : 88 ≤ s) (hS : s ≤ 200)
    (hl : 7*t ≤ i) (hr : i < 7*t+7) (hi : i < 4200) :
    Bare.reduced s t ≤ raw s 256 i := by
  have hp := Location.charge_positive hS hi
  have ha := envelope (s:=s) hl hr
  have hb := envelope (s:=s) (a:=4200-7*t-7) (i:=4200-1-i) (by omega) (by omega)
  have ht : 0 < Table.charged s 4200 i + Table.charged s 4200 (4200-1-i) := by omega
  rw [Bare.reduced,raw,cellPay,Table.cell]
  simp only [denB,Bool.false_eq_true,if_false]
  rw [show Table.charged s 4200 i*(256*256)+256*256*Table.charged s 4200 (4200-1-i) =
    (Table.charged s 4200 i+Table.charged s 4200 (4200-1-i))*(256*256) by ring,
    Nat.mul_div_mul_right _ _ (by decide : 0 < 256*256)]
  exact Ramp.quot (Nat.mul_le_mul_left _ (minimum_factor hs hS hi)) ht (Nat.add_le_add ha hb)

end Wits.Gaussian.V14.FitPath.Diagonal
end

/- V14FitPathWedgeCell -/
section

namespace Wits.Gaussian.V14.FitPath.Wedge
open Local Local.Numbers Local.Table
set_option maxHeartbeats 2500000
set_option Elab.async false
variable {a s i t : ℕ}

theorem envelope (hl : a ≤ i) (hr : i < a+42) :
    Table.charged s 4200 i ≤ upper s a := by
  have he : hundred s 4200 a ≤ hundred s 4200 i := by
    have hh := Nat.mul_le_mul_left (4*(s-1)) hl
    unfold hundred
    split_ifs <;> omega
  rw [Table.charged,upper,Diagonal.equal_node]
  apply (Location.up_anti _ (hundred_pos _ _ _) he).trans
  apply Ramp.increasing _
  apply Nat.mul_le_mul_right
  rw [valueAt,two_mul]
  exact Nat.add_le_add (Ramp.emono _ (Ramp.four le_rfl hr.le))
    (Ramp.emono _ (Ramp.four le_rfl hr))

theorem cut (x y f : ℕ) : Table.cell x y 256 64 f = unit*f/(x+16*y) := by
  rw [Table.cell,show x*(64*64)+256*256*y=(x+16*y)*(64*64) by ring,
    Nat.mul_div_mul_right _ _ (by decide : 0 < 64*64)]

theorem lower (hs : 88 ≤ s) (hS : s ≤ 200)
    (hl : 42*t ≤ i) (hr : i < 42*t+42) (hi : i < 4200) :
    reduced s t ≤ Diagonal.raw s 64 i := by
  have hp := Location.charge_positive hS hi
  have ha := envelope (s:=s) hl hr
  have hb := envelope (s:=s) (a:=4200-42*t-42) (i:=4200-1-i) (by omega) (by omega)
  have ht : 0 < Table.charged s 4200 i + 16*Table.charged s 4200 (4200-1-i) := by omega
  rw [reduced,Diagonal.raw,cellPay,cut]
  simp only [denB,Bool.false_eq_true,if_false]
  exact Ramp.quot (Nat.mul_le_mul_left _ (Diagonal.minimum_factor hs hS hi)) ht
    (Nat.add_le_add ha (Nat.mul_le_mul_left _ hb))

theorem group (f g : ℕ → ℕ) (h : ∀ t < 100, ∀ i < 42, f t ≤ g (42*t+i))
    {n : ℕ} (hn : n ≤ 100) : 42 * run f n ≤ run g (42*n) := by
  induction n with
  | zero => simp [run]
  | succ n ih =>
    specialize ih (by omega)
    have hb := Finset.sum_le_sum (s:=Finset.range 42)
      (fun i hi => h n (by omega) i (Finset.mem_range.mp hi))
    rw [Finset.sum_const,Finset.card_range,smul_eq_mul,run_eq] at hb
    rw [run,Nat.mul_add,show 42*(n+1)=42*n+42 by omega,Diagonal.run_split]
    exact Nat.add_le_add ih hb

theorem total_eq (s n : ℕ) : total s n = run (reduced s) n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [total,ih,run]

theorem ordinate (hs : 88 ≤ s) (hS : s ≤ 200) (h : passes s = true) :
    4096*coupon s + 1 ≤ intGrid s 64 := by
  have hh : 42*total s 100 ≤ Diagonal.rawSum s 64 := by
    rw [Diagonal.rawSum,run_eq,total_eq]
    exact group _ _ (fun _ _ _ _ => lower hs hS (by omega) (by omega) (by omega))
      (le_refl _)
  rw [passes,decide_eq_true_eq] at h
  change _ ≤ pref s * Diagonal.rawSum s 64 / denominator 4200
  rw [Nat.le_div_iff_mul_le (den_positive (by decide : 0 < 4200))]
  exact (show (4096*coupon s+1)*denominator 4200 ≤ pref s*(42*total s 100) from h).trans
    (Nat.mul_le_mul_left _ hh)

end Wits.Gaussian.V14.FitPath.Wedge
end

/- V14FitPathWedgeScale -/
section

namespace Wits.Gaussian.V14.FitPath.Wedge
open Local Local.Numbers Local.Table
set_option maxHeartbeats 2300000
set_option Elab.async false
variable {s i j a b : ℕ}

theorem scalar (hb : 0 < b) (f : ℕ) (hj : j ≤ 64) :
    j^2 * Table.cell a b 256 64 f ≤ 4096 * (Table.cell a b 256 j f + 1) := by
  let p := a*(j*j)+256*256*b
  have hp : 0 < p := by unfold p;positivity
  have hh : p ≤ a*(64*64)+256*256*b := by
    exact Nat.add_le_add_right (Nat.mul_le_mul_left _ (Nat.mul_le_mul hj hj)) _
  have hk : Table.cell a b 256 64 f * p ≤ unit*f*(64*64) :=
    (Nat.mul_le_mul_left _ hh).trans (Nat.div_mul_le_self _ _)
  have hv : unit*f*(j*j) ≤ (Table.cell a b 256 j f + 1)*p :=
    ((Nat.div_lt_iff_lt_mul hp).mp (Nat.lt_succ_self _)).le
  apply Nat.le_of_mul_le_mul_right _ hp
  rw [mul_assoc,mul_assoc]
  exact (Nat.mul_le_mul_left _ hk).trans ((le_of_eq (by ring)).trans (Nat.mul_le_mul_left 4096 hv))

theorem total_bound (hs : s ≤ 200) (hj : j ≤ 64) :
    j^2 * Diagonal.rawSum s 64 ≤ 4096 * (Diagonal.rawSum s j + 4200) := by
  have h (i : ℕ) (hi : i < 4200) :
      j^2 * Diagonal.raw s 64 i ≤ 4096 * (Diagonal.raw s j i + 1) := by
    apply scalar _ _ hj
    simp only [denB,Bool.false_eq_true,if_false]
    exact Location.charge_positive hs (by omega)
  have hh := Finset.sum_le_sum (s:=Finset.range 4200) (fun i hi => h i (Finset.mem_range.mp hi))
  simpa only [←Finset.mul_sum,Finset.sum_add_distrib,Finset.sum_const,Finset.card_range,
    smul_eq_mul,mul_one] using! hh

theorem grid_bound (hs : s ≤ 200) (hj : j ≤ 64) (h : 4096*a+1 ≤ intGrid s 64) :
    j^2 * a ≤ intGrid s j := by
  rcases Nat.eq_zero_or_pos j with hj'|hj'
  · subst j; simp
  have hm : pref s ≤ pref 200 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hs _)
  have ht : 4096*4200*pref s ≤ j^2*denominator 4200 :=
    (Nat.mul_le_mul_left _ hm).trans
      ((by decide : 4096*4200*pref 200 ≤ 1*denominator 4200).trans
        (Nat.mul_le_mul_right _ (pow_pos hj' 2)))
  have hz := den_positive (by decide : 0 < 4200)
  change 4096*a+1 ≤ pref s * Diagonal.rawSum s 64 / denominator 4200 at h
  change _ ≤ pref s * Diagonal.rawSum s j / denominator 4200
  rw [Nat.le_div_iff_mul_le hz] at h ⊢
  have ha := Nat.mul_le_mul_left (j^2) h
  have hb := Nat.mul_le_mul_left (pref s) (total_bound hs hj)
  linarith only [ha,hb,ht]

theorem clipped_bound (hs : s ≤ 200) (hj : j ≤ 64) (h : 4096*a+1 ≤ intGrid s 64) :
    j^2 * a ≤ prepared s j := by
  rw [prepared]
  induction j with
  | zero => simp
  | succ j ih =>
    rw [clipped]
    have hh := grid_bound hs hj h
    split
    · exact hh
    next hn =>
      refine le_min hh ((Nat.le_div_iff_mul_le (pow_pos (Nat.pos_of_ne_zero hn) _)).mpr ?_)
      exact le_trans (le_of_eq (by ring)) (Nat.mul_le_mul_right ((j+1)^2) (ih (by omega)))

end Wits.Gaussian.V14.FitPath.Wedge
end

/- V14FitPathWedgeBill -/
section

namespace Wits.Gaussian.V14.FitPath.Wedge
open Local Local.Table Local.Route
set_option maxHeartbeats 2400000
set_option Elab.async false
variable {s m p q b : ℕ}

theorem at_ratio (hs : s ≤ 200) (h : 4096*coupon s + 1 ≤ intGrid s 64)
    (x : ℕ) {p q : ℕ} (hp : (x:ℝ) ≤ p) (hq : (x:ℝ)/16 ≤ q) (hl : q ≤ p) :
    x*(4096*coupon s)/10^8 ≤ payment (tableList s) p q := by
  have hr : ((q:ℕ):ℝ) ≤ p := by exact_mod_cast hl
  have hv : (x:ℝ)/16 ≤ x := by linarith [Nat.cast_nonneg (α:=ℝ) x]
  have hf : Fits 64 (max (x:ℝ) (x/16)) (65536*min (x:ℝ) (x/16)) := by
    rw [max_eq_left hv,min_eq_right hv]
    refine ⟨by decide,by positivity,by positivity,?_,?_⟩ <;> norm_num [axis] <;>
      linarith [Nat.cast_nonneg (α:=ℝ) x]
  have hw := clipped_bound hs (show 64 ≤ 64 by decide) h
  have hu : (4096:ℝ)*coupon s ≤ ordinateRow (tableList s) 64 := by
    rw [ordinateRow,from_prepared s (by decide)]
    rw [show (64:ℕ)^2=4096 by decide] at hw
    exact_mod_cast hw
  rw [←Nat.cast_le (α:=ℤ),bill_formula _ hl]
  refine le_trans ?_ (price_mono (prepared_good s) hf
    (by rw [max_eq_left hr,min_eq_right hr];exact band_fits hl) hp hq)
  rw [Price,max_eq_left hv,min_eq_right hv,fee_lower,show axis 64 = 4096 by norm_num [axis],
    show (65536:ℝ)*(x/16)-x*4096=0 by ring,zero_mul,add_zero,Int.le_floor,
    le_div_iff₀ (by norm_num : (0:ℝ)<10^8)]
  have hn := Nat.div_mul_le_self (x*(4096*coupon s)) (10^8)
  exact le_trans (by exact_mod_cast hn) (mul_le_mul_of_nonneg_left hu (Nat.cast_nonneg x))

theorem per_mass (hs : 88 ≤ s) (hS : s ≤ 200) (h : passes s = true)
    (hb : b ≤ 16) (hm : m ≤ p) (hq : m*b ≤ q) :
    pay m (b*(4096*coupon s)) ≤ charge (tableList s) p q := by
  have hv : m*b ≤ 16*min p q := by
    rw [mul_min_of_nonneg _ _ (by decide : 0 ≤ (16:ℕ))]
    exact le_min ((Nat.mul_le_mul hm hb).trans_eq (Nat.mul_comm _ _)) (by omega)
  rw [pay,←mul_assoc,charge]
  refine at_ratio hS (ordinate hs hS h) _ (by exact_mod_cast (hq.trans (le_max_right p q))) ?_
    min_le_max
  rw [div_le_iff₀ (by norm_num : (0:ℝ)<16),mul_comm (↑(min p q):ℝ)]
  exact_mod_cast hv

end Wits.Gaussian.V14.FitPath.Wedge
end

/- V14FitPathWedgePrices -/
section

namespace Wits.Gaussian.V14.FitPath.Wedge
set_option maxHeartbeats 3000000
set_option Elab.async false

theorem slots {s : Nat} (hs : 117 ≤ s) (hS : s ≤ 174) : passes s = true := by
  interval_cases s
  · exact slot117
  · exact slot118
  · exact slot119
  · exact slot120
  · exact slot121
  · exact slot122
  · exact slot123
  · exact slot124
  · exact slot125
  · exact slot126
  · exact slot127
  · exact slot128
  · exact slot129
  · exact slot130
  · exact slot131
  · exact slot132
  · exact slot133
  · exact slot134
  · exact slot135
  · exact slot136
  · exact slot137
  · exact slot138
  · exact slot139
  · exact slot140
  · exact slot141
  · exact slot142
  · exact slot143
  · exact slot144
  · exact slot145
  · exact slot146
  · exact slot147
  · exact slot148
  · exact slot149
  · exact slot150
  · exact slot151
  · exact slot152
  · exact slot153
  · exact slot154
  · exact slot155
  · exact slot156
  · exact slot157
  · exact slot158
  · exact slot159
  · exact slot160
  · exact slot161
  · exact slot162
  · exact slot163
  · exact slot164
  · exact slot165
  · exact slot166
  · exact slot167
  · exact slot168
  · exact slot169
  · exact slot170
  · exact slot171
  · exact slot172
  · exact slot173
  · exact slot174

end Wits.Gaussian.V14.FitPath.Wedge
end

/- V14FitPathWedgeTiers -/
section

namespace Wits.Gaussian.V14.FitPath.Wedge
open Local Local.Route Local.Table Local.Chain Local.Chain.Envelope Local.Location Local.Marked
set_option maxHeartbeats 2700000
set_option Elab.async false

def groupAt (l : ℕ) : Fin 6 :=
  if l < 56 then 0 else if l < 67 then 1 else if l < 73 then 2
  else if l < 77 then 3 else if l < 80 then 4 else 5

def demand : Fin 6 → ℕ := ![32000000,37600000,40400000,42700000,43900000,45000000]
def multiple : Fin 6 → ℕ := ![12,22,42,66,96,140]
def weight (t : Fin 6) := min (multiple t) 16

theorem sizes : ∀ t : Fin 6, demand t ≤ 45000000 ∧ 12 ≤ multiple t ∧
    (weight t = 16 ∨ demand t ≤ 32000000 ∧ 12 ≤ weight t) := by decide +kernel

theorem split_pay {w a b t : ℕ} (hw : 100000 ≤ w) (h : t ≤ a ∨ t+1000 ≤ a+b) :
    pay w t ≤ pay w a + pay w b := by
  unfold pay
  rcases h with h|h
  · exact le_trans (Nat.div_le_div_right (Nat.mul_le_mul_left _ h)) (Nat.le_add_right _ _)
  have hh := Nat.mul_le_mul_left w h
  rw [Nat.mul_add,Nat.mul_add] at hh
  rw [show (10:ℕ)^8=100000000 by decide]
  omega

theorem sum_pay (S : Finset ℤ) (a : ℕ) :
    (∑ k ∈ S, pay (pointMass k) a) ≤ pay (zMass S pointMass) a := by
  unfold pay
  apply (Nat.le_div_iff_mul_le (by decide : 0 < 10^8)).mpr
  rw [zMass,Finset.sum_mul,Finset.sum_mul]
  exact Finset.sum_le_sum (fun _ _ => Nat.div_mul_le_self _ _)

end Wits.Gaussian.V14.FitPath.Wedge
end

/- V14FitPathWedgeRaw -/
section

noncomputable section
namespace Wits.Gaussian.V14.FitPath.Wedge
open Local Local.Route Local.Table Local.Chain Local.Chain.Envelope Local.Location Local.Marked
set_option maxHeartbeats 3300000
set_option Elab.async false

variable {u v : Vertex} {t : Fin 6} {s n p q d : ℕ}

theorem bins : ∀ k : Fin 29, 32000000 < Cutoff.cutoff (88+k.val) := by decide +kernel

theorem gap (he : legal u v) (hu : green u) (hv : green v) : 117 ≤ coord v - coord u := by
  obtain ⟨_,_,hu⟩ := hu
  obtain ⟨_,_,hv⟩ := hv
  have hm := he.1
  by_contra! hd
  have hh := bins ⟨(coord v-coord u).toNat-88,by omega⟩
  try dsimp only at hh
  rw [show 88+((coord v-coord u).toNat-88)=(coord v-coord u).toNat by omega] at hh
  have hc := (he.2 (by omega)).1
  rw [hu,hv] at hc
  exact (not_le_of_gt hh) hc

def supplement (s : ℕ) (t : Fin 6) :=
  if s ≤ 174 then weight t*(4096*coupon s) else 0

theorem thresholds : ∀ k : Fin 60, ∀ t : Fin 6,
    let a := Route.unitG (117+k.val-88)
    demand t ≤ a ∨ demand t+1000 ≤ a + supplement (117+k.val) t := by
  decide +kernel

theorem monotone_rates : ∀ k : Fin 88, Route.unitG k.val ≤ Route.unitG (k.val+1) :=
  by decide +kernel

theorem right_rate (hs : 117 ≤ s) (hd : s-88 ≤ d) (hu : d ≤ 88) (t : Fin 6) :
    demand t ≤ Route.unitG d ∨ demand t+1000 ≤ Route.unitG d + supplement s t := by
  have hh := thresholds ⟨s-117,by omega⟩ t
  try dsimp only at hh
  rw [show 117+(s-117)=s by omega] at hh
  have hm : Route.unitG (s-88) ≤ Route.unitG d := by
    induction d,hd using Nat.le_induction with
    | base => exact le_rfl
    | succ d _ ih => exact (ih (by omega)).trans (monotone_rates ⟨d,by omega⟩)
  omega

theorem supported (hs : 117 ≤ s) (hp : n ≤ p) (hq : n * multiple t ≤ q) :
    pay n (supplement s t) ≤ charge (tableList s) p q := by
  rw [supplement]
  split
  next ha =>
    exact per_mass (b:=weight t) (by omega) (by omega) (slots hs ha) (min_le_right _ _) hp
      ((Nat.mul_le_mul_left _ (min_le_left _ _)).trans hq)
  simp [pay]

theorem nominal (hu : green u) : zMass (occupied u) pointMass ≤ massKey u := by
  obtain ⟨l,r,hu⟩ := hu
  simp only [massKey,hu,stateWeight,computeMass]
  refine le_trans (le_of_eq ?_) (Nat.le_add_right _ _)
  rw [occupied,lo,hi,hu,spaceL,spaceR,zMass,zMass]
  refine Finset.sum_bij (fun j _ => j-coord u) ?_ ?_ ?_ ?_
  · intro k hk;rw [Finset.mem_Icc] at hk ⊢;(try dsimp only);omega
  · intros;(try dsimp only at *);omega
  · intro k hk;rw [Finset.mem_Icc] at hk
    exact ⟨k+coord u,Finset.mem_Icc.mpr (by omega),by simp⟩
  intro k _
  try dsimp only
  rw [origin,show coord u+(k-coord u)=k by omega]

end Wits.Gaussian.V14.FitPath.Wedge
end
end

/- V14ChainEndsMass -/
section

namespace Wits.Gaussian.V14.FitPath.Affine.Ends
open Local Local.Numbers Local.Route Local.Table Local.Chain Local.Location Local.Marked
open Local.Chain.Envelope Pool
set_option maxHeartbeats 28000000
set_option maxRecDepth 7200
set_option Elab.async false

variable (i : Fin 1201) (l r : Fin 51)

def before (k : ℕ) := Finset.Icc (-600:ℤ) (k-600)

theorem before_eq {k : ℕ} (hk : k ≤ 1200) : standard100 (before k) = 35*(bus volume k:ℤ) := by
  change _ = 35*(Duplex.prefixMass k:ℤ)
  rw [Duplex.prefix_eq hk,←shell_eq]
  rfl

theorem volume_bounds :
    35*(preVol i.val l.val:ℤ) ≤ standard100 (untilFirst (greenAt i l r)) ∧
    3499781991720 ≤ 35*(postVol i.val r.val:ℤ) + standard100 (beyondLast (greenAt i l r)) ∧
    postVol i.val r.val ≤ preVol i.val l.val + massKey (greenAt i l r) := by
  let v := greenAt i l r
  let s := i.val-(39+l.val)
  let t := min 1200 (i.val+(38+r.val))
  have hs : standard100 (before s) = 35*(preVol i.val l.val:ℤ) :=
    before_eq (show s ≤ 1200 by unfold s;omega)
  have ht : standard100 (before t) = 35*(postVol i.val r.val:ℤ) :=
    before_eq (show t ≤ 1200 by unfold t;omega)
  have ha : Numbers.window ⊆ before t ∪ beyondLast v := by
    intro k
    simp only [Numbers.window,before,Finset.mem_union,Finset.mem_Icc,beyondLast,Finset.mem_Ioc,
      hi,spaceR,coord,v,greenAt,t]
    omega
  have hb : Disjoint (before t) (beyondLast v) := by
    rw [Finset.disjoint_left]
    intro k
    simp only [before,Finset.mem_Icc,beyondLast,Finset.mem_Ioc,hi,spaceR,coord,v,greenAt,t]
    omega
  have hc : before t ⊆ before s ∪ occupied v := by
    intro k
    simp only [before,Finset.mem_union,Finset.mem_Icc,occupied,lo,hi,spaceL,spaceR,coord,
      v,greenAt,s,t]
    omega
  have mono (x y : Finset ℤ) (h : x ⊆ y) : standard100 x ≤ standard100 y :=
    Finset.sum_le_sum_of_subset_of_nonneg h (fun _ _ _ => by positivity)
  refine ⟨?_,?_,?_⟩
  · by_cases he : s = 0
    · rw [←hs,he,before_eq (by omega),show bus volume 0 = 0 by decide +kernel]
      simp only [Nat.cast_zero,mul_zero]
      exact Finset.sum_nonneg (fun _ _ => by positivity)
    rw [←hs]
    apply mono
    intro k
    simp only [before,Finset.mem_Icc,untilFirst,Finset.mem_Ico,lo,greenAt,spaceL,coord]
    unfold s at *
    omega
  · rw [←ht,←standard_total]
    change _ ≤ standard100 _ + standard100 (beyondLast v)
    rw [standard100,standard100,standard100,←Finset.sum_union hb]
    exact mono _ _ ha
  have hl := mono _ _ hc
  have hh : standard100 (before t) ≤ standard100 (before s) + standard100 (occupied v) := by
    refine hl.trans ?_
    unfold standard100
    exact le_trans (le_add_of_nonneg_right
      (Finset.sum_nonneg (s:=before s ∩ occupied v) (fun k _ =>
        show (0:ℤ) ≤ 35*(pointMass k:ℤ) by positivity))) (le_of_eq Finset.sum_union_inter)
  have hm := Wedge.nominal (show green v from ⟨l,r,rfl⟩)
  rw [hs,ht,standard100,←Finset.mul_sum,←Nat.cast_sum] at hh
  unfold zMass at hm
  change _ ≤ _ + massKey v
  omega

end Wits.Gaussian.V14.FitPath.Affine.Ends
end

/- V14ChainEndsPath -/
section

namespace Wits.Gaussian.V14.FitPath.Affine.Ends
open Local Local.Numbers Local.Route Local.Table Local.Chain Local.Location Local.Marked
open Local.Chain.Envelope
set_option maxHeartbeats 28000000
set_option maxRecDepth 7200
set_option Elab.async false

variable (i : Fin 1201) (s : Bool) (m n : ℕ)
def idx := if s then i.val else 1200-i.val
def atGrid (d : ℕ) : ℤ := if s then (i.val:ℤ)-600+d else (i.val:ℤ)-600-d
def segment := if s then Finset.Icc ((i.val:ℤ)-600+m) (i.val-600+m+n-1)
  else Finset.Icc ((i.val:ℤ)-600-m-(n:ℤ)+1) (i.val-600-m)

theorem idx_size : idx i s < 1203 := by unfold idx;split <;> omega

theorem atGrid_value (d : ℕ) : pointMass (atGrid i s d) = pw (d+idx i s) := by
  have hv (x : ℤ) : pointMass x = pointMass (-x) := by
    simp only [pointMass,Numbers.window,Finset.mem_Icc,Int.natAbs_neg]
    split_ifs <;> first | rfl | omega
  cases s
  · rw [hv]
    apply at_site
    simp only [atGrid,idx,Bool.false_eq_true,if_false]
    omega
  apply at_site
  simp only [atGrid,idx,if_true]
  omega

theorem atGrid_abs (d : ℕ) : (atGrid i s d - ((i.val:ℤ)-600)).natAbs = d := by
  unfold atGrid;split <;> omega

theorem road (f : ℤ → ℕ) :
    (∑ k ∈ segment i s m n, f k) = ∑ j ∈ Finset.range n, f (atGrid i s (m+j)) := by
  symm
  refine Finset.sum_bij (fun j _ => atGrid i s (m+j)) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro j hj
    rw [Finset.mem_range] at hj
    cases s <;> simp [segment,atGrid] <;> omega
  · intros
    cases s <;> simp [atGrid] at * <;> omega
  intro k hk
  cases s
  · simp [segment] at hk
    exact ⟨((i.val:ℤ)-600-m-k).toNat,Finset.mem_range.mpr (by omega),by simp [atGrid];omega⟩
  simp [segment] at hk
  exact ⟨(k+600-i.val-m).toNat,Finset.mem_range.mpr (by omega),by simp [atGrid];omega⟩

variable (l r : Fin 51)

theorem open_fringe : fringe (untilFirst (greenAt i l r)) (greenAt i l r) =
    segment i false (39+l.val) (61-l.val) := by
  ext k
  simp [fringe,untilFirst,greenAt,lo,coord,spaceL,segment,abs_le]
  omega

theorem close_fringe : fringe (beyondLast (greenAt i l r)) (greenAt i l r) =
    segment i true (39+r.val) (61-r.val) := by
  ext k
  simp [fringe,beyondLast,greenAt,hi,coord,spaceR,segment,abs_le]
  omega

theorem both :
    vertexPay (greenAt i l r) =
    (∑ k ∈ segment i false 1 (38+l.val), vertexTerm (i.val-600) k) +
    (∑ k ∈ segment i true 1 (38+r.val), vertexTerm (i.val-600) k) := by
  let a := segment i false 1 (38+l.val)
  let b := segment i true 1 (38+r.val)
  let x : ℤ := i.val-600
  have ha : occupied (greenAt i l r) = insert x (a ∪ b) := by
    ext k
    simp [occupied,lo,hi,greenAt,spaceL,spaceR,coord,a,b,x,segment]
    omega
  have hb : x ∉ a ∪ b := by simp [x,a,b,segment]
  have hd : Disjoint a b := by
    rw [Finset.disjoint_left];intro k
    simp [a,b,segment];omega
  have hx : vertexTerm x x = 0 := by simp [vertexTerm,unitG,pay]
  change (∑ k ∈ occupied (greenAt i l r), vertexTerm x k) = _
  rw [ha,Finset.sum_insert hb,hx,zero_add,Finset.sum_union hd]

end Wits.Gaussian.V14.FitPath.Affine.Ends
end

/- V14FitPathLane -/
section

namespace Wits.Gaussian.V14.FitPath.Lane
open Pool
set_option maxHeartbeats 1800000
set_option Elab.async false
variable {i n x y m : ℕ}

theorem equal : modulus = base^1203 := by decide +kernel

theorem constant (c : ℕ) : pack (fun _ => c) 1203 = c*ones := by
  have ha (k : ℕ) : pack (fun _ => 1) k * (base-1) + 1 = base^k := by
    induction k with
    | zero => simp [pack,run]
    | succ k ih =>
      rw [expand,Finset.sum_range_succ,one_mul,←expand,pow_succ]
      change _ * 18446744073709551615 + 1 = base^k*18446744073709551616
      change _ * 18446744073709551615 + 1 = base^k at ih
      grind
  have hb : ones = pack (fun _ => 1) 1203 := by
    rw [ones,equal,
      ←ha,Nat.add_sub_cancel,show 2^64-1 = base-1 from rfl,
      Nat.mul_div_cancel _ (by decide : 0 < base-1)]
  rw [hb,expand,expand,Finset.mul_sum]
  simp only [one_mul]

theorem bounded (f : ℕ → ℕ) (hf : ∀ i < 1203, f i < base) : pack f 1203 < modulus := by
  rw [expand,equal]
  exact size f (fun i hi => hf i (Finset.mem_range.mp hi))

theorem unpack (x n : ℕ) : pack (read x) n = x % base^n := by
  induction n with
  | zero => simp [pack,run,Nat.mod_one]
  | succ n ih =>
    rw [pack,run,←pack,ih,pow_succ,Nat.mod_mul,digits,Nat.shiftLeft_eq,
      mul_comm (_ % base),base,pow_mul]

theorem reconstruct (hx : x < modulus) : pack (read x) 1203 = x := by
  rw [unpack,Nat.mod_eq_of_lt]
  exact hx.trans_eq equal

theorem bit (x i : ℕ) : x.testBit (64*i+63) = (read x i).testBit 63 := by
  rw [Pool.read,base,Nat.testBit_mod_two_pow,Nat.testBit_shiftRight]
  simp

theorem get (f : ℕ → ℕ) (hf : ∀ i < 1203, f i < base) (hi : i < 1203) :
    read (pack f 1203) i = f i := by
  rw [expand,extract _ (fun i hi => hf i (Finset.mem_range.mp hi)) hi]

theorem mask_bit (hi : i < 1203) : mask.testBit (64*i+63) = true := by
  rw [bit,mask,←constant,get _ (fun _ _ => by decide) hi]
  exact Nat.testBit_two_pow_self

theorem safe (hx : Small x) (hi : i < 1203) : read x i < top := by
  have he := congrArg (fun n : ℕ => n.testBit (64*i+63)) hx.2
  try dsimp only at he
  rw [Nat.testBit_and,mask_bit hi,Bool.and_true,bit,Nat.zero_testBit,
    Nat.testBit_eq_decide_div_mod_eq,decide_eq_false_iff_not] at he
  have ht : read x i < base := Nat.mod_lt _ (by decide : 0 < base)
  change read x i / 9223372036854775808 % 2 ≠ 1 at he
  change read x i < 18446744073709551616 at ht
  change read x i < 9223372036854775808
  omega

theorem plus (f g : ℕ → ℕ) (n : ℕ) :
    pack (fun i => f i + g i) n = pack f n + pack g n := by
  simp only [expand,add_mul,Finset.sum_add_distrib]

theorem invert (hx : Small x) :
    mask-x = pack (fun i => top-read x i) 1203 := by
  have he : pack (fun i => top-read x i) 1203 + pack (read x) 1203 = mask := by
    rw [←plus,mask,←constant,expand,expand]
    exact Finset.sum_congr rfl (fun j hj =>
      congrArg (fun m => m*base^j) (Nat.sub_add_cancel (safe hx (Finset.mem_range.mp hj)).le))
  rw [reconstruct hx.1] at he
  rw [←he,Nat.add_sub_cancel]

theorem compare (hy : Small y) {f : ℕ → ℕ} (hf : ∀ i < 1203, f i < top)
    (h : test (pack f 1203) y = true) (hi : i < 1203) : read y i ≤ f i := by
  rw [test,beq_iff_eq] at h
  have he := congrArg (fun n : ℕ => n.testBit (64*i+63)) h
  try dsimp only at he
  have hb (k : ℕ) (hk : k < 1203) : top-read y k+f k < base :=
    lt_of_lt_of_le (Nat.add_lt_add_of_le_of_lt (Nat.sub_le _ _) (hf k hk)) (by decide)
  rw [Nat.testBit_and,mask_bit hi,Bool.and_true,bit,invert hy,←plus,get _ hb hi] at he
  have h1 := safe hy hi
  have h2 : top ≤ top-read y i+f i := by
    by_contra! hc
    rw [Nat.testBit_lt_two_pow hc] at he
    contradiction
  omega

theorem le (hx : Small x) (hy : Small y) (h : test x y = true) (hi : i < 1203) :
    read y i ≤ read x i :=
  compare hy (fun _ k => safe hx k) (by rw [reconstruct hx.1];exact h) hi

theorem small (h : limit x m = true) : Small x := by
  rw [limit,decide_eq_true_eq] at h
  exact ⟨h.1,h.2.1⟩

theorem bound (hm : m < 2^63) (h : limit x m = true) (hi : i < 1203) : read x i ≤ m := by
  have hx := small h
  rw [limit,decide_eq_true_eq] at h
  exact compare (f:=fun _ => m) hx (fun _ _ => hm) (by rw [constant];exact h.2.2) hi

end Wits.Gaussian.V14.FitPath.Lane
end

/- V14ChainEndsPacked -/
section

namespace Wits.Gaussian.V14.FitPath.Affine.Ends
open Local Local.Numbers Local.Route Local.Table Local.Chain Local.Location Local.Marked
open Local.Chain.Envelope Pool
set_option maxHeartbeats 28000000
set_option maxRecDepth 7200
set_option Elab.async false

theorem scaled_eq {x : ℕ} (hx : x < Lane.modulus) (c p : ℕ) :
    pack (fun z => read x z*c+p) 1203 = x*c+p*Lane.ones := by
  have hh : pack (fun z => read x z*c) 1203 = x*c := by
    have hf (j : ℕ) : read x j*c*base^j = read x j*base^j*c := by ring
    rw [expand]
    simp only [hf,←Finset.sum_mul,←expand,Lane.reconstruct hx]
  rw [Lane.plus,Lane.constant,hh]

private theorem c98_125_safe_prod {x m c p j : ℕ} (hm : m ≤ 500000000)
    (hx : Lane.limit x m = true) (hc : c ≤ 100000000) (hp : p ≤ 100000000)
    (hj : j < 1203) : read x j*c+p < Lane.top := by
  have hv := Lane.bound (show m < 2^63 by omega) hx hj
  exact Nat.lt_of_le_of_lt
    (Nat.add_le_add (Nat.mul_le_mul (hv.trans hm) hc) hp) (by decide)

private theorem c98_125_scaled {x m c : ℕ} (hm : m ≤ 500000000)
    (hx : Lane.limit x m = true) (hc : c ≤ 100000000)
    {i : ℕ} (hi : i < 1203) : read (x*c) i = read x i*c := by
  have he (j : ℕ) (hj : j < 1203) : read x j*c+0 < base :=
    lt_trans (c98_125_safe_prod hm hx hc (by decide) hj) (by decide)
  have hv := Lane.get _ he hi
  rw [scaled_eq (Lane.small hx).1,zero_mul,add_zero,add_zero] at hv
  exact hv

theorem entry_value {k i : ℕ} (hk : k < 150) (hi : i < 1203) :
    read (bill k) i = pay (read depot i) (rate k) := by
  have h := tested audit hk
  simp only [tallied,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨hr,hb,hx,hy,hl,hu⟩ := h
  have hl' := Lane.le (Lane.small hy) (Lane.small hx) hl hi
  have hu' := Lane.compare (f:=fun j => read (bill k) j * 100000000 + 99999999)
    (Lane.small hy) (fun _ hj => c98_125_safe_prod le_rfl hb le_rfl (by decide) hj)
    (by rw [scaled_eq (Lane.small hb).1];exact hu) hi
  rw [c98_125_scaled (m:=319152122) (by decide) depot_size hr hi,c98_125_scaled le_rfl hb le_rfl hi] at hl'
  rw [c98_125_scaled (m:=319152122) (by decide) depot_size hr hi] at hu'
  try dsimp only at hu'
  unfold pay
  omega

theorem entry_bound {k i : ℕ} (hk : k < 150) (hi : i < 1203) : read (bill k) i ≤ 500000000 := by
  have h := tested audit hk
  simp only [tallied,Bool.and_eq_true] at h
  exact Lane.bound (by decide : 500000000 < 2^63) h.2.1 hi

end Wits.Gaussian.V14.FitPath.Affine.Ends
end

/- V14FitPathLaneCalc -/
section

namespace Wits.Gaussian.V14.FitPath.Lane
open Pool
set_option maxHeartbeats 1700000
set_option Elab.async false
variable {i n x y m : ℕ}

theorem reduced (x : ℕ) (hi : i < 1203) : read (x % base^1203) i = read x i := by
  rw [chunk,chunk,Nat.mod_mod_of_dvd _ (pow_dvd_pow base (show i+1 ≤ 1203 from hi))]

theorem add (h : ∀ i < 1203, read x i + read y i < base) (hi : i < 1203) :
    read (x+y) i = read x i + read y i := by
  rw [← reduced _ hi,Nat.add_mod,←unpack x,←unpack y,←plus,reduced _ hi]
  exact get _ h hi

theorem scale (f : ℕ → ℕ) (m n : ℕ) : pack (fun i => m * f i) n = m * pack f n := by
  simp only [expand,Finset.mul_sum,mul_assoc]

theorem mul (h : ∀ i < 1203, m*read x i < base) (hi : i < 1203) :
    read (m*x) i = m*read x i := by
  rw [← reduced _ hi,← Nat.mul_mod_mod,←unpack x,←scale,reduced _ hi]
  exact get _ h hi

theorem sub (h : ∀ i < 1203, read y i ≤ read x i) (hy : y < modulus) (hi : i < 1203) :
    read (x-y) i = read x i - read y i := by
  let f := fun i => read x i - read y i
  have he : pack f 1203 + pack (read y) 1203 = pack (read x) 1203 := by
    rw [←plus,expand,expand]
    exact Finset.sum_congr rfl (fun j hj =>
      congrArg (fun m => m*base^j) (Nat.sub_add_cancel (h j (Finset.mem_range.mp hj))))
  rw [reconstruct hy,unpack] at he
  have hm := Nat.mod_add_div x (base^1203)
  have hx : x-y = pack f 1203 + base^1203*(x/base^1203) := by omega
  rw [hx,←reduced _ hi,Nat.add_mul_mod_self_left,reduced _ hi]
  exact get f (fun k _ => lt_of_le_of_lt (Nat.sub_le _ _) (Nat.mod_lt _ (by decide))) hi

theorem shift (x k i : ℕ) : read (x >>> (64*k)) i = read x (k+i) := by
  rw [Pool.read,Pool.read,mul_add,Nat.shiftRight_add]

theorem lift (x k i : ℕ) : read (x <<< (64*k)) (k+i) = read x i := by
  rw [digits,digits,Nat.shiftLeft_eq,base,pow_mul,pow_add,mul_comm x,
    Nat.mul_div_mul_left _ _ (pow_pos (by decide) _)]

theorem blank {k : ℕ} (x : ℕ) (hi : i < k) : read (x <<< (64*k)) i = 0 := by
  rw [chunk,Nat.shiftLeft_eq,base,pow_mul,
    Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_right (pow_dvd_pow _ hi) _),Nat.zero_div]

theorem same (hm : m < base) (hi : i < 1203) : read (m*ones) i = m := by
  rw [←constant,get _ (fun _ _ => hm) hi]

end Wits.Gaussian.V14.FitPath.Lane
end

/- V14ChainEndsSeries -/
section

namespace Wits.Gaussian.V14.FitPath.Affine.Ends
open Local Local.Numbers Local.Route Local.Table Local.Chain Local.Location Local.Marked
open Local.Chain.Envelope Pool
set_option maxHeartbeats 28000000
set_option maxRecDepth 7200
set_option Elab.async false

set_option exponentiation.threshold 80000 in
private theorem c98_127_beyond {x i : ℕ} (hx : x < Lane.modulus) (hi : 1203 ≤ i) :
    read x i = 0 := by
  rw [digits,Nat.div_eq_of_lt,Nat.zero_mod]
  have he : Lane.modulus = base^1203 := by
    rw [Lane.modulus,Nat.shiftLeft_eq,one_mul,base,pow_mul]
  rw [he] at hx
  exact hx.trans_le (Nat.pow_le_pow_right (show 0 < base by decide) hi)

theorem bill_bound {k : ℕ} (hk : k < 150) (i : ℕ) : read (bill k) i ≤ 500000000 := by
  by_cases h : i < 1203
  · exact entry_bound hk h
  have ht := tested audit hk
  simp only [tallied,Bool.and_eq_true] at ht
  rw [c98_127_beyond (Lane.small ht.2.1).1 (by omega)]
  omega

theorem wire_all (i : ℕ) : read depot i = pw i := by
  by_cases h : i < 1201
  · exact Duplex.wire ⟨i,h⟩
  have he : read depot i = 0 := by
    rcases lt_or_ge i 1203 with ht|ht
    · interval_cases i <;> decide +kernel
    exact c98_127_beyond (Lane.small depot_size).1 ht
  rw [he,pw,if_neg (by unfold dist;omega)]

theorem bill_pay {k : ℕ} (hk : k < 150) (i : ℕ) : read (bill k) i = pay (pw i) (rate k) := by
  rw [←wire_all]
  by_cases hi : i < 1203
  · exact entry_value hk hi
  have ht := tested audit hk
  simp only [tallied,Bool.and_eq_true] at ht
  rw [c98_127_beyond (Lane.small ht.2.1).1 (by omega),c98_127_beyond (Lane.small depot_size).1 (by omega)]
  simp [pay]

theorem series_read {n j : ℕ} (hn : j+n ≤ 150) (d : ℕ) {i : ℕ} (hi : i < 1203) :
    read (series j d n) i = run (fun k => pay (pw (d+k+i)) (rate (j+k))) n ∧
    read (series j d n) i ≤ n*500000000 := by
  induction n generalizing i with
  | zero => simp [series,run,Pool.read,Nat.shiftRight_eq_div_pow]
  | succ n ih =>
    have ha (k : ℕ) (hk : k < 1203) :
        read (series j d n) k + read (bill (j+n) >>> (64*(d+n))) k ≤ (n+1)*500000000 := by
      rw [Lane.shift,add_mul,one_mul]
      exact Nat.add_le_add (ih (by omega) hk).2 (bill_bound (by omega) _)
    rw [series,Lane.add (fun k hk => lt_of_le_of_lt (ha k hk)
      (show (n+1)*500000000 < base by change _ < 18446744073709551616;omega)) hi]
    refine ⟨?_,ha _ hi⟩
    rw [Lane.shift,bill_pay (by omega),run,(ih (by omega) hi).1]

end Wits.Gaussian.V14.FitPath.Affine.Ends
end

/- V14ChainEndsPlan -/
section

namespace Wits.Gaussian.V14.FitPath.Affine.Ends
open Local Local.Numbers Local.Route Local.Table Local.Chain Local.Location Local.Marked
open Local.Chain.Envelope Pool
set_option maxHeartbeats 28000000
set_option maxRecDepth 7200
set_option Elab.async false

variable (i : Fin 1201) (s : Bool) (l r : Fin 51)

theorem charges : (∑ k ∈ segment i s 1 (38+l.val), vertexTerm (i.val-600) k) =
    bus (cost l.val) (idx i s) := by
  have h := tested entered l.isLt
  simp only [ledger,Bool.and_eq_true,beq_iff_eq] at h
  change _ = read (cost l.val) (idx i s)
  rw [h.1,(series_read (by omega) _ (idx_size i s)).1,←run_eq,road]
  apply Finset.sum_congr rfl
  intro j hj
  rw [Finset.mem_range] at hj
  rw [vertexTerm,atGrid_value,atGrid_abs,rate,if_pos (by omega)]
  rfl

theorem fees : (∑ k ∈ segment i s (39+l.val) (61-l.val), extraCost (i.val-600) k) =
    bus (tip l.val) (idx i s) := by
  have h := tested entered l.isLt
  simp only [ledger,Bool.and_eq_true,beq_iff_eq] at h
  change _ = read (tip l.val) (idx i s)
  rw [h.2,(series_read (by omega) _ (idx_size i s)).1,←run_eq,road]
  apply Finset.sum_congr rfl
  intro j _
  rw [extraCost,extraUnit,Table.reserve,atGrid_value,atGrid_abs,rate,if_neg (by omega),
    show 89+l.val+j-50 = 39+l.val+j by omega]

theorem price_eq :
    vertexPay (greenAt i l r) = bus (cost l.val) (1200-i.val) + bus (cost r.val) i.val := by
  rw [both,charges,charges]
  rfl

theorem open_eq :
    opening (greenAt i l r) = standard100 (untilFirst (greenAt i l r)) +
      100*(ending (bus (tip l.val) (1200-i.val)) (massKey (greenAt i l r)):ℤ) := by
  change _ + 100*(endFee ((i.val:ℤ)-600) (fringe (untilFirst (greenAt i l r)) (greenAt i l r))
    (massKey (greenAt i l r)):ℤ) = _
  rw [endFee,open_fringe,fees]
  rfl

theorem close_eq :
    closing (greenAt i l r) = standard100 (beyondLast (greenAt i l r)) +
      100*(ending (bus (tip r.val) i.val) (massKey (greenAt i l r)):ℤ) := by
  change _ + 100*(endFee ((i.val:ℤ)-600) (fringe (beyondLast (greenAt i l r)) (greenAt i l r))
    (massKey (greenAt i l r)):ℤ) = _
  rw [endFee,close_fringe,fees]
  rfl

end Wits.Gaussian.V14.FitPath.Affine.Ends
end

/- V14ChainEndsGreen -/
section

namespace Wits.Gaussian.V14.FitPath.Affine.Ends
open Local Local.Numbers Local.Route Local.Table Local.Chain Local.Location Local.Marked
open Local.Chain.Envelope Pool
set_option maxHeartbeats 28000000
set_option maxRecDepth 7200
set_option Elab.async false

variable {i l r : ℕ}

theorem spend (x : ℕ) : 29*x ≤ 2000*(x*1450000/10^8)+1999 := by omega

theorem end_bound (p : Prices i l r) {m : ℕ} {z : ℤ}
    (hm : postVol i r ≤ preVol i l + m) (hs : 3499781991720 ≤ 35*(postVol i r:ℤ) + z) :
    -(capLeft i:ℤ) ≤ 100*greenBill i l r +
      (z+100*(ending (bus (tip r) i) m:ℤ))-3499781991720 := by
  have hf := p.finish
  have ho := p.outer
  have he := spend m
  unfold ending
  omega

theorem start_scalar (a b e f t k m : ℕ) (x z : ℤ)
    (hm : b ≤ a+m) (hs : 35*(a:ℤ) ≤ z)
    (hf : 2000*x + 20*k + (if b = 0 then 0 else 2000) ≤
        2000*((e:ℤ)+f)+671*a+29*b)
    (ho : 100*x + k ≤ 100*((e:ℤ)+f+t)+35*a) :
    (k:ℤ) ≤ (z+100*(ending t m:ℤ)) + 100*((e:ℤ)+f-x) := by
  have he := spend m
  unfold ending
  cases min_choice (m*1450000/10^8) t with
  | inl h =>
    rw [h]
    rcases eq_or_ne b 0 with hb|hb
    · rw [if_pos hb] at hf
      subst b
      push_cast at hf
      linarith only [hf,hs,Int.natCast_nonneg a,Int.natCast_nonneg (m*1450000/10^8)]
    rw [if_neg hb] at hf
    have h1 : (29:ℤ)*m ≤ 2000*(↑(m*1450000/10^8:ℕ):ℤ)+1999 := by exact_mod_cast he
    have h2 : (b:ℤ) ≤ a+(m:ℤ) := by exact_mod_cast hm
    linarith only [hf,hs,h1,h2]
  | inr h =>
    rw [h]
    linarith only [hs,ho]

theorem start_bound (p : Prices i l r) {m : ℕ} {z : ℤ}
    (hm : postVol i r ≤ preVol i l + m) (hs : 35*(preVol i l:ℤ) ≤ z) :
    (capRight i:ℤ) ≤ (z+100*(ending (bus (tip l) (1200-i)) m:ℤ)) +
      100*((bus (cost l) (1200-i):ℤ)+bus (cost r) i-greenBill i l r) := by
  exact start_scalar _ _ _ _ _ _ _ _ _ hm hs p.start p.inner

theorem mark_free (i : Fin 1201) (l r : Fin 51) : vertexTarget (greenAt i l r) = 0 := by
  simp [vertexTarget,mark,bandD,greenAt]

theorem green_ends (h : All) (i : Fin 1201) (l r : Fin 51) : Point (greenAt i l r) := by
  have hp := prices h i.isLt l.isLt r.isLt
  obtain ⟨hs,ht,hm⟩ := volume_bounds i l r
  unfold Point
  refine ⟨?_,?_,?_⟩
  · rw [left100,affine_green,close_eq]
    exact end_bound hp hm ht
  · rw [right100,redCost,affine_green,open_eq,price_eq,Nat.cast_add]
    exact start_bound hp hm hs
  rw [mark_free,zero_add,redCost,price_eq,Nat.cast_add,affine_green]
  change _ ≤ greenBill (1200-i.val) r.val l.val
  have := face_sum h i.isLt l.isLt r.isLt
  omega

end Wits.Gaussian.V14.FitPath.Affine.Ends
end

/- V14ChainEndsFinal -/
section

namespace Wits.Gaussian.V14.FitPath.Affine.Ends
set_option maxHeartbeats 28000000
set_option maxRecDepth 7200
set_option Elab.async false

open Local Local.Chain Local.Location Local.Marked

theorem green (i : Fin 1201) (l r : Fin 51) : Point (greenAt i l r) :=
  green_ends checks i l r

theorem points : Single ∧ Far := conclusions green Duplex.red_ends

theorem endpoints : Single := points.1

theorem long_edges : Far := points.2

end Wits.Gaussian.V14.FitPath.Affine.Ends
end

/- V14ChainAffineBounds -/
section

namespace Wits.Gaussian.V14.FitPath.Affine
open Local Local.Numbers Local.Route Local.Table Local.Chain Local.Location Local.Marked
set_option maxHeartbeats 4000000
set_option maxRecDepth 7000
set_option Elab.async false

theorem left_small {l : ℕ} (hl : l < 51) : Lane.Small (leftPage l) :=
  Lane.small (selected left_cols hl)

theorem left_bound {l : ℕ} (hl : l < 51) {i : ℕ} (hi : i < 1203) :
    Pool.read (leftPage l) i ≤ 68719476735 :=
  Lane.bound (by decide) (selected left_cols hl) hi

theorem right_small {l : ℕ} (hl : l < 51) : Lane.Small (rightPage l) :=
  Lane.small (selected right_cols hl)

theorem right_bound {l : ℕ} (hl : l < 51) {i : ℕ} (hi : i < 1203) :
    Pool.read (rightPage l) i ≤ 68719476735 :=
  Lane.bound (by decide) (selected right_cols hl) hi

theorem coarse_small {l : ℕ} (hl : l < 19) : Lane.Small (coarsePage l) :=
  Lane.small (selected coarse_cols hl)

theorem coarse_bound {l : ℕ} (hl : l < 19) {i : ℕ} (hi : i < 1203) :
    Pool.read (coarsePage l) i ≤ 68719476735 :=
  Lane.bound (by decide) (selected coarse_cols hl) hi

end Wits.Gaussian.V14.FitPath.Affine
end

/- V14ChainEndsCost -/
section

namespace Wits.Gaussian.V14.FitPath.Affine.Ends
open Local Local.Numbers Local.Route Local.Table Local.Chain Local.Location Local.Marked
open Local.Chain.Envelope Pool
set_option maxHeartbeats 28000000
set_option maxRecDepth 7200
set_option Elab.async false

theorem every_cost : scan (fun k => Lane.limit (cost k) 4500000000) 51 = true := by
  decide +kernel

theorem cost_limit {k : ℕ} (h : k < 51) : Lane.limit (cost k) 4500000000 = true :=
  tested (f:=fun n => Lane.limit (cost n) 4500000000) (m:=k) every_cost h

theorem small_cost {k : ℕ} (h : k < 51) : Lane.Small (cost k) :=
  Lane.small (cost_limit h)

theorem bound_cost {k i : ℕ} (h : k < 51) (hi : i < 1203) :
    Pool.read (cost k) i ≤ 4500000000 :=
  Lane.bound (by decide) (cost_limit h) hi

end Wits.Gaussian.V14.FitPath.Affine.Ends
end

/- V14ChainGallopWord -/
section

namespace Wits.Gaussian.V14.FitPath.Affine
open Local Local.Numbers Local.Route Local.Table Local.Chain Local.Location Local.Marked
set_option exponentiation.threshold 1400
set_option maxHeartbeats 4000000
set_option maxRecDepth 7000
set_option Elab.async false
namespace Gallop
open Local.Chain.Envelope Pool
variable {i k : Fin 1201} {l r : Fin 51} {u v : Vertex}

theorem station (n : ℕ) : read stations n = pointMass ((n:ℤ)-600) := by
  by_cases h : n < 1201
  · have ht := Duplex.wire ⟨n,h⟩
    rw [at_site (i:=n) rfl]
    exact ht
  have h1 : stations < base^1201 := by decide +kernel
  have h2 : stations < base^n := h1.trans_le (Nat.pow_le_pow_right (by decide) (by omega))
  rw [digits,Nat.div_eq_of_lt h2,Nat.zero_mod,pointMass,if_neg (by
    rw [Numbers.window,Finset.mem_Icc];omega)]

def side (b : Bool) (d : ℕ) : ℤ := if b then -(d:ℤ) else d

theorem at_offset (b : Bool) (d n : ℕ) (hn : n < 1203) :
    read (atOffset b d) n = pointMass ((n:ℤ)-600+side b d) := by
  cases b
  · rw [atOffset,if_neg (by decide),Lane.shift,station,side,if_neg (by decide)]
    congr 1
    omega
  rw [atOffset,if_pos rfl,Lane.equal,Lane.reduced _ hn,side,if_pos rfl]
  by_cases hd : n < d
  · rw [Lane.blank _ hd,pointMass,if_neg (by rw [Numbers.window,Finset.mem_Icc];omega)]
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le (le_of_not_gt hd)
  rw [Lane.lift,station]
  congr 1
  omega

theorem and_read (x y n : ℕ) :
    read (x &&& y) n = (read x n &&& read y n) := by
  simp only [Pool.read,base,Nat.shiftRight_and_distrib,Nat.and_mod_two_pow]

theorem adjusted_read (x n : ℕ) (hn : n < 1203) :
    read (adjusted x) n = read x n / 2^31 := by
  rw [adjusted,and_read,Lane.same (by decide) hn,Nat.and_two_pow_sub_one_eq_mod,
      Pool.read,Pool.read,←Nat.shiftRight_add,add_comm 31, Nat.shiftRight_add,
      Nat.mod_mod_of_dvd _ (by decide : (2:ℕ)^33 ∣ base),
      Nat.shiftRight_eq_div_pow _ 31,show base = 2^31 * 2^33 by decide,
      Nat.mod_mul_right_div_self]

theorem fold_sum (b : Bool) (w : ℕ → ℕ) (m : ℕ) :
    fold b w m = ∑ d ∈ Finset.Icc 1 m, w d * atOffset b d := by
  induction m with
  | zero => simp [fold]
  | succ n ih =>
    have he : Finset.Icc 1 (n+1) = insert (n+1) (Finset.Icc 1 n) := by
      ext d
      simp only [Finset.mem_insert,Finset.mem_Icc]
      omega
    rw [fold,ih,he,Finset.sum_insert (by simp),add_comm]

end Gallop
end Wits.Gaussian.V14.FitPath.Affine
end

/- V14ChainGallopMoment -/
section

namespace Wits.Gaussian.V14.FitPath.Affine
open Local Local.Numbers Local.Route Local.Table Local.Chain Local.Location Local.Marked
set_option maxHeartbeats 4000000
set_option maxRecDepth 7000
set_option Elab.async false
namespace Gallop
open Local.Chain.Envelope Pool
variable {i k : Fin 1201} {l r : Fin 51} {u v : Vertex}

open Local.Sites

theorem partition (f : ℤ → ℕ) (p q : ℕ) :
    (∑ k ∈ Finset.Icc (-(p:ℤ)) q, f k) =
      f 0 + (∑ d ∈ Finset.Icc 1 p, f (side true d)) +
      ∑ d ∈ Finset.Icc 1 q, f (side false d) := by
  let A := Finset.Icc (-(p:ℤ)) (-1)
  let B := Finset.Icc (1:ℤ) q
  have hu : Finset.Icc (-(p:ℤ)) q = insert 0 A ∪ B := by
    ext k
    simp only [A,B,Finset.mem_union,Finset.mem_insert,Finset.mem_Icc]
    omega
  have hd : Disjoint (insert 0 A) B := by
    rw [Finset.disjoint_left]
    simp only [A,B,Finset.mem_insert,Finset.mem_Icc]
    omega
  rw [hu,Finset.sum_union hd,Finset.sum_insert (by simp [A])]
  congr 1
  · congr 1
    symm
    refine Finset.sum_bij (fun d _ => side true d) ?_ ?_ ?_ (by intros;rfl)
    · intro d hmem
      rw [Finset.mem_Icc] at hmem
      rw [Finset.mem_Icc]
      change -(p:ℤ) ≤ -(d:ℤ) ∧ -(d:ℤ) ≤ -1
      omega
    · intro d _ e _ h
      simp only [side,if_true] at h
      omega
    intro z hz
    rw [Finset.mem_Icc] at hz
    refine ⟨(-z).toNat,Finset.mem_Icc.mpr (by omega),?_⟩
    change -(((-z).toNat:ℕ):ℤ) = z
    omega
  symm
  refine Finset.sum_bij (fun d _ => side false d) ?_ ?_ ?_ (by intros;rfl)
  · intro d hmem
    rw [Finset.mem_Icc] at hmem
    rw [Finset.mem_Icc]
    change 1 ≤ (d:ℤ) ∧ (d:ℤ) ≤ q
    omega
  · intro d _ e _ h
    simp only [side,Bool.false_eq_true,if_false] at h
    omega
  intro z hz
  rw [Finset.mem_Icc] at hz
  refine ⟨z.toNat,Finset.mem_Icc.mpr (by omega),?_⟩
  change (z.toNat:ℤ) = z
  omega

theorem coeff_lower (k : ℤ) {v : ℝ} (hv : |v| ≤ 1) :
    (coeff k.natAbs:ℝ)/(2:ℝ)^31 ≤ (480/(10:ℝ)^8)*((k:ℝ)+v)^2 := by
  have hx : ((k.natAbs-1:ℕ):ℝ) ≤ |(k:ℝ)+v| := by
    by_cases hk : k.natAbs = 0
    · simp [hk]
    have he := abs_sub ((k:ℝ)+v) v
    rw [add_sub_cancel_right] at he
    rw [Nat.cast_sub (by omega),Nat.cast_natAbs,Int.cast_abs,Nat.cast_one]
    linarith only [he,hv]
  have hh := pow_le_pow_left₀ (Nat.cast_nonneg _) hx 2
  rw [sq_abs] at hh
  have hs := Nat.div_mul_le_self ((k.natAbs-1)^2*480*2^31) (10^8)
  change coeff k.natAbs*10^8 ≤ _ at hs
  have ht : (coeff k.natAbs:ℝ) * (10:ℝ)^8 ≤ ((k.natAbs-1:ℕ):ℝ)^2 * 480 * (2:ℝ)^31 := by
    exact_mod_cast hs
  linarith only [ht,hh]

theorem sufficient (S : Finset ℤ) (N : ℤ → ℕ) :
    (∑ k ∈ S, coeff k.natAbs * N k) / 2^31 ≤
      delta (zMass S N) (zLinear S N).natAbs (zSquare S N) := by
  apply Int.ofNat_le.mp
  rw [delta_formula (quad_nonnegative S N),exact_added]
  obtain ⟨v,hv,he⟩ := (optimum_shift S (N:=weights N) fun i _ => weight_pos_raw N i).2
  rw [he,cast_div _ (by decide)]
  apply Int.floor_mono
  rw [Nat.cast_sum,Finset.sum_div,dispCost,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro k _
  rw [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,mul_div_right_comm,←mul_assoc,weights]
  exact mul_le_mul_of_nonneg_right (coeff_lower k hv) (Nat.cast_nonneg _)

end Gallop
end Wits.Gaussian.V14.FitPath.Affine
end

/- V14ChainGallopOrientChoice -/
section

namespace Wits.Gaussian.V14.FitPath.Affine.Gallop
open Local Local.Table Local.Numbers Local.Location Local.Chain Local.Sites Pool
set_option maxHeartbeats 28000000
set_option maxRecDepth 7200
set_option Elab.async false

def skew (t : Fin 4) : ℝ := ![-2,2,-1,1] t
def offset (t : Fin 4) : ℝ := ![1,1,0,0] t

def orientedWeight (t : Fin 4) (k : ℤ) := tilt (decide (k ≤ 0)) t.val k.natAbs

theorem on_side (t : Fin 4) (b : Bool) {d : ℕ} (hd : 1 ≤ d) :
    orientedWeight t (side b d) = tilt b t.val d := by
  cases b
  · simp [orientedWeight,side,show d ≠ 0 by omega]
  simp [orientedWeight,side]

theorem side_value (t : Fin 4) (b : Bool) (d : ℕ) :
    (tilt b t.val d:ℝ) = (side b d:ℝ)^2 + skew t * (side b d:ℝ) + offset t := by
  have h1 : 2*d ≤ d*d+1 := by cases d <;> nlinarith
  have h2 : d ≤ d*d := by cases d <;> nlinarith
  fin_cases t <;> cases b <;>
    norm_num [skew,offset,side,tilt, Nat.cast_sub h1,Nat.cast_sub h2] <;> ring

theorem all_value (t : Fin 4) (k : ℤ) :
    (orientedWeight t k:ℝ) = (k:ℝ)^2 + skew t*(k:ℝ) + offset t := by
  have he : side (decide (k ≤ 0)) k.natAbs = k := by
    by_cases h : k ≤ 0
    · rw [side,if_pos (decide_eq_true h),Int.natCast_natAbs,abs_of_nonpos h,neg_neg]
    rw [side,if_neg (by simpa using h),Int.natCast_natAbs,abs_of_nonneg (by omega)]
  rw [orientedWeight,side_value,he]

theorem select (u a n v : ℝ) (hn : 0 ≤ n) (hv : |v| ≤ 1) :
    ∃ t : Fin 4, u+skew t*a + offset t*n ≤ u+2*v*a+n*v^2 := by
  have hl := (abs_le.mp hv).1
  have hr := (abs_le.mp hv).2
  rcases le_total n a with ha|ha
  · refine ⟨0,?_⟩
    change u + -2*a + 1*n ≤ _
    linarith only [mul_nonneg (sub_nonneg.mpr ha) (show 0 ≤ v+1 by linarith only [hl]),
      mul_nonneg hn (sq_nonneg (v+1))]
  rcases le_total a (-n) with hb|hb
  · refine ⟨1,?_⟩
    change u + 2*a + 1*n ≤ _
    linarith only [mul_nonneg (sub_nonneg.mpr hb) (sub_nonneg.mpr hr),
      mul_nonneg hn (sq_nonneg (v-1))]
  rcases le_total 0 a with hc|hc
  · refine ⟨2,?_⟩
    change u + -1*a + 0*n ≤ _
    linarith only [mul_nonneg hc (sq_nonneg (v+1)),mul_nonneg (sub_nonneg.mpr ha) (sq_nonneg v)]
  refine ⟨3,?_⟩
  change u + 1*a + 0*n ≤ _
  linarith only [mul_nonneg (neg_nonneg.mpr hc) (sq_nonneg (v-1)),
    mul_nonneg (sub_nonneg.mpr hb) (sq_nonneg v)]

theorem expand_oriented (t : Fin 4) (S : Finset ℤ) (N : ℤ → ℕ) :
    ((∑ k ∈ S, orientedWeight t k * N k : ℕ):ℝ) =
      secondMoment S (weights N) + skew t * firstMoment S (weights N) +
        offset t * count S (weights N) := by
  unfold secondMoment firstMoment count
  rw [Nat.cast_sum,Finset.mul_sum,Finset.mul_sum,←Finset.sum_add_distrib,←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro k _
  rw [Nat.cast_mul,all_value,weights]
  ring

theorem choose_weight (S : Finset ℤ) (N : ℤ → ℕ) : ∃ t : Fin 4,
    480 * (∑ k ∈ S, orientedWeight t k * N k) / 100000000 ≤
      delta (zMass S N) (zLinear S N).natAbs (zSquare S N) := by
  obtain ⟨v,hv,he⟩ := (optimum_shift S (N:=weights N) fun i _ => weight_pos_raw N i).2
  obtain ⟨t,ht⟩ := select (secondMoment S (weights N)) (firstMoment S (weights N))
    (count S (weights N)) v (Finset.sum_nonneg fun i _ => weight_pos_raw N i) hv
  refine ⟨t,Int.ofNat_le.mp ?_⟩
  rw [delta_formula (quad_nonnegative S N),exact_added,he,Sites.expand,cast_div _ (by decide)]
  apply Int.floor_mono
  rw [Nat.cast_mul,expand_oriented]
  norm_num
  linarith only [ht]

end Wits.Gaussian.V14.FitPath.Affine.Gallop
end

/- V14ChainGallopFold -/
section

namespace Wits.Gaussian.V14.FitPath.Affine
open Local Local.Numbers Local.Route Local.Table Local.Chain Local.Location Local.Marked
set_option maxHeartbeats 4000000
set_option maxRecDepth 7000
set_option Elab.async false
namespace Gallop
open Local.Chain.Envelope Pool
variable {i k : Fin 1201} {l r : Fin 51} {u v : Vertex}

def sumAt (b : Bool) (w : ℕ → ℕ) (m n : ℕ) :=
  ∑ d ∈ Finset.Icc 1 m, w d * pointMass ((n:ℤ)-600+side b d)

theorem sum_cap {a m : ℕ} (b : Bool) (w : ℕ → ℕ) (hm : m ≤ 88)
    (hw : ∀ d ≤ 88, w d ≤ a) (n : ℕ) : sumAt b w m n ≤ 88 * (a * 320000000) := by
  apply le_trans (Finset.sum_le_sum (s:=Finset.Icc 1 m) (fun d hd =>
      Nat.mul_le_mul (hw d ((Finset.mem_Icc.mp hd).2.trans hm))
        ((point_max _).trans (by decide : 319152122 ≤ 320000000))))
  rw [Finset.sum_const,Nat.card_Icc,smul_eq_mul]
  exact Nat.mul_le_mul_right _ (by omega)

theorem fold_read (b : Bool) (w : ℕ → ℕ) (hw : ∀ d ≤ 88, w d ≤ 80000000)
    {m n : ℕ} (hm : m ≤ 88) (hn : n < 1203) :
    read (fold b w m) n = sumAt b w m n := by
  induction m generalizing n with
  | zero => simp [fold,sumAt,Pool.read]
  | succ m ih =>
    have hh (p : ℕ) (hp : p < 1203) :
        read (w (m+1)*atOffset b (m+1)) p =
          w (m+1) * pointMass ((p:ℤ)-600+side b (m+1)) := by
      rw [Lane.mul _ hp,at_offset _ _ _ hp]
      intro t ht
      rw [at_offset _ _ _ ht]
      exact lt_of_le_of_lt (Nat.mul_le_mul (hw _ hm) (point_max _)) (by decide)
    rw [fold,Lane.add _ hn,ih (by omega) hn,hh _ hn]
    · have he : Finset.Icc 1 (m+1) = insert (m+1) (Finset.Icc 1 m) := by
        ext d
        simp only [Finset.mem_insert,Finset.mem_Icc]
        omega
      rw [sumAt,sumAt,he,Finset.sum_insert (by simp),add_comm]
    intro p hp
    rw [ih (by omega) hp,hh _ hp]
    exact lt_of_le_of_lt (Nat.add_le_add (sum_cap b w (by omega : m ≤ 88) hw p)
      (Nat.mul_le_mul (hw _ hm) (point_max _))) (by decide)

theorem coeff_max (d : ℕ) (hd : d ≤ 88) : coeff d ≤ 80000000 := by
  unfold coeff
  exact le_trans (Nat.div_le_div_right
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left
      (show d-1 ≤ 87 by omega) 2)))) (by decide)

theorem lump_read (b : Bool) {m n : ℕ} (hm : m ≤ 88) (hn : n < 1203) :
    read (lump b m) n = sumAt b (fun _ => 1) m n + sumAt b coeff m n / 2^31 := by
  rw [lump,core,residue,Lane.add _ hn,fold_read _ _ (by intros;decide) hm hn,
    adjusted_read _ _ hn,fold_read _ _ coeff_max hm hn]
  intro p hp
  rw [fold_read _ _ (by intros;decide) hm hp,
    adjusted_read _ _ hp,fold_read _ _ coeff_max hm hp]
  have h1 := sum_cap (a:=1) b (fun _ => 1) hm (by intros;(try dsimp only);decide) p
  have h2 := sum_cap b coeff hm coeff_max p
  unfold base
  omega

end Gallop
end Wits.Gaussian.V14.FitPath.Affine
end

/- V14ChainGallopOrientRead -/
section

namespace Wits.Gaussian.V14.FitPath.Affine.Gallop
open Local Local.Table Local.Numbers Local.Location Local.Chain Local.Sites Pool
set_option maxHeartbeats 28000000
set_option maxRecDepth 7200
set_option Elab.async false

theorem fold_read_tilt (b : Bool) (w : ℕ → ℕ) (hw : ∀ d ≤ 88, w d ≤ 83000000)
    {m n : ℕ} (hm : m ≤ 88) (hn : n < 1203) :
    read (fold b w m) n = sumAt b w m n := by
  induction m generalizing n with
  | zero => simp [fold,sumAt,Pool.read]
  | succ m ih =>
    have hh (p : ℕ) (hp : p < 1203) :
        read (w (m+1)*atOffset b (m+1)) p =
          w (m+1) * pointMass ((p:ℤ)-600+side b (m+1)) := by
      rw [Lane.mul _ hp,at_offset _ _ _ hp]
      intro t ht
      rw [at_offset _ _ _ ht]
      exact lt_of_le_of_lt (Nat.mul_le_mul (hw _ hm) (point_max _)) (by decide)
    rw [fold,Lane.add _ hn,ih (by omega) hn,hh _ hn]
    · have he : Finset.Icc 1 (m+1) = insert (m+1) (Finset.Icc 1 m) := by
        ext d
        simp only [Finset.mem_insert,Finset.mem_Icc]
        omega
      rw [sumAt,sumAt,he,Finset.sum_insert (by simp),add_comm]
    intro p hp
    rw [ih (by omega) hp,hh _ hp]
    exact lt_of_le_of_lt (Nat.add_le_add (sum_cap b w (by omega : m ≤ 88) hw p)
      (Nat.mul_le_mul (hw _ hm) (point_max _))) (by decide)


def inclusiveSum (b : Bool) (w : ℕ → ℕ) (m n : ℕ) :=
  (if b then w 0 * pointMass ((n:ℤ)-600) else 0) + sumAt b w m n

theorem incl_read (b : Bool) (w : ℕ → ℕ) (hw : ∀ d ≤ 88, w d ≤ 83000000)
    {m n : ℕ} (hm : m ≤ 88) (hn : n < 1203) :
    read (inclusive b w m) n = inclusiveSum b w m n := by
  have ht (p : ℕ) (hp : p < 1203) :
      read (if b then w 0 * stations else 0) p =
      (if b then w 0 * pointMass ((p:ℤ)-600) else 0) := by
    split
    · rw [Lane.mul _ hp,station]
      intro k _
      rw [station]
      exact lt_of_le_of_lt (Nat.mul_le_mul (hw _ (by decide)) (point_max _)) (by decide)
    simp [Pool.read,Nat.shiftRight_eq_div_pow]
  unfold inclusive inclusiveSum
  rw [Lane.add _ hn,ht _ hn,fold_read_tilt _ _ hw hm hn]
  intro p hp
  rw [ht _ hp,fold_read_tilt _ _ hw hm hp]
  apply lt_of_le_of_lt _ (by decide : 83000000*320000000 + 88*(83000000*320000000) < base)
  refine Nat.add_le_add ?_ (sum_cap _ _ hm hw _)
  split
  · exact Nat.mul_le_mul (hw _ (by decide)) ((point_max _).trans (by decide))
  omega

theorem tilt_limit (b : Bool) (t d : ℕ) (hd : d ≤ 88) : tilt b t d ≤ 7921 := by
  have h : d*d ≤ 88*88 := Nat.mul_le_mul hd hd
  have h' : (d+1)^2 ≤ 89^2 := Nat.pow_le_pow_left (by omega) _
  unfold tilt
  split_ifs <;> omega

theorem tilted_limit (b : Bool) (t d : ℕ) (hd : d ≤ 88) : tilted b t d ≤ 83000000 :=
  (Nat.div_le_div_right (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
    (tilt_limit b t d hd)))).trans (by decide)

theorem directed_read (b : Bool) (t : ℕ) {m n : ℕ} (hm : m ≤ 88) (hn : n < 1203) :
    read (directed b t m) n =
      inclusiveSum b (fun _ => 1) m n + inclusiveSum b (tilted b t) m n / 2^31 := by
  have he (d : ℕ) (_ : d ≤ 88) : (1:ℕ) ≤ 83000000 := by decide
  rw [directed,Lane.add _ hn,incl_read b _ he hm hn,adjusted_read _ _ hn,
    incl_read _ _ (tilted_limit b t) hm hn]
  intro p hp
  rw [incl_read b _ he hm hp,adjusted_read _ _ hp,incl_read _ _ (tilted_limit b t) hm hp]
  have hh := sum_cap (a:=1) b (fun _ => 1) hm (fun _ _ => le_rfl) p
  have hu := sum_cap b _ hm (tilted_limit b t) p
  have hz := point_max ((p:ℤ)-600)
  have hv := Nat.mul_le_mul (tilted_limit b t 0 (by decide)) hz
  unfold inclusiveSum base
  split
  · simp only [one_mul]
    omega
  omega

theorem actual_read (b : Bool) (t : ℕ) {m n : ℕ} (hm : m ≤ 88) (hn : n < 1203) :
    actual b t m n = 100000000 * inclusiveSum b (fun _ => 1) m n +
      480 * inclusiveSum b (tilt b t) m n := by
  change 100000000 * read (inclusive b (fun _ => 1) m) n +
    480 * read (inclusive b (tilt b t) m) n = _
  rw [incl_read _ _ (fun _ _ => by decide) hm hn,
    incl_read _ _ (fun d hd => (tilt_limit b t d hd).trans (by decide)) hm hn]

end Wits.Gaussian.V14.FitPath.Affine.Gallop
end

/- V14ChainGallopOrientMass -/
section

namespace Wits.Gaussian.V14.FitPath.Affine.Gallop
open Local Local.Table Local.Numbers Local.Location Local.Chain Local.Sites Pool
set_option maxHeartbeats 28000000
set_option maxRecDepth 7200
set_option Elab.async false

variable (i : Fin 1201) (l r : Fin 51)

def stripSite (l r : Fin 51) := Finset.Icc (-((38+l.val:ℕ):ℤ)) ((38+r.val:ℕ):ℤ)
def localPW (i : Fin 1201) := origin pointMass ((i.val:ℤ)-600)

theorem key_at : massKey (greenAt i l r) = computeMass (stripSite l r) (localPW i) := by
  simp only [massKey,greenAt,coord,stateWeight,stripSite,localPW,Nat.cast_add,Nat.cast_ofNat,add_comm]

theorem total_at : zMass (stripSite l r) (localPW i) =
    inclusiveSum true (fun _ => 1) (38+l.val) i.val +
    inclusiveSum false (fun _ => 1) (38+r.val) i.val := by
  rw [zMass,stripSite,partition (localPW i)]
  simp [inclusiveSum,localPW,origin,sumAt]

theorem weighted_at (t : Fin 4) :
    (∑ k ∈ stripSite l r, orientedWeight t k * localPW i k) =
    inclusiveSum true (tilt true t.val) (38+l.val) i.val +
    inclusiveSum false (tilt false t.val) (38+r.val) i.val := by
  have he (b : Bool) (n : ℕ) :
      (∑ d ∈ Finset.Icc 1 n, orientedWeight t (side b d) * localPW i (side b d)) =
        sumAt b (tilt b t.val) n i.val := by
    apply Finset.sum_congr rfl
    intro d hd
    rw [on_side _ _ (Finset.mem_Icc.mp hd).1]
    rfl
  have hz : orientedWeight t 0 = tilt true t.val 0 := rfl
  rw [stripSite,partition (fun k => orientedWeight t k * localPW i k),he,he,hz]
  simp [inclusiveSum,localPW,origin]

theorem exact_oriented : ∃ t : Fin 4,
    (actual true t.val (38+l.val) i.val + actual false t.val (38+r.val) i.val) / 100000000 ≤
      massKey (greenAt i l r) := by
  obtain ⟨t,ht⟩ := choose_weight (stripSite l r) (localPW i)
  rw [weighted_at] at ht
  refine ⟨t,?_⟩
  rw [actual_read _ _ (by omega) (by omega),actual_read _ _ (by omega) (by omega),key_at,
    computeMass]
  have he := total_at i l r
  omega

end Wits.Gaussian.V14.FitPath.Affine.Gallop
end

/- V14ChainGallopOriented -/
section

namespace Wits.Gaussian.V14.FitPath.Affine.Gallop
open Local Local.Table Local.Numbers Local.Location Local.Chain Local.Sites Pool
set_option maxHeartbeats 28000000
set_option maxRecDepth 7200
set_option Elab.async false

theorem tilted_cost (b : Bool) (t d m : ℕ) :
    tilted b t d * m * 100000000 ≤ 480 * (tilt b t d * m) * 2^31 := by
  have he : tilted b t d * 100000000 ≤ tilt b t d * 480 * 2^31 :=
    Nat.div_mul_le_self _ _
  calc
    _ = tilted b t d * 100000000 * m := by ring
    _ ≤ tilt b t d * 480 * 2^31 * m := Nat.mul_le_mul_right _ he
    _ = _ := by ring

theorem tilt_sums (b : Bool) (t m n : ℕ) :
    inclusiveSum b (tilted b t) m n * 100000000 ≤
      480 * inclusiveSum b (tilt b t) m n * 2^31 := by
  have he : sumAt b (tilted b t) m n * 100000000 ≤
      480 * sumAt b (tilt b t) m n * 2^31 := by
    rw [sumAt,sumAt,Finset.sum_mul,Finset.mul_sum,Finset.sum_mul]
    exact Finset.sum_le_sum fun _ _ => tilted_cost .. 
  rw [inclusiveSum,inclusiveSum,add_mul,mul_add,add_mul]
  refine Nat.add_le_add ?_ he
  split
  · exact tilted_cost ..
  simp

theorem one_side (b : Bool) (t : ℕ) {m n : ℕ} (hm : m ≤ 88) (hn : n < 1203) :
    read (directed b t m) n * 100000000 ≤ actual b t m n := by
  rw [directed_read _ _ hm hn,actual_read _ _ hm hn,add_mul,mul_comm _ 100000000]
  apply Nat.add_le_add_left
  apply Nat.le_of_mul_le_mul_right _ (by decide : 0 < 2^31)
  rw [mul_right_comm]
  exact (Nat.mul_le_mul_right _ (Nat.div_mul_le_self _ _)).trans (tilt_sums b t m n)

theorem oriented (i : Fin 1201) (l r : Fin 51) : ∃ t : Fin 4,
    read (directed true t.val (38+l.val)) i.val + read (directed false t.val (38+r.val)) i.val ≤
      massKey (greenAt i l r) := by
  obtain ⟨t,ht⟩ := exact_oriented i l r
  refine ⟨t,le_trans ?_ ht⟩
  apply (Nat.le_div_iff_mul_le (by decide)).mpr
  rw [add_mul]
  exact Nat.add_le_add (one_side _ _ (by omega) (by omega)) (one_side _ _ (by omega) (by omega))

end Wits.Gaussian.V14.FitPath.Affine.Gallop
end

/- V14ChainGallopWideWeave -/
section

namespace Wits.Gaussian.V14.FitPath.Affine.Wide
set_option maxHeartbeats 28000000
set_option maxRecDepth 7200
set_option Elab.async false

theorem narrow_and (x y i : ℕ) :
    Pool.read (x &&& y) i = (Pool.read x i &&& Pool.read y i) := by
  simp only [Pool.read,Pool.base,Nat.shiftRight_and_distrib,Nat.and_mod_two_pow]

theorem narrow_or (x y i : ℕ) :
    Pool.read (x ||| y) i = (Pool.read x i ||| Pool.read y i) := by
  simp only [Pool.read,Pool.base,Nat.shiftRight_or_distrib,Nat.or_mod_two_pow]

theorem low_mask (h i : ℕ) :
    Pool.read ((1 <<< (64*h))-1) i = if i < h then Pool.base-1 else 0 := by
  rw [Pool.read,Pool.base,Nat.shiftLeft_eq,one_mul]
  apply Nat.eq_of_testBit_eq
  intro j
  rw [Nat.testBit_mod_two_pow,Nat.testBit_shiftRight,Nat.testBit_two_pow_sub_one]
  split
  · rw [Nat.testBit_two_pow_sub_one,Bool.eq_iff_iff]
    simp only [Bool.and_eq_true,decide_eq_true_eq]
    omega
  rw [Nat.zero_testBit,Bool.eq_false_iff]
  intro hh
  simp only [Bool.and_eq_true,decide_eq_true_eq] at hh
  omega

theorem weave_read {h b : ℕ} (hb : b < h) (n a : ℕ) :
    Pool.read (weave h n) (2*h*a+b) = (if a < 2^n then Pool.base-1 else 0) ∧
    Pool.read (weave h n) (2*h*a+h+b) = 0 := by
  induction n generalizing a with
  | zero =>
    simp only [weave,low_mask,pow_zero,if_neg (show ¬ 2*h*a+h+b < h by omega),and_true]
    by_cases ha : a = 0
    · subst a
      simp only [mul_zero,zero_add,if_pos hb,if_pos (show 0 < 1 by decide)]
    have ht : 2*h ≤ 2*h*a := Nat.le_mul_of_pos_right _ (by omega)
    rw [if_neg (by omega),if_neg (by omega)]
  | succ n ih =>
    rw [weave,narrow_or,narrow_or]
    by_cases ha : a < 2^n
    · have ht : 2*h*(a+1) ≤ 2*h*2^n := Nat.mul_le_mul_left _ ha
      rw [Nat.mul_succ] at ht
      rw [Lane.blank _ (show 2*h*a+b < 2*h*2^n by omega),
          Lane.blank _ (show 2*h*a+h+b < 2*h*2^n by omega),
          Nat.or_zero,Nat.or_zero,(ih a).1,(ih a).2,
          if_pos ha,pow_succ,if_pos (by omega)]
      exact ⟨rfl,rfl⟩
    obtain ⟨c,rfl⟩ := Nat.exists_eq_add_of_le (le_of_not_gt ha)
    rw [(ih _).1,(ih _).2,if_neg (by omega),Nat.zero_or,Nat.zero_or,
      show 2*h*(2^n+c)+b = 2*h*2^n+(2*h*c+b) by ring,
      show 2*h*(2^n+c)+h+b = 2*h*2^n+(2*h*c+h+b) by ring,
      Lane.lift,Lane.lift,(ih c).1,(ih c).2,pow_succ]
    constructor
    · split_ifs <;> first | rfl | omega
    rfl

end Wits.Gaussian.V14.FitPath.Affine.Wide
end

/- V14ChainGallopPSwap -/
section

namespace Wits.Gaussian.V14.FitPath.Affine
open Local Local.Numbers Local.Route Local.Table Local.Chain Local.Location Local.Marked
set_option maxHeartbeats 4000000
set_option maxRecDepth 7000
set_option Elab.async false
namespace Polar
open Local.Chain.Envelope Pool
variable {s j i p n k m : ℕ}

variable {h a b x t d : ℕ}

theorem xor_read (x y i : ℕ) :
    read (x ^^^ y) i = (read x i ^^^ read y i) := by
  simp only [Pool.read,base,Nat.shiftRight_xor_distrib,Nat.xor_mod_two_pow]

theorem trade_low (x : ℕ) (hb : b < h) (ha : a < 2^t) :
    read (trade x h t) (2*h*a+b) = read x (2*h*a+h+b) := by
  unfold trade
  try dsimp only
  rw [xor_read,Gallop.and_read,(Wide.weave_read hb t a).1,if_pos ha,base,
    Nat.and_two_pow_sub_one_of_lt_two_pow (show read _ _ < 2^64 from
      Nat.mod_lt _ (by decide : 0 < base)),xor_read,
    Nat.xor_assoc,Nat.xor_self,Nat.xor_zero,Lane.shift]
  congr 1
  omega

theorem trade_high (x : ℕ) (hb : b < h) :
    read (trade x h t) (2*h*a+h+b) = read x (2*h*a+b) := by
  unfold trade
  try dsimp only
  rw [xor_read,Gallop.and_read,(Wide.weave_read hb t a).2,
    Nat.and_zero,Nat.zero_xor,show 2*h*a+h+b=h+(2*h*a+b) by omega,Lane.lift]

theorem step (hd : b < d) (hn : n ≤ 11) (ha : a < 2^(11-n)) (hi : i < 2^n) :
    read (turn x d n) (d*(2^n*a+i)+b) =
      read x (d*(2^n*a+(2^n-1-i))+b) := by
  induction n generalizing i a with
  | zero =>
    rw [pow_zero] at hi
    rw [turn,pow_zero,show i=0 by omega]
    rfl
  | succ n ih =>
    have h1 : a < 2^(10-n) := by rwa [show 10-n=11-(n+1) by omega]
    have h2 : 2*a+1 < 2^(11-n) := by
      rw [show 11-n=(10-n)+1 by omega,pow_succ]
      omega
    rw [turn,pow_succ']
    rw [pow_succ'] at hi
    by_cases h : i < 2^n
    · have hm : d*i+b < d*2^n := (Nat.add_lt_add_left hd _).trans_le (by
        rw [←Nat.mul_succ];exact Nat.mul_le_mul_left _ h)
      rw [show d*(2*2^n*a+i)+b=2*(d*2^n)*a+(d*i+b) by ring,trade_low _ hm h1,
        show 2*(d*2^n)*a+d*2^n+(d*i+b)=d*(2^n*(2*a+1)+i)+b by ring,
        ih (by omega) h2 h,show 2^n*(2*a+1)+(2^n-1-i)=2*2^n*a+(2*2^n-1-i) by
          rw [show 2^n*(2*a+1) = 2*2^n*a+2^n by ring]
          omega]
    have h' : i-2^n < 2^n := by omega
    have hm : d*(i-2^n)+b < d*2^n := (Nat.add_lt_add_left hd _).trans_le (by
      rw [←Nat.mul_succ];exact Nat.mul_le_mul_left _ h')
    rw [show d*(2*2^n*a+i)+b=2*(d*2^n)*a+d*2^n+(d*(i-2^n)+b) by
          rw [show 2*2^n*a+i=2*2^n*a+2^n+(i-2^n) by omega];ring,
        trade_high _ hm,
        show 2*(d*2^n)*a+(d*(i-2^n)+b)=d*(2^n*(2*a)+(i-2^n))+b by ring,
        ih (by omega) (by omega : 2*a < 2^(11-n)) h',
        show 2^n*(2*a)+(2^n-1-(i-2^n)) = 2*2^n*a+(2*2^n-1-i) by
          rw [show 2^n*(2*a)=2*2^n*a by ring];omega]

theorem mirror_low (x : ℕ) (hd : b < d) (hi : i ≤ 1200) :
    read (mirrorWord x d) (d*i+b) = read x (d*(1200-i)+b) := by
  have hp := step (x:=x) (i:=847+i) (a:=0) hd (by decide : 11 ≤ 11)
    (by decide) (by norm_num;omega)
  rw [mirrorWord,Lane.shift,show 847*d+(d*i+b)=d*(2^11*0+(847+i))+b by ring,hp]
  congr 2
  norm_num
  omega

end Polar
end Wits.Gaussian.V14.FitPath.Affine
end

/- V14ChainGallopWideCore -/
section

namespace Wits.Gaussian.V14.FitPath.Affine.Wide
set_option maxHeartbeats 28000000
set_option maxRecDepth 7200
set_option Elab.async false

set_option exponentiation.threshold 270000
noncomputable def pack (f : ℕ → ℕ) (n : ℕ) := run (fun i => f i <<< (128*i)) n

theorem unroll (f : ℕ → ℕ) (n : ℕ) :
    pack f n = ∑ i ∈ Finset.range n, f i * base^i := by
  simp only [pack,←run_eq,Nat.shiftLeft_eq,base,pow_mul]

theorem digits (x j : ℕ) : read x j = x / base^j % base := by
  simp only [read,Nat.shiftRight_eq_div_pow,base,pow_mul]

theorem chunk (x j : ℕ) : read x j = x % base^(j+1) / base^j := by
  rw [digits,pow_succ,Nat.mod_mul_right_div_self]

theorem size {N : ℕ} (f : ℕ → ℕ) (h : ∀ k ∈ Finset.range N, f k < base) :
    (∑ k ∈ Finset.range N, f k * base^k) < base^N := by
  induction N with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ,pow_succ']
    have ha := ih fun k hk => h k (Finset.range_mono n.le_succ hk)
    have hb := h n (Finset.mem_range.mpr n.lt_succ_self)
    exact lt_of_lt_of_le (Nat.add_lt_add_right ha _)
      (by rw [add_comm (base^n),←Nat.succ_mul];exact Nat.mul_le_mul_right _ hb)

theorem extract {N j : ℕ} (f : ℕ → ℕ) (h : ∀ k ∈ Finset.range N, f k < base)
    (hj : j < N) : read (∑ k ∈ Finset.range N, f k * base^k) j = f j := by
  induction N with
  | zero => omega
  | succ n ih =>
    have hp : ∀ k ∈ Finset.range n, f k < base :=
      fun k hk => h k (Finset.range_mono n.le_succ hk)
    rw [Finset.sum_range_succ]
    rcases eq_or_lt_of_le (Nat.le_of_lt_succ hj) with h'|h'
    · subst j
      rw [digits,Nat.add_mul_div_right _ _ (pow_pos (show 0 < base by decide) n),
        Nat.div_eq_of_lt (size f hp),zero_add,
        Nat.mod_eq_of_lt (h n (Finset.mem_range.mpr n.lt_succ_self))]
    rw [←ih hp h',chunk,chunk]
    obtain ⟨d,hd⟩ := pow_dvd_pow base (show j+1 ≤ n from h')
    conv_lhs =>
      rw [hd,mul_comm (base^(j+1)) d,←mul_assoc,Nat.add_mul_mod_self_right]


variable {i n x y m : ℕ}

theorem equal : modulus = base^1203 := by decide +kernel

theorem constant (c : ℕ) : pack (fun _ => c) 1203 = c*ones := by
  have ha (k : ℕ) : pack (fun _ => 1) k * (base-1) + 1 = base^k := by
    induction k with
    | zero => simp [pack,run]
    | succ k ih =>
      rw [unroll,Finset.sum_range_succ,one_mul,←unroll,pow_succ]
      change _ * 340282366920938463463374607431768211455 + 1 = base^k*340282366920938463463374607431768211456
      change _ * 340282366920938463463374607431768211455 + 1 = base^k at ih
      grind
  have hb : ones = pack (fun _ => 1) 1203 := by
    rw [ones,equal,
      ←ha,Nat.add_sub_cancel,Nat.mul_div_cancel _ (by decide : 0 < base-1)]
  rw [hb,unroll,unroll,Finset.mul_sum]
  simp only [one_mul]

theorem bounded (f : ℕ → ℕ) (hf : ∀ i < 1203, f i < base) : pack f 1203 < modulus := by
  rw [unroll,equal]
  exact size f (fun i hi => hf i (Finset.mem_range.mp hi))

theorem unpack (x n : ℕ) : pack (read x) n = x % base^n := by
  induction n with
  | zero => simp [pack,run,Nat.mod_one]
  | succ n ih =>
    rw [pack,run,←pack,ih,pow_succ,Nat.mod_mul,digits,Nat.shiftLeft_eq,
      mul_comm (_ % base),base,pow_mul]

theorem reconstruct (hx : x < modulus) : pack (read x) 1203 = x := by
  rw [unpack,Nat.mod_eq_of_lt]
  exact hx.trans_eq equal

theorem bit (x i : ℕ) : x.testBit (128*i+127) = (read x i).testBit 127 := by
  rw [read,base,Nat.testBit_mod_two_pow,Nat.testBit_shiftRight]
  simp

theorem get (f : ℕ → ℕ) (hf : ∀ i < 1203, f i < base) (hi : i < 1203) :
    read (pack f 1203) i = f i := by
  rw [unroll,extract _ (fun i hi => hf i (Finset.mem_range.mp hi)) hi]

theorem mask_bit (hi : i < 1203) : mask.testBit (128*i+127) = true := by
  rw [bit,mask,←constant,get _ (fun _ _ => by decide) hi]
  exact Nat.testBit_two_pow_self

theorem safe (hx : Small x) (hi : i < 1203) : read x i < top := by
  have he := congrArg (fun n : ℕ => n.testBit (128*i+127)) hx.2
  try dsimp only at he
  rw [Nat.testBit_and,mask_bit hi,Bool.and_true,bit,Nat.zero_testBit,
    Nat.testBit_eq_decide_div_mod_eq,decide_eq_false_iff_not] at he
  have ht : read x i < base := Nat.mod_lt _ (by decide : 0 < base)
  change read x i / 170141183460469231731687303715884105728 % 2 ≠ 1 at he
  change read x i < 340282366920938463463374607431768211456 at ht
  change read x i < 170141183460469231731687303715884105728
  omega

theorem plus (f g : ℕ → ℕ) (n : ℕ) :
    pack (fun i => f i + g i) n = pack f n + pack g n := by
  simp only [unroll,add_mul,Finset.sum_add_distrib]

theorem invert (hx : Small x) :
    mask-x = pack (fun i => top-read x i) 1203 := by
  have he : pack (fun i => top-read x i) 1203 + pack (read x) 1203 = mask := by
    rw [←plus,mask,←constant,unroll,unroll]
    exact Finset.sum_congr rfl (fun j hj =>
      congrArg (fun m => m*base^j) (Nat.sub_add_cancel (safe hx (Finset.mem_range.mp hj)).le))
  rw [reconstruct hx.1] at he
  rw [←he,Nat.add_sub_cancel]

theorem compare (hy : Small y) {f : ℕ → ℕ} (hf : ∀ i < 1203, f i < top)
    (h : test (pack f 1203) y = true) (hi : i < 1203) : read y i ≤ f i := by
  rw [test,beq_iff_eq] at h
  have he := congrArg (fun n : ℕ => n.testBit (128*i+127)) h
  try dsimp only at he
  have hb (k : ℕ) (hk : k < 1203) : top-read y k+f k < base :=
    lt_of_lt_of_le (Nat.add_lt_add_of_le_of_lt (Nat.sub_le _ _) (hf k hk)) (by decide)
  rw [Nat.testBit_and,mask_bit hi,Bool.and_true,bit,invert hy,←plus,get _ hb hi] at he
  have h1 := safe hy hi
  have h2 : top ≤ top-read y i+f i := by
    by_contra! hc
    rw [Nat.testBit_lt_two_pow hc] at he
    contradiction
  omega

theorem le (hx : Small x) (hy : Small y) (h : test x y = true) (hi : i < 1203) :
    read y i ≤ read x i :=
  compare hy (fun _ k => safe hx k) (by rw [reconstruct hx.1];exact h) hi

theorem small (h : limit x m = true) : Small x := by
  rw [limit,decide_eq_true_eq] at h
  exact ⟨h.1,h.2.1⟩

theorem bound (hm : m < 2^127) (h : limit x m = true) (hi : i < 1203) : read x i ≤ m := by
  have hx := small h
  rw [limit,decide_eq_true_eq] at h
  exact compare (f:=fun _ => m) hx (fun _ _ => hm) (by rw [constant];exact h.2.2) hi


theorem reduced (x : ℕ) (hi : i < 1203) : read (x % base^1203) i = read x i := by
  rw [chunk,chunk,Nat.mod_mod_of_dvd _ (pow_dvd_pow base (show i+1 ≤ 1203 from hi))]

theorem add (h : ∀ i < 1203, read x i + read y i < base) (hi : i < 1203) :
    read (x+y) i = read x i + read y i := by
  rw [← reduced _ hi,Nat.add_mod,←unpack x,←unpack y,←plus,reduced _ hi]
  exact get _ h hi

theorem scale (f : ℕ → ℕ) (m n : ℕ) : pack (fun i => m * f i) n = m * pack f n := by
  simp only [unroll,Finset.mul_sum,mul_assoc]

theorem mul (h : ∀ i < 1203, m*read x i < base) (hi : i < 1203) :
    read (m*x) i = m*read x i := by
  rw [← reduced _ hi,← Nat.mul_mod_mod,←unpack x,←scale,reduced _ hi]
  exact get _ h hi

theorem sub (h : ∀ i < 1203, read y i ≤ read x i) (hy : y < modulus) (hi : i < 1203) :
    read (x-y) i = read x i - read y i := by
  let f := fun i => read x i - read y i
  have he : pack f 1203 + pack (read y) 1203 = pack (read x) 1203 := by
    rw [←plus,unroll,unroll]
    exact Finset.sum_congr rfl (fun j hj =>
      congrArg (fun m => m*base^j) (Nat.sub_add_cancel (h j (Finset.mem_range.mp hj))))
  rw [reconstruct hy,unpack] at he
  have hm := Nat.mod_add_div x (base^1203)
  have hx : x-y = pack f 1203 + base^1203*(x/base^1203) := by omega
  rw [hx,←reduced _ hi,Nat.add_mul_mod_self_left,reduced _ hi]
  exact get f (fun k _ => lt_of_le_of_lt (Nat.sub_le _ _) (Nat.mod_lt _ (by decide))) hi

theorem shift (x k i : ℕ) : read (x >>> (128*k)) i = read x (k+i) := by
  rw [read,read,mul_add,Nat.shiftRight_add]

theorem lift (x k i : ℕ) : read (x <<< (128*k)) (k+i) = read x i := by
  rw [digits,digits,Nat.shiftLeft_eq,base,pow_mul,pow_add,mul_comm x,
    Nat.mul_div_mul_left _ _ (pow_pos (by decide) _)]

theorem blank {k : ℕ} (x : ℕ) (hi : i < k) : read (x <<< (128*k)) i = 0 := by
  rw [chunk,Nat.shiftLeft_eq,base,pow_mul,
    Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_right (pow_dvd_pow _ hi) _),Nat.zero_div]

theorem same (hm : m < base) (hi : i < 1203) : read (m*ones) i = m := by
  rw [←constant,get _ (fun _ _ => hm) hi]


theorem cast (x : ℕ) (hi : i < 1203) : read (x % modulus) i = read x i := by
  rw [equal,reduced _ hi]

end Wits.Gaussian.V14.FitPath.Affine.Wide
end

/- V14ChainGallopWideSelect -/
section

namespace Wits.Gaussian.V14.FitPath.Affine.Wide
set_option maxHeartbeats 28000000
set_option maxRecDepth 7200
set_option Elab.async false

set_option exponentiation.threshold 270000
variable {x y i : ℕ}

theorem and_read (x y i : ℕ) :
    read (x &&& y) i = (read x i &&& read y i) := by
  simp only [read,base,Nat.shiftRight_and_distrib,Nat.and_mod_two_pow]

theorem xor_read (x y i : ℕ) :
    read (x ^^^ y) i = (read x i ^^^ read y i) := by
  simp only [read,base,Nat.shiftRight_xor_distrib,Nat.xor_mod_two_pow]

theorem sign_read (hx : ∀ j < 1203, read x j < 2^127)
    (hy : ∀ j < 1203, read y j < 2^127) (hi : i < 1203) :
    read (sign x y) i = if read x i ≤ read y i then 1 else 0 := by
  have hsum (j : ℕ) (hj : j < 1203) :
      read (mask + y % modulus) j = top + read y j := by
    rw [add _ hj,mask,same (by decide) hj,cast _ hj]
    intro k hk
    rw [mask,same (by decide) hk,cast _ hk]
    exact Nat.add_lt_add_of_le_of_lt (le_refl top) (hy k hk)
  have hsub (j : ℕ) (hj : j < 1203) :
      read (x % modulus) j ≤ read (mask + y % modulus) j := by
    rw [hsum _ hj,cast _ hj]
    exact (hx j hj).le.trans (Nat.le_add_right _ _)
  have hbits (u : ℕ) : read ((u >>> 127) &&& ones) i = read u i / 2^127 := by
    rw [and_read,← one_mul ones,same (by decide) hi,show (1:ℕ) = 2^1-1 by decide,
      Nat.and_two_pow_sub_one_eq_mod,read,read,← Nat.shiftRight_add,add_comm 127,
      Nat.shiftRight_add,Nat.mod_mod_of_dvd _ (by decide : (2:ℕ)^1 ∣ base),
      Nat.shiftRight_eq_div_pow _ 127,show base = 2^127 * 2^1 by decide,
      Nat.mod_mul_right_div_self]
  rw [sign,hbits,sub hsub (Nat.mod_lt _ (by decide +kernel)) hi,hsum _ hi,cast _ hi,top]
  have ha := hx i hi
  have hb := hy i hi
  split <;> omega

theorem select_read (hx : ∀ j < 1203, read x j < 2^127)
    (hy : ∀ j < 1203, read y j < 2^127) (hi : i < 1203) :
    read (select x y) i = if read x i ≤ read y i then read x i ^^^ read y i else 0 := by
  have hm (j : ℕ) (hj : j < 1203) : (base-1)*read (sign x y) j < base := by
    rw [sign_read hx hy hj]
    split <;> simp only [mul_zero,mul_one] <;> decide
  have hh (u : ℕ) : read u i < 2^128 := Nat.mod_lt _ (by decide : 0 < 2^128)
  rw [select,and_read,mul hm hi,sign_read hx hy hi,xor_read]
  split
  · rw [mul_one,base,Nat.and_two_pow_sub_one_eq_mod,
      Nat.mod_eq_of_lt (Nat.xor_lt_two_pow (hh x) (hh y))]
  rw [mul_zero,Nat.and_zero]

theorem minimal (hx : ∀ j < 1203, read x j < 2^127)
    (hy : ∀ j < 1203, read y j < 2^127) (hi : i < 1203) :
    read (minimum x y) i = min (read x i) (read y i) := by
  rw [minimum,xor_read,select_read hx hy hi]
  split
  · rename_i h
    rw [min_eq_left h,Nat.xor_comm (read x i),← Nat.xor_assoc,Nat.xor_self,Nat.zero_xor]
  rename_i h
  rw [min_eq_right (le_of_not_ge h),Nat.xor_zero]

theorem maximal (hx : ∀ j < 1203, read x j < 2^127)
    (hy : ∀ j < 1203, read y j < 2^127) (hi : i < 1203) :
    read (maximum x y) i = max (read x i) (read y i) := by
  rw [maximum,xor_read,select_read hx hy hi]
  split
  · rename_i h
    rw [max_eq_right h,← Nat.xor_assoc,Nat.xor_self,Nat.zero_xor]
  rename_i h
  rw [max_eq_left (le_of_not_ge h),Nat.xor_zero]

end Wits.Gaussian.V14.FitPath.Affine.Wide
end

/- V14ChainGallopWideSpread -/
section

namespace Wits.Gaussian.V14.FitPath.Affine.Wide
set_option maxHeartbeats 28000000
set_option maxRecDepth 7200
set_option Elab.async false

set_option exponentiation.threshold 270000

theorem before (x a b h : ℕ) (hb : b < h)
    (h0 : ∀ c < a, Pool.read x (2*(2*h)*c+2*h+(h+b)) = 0) :
    Pool.read (x <<< (64*h)) (2*h*(2*a)+b) = 0 := by
  cases a with
  | zero =>
    rw [mul_zero,mul_zero,zero_add,Lane.blank _ hb]
  | succ a =>
    rw [show 2*h*(2*(a+1))+b = h+(2*(2*h)*a+2*h+(h+b)) by ring,
        Lane.lift,h0 a (by omega)]

theorem seed (x h i : ℕ) (hi : i < h) :
    Pool.read (x % (1 <<< (64*h))) i = Pool.read x i ∧
    Pool.read (x % (1 <<< (64*h))) (h+i) = 0 := by
  rw [Nat.shiftLeft_eq,one_mul,pow_mul]
  change Pool.read (x % Pool.base^h) i = _ ∧ Pool.read (x % Pool.base^h) (h+i) = _
  constructor
  · rw [Pool.chunk,Pool.chunk,Nat.mod_mod_of_dvd _ (pow_dvd_pow Pool.base hi)]
  · have hh := Nat.mod_lt x (pow_pos (by decide : 0 < Pool.base) h)
    have hu : x % Pool.base^h < Pool.base^(h+i) :=
      hh.trans_le (Nat.pow_le_pow_right (by decide) (by omega))
    rw [Pool.digits,Nat.div_eq_of_lt hu,Nat.zero_mod]

theorem step {x y n h : ℕ}
    (old : ∀ a < 2^n, ∀ b < 2*h,
      Pool.read y (2*(2*h)*a+b) = Pool.read x (2*h*a+b) ∧
      Pool.read y (2*(2*h)*a+2*h+b) = 0) (a : ℕ) (ha : a < 2^(n+1)) (b : ℕ) (hb : b < h) :
    let z := (y ||| (y <<< (64*h))) &&& weave h (n+1)
    Pool.read z (2*h*a+b) = Pool.read x (h*a+b) ∧
    Pool.read z (2*h*a+h+b) = 0 := by
  try dsimp only
  have hu (w k : ℕ) : Pool.read w k < 2^64 := Nat.mod_lt _ (by decide : 0 < 2^64)
  have hm := weave_read hb (n+1) a
  rw [narrow_and,narrow_and,hm.2,Nat.and_zero,hm.1,if_pos ha,
    Pool.base,Nat.and_two_pow_sub_one_eq_mod,
    Nat.mod_eq_of_lt (hu _ _)]
  refine ⟨?_,rfl⟩
  rw [narrow_or]
  rw [pow_succ] at ha
  obtain ⟨q,hq,hcase⟩ : ∃ q < 2^n, a = 2*q ∨ a = 2*q+1 :=
    ⟨a/2,by omega,by omega⟩
  rcases hcase with rfl|rfl
  · have hz := before y q b h hb
      (fun c hc => (old c (hc.trans hq) (h+b) (by omega)).2)
    rw [hz,Nat.or_zero,show 2*h*(2*q)+b = 2*(2*h)*q+b by ring,
        (old q hq b (by omega)).1,show h*(2*q)+b = 2*h*q+b by ring]
  · have ht : Pool.read y (2*h*(2*q+1)+b) = 0 := by
      rw [show 2*h*(2*q+1)+b = 2*(2*h)*q+2*h+b by ring,
          (old q hq b (by omega)).2]
    rw [ht,Nat.zero_or,
        show 2*h*(2*q+1)+b = h+(2*(2*h)*q+(h+b)) by ring,
        Lane.lift,(old q hq (h+b) (by omega)).1,
        show h*(2*q+1)+b = 2*h*q+(h+b) by ring]

theorem spreading (x n : ℕ) (hn : n ≤ 11) :
    ∀ a < 2^n, ∀ b < 2^(11-n),
      Pool.read (spread x n) (2*2^(11-n)*a+b) = Pool.read x (2^(11-n)*a+b) ∧
      Pool.read (spread x n) (2*2^(11-n)*a+2^(11-n)+b) = 0 := by
  induction n with
  | zero =>
    intro a ha b hb
    have he : a = 0 := by omega
    rw [he,mul_zero,mul_zero,zero_add,zero_add,spread]
    exact seed x 2048 b hb
  | succ n ih =>
    specialize ih (by omega)
    rw [show 11-n=10-n+1 by omega,pow_succ'] at ih
    rw [show 11-(n+1) = 10-n by omega,spread]
    exact step ih

end Wits.Gaussian.V14.FitPath.Affine.Wide
end

/- V14ChainGallopWideCalc -/
section

namespace Wits.Gaussian.V14.FitPath.Affine.Wide
set_option maxHeartbeats 28000000
set_option maxRecDepth 7200
set_option Elab.async false

set_option exponentiation.threshold 270000

theorem pair (x i : ℕ) :
    read x i = Pool.read x (2*i) + Pool.base * Pool.read x (2*i+1) := by
  rw [read,Pool.read,Pool.read,
    show 64*(2*i+1) = 128*i+64 by ring,
    show 64*(2*i) = 128*i by ring,Nat.shiftRight_add,Nat.shiftRight_eq_div_pow _ 64,
    show base = Pool.base * Pool.base by decide,Pool.base,Nat.mod_mul]

theorem expanded (x i : ℕ) (hi : i < 1203) :
    read (expand x) i = Pool.read x i := by
  have hh := spreading x 11 (by decide) i (by omega) 0 (by decide)
  simp only [Nat.sub_self,pow_zero,mul_one,one_mul,add_zero] at hh
  rw [expand,pair,hh.1,hh.2,mul_zero,add_zero]

end Wits.Gaussian.V14.FitPath.Affine.Wide
end

/- V14ChainGallopPWords -/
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


theorem pow_eq (n : ℕ) : 1 <<< (128*n) = Wide.base^n := by
  rw [Nat.shiftLeft_eq,one_mul,pow_mul,Wide.base]

theorem cutoff (x n i : ℕ) :
    Wide.read (x % (1 <<< (128*n))) i = if i < n then Wide.read x i else 0 := by
  rw [pow_eq]
  split
  · rename_i hi
    rw [Wide.chunk,Wide.chunk,Nat.mod_mod_of_dvd _ (pow_dvd_pow _ hi)]
  rename_i hi
  rw [Wide.digits,Nat.div_eq_of_lt (lt_of_lt_of_le
    (Nat.mod_lt x (pow_pos (by decide) n)) (Nat.pow_le_pow_right (by decide) (le_of_not_gt hi))),
    Nat.zero_mod]

theorem free_read (x i : ℕ) :
    Wide.read (free x) i = if i ≤ 1200 then Wide.read x i else 0 := by
  rw [free,cutoff];split_ifs <;> omega

theorem digit_read (h : x < Wide.base) (i j : ℕ) :
    Wide.read (digit x j) i = if i = j then x else 0 := by
  unfold digit
  rcases lt_trichotomy i j with hi|rfl|hi
  · rw [Wide.blank _ hi,if_neg hi.ne]
  · rw [if_pos rfl]
    have hs := Wide.lift x i 0
    rw [Nat.add_zero,Wide.digits x,pow_zero,Nat.div_one,Nat.mod_eq_of_lt h] at hs
    exact hs
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le hi.le
  have hd : 0 < d := by omega
  rw [Wide.lift,Wide.digits,Nat.div_eq_of_lt (h.trans_le
    (by simpa only [pow_one] using Nat.pow_le_pow_right (by decide : 0 < Wide.base) hd)),Nat.zero_mod,
    if_neg (by omega)]

theorem or_read (x y i : ℕ) :
    Wide.read (x ||| y) i = (Wide.read x i ||| Wide.read y i) := by
  simp only [Wide.read,Wide.base,Nat.shiftRight_or_distrib,Nat.or_mod_two_pow]

theorem any_digit (x i : ℕ) : Wide.read x i < Wide.base := Nat.mod_lt _ (by decide)

def source (i : ℕ) := if i=1201 then 700 else if i=1202 then 763 else i

theorem source_le (hi : i < 1203) : source i ≤ 1200 := by
  unfold source;split_ifs <;> omega

theorem source_base (hi : i ≤ 1200) : source i = i := by
  unfold source;split_ifs <;> omega

theorem addRows_read (x : ℕ) (hi : i < 1203) :
    Wide.read (addRows x) i = Wide.read x (source i) := by
  rw [addRows,or_read,or_read,free_read,
    digit_read (any_digit ..),digit_read (any_digit ..),source]
  split_ifs <;> first | omega | simp

theorem shifted_read (v j : ℕ) (hx : x < Wide.base) :
    Wide.read (shifted v j x) i = if i=j then x else Wide.read v i := by
  rw [shifted,Wide.xor_read,digit_read (Nat.xor_lt_two_pow (any_digit v j) hx)]
  split
  · rename_i h
    subst i
    rw [←Nat.xor_assoc,Nat.xor_self,Nat.zero_xor]
  rw [Nat.xor_zero]


theorem adjusted_read (v r i : ℕ) :
    Wide.read (adjusted v r) i = Wide.read v (zone i r) := by
  unfold adjusted
  split
  · rw [zone]
    split_ifs <;> omega
  split
  · rw [switchTwo,shifted_read _ _ (any_digit ..),zone]
    split_ifs <;> omega
  rw [switchOne,shifted_read _ _ (any_digit ..),switchTwo,
    shifted_read _ _ (any_digit ..),shifted_read _ _ (any_digit ..),zone]
  split_ifs <;> omega

theorem free_invert (x i : ℕ) :
    Wide.read (invert x) i = if i ≤ 1200 then Wide.read (mirrorWord x 2) i else 0 :=
  free_read _ _

end Polar
end Wits.Gaussian.V14.FitPath.Affine
end

/- V14ChainGallopPShape -/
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


theorem reflected (x : ℕ) (hi : i ≤ 1200) :
    Wide.read (invert x) i = Wide.read x (1200-i) := by
  have h0 := mirror_low x (by decide : 0 < (2:ℕ)) hi
  simp only [add_zero] at h0
  rw [free_invert,if_pos hi,Wide.pair,Wide.pair x,h0,
      mirror_low _ (by decide : 1 < (2:ℕ)) hi]

def Flat (x m : ℕ) := ∀ i < 1203, Wide.read x i ≤ m

theorem tall (h : x ≤ 10^37) : x < Wide.base := lt_of_le_of_lt h (by decide)
theorem low (h : x ≤ 10^37) : x < 2^127 := lt_of_le_of_lt h (by decide)

theorem Flat.small (hx : Flat x A) (h : A ≤ 10^37) : ∀ i < 1203, Wide.read x i < 2^127 :=
  fun i hi => low ((hx i hi).trans h)

theorem Flat.fixed (hx : x ≤ 10^37) : Flat (fixed x) x :=
  fun _ hi => le_of_eq (Wide.same (tall hx) hi)

theorem Flat.mirror (hx : Flat x A) : Flat (invert x) A := by
  intro j _
  by_cases h : j ≤ 1200
  · rw [reflected _ h]; exact hx _ (by omega)
  rw [free_invert,if_neg h]
  exact Nat.zero_le _

theorem Flat.padded (hx : Flat x A) : Flat (addRows x) A := by
  intro j hj
  rw [addRows_read _ hj]
  exact hx _ ((source_le hj).trans_lt (by decide))

theorem Flat.adjust (hx : Flat x A) (r : ℕ) : Flat (adjusted x r) A := by
  intro j hj
  rw [adjusted_read]
  exact hx _ (by unfold zone;split_ifs <;> omega)

theorem Flat.shadowed (hx : Flat x A) : Flat (shadow x) A := hx.adjust 42

theorem Flat.sum_eq (hx : Flat x A) (hy : Flat y B) (hc : A+B ≤ 10^37) (hi : i < 1203) :
    Wide.read (x+y) i = Wide.read x i + Wide.read y i :=
  Wide.add (fun j hj => tall ((Nat.add_le_add (hx j hj) (hy j hj)).trans hc)) hi

theorem Flat.plus (hx : Flat x A) (hy : Flat y B) (h : A+B ≤ D) (hc : D ≤ 10^37) :
    Flat (x+y) D := by
  intro j hj
  rw [hx.sum_eq hy (h.trans hc) hj]
  exact (Nat.add_le_add (hx _ hj) (hy _ hj)).trans h

theorem Flat.prod_eq (hx : Flat x A) (hc : m*A ≤ 10^37) (hi : i < 1203) :
    Wide.read (m*x) i = m*Wide.read x i :=
  Wide.mul (fun j hj => tall ((Nat.mul_le_mul_left _ (hx j hj)).trans hc)) hi

theorem Flat.scaled (hx : Flat x A) (h : m*A ≤ D) (hc : D ≤ 10^37) :
    Flat (m*x) D := by
  intro j hj
  rw [hx.prod_eq (h.trans hc) hj]
  exact (Nat.mul_le_mul_left _ (hx _ hj)).trans h

theorem Flat.min_eq (hx : Flat x A) (hy : Flat y A) (hc : A ≤ 10^37) (hi : i < 1203) :
    Wide.read (Wide.minimum x y) i = min (Wide.read x i) (Wide.read y i) :=
  Wide.minimal (hx.small hc) (hy.small hc) hi

theorem Flat.minimum (hx : Flat x A) (hy : Flat y A) (hc : A ≤ 10^37) :
    Flat (Wide.minimum x y) A := by
  intro j hj
  rw [hx.min_eq hy hc hj]
  exact min_le_of_left_le (hx _ hj)

theorem Flat.weaken (hx : Flat x A) (h : A ≤ B) : Flat x B :=
  fun j hj => (hx j hj).trans h

theorem floor_bound {f : ℕ → ℕ} (h : ∀ j ≤ n, Flat (f j) A) (hc : A ≤ 10^37) :
    Flat (floorPage f n) A := by
  induction n with
  | zero => rw [floorPage];exact h 0 le_rfl
  | succ n ih =>
    rw [floorPage]
    exact (ih fun j hj => h j (by omega)).minimum (h _ le_rfl) hc

theorem floor_le {f : ℕ → ℕ} (h : ∀ j ≤ n, Flat (f j) A) (hc : A ≤ 10^37)
    (hi : i < 1203) (hk : k ≤ n) : Wide.read (floorPage f n) i ≤ Wide.read (f k) i := by
  induction n with
  | zero => rw [floorPage,show k=0 by omega]
  | succ n ih =>
    have hh (j : ℕ) (hj : j ≤ n) := h j (by omega)
    rw [floorPage,(floor_bound hh hc).min_eq (h _ le_rfl) hc hi]
    rcases eq_or_lt_of_le hk with rfl | ht
    · exact min_le_right ..
    exact min_le_of_left_le (ih hh (by omega))

theorem four {f : ℕ → ℕ} (h : ∀ j < 4, Flat (f j) A) (hc : A ≤ 10^37) :
    Flat (sides f) A :=
  ((h 0 (by decide)).minimum (h 1 (by decide)) hc).minimum
    ((h 2 (by decide)).minimum (h 3 (by decide)) hc) hc

theorem four_le {f : ℕ → ℕ} (h : ∀ j < 4, Flat (f j) A) (hc : A ≤ 10^37)
    (hi : i < 1203) (k : Fin 4) : Wide.read (sides f) i ≤ Wide.read (f k.val) i := by
  have h0 := h 0 (by decide)
  have h1 := h 1 (by decide)
  have h2 := h 2 (by decide)
  have h3 := h 3 (by decide)
  rw [sides,(h0.minimum h1 hc).min_eq (h2.minimum h3 hc) hc hi,
    h0.min_eq h1 hc hi,h2.min_eq h3 hc hi]
  fin_cases k <;> dsimp only <;> omega

end Polar
end Wits.Gaussian.V14.FitPath.Affine
end

