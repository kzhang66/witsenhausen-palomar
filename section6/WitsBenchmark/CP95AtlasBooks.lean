/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.CP95AtlasCore
public import WitsBenchmark.WarmReplayGeoSeed

@[expose] public section

-- V14NewAtlasBase 1dc63d4b824f25308b67605ff5f6827e8dc3da3b6ed90603b5da83842c2fd681
section
section
open MeasureTheory ProbabilityTheory Set
noncomputable section
namespace Wits.Gaussian.V14.Geo.Opening.IntegerFront.ConeLaw.Next.Each.Sharp
open Parameters Local Local.Low TableBound Real Trace Packet Central OuterTrial.Calc FrontObs
set_option maxHeartbeats 40000000
set_option maxRecDepth 36000
set_option Elab.async false

variable {w a b j₀ j₁ l n t k i j u : ℕ} {p : Parameters} {x y : ℝ}

def packed (w n : ℕ) : ℝ := (wordAt w n:ℝ)/1000000
def Sufficient (w t k : ℕ) := ∀ n, n ≤ 80 → packed w n ≤ certLine t k n
def ticket (W N i : ℕ) := (W >>> (80*(i%N))) % 2^80

theorem secure {W N : ℕ} (hn : 0 < N)
    (h : ∀ i : Fin N, ticketOK (ticket W N i.val) = true) : Locks (ticket W N) := by
  intro i
  simpa only [ticket,Nat.mod_mod] using h ⟨i%N,Nat.mod_lt i hn⟩

def verify (P : ℕ → ℕ) (w H A k K m q : ℕ) :=
  decide (H ≤ 319 ∧ A ≤ 319 ∧ K ≤ 95 ∧
    ValidNodes w ∧ admitsNodes w (lowWord (5*H+1000))) &&
  walk P w H A k K m 0 q

theorem accept {P : ℕ → ℕ} {h a k₀ k₁ : ℕ} (hs : Locks P)
    (ht : t+120 ∈ Icc h a) (hk : k ∈ Icc k₀ k₁) (m q : ℕ)
    (hv : verify P w h a k₀ k₁ m q = true) : Sufficient w t k := by
  intro n hn
  rw [verify,Bool.and_eq_true,decide_eq_true_eq] at hv
  obtain ⟨⟨hh,ha,hk',hw,hc⟩,hr⟩ := hv
  have ht' : (t:ℝ)+120 ∈ Icc (h:ℝ) a :=
    ⟨by exact_mod_cast ht.1,by exact_mod_cast ht.2⟩
  have hk'' : (k:ℝ) ∈ Icc (k₀:ℝ) k₁ :=
    ⟨by exact_mod_cast hk.1,by exact_mod_cast hk.2⟩
  exact cert_bound (node_ceiling ht'.1 (terminal_fit hw hh hc (by omega : n < 81)))
    (fun _ hd => walk_valid sheetThrough16 hs hw ht' hk'' ha hk' (by omega : n < 81) (Nat.zero_le _) hd hr)

def cell (w a b n : ℕ) := wordAt w n * law a b n
def total (w a b : ℕ) :=
  977*cell w a b 0 + 2000*fold (fun k => cell w a b (k+1)) 79

theorem total_floor (hp : p.σ=5) (ha : 0 < a) (hb : 0 < b)
    (hx : x ∈ Icc (pt a) (pt b)) (hy : y ∈ Icc (pt a) (pt b)) (w : ℕ) :
    (total w a b:ℝ)*29999/60000000000000000000000-0.0001 ≤
      lowerTable p x y (packed w) := by
  have he (n : ℕ) : (cell w a b n:ℝ)*29999/30000000000000000000 ≤
      packed w n * (fullWeight*minRatio p x y n) := by
    have h := mul_le_mul_of_nonneg_left (uniform_law hp ha hb hx hy n)
      (Nat.cast_nonneg (α:=ℝ) (wordAt w n))
    rw [packed,cell,Nat.cast_mul,fullWeight]
    linarith only [h]
  have h0 := he 0
  have hs : ((fold (fun k => cell w a b (k+1)) 79:ℕ):ℝ)*29999/30000000000000000000 ≤
      ∑ k ∈ Finset.range 79, packed w (k+1)*(fullWeight*minRatio p x y (k+1)) := by
    rw [fold_eq,Nat.cast_sum,Finset.sum_mul,Finset.sum_div]
    exact Finset.sum_le_sum fun k _ => he (k+1)
  have h80 := uniform_law hp ha hb hx hy 80
  have hz : 0 ≤ minRatio p x y 80 := le_trans (by positivity) h80
  have hlast : 0 ≤ packed w 80 * (fullWeight/2*minRatio p x y 80) := by
    have hw : 0 ≤ fullWeight := by unfold fullWeight; norm_num
    rw [packed]
    positivity
  rw [lowerTable,total,Nat.cast_add,Nat.cast_mul,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_ofNat]
  linarith only [h0,hs,hlast]

def totalTest (w a b u : ℕ) :=
  (10*u+6002)*60000000000000000000000 < total w a b * 29999 * 10000000
instance (w a b u : ℕ) : Decidable (totalTest w a b u) := by unfold totalTest; infer_instance

theorem collect_total {i j t k u : ℕ} (hp : p.σ=5) (ha : 0 < a) (hb : 0 < b)
    (hx : rLeft ((i:ℝ)+40) j ∈ Icc (pt a) (pt b)) (hy : rRight ((i:ℝ)+40) j ∈ Icc (pt a) (pt b))
    (hd : testDebit p ((i:ℝ)+40) j ≤ (u:ℝ)/1000000)
    (hs : totalTest w a b u) (hf : Sufficient w t k) :
    costCheck p i j t k := by
  have h1 := total_floor hp ha hb hx hy w
  have h2 : lowerTable p (rLeft ((i:ℝ)+40) j) (rRight ((i:ℝ)+40) j) (packed w) ≤
      lowerTable p (rLeft ((i:ℝ)+40) j) (rRight ((i:ℝ)+40) j) (certLine t k) :=
    lowerTable_mono hf
  have h3 : 0 ≤ press p ((i:ℝ)+40) j t k 1 := le_max_left _ _
  unfold totalTest at hs
  have hz := Nat.cast_lt (α:=ℝ) |>.mpr hs
  push_cast at hz
  refine ⟨1,by norm_num,?_⟩
  unfold tableDelta
  linarith only [h1,h2,h3,hz,hd]

end Wits.Gaussian.V14.Geo.Opening.IntegerFront.ConeLaw.Next.Each.Sharp
end
end

section
open MeasureTheory ProbabilityTheory Set
noncomputable section
namespace Wits.Gaussian.V14.Geo.Opening.IntegerFront.ConeLaw.Next.Each.Sharp
open Parameters Local Local.Low TableBound Real Trace Packet Central OuterTrial.Calc FrontObs
set_option maxHeartbeats 40000000
set_option maxRecDepth 36000
set_option Elab.async false
variable {p : Parameters} {i j n m s b d D k t T K : ℕ}

def lagFee (i n : ℕ) := 42*(n+1)*width40 (4*i-4*(n+1)) (4*i-4*n)
def priorTest (i b m s : ℕ) :=
  (m+1000000000)*qUpper40 (4*i+b) ≤ 1000000000*qLower40 (4*i-108) ∧
  fold (lagFee i) 27 + s*qUpper40 (4*i+b) ≤ s*qLower40 (4*i-108)
instance (i b m s : ℕ) : Decidable (priorTest i b m s) := by unfold priorTest; infer_instance

theorem lag_point (hi : 40 ≤ i) (hn : n ≤ 27) :
    ((4*i-4*n:ℕ):ℝ)/40 = (i:ℝ)/10 - lag n := by
  rw [Nat.cast_sub (by omega : 4*n ≤ 4*i)]
  unfold lag
  push_cast
  ring

theorem lag_price (hp : p.σ=5) (hi : 40 ≤ i) (hu : i ≤ 113) (hn : n ∈ Finset.range 27) :
    (10000:ℝ)*prec*(stepShift n *
      (tail p (i/10-lag (n+1))-tail p (i/10-lag n))) ≤ lagFee i n := by
  have ht := Finset.mem_range.mp hn
  have hw := width_real hp tails_verified
    (show 4*i-4*(n+1) ≤ 4*i-4*n by omega) (by omega)
  rw [lag_point hi (show n+1 ≤ 27 by omega),lag_point hi ht.le] at hw
  have he : (10000:ℝ)*stepShift n = ((42*(n+1):ℕ):ℝ) := by
    unfold stepShift lag
    push_cast
    ring
  rw [lagFee,Nat.cast_mul,← he]
  refine le_trans (le_of_eq (by ring)) (mul_le_mul_of_nonneg_left hw.2 ?_)
  rw [he]
  positivity

theorem prior_bound (hp : p.σ=5) (hi : 40 ≤ i) (hu : i ≤ 113) (hb : b ≤ 167)
    (hj : b ≤ j) (ht : priorTest i b m s) :
    (m:ℝ)/1000000000 ≤ M₀ p (i/10) (j/40) ∧ meanShift p (i/10) (j/40) ≤ (s:ℝ)/10000 := by
  have hl := (source_box hp tails_verified (show 4*i-108 ≤ 624 by omega)).1
  have hr := (source_box hp tails_verified (show 4*i+b ≤ 624 by omega)).2
  rw [show ((4*i-108:ℕ):ℝ)/40 = i/10-2.7 by
    rw [Nat.cast_sub (by omega : 108 ≤ 4*i)];push_cast;ring] at hl
  rw [show ((4*i+b:ℕ):ℝ)/40 = i/10+b/40 by push_cast;ring] at hr
  have hx : (prec:ℝ)*tail p (i/10+j/40) ≤ qUpper40 (4*i+b) := by
    refine le_trans (mul_le_mul_of_nonneg_left (measureReal_mono (Ioi_subset_Ioi ?_)) precision_pos.le) hr
    exact add_le_add le_rfl (div_le_div_of_nonneg_right (Nat.cast_le.mpr hj) (by norm_num))
  have hd := tpos p ((i:ℝ)/10+j/40)
  constructor
  · have hm := Nat.cast_le (α:=ℝ) |>.mpr ht.1
    rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_add,Nat.cast_ofNat] at hm
    unfold M₀
    rw [div_le_div_iff₀ (by norm_num) hd]
    apply le_of_mul_le_mul_left _ precision_pos
    linarith only [hl,hx,hm,mul_le_mul_of_nonneg_left hx (Nat.cast_nonneg (α:=ℝ) m)]
  have hm := Nat.cast_le (α:=ℝ) |>.mpr ht.2
  rw [Nat.cast_add,Nat.cast_mul,Nat.cast_mul] at hm
  have hs : (10000:ℝ)*prec*(∑ n ∈ Finset.range 27, stepShift n *
      (tail p (i/10-lag (n+1))-tail p (i/10-lag n))) ≤ fold (lagFee i) 27 := by
    rw [fold_eq,Nat.cast_sum,Finset.mul_sum]
    exact Finset.sum_le_sum fun n hn => lag_price hp hi hu hn
  have hw := M₀_pos p ((i:ℝ)/10) (by positivity : 0 ≤ (j:ℝ)/40)
  rw [meanShift,div_le_div_iff₀ (mul_pos hw hd) (by norm_num),M₀,div_mul_cancel₀ _ hd.ne']
  apply le_of_mul_le_mul_left _ precision_pos
  linarith only [hm,hs,mul_le_mul_of_nonneg_left hx (Nat.cast_nonneg (α:=ℝ) s),
    mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg (α:=ℝ) s)]

def reach (s D : ℕ) := (250*(D+2)+s+99)/100
def rebate (m s d D K T : ℕ) :=
  m*((2500*d-17500)^2*(overlapCode (reach s D) T*1000000000-T*tailBound d)-
    T*(K+1)*10^23)/10^26

theorem press_lower (hp : p.σ=5) (hi : 40 ≤ i) (hu : i ≤ 113) (hb : b ≤ 167)
    (hj : b ≤ j) (ht : priorTest i b m s) (hd : 126 ≤ d) (hl : d ≤ j+t) (hr : j+t ≤ D)
    (hk : k ≤ K) (hs : reach s D ≤ 1000) (hT : 0 < T) :
    (rebate m s d D K T:ℝ) ≤ (tableBase:ℝ)*press p i j t k ((T:ℝ)/1000000000) := by
  obtain ⟨hm,hshift⟩ := prior_bound hp hi hu hb hj ht
  have hlo : (d:ℝ) ≤ j+t := by exact_mod_cast hl
  have hup : (j:ℝ)+t ≤ D := by exact_mod_cast hr
  have hreach : (j+t+2:ℝ)/40+meanShift p (i/10) (j/40) ≤ (reach s D:ℝ)/100 := by
    have h : 250*(D+2)+s ≤ 100*reach s D := by unfold reach;omega
    have hv := Nat.cast_le (α:=ℝ) |>.mpr h
    push_cast at hv
    linarith only [hshift,hup,hv]
  have ht' := exit_tail hd (div_le_div_of_nonneg_right hlo (by norm_num : (0:ℝ) ≤ 40))
  have ho := overlap_code sheetThrough16 hs hT
  have hn := shift_nn p ((i:ℝ)/10) (by positivity : 0 ≤ (j:ℝ)/40)
  have hx := overlap_decreases (by positivity : (0:ℝ)<T/1000000000)
    (add_nonneg (by positivity) hn) hreach
  have hg : ((2500*d-17500:ℕ):ℝ) ≤ 100000*max ((j+t:ℝ)/40-0.175) 0 := by
    rw [Nat.cast_sub (by omega : 17500 ≤ 2500*d)]
    push_cast
    linarith only [hlo,le_max_left ((j+t:ℝ)/40-0.175) 0]
  refine press_round (u:=overlapCode (reach s D) T*1000000000) (v:=T*tailBound d)
    (F:=T*(K+1)*10^23) hm hg ?_ ?_
  · have hp' : (prec:ℝ) = 10^15 := by norm_num [prec]
    rw [hp'] at ho ht'
    rw [Nat.cast_mul,Nat.cast_ofNat,Nat.cast_mul]
    linarith only [ho,hx,mul_le_mul_of_nonneg_left ht' (Nat.cast_nonneg (α:=ℝ) T)]
  push_cast
  linarith only [mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hk) (Nat.cast_nonneg (α:=ℝ) T)]

end Wits.Gaussian.V14.Geo.Opening.IntegerFront.ConeLaw.Next.Each.Sharp
end
end

section
open MeasureTheory ProbabilityTheory Set
noncomputable section
namespace Wits.Gaussian.V14.Geo.Opening.IntegerFront.ConeLaw.Next.Each.Sharp
open Parameters Local Local.Low TableBound Real Trace Packet Central OuterTrial.Calc FrontObs
set_option maxHeartbeats 40000000
set_option maxRecDepth 36000
set_option Elab.async false
variable {p : Parameters} {w a b i j l n m s j₀ j₁ d D k t T K u : ℕ}

def giftTest (w a b u m s d D K T : ℕ) :=
  126 ≤ d ∧ reach s D ≤ 1000 ∧ 0 < T ∧
  (10*u+6002)*6000000000000000 < total w a b*29999 + rebate m s d D K T*600000
instance (w a b u m s d D K T : ℕ) : Decidable (giftTest w a b u m s d D K T) := by
  unfold giftTest
  infer_instance

theorem collect_bonus (hp : p.σ=5) (hi : i < 74) (ha : 0 < a) (hb : 0 < b)
    (hx : rLeft ((i:ℝ)+40) j ∈ Icc (pt a) (pt b))
    (hy : rRight ((i:ℝ)+40) j ∈ Icc (pt a) (pt b))
    (hd : testDebit p ((i:ℝ)+40) j ≤ (u:ℝ)/1000000)
    (hu : j₀ ≤ 167) (hj : j₀ ≤ j) (ht : priorTest (i+40) j₀ m s)
    (hl : d ≤ j+t) (hr : j+t ≤ D) (hk : k ≤ K)
    (hs : giftTest w a b u m s d D K T) (hf : Sufficient w t k) :
    costCheck p i j t k := by
  have h1 := total_floor hp ha hb hx hy w
  have h2 : lowerTable p (rLeft ((i:ℝ)+40) j) (rRight ((i:ℝ)+40) j) (packed w) ≤
      lowerTable p (rLeft ((i:ℝ)+40) j) (rRight ((i:ℝ)+40) j) (certLine t k) :=
    lowerTable_mono hf
  obtain ⟨hd',ho,hT,hc⟩ := hs
  have h3 := press_lower hp (by omega : 40 ≤ i+40) (by omega : i+40 ≤ 113)
    hu hj ht hd' hl hr hk ho hT
  rw [show (tableBase:ℝ)=10^17 by norm_num [tableBase,prec],Nat.cast_add,Nat.cast_ofNat] at h3
  have hz := Nat.cast_lt (α:=ℝ) |>.mpr hc
  push_cast at hz
  refine ⟨(T:ℝ)/1000000000,by positivity,?_⟩
  unfold tableDelta
  linarith only [h1,h2,h3,hz,hd]

def priorBand (j₀ l n m s : ℕ) :=
  ∀ z : Fin (n-l), priorTest (l+z.val+40) j₀ m s
instance (j₀ l n m s : ℕ) : Decidable (priorBand j₀ l n m s) := by
  unfold priorBand
  infer_instance

def giftBand (w j₀ j₁ l n u m s d D K T : ℕ) :=
  giftTest w (4000+25*j₀+100*l) (4025+25*j₁+100*n) u m s d D K T
instance (w j₀ j₁ l n u m s d D K T : ℕ) : Decidable (giftBand w j₀ j₁ l n u m s d D K T) := by
  unfold giftBand
  infer_instance

end Wits.Gaussian.V14.Geo.Opening.IntegerFront.ConeLaw.Next.Each.Sharp
end
end

end

-- V14SharpFreight 3ff174447b69cd98551948835d4a31c5468d8c2f8d588cb9004c6fd3e602ef01
section
open MeasureTheory ProbabilityTheory Set
noncomputable section
namespace Wits.Gaussian.V14.Geo.Opening.IntegerFront.ConeLaw.Next.Each.Sharp
open Parameters Local Local.Low TableBound Real Trace Packet Central OuterTrial.Calc FrontObs
set_option maxHeartbeats 40000000
set_option maxRecDepth 36000
set_option Elab.async false
variable {p : Parameters} {w i j l n m s j₀ j₁ d D k t T K u B N : ℕ} {f : ℕ → ℕ → ℕ}

def Invoices (f : ℕ → ℕ → ℕ) (j₀ j₁ : ℕ) :=
  ∀ {p : Parameters}, p.σ=5 → ∀ i j : ℕ, i < 74 → j₀ ≤ j → j ≤ j₁ →
    testDebit p ((i:ℝ)+40) j ≤ (f i j:ℝ)/1000000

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

def validBands (f : ℕ → ℕ → ℕ) (w j₀ j₁ d D K : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0,l,_ => decide (74 ≤ l)
  | N+1,l,B =>
    decide (billed f j₀ j₁ l (stepTop B) (stepBill B) (stepMass B) (stepLag B) ∧
      giftBand w j₀ j₁ l (stepTop B) (stepBill B) (stepMass B) (stepLag B) d D K (stepRate B)) &&
    validBands f w j₀ j₁ d D K N (stepTop B) (B>>>107)

theorem validBands_cost (hp : p.σ=5) (hi : i < 74) (hj : j₀ ≤ j) (hu : j ≤ j₁)
    (hhigh : j₁ ≤ 167) (hw : j₁ ≤ j₀+1)
    (hd : testDebit p ((i:ℝ)+40) j ≤ (f i j:ℝ)/1000000)
    (hlo : d ≤ j+t) (hhi : j+t ≤ D) (hk : k ≤ K) (hf : Sufficient w t k)
    (hl : l ≤ i) (hs : validBands f w j₀ j₁ d D K N l B = true) :
    costCheck p i j t k := by
  induction N generalizing l B with
  | zero =>
    rw [validBands,decide_eq_true_eq] at hs
    omega
  | succ N ih =>
    rw [validBands,Bool.and_eq_true,decide_eq_true_eq] at hs
    rcases lt_or_ge i (stepTop B) with hn|hn
    swap
    · exact ih hn hs.2
    have hb : priorTest (i+40) j₀ (stepMass B) (stepLag B) ∧
        f i j₀ ≤ stepBill B ∧ f i j₁ ≤ stepBill B := by
      simpa only [Nat.add_sub_of_le hl] using hs.1.1 ⟨i-l,by omega⟩
    have hbill : f i j ≤ stepBill B := by
      rcases (by omega : j = j₀ ∨ j = j₁) with h|h
      · rw [h]
        exact hb.2.1
      rw [h]
      exact hb.2.2
    have hL : pt (4000+25*j₀+100*l) ≤ rLeft ((i:ℝ)+40) j := by
      have hli : (l:ℝ) ≤ i := by exact_mod_cast hl
      have hj' : (j₀:ℝ) ≤ j := by exact_mod_cast hj
      unfold pt rLeft
      push_cast
      linarith only [hli,hj']
    have hU : rRight ((i:ℝ)+40) j ≤ pt (4025+25*j₁+100*stepTop B) := by
      have hin : (i:ℝ)+1 ≤ stepTop B := by exact_mod_cast (show i+1 ≤ stepTop B by omega)
      have hu' : (j:ℝ) ≤ j₁ := by exact_mod_cast hu
      unfold pt rRight
      push_cast
      linarith only [hin,hu']
    have hR : rLeft ((i:ℝ)+40) j ≤ rRight ((i:ℝ)+40) j := by unfold rLeft rRight; linarith
    exact collect_bonus hp hi (by omega : 0 < 4000+25*j₀+100*l) (by omega : 0 < 4025+25*j₁+100*stepTop B)
      ⟨hL,hR.trans hU⟩ ⟨hL.trans hR,hU⟩
      (hd.trans (div_le_div_of_nonneg_right (Nat.cast_le.mpr hbill) (by norm_num)))
      (by omega) hj hb.1 hlo hhi hk hs.1.2 hf

end Wits.Gaussian.V14.Geo.Opening.IntegerFront.ConeLaw.Next.Each.Sharp

end
end

-- V14SharpMeter 5c7517911f3f4e573de0bbd926da96789bfd8157ed9ae26e311295e4ba960fc0
section
open MeasureTheory ProbabilityTheory Set
noncomputable section
namespace Wits.Gaussian.V14.Geo.Opening.IntegerFront.ConeLaw.Next.Each.Sharp
open Parameters Local Local.Low TableBound Real Trace Packet Central OuterTrial.Calc FrontObs
set_option maxHeartbeats 40000000
set_option maxRecDepth 36000
set_option Elab.async false
variable {p : Parameters} {w i j l n m s j₀ j₁ d D k t T K u B N : ℕ} {f : ℕ → ℕ → ℕ}

theorem slim_matches : Matches slim := by
  intro i hi
  have h := sheetThrough16 (10*i) (by omega)
  rw [sheetOK,decide_eq_true_eq] at h
  rw [slim_pass _ (by omega),h.1,smallDens,show 50*(10*i) = 500*i by omega]

def salary (w j₀ j₁ l n : ℕ) :=
  fold (fun r => wordAt w r * leafValue slim (4*(l+40)+j₀) (r40 (n+39) j₁) r) 81

theorem salary_le (hp : p.σ=5) (hi : i < 74) (hj : j₀ ≤ j) (hu : j ≤ j₁)
    (h₀ : 60 ≤ j₀) (h₁ : j₁ ≤ 167) (hl : l ≤ i) (hn : i < n) (hx : n ≤ 74)
    (hf : Sufficient w t k) :
    (salary w j₀ j₁ l n : ℝ) ≤ tableBase*
      (lowerTable p (rLeft (i+40) j) (rRight (i+40) j) (certLine t k)+0.0001) := by
  have h : Panel (l+40) j₀ (n+39) j₁ (i+40) j :=
    ⟨by omega,by omega,h₀,h₁,⟨by omega,by omega⟩,hj,hu⟩
  rw [salary,fold_eq,Nat.cast_sum]
  let f := realPrice p (i+40) j (certLine t k)
  apply le_trans (b:=∑ r ∈ Finset.range 81, (tableBase:ℝ)*f r)
  · apply Finset.sum_le_sum
    intro r hr
    have hr' := Finset.mem_range.mp hr
    have hm : r40 (n+39) j₁ ≤ 624 := by unfold r40 a40;omega
    rw [leaf_density (i:=l+40) (j:=j₀) slim_matches (by omega) hm hr']
    have h1 := hf r (by omega)
    unfold packed at h1
    have h2 := cost_floor (n:=r) hp tails_verified h
    have h3 := mul_le_mul h1 h2 (Nat.cast_nonneg _) (le_trans (by positivity) h1)
    unfold f realPrice tableBase prec
    rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_ofNat]
    linarith only [h3]
  rw [← Finset.mul_sum,Finset.sum_range_succ,Finset.sum_range_succ',add_comm _ (f 0)]
  apply le_of_eq
  apply congrArg (fun z => (tableBase:ℝ)*z)
  have ht := real_total p (i+40) j (certLine t k)
  dsimp only at ht
  rw [Nat.cast_add,Nat.cast_ofNat] at ht
  exact ht

def meter (w j₀ j₁ l n u m s d D K T : ℕ) :=
  n ≤ 74 ∧ 126 ≤ d ∧ reach s D ≤ 1000 ∧ 0 < T ∧
  (10*u+6002)*10000000000 < salary w j₀ j₁ l n + rebate m s d D K T
instance (w j₀ j₁ l n u m s d D K T : ℕ) : Decidable (meter w j₀ j₁ l n u m s d D K T) := by
  unfold meter
  infer_instance

def meterBands (f : ℕ → ℕ → ℕ) (w j₀ j₁ d D K : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0,l,_ => decide (74 ≤ l)
  | N+1,l,B =>
    decide (billed f j₀ j₁ l (stepTop B) (stepBill B) (stepMass B) (stepLag B) ∧
      meter w j₀ j₁ l (stepTop B) (stepBill B) (stepMass B) (stepLag B) d D K (stepRate B)) &&
    meterBands f w j₀ j₁ d D K N (stepTop B) (B>>>107)

theorem meterBands_cost (hp : p.σ=5) (hi : i < 74) (hj : j₀ ≤ j) (hu : j ≤ j₁)
    (hlow : 60 ≤ j₀) (hhigh : j₁ ≤ 167) (hw : j₁ ≤ j₀+1)
    (hd : testDebit p ((i:ℝ)+40) j ≤ (f i j:ℝ)/1000000)
    (hlo : d ≤ j+t) (hhi : j+t ≤ D) (hk : k ≤ K) (hf : Sufficient w t k)
    (hl : l ≤ i) (hs : meterBands f w j₀ j₁ d D K N l B = true) :
    costCheck p i j t k := by
  induction N generalizing l B with
  | zero =>
    rw [meterBands,decide_eq_true_eq] at hs
    omega
  | succ N ih =>
    rw [meterBands,Bool.and_eq_true,decide_eq_true_eq] at hs
    rcases lt_or_ge i (stepTop B) with hn|hn
    swap
    · exact ih hn hs.2
    have hb : priorTest (i+40) j₀ (stepMass B) (stepLag B) ∧
        f i j₀ ≤ stepBill B ∧ f i j₁ ≤ stepBill B := by
      simpa only [Nat.add_sub_of_le hl] using hs.1.1 ⟨i-l,by omega⟩
    have hbill : f i j ≤ stepBill B := by
      rcases (by omega : j = j₀ ∨ j = j₁) with h|h
      · rw [h]
        exact hb.2.1
      rw [h]
      exact hb.2.2

    obtain ⟨h74,h126,ho,hT,hc⟩ := hs.1.2
    have hx := salary_le hp hi hj hu hlow hhigh hl hn h74 hf
    have h3 := press_lower hp (by omega : 40 ≤ i+40) (by omega : i+40 ≤ 113)
      (by omega) hj hb.1 h126 hlo hhi hk ho hT
    rw [show (tableBase:ℝ)=10^17 by norm_num [tableBase,prec],Nat.cast_add,Nat.cast_ofNat] at h3
    rw [show (tableBase:ℝ)=10^17 by norm_num [tableBase,prec]] at hx
    have hz := Nat.cast_lt (α:=ℝ) |>.mpr hc
    push_cast at hz
    have hy := hd.trans (div_le_div_of_nonneg_right (Nat.cast_le.mpr hbill) (by norm_num))
    refine ⟨(stepRate B:ℝ)/1000000000,by positivity,?_⟩
    unfold tableDelta
    linarith only [hx,h3,hz,hy]
end Wits.Gaussian.V14.Geo.Opening.IntegerFront.ConeLaw.Next.Each.Sharp

end
end

-- V14SharpFine ed82b4d639c2324643435c0751da2739570e5de716e0b9279af4888ab66eae98
section
open MeasureTheory ProbabilityTheory Set
noncomputable section
namespace Wits.Gaussian.V14.Geo.Opening.IntegerFront.ConeLaw.Next.Each.Sharp
open Parameters Local Local.Low TableBound Real Trace Packet Central OuterTrial.Calc FrontObs
set_option maxHeartbeats 40000000
set_option maxRecDepth 36000
set_option Elab.async false

namespace Fine
variable {p : Parameters} {D T i j m s b d k t K : ℕ}

def centerNat (D n : ℕ) := max (D+200*n-4900) (4900-(D+200*n))

def meetCode (D T n : ℕ) :=
  tightMeet T (sheetLo (centerNat D n)) (sheetLo (centerNat D (49-n)))

def overlapCode (D T : ℕ) :=
  natDown ((9596000000-D*D)*serial (meetCode D T) 50) 96000000000

theorem centerNat_sq (D n : ℕ) :
    point (50*centerNat D n)^2 = midPoint ((D:ℝ)/1000) n ^2 := by
  unfold point unit centerNat midPoint
  rcases le_total 4900 (D+200*n) with h|h
  · rw [Nat.sub_eq_zero_of_le h,max_eq_left (Nat.zero_le _),Nat.cast_mul,Nat.cast_sub h]
    push_cast
    ring
  rw [Nat.sub_eq_zero_of_le h,max_eq_right (Nat.zero_le _),Nat.cast_mul,Nat.cast_sub h]
  push_cast
  ring

theorem meet_slim (hs : SheetVerified) (hd : D ≤ 10000) (hn : n < 50) :
    (sheetLo (centerNat D n):ℝ) ≤ prec*φ 0 (midPoint ((D:ℝ)/1000) n) := by
  have hc : centerNat D n < 15000 := by unfold centerNat;omega
  have ht := hs (centerNat D n) (by omega)
  rw [sheetOK,decide_eq_true_eq] at ht
  rw [ht.1]
  apply le_trans (bell_bounds _).1
  rw [bell,φ,normalize,normalize,W,W,zero_sub,zero_sub,neg_sq,neg_sq,centerNat_sq]

theorem meet_slim_right (hs : SheetVerified) (hd : D ≤ 10000) (hn : n < 50) :
    (sheetLo (centerNat D (49-n)):ℝ) ≤ prec*φ ((D:ℝ)/1000) (midPoint ((D:ℝ)/1000) n) := by
  have h := meet_slim hs hd (by omega : 49-n < 50)
  rw [show midPoint ((D:ℝ)/1000) (49-n) = (D:ℝ)/1000-midPoint ((D:ℝ)/1000) n by
    unfold midPoint
    rw [Nat.cast_sub (by omega)]
    push_cast
    ring] at h
  refine h.trans ?_
  rw [φ,φ,normalize,normalize,W,W,zero_sub,neg_sq]

theorem meet_code (hs : SheetVerified) (hd : D ≤ 10000) (ht : 0 < T) (hn : n < 50) :
    (meetCode D T n:ℝ) ≤ prec*meet ((D:ℝ)/1000) (T/1000000000) (midPoint ((D:ℝ)/1000) n) :=
  tight_bound ht (meet_slim hs hd hn) (meet_slim_right hs hd hn)

theorem meet_coef {D : ℕ} (hd : D ≤ 10000) :
    ((9596000000-D*D:ℕ):ℝ)/96000000000 = meetCoef ((D:ℝ)/1000) := by
  have h : D*D ≤ 9596000000 := (Nat.mul_le_mul hd hd).trans (by decide)
  rw [Nat.cast_sub h,meetCoef]
  push_cast
  ring

theorem overlap_code (hs : SheetVerified) (hd : D ≤ 10000) (ht : 0 < T) :
    (overlapCode D T:ℝ) ≤ prec*overlap ((D:ℝ)/1000) (T/1000000000) := by
  have hc := meet_coef hd
  have hn : 0 ≤ meetCoef ((D:ℝ)/1000) := hc ▸ (by positivity)
  have h := Finset.sum_le_sum (s:=Finset.range 50)
    fun n h => meet_code hs hd ht (Finset.mem_range.mp h)
  rw [← Nat.cast_sum,← Finset.mul_sum] at h
  rw [overlapCode,serial_sum]
  refine le_trans (down_ratio _ _ (by decide)) ?_
  rw [Nat.cast_mul,Nat.cast_ofNat,mul_div_right_comm,hc]
  apply le_trans (mul_le_mul_of_nonneg_left h hn)
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left (overlap_sum (by positivity) _) precision_pos.le

def reach (s D : ℕ) := (250*(D+2)+s+9)/10
def rebate (m s d D K T : ℕ) :=
  m*((2500*d-17500)^2*(overlapCode (reach s D) T*1000000000-T*tailBound d)-
    T*(K+1)*10^23)/10^26

theorem press_lower (hp : p.σ=5) (hi : 40 ≤ i) (hu : i ≤ 113) (hb : b ≤ 167)
    (hj : b ≤ j) (ht : priorTest i b m s) (hd : 126 ≤ d) (hl : d ≤ j+t) (hr : j+t ≤ D)
    (hk : k ≤ K) (hs : reach s D ≤ 10000) (hT : 0 < T) :
    (rebate m s d D K T:ℝ) ≤ (tableBase:ℝ)*press p i j t k ((T:ℝ)/1000000000) := by
  obtain ⟨hm,hshift⟩ := prior_bound hp hi hu hb hj ht
  have hlo : (d:ℝ) ≤ j+t := by exact_mod_cast hl
  have hup : (j:ℝ)+t ≤ D := by exact_mod_cast hr
  have hreach : (j+t+2:ℝ)/40+meanShift p (i/10) (j/40) ≤ (reach s D:ℝ)/1000 := by
    have h : 250*(D+2)+s ≤ 10*reach s D := by unfold reach;omega
    have hv := Nat.cast_le (α:=ℝ) |>.mpr h
    push_cast at hv
    linarith only [hshift,hup,hv]
  have ht' := exit_tail hd (div_le_div_of_nonneg_right hlo (by norm_num : (0:ℝ) ≤ 40))
  have ho := overlap_code sheetThrough16 hs hT
  have hn := shift_nn p ((i:ℝ)/10) (by positivity : 0 ≤ (j:ℝ)/40)
  have hx := overlap_decreases (by positivity : (0:ℝ)<T/1000000000)
    (add_nonneg (by positivity) hn) hreach
  have hg : ((2500*d-17500:ℕ):ℝ) ≤ 100000*max ((j+t:ℝ)/40-0.175) 0 := by
    rw [Nat.cast_sub (by omega : 17500 ≤ 2500*d)]
    push_cast
    linarith only [hlo,le_max_left ((j+t:ℝ)/40-0.175) 0]
  refine press_round (u:=overlapCode (reach s D) T*1000000000) (v:=T*tailBound d)
    (F:=T*(K+1)*10^23) hm hg ?_ ?_
  · have hp' : (prec:ℝ) = 10^15 := by norm_num [prec]
    rw [hp'] at ho ht'
    rw [Nat.cast_mul,Nat.cast_ofNat,Nat.cast_mul]
    linarith only [ho,hx,mul_le_mul_of_nonneg_left ht' (Nat.cast_nonneg (α:=ℝ) T)]
  push_cast
  linarith only [mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hk) (Nat.cast_nonneg (α:=ℝ) T)]

end Fine
end Wits.Gaussian.V14.Geo.Opening.IntegerFront.ConeLaw.Next.Each.Sharp

end
end

-- V14SharpFineMeter 691d438dd04179f2df279b9b7b869f9bcafefff76e2a5662b661a74e6f70503c
section
open MeasureTheory ProbabilityTheory Set
noncomputable section
namespace Wits.Gaussian.V14.Geo.Opening.IntegerFront.ConeLaw.Next.Each.Sharp
open Parameters Local Local.Low TableBound Real Trace Packet Central OuterTrial.Calc FrontObs
set_option maxHeartbeats 40000000
set_option maxRecDepth 36000
set_option Elab.async false

namespace Fine
variable {p : Parameters} {w i j l n m s j₀ j₁ d D k t T K u B N z : ℕ} {f : ℕ → ℕ → ℕ}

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

theorem meterBands_cost (hp : p.σ=5) (hi : i < 74) (hj : j₀ ≤ j) (hu : j ≤ j₁)
    (hlow : 60 ≤ j₀) (hhigh : j₁ ≤ 167) (hw : j₁ ≤ j₀+1)
    (hd : testDebit p ((i:ℝ)+40) j ≤ (f i j:ℝ)/1000000)
    (hlo : d ≤ j+t) (hhi : j+t ≤ D) (hk : k ≤ K) (hf : Sufficient w t k)
    (hz : i < z) (hl : l ≤ i) (hs : meterBands f w j₀ j₁ d D K z N l B = true) :
    costCheck p i j t k := by
  induction N generalizing l B with
  | zero =>
    rw [meterBands,decide_eq_true_eq] at hs
    omega
  | succ N ih =>
    rw [meterBands,Bool.and_eq_true,decide_eq_true_eq] at hs
    rcases lt_or_ge i (stepTop B) with hn|hn
    swap
    · exact ih hn hs.2
    have hb : priorTest (i+40) j₀ (stepMass B) (stepLag B) ∧
        f i j₀ ≤ stepBill B ∧ f i j₁ ≤ stepBill B := by
      simpa only [Nat.add_sub_of_le hl] using hs.1.1 ⟨i-l,by omega⟩
    have hbill : f i j ≤ stepBill B := by
      rcases (by omega : j = j₀ ∨ j = j₁) with h|h
      · rw [h]
        exact hb.2.1
      rw [h]
      exact hb.2.2

    obtain ⟨h74,h126,ho,hT,hc⟩ := hs.1.2
    have hx := salary_le hp hi hj hu hlow hhigh hl hn h74 hf
    have h3 := press_lower hp (by omega : 40 ≤ i+40) (by omega : i+40 ≤ 113)
      (by omega) hj hb.1 h126 hlo hhi hk ho hT
    rw [show (tableBase:ℝ)=10^17 by norm_num [tableBase,prec],Nat.cast_add,Nat.cast_ofNat] at h3
    rw [show (tableBase:ℝ)=10^17 by norm_num [tableBase,prec]] at hx
    have hz := Nat.cast_lt (α:=ℝ) |>.mpr hc
    push_cast at hz
    have hy := hd.trans (div_le_div_of_nonneg_right (Nat.cast_le.mpr hbill) (by norm_num))
    refine ⟨(stepRate B:ℝ)/1000000000,by positivity,?_⟩
    unfold tableDelta
    linarith only [hx,h3,hz,hy]
end Fine
end Wits.Gaussian.V14.Geo.Opening.IntegerFront.ConeLaw.Next.Each.Sharp

end
end

-- V14SharpQuick 1453c2dd6de6422051a05c39a8306afed94814afaf1298c5ebc0bb1a51097262
section
open MeasureTheory ProbabilityTheory Set
noncomputable section
namespace Wits.Gaussian.V14.Geo.Opening.IntegerFront.ConeLaw.Next.Each.Sharp
open Parameters Local Local.Low TableBound Real Trace Packet Central OuterTrial.Calc FrontObs
set_option maxHeartbeats 40000000
set_option maxRecDepth 36000
set_option Elab.async false

namespace Quick
open Fine
variable {p : Parameters} {w i j l n m s j₀ j₁ d D k t T K u B N z : ℕ} {f : ℕ → ℕ → ℕ}


def lagTab (i : ℕ) := (0x4b24410b07dc66004dfec3deb1f5360050ecd8b3b1e8620053eea18baad0ae0057043b9b898e64005a2dbf11f262d6005d6b3ede23303c0060bcc87771bf1400642263a58e62e200679c1249b45fd4006b29d028f26088006ecb92b7b57e8c00728148e6c2996200764adaf1c9e0ac007a282a2fc081f4007e1910e52d3c3000821d6218946552008634e9692f8606008a5f6ae81d3f24008e9ca2f434ff4e0092ec4618aa42b600974e00eea9da3a009bc178021b438400a04647b9af16d600a4dc0442623b6400a982397e9c728800ae386af90f3bc400b2fe13db78a06a00b7d2a6e96b7c9c00bcb58e7f3cdd6e00c1a62c953456ba00c6a3dac71a886200cbadea603ecc0600d0c3a46c0a980c00d5e449cb36783600db0f134db1456600e04331d14820be00e57fce6519bb4c00eac40a71dd4ab800f00effe70150c400f55fc16ca3b16c00fab55a9a6100f801000ed032f525c601056b2064a441ba010ac9430e5f04760110282a0991d820011586c1788ac242011ae3f0195e5db001203e979d2feee00125959503bdf2d0012ae7c0fb0fd84e013033f0431eb2fc013578f4154eeb04013ab59a8f8d64c8013fe8af22df2836014510fb052fb260014a2d45a6261f2c014f3c5526c7421801543ceed3a6c9e601592dd7a167b4a6015e0dd4ab4911940162dbabb379dab201679623a4ec7738016c3c0516601b0e0170cc1ace54d93e01754532479cf49c0179a61c363d0a30017dedad0c4b4a9e01821abd7e7ccc3401862c2b080fd864018a20d86dc0cc5c018df7ae3f77969e0191af9b585bc9ec019547955cfd05c0 >>> (64*i))%18446744073709551616

theorem lag_verified : ∀ z : Fin 74, lagTab z.val = fold (lagFee (z.val+40)) 27 := by decide +kernel

def due (f : ℕ → ℕ → ℕ) (j₀ j₁ i u m s : ℕ) :=
  decide ((m+1000000000)*qUpper40 (4*(i+40)+j₀) ≤ 1000000000*qLower40 (4*(i+40)-108) ∧
    lagTab i + s*qUpper40 (4*(i+40)+j₀) ≤ s*qLower40 (4*(i+40)-108) ∧
    f i j₀ ≤ u ∧ f i j₁ ≤ u)

def quickBilled (f : ℕ → ℕ → ℕ) (j₀ j₁ l n u m s : ℕ) :=
  Nat.rec (motive:=fun _ => Bool) true (fun z b => b && due f j₀ j₁ (l+z) u m s) (n-l)

theorem each_due (hi : i < 74) (hl : l ≤ i) (hn : i < n)
    (he : quickBilled f j₀ j₁ l n u m s = true) :
    priorTest (i+40) j₀ m s ∧ f i j₀ ≤ u ∧ f i j₁ ≤ u := by
  have get (h : ℕ) (hh : i < l+h)
      (ha : Nat.rec (motive:=fun _ => Bool) true (fun z b => b && due f j₀ j₁ (l+z) u m s) h = true) :
      due f j₀ j₁ i u m s = true := by
    induction h with
    | zero => omega
    | succ h ih =>
      change (_ && due f j₀ j₁ (l+h) u m s) = true at ha
      rw [Bool.and_eq_true] at ha
      rcases lt_or_ge i (l+h) with ht|ht
      · exact ih ht ha.1
      exact (show l+h=i by omega) ▸ ha.2
  have hz := get (n-l) (by omega) he
  rw [due,decide_eq_true_eq] at hz
  have hv : lagTab i = fold (lagFee (i+40)) 27 := lag_verified ⟨i,hi⟩
  rw [hv] at hz
  exact ⟨⟨hz.1,hz.2.1⟩,hz.2.2⟩

def meterBands (f : ℕ → ℕ → ℕ) (w j₀ j₁ d D K z : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0,l,_ => decide (z ≤ l)
  | N+1,l,B =>
    (quickBilled f j₀ j₁ l (stepTop B) (stepBill B) (stepMass B) (stepLag B) &&
      decide (Fine.meter w j₀ j₁ l (stepTop B) (stepBill B) (stepMass B) (stepLag B) d D K (stepRate B))) &&
    meterBands f w j₀ j₁ d D K z N (stepTop B) (B>>>107)

theorem meterBands_cost (hp : p.σ=5) (hi : i < 74) (hj : j₀ ≤ j) (hu : j ≤ j₁)
    (hlow : 60 ≤ j₀) (hhigh : j₁ ≤ 167) (hw : j₁ ≤ j₀+1)
    (hd : testDebit p ((i:ℝ)+40) j ≤ (f i j:ℝ)/1000000)
    (hlo : d ≤ j+t) (hhi : j+t ≤ D) (hk : k ≤ K) (hf : Sufficient w t k)
    (hz : i < z) (hl : l ≤ i) (hs : meterBands f w j₀ j₁ d D K z N l B = true) :
    costCheck p i j t k := by
  induction N generalizing l B with
  | zero =>
    rw [meterBands,decide_eq_true_eq] at hs
    omega
  | succ N ih =>
    rw [meterBands,Bool.and_eq_true,Bool.and_eq_true,decide_eq_true_eq] at hs
    rcases lt_or_ge i (stepTop B) with hn|hn
    swap
    · exact ih hn hs.2
    have hb : priorTest (i+40) j₀ (stepMass B) (stepLag B) ∧
        f i j₀ ≤ stepBill B ∧ f i j₁ ≤ stepBill B := by
      exact each_due hi hl hn hs.1.1
    have hbill : f i j ≤ stepBill B := by
      rcases (by omega : j = j₀ ∨ j = j₁) with h|h
      · rw [h]
        exact hb.2.1
      rw [h]
      exact hb.2.2

    obtain ⟨h74,h126,ho,hT,hc⟩ := hs.1.2
    have hx := salary_le hp hi hj hu hlow hhigh hl hn h74 hf
    have h3 := Fine.press_lower hp (by omega : 40 ≤ i+40) (by omega : i+40 ≤ 113)
      (by omega) hj hb.1 h126 hlo hhi hk ho hT
    rw [show (tableBase:ℝ)=10^17 by norm_num [tableBase,prec],Nat.cast_add,Nat.cast_ofNat] at h3
    rw [show (tableBase:ℝ)=10^17 by norm_num [tableBase,prec]] at hx
    have hz := Nat.cast_lt (α:=ℝ) |>.mpr hc
    push_cast at hz
    have hy := hd.trans (div_le_div_of_nonneg_right (Nat.cast_le.mpr hbill) (by norm_num))
    refine ⟨(stepRate B:ℝ)/1000000000,by positivity,?_⟩
    unfold tableDelta
    linarith only [hx,h3,hz,hy]
end Quick
end Wits.Gaussian.V14.Geo.Opening.IntegerFront.ConeLaw.Next.Each.Sharp

end
end

-- V14SharpTiny 34305b36d7b0dcd10a1e8074b9abfcb336400acb2c4a7baf2009aca2086ed055
section
open MeasureTheory ProbabilityTheory Set
noncomputable section
namespace Wits.Gaussian.V14.Geo.Opening.IntegerFront.ConeLaw.Next.Each.Sharp
open Parameters Local Local.Low TableBound Real Trace Packet Central OuterTrial.Calc FrontObs
set_option maxHeartbeats 40000000
set_option maxRecDepth 36000
set_option Elab.async false

namespace Tiny
variable {p : Parameters} {D T i j m s b d k t K : ℕ}

open Packet
def meetCoef (d : ℝ) := 0.025*(1-(4+d^2)/153600)

theorem poly_pair (d : ℝ) :
    (∫ u in (0:ℝ)..0.0125, 1-(1+d^2/4)*u^2/2) = meetCoef d/2 := by
  let F := fun u : ℝ => u-(1+d^2/4)*u^3/6
  have h (u : ℝ) : HasDerivAt F (1-(1+d^2/4)*u^2/2) u := by
    convert (hasDerivAt_id' u).sub ((((hasDerivAt_id' u).pow 3).const_mul (1+d^2/4)).div_const 6) using 1
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ => h u)
    ((show Continuous (fun u : ℝ => 1-(1+d^2/4)*u^2/2) by fun_prop).intervalIntegrable _ _)]
  unfold F meetCoef
  ring

theorem meet_charge {t : ℝ} (ht : 0 < t) (d z : ℝ) :
    meetCoef d * meet d t z ≤ ∫ x in z-0.0125..z+0.0125, meet d t x := by
  have h := meet_cont ht d
  have h1 : Continuous (fun u => meet d t (z+u)) := by fun_prop
  have h2 : Continuous (fun u => meet d t (z-u)) := by fun_prop
  have h3 : Continuous (fun u : ℝ => 2*meet d t z*(1-(1+d^2/4)*u^2/2)) := by fun_prop
  have h4 := intervalIntegral.integral_mono_on (μ:=volume) (by norm_num : (0:ℝ) ≤ 0.0125)
    (h3.intervalIntegrable _ _) ((h1.fun_add h2).intervalIntegrable _ _)
    (fun u _ => paired_meet ht d z u)
  rw [intervalIntegral.integral_const_mul,poly_pair,
    intervalIntegral.integral_add (h1.intervalIntegrable _ _) (h2.intervalIntegrable _ _),
    intervalIntegral.integral_comp_add_left,intervalIntegral.integral_comp_sub_left,
    add_zero,sub_zero,add_comm (∫ x in z..z+0.0125, meet d t x),
    intervalIntegral.integral_add_adjacent_intervals (h.intervalIntegrable _ _)
      (h.intervalIntegrable _ _)] at h4
  linarith only [h4]

def midPoint (d : ℝ) (n : ℕ) := d/2 + (n:ℝ)/40 - 2.4875
def meetStart (d : ℝ) := d/2 - 2.5

theorem charge_sum {t : ℝ} (ht : 0 < t) (d : ℝ) (N : ℕ) :
    meetCoef d * (∑ n ∈ Finset.range N, meet d t (midPoint d n)) ≤
      ∫ x in meetStart d..meetStart d+N/40, meet d t x := by
  induction N with
  | zero => simp
  | succ n ih =>
    have h := meet_charge ht d (midPoint d n)
    rw [show midPoint d n-0.0125 = meetStart d+n/40 by unfold midPoint meetStart;ring,
      show midPoint d n+0.0125 = meetStart d+(↑(n+1:ℕ):ℝ)/40 by unfold midPoint meetStart;push_cast;ring] at h
    rw [Finset.sum_range_succ,mul_add,← intervalIntegral.integral_add_adjacent_intervals
      ((meet_int ht d).intervalIntegrable (b:=meetStart d+n/40))
      (meet_int ht d).intervalIntegrable]
    exact add_le_add ih h

theorem overlap_sum {t : ℝ} (ht : 0 < t) (d : ℝ) :
    meetCoef d * (∑ n ∈ Finset.range 200, meet d t (midPoint d n)) ≤ overlap d t := by
  have h := charge_sum ht d 200
  rw [intervalIntegral.integral_of_le (by norm_num)] at h
  exact h.trans (setIntegral_le_integral (meet_int ht d) (.of_forall fun z => (meet_pos ht d z).le))

def centerNat (D n : ℕ) := max (D+50*n-4975) (4975-(D+50*n))

def meetCode (D T n : ℕ) :=
  tightMeet T (sheetLo (centerNat D n)) (sheetLo (centerNat D (199-n)))

def overlapCode (D T : ℕ) :=
  natDown ((153596000000-D*D)*serial (meetCode D T) 200) 6144000000000

theorem centerNat_sq (D n : ℕ) :
    point (50*centerNat D n)^2 = midPoint ((D:ℝ)/1000) n ^2 := by
  unfold point unit centerNat midPoint
  rcases le_total 4975 (D+50*n) with h|h
  · rw [Nat.sub_eq_zero_of_le h,max_eq_left (Nat.zero_le _),Nat.cast_mul,Nat.cast_sub h]
    push_cast
    ring
  rw [Nat.sub_eq_zero_of_le h,max_eq_right (Nat.zero_le _),Nat.cast_mul,Nat.cast_sub h]
  push_cast
  ring

theorem meet_slim (hs : SheetVerified) (hd : D ≤ 10000) (hn : n < 200) :
    (sheetLo (centerNat D n):ℝ) ≤ prec*φ 0 (midPoint ((D:ℝ)/1000) n) := by
  have hc : centerNat D n < 15000 := by unfold centerNat;omega
  have ht := hs (centerNat D n) (by omega)
  rw [sheetOK,decide_eq_true_eq] at ht
  rw [ht.1]
  apply le_trans (bell_bounds _).1
  rw [bell,φ,normalize,normalize,W,W,zero_sub,zero_sub,neg_sq,neg_sq,centerNat_sq]

theorem meet_slim_right (hs : SheetVerified) (hd : D ≤ 10000) (hn : n < 200) :
    (sheetLo (centerNat D (199-n)):ℝ) ≤ prec*φ ((D:ℝ)/1000) (midPoint ((D:ℝ)/1000) n) := by
  have h := meet_slim hs hd (by omega : 199-n < 200)
  rw [show midPoint ((D:ℝ)/1000) (199-n) = (D:ℝ)/1000-midPoint ((D:ℝ)/1000) n by
    unfold midPoint
    rw [Nat.cast_sub (by omega)]
    push_cast
    ring] at h
  refine h.trans ?_
  rw [φ,φ,normalize,normalize,W,W,zero_sub,neg_sq]

theorem meet_code (hs : SheetVerified) (hd : D ≤ 10000) (ht : 0 < T) (hn : n < 200) :
    (meetCode D T n:ℝ) ≤ prec*meet ((D:ℝ)/1000) (T/1000000000) (midPoint ((D:ℝ)/1000) n) :=
  tight_bound ht (meet_slim hs hd hn) (meet_slim_right hs hd hn)

theorem meet_coef {D : ℕ} (hd : D ≤ 10000) :
    ((153596000000-D*D:ℕ):ℝ)/6144000000000 = meetCoef ((D:ℝ)/1000) := by
  have h : D*D ≤ 153596000000 := (Nat.mul_le_mul hd hd).trans (by decide)
  rw [Nat.cast_sub h,meetCoef]
  push_cast
  ring

theorem overlap_code (hs : SheetVerified) (hd : D ≤ 10000) (ht : 0 < T) :
    (overlapCode D T:ℝ) ≤ prec*overlap ((D:ℝ)/1000) (T/1000000000) := by
  have hc := meet_coef hd
  have hn : 0 ≤ meetCoef ((D:ℝ)/1000) := hc ▸ (by positivity)
  have h := Finset.sum_le_sum (s:=Finset.range 200)
    fun n h => meet_code hs hd ht (Finset.mem_range.mp h)
  rw [← Nat.cast_sum,← Finset.mul_sum] at h
  rw [overlapCode,serial_sum]
  refine le_trans (down_ratio _ _ (by decide)) ?_
  rw [Nat.cast_mul,Nat.cast_ofNat,mul_div_right_comm,hc]
  apply le_trans (mul_le_mul_of_nonneg_left h hn)
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left (overlap_sum (by positivity) _) precision_pos.le

def reach (s D : ℕ) := (250*(D+2)+s+9)/10
def rebate (m s d D K T : ℕ) :=
  m*((2500*d-17500)^2*(overlapCode (reach s D) T*1000000000-T*tailBound d)-
    T*(K+1)*10^23)/10^26

theorem press_lower (hp : p.σ=5) (hi : 40 ≤ i) (hu : i ≤ 113) (hb : b ≤ 167)
    (hj : b ≤ j) (ht : priorTest i b m s) (hd : 126 ≤ d) (hl : d ≤ j+t) (hr : j+t ≤ D)
    (hk : k ≤ K) (hs : reach s D ≤ 10000) (hT : 0 < T) :
    (rebate m s d D K T:ℝ) ≤ (tableBase:ℝ)*press p i j t k ((T:ℝ)/1000000000) := by
  obtain ⟨hm,hshift⟩ := prior_bound hp hi hu hb hj ht
  have hlo : (d:ℝ) ≤ j+t := by exact_mod_cast hl
  have hup : (j:ℝ)+t ≤ D := by exact_mod_cast hr
  have hreach : (j+t+2:ℝ)/40+meanShift p (i/10) (j/40) ≤ (reach s D:ℝ)/1000 := by
    have h : 250*(D+2)+s ≤ 10*reach s D := by unfold reach;omega
    have hv := Nat.cast_le (α:=ℝ) |>.mpr h
    push_cast at hv
    linarith only [hshift,hup,hv]
  have ht' := exit_tail hd (div_le_div_of_nonneg_right hlo (by norm_num : (0:ℝ) ≤ 40))
  have ho := overlap_code sheetThrough16 hs hT
  have hn := shift_nn p ((i:ℝ)/10) (by positivity : 0 ≤ (j:ℝ)/40)
  have hx := overlap_decreases (by positivity : (0:ℝ)<T/1000000000)
    (add_nonneg (by positivity) hn) hreach
  have hg : ((2500*d-17500:ℕ):ℝ) ≤ 100000*max ((j+t:ℝ)/40-0.175) 0 := by
    rw [Nat.cast_sub (by omega : 17500 ≤ 2500*d)]
    push_cast
    linarith only [hlo,le_max_left ((j+t:ℝ)/40-0.175) 0]
  refine press_round (u:=overlapCode (reach s D) T*1000000000) (v:=T*tailBound d)
    (F:=T*(K+1)*10^23) hm hg ?_ ?_
  · have hp' : (prec:ℝ) = 10^15 := by norm_num [prec]
    rw [hp'] at ho ht'
    rw [Nat.cast_mul,Nat.cast_ofNat,Nat.cast_mul]
    linarith only [ho,hx,mul_le_mul_of_nonneg_left ht' (Nat.cast_nonneg (α:=ℝ) T)]
  push_cast
  linarith only [mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hk) (Nat.cast_nonneg (α:=ℝ) T)]

end Tiny
end Wits.Gaussian.V14.Geo.Opening.IntegerFront.ConeLaw.Next.Each.Sharp

end
end

-- V14SharpTinyMeter cfe552f8eeb8d638aa295600779678cbad0f4499a6925d4e82403b7945c8c9e1
section
open MeasureTheory ProbabilityTheory Set
noncomputable section
namespace Wits.Gaussian.V14.Geo.Opening.IntegerFront.ConeLaw.Next.Each.Sharp
open Parameters Local Local.Low TableBound Real Trace Packet Central OuterTrial.Calc FrontObs
set_option maxHeartbeats 40000000
set_option maxRecDepth 36000
set_option Elab.async false

namespace Tiny
variable {p : Parameters} {w i j l n m s j₀ j₁ d D k t T K u B N z : ℕ} {f : ℕ → ℕ → ℕ}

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

theorem meterBands_cost (hp : p.σ=5) (hi : i < 74) (hj : j₀ ≤ j) (hu : j ≤ j₁)
    (hlow : 60 ≤ j₀) (hhigh : j₁ ≤ 167) (hw : j₁ ≤ j₀+1)
    (hd : testDebit p ((i:ℝ)+40) j ≤ (f i j:ℝ)/1000000)
    (hlo : d ≤ j+t) (hhi : j+t ≤ D) (hk : k ≤ K) (hf : Sufficient w t k)
    (hz : i < z) (hl : l ≤ i) (hs : meterBands f w j₀ j₁ d D K z N l B = true) :
    costCheck p i j t k := by
  induction N generalizing l B with
  | zero =>
    rw [meterBands,decide_eq_true_eq] at hs
    omega
  | succ N ih =>
    rw [meterBands,Bool.and_eq_true,decide_eq_true_eq] at hs
    rcases lt_or_ge i (stepTop B) with hn|hn
    swap
    · exact ih hn hs.2
    have hb : priorTest (i+40) j₀ (stepMass B) (stepLag B) ∧
        f i j₀ ≤ stepBill B ∧ f i j₁ ≤ stepBill B := by
      simpa only [Nat.add_sub_of_le hl] using hs.1.1 ⟨i-l,by omega⟩
    have hbill : f i j ≤ stepBill B := by
      rcases (by omega : j = j₀ ∨ j = j₁) with h|h
      · rw [h]
        exact hb.2.1
      rw [h]
      exact hb.2.2

    obtain ⟨h74,h126,ho,hT,hc⟩ := hs.1.2
    have hx := salary_le hp hi hj hu hlow hhigh hl hn h74 hf
    have h3 := press_lower hp (by omega : 40 ≤ i+40) (by omega : i+40 ≤ 113)
      (by omega) hj hb.1 h126 hlo hhi hk ho hT
    rw [show (tableBase:ℝ)=10^17 by norm_num [tableBase,prec],Nat.cast_add,Nat.cast_ofNat] at h3
    rw [show (tableBase:ℝ)=10^17 by norm_num [tableBase,prec]] at hx
    have hz := Nat.cast_lt (α:=ℝ) |>.mpr hc
    push_cast at hz
    have hy := hd.trans (div_le_div_of_nonneg_right (Nat.cast_le.mpr hbill) (by norm_num))
    refine ⟨(stepRate B:ℝ)/1000000000,by positivity,?_⟩
    unfold tableDelta
    linarith only [hx,h3,hz,hy]
end Tiny
end Wits.Gaussian.V14.Geo.Opening.IntegerFront.ConeLaw.Next.Each.Sharp

end
end

-- V14SharpAtlas 2bf388b8c7181a1a94c3e988e51d039f9557d463bdba625c5427826c58434d80
section
open MeasureTheory ProbabilityTheory Set
noncomputable section
namespace Wits.Gaussian.V14.Geo.Opening.IntegerFront.ConeLaw.Next.Each.Sharp
open Parameters Local Local.Low TableBound Real Trace Packet Central OuterTrial.Calc FrontObs
set_option maxHeartbeats 40000000
set_option maxRecDepth 36000
set_option Elab.async false

namespace Atlas
variable {p : Parameters} {w i j l n m s j₀ j₁ d D k t T K u B N z : ℕ} {f : ℕ → ℕ → ℕ}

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

theorem Route.sound {r : Route} {P : ℕ → ℕ} (hP : Locks P) (hr : r.approved P = true)
    (h : r.matches t k = true) : Sufficient r.w t k := by
  rw [Route.matches,decide_eq_true_eq] at h
  exact accept (h:=r.a+120) (a:=r.b+120) (k₀:=r.c) (k₁:=r.e) hP
    ⟨by omega,by omega⟩ ⟨h.2.2.1,h.2.2.2⟩ r.steps r.code hr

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

theorem BillSet.sound {x : BillSet} (hp : p.σ=5) (hi : i < 74)
    (hd : testDebit p ((i:ℝ)+40) j ≤ (f i j:ℝ)/1000000)
    (hx : x.approved f = true) (ha : x.matches w i j t k = true) (hr : Sufficient w t k) :
    costCheck p i j t k := by
  rw [BillSet.matches,decide_eq_true_eq] at ha
  rw [BillSet.approved,Bool.and_eq_true,decide_eq_true_eq] at hx
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈⟩ := ha
  rw [h₁] at hr
  obtain ⟨⟨h₉,h₁₀,h₁₁⟩,hs⟩ := hx
  split at hs
  · exact Tiny.meterBands_cost hp hi h₄ h₅ h₉ h₁₀ h₁₁ hd h₆ h₇ h₈ hr h₃ h₂ hs
  exact Quick.meterBands_cost hp hi h₄ h₅ h₉ h₁₀ h₁₁ hd h₆ h₇ h₈ hr h₃ h₂ hs

def opens (h i j t k : ℕ) :=
  let v := Saving.Hard.row h
  decide (h < 11963 ∧ Saving.Hard.I v = i ∧ Saving.Hard.J v = j ∧
    Saving.Hard.D v = t ∧ Saving.Hard.V v = k)

theorem opens_sound (h : opens n i j t k = true) : CaseId i j t k := by
  unfold opens at h
  dsimp only at h
  rw [decide_eq_true_eq] at h
  exact ⟨n,h⟩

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

def Book.entry (A : Book) (i j t k : ℕ) :=
  let e := A.planId i j t k
  let r := A.routeId j t k
  if e < A.plans then
    decide (r < A.routes ∧ A.floorIndex j ≤ i) && (A.r r).matches t k && (A.b e).matches (A.r r).w i j t k
  else opens (e-A.plans) i j t k

def Book.line (A : Book) (j t k : ℕ) :=
  !retains j t k || inspectAll (fun i => !chosen i j t k || A.entry i j t k) 74

def Book.covers (A : Book) (lo hi a b c e : ℕ) :=
  inspectAll (fun dj => inspectAll (fun dt => inspectAll (fun dk =>
    A.line (lo+dj) (a+dt) (c+dk)) (e-c)) (b-a)) (hi-lo)

def Book.done (A : Book) (f : ℕ → ℕ → ℕ) (lo hi a b c e : ℕ) :=
  A.locked && A.routesOK && A.paymentsOK f && A.covers lo hi a b c e

theorem Book.sound {A : Book} {lo hi a b c e : ℕ}
    (hp : p.σ=5) (hi' : i < 74) (hj : lo ≤ j) (hu : j < hi)
    (ht : a ≤ t) (hu' : t < b) (hk : c ≤ k) (hv : k < e)
    (hs : chosen i j t k = true) (hn : ¬CaseId i j t k)
    (hd : A.floorIndex j ≤ i → testDebit p ((i:ℝ)+40) j ≤ (f i j:ℝ)/1000000)
    (ha : A.done f lo hi a b c e = true) : costCheck p i j t k := by
  rw [done,Bool.and_eq_true,Bool.and_eq_true,Bool.and_eq_true] at ha
  obtain ⟨⟨⟨hl,hr⟩,hz⟩,hx⟩ := ha
  rw [locked,Bool.and_eq_true,decide_eq_true_eq] at hl
  have hP := secure (W:=A.W) hl.1 fun q => inspect_spec (fun h => ticketOK (ticket A.W A.tokens h)) hl.2 q.isLt
  unfold covers at hx
  have hj' := inspect_spec _ hx (by omega : j-lo < hi-lo)
  have ht' := inspect_spec _ hj' (by omega : t-a < b-a)
  have hy := inspect_spec _ ht' (by omega : k-c < e-c)
  have hret : retains j t k = true := by
    rw [chosen,Bool.and_eq_true,screens,decide_eq_true_eq] at hs
    exact hs.1.1
  simp only [Nat.add_sub_of_le hj,Nat.add_sub_of_le ht,Nat.add_sub_of_le hk,
    line,hret,Bool.not_true,Bool.false_or] at hy
  have hv' := inspect_spec _ hy hi'
  simp only [hs,Bool.not_true,Bool.false_or] at hv'
  unfold entry at hv'
  dsimp only at hv'
  split at hv' <;> rename_i he
  · rw [Bool.and_eq_true,Bool.and_eq_true,decide_eq_true_eq] at hv'
    unfold routesOK at hr
    unfold paymentsOK at hz
    have hr' := inspect_spec _ hr hv'.1.1.1
    have hz' := inspect_spec _ hz he
    have h₁ := Route.sound hP hr' hv'.1.2
    exact BillSet.sound hp hi' (hd hv'.1.1.2) hz' hv'.2 h₁
  exact False.elim (hn (opens_sound hv'))

end Atlas
end Wits.Gaussian.V14.Geo.Opening.IntegerFront.ConeLaw.Next.Each.Sharp

end
end

-- V14SharpSpan 9e773247c8ae58bd0f9464dbbe249966b6f990816611a2adc0b6a7fa99e17a42
section
open MeasureTheory ProbabilityTheory Set
noncomputable section
namespace Wits.Gaussian.V14.Geo.Opening.IntegerFront.ConeLaw.Next.Each.Sharp.Atlas
open Parameters Local Local.Low TableBound Real Trace Packet Central OuterTrial.Calc FrontObs
set_option maxHeartbeats 40000000
set_option maxRecDepth 36000
set_option Elab.async false
variable {p : Parameters} {i j t k h l n z N : ℕ} {f : ℕ → ℕ → ℕ} {A : Book}

theorem chosen_up (hs : chosen i j t k = true) (hi : i ≤ h) (he : spacing h = spacing i) :
    chosen h j t k = true := by
  rw [chosen,Bool.and_eq_true,screens,decide_eq_true_eq,checks,decide_eq_true_eq] at hs ⊢
  rw [width,he]
  rw [width] at hs
  unfold cap at hs ⊢
  exact ⟨⟨hs.1.1,hs.1.2.1,hs.1.2.2.1,
    fun h => hs.1.2.2.2.1 (by omega),
    fun h => hs.1.2.2.2.2.1 (by omega),
    fun h => hs.1.2.2.2.2.2 (by omega)⟩,by omega⟩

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

def Book.valid (A : Book) (i j t k : ℕ) :=
  ∃ r < A.routes, ∃ e < A.plans, (A.r r).matches t k = true ∧
    (A.b e).matches (A.r r).w i j t k = true ∧ A.floorIndex j ≤ i

theorem Book.span_sound (hl : l ≤ i) (hn : i < n)
    (he : ∀ h, i ≤ h → h < n → spacing h = spacing i)
    (hs : chosen i j t k = true) (hx : ¬CaseId i j t k)
    (hr : A.span j t k l N n = true) : A.valid i j t k := by
  induction N generalizing n with
  | zero =>
    rw [span,decide_eq_true_eq] at hr
    omega
  | succ N ih =>
    have hs' := chosen_up hs (by omega : i ≤ n-1) (he _ (by omega) (by omega))
    rw [span,if_neg (by omega : ¬n ≤ l),if_pos hs'] at hr
    dsimp only at hr
    split at hr <;> rename_i hz
    · rw [Bool.and_eq_true,Bool.and_eq_true,Bool.and_eq_true,decide_eq_true_eq] at hr
      obtain ⟨⟨⟨h₁,h₂⟩,h₃⟩,h₄⟩ := hr
      rw [BillSet.matches,decide_eq_true_eq] at h₃
      by_cases ha : i < max (A.b (A.planId (n-1) j t k)).l (A.floorIndex j)
      · exact ih ha (fun h h₁ h₂ => he h h₁ (by omega)) h₄
      refine ⟨_,h₁.1,_,hz,h₂,?_,by omega⟩
      rw [BillSet.matches,decide_eq_true_eq]
      exact ⟨h₃.1,by omega,by omega,h₃.2.2.2⟩
    rw [Bool.and_eq_true] at hr
    rcases lt_or_eq_of_le (by omega : i ≤ n-1) with ha|ha
    · exact ih ha (fun h h₁ h₂ => he h h₁ (by omega)) hr.2
    exact False.elim (hx (ha.symm ▸ opens_sound hr.1))

def Book.crossing (A : Book) (j t k : ℕ) :=
  !retains j t k || (A.span j t k 0 12 12 && A.span j t k 12 13 25 &&
    A.span j t k 25 15 40 && A.span j t k 40 34 74)

theorem Book.crossing_sound (hi : i < 74) (hs : chosen i j t k = true) (hx : ¬CaseId i j t k)
    (hr : A.crossing j t k = true) : A.valid i j t k := by
  have ht : retains j t k = true := by
    rw [chosen,Bool.and_eq_true,screens,decide_eq_true_eq] at hs
    exact hs.1.1
  simp only [crossing,ht,Bool.not_true,Bool.false_or,Bool.and_eq_true] at hr
  by_cases h₁ : i < 12
  · exact span_sound (Nat.zero_le _) h₁
      (fun h hlo hhi => by unfold spacing;split_ifs;omega) hs hx hr.1.1.1
  by_cases h₂ : i < 25
  · exact span_sound (by omega : 12 ≤ i) h₂
      (fun h hlo hhi => by unfold spacing;split_ifs <;> omega) hs hx hr.1.1.2
  by_cases h₃ : i < 40
  · exact span_sound (by omega : 25 ≤ i) h₃
      (fun h hlo hhi => by unfold spacing;split_ifs <;> omega) hs hx hr.1.2
  exact span_sound (by omega : 40 ≤ i) hi
    (fun h hlo hhi => by unfold spacing;split_ifs <;> omega) hs hx hr.2

def Book.crossings (A : Book) (lo hi a b c e : ℕ) :=
  inspectAll (fun dj => inspectAll (fun dt => inspectAll (fun dk =>
    A.crossing (lo+dj) (a+dt) (c+dk)) (e-c)) (b-a)) (hi-lo)

def Book.dealt (A : Book) (f : ℕ → ℕ → ℕ) (lo hi a b c e : ℕ) :=
  A.locked && A.routesOK && A.paymentsOK f && A.crossings lo hi a b c e

theorem Book.dealt_sound {lo hi a b c e : ℕ}
    (hp : p.σ=5) (hi' : i < 74) (hj : lo ≤ j) (hu : j < hi)
    (ht : a ≤ t) (hu' : t < b) (hk : c ≤ k) (hv : k < e)
    (hs : chosen i j t k = true) (hn : ¬CaseId i j t k)
    (hd : A.floorIndex j ≤ i → testDebit p ((i:ℝ)+40) j ≤ (f i j:ℝ)/1000000)
    (ha : A.dealt f lo hi a b c e = true) : costCheck p i j t k := by
  rw [dealt,Bool.and_eq_true,Bool.and_eq_true,Bool.and_eq_true] at ha
  obtain ⟨⟨⟨hl,hr⟩,hz⟩,hx⟩ := ha
  rw [locked,Bool.and_eq_true,decide_eq_true_eq] at hl
  have hP := secure (W:=A.W) hl.1 fun q => inspect_spec (fun h => ticketOK (ticket A.W A.tokens h)) hl.2 q.isLt
  unfold crossings at hx
  have hj' := inspect_spec _ hx (by omega : j-lo < hi-lo)
  have ht' := inspect_spec _ hj' (by omega : t-a < b-a)
  have hy := inspect_spec _ ht' (by omega : k-c < e-c)
  simp only [Nat.add_sub_of_le hj,Nat.add_sub_of_le ht,Nat.add_sub_of_le hk] at hy
  obtain ⟨r,h₁,e',h₂,h₃,h₄,h₅⟩ := crossing_sound hi' hs hn hy
  unfold routesOK at hr
  unfold paymentsOK at hz
  have hr' := inspect_spec _ hr h₁
  have hz' := inspect_spec _ hz h₂
  exact BillSet.sound hp hi' (hd h₅) hz' h₄ (Route.sound hP hr' h₃)

end Wits.Gaussian.V14.Geo.Opening.IntegerFront.ConeLaw.Next.Each.Sharp.Atlas

end
end

-- V14SharpBookRange 442d7dfdc5fe0ce87f632d7195175d3eb7b58a5d3516e1e32f789f77401d5bb6
section
open MeasureTheory ProbabilityTheory Set
noncomputable section
namespace Wits.Gaussian.V14.Geo.Opening.IntegerFront.ConeLaw.Next.Each.Sharp.Atlas
open Parameters Local Local.Low TableBound Real Trace Packet Central OuterTrial.Calc FrontObs
set_option maxHeartbeats 40000000
set_option maxRecDepth 36000
set_option Elab.async false

variable {p : Parameters} {A : Book} {f : ℕ → ℕ → ℕ} {i j t k : ℕ}
def right (j : ℕ) := Nat.sqrt (6400+(j+1)^2)+1
def verified (A : Book) (f : ℕ → ℕ → ℕ) (j : ℕ) :=
  A.dealt f j (j+1) (182-j) (right j) 0 32

def Priced (A : Book) (f : ℕ → ℕ → ℕ) (j : ℕ) :=
  ∀ {p : Parameters}, p.σ=5 → ∀ i, i < 74 → A.floorIndex j ≤ i →
    testDebit p ((i:ℝ)+40) j ≤ (f i j:ℝ)/1000000

def Ready (A : Book) (f : ℕ → ℕ → ℕ) (j : ℕ) :=
  verified A f j = true ∧ Priced A f j

def ClosedColumn (j : ℕ) := ∃ A f, Ready A f j

theorem finish (hl : A.locked = true) (hr : A.routesOK = true) (hm : A.paymentsOK f = true)
    (hc : A.crossings j (j+1) (182-j) (right j) 0 32 = true)
    (hd : Priced A f j) : ClosedColumn j := by
  refine ⟨A,f,?_,hd⟩
  rw [verified,Book.dealt,hl,hr,hm,hc]
  rfl

theorem closed_charge (hc : ClosedColumn j) (hp : p.σ=5) (hi : i < 74)
    (hk : k < 32) (hs : chosen i j t k = true) (hn : ¬CaseId i j t k) : costCheck p i j t k := by
  obtain ⟨A,f,hx,hd⟩ := hc
  have hr := hs
  rw [chosen,Bool.and_eq_true,screens,decide_eq_true_eq] at hr
  have h := hr.1.1
  rw [retains,decide_eq_true_eq] at h
  have ht : t < right j := by
    apply Nat.lt_succ_of_le
    apply Nat.le_sqrt.mpr
    rw [← sq]
    omega
  exact Book.dealt_sound (A:=A) (f:=f) hp hi (le_refl j) (Nat.lt_succ_self j)
    (by omega : 182-j ≤ t) ht (Nat.zero_le _) hk hs hn (hd hp i hi) hx

theorem closed_range (hc : ∀ j, 86 ≤ j → j ≤ 135 → ClosedColumn j)
    (hp : p.σ=5) (hi : i < 74) (hj : 86 ≤ j) (hu : j ≤ 135) (hk : k < 32)
    (hs : chosen i j t k = true) (hn : ¬CaseId i j t k) : costCheck p i j t k :=
  closed_charge (hc j hj hu) hp hi hk hs hn

end Wits.Gaussian.V14.Geo.Opening.IntegerFront.ConeLaw.Next.Each.Sharp.Atlas

end
end

-- V14SharpCross f2674d224626bc5042d6cca0e7ba704ff65befeb2337ee91393a01a7fb0c1542
section
open MeasureTheory ProbabilityTheory Set
noncomputable section
namespace Wits.Gaussian.V14.Geo.Opening.IntegerFront.ConeLaw.Next.Each.Sharp.Atlas
open Parameters Local Local.Low TableBound Real Trace Packet Central OuterTrial.Calc FrontObs
set_option maxHeartbeats 40000000
set_option maxRecDepth 36000
set_option Elab.async false

theorem scan_all {g : ℕ → Bool} {n : ℕ} (h : ∀ k < n, g k = true) : inspectAll g n = true := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [inspectAll,Bool.and_eq_true]
    exact ⟨h _ (by omega),ih (fun k hk => h k (by omega))⟩

def sweep (A : Book) (j t : ℕ) := inspectAll (fun k => A.crossing j t k) 32

theorem of_sweeps {A : Book} {j : ℕ}
    (h : ∀ t, 182-j ≤ t → t < right j → sweep A j t = true) :
    A.crossings j (j+1) (182-j) (right j) 0 32 = true := by
  unfold Book.crossings
  apply scan_all
  intro dj hdj
  apply scan_all
  intro dt hdt
  apply scan_all
  intro dk hdk
  have ht := h (182-j+dt) (by omega) (by omega)
  unfold sweep at ht
  rw [show j+dj=j by omega,Nat.zero_add]
  exact inspect_spec _ ht hdk

end Wits.Gaussian.V14.Geo.Opening.IntegerFront.ConeLaw.Next.Each.Sharp.Atlas

end
end
open MeasureTheory Set
noncomputable section
namespace Wits.Gaussian.V14.Geo.Opening.IntegerFront.ConeLaw.Next.Each.Sharp.Atlas
open Parameters Local Local.Low Trace Packet PacketEstimate
set_option maxHeartbeats 9000000
set_option maxRecDepth 48000
set_option Elab.async false
variable {p : Parameters}

def PaidRange (p : Parameters) (L H : ℕ) : Prop :=
  ∀ {i j t k : ℕ}, i < 74 → L ≤ j → j < H → t < 201 → k < 32 →
    chosen i j t k = true → ¬CaseId i j t k → costCheck p i j t k

theorem PaidRange.link {L M H : ℕ} (a : PaidRange p L M) (b : PaidRange p M H) :
    PaidRange p L H := by
  intro i j t k hi hl hu ht hk hh hn
  rcases lt_or_ge j M with h|h
  · exact a hi hl h ht hk hh hn
  exact b hi h hu ht hk hh hn

theorem by_columns {L H : ℕ} (hp : p.σ=5)
    (cols : ∀ j, L ≤ j → j < H → ClosedColumn j) : PaidRange p L H := by
  intro i j t k hi hl hu _ hk h hn
  exact closed_charge (cols j hl hu) hp hi hk h hn


theorem entire_iff_paid (p : Parameters) : Opening.Entire p ↔ PaidRange p 86 167 := by
  rw [entire_iff]
  constructor
  · intro h i j t k hi hl hu ht hk hs hn
    exact (h i j t k (by omega) hl (by omega) (by omega) (by omega) hs).resolve_right hn
  intro h i j t k hi hl hu ht hk hs
  by_cases hc : CaseId i j t k
  · exact Or.inr hc
  exact Or.inl (h (by omega) hl (by omega) (by omega) (by omega) hs hc)

theorem entire_from_columns (hp : p.σ=5)
    (hc : ∀ j, 86 ≤ j → j < 136 → ClosedColumn j)
    (h₁ : PaidRange p 136 162) (h₂ : PaidRange p 162 167) : Opening.Entire p :=
  (entire_iff_paid p).mpr (PaidRange.link (PaidRange.link (by_columns hp hc) h₁) h₂)

end Wits.Gaussian.V14.Geo.Opening.IntegerFront.ConeLaw.Next.Each.Sharp.Atlas
end
