/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14CP98Proof011_T
public import WitsBenchmark.V14CP98Pure047_M
public import WitsBenchmark.V14CP98Pure050_F_M

@[expose] public section

/- V14FitPathAffineMinimum -/
section

namespace Wits.Gaussian.V14.FitPath.Affine.Mix
open Local Local.Numbers Local.Route Local.Table Local.Chain Local.Location Local.Marked
set_option maxHeartbeats 1200000
set_option Elab.async false
variable {x y : Fin 1201} {t : Fin 19} {l r : Fin 51}
variable {d e c w a : ℕ}

def uses (c : ℕ) (b : Bool) := b = true → c < 1450000
def minimum (c w : ℕ) (b : Bool) :=
  if b then pay w c else if c < 1450000 then pay w 1450000 - 1 else pay w c

theorem joint (w a : ℕ) : pay w 1450000 - 1 ≤ pay w a + pay w (1450000-a) := by
  have h := Nat.mul_le_mul_left w (show 1450000 ≤ a + (1450000-a) by omega)
  rw [Nat.mul_add] at h
  unfold pay
  omega

theorem choose (ha : c ≤ a) (w d e : ℕ) :
    ∃ b, uses c b ∧ (if b then e else d) + minimum c w b ≤ d + mixed (e-d) a w := by
  have hm : pay w c ≤ pay w a := Nat.div_le_div_right (Nat.mul_le_mul_left _ ha)
  change ∃ b, uses c b ∧ (if b then e else d) + minimum c w b ≤
    d + (pay w a + min (e-d) (pay w (1450000-a)))
  by_cases hc : c < 1450000
  · rcases le_total (e-d) (pay w (1450000-a)) with h|h
    · exact ⟨true,fun _ => hc,by simp only [minimum,if_true];omega⟩
    exact ⟨false,by simp [uses],by
      have := joint w a
      simp only [minimum,Bool.false_eq_true,if_false,if_pos hc]
      omega⟩
  exact ⟨false,by simp [uses],by simp only [minimum,Bool.false_eq_true,if_false,if_neg hc];omega⟩

def tile (x y : Fin 1201) (t : Fin 19) (l r : Fin 51) (c n : ℕ) (b : Bool) :=
  Need (redAt x t) (greenAt y l r) + (prior x.val:ℤ) + lost b x.val y.val t.val n ≤
    (free b y.val l.val:ℤ) + minimum c (weight y.val l.val r.val) b

theorem weaken (hn : y.val-x.val-l.val-39 ≤ n ∨ 73 ≤ n)
    (b : Bool) (h : tile x y t l r c n b) :
    tile x y t l r c (min (y.val-x.val-l.val-39) 73) b := by
  have hd : lost b x.val y.val t.val (min (y.val-x.val-l.val-39) 73) ≤
      lost b x.val y.val t.val n := by
    apply Finset.sum_le_sum_of_subset
    intro i hi
    rw [Finset.mem_Ico] at hi ⊢
    omega
  unfold tile at *
  omega

theorem key (hs : Legal x y t) (hc : c ≤ mixedEntry (y.val-x.val) (16+t.val))
    (h : ∀ b, uses c b → tile x y t l r c (min (y.val-x.val-l.val-39) 73) b) :
    Need (redAt x t) (greenAt y l r) ≤ (dgFee (redAt x t) (greenAt y l r) t:ℤ) := by
  obtain ⟨b,hb,hp⟩ := choose hc (weight y.val l.val r.val) (gap false x.val y.val t.val l.val)
    (gap true x.val y.val t.val l.val)
  rw [dg_eq hs l r]
  have hx := h b hb
  have he := exact_gap b hs.1 l.isLt t.val
  rw [truncate b _ _ t _] at he
  unfold tile at hx
  cases b <;> simp only [Bool.false_eq_true,if_true,if_false] at hp ⊢ <;> omega

def RateChecks := ∀ (x y : Fin 1201) (t : Fin 19), Legal x y t → ∀ (l r : Fin 51) (b : Bool),
  uses (Anchor.fee (y.val-x.val) t.val) b →
  tile x y t l r (Anchor.fee (y.val-x.val) t.val) (min (y.val-x.val-l.val-39) 73) b

theorem apply_rates (ha : ∀ (s : ℕ) (t : Fin 19), Anchor.fee s t.val ≤ mixedEntry s (16+t.val))
    (hr : RateChecks) : DG ∧ GD := by
  apply both
  intro x y t hs l r
  exact key hs (ha _ _) (hr x y t hs l r)

end Wits.Gaussian.V14.FitPath.Affine.Mix
end

/- V14FitPathLaneShift -/
section

namespace Wits.Gaussian.V14.FitPath.Lane
open Pool
set_option maxHeartbeats 850000
set_option Elab.async false
variable {x y i k : ℕ}

theorem and (x y i : ℕ) : read (x &&& y) i = (read x i &&& read y i) := by
  rw [Pool.read,Pool.read,Pool.read,base,Nat.shiftRight_and_distrib,Nat.and_mod_two_pow]

theorem divide (x : ℕ) (hk : k ≤ 64) (hi : i < 1203) :
    read (floor x k) i = read x i / 2^k := by
  have hh : 2^(64-k)-1 < base := by
    have ht : 0 < 2^(64-k) := pow_pos (by decide) _
    have hs : 2^(64-k) ≤ base := Nat.pow_le_pow_right (by decide) (Nat.sub_le _ _)
    omega
  rw [floor,and,same hh hi,Nat.and_two_pow_sub_one_eq_mod,
    Pool.read,Pool.read,Nat.mod_mod_of_dvd _ (show 2^(64-k) ∣ base from pow_dvd_pow 2 (Nat.sub_le 64 k)),
    ←Nat.shiftRight_add,Nat.add_comm k,Nat.shiftRight_add,Nat.shiftRight_eq_div_pow,
    base,show 2^64=2^k*2^(64-k) by rw [←pow_add,Nat.add_sub_of_le hk],
    Nat.mod_mul_right_div_self]

theorem equal_in (x : ℕ) (hi : i < 1203) : read (x % modulus) i = read x i := by
  rw [equal,reduced _ hi]

theorem ordered (hx : ∀ i < 1203, read x i < top) (hy : ∀ i < 1203, read y i < top)
    (ht : order x y = true) (hi : i < 1203) : read y i ≤ read x i := by
  rw [order,test,beq_iff_eq] at ht
  have he := congrArg (fun n : ℕ => n.testBit (64*i+63)) ht
  have inv : mask-y%modulus = pack (fun i => top-read y i) 1203 := by
    have hv : pack (fun i => top-read y i) 1203 + pack (read y) 1203 = mask := by
      rw [←plus,mask,←constant,expand,expand]
      exact Finset.sum_congr rfl (fun j hj =>
        congrArg (fun m => m*base^j) (Nat.sub_add_cancel (hy j (Finset.mem_range.mp hj)).le))
    rw [unpack,←equal] at hv
    rw [←hv,Nat.add_sub_cancel]
  have hm (k : ℕ) (hk : k < 1203) : read (mask-y%modulus) k = top-read y k := by
    rw [inv,get _ (fun j _ => lt_of_le_of_lt (Nat.sub_le _ _) (by decide)) hk]
  have hc (k : ℕ) (hk : k < 1203) :
      read (mask-y%modulus) k + read x k < base := by
    rw [hm k hk]
    exact lt_of_lt_of_le (Nat.add_lt_add_of_le_of_lt (Nat.sub_le _ _) (hx k hk)) (by decide)
  rw [Nat.testBit_and,mask_bit hi,Bool.and_true,bit,add hc hi,hm i hi] at he
  have ht' : top ≤ top-read y i+read x i := by
    by_contra! ha
    rw [Nat.testBit_lt_two_pow ha] at he
    contradiction
  have := hy i hi
  omega

end Wits.Gaussian.V14.FitPath.Lane
end

/- V14FitPathAffineLeak -/
section

namespace Wits.Gaussian.V14.FitPath.Affine.Mix
open Local Local.Numbers Local.Route Local.Table Local.Chain Local.Location Local.Marked Pool
set_option maxHeartbeats 2000000
set_option Elab.async false
variable {x y d m : ℕ}

theorem profiles : ∀ t : Fin 19, ∀ d : Fin 74,
    profile t.val d.val = profileInt (16+t.val) d.val := by decide +kernel

theorem slope_bound (b : Bool) (s t d : ℕ) : slope b s t d ≤ 80000000 := by
  have he : capAt b s d ≤ 45000000 := by unfold capAt;split <;> decide
  unfold slope
  omega

theorem penalty (p a c : ℕ) :
    2^27*(pay p c-pay p (min a c)) ≤ ( (c-a)*2^27+99999999)/10^8*p + 2^27 := by
  let u := ( (c-a)*2^27+99999999)/10^8
  have hx : c = min a c + (c-a) := by omega
  have hm : p*c = p*min a c + p*(c-a) := by rw [←Nat.mul_add,←hx]
  have hu : (c-a)*2^27 ≤ 10^8*u := by unfold u;omega
  have hv := Nat.mul_le_mul_left p hu
  have he : p*((c-a)*2^27) ≤ 10^8*(u*p) := by rw [mul_comm u,←mul_assoc, mul_comm (10^8)];linarith only [hv]
  change 2^27*(pay p c-pay p (min a c)) ≤ u*p + 2^27
  rw [←Nat.mul_assoc] at he
  unfold pay
  omega

theorem impact (b : Bool) (t : Fin 19) (hs : x ≤ y) (hd : d ≤ 73) :
    2^27*deduction b x y t.val (x+d) ≤
      slope b (y-x) t.val d * pointMass ((x:ℤ)-600+Gallop.side false d) + 2^27 := by
  have he := profiles t ⟨d,by omega⟩
  dsimp only at he
  have hp : limit b y (x+d) = capAt b (y-x) d := by
    unfold limit capAt
    simp only [show y ≤ x+d+89 ↔ y-x ≤ d+89 by omega]
  rw [deduction,Mix.base,term,hp,Nat.add_sub_cancel_left,slope,he]
  rw [Gallop.side,if_neg (by decide),at_site (i:=x+d) (by omega)]
  exact penalty _ _ _

theorem raw_loss (b : Bool) (t : Fin 19) (hs : x ≤ y) :
    2^27*lost b x y t.val 73 ≤
      Gallop.sumAt false (slope b (y-x) t.val) 73 x + 73*2^27 := by
  have he : lost b x y t.val 73 =
      ∑ d ∈ Finset.Icc 1 73, deduction b x y t.val (x+d) := by
    symm
    refine Finset.sum_bij (fun d _ => x+d) ?_ ?_ ?_ ?_
    · intro i hi; rw [Finset.mem_Icc] at hi;rw [Finset.mem_Ico];omega
    · intro i _ j _ h;omega
    · intro i hi
      rw [Finset.mem_Ico] at hi
      refine ⟨i-x,Finset.mem_Icc.mpr (by omega),?_⟩;omega
    intros
    rfl
  have hh := Finset.sum_le_sum (s:=Finset.Icc 1 73)
    (fun d hd => impact b t hs (Finset.mem_Icc.mp hd).2)
  rw [←Finset.mul_sum,Finset.sum_add_distrib,Finset.sum_const,Nat.card_Icc,smul_eq_mul] at hh
  rw [he]
  exact hh

theorem losses (b : Bool) (t : Fin 19) (hs : x ≤ y) (hi : x < 1203) :
    lost b x y t.val 73 ≤ read (leaks b (y-x) t.val) x + 73 := by
  rw [leaks,Lane.divide _ (by decide) hi,
    Gallop.fold_read false (slope b (y-x) t.val) (fun d _ => slope_bound _ _ _ d) (by decide) hi]
  have hh := raw_loss b t hs
  omega

end Wits.Gaussian.V14.FitPath.Affine.Mix
end

/- V14FitPathAffineClear -/
section

namespace Wits.Gaussian.V14.FitPath.Affine.Mix
open Local Local.Numbers Local.Route Local.Table Local.Chain Local.Location Local.Marked Pool
set_option maxHeartbeats 850000
set_option Elab.async false
variable {x y i s t : ℕ}

theorem quiet : ∀ j : Fin 19, 35000000 ≤ profileInt (16+j.val) (60-j.val) := by decide +kernel

theorem tiny (b : Bool) (j : Fin 19) (hs : 163 ≤ y-x) (hx : x < 40+j.val) :
    lost b x y j.val 73 = 0 := by
  refine Finset.sum_eq_zero ?_
  intro i hi
  rw [Finset.mem_Ico] at hi
  rcases lt_or_ge i 100 with h|h
  · have he : pw i = 0 := by rw [pw,if_neg (by unfold FitPath.dist;omega)]
    simp [deduction,Mix.base,term,he,pay]
  have he : limit b y i = 35000000 := by rw [limit,if_neg (by omega)]
  have hh : 35000000 ≤ profileInt (16+j.val) (i-x) :=
    (quiet j).trans (profile_rises (by omega) (by omega))
  rw [deduction,Mix.base,term,he,min_eq_right hh,Nat.sub_self]

theorem buffer_eq (s t : ℕ) (hi : i < 1203) :
    read (buffer s t) i = if 163 ≤ s ∧ i < 40+t then 0 else 73 := by
  rw [buffer]
  split
  next h =>
    rcases lt_or_ge i (40+t) with hh|hh
    · rw [Lane.blank _ hh,if_pos ⟨h,hh⟩]
    obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le hh
    rw [Lane.lift,Lane.same (by decide) (by omega),if_neg (by omega)]
  next h => rw [Lane.same (by decide) hi,if_neg (by omega)]

theorem leak_bound (b : Bool) (s t : ℕ) (hi : i < 1203) :
    read (leaks b s t) i ≤ 137438953472 := by
  have hh (x : ℕ) : read x i < Pool.base := Nat.mod_lt _ (by decide)
  rw [leaks,Lane.divide _ (by decide) hi]
  exact Nat.div_le_div_right (hh _).le

theorem loss_eq (b : Bool) (s t : ℕ) (hi : i < 1203) :
    read (lossWord b s t) i = read (leaks b s t) i +
      (if 163 ≤ s ∧ i < 40+t then 0 else 73) := by
  rw [lossWord,Lane.add _ hi,buffer_eq _ _ hi]
  intro i' hi'
  apply lt_of_le_of_lt (Nat.add_le_add (leak_bound b s t hi') (show read (buffer s t) i' ≤ 73 by
    rw [buffer_eq _ _ hi'];split <;> decide))
  decide

theorem loss_bound (b : Bool) (s t : ℕ) (hi : i < 1203) :
    read (lossWord b s t) i ≤ 140000000000 := by
  rw [loss_eq _ _ _ hi]
  have := leak_bound b s t hi
  split <;> omega

theorem loss_le (b : Bool) (j : Fin 19) (hs : x ≤ y) (hi : x < 1203) :
    lost b x y j.val 73 ≤ read (lossWord b (y-x) j.val) x := by
  rw [loss_eq _ _ _ hi]
  split
  next h => rw [tiny b j h.1 h.2];exact Nat.zero_le _
  exact losses b j hs hi

theorem paid_up (b : Bool) (c m : ℕ) :
    pay m (effective c b) ≤ minimum c m b + charge c b := by
  unfold effective minimum charge
  cases b
  · simp only [Bool.false_eq_true,if_false]
    split
    next h => rw [max_eq_right h.le];omega
    next h => rw [max_eq_left (by omega)];omega
  simp

end Wits.Gaussian.V14.FitPath.Affine.Mix
end

/- V14FitPathAffineSky -/
section

namespace Wits.Gaussian.V14.FitPath.Affine.Mix
open Pool
set_option maxHeartbeats 1300000
set_option Elab.async false
variable {i a b k l u x y : ℕ} {f g : ℕ → ℕ}

def Law (x k : ℕ) (f : ℕ → ℕ) :=
  ∀ i < 1203, read x i = f i ∧ f i ≤ k

theorem Law.add (h : Law x a f) (d : Law y b g) (hc : a+b < Pool.base) :
    Law (x+y) (a+b) (fun i => f i + g i) := by
  have hs (n : ℕ) (hn : n < 1203) : read x n + read y n < Pool.base := by
    rw [(h n hn).1,(d n hn).1]
    exact lt_of_le_of_lt (Nat.add_le_add (h n hn).2 (d n hn).2) hc
  intro i hi
  rw [Lane.add hs hi,(h i hi).1,(d i hi).1]
  exact ⟨rfl,Nat.add_le_add (h i hi).2 (d i hi).2⟩

theorem Law.mul (h : Law x a f) (k : ℕ) (hc : k*a < Pool.base) :
    Law (k*x) (k*a) (fun i => k*f i) := by
  have hs (n : ℕ) (hn : n < 1203) : k*read x n < Pool.base := by
    rw [(h n hn).1]
    exact lt_of_le_of_lt (Nat.mul_le_mul_left k (h n hn).2) hc
  intro i hi
  rw [Lane.mul hs hi,(h i hi).1]
  exact ⟨rfl,Nat.mul_le_mul_left k (h i hi).2⟩

theorem Law.boost (h : Law x a f) (hb : a ≤ b) : Law x b f := fun i hi =>
  ⟨(h i hi).1,(h i hi).2.trans hb⟩

theorem Law.top (h : Law x a f) (ha : a < Lane.top) (i : ℕ) (hi : i < 1203) :
    read x i < Lane.top := by rw [(h i hi).1];exact lt_of_le_of_lt (h i hi).2 ha

theorem Law.const (k : ℕ) (hk : k < Pool.base) : Law (k*Lane.ones) k (fun _ => k) :=
  fun _ hi => ⟨Lane.same hk hi,le_rfl⟩

theorem Law.pad (h : Law x a f) (k : ℕ) :
    Law (x <<< (64*k)) a (fun i => if k ≤ i then f (i-k) else 0) := by
  intro i hi
  dsimp only
  rcases lt_or_ge i k with hh|hh
  · rw [Lane.blank _ hh,if_neg (by omega)]
    exact ⟨rfl,Nat.zero_le _⟩
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le hh
  rw [Lane.lift,if_pos hh,Nat.add_sub_cancel_left]
  exact h d (by omega)

theorem Law.zero : Law 0 k (fun _ => 0) := by
  intro i _
  exact ⟨by simp [Pool.read],Nat.zero_le _⟩

theorem unit_price (n : ℕ) (hi : i < 1203) :
    read (units n) i = if i < n then 1 else 0 := by
  have he : 1 <<< (64*n) = Pool.base^n := by
    rw [Nat.shiftLeft_eq,one_mul,pow_mul];rfl
  rw [units,he]
  split
  next h =>
    rw [chunk,Nat.mod_mod_of_dvd _ (pow_dvd_pow Pool.base (show i+1 ≤ n from h)),←chunk]
    simpa only [one_mul] using Lane.same (by decide : 1 < Pool.base) hi
  next h =>
    rw [digits,Nat.div_eq_of_lt ((Nat.mod_lt _ (pow_pos (by decide) _)).trans_le
      (Nat.pow_le_pow_right (by decide) (show n ≤ i by omega))),Nat.zero_mod]

def band (l u k i : ℕ) := if l ≤ i ∧ i < u then k else 0

theorem costBand (l u : ℕ) (hk : k < Pool.base) :
    Law (spread l u k) k (band l u k) := by
  have hb : Law (units (u-l)) 1 (fun i => if i < u-l then 1 else 0) := by
    intro i hi
    exact ⟨unit_price _ hi,by dsimp;split <;> decide⟩
  have hv := (hb.pad l).mul k (by rw [mul_one];exact hk)
  rw [mul_one] at hv
  intro i hi
  have hh : k * (if l ≤ i then if i-l < u-l then 1 else 0 else 0) = band l u k i := by
    unfold band
    split_ifs <;> simp only [mul_one,mul_zero] <;> omega
  rw [←hh]
  exact hv i hi

theorem costOptional (p : Prop) [Decidable p] (l u : ℕ) (hk : k < Pool.base) :
    Law (if p then spread l u k else 0) k (fun i => if p then band l u k i else 0) := by
  by_cases h : p
  · simp only [if_pos h];exact costBand _ _ hk
  simp only [if_neg h]
  exact Law.zero

end Wits.Gaussian.V14.FitPath.Affine.Mix
end

/- V14FitPathAffineClock -/
section

namespace Wits.Gaussian.V14.FitPath.Affine.Mix
open Pool
set_option exponentiation.threshold 1500
set_option maxHeartbeats 1800000
set_option Elab.async false
variable {i n x s k : ℕ} {f : ℕ → ℕ}

theorem Law.low (h : Law x k f) (n : ℕ) :
    Law ((x % Lane.modulus) >>> (64*n)) k
      (fun i => if n+i < 1203 then f (n+i) else 0) := by
  intro i hi
  rw [Lane.shift]
  dsimp only
  split
  next hl =>
    rw [Lane.equal,Lane.reduced _ hl]
    exact h _ hl
  next hl =>
    rw [digits,Nat.div_eq_of_lt (show x % Lane.modulus < Pool.base^(n+i) from by
      rw [Lane.equal]
      exact (Nat.mod_lt _ (pow_pos (by decide) _)).trans_le (Nat.pow_le_pow_right (by decide) (by omega))),
      Nat.zero_mod]
    exact ⟨rfl,Nat.zero_le _⟩

theorem Law.opened (h : Law x k f) (n : ℕ) (hi : n+i < 1203) :
    read ((x % Lane.modulus) >>> (64*n)) i = f (n+i) := by
  rw [(h.low n i (by omega)).1]
  exact if_pos hi

theorem Law.limit (h : Lane.limit x k = true) (hk : k < 2^63) :
    Law x k (read x) := fun _ hi => ⟨rfl,Lane.bound hk h hi⟩

def stacked (s i : ℕ) :=
  (if s ≤ 140 then band (400-s) (437-s) 16715569584 i else 0) +
  (if s ≤ 145 then band (437-s) (471-s) 16722773451 i else 0) +
  band ((if s ≤ 145 then 471 else 470)-s) (500-s) 16698930006 i +
  band (500-s) 701 16800307992 i + band 701 731 16698930006 i

theorem bands (s : ℕ) : Law (tollWord s) 85000000000 (stacked s) := by
  have h₁ := costOptional (s ≤ 140) (400-s) (437-s) (by decide : 16715569584 < Pool.base)
  have h₂ := costOptional (s ≤ 145) (437-s) (471-s) (by decide : 16722773451 < Pool.base)
  have h₃ := costBand ((if s ≤ 145 then 471 else 470)-s) (500-s) (by decide : 16698930006 < Pool.base)
  have h₄ := costBand (500-s) 701 (by decide : 16800307992 < Pool.base)
  have h₅ := costBand 701 731 (by decide : 16698930006 < Pool.base)
  exact ((((h₁.add h₂ (by decide)).add h₃ (by decide)).add h₄ (by decide)).add h₅
    (by decide)).boost (by decide)

theorem mark_value (hs : s < 200) (i : ℕ) : stacked s i = toll i (i+s) := by
  unfold stacked toll band
  rw [Nat.add_sub_cancel_left]
  by_cases h : s ≤ 140
  · simp only [if_pos h,if_pos (show s ≤ 145 by omega),and_true]
    split_ifs <;> omega
  by_cases h' : s ≤ 145
  · simp only [if_neg h,if_pos h',and_true,and_false,if_false]
    split_ifs <;> omega
  simp only [if_neg h,if_neg h',and_false,if_false]
  split_ifs <;> omega

theorem toll_law (hs : s < 200) : Law (tollWord s) 17000000000 (fun i => toll i (i+s)) := by
  intro i hi
  rw [(bands s i hi).1,mark_value hs]
  exact ⟨rfl,by dsimp only;unfold toll;split_ifs <;> decide⟩

end Wits.Gaussian.V14.FitPath.Affine.Mix
end

/- V14FitPathLaneFlip -/
section

namespace Wits.Gaussian.V14.FitPath.Lane
open Pool
set_option maxHeartbeats 1000000
set_option exponentiation.threshold 80000
set_option Elab.async false
variable {u z i k n : ℕ}

theorem prefix_word (u z : ℕ) (h : i < n) :
    read (u + (z <<< (64*n))) i = read u i := by
  obtain ⟨t,ht⟩ := pow_dvd_pow base (show i+1 ≤ n from h)
  rw [chunk,chunk,Nat.shiftLeft_eq,show 2^(64*n)=base^n by rw [pow_mul]; rfl,
    ht,mul_comm (base^(i+1)) t,←mul_assoc,Nat.add_mul_mod_self_right]

theorem suffix_word (z i : ℕ) (hu : u < base^n) :
    read (u + (z <<< (64*n))) (n+i) = read z i := by
  rw [digits,digits,Nat.shiftLeft_eq,show 2^(64*n)=base^n by rw [pow_mul]; rfl,
    pow_add,←Nat.div_div_eq_div_mul,Nat.add_mul_div_right _ _ (pow_pos (by decide) n),
    Nat.div_eq_of_lt hu,zero_add]

theorem rev_size (k x : ℕ) : rev k x < base^(2^k) := by
  induction k generalizing x with
  | zero => rw [rev,pow_zero,pow_one]; exact Nat.mod_lt _ (by decide)
  | succ k ih =>
    have hp := Nat.add_lt_add_right (ih (x >>> (64*2^k))) (rev k x * base^(2^k))
    rw [rev,pow_succ,mul_two,pow_add]
    rw [Nat.shiftLeft_eq,show 2^(64*2^k)=base^(2^k) by rw [pow_mul];rfl]
    apply hp.trans_le
    rw [add_comm,←Nat.succ_mul]
    exact Nat.mul_le_mul_right _ (ih x)

theorem rev_read (x : ℕ) (hi : i < 2^k) : read (rev k x) i = read x (2^k-1-i) := by
  induction k generalizing i x with
  | zero =>
    have hz : i = 0 := by rw [pow_zero] at hi;omega
    rw [hz,pow_zero,Nat.sub_self,Nat.sub_zero,rev,digits,digits,pow_zero,Nat.div_one,
      Nat.div_one,base,Nat.mod_mod]
  | succ k ih =>
    rw [pow_succ] at hi
    rw [rev,pow_succ]
    rcases lt_or_ge i (2^k) with h|h
    · rw [prefix_word _ _ h,ih _ h,shift]
      congr 1
      omega
    obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le h
    rw [suffix_word _ _ (rev_size _ _),ih _ (by omega)]
    congr 1
    omega

theorem reverse (x : ℕ) (hi : i ≤ 1200) : read (flip x) i = read x (1200-i) := by
  rw [flip,shift,rev_read _ (show 847+i < 2^11 by omega)]
  congr 1
  omega

theorem flip_size (x : ℕ) : flip x < base^1201 := by
  rw [flip,Nat.shiftRight_eq_div_pow,show 2^(64*847)=base^847 from by decide +kernel,
    Nat.div_lt_iff_lt_mul (pow_pos (by decide) _),←pow_add]
  exact rev_size 11 x

theorem compact (x : ℕ) : flip x < modulus := by
  rw [equal]
  exact (flip_size x).trans_le (Nat.pow_le_pow_right (by decide) (by decide))

theorem void (x : ℕ) (hi : 1200 < i) : read (flip x) i = 0 := by
  rw [digits,Nat.div_eq_of_lt ((flip_size x).trans_le (Nat.pow_le_pow_right (by decide) hi)),
    Nat.zero_mod]

end Wits.Gaussian.V14.FitPath.Lane
end
