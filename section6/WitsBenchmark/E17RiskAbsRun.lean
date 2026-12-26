/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.E17RiskAbs
public import WitsBenchmark.CP85TallyTrialBins_M

@[expose] public section

/-! E.17, risk above 21, step 2: integer trapezoid sums at the knots `n/400` and their soundness. -/
open MeasureTheory ProbabilityTheory Set
noncomputable section
namespace Wits.Gaussian.V14.Inward.Reach.Joint.CutData.Sweep.Light.Risk
open Adjacent
set_option maxHeartbeats 1000000
set_option maxRecDepth 100000
set_option autoImplicit false
set_option exponentiation.threshold 200000

/-! ### Tables -/
def TC (n : ℕ) : ℕ := Nat.land (Nat.shiftRight TCP (Nat.mul 40 n)) 1099511627775
def TV (n : ℕ) : ℕ := Nat.land (Nat.shiftRight TVP (Nat.mul 56 n)) 72057594037927935

def tTC (n : ℕ) : Bool := Nat.ble (Nat.mul (Nat.mul 2040 (exHi n 0 800)) 268435456)
  (Nat.add (Nat.mul (Nat.mul (TC n) 99490) V160) (Nat.mul 479157288960 V160))
def tTV₁ (n : ℕ) : Bool := Nat.ble (Nat.mul (Nat.mul 1680 (exHi (Nat.mul 21 n) 17640 2000)) 10485760000)
  (Nat.mul (Nat.mul (TV n) 3979600) V160)
def tTV₂ (n : ℕ) : Bool := Nat.ble (Nat.mul (Nat.mul (Nat.add n 1680) (exHi (Nat.mul 21 (Nat.add n 1280)) 17640 2000)) 10485760000)
  (Nat.mul (Nat.mul (TV (Nat.add n 1280)) 3979600) V160)
def tTV₃ (n : ℕ) : Bool := Nat.ble (Nat.mul (Nat.mul (Nat.add n 2080) (exHi (Nat.mul (Nat.add n 1680) (Nat.add n 1680)) 0 320000)) 10485760000)
  (Nat.mul (Nat.mul (TV (Nat.add n 1680)) 3979600) V160)
theorem kTC : allB 2001 tTC = true := by decide +kernel
theorem kTV₁ : allB 1281 tTV₁ = true := by decide +kernel
theorem kTV₂ : allB 401 tTV₂ = true := by decide +kernel
theorem kTV₃ : allB 321 tTV₃ = true := by decide +kernel

theorem TC_ok {n : ℕ} (hn : n < 2001) : capD ((n:ℝ)/400)/0.9949*2^28 ≤ TC n := by
  have h₁ := leR (allB_ok kTC n hn)
  have h₂ := exHi_ok (a:=n) (b:=0) (q:=800) (by norm_num) (by omega)
  have h₃ : capD ((n:ℝ)/400) = 0.0204*Real.exp (((n:ℝ)-(0:ℕ))/(800:ℕ))-0.01785 := by
    unfold capD
    rw [show 0.5*((n:ℝ)/400)=((n:ℝ)-(0:ℕ))/(800:ℕ) by push_cast;ring]
    ring
  simp only [Nat.mul_eq,Nat.add_eq,Nat.cast_mul,Nat.cast_add,V160_eq] at h₁
  rw [h₃]
  generalize Real.exp (((n:ℝ)-(0:ℕ))/(800:ℕ)) = X at h₂ ⊢
  generalize ((exHi n 0 800:ℕ):ℝ) = Y at h₁ h₂
  push_cast at h₁
  rw [div_mul_eq_mul_div,div_le_iff₀ (by norm_num)]
  linarith only [h₁,h₂]

theorem price_eq (z : ℝ) : unknownPrice z = max 4.2 (z+1)*Real.exp (ex z) := rfl

theorem tv_core {T m E X : ℝ} (hm : 0 ≤ m) (h₁ : m*E*10485760000 ≤ T*3979600*2^160) (h₂ : X*2^160 ≤ E) :
    m/400*X/0.9949*2^20 ≤ T := by
  have h₃ := mul_le_mul_of_nonneg_left h₂ hm
  rw [div_mul_eq_mul_div (m/400*X),div_le_iff₀ (by norm_num)]
  linarith only [h₁,h₃]

theorem TV_ok {n : ℕ} (hn : n < 2001) : unknownPrice ((n:ℝ)/400)/0.9949*2^20 ≤ TV n := by
  rw [price_eq,ex_at]
  have small (h : n ≤ 1680) : Real.exp (max 4.2 ((n:ℝ)/400)*((n:ℝ)/400)-(max 4.2 ((n:ℝ)/400))^2/2)*2^160 ≤
      exHi (Nat.mul 21 n) 17640 2000 := by
    have h₁ : (n:ℝ) ≤ 1680 := by exact_mod_cast h
    have h₂ := exHi_ok (a:=Nat.mul 21 n) (b:=17640) (q:=2000) (by norm_num) (by simp only [Nat.mul_eq];omega)
    refine le_trans (le_of_eq ?_) h₂
    rw [max_eq_left (by linarith only [h₁])]
    congr 2
    simp only [Nat.mul_eq]
    push_cast
    ring
  rcases Nat.lt_or_ge 1280 n with h|h
  swap
  · have h₁ := leR (allB_ok kTV₁ n (by omega))
    have h₃ : (n:ℝ) ≤ 1280 := by exact_mod_cast h
    simp only [Nat.mul_eq,Nat.cast_mul,V160_eq] at h₁
    have h₂ := small (by omega)
    rw [max_eq_left (show (n:ℝ)/400+1 ≤ 4.2 by linarith only [h₃])]
    have := tv_core (by norm_num) h₁ h₂
    refine le_trans (le_of_eq ?_) this
    norm_num
  rcases Nat.lt_or_ge 1680 n with h'|h'
  swap
  · obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le' h.le
    have h₁ := leR (allB_ok kTV₂ k (by omega))
    have h₃ : (1280:ℝ) ≤ ((k+1280:ℕ):ℝ) := by exact_mod_cast h.le
    simp only [Nat.mul_eq,Nat.cast_mul,V160_eq,Nat.add_eq] at h₁
    have h₂ := small h'
    rw [max_eq_right (show 4.2 ≤ ((k+1280:ℕ):ℝ)/400+1 by linarith only [h₃])]
    have := tv_core (Nat.cast_nonneg _) h₁ h₂
    refine le_trans (le_of_eq ?_) this
    congr 3
    push_cast
    ring
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le' h'.le
  have h₁ := leR (allB_ok kTV₃ k (by omega))
  have h₃ : (1680:ℝ) ≤ ((k+1680:ℕ):ℝ) := by exact_mod_cast h'.le
  simp only [Nat.mul_eq,Nat.cast_mul,V160_eq,Nat.add_eq] at h₁
  have h₂ := exHi_ok (a:=(k+1680)*(k+1680)) (b:=0) (q:=320000) (by norm_num) (by nlinarith only [hn])
  rw [max_eq_right (show 4.2 ≤ ((k+1680:ℕ):ℝ)/400+1 by linarith only [h₃]),
    max_eq_right (show 4.2 ≤ ((k+1680:ℕ):ℝ)/400 by linarith only [h₃])]
  have e : ((k+1680:ℕ):ℝ)/400*(((k+1680:ℕ):ℝ)/400)-(((k+1680:ℕ):ℝ)/400)^2/2 = ((((k+1680)*(k+1680):ℕ):ℝ)-(0:ℕ))/(320000:ℕ) := by
    push_cast
    ring
  rw [e]
  have := tv_core (Nat.cast_nonneg _) h₁ h₂
  refine le_trans (le_of_eq ?_) this
  congr 3
  push_cast
  ring

/-! ### The evaluator: `part*2^105+H*Q(n/400)*2^48 ≤ S` -/
def absE (t n : ℕ) : ℕ := force (Nat.succ (Nat.add (TC n) (Nat.shiftRight (Nat.mul t (TV n)) 32))) fun e => Nat.mul e e
def wide (n : ℕ) : ℕ := Nat.mul (Nat.add (Nat.mul (Nat.add n 2200) (Nat.add n 2200)) (Nat.mul (Nat.add n 2201) (Nat.add n 2201))) 1801441783684
def lay (n X S H : ℕ) (k : ℕ → ℕ → ℕ → Bool) : Bool :=
  force (Nat.sub (Nat.add S (Nat.mul (Nat.sub X H) (GU n))) (Nat.mul (Nat.sub H X) («GL» n))) fun S => force (Nat.succ n) fun n => k n S X
def runP (t c : ℕ) : (n p S H : ℕ) → (ℕ → ℕ → ℕ → Bool) → Bool :=
  Nat.rec (motive := fun _ => (n p S H : ℕ) → (ℕ → ℕ → ℕ → Bool) → Bool) (fun n _ S H k => k n S H)
    (fun _ ih n p S H k => force (absE t (Nat.succ n)) fun z => force (Nat.add p z) fun X =>
      lay n X S H fun n S H => ih n z S H k) c
def runQ (c : ℕ) : (n S H : ℕ) → (ℕ → ℕ → ℕ → Bool) → Bool :=
  Nat.rec (motive := fun _ => (n S H : ℕ) → (ℕ → ℕ → ℕ → Bool) → Bool) (fun n S H k => k n S H)
    (fun _ ih n S H k => force (wide n) fun X => lay n X S H fun n S H => ih n S H k) c
/-- Node `-a/40` of the log ratio, `N` cells with the first bound: the value is at most `T`. -/
def absVal (a N T : ℕ) : Bool := also (Nat.ble N 2000) (also (Nat.ble a 40000)
  (force (Nat.succ (Nat.shiftRight (exHi 0 a 40) 120)) fun t => force (absE t 0) fun p =>
    runP t N 0 p 0 0 fun n S H => runQ (Nat.sub 3200 N) n S H fun _ S _ =>
      Nat.ble (Nat.mul (Nat.add S 405648192073033408479) 125) (Nat.mul T 2417851639229258349412352)))

/-! ### Soundness -/
def pr (t : ℝ) (N i : ℕ) : ℝ := if i < N then gA t ((i:ℝ)/400)^2+gA t (((i+1:ℕ):ℝ)/400)^2
  else gB ((i:ℝ)/400)^2+gB (((i+1:ℕ):ℝ)/400)^2
def dq (i : ℕ) : ℝ := TableBound.Q ((i:ℝ)/400)-TableBound.Q (((i+1:ℕ):ℝ)/400)
def tr (t : ℝ) (N n : ℕ) : ℝ := ∑ i ∈ Finset.range n, pr t N i/2*dq i
theorem knot_nn (i : ℕ) : (0:ℝ) ≤ (i:ℝ)/400 := by positivity
theorem knot_lt (i : ℕ) : (i:ℝ)/400 < ((i+1:ℕ):ℝ)/400 := by push_cast;linarith
theorem dq_nn (i : ℕ) : 0 ≤ dq i := sub_nonneg.mpr (Q_anti (knot_lt i).le)

theorem part_tr {Φ : Measure ℝ} {r t : ℝ} (h : absentPacket Φ r) (hr : r ≤ t) (ht : 0 ≤ t) (N : ℕ) :
    ∀ n : ℕ, part Φ ((n:ℝ)/400) ≤ tr t N n
  | 0 => by simp [part_zero,tr]
  | n+1 => by
    have ih := part_tr h hr ht N n
    rw [tr,Finset.sum_range_succ]
    unfold pr
    split_ifs
    · exact ((gA_maj ht).step (absent_tame h) (absent_A h hr) (knot_nn n) (knot_lt n)).trans (add_le_add ih le_rfl)
    exact (gB_maj.step (absent_tame h) (absent_B h) (knot_nn n) (knot_lt n)).trans (add_le_add ih le_rfl)

theorem tr_mix {t t₀ t₁ u : ℝ} (h₀ : 0 ≤ t) (u₀ : 0 ≤ u) (u₁ : u ≤ 1) (h : t ≤ (1-u)*t₀+u*t₁) (N n : ℕ) :
    tr t N n ≤ (1-u)*tr t₀ N n+u*tr t₁ N n := by
  unfold tr
  rw [Finset.mul_sum,Finset.mul_sum,←Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i _
  have sq (z : ℝ) (hz : 0 ≤ z) : gA t z^2 ≤ (1-u)*gA t₀ z^2+u*gA t₁ z^2 := by
    have h₁ : gA t z ≤ (1-u)*gA t₀ z+u*gA t₁ z := by
      have := mul_le_mul_of_nonneg_right h (div_nonneg (unknown_positive z) (by norm_num : (0:ℝ) ≤ 0.9949))
      unfold gA
      linarith only [this]
    refine (pow_le_pow_left₀ ((gA_maj h₀).pos z hz) h₁ 2).trans ?_
    nlinarith only [mul_nonneg (mul_nonneg u₀ (sub_nonneg.mpr u₁)) (sq_nonneg (gA t₀ z-gA t₁ z))]
  have h₂ : pr t N i ≤ (1-u)*pr t₀ N i+u*pr t₁ N i := by
    unfold pr
    split_ifs
    · linarith only [sq _ (knot_nn i),sq _ (knot_nn (i+1))]
    exact le_of_eq (by ring)
  have := mul_le_mul_of_nonneg_right h₂ (dq_nn i)
  linarith only [this]

/-- State of a run. -/
def Inv (t : ℝ) (N n S H : ℕ) : Prop := tr t N n*2^105+H*(TableBound.Q ((n:ℝ)/400)*2^48) ≤ S

theorem lay_ok {t : ℝ} {N n X S H : ℕ} {k : ℕ → ℕ → ℕ → Bool} (hn : n < 3200) (hX : pr t N n*2^56 ≤ X)
    (hi : Inv t N n S H) (hk : lay n X S H k = true) : ∃ S', Inv t N (n+1) S' X ∧ k (n+1) S' X = true := by
  unfold lay at hk
  rw [force_eq,force_eq] at hk
  refine ⟨_,?_,hk⟩
  unfold Inv at hi ⊢
  have hU := GU_ok (3220-n) n (by omega)
  have hL := GL_ok (3220-n) n (by omega)
  rw [tr,Finset.sum_range_succ]
  change (tr t N n+_)*_+_ ≤ _
  have h₁ := mul_le_mul_of_nonneg_right hX (mul_nonneg (dq_nn n) (by positivity : (0:ℝ) ≤ 2^48))
  unfold dq at h₁ ⊢
  generalize TableBound.Q ((n:ℝ)/400) = q at *
  generalize TableBound.Q (((n+1:ℕ):ℝ)/400) = q' at *
  generalize tr t N n = s at *
  simp only [Nat.add_eq,Nat.mul_eq,Nat.sub_eq]
  have h₂ : ((S+(X-H)*GU n:ℕ):ℝ)-((H-X)*«GL» n:ℕ) ≤ ((S+(X-H)*GU n-(H-X)*«GL» n:ℕ):ℝ) := by
    rw [sub_le_iff_le_add]
    exact_mod_cast Nat.sub_le_iff_le_add.mp le_rfl
  refine le_trans ?_ h₂
  have h₃ : ((X:ℝ)-H)*(q*2^48) ≤ (((X-H:ℕ):ℝ))*GU n-((H-X:ℕ):ℝ)*«GL» n := by
    rcases le_total H X with h|h
    · rw [Nat.sub_eq_zero_of_le h,Nat.cast_sub h]
      have := mul_le_mul_of_nonneg_left hU (sub_nonneg.mpr (Nat.cast_le (α:=ℝ).mpr h))
      simpa using this
    rw [Nat.sub_eq_zero_of_le h,Nat.cast_sub h]
    have := mul_le_mul_of_nonneg_left hL (sub_nonneg.mpr (Nat.cast_le (α:=ℝ).mpr h))
    push_cast
    linarith only [this]
  push_cast
  linarith only [h₁,h₃,hi]

theorem absE_ok {t : ℝ} {T n : ℕ} (ht : t*2^40 ≤ T) (h₀ : 0 ≤ t) (hn : n < 2001) :
    gA t ((n:ℝ)/400)^2*2^56 ≤ absE T n := by
  have h₁ := TC_ok hn
  have h₂ := TV_ok hn
  have h₃ := shr_hi (Nat.mul T (TV n)) 32
  unfold absE
  rw [force_eq]
  have p : 0 ≤ gA t ((n:ℝ)/400) := (gA_maj h₀).pos _ (knot_nn n)
  have h₄ : gA t ((n:ℝ)/400)*2^28 ≤ ((Nat.succ (Nat.add (TC n) (Nat.shiftRight (Nat.mul T (TV n)) 32)):ℕ):ℝ) := by
    have h₅ := mul_le_mul ht h₂ (mul_nonneg (div_nonneg (unknown_positive _) (by norm_num)) (by positivity)) (Nat.cast_nonneg T)
    generalize (Nat.shiftRight (Nat.mul T (TV n)) 32) = s at h₃ ⊢
    simp only [Nat.mul_eq,Nat.cast_mul] at h₃
    simp only [Nat.succ_eq_add_one,Nat.add_eq]
    unfold gA
    push_cast
    generalize unknownPrice ((n:ℝ)/400)/0.9949 = v at *
    generalize capD ((n:ℝ)/400)/0.9949 = c at *
    have h₆ : (T:ℝ)*TV n ≤ (s+1)*2^32 := (div_le_iff₀ (by positivity)).mp h₃
    linarith only [h₁,h₅,h₆]
  have h₅ := mul_self_le_mul_self (mul_nonneg p (by positivity)) h₄
  simp only [Nat.mul_eq,Nat.cast_mul]
  refine le_trans (le_of_eq ?_) h₅
  ring

theorem runP_ok {t : ℝ} {T N : ℕ} (ht : t*2^40 ≤ T) (h₀ : 0 ≤ t) (hN : N ≤ 2000) :
    ∀ (c n p S H : ℕ) (k : ℕ → ℕ → ℕ → Bool), n+c = N → gA t ((n:ℝ)/400)^2*2^56 ≤ p → Inv t N n S H →
      runP T c n p S H k = true → ∃ S' H', Inv t N N S' H' ∧ k N S' H' = true
  | 0,n,_,S,H,k,hn,_,hi,hk => by
    obtain rfl : n = N := hn
    exact ⟨S,H,hi,hk⟩
  | c+1,n,p,S,H,k,hn,hp,hi,hk => by
    have hk₀ : force (absE T (Nat.succ n)) (fun z => force (Nat.add p z) fun X =>
      lay n X S H fun n S H => runP T c n z S H k) = true := hk
    rw [force_eq,force_eq] at hk₀
    have hz := absE_ok ht h₀ (n:=n+1) (by omega)
    obtain ⟨S',h₁,h₂⟩ := lay_ok (by omega) (by
      unfold pr
      rw [if_pos (by omega)]
      simp only [Nat.add_eq,Nat.cast_add (R:=ℝ) p]
      linarith only [hz,hp]) hi hk₀
    exact runP_ok ht h₀ hN c (n+1) _ S' _ k (by omega) hz h₁ h₂

theorem wide_ok (n : ℕ) : (gB ((n:ℝ)/400)^2+gB (((n+1:ℕ):ℝ)/400)^2)*2^56 ≤ wide n := by
  unfold wide gB
  simp only [Nat.add_eq,Nat.mul_eq]
  push_cast
  have h : (0:ℝ) ≤ n := Nat.cast_nonneg n
  nlinarith only [h,mul_nonneg h h]

theorem runQ_ok {t : ℝ} {N : ℕ} : ∀ (c n S H : ℕ) (k : ℕ → ℕ → ℕ → Bool), n+c = 3200 → N ≤ n → Inv t N n S H →
      runQ c n S H k = true → ∃ S' H', Inv t N 3200 S' H' ∧ k 3200 S' H' = true
  | 0,n,S,H,k,hn,_,hi,hk => by
    obtain rfl : n = 3200 := hn
    exact ⟨S,H,hi,hk⟩
  | c+1,n,S,H,k,hn,hN,hi,hk => by
    have hk₀ : force (wide n) (fun X => lay n X S H fun n S H => runQ c n S H k) = true := hk
    rw [force_eq] at hk₀
    obtain ⟨S',h₁,h₂⟩ := lay_ok (by omega) (by
      unfold pr
      rw [if_neg (by omega)]
      exact wide_ok n) hi hk₀
    exact runQ_ok c (n+1) S' _ k (by omega) (by omega) h₁ h₂

theorem absVal_ok {a N T : ℕ} (h : absVal a N T = true) :
    tr (Real.exp (-(a:ℝ)/40)) N 3200+1e-11 ≤ (T:ℝ)/2097152000 := by
  obtain ⟨b₁,h⟩ := also_true h
  obtain ⟨b₂,h⟩ := also_true h
  rw [force_eq,force_eq] at h
  have hN := le_of_ble b₁
  have ha := le_of_ble b₂
  have h₀ := (Real.exp_pos (-(a:ℝ)/40)).le
  have ht : Real.exp (-(a:ℝ)/40)*2^40 ≤ ((Nat.succ (Nat.shiftRight (exHi 0 a 40) 120):ℕ):ℝ) := by
    have h₁ := exHi_ok (a:=0) (b:=a) (q:=40) (by norm_num) (by omega)
    have h₂ := shr_hi (exHi 0 a 40) 120
    rw [show ((0:ℕ):ℝ)-a=-(a:ℝ) by push_cast;ring] at h₁
    push_cast at h₁ ⊢
    refine le_trans ?_ h₂
    rw [le_div_iff₀ (by positivity)]
    refine le_trans (le_of_eq ?_) h₁
    ring
  have hi : Inv (Real.exp (-(a:ℝ)/40)) N 0 0 0 := by unfold Inv tr;simp
  obtain ⟨S,H,h₁,h₂⟩ := runP_ok ht h₀ hN N 0 _ 0 0 _ (Nat.zero_add N) (absE_ok ht h₀ (by norm_num)) hi h
  obtain ⟨S',H',h₃,h₄⟩ := runQ_ok _ N S H _ (by simp only [Nat.sub_eq];omega) le_rfl h₁ h₂
  have h₅ := leR h₄
  unfold Inv at h₃
  simp only [Nat.add_eq,Nat.mul_eq] at h₅
  push_cast at h₅
  have h₆ := mul_nonneg (Nat.cast_nonneg (α:=ℝ) H') (mul_nonneg (TableBound.Q_nn (((3200:ℕ):ℝ)/400)) (by positivity : (0:ℝ) ≤ 2^48))
  rw [le_div_iff₀ (by norm_num)]
  linarith only [h₃,h₅,h₆]

/-- One quarter cell of the log ratio. -/
theorem abs_cell {a N A B : ℕ} (hA : absVal (a+1) N A = true) (hB : absVal a N B = true) {Φ : Measure ℝ} {r u : ℝ}
    (h : absentPacket Φ r) (u₀ : 0 ≤ u) (u₁ : u ≤ 1) (hr : r ≤ Real.exp (-((a:ℝ)+1)/40+u/40)) :
    halfPaid Φ ≤ (1-u)*((A:ℝ)/2097152000)+u*((B:ℝ)/2097152000) := by
  have h₁ := absVal_ok hA
  have h₂ := absVal_ok hB
  have t₀ := (Real.exp_pos (-((a:ℝ)+1)/40+u/40)).le
  have h₃ := part_tr h hr t₀ N 3200
  have h₄ : Real.exp (-((a:ℝ)+1)/40+u/40) ≤ (1-u)*Real.exp (-((a+1:ℕ):ℝ)/40)+u*Real.exp (-(a:ℝ)/40) := by
    have := convexOn_exp.2 (mem_univ (-((a+1:ℕ):ℝ)/40)) (mem_univ (-(a:ℝ)/40)) (sub_nonneg.mpr u₁) u₀ (by ring)
    simp only [smul_eq_mul] at this
    refine le_trans (le_of_eq ?_) this
    congr 1
    push_cast
    ring
  have h₅ := tr_mix t₀ u₀ u₁ h₄ N 3200
  have h₆ := layer_end (F:=0) (absent_tame h) (x:=((3200:ℕ):ℝ)/400) (by norm_num) le_rfl
  have h₇ := mul_le_mul_of_nonneg_left h₁ (sub_nonneg.mpr u₁)
  have h₈ := mul_le_mul_of_nonneg_left h₂ u₀
  linarith only [h₃,h₅,h₆,h₇,h₈]

theorem test_one : absVal 164 1361 381508948 = true := by decide +kernel

end Wits.Gaussian.V14.Inward.Reach.Joint.CutData.Sweep.Light.Risk
end
