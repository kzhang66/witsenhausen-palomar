/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.E17ColEval_M
public import WitsBenchmark.E17ColNod

@[expose] public section

/-! E.17: the exponential tables and the four small tail tables of `Tabs`, as functions of `nexp`. -/
open MeasureTheory ProbabilityTheory Set
noncomputable section
namespace Wits.Gaussian.V14.Inward.Reach.Joint.CutData.Sweep.Light.Col
open Parameters Reference Remote Trace Gain MatrixProof Adjacent Transfer Central Local TableBound
open PacketEstimate Saving.Near Adjacent.OneSided Geo.OuterTrial.FineGate V13.Discrete
open Real (exp)
set_option maxHeartbeats 1000000
set_option autoImplicit false
set_option exponentiation.threshold 600

def FF : ℕ := 2199023255552000
def QQ : ℕ := 6277101735386680763835789423207666416102355444464034512896
def FQ : ℕ := Nat.mul FF QQ
def eps₀ : ℕ := 17280000000
theorem QQ_eq : (QQ:ℝ) = 6277101735386680763835789423207666416102355444464034512896 := by unfold QQ;norm_num
theorem QQ_pos : (0:ℝ) < QQ := by rw [QQ_eq];norm_num
theorem QQ_pow : QQ = 2^192 := by unfold QQ;norm_num

/-- `exp (-N/32000000)` in the fine unit, rounded up and down. -/
def eU (N : ℕ) : ℕ := Nat.succ (Nat.shiftRight (Nat.mul FF (Nat.add (nexp N) eps₀)) 192)
def eL (N : ℕ) : ℕ := Nat.shiftRight (Nat.mul FF (Nat.sub (nexp N) eps₀)) 192
/-- `exp (N/32000000)` in the fine unit, rounded up and down. -/
def rU (N : ℕ) : ℕ := Nat.succ (Nat.div FQ (Nat.sub (nexp N) eps₀))
def rL (N : ℕ) : ℕ := Nat.div FQ (Nat.add (nexp N) eps₀)

section
variable {N : ℕ} (h : N < 4294967296)
include h
theorem nexp_two : (nexp N:ℝ) ≤ QQ*exp (-(N/32000000))+eps₀ ∧ QQ*exp (-(N/32000000)) ≤ (nexp N:ℝ)+eps₀ := by
  obtain ⟨a,b⟩ := abs_le.mp (nexp_ok h)
  have e : (eps₀:ℝ) = 17280000000 := by unfold eps₀;norm_num
  rw [QQ_eq,e]
  exact ⟨by linarith only [b],by linarith only [a]⟩
theorem nexp_sub : ((nexp N-eps₀:ℕ):ℝ) ≤ QQ*exp (-(N/32000000)) := by
  have a := (nexp_two h).1
  rcases Nat.lt_or_ge (nexp N) eps₀ with hh|hh
  · rw [Nat.sub_eq_zero_of_le hh.le,Nat.cast_zero]
    exact mul_nonneg QQ_pos.le (Real.exp_pos _).le
  rw [Nat.cast_sub hh]
  linarith only [a]

omit h in
theorem shr_two (n : ℕ) : ((n >>> 192:ℕ):ℝ) ≤ (n:ℝ)/QQ ∧ (n:ℝ)/QQ ≤ ((n >>> 192:ℕ):ℝ)+1 := by
  rw [Nat.shiftRight_eq_div_pow,←QQ_pow]
  constructor
  · exact Nat.cast_div_le
  rw [div_le_iff₀ QQ_pos]
  have hq : 0 < QQ := by unfold QQ;norm_num
  have := (Nat.lt_div_mul_add (a:=n) (b:=QQ) hq).le
  have h : (n:ℝ) ≤ ((n/QQ*QQ+QQ:ℕ):ℝ) := by exact_mod_cast this
  push_cast at h
  linarith only [h]

theorem eU_ok : FF*exp (-(N/32000000)) ≤ (eU N:ℝ) := by
  have a := (nexp_two h).2
  have b := (shr_two (FF*(nexp N+eps₀))).2
  change _ ≤ (((FF*(nexp N+eps₀)) >>> 192+1:ℕ):ℝ)
  push_cast at b ⊢
  refine le_trans ?_ b
  rw [le_div_iff₀ QQ_pos]
  have := mul_le_mul_of_nonneg_left a (Nat.cast_nonneg (α:=ℝ) FF)
  linarith only [this]
theorem eL_ok : (eL N:ℝ) ≤ FF*exp (-(N/32000000)) := by
  have a := nexp_sub h
  have b := (shr_two (FF*(nexp N-eps₀))).1
  change (((FF*(nexp N-eps₀)) >>> 192:ℕ):ℝ) ≤ _
  refine b.trans ?_
  rw [div_le_iff₀ QQ_pos,Nat.cast_mul]
  have := mul_le_mul_of_nonneg_left a (Nat.cast_nonneg (α:=ℝ) FF)
  linarith only [this]
theorem rL_ok : (rL N:ℝ) ≤ FF*exp (N/32000000) := by
  have a := (nexp_two h).2
  have hp := Real.exp_pos (-((N:ℝ)/32000000))
  have hs : (0:ℝ) < (nexp N:ℝ)+eps₀ := lt_of_lt_of_le (mul_pos QQ_pos hp) a
  change ((FQ/(nexp N+eps₀):ℕ):ℝ) ≤ _
  refine Nat.cast_div_le.trans ?_
  have e : exp ((N:ℝ)/32000000) = (exp (-((N:ℝ)/32000000)))⁻¹ := by rw [←Real.exp_neg,neg_neg]
  have q : (FQ:ℝ) = FF*QQ := by unfold FQ;exact Nat.cast_mul _ _
  push_cast
  rw [div_le_iff₀ hs,e,q]
  have := mul_le_mul_of_nonneg_left a (mul_nonneg (Nat.cast_nonneg (α:=ℝ) FF) (inv_nonneg.mpr hp.le))
  refine le_trans (le_of_eq ?_) this
  generalize exp (-((N:ℝ)/32000000)) = T at hp
  field_simp
  try ring
theorem rU_ok (hn : eps₀ < nexp N) : FF*exp (N/32000000) ≤ (rU N:ℝ) := by
  have a := nexp_sub h
  have hp := Real.exp_pos (-((N:ℝ)/32000000))
  have hd : 0 < nexp N-eps₀ := by omega
  have hd' : (0:ℝ) < ((nexp N-eps₀:ℕ):ℝ) := by exact_mod_cast hd
  have e : exp ((N:ℝ)/32000000) = (exp (-((N:ℝ)/32000000)))⁻¹ := by rw [←Real.exp_neg,neg_neg]
  have q : (FQ:ℝ) = FF*QQ := by unfold FQ;exact Nat.cast_mul _ _
  change _ ≤ ((FQ/(nexp N-eps₀)+1:ℕ):ℝ)
  have b := (Nat.lt_div_mul_add (a:=FQ) hd).le
  have b' : (FQ:ℝ) ≤ (((FQ/(nexp N-eps₀)+1)*(nexp N-eps₀):ℕ):ℝ) := by
    rw [Nat.add_mul,one_mul];exact Nat.cast_le.mpr b
  rw [Nat.cast_mul,q] at b'
  refine le_of_mul_le_mul_right ?_ hd'
  refine le_trans ?_ b'
  rw [e]
  have := mul_le_mul_of_nonneg_left a (mul_nonneg (Nat.cast_nonneg (α:=ℝ) FF) (inv_nonneg.mpr hp.le))
  refine this.trans (le_of_eq ?_)
  generalize exp (-((N:ℝ)/32000000)) = T at hp
  field_simp
  try ring
end

/-- `(th n w/2+1)*32000000`. -/
def expN (n w : ℕ) : ℕ := Nat.add (Nat.mul 1600000 n) (Nat.mul 3125 w)
def one₀ : ℕ := 32000000
/-- The four exponential tables. -/
def puF (n w : ℕ) : ℕ := seqN (expN n w) fun e =>
  cond (Nat.ble one₀ e) (seqN (Nat.sub e one₀) rU) (seqN (Nat.sub one₀ e) eU)
def plF (n w : ℕ) : ℕ := seqN (expN n w) fun e =>
  cond (Nat.ble one₀ e) (seqN (Nat.sub e one₀) rL) (seqN (Nat.sub one₀ e) eL)
def muF (n w : ℕ) : ℕ := seqN (expN n w) fun e =>
  cond (Nat.ble one₀ e) (seqN (Nat.sub e one₀) eU) (seqN (Nat.sub one₀ e) rU)
def mlF (n w : ℕ) : ℕ := seqN (expN n w) fun e =>
  cond (Nat.ble one₀ e) (seqN (Nat.sub e one₀) eL) (seqN (Nat.sub one₀ e) rL)

theorem rx_nat (n : ℕ) : rx (n:ℤ) = (n:ℝ)/FF := by
  unfold rx FF
  push_cast
  norm_num

theorem nexp_big {N : ℕ} (h : N ≤ 320000000) : eps₀ < nexp N := by
  have a := (nexp_two (N:=N) (by omega)).2
  have b : exp (-10) ≤ exp (-((N:ℝ)/32000000)) := by
    have : (N:ℝ) ≤ 320000000 := by exact_mod_cast h
    exact Real.exp_le_exp.mpr (by linarith only [this])
  have c : (1/3)^10 ≤ exp (-10) := by
    have h₀ : (1/3:ℝ) ≤ exp (-1) := by
      rw [Real.exp_neg,one_div]
      exact inv_anti₀ (Real.exp_pos 1) (Real.exp_one_lt_d9.le.trans (by norm_num))
    refine (pow_le_pow_left₀ (by norm_num) h₀ 10).trans (le_of_eq ?_)
    rw [←Real.exp_nat_mul]
    norm_num
  have d := mul_le_mul_of_nonneg_left (c.trans b) QQ_pos.le
  have e : (eps₀:ℝ) = 17280000000 := by unfold eps₀;norm_num
  have f : (eps₀:ℝ) < nexp N := by
    rw [QQ_eq] at a d
    rw [e] at a ⊢
    norm_num at d
    linarith only [a,d]
  exact_mod_cast f

theorem expN_real (n w : ℕ) : th n w/2 = (expN n w:ℝ)/32000000-1 := by
  unfold th tn expN
  rw [Nat.add_eq,Nat.mul_eq,Nat.mul_eq]
  push_cast
  ring

theorem exp_case {n w : ℕ} (hn : n < 180) (hw : w ≤ 512) :
    (Nat.ble one₀ (expN n w) = true ∧ Nat.sub (expN n w) one₀ ≤ 320000000 ∧
      th n w/2 = ((Nat.sub (expN n w) one₀:ℕ):ℝ)/32000000) ∨
    (Nat.ble one₀ (expN n w) = false ∧ Nat.sub one₀ (expN n w) ≤ 320000000 ∧
      th n w/2 = -(((Nat.sub one₀ (expN n w):ℕ):ℝ)/32000000)) := by
  have hr := expN_real n w
  have hs : expN n w ≤ 320000000 := by unfold expN;simp only [Nat.add_eq,Nat.mul_eq];omega
  rcases hb : Nat.ble one₀ (expN n w) with _|_
  · right
    have h : expN n w ≤ one₀ := by
      by_contra h
      rw [Nat.ble_eq_true_of_le (not_le.mp h).le] at hb
      exact absurd hb (by decide)
    refine ⟨rfl,by unfold one₀;exact (Nat.sub_le _ _).trans (by norm_num),?_⟩
    rw [hr,Nat.sub_eq,Nat.cast_sub h,show (one₀:ℝ) = 32000000 by unfold one₀;norm_num]
    ring
  left
  have h := Nat.le_of_ble_eq_true hb
  refine ⟨rfl,(Nat.sub_le _ _).trans hs,?_⟩
  rw [hr,Nat.sub_eq,Nat.cast_sub h,show (one₀:ℝ) = 32000000 by unfold one₀;norm_num]
  ring

theorem FF_pos : (0:ℝ) < FF := by unfold FF;norm_num

section
variable {n w : ℕ} (hn : n < 180) (hw : w ≤ 512)
include hn hw
theorem pu_ok : exp (th n w/2) ≤ rx (puF n w:ℤ) := by
  rw [rx_nat,le_div_iff₀ FF_pos,mul_comm]
  rcases exp_case hn hw with ⟨h₁,h₂,h₃⟩|⟨h₁,h₂,h₃⟩
  · have e : puF n w = rU (Nat.sub (expN n w) one₀) := by
      unfold puF;rw [seqN_eq,h₁,_root_.cond_true,seqN_eq]
    rw [e,h₃]
    exact rU_ok (lt_of_le_of_lt h₂ (by norm_num)) (nexp_big h₂)
  have e : puF n w = eU (Nat.sub one₀ (expN n w)) := by
    unfold puF;rw [seqN_eq,h₁,_root_.cond_false,seqN_eq]
  rw [e,h₃]
  exact eU_ok (lt_of_le_of_lt h₂ (by norm_num))
theorem pl_ok : rx (plF n w:ℤ) ≤ exp (th n w/2) := by
  rw [rx_nat,div_le_iff₀ FF_pos,mul_comm]
  rcases exp_case hn hw with ⟨h₁,h₂,h₃⟩|⟨h₁,h₂,h₃⟩
  · have e : plF n w = rL (Nat.sub (expN n w) one₀) := by
      unfold plF;rw [seqN_eq,h₁,_root_.cond_true,seqN_eq]
    rw [e,h₃]
    exact rL_ok (lt_of_le_of_lt h₂ (by norm_num))
  have e : plF n w = eL (Nat.sub one₀ (expN n w)) := by
    unfold plF;rw [seqN_eq,h₁,_root_.cond_false,seqN_eq]
  rw [e,h₃]
  exact eL_ok (lt_of_le_of_lt h₂ (by norm_num))
theorem mu_ok : exp (-(th n w/2)) ≤ rx (muF n w:ℤ) := by
  rw [rx_nat,le_div_iff₀ FF_pos,mul_comm]
  rcases exp_case hn hw with ⟨h₁,h₂,h₃⟩|⟨h₁,h₂,h₃⟩
  · have e : muF n w = eU (Nat.sub (expN n w) one₀) := by
      unfold muF;rw [seqN_eq,h₁,_root_.cond_true,seqN_eq]
    rw [e,h₃]
    exact eU_ok (lt_of_le_of_lt h₂ (by norm_num))
  have e : muF n w = rU (Nat.sub one₀ (expN n w)) := by
    unfold muF;rw [seqN_eq,h₁,_root_.cond_false,seqN_eq]
  rw [e,h₃,neg_neg]
  exact rU_ok (lt_of_le_of_lt h₂ (by norm_num)) (nexp_big h₂)
theorem ml_ok : rx (mlF n w:ℤ) ≤ exp (-(th n w/2)) := by
  rw [rx_nat,div_le_iff₀ FF_pos,mul_comm]
  rcases exp_case hn hw with ⟨h₁,h₂,h₃⟩|⟨h₁,h₂,h₃⟩
  · have e : mlF n w = eL (Nat.sub (expN n w) one₀) := by
      unfold mlF;rw [seqN_eq,h₁,_root_.cond_true,seqN_eq]
    rw [e,h₃]
    exact eL_ok (lt_of_le_of_lt h₂ (by norm_num))
  have e : mlF n w = rL (Nat.sub one₀ (expN n w)) := by
    unfold mlF;rw [seqN_eq,h₁,_root_.cond_false,seqN_eq]
  rw [e,h₃,neg_neg]
  exact rL_ok (lt_of_le_of_lt h₂ (by norm_num))
end
end Wits.Gaussian.V14.Inward.Reach.Joint.CutData.Sweep.Light.Col
