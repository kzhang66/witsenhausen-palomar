/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14CP56Savings
public import WitsBenchmark.V14CP55Weights_T

@[expose] public section

open MeasureTheory ProbabilityTheory Set
noncomputable section
namespace Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.CutBills.Primal
open Parameters Local Local.Low TableBound Trace Packet Central Saving.Near
open Calc (F pt g frac val_times val_g val_plus val_frac val_k)
open Calc.BackRoof (endpoint signal signal_eq endpoint_eq)
open Gain Gain.Rows60Rapid Gain.Rows60Rapid.FirstGrid
open GateCount
set_option maxHeartbeats 46000000
set_option maxRecDepth 50000
set_option Elab.async false

variable {p : Parameters} {s b i j k r d t n A B z : ℕ} {y w : ℝ} {H : Early.Band}

def Strict (u v : F) : Prop := u.top*v.bot < v.top*u.bot
instance (u v : F) : Decidable (Strict u v) := by unfold Strict;infer_instance

theorem strict {u v : F} (h : Strict u v) : u.val < v.val := by
  unfold F.val
  rw [div_lt_div_iff₀ (Calc.bottom_pos _) (Calc.bottom_pos _)]
  unfold Strict at h
  exact_mod_cast h

def cost (r : ℕ) (H : Early.Band) : F :=
  frac 8 10000*g (leftRate r) + frac H.Q (10^5)*g (firstCost r) +
    (frac H.B (10^9)+frac 25 (10^6)) + frac 1 10*g (lastCost r)

theorem cost_eq (r : ℕ) (H : Early.Band) :
    (cost r H).val = rebate r H := by
  unfold cost rebate Early.quad Early.slack
  simp only [val_plus,val_times,val_g,pt]
  rw [val_frac _ (by decide),val_frac _ (by decide),val_frac _ (by decide),
    val_frac _ (by decide),val_frac _ (by decide)]
  push_cast
  ring

def debit (b i j z : ℕ) : F :=
  let G := g (5*(5*i-(j+1)+Affine.extra j))
  G*G*frac (sumFee z b i i) Outer.Gap.unit

def Mass (s b j z : ℕ) : Prop :=
  CutBills.width b < origin s ∧ 0 < z ∧
  Numeric.Certified (25*(origin s-CutBills.width b)) (25*(origin s+j)) z
instance (s b j z : ℕ) : Decidable (Mass s b j z) := by unfold Mass;infer_instance

theorem pressure (hp : p.σ=5) (hj : 101 ≤ j) (hm : Mass s b j z)
    (hn : Necessary p false s i j k ((CutBills.width b:ℝ)/40) (span s b)
      ((b:ℝ)/40) (shift b) (pad b) y w) :
    (debit b i j z).val - ((k:ℝ)/100+0.01) ≤ w := by
  obtain ⟨hw,hz,hc⟩ := hm
  have hi := hn.indices.2.1
  have hM := Numeric.mass (p:=p) (s:=s) (w:=CutBills.width b) (j:=j) (z:=z) hp hw le_rfl hc
  have he := (hn.pressure _ 1 _ hM (Numeric.positive hz)
    (start_point hi le_rfl rfl) (by norm_num)).2
  have hv := sum_le (β:=((b:ℝ)/40)) (z:=z) hi le_rfl le_rfl (b:=b) rfl hz
  let G := 5*i-(j+1)+Affine.extra j
  have hg : (g (5*G)).val ≤ gapFloor i j := by
    rw [←gap_equal hi hn.indices.2.2.2.2.1,val_g]
    have hx : 10*G ≤ exactGap i j := by
      unfold G exactGap Affine.extra
      split_ifs <;> omega
    have hy := Nat.cast_le (α:=ℝ) |>.mpr hx
    push_cast at hy ⊢
    linarith only [hy]
  have hh := mul_le_mul (pow_le_pow_left₀ (Calc.nonneg _) hg 2) hv
    (by unfold Outer.Gap.val;positivity) (sq_nonneg _)
  have hd : (debit b i j z).val = (g (5*G)).val^2 * Outer.Gap.val (sumFee z b i i) := by
    dsimp only [debit]
    rw [val_times,val_times,val_frac _ (by decide),pow_two]
    rfl
  rw [hd]
  rw [one_mul] at he
  exact (sub_le_sub hh le_rfl).trans he

def offer (s b j A B : ℕ) :=
  let f := Calc.start s
  Calc.BackWide.allowance f (f+250) (endpoint j) (Fee.len s b)
    (signal s j (Fee.delta b)) A B

def Admissible (s b j A B : ℕ) : Prop :=
  let f := Calc.start s
  let q := endpoint j
  let v := signal s j (Fee.delta b)
  Calc.Guarded f (f+250) q (Fee.len s b) v ∧ Calc.BackWide.Window (f+250) q v A B
instance (s b j A B : ℕ) : Decidable (Admissible s b j A B) := by unfold Admissible;infer_instance

theorem allowance (hp : p.σ=5) (ht : Admissible s b j A B)
    (hn : Necessary p false s i j k ((CutBills.width b:ℝ)/40) (span s b)
      ((b:ℝ)/40) (shift b) (pad b) y w) :
    25*(y+w) ≤ (offer s b j A B).val := by
  obtain ⟨hg,hw⟩ := ht
  have hx : Fee.delta b ≤ 250 := by unfold Fee.delta; split_ifs <;> decide
  have hc : pad b ∈ Icc (0:ℝ) 0.46 := by unfold pad; split_ifs <;> norm_num
  have hl : Calc.pt (Fee.len s b) = span s b := by
    unfold Fee.len span
    split_ifs
    · norm_num [Calc.pt]
    · norm_num [Calc.pt]
    rw [Calc.pt_length,Calc.pt_high]
  have hd : Calc.pt (Fee.delta b) = shift b := by
    unfold Fee.delta shift
    split_ifs <;> norm_num [Calc.pt]
  have hb := Calc.BackWide.budget hp hg hw (signal_eq s j _ hx) hc
  rw [Calc.pt_high,Calc.pt_start,endpoint_eq,add_sub_cancel_right,hl,hd] at hb

  exact (mul_le_mul_of_nonneg_left hn.trial (by norm_num : (0:ℝ) ≤ 25)).trans hb

def Beats (r d n : ℕ) (H : Early.Band) (P B : F) :=
  Strict (B + Calc.hiH r * (g r+Calc.k 2*g d) + Calc.charge r (r+d) +
    Calc.k 25*cost r H + frac 1 4)
    (g n + Calc.common (r+d) + Calc.k 25*P)

instance (r d n : ℕ) (H : Early.Band) (P B : F) : Decidable (Beats r d n H P B) := by
  unfold Beats
  infer_instance

theorem beats {P W : F} (h : Beats r d n H P W) :
    W.val + (Calc.hiH r).val * (pt r+2*pt d) + (Calc.charge r (r+d)).val +
      25*rebate r H + 0.25 < pt n + (25+(pt r+pt d)^2) + 25*P.val := by
  have he := strict h
  simp only [val_plus,val_times,val_k,cost_eq,Calc.common_value,Calc.sum_val,
    val_frac 1 (by decide : 0 < 4),Nat.cast_ofNat,Nat.cast_one] at he
  rw [show (g r).val = pt r from val_g r,show (g d).val = pt d from val_g d,
    show (g n).val = pt n from val_g n] at he
  linarith only [he]

theorem reject (hp : p.σ=5) (hj : 101 ≤ j) (hd : j+2 ≤ i)
    (hq : Early.Rows40Advanced.Raised H) (hQ : 2000 ≤ H.Q) (h₀ : H.L ≤ i-j) (hk : k < H.K)
    (hm : Mass s b j z) (ha : Admissible s b j A B)
    (hc : Calc.Rebate.Cert (radius s j+275) (radius s j+275+(Rows60Rapid.width i j+25)) t n)
    (hc' : Beats (radius s j) (Rows60Rapid.width i j) n H (debit b i j z) (offer s b j A B)) :
    ¬Necessary p false s i j k ((CutBills.width b:ℝ)/40) (span s b)
      ((b:ℝ)/40) (shift b) (pad b) y w := by
  intro hn
  have hv := rebate_bound hp hn hq hQ h₀ hd hk (by unfold radius;omega : 0 < radius s j) le_rfl hc
  dsimp only at hv
  linarith only [hv,allowance hp ha hn,pressure hp hj hm hn,beats hc']
end Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.CutBills.Primal
