/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14GeoCertFlight
public import WitsBenchmark.V14GeoAngleBound

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.V14.Geo
open Parameters Local Local.Low TableBound Real Central
set_option maxHeartbeats 3200000
set_option maxRecDepth 8000
variable {x y z l u a b q r v t d e : ℝ} {p : Parameters}
variable {i j k n m : ℕ}

def spanD (p : ℕ) := p%1024
def spanK (p : ℕ) := (p >>> 10)%32
def spanZ (p : ℕ) := p >>> 15

def ticketOK (p : ℕ) := decide (
  spanD p ≤ 1000 ∧ spanK p < 30 ∧ spanZ p = overlapCode (spanD p) (rateN (spanK p)))

abbrev boundReverse (A k u c : ℕ) :=
  c+4*u*(5*A+u) ≤ 10000*k+4*u*595

def boundPair (p K j J c : ℕ) := decide (spanD p = J+1 ∧
  c*rateN (spanK p)*10000+(K+1)*100000000000000000 ≤ j*j*spanZ p)

instance angle_decision (A k K j J c : ℕ) : Decidable (testAngle A k K j J c) := by
  unfold testAngle
  infer_instance

def boundRisk (p : ℕ → ℕ) (A k K j J c tag : ℕ) :=
  if tag = 0 then decide (c=0)
  else if tag = 1 then decide (boundReverse A k j c ∧ boundReverse A k (J+1) c)
  else if tag = 2 then decide (J < 194 ∧ testAngle A k K j J c)
  else boundPair (p (tag-3)) K j J c

variable {A K J B c η : ℕ}

theorem bounded_ticket (hs : SheetVerified) (h : ticketOK η = true) :
    spanK η < 30 ∧ (spanZ η:ℝ) ≤ prec*overlap ((spanD η:ℝ)/100) (rate (spanK η)) := by
  rw [ticketOK,decide_eq_true_eq] at h
  rw [h.2.2]
  exact ⟨h.2.1,overlap_code hs h.1 (prices_positive ⟨_,h.2.1⟩)⟩

theorem reverse_point (h : boundReverse A k j c) (ha : a+120 ≤ A) (hb : (k:ℝ) ≤ b) :
    (c:ℝ)/1000000 ≤ b/100-0.04*(j/100*(2*((a+1)/40)+j/100)) := by
  have hh : (c:ℝ)+4*j*(5*(A:ℝ)+j) ≤ 10000*k+4*(j:ℝ)*595 := by
    unfold boundReverse at h
    exact_mod_cast h
  linarith only [hh,hb,mul_le_mul_of_nonneg_right ha (Nat.cast_nonneg (α:=ℝ) j)]

theorem reverse_cells (hl : boundReverse A k j c) (hu : boundReverse A k (J+1) c)
    (ha : a+120 ≤ A) (hb : (k:ℝ) ≤ b) (hn : j ≤ n) (hm : n ≤ J) :
    (c:ℝ)/1000000 ≤ reverseMin ((a+1)/40) (b/100) (n/100) (((n:ℝ)+1)/100) := by
  have h1 := reverse_point hl ha hb
  have h2 := reverse_point hu ha hb
  have hx : (j:ℝ) ≤ n := by exact_mod_cast hn
  have hy : (n:ℝ) ≤ J := by exact_mod_cast hm
  rw [Nat.cast_add,Nat.cast_one] at h2
  have he (x : ℝ) (hh : x ∈ Icc ((j:ℝ)/100) (((J:ℝ)+1)/100)) :
      (c:ℝ)/1000000 ≤ b/100-0.04*(x*(2*((a+1)/40)+x)) := by
    have hz := endpoints (D:=(a+1)/40) hh
    rcases le_max_iff.mp hz with h|h <;> linarith only [h1,h2,h]
  rw [reverseMin]
  rcases max_choice ((n:ℝ)/100*(2*((a+1)/40)+n/100))
    (((n:ℝ)+1)/100*(2*((a+1)/40)+(n+1)/100)) with h|h
  · rw [h]
    exact he _ ⟨by linarith only [hx],by linarith only [hy]⟩
  rw [h]
  exact he _ ⟨by linarith only [hx],by linarith only [hy]⟩

theorem pair_cells (hs : SheetVerified) (ht : ticketOK η = true)
    (h : boundPair η K j J c = true) (hb : b ≤ K) (hn : j ≤ n) (hm : n ≤ J) :
    (c:ℝ)/1000000 ≤ binMin ((b+1)/100) (n/100) (((n:ℝ)+1)/100) (rate (spanK η)) := by
  obtain ⟨hk,ho⟩ := bounded_ticket hs ht
  rw [boundPair,decide_eq_true_eq] at h
  have hx : (j:ℝ) ≤ n := by exact_mod_cast hn
  have hy : (n:ℝ) ≤ J := by exact_mod_cast hm
  have hw : (((n:ℝ)+1)/100) ≤ (spanD η:ℝ)/100 := by
    rw [h.1,Nat.cast_add,Nat.cast_one]
    linarith only [hy]
  have hv := overlap_decreases (rate_pos hk) (by positivity) hw
  have hq := ho.trans (mul_le_mul_of_nonneg_left hv precision_pos.le)
  have hp := mul_le_mul (pow_le_pow_left₀ (Nat.cast_nonneg _) hx 2) hq
    (Nat.cast_nonneg _) (sq_nonneg _)
  have hr : (c:ℝ)*rateN (spanK η)*10000+((K:ℝ)+1)*100000000000000000 ≤ (j:ℝ)*j*spanZ η := by
    exact_mod_cast h.2
  rw [binMin,le_div_iff₀ (rate_pos hk)]
  rw [show (prec:ℝ)=1000000000000000 by norm_num [prec]] at hp
  unfold rate at hp ⊢
  linarith only [hr,hp,hb]

end Wits.Gaussian.V14.Geo
