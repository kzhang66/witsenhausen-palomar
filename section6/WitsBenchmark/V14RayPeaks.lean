/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14RayCache
public import WitsBenchmark.V14RaySample

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.RayProof.Midpoint.Compact
open Parameters Reference Central Outer Signal Packet Source Estimate
set_option maxRecDepth 32000
set_option maxHeartbeats 8000000
variable {x a b c d t : ℝ} {j : Bin} {n r : ℕ} {i : Bool} {p q : Row}

def curved (p : Row) (k : ℕ) := decide (p (k+2)+p k ≤ 2*p (k+1)+5000)
def lowSafe (i : Bool) (k : ℕ) := decide (L i k+3725 ≤ 4*(4830+25*k)^2)
def highSafe (i : Bool) (m k : ℕ) := decide (H i m k+6825 ≤ 4*(5944-25*k)^2)
def highGood (i : Bool) (m : ℕ) := scan (highSafe i m) 201 && scan (curved (H i m)) 199

theorem low_ok (i : Bool) : (scan (lowSafe i) 41 && scan (curved (L i)) 39) = true := by
  cases i <;> decide +kernel
theorem high_ok (i : Bool) : scan (highGood i) 10 = true := by cases i <;> decide +kernel

def rises (p : Row) (v k : ℕ) := decide (9882500 + 5000*k + p k ≤ 200*v + p (k+1))
def peak (p : Row) (v : ℕ) : ℕ → ℕ
  | 0 => 0
  | k+1 => if rises p v k then k+1 else peak p v k

def request (p : Row) (v k : ℕ) :=
  reading p k - classical.k^2 * ((v:ℝ)/1000-knot k)^2

variable {v k m N : ℕ}

theorem peak_le (p : Row) (v N : ℕ) : peak p v N ≤ N := by
  induction N with
  | zero => exact le_rfl
  | succ N ih =>
    rw [peak]
    split_ifs <;> omega

theorem rises_iff : rises p v k = true ↔ request p v k ≤ request p v (k+1) := by
  rw [rises,decide_eq_true_eq]
  have he : 9882500 + 5000*k + p k ≤ 200*v + p (k+1) ↔
      (9882500:ℝ) + 5000*k + p k ≤ 200*v + p (k+1) := by norm_cast
  rw [he]
  unfold request reading knot
  rw [show classical.k=(1:ℝ)/5 from rfl,Nat.cast_add,Nat.cast_one]
  constructor <;> intro h <;> linarith only [h]

theorem to_peak (h : ∀ x, x+2 ≤ m+1 → curved p x = true) (hr : rises p v m = true)
    (hk : k ≤ m+1) : request p v k ≤ request p v (m+1) := by
  induction m with
  | zero =>
    interval_cases k
    · exact rises_iff.mp hr
    · exact le_rfl
  | succ m ih =>
    have ha : rises p v m = true := by
      have hh := h m le_rfl
      simp only [curved,rises,decide_eq_true_eq] at hh hr ⊢
      rw [show m+1+1=m+2 by omega] at hr
      omega
    by_cases hx : k ≤ m+1
    · exact (ih (fun x h₁ => h x (by omega)) ha hx).trans (rises_iff.mp hr)
    have he : k = m+1+1 := by omega
    rw [he]

theorem at_peak (h : ∀ x, x+2 ≤ N → curved p x = true) (hk : k ≤ N) (v : ℕ) :
    request p v k ≤ request p v (peak p v N) := by
  induction N generalizing k with
  | zero =>
    rw [show k = 0 by omega,peak]
  | succ N ih =>
    rw [peak]
    split_ifs with he
    · exact to_peak h he hk
    have hh := @ih N (fun x h₁ => h x (by omega)) le_rfl
    by_cases hx : k ≤ N
    · exact ih (fun x h₁ => h x (by omega)) hx
    have ha := not_le.mp (mt rises_iff.mpr he)
    rw [show k=N+1 by omega]
    exact ha.le.trans hh

theorem low_shape (i : Bool) (k : ℕ) (hk : k+2 ≤ 40) : curved (L i) k = true :=
  scan_elim (Bool.and_eq_true_iff.mp (low_ok i)).2 (by omega)

theorem high_shape (i : Bool) (hm : m ≤ 9) (k : ℕ) (hk : k+2 ≤ 200) : curved (H i m) k = true :=
  scan_elim (Bool.and_eq_true_iff.mp (scan_elim (high_ok i) (show m < 10 by omega))).2 (by omega)

theorem low_effort (i : Bool) (hk : k ≤ 40) (hv : x ≤ 44.57) :
    reading (L i) k + 0.000031 ≤ classical.k^2 * (x-knot k)^2 := by
  have he := scan_elim (Bool.and_eq_true_iff.mp (low_ok i)).1 (show k < 41 by omega)
  have h : (L i k:ℝ) + 3725 ≤ 4*(4830+25*(k:ℝ))^2 := by
    unfold lowSafe at he
    exact_mod_cast of_decide_eq_true he
  have hw : (44.57-knot k)^2 ≤ (x-knot k)^2 := by
    rw [sub_sq_comm,sub_sq_comm x]
    exact pow_le_pow_left₀ (by unfold knot; linarith only [Nat.cast_nonneg (α:=ℝ) k])
      (by linarith only [hv]) 2
  rw [show classical.k=(1:ℝ)/5 from rfl]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hw (sq_nonneg _))
  unfold reading knot
  linarith only [h]

theorem high_effort (i : Bool) (hm : m ≤ 9) (hk : k ≤ 200) (hv : 55.344 ≤ x) :
    reading (H i m) k + 0.000062 ≤ classical.k^2 * (x-knot k)^2 := by
  have he := scan_elim (Bool.and_eq_true_iff.mp (scan_elim (high_ok i)
    (show m < 10 by omega))).1 (show k < 201 by omega)
  unfold highSafe at he
  have h := Nat.cast_le (α:=ℝ) |>.mpr (of_decide_eq_true he)
  rw [Nat.cast_add,Nat.cast_mul,Nat.cast_pow,Nat.cast_sub (by omega : 25*k ≤ 5944)] at h
  push_cast at h
  have hw : (55.344-knot k)^2 ≤ (x-knot k)^2 := by
    exact pow_le_pow_left₀ (by unfold knot; linarith only [show (k:ℝ) ≤ 200 by exact_mod_cast hk])
      (by linarith only [hv]) 2
  rw [show classical.k=(1:ℝ)/5 from rfl]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hw (sq_nonneg _))
  unfold reading knot
  linarith only [h]
end Wits.Gaussian.V14.RayProof.Midpoint.Compact
