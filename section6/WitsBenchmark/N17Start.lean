/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.N17G_T
public import WitsBenchmark.N17Book

@[expose] public section

/-! E.17: the first book of the run contains the initial box. -/
noncomputable section
namespace Wits.Gaussian.V14.Inward.Reach.Joint.CutData.Sweep.Light.Fast
set_option autoImplicit false
set_option maxRecDepth 100000
/-- Rows `i,…,i+n-1` contain the box `Z`. -/
def allIn (t : Tree) (Z : IB) (n : ℕ) : ℕ → Bool := Nat.rec (motive := fun _ => ℕ → Bool) (fun _ => true) (fun _ ih i => cond (Z.sub (bookOf t i)) (ih (Nat.succ i)) false) n
theorem allIn_ok {t : Tree} {Z : IB} : ∀ {n i : ℕ}, allIn t Z n i = true → ∀ k, i ≤ k → k < i+n → Z.sub (bookOf t k) = true
  | 0,i,_,k,h₁,h₂ => by omega
  | n+1,i,h,k,h₁,h₂ => by
    change cond (Z.sub (bookOf t i)) (allIn t Z n (i+1)) false = true at h
    rw [Red.cond_iff] at h
    rcases Nat.eq_or_lt_of_le h₁ with rfl|h₃
    · exact h.1
    exact allIn_ok h.2 k h₃ (by omega)
theorem s0 : allIn t0 centralI 516 0 = true := by decide +kernel
theorem s1 : allIn t0 broadI 1122 516 = true := by decide +kernel
theorem s2 : allIn t0 broadI 1122 1638 = true := by decide +kernel
theorem a0 : Actual (hit (real (bookOf t0))) := stage_ok (fun i hi => row_same (done_sub (by
  unfold start
  split_ifs with h
  · exact allIn_ok s0 i (Nat.zero_le _) (by omega)
  rcases lt_or_ge i 1638 with h₁|h₁
  · exact allIn_ok s1 i (by omega) (by omega)
  exact allIn_ok s2 i h₁ (by omega)))) start_hit
theorem stage_next {t t' : Tree} {l : List (ℕ × ℕ)} (h : restN t t' l 0 = true) (hl : AllG (Rows t t') l) (hG : Actual (hit (real (bookOf t)))) :
    Actual (hit (real (bookOf t'))) := stage_new hl h hG
end Wits.Gaussian.V14.Inward.Reach.Joint.CutData.Sweep.Light.Fast
