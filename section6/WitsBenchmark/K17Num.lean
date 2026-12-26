/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.E17LightPack
public import WitsBenchmark.E17ColTabsOf
public import WitsBenchmark.E17RiskTree

@[expose] public section

/-! Reduced E.17: strict integer operations for the kernel, each equal to the operation of the old checker. -/
noncomputable section
namespace Wits.Gaussian.V14.Inward.Reach.Joint.CutData.Sweep.Light.Red
open Col (seqN seqZ seqN_eq seqZ_eq zm za zd zle zm_eq za_eq zd_eq cond_true zle_ok)
set_option autoImplicit false
set_option exponentiation.threshold 100000

def zneg (a : ℤ) : ℤ := Int.rec (motive := fun _ => ℤ) (fun n => Int.negOfNat n) (fun n => Int.ofNat (Nat.succ n)) a
theorem zneg_eq (a : ℤ) : zneg a = -a := by cases a <;> rfl
def zs (a b : ℤ) : ℤ := Int.rec (motive := fun _ => ℤ)
    (fun m => Int.rec (motive := fun _ => ℤ) (fun n => zd m n) (fun n => Int.ofNat (Nat.succ (Nat.add m n))) b)
    (fun m => Int.rec (motive := fun _ => ℤ) (fun n => Int.negSucc (Nat.add m n)) (fun n => zd n m) b) a
theorem zs_eq (a b : ℤ) : zs a b = a-b := by
  cases a with
  | ofNat m => cases b with
    | ofNat n => exact (zd_eq m n).trans (Int.subNatNat_eq_coe)
    | negSucc n => change ((m+n+1:ℕ):ℤ) = (m:ℤ)-Int.negSucc n;rw [Int.negSucc_eq];push_cast;ring
  | negSucc m => cases b with
    | ofNat n => change Int.negSucc (m+n) = Int.negSucc m-(n:ℤ);rw [Int.negSucc_eq,Int.negSucc_eq];push_cast;ring
    | negSucc n =>
      change zd n m = Int.negSucc m-Int.negSucc n
      rw [zd_eq,Int.subNatNat_eq_coe,Int.negSucc_eq,Int.negSucc_eq];ring
theorem zle_iff {x y : ℤ} : zle x y = true ↔ x ≤ y := by
  refine ⟨zle_ok,fun h => ?_⟩
  cases x with
  | ofNat m => cases y with
    | ofNat n => exact Nat.ble_eq_true_of_le (Int.ofNat_le.mp h)
    | negSucc n => exact absurd h (by rw [Int.negSucc_eq,Int.ofNat_eq_coe];omega)
  | negSucc m => cases y with
    | ofNat n => rfl
    | negSucc n => exact Nat.ble_eq_true_of_le (by rw [Int.negSucc_eq,Int.negSucc_eq] at h;omega)
theorem zle_no {x y : ℤ} (h : zle x y = false) : y ≤ x := by
  by_contra hh
  rw [zle_iff.mpr (not_le.mp hh).le] at h
  exact Bool.noConfusion h
def mx (a b : ℤ) : ℤ := cond (zle a b) b a
def mn (a b : ℤ) : ℤ := cond (zle a b) a b
theorem mx_eq (a b : ℤ) : mx a b = max a b := by
  unfold mx
  rcases h : zle a b with _|_
  · exact (max_eq_left (zle_no h)).symm
  exact (max_eq_right (zle_iff.mp h)).symm
theorem mn_eq (a b : ℤ) : mn a b = min a b := by
  unfold mn
  rcases h : zle a b with _|_
  · exact (min_eq_right (zle_no h)).symm
  exact (min_eq_left (zle_iff.mp h)).symm
/-- Floor and ceiling of a quotient by a natural number. -/
def fl (a : ℤ) (d : ℕ) : ℤ := Int.rec (motive := fun _ => ℤ) (fun n => Int.ofNat (Nat.div n d)) (fun n => Int.negSucc (Nat.div n d)) a
def ce (a : ℤ) (d : ℕ) : ℤ := Int.rec (motive := fun _ => ℤ) (fun n => Int.ofNat (Nat.div (Nat.add n (Nat.pred d)) d))
  (fun n => Int.negOfNat (Nat.div (Nat.succ n) d)) a
theorem fl_eq (a : ℤ) {d : ℕ} (h : 0 < d) : fl a d = a/(d:ℤ) := by
  cases a with
  | ofNat n => rfl
  | negSucc n =>
    obtain ⟨e,rfl⟩ := Nat.exists_eq_succ_of_ne_zero h.ne'
    rfl
theorem nat_ceil (n : ℕ) {d : ℕ} (h : 0 < d) : (((n+(d-1))/d:ℕ):ℤ) = cup n d := by
  unfold cup
  have hd : (0:ℤ) < d := by exact_mod_cast h
  symm
  rw [neg_eq_iff_eq_neg]
  have e₁ := Nat.div_add_mod (n+(d-1)) d
  have e₂ := Nat.mod_lt (n+(d-1)) h
  set q := (n+(d-1))/d
  set r := (n+(d-1))%d
  have e₁' : (d:ℤ)*q+r = n+(d-1) := by
    have : ((d*q+r:ℕ):ℤ) = ((n+(d-1):ℕ):ℤ) := by rw [e₁]
    push_cast [Nat.cast_sub (show 1 ≤ d from h)] at this
    linarith only [this]
  have e₂' : (r:ℤ) < d := by exact_mod_cast e₂
  have e₃ : (0:ℤ) ≤ r := Int.natCast_nonneg _
  exact ((Int.ediv_emod_unique (a:=-(n:ℤ)) (r:=(d:ℤ)-1-r) (q:=-(q:ℤ)) hd).mpr
    ⟨by linarith only [e₁'],by omega,by linarith only [e₃]⟩).1
theorem ce_eq (a : ℤ) {d : ℕ} (h : 0 < d) : ce a d = cup a d := by
  cases a with
  | ofNat n =>
    refine Eq.trans ?_ (nat_ceil n h)
    rfl
  | negSucc n =>
    change Int.negOfNat ((n+1)/d) = -(-(Int.negSucc n)/(d:ℤ))
    rw [Int.neg_negSucc,Int.negOfNat_eq]
    rfl
theorem cond_iff {a b : Bool} : cond a b false = true ↔ a = true ∧ b = true := by cases a <;> simp
end Wits.Gaussian.V14.Inward.Reach.Joint.CutData.Sweep.Light.Red
