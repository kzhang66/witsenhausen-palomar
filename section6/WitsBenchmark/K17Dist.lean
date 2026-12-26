/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.K17Tab

@[expose] public section

/-! Reduced E.17: distance of the cut from the mean of its left cell, strict form. -/
noncomputable section
namespace Wits.Gaussian.V14.Inward.Reach.Joint.CutData.Sweep.Light.Red
open Col (seqN seqZ seqN_eq seqZ_eq zm za zd zle zm_eq za_eq)
open Src
set_option autoImplicit false
def nt (z : ℤ) : ℕ := Int.rec (motive := fun _ => ℕ) (fun n => n) (fun _ => 0) z
def nt_eq {z : ℤ} (h : 0 ≤ z) : ((nt z:ℕ):ℤ) = z := by
  cases z with
  | ofNat n => rfl
  | negSucc n => exact absurd h (by simp)
def gmS (G : ℤ) : ℤ := zs (zs G (fl G 8388608)) 1
def gpS (G : ℤ) : ℤ := za (za G (fl G 8388608)) 1
def mHiS (A B G : ℤ) : ℤ := seqZ (zm 52428800000 (za (zs A B) (za (fl (za A B) 134217728) 1))) fun n =>
  ce n (nt (cond (zle 0 n) (gmS G) (gpS G)))
def mLoS (A B G : ℤ) : ℤ := seqZ (zm 52428800000 (zs (zs A B) (za (fl (za A B) 134217728) 1))) fun n =>
  fl n (nt (cond (zle 0 n) (gpS G) (gmS G)))
theorem gmS_eq (G : ℤ) : gmS G = gm G := by unfold gmS gm;rw [zs_eq,zs_eq,fl_eq _ (by norm_num)];rfl
theorem gpS_eq (G : ℤ) : gpS G = gp G := by unfold gpS gp;rw [za_eq,za_eq,fl_eq _ (by norm_num)];rfl
theorem gp_pos {G : ℤ} (h : 0 < gm G) : 0 < gp G := by unfold gm at h;unfold gp;omega
theorem if_zle {α : Type} (z : ℤ) (a b : α) : cond (zle 0 z) a b = if 0 ≤ z then a else b := by
  cases h' : zle 0 z
  · rw [if_neg (fun hh => by rw [zle_iff.mpr hh] at h';exact Bool.noConfusion h')];rfl
  rw [if_pos (zle_iff.mp h')];rfl
theorem ce_nt {n d : ℤ} (h : 0 < d) : ce n (nt d) = cup n d := by
  have e := nt_eq h.le
  have : 0 < nt d := by omega
  rw [ce_eq _ this,e]
theorem fl_nt {n d : ℤ} (h : 0 < d) : fl n (nt d) = n/d := by
  have e := nt_eq h.le
  have : 0 < nt d := by omega
  rw [fl_eq _ this,e]
theorem er_eq (A B : ℤ) : za (fl (za A B) 134217728) 1 = er (A+B) := by rw [za_eq,za_eq,fl_eq _ (by norm_num)];rfl
theorem mHiS_eq {A B G : ℤ} (h : 0 < gm G) : mHiS A B G = mHi A B G := by
  have h' := gp_pos h
  unfold mHiS mHi qHi
  rw [seqZ_eq,er_eq,zm_eq,za_eq,zs_eq,if_zle,gmS_eq,gpS_eq]
  refine ce_nt ?_
  split_ifs <;> assumption
theorem mLoS_eq {A B G : ℤ} (h : 0 < gm G) : mLoS A B G = mLo A B G := by
  have h' := gp_pos h
  unfold mLoS mLo qLo
  rw [seqZ_eq,er_eq,zm_eq,zs_eq,zs_eq,if_zle,gmS_eq,gpS_eq]
  refine fl_nt ?_
  split_ifs <;> assumption
def insS (i j a G : ℤ) : Bool := cond (zle 1 j) (cond (zle (-18561) a) (cond (zle i 18561) (zle 1 (gmS G)) false) false) false
theorem insS_eq (i j G : ℤ) : insS i j (i-j) G = inside i j G := by
  rw [Bool.eq_iff_iff]
  unfold insS inside
  simp only [cond_iff,zle_iff,gmS_eq,decide_eq_true_eq]
  exact Iff.rfl
def dLoS (c z : ℤ) : ℤ := seqZ (fl c 5242880) fun i => seqZ (fl z 5242880) fun j => seqZ (zs i j) fun a =>
  seqZ (zs (Jz jt i) (Jz jt a)) fun G => cond (insS i j a G)
    (seqZ (Wz wt a) fun A => seqZ (Wz wt i) fun B => mx 0 (zs (zm i 5242880) (mHiS A B G))) 0
def dHiS (c z : ℤ) : ℤ := seqZ (ce c 5242880) fun i => seqZ (ce z 5242880) fun j => seqZ (zs i j) fun a =>
  seqZ (zs (Jz jt i) (Jz jt a)) fun G => cond (insS i j a G)
    (seqZ (Wz wt a) fun A => seqZ (Wz wt i) fun B => zs (zm i 5242880) (mLoS A B G)) z
theorem dLoS_eq (c z : ℤ) : dLoS c z = Src.dLo c z := by
  unfold dLoS Src.dLo dLoG distLo
  simp only [seqZ_eq,zs_eq,zm_eq,mx_eq,fl_eq _ (show 0 < 5242880 by norm_num),insS_eq]
  change cond (inside (gdown c) (gdown z) (wG (gdown c) (gdown z))) _ 0 = _
  cases h : inside (gdown c) (gdown z) (wG (gdown c) (gdown z))
  · rfl
  have p : 0 < gm (wG (gdown c) (gdown z)) := by unfold inside at h;rw [decide_eq_true_eq] at h;exact h.2.2.2
  change max 0 (_-mHiS _ _ (wG (gdown c) (gdown z))) = _
  rw [mHiS_eq p]
  rfl
theorem dHiS_eq (c z : ℤ) : dHiS c z = Src.dHi c z := by
  unfold dHiS Src.dHi dHiG distHi
  simp only [seqZ_eq,zs_eq,zm_eq,ce_eq _ (show 0 < 5242880 by norm_num),insS_eq]
  change cond (inside (gupp c) (gupp z) (wG (gupp c) (gupp z))) _ z = _
  cases h : inside (gupp c) (gupp z) (wG (gupp c) (gupp z))
  · rfl
  have p : 0 < gm (wG (gupp c) (gupp z)) := by unfold inside at h;rw [decide_eq_true_eq] at h;exact h.2.2.2
  change _-mLoS _ _ (wG (gupp c) (gupp z)) = _
  rw [mLoS_eq p]
  rfl
/-- The two credits of the left cell. -/
def crLo (c z : ℤ) : ℤ := seqZ (dLoS c z) fun x => fl (zm 84 (fl (zm x x) 2097152000)) 100000
def crHi (c z v : ℤ) : ℤ := seqZ (dHiS c z) fun x => ce (za (zm 168 (ce (zm x x) 2097152000)) v) 100000
theorem crLo_eq (c z : ℤ) : crLo c z = credLo (Src.dLo c z) := by
  unfold crLo credLo dn
  rw [seqZ_eq,dLoS_eq,fl_eq _ (by norm_num),zm_eq,fl_eq _ (by norm_num),zm_eq]
  rfl
theorem crHi_eq (c z v : ℤ) : crHi c z (zm 84 v) = credHi (Src.dHi c z) v := by
  unfold crHi credHi up
  rw [seqZ_eq,dHiS_eq,ce_eq _ (by norm_num),za_eq,zm_eq,ce_eq _ (by norm_num),zm_eq,zm_eq]
  rfl
/-! Coarser lengths, so that the kernel meets the same closed credit again and again. -/
def dnR (z : ℤ) : ℤ := zm (fl z 5242880) 5242880
def upR (u z : ℤ) : ℤ := mn u (zm (ce z 5242880) 5242880)
theorem dnR_le (z : ℤ) : dnR z ≤ z := by
  unfold dnR
  rw [zm_eq,fl_eq _ (by norm_num)]
  exact Int.ediv_mul_le z (by norm_num)
theorem le_upR {u z : ℤ} (h : z ≤ u) : z ≤ upR u z ∧ upR u z ≤ u := by
  unfold upR
  rw [mn_eq,zm_eq,ce_eq _ (by norm_num)]
  refine ⟨le_min h ?_,min_le_left _ _⟩
  unfold cup
  have := Int.ediv_mul_le (-z) (show (5242880:ℤ) ≠ 0 by norm_num)
  push_cast
  linarith only [this]
def crLoR (c z : ℤ) : ℤ := seqZ (dnR z) fun z => crLo c z
def crHiR (c u z v : ℤ) : ℤ := seqZ (upR u z) fun z => crHi c z v
theorem crLoR_eq (c z : ℤ) : crLoR c z = credLo (Src.dLo c (dnR z)) := by unfold crLoR;rw [seqZ_eq,crLo_eq]
theorem crHiR_eq (c u z v : ℤ) : crHiR c u z (zm 84 v) = credHi (Src.dHi c (upR u z)) v := by unfold crHiR;rw [seqZ_eq,crHi_eq]
end Wits.Gaussian.V14.Inward.Reach.Joint.CutData.Sweep.Light.Red
