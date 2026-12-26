/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.K17Dist
public import WitsBenchmark.E17CertBoxOf

@[expose] public section

/-! Reduced E.17: one box of the certificate with shared values, for the kernel. -/
noncomputable section
namespace Wits.Gaussian.V14.Inward.Reach.Joint.CutData.Sweep.Light.Red
open Col (seqN seqZ seqN_eq seqZ_eq zm za zd zle zm_eq za_eq BT claim colV)
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxRecDepth 100000

abbrev U : ℕ := 2097152000
/-- One source interval: the context, its (constant) cell tables, and everything that depends on nothing else. -/
structure FC where
  k : Ctx
  m : TC
  a₁ : ℕ
  a₂ : ℕ
  b₁ : ℕ
  b₂ : ℕ
  Qa : ℕ
  Qb : ℕ
  Qc : ℕ
  Qd : ℕ
  P₁ : ℕ
  P₂ : ℕ
  sl : ℕ
  sr : ℕ
  E : ℕ
  q₁ : ℕ
  q₂ : ℕ
  q₃ : ℕ
  j₁ : ℕ
  j₂ : ℕ
  Bm : ℕ
  crL : ℤ
  crR : ℤ

/-! ### Splitting rules -/
def mkIS (a b : ℤ) (c : IS → Bool) : Bool := seqZ a fun a => seqZ b fun b => c ⟨a,b⟩
theorem mkIS_eq (a b : ℤ) (c : IS → Bool) : mkIS a b c = c ⟨a,b⟩ := by unfold mkIS;simp only [seqZ_eq]
def tidyF (k : Ctx) (Z : IB) (c : IB → Bool) : Bool :=
  mkIS (fl Z.gap.lo 2) (ce Z.gap.hi 2) fun h =>
  mkIS (mx (mx Z.off.lo (zs Z.dl.lo h.hi)) (zs h.lo Z.dr.hi)) (mn (mn Z.off.hi (zs Z.dl.hi h.lo)) (zs h.hi Z.dr.lo)) fun e =>
  mkIS (mx Z.gap.lo (za Z.dl.lo Z.dr.lo)) (mn Z.gap.hi (za Z.dl.hi Z.dr.hi)) fun g =>
  mkIS (fl g.lo 2) (ce g.hi 2) fun h =>
  mkIS (mx Z.dl.lo (za h.lo e.lo)) (mn Z.dl.hi (za h.hi e.hi)) fun l =>
  mkIS (mx Z.dr.lo (zs h.lo e.hi)) (mn Z.dr.hi (zs h.hi e.lo)) fun r =>
  mkIS (mx Z.left.lo (za l.lo k.l.lo)) (mn Z.left.hi (za l.hi k.l.hi)) fun L =>
  mkIS (mx Z.right.lo (za r.lo k.r.lo)) (mn Z.right.hi (za r.hi k.r.hi)) fun R => c ⟨g,e,l,r,L,R⟩
theorem tidyF_eq (k : Ctx) (Z : IB) (c : IB → Bool) : tidyF k Z c = c (tidy k Z) := by
  unfold tidyF
  simp only [mkIS_eq,mx_eq,mn_eq,za_eq,zs_eq,fl_eq _ (show 0 < 2 by norm_num),ce_eq _ (show 0 < 2 by norm_num)]
  rfl
def outIS (a b : IS) : Bool := cond (zle b.lo a.lo) (zle a.hi b.hi) false
def deadB (Z : IB) : Bool := cond (zle Z.gap.lo Z.gap.hi) (cond (zle Z.off.lo Z.off.hi) (cond (zle Z.dl.lo Z.dl.hi)
  (cond (zle Z.dr.lo Z.dr.hi) (cond (zle Z.left.lo Z.left.hi) (cond (zle Z.right.lo Z.right.hi) false true) true) true) true) true) true
def doneF (Z W : IB) : Bool := cond (deadB Z) true (cond (outIS Z.gap W.gap) (cond (outIS Z.off W.off) (cond (outIS Z.dl W.dl)
  (cond (outIS Z.dr W.dr) (cond (outIS Z.left W.left) (outIS Z.right W.right) false) false) false) false) false)
theorem outIS_iff {a b : IS} : outIS a b = true ↔ a.sub b = true := by
  unfold outIS IS.sub
  rw [cond_iff,zle_iff,zle_iff,Bool.and_eq_true,decide_eq_true_eq,decide_eq_true_eq]
theorem live_iff {a : IS} : a.live = zle a.lo a.hi := by
  unfold IS.live
  rw [Bool.eq_iff_iff,decide_eq_true_eq,zle_iff]
theorem deadB_eq (Z : IB) : deadB Z = !Z.live := by
  unfold deadB IB.live
  simp only [live_iff]
  cases zle Z.gap.lo Z.gap.hi <;> cases zle Z.off.lo Z.off.hi <;> cases zle Z.dl.lo Z.dl.hi <;> cases zle Z.dr.lo Z.dr.hi <;>
    cases zle Z.left.lo Z.left.hi <;> cases zle Z.right.lo Z.right.hi <;> rfl
theorem doneF_ok {Z W : IB} (h : doneF Z W = true) : Z.done W = true := by
  unfold doneF at h
  unfold IB.done
  rw [←deadB_eq]
  cases hd : deadB Z
  · rw [hd] at h
    simp only [Bool.cond_false,cond_iff,outIS_iff] at h
    unfold IB.sub
    simp only [Bool.false_or,Bool.and_eq_true]
    exact h
  rfl

/-! ### Natural quotients -/
def nc (n d : ℕ) : ℕ := Nat.div (Nat.add n (Nat.pred d)) d
theorem nc_eq (n : ℕ) {d : ℕ} (h : 0 < d) : ((nc n d:ℕ):ℤ) = cup n d := nat_ceil n h
theorem nc_cup {n d : ℕ} {a b : ℤ} (h : 0 < d) (ha : (n:ℤ) = a) (hb : (d:ℤ) = b) : cup a b = ((nc n d:ℕ):ℤ) := by
  rw [←ha,←hb,nc_eq n h]
def cx (s P : ℕ) : ℕ := Nat.div (Nat.add (Nat.mul s P) 2199023255551999) 2199023255552000
def fx (s P : ℕ) : ℕ := Nat.div (Nat.mul s P) 2199023255552000
theorem cx_eq (s P : ℕ) : upx s P = (cx s P:ℕ) := nc_cup (d:=2199023255552000) (by norm_num) (Nat.cast_mul _ _) rfl
theorem fx_eq (s P : ℕ) : dnx s P = (fx s P:ℕ) := by unfold dnx fx;norm_cast

/-! ### Columns -/
def find (T : BT) (r : ℕ) : BT := BT.rec (motive := fun _ => ℕ → BT) (fun R G n₀ V k _ => .leaf R G n₀ V k)
  (fun m _ _ f h r => cond (Nat.blt r m) (f r) (h r)) T r
theorem find_at (T : BT) (r n : ℕ) : T.at r n = (find T r).at r n := by
  induction T with
  | leaf => rfl
  | node m a b ha hb =>
    change (cond (Nat.blt r m) (a.at r n) (b.at r n)) = BT.at (cond (Nat.blt r m) (find a r) (find b r)) r n
    cases Nat.blt r m
    · exact hb
    exact ha
/-- Entries `256 r+n` and `256 r+n+1`, whose block must contain the gaps `[g,h]`. -/
def colsF (T : BT) (cnt e n g h : ℕ) (c : ℕ → ℕ → Bool) : Bool :=
  cond (Nat.blt (Nat.succ e) (Nat.mul 256 cnt)) (cond (Nat.blt n 180)
  (BT.rec (motive := fun _ => Bool) (fun R G n₀ V k =>
    cond (Nat.ble n₀ n) (seqN (Nat.sub n n₀) fun i => cond (Nat.blt (Nat.succ i) k)
      (cond (Nat.ble (Nat.mul G 2097152) (Nat.add g (Nat.mul R 2097152))) (cond (Nat.ble h (Nat.mul (Nat.add G R) 2097152))
        (seqN (colV V i) fun v => seqN (colV V (Nat.succ i)) fun v' => c v v') false) false) false) false)
    (fun _ _ _ _ _ => false) (find T (Nat.shiftRight e 8))) false) false
def colI (v : ℕ) : IC := ⟨claim v 0,claim v 1,claim v 2,claim v 3,claim v 4,claim v 5,claim v 6⟩

theorem blt_iff {a b : ℕ} : Nat.blt a b = true ↔ a < b := ⟨Nat.le_of_ble_eq_true,Nat.ble_eq_true_of_le⟩
theorem ble_iff {a b : ℕ} : Nat.ble a b = true ↔ a ≤ b := ⟨Nat.le_of_ble_eq_true,Nat.ble_eq_true_of_le⟩
theorem pick_in {R G n₀ V k n : ℕ} (h : n₀ ≤ n) (h' : n-n₀ < k) :
    Col.pick R G n₀ V k n = ⟨Col.gapOf R G,n,colI (colV V (n-n₀))⟩ := by
  unfold Col.pick
  rw [ble_iff.mpr h,show Nat.blt (Nat.sub n n₀) k = true from blt_iff.mpr h']
  simp only [Bool.cond_true,seqN_eq]
  rfl
theorem split_e {e n : ℕ} (h : n = Nat.land e 255) (hn : n < 180) :
    Nat.shiftRight (e+1) 8 = Nat.shiftRight e 8 ∧ Nat.land (e+1) 255 = n+1 := by
  have h₁ : n = e%256 := h.trans (Nat.and_two_pow_sub_one_eq_mod e 8)
  have h₂ : Nat.land (e+1) 255 = (e+1)%256 := Nat.and_two_pow_sub_one_eq_mod (e+1) 8
  have h₃ : ∀ x : ℕ, Nat.shiftRight x 8 = x/256 := fun x => Nat.shiftRight_eq_div_pow x 8
  rw [h₂,h₃,h₃]
  omega
theorem colsF_ok {T : BT} {cnt e n g h : ℕ} {c : ℕ → ℕ → Bool} (hn : n = Nat.land e 255) (H : colsF T cnt e n g h c = true) :
    ∃ v v', c v v' = true ∧ ∀ (w s : ℕ), 0 < s → w ≤ 512 →
      (Hint.mk n w s e (e+1)).fits (tabs T cnt) ⟨g,h⟩ = true ∧ ((tabs T cnt).ent e).col = colI v ∧ ((tabs T cnt).ent (e+1)).col = colI v' := by
  unfold colsF at H
  rw [cond_iff,blt_iff,cond_iff,blt_iff] at H
  obtain ⟨h₁,h₂,H⟩ := H
  obtain ⟨s₁,s₂⟩ := split_e hn h₂
  have a₁ : (tabs T cnt).ent e = (find T (Nat.shiftRight e 8)).at (Nat.shiftRight e 8) n := by
    change T.at _ _ = _
    rw [find_at,←hn]
  have a₂ : (tabs T cnt).ent (e+1) = (find T (Nat.shiftRight e 8)).at (Nat.shiftRight e 8) (n+1) := by
    change T.at _ _ = _
    rw [find_at,s₁,s₂]
  cases hf : find T (Nat.shiftRight e 8) with
  | node => rw [hf] at H;exact absurd H (by simp)
  | leaf R G n₀ V k =>
    rw [hf] at H a₁ a₂
    change cond (Nat.ble n₀ n) _ false = true at H
    simp only [seqN_eq,cond_iff,ble_iff,blt_iff] at H
    obtain ⟨h₃,h₄,h₅,h₆,H⟩ := H
    have b₁ : (tabs T cnt).ent e = ⟨Col.gapOf R G,n,colI (colV V (n-n₀))⟩ := a₁.trans (pick_in h₃ (by
      change n-n₀+1 < k at h₄;omega))
    have b₂ : (tabs T cnt).ent (e+1) = ⟨Col.gapOf R G,n+1,colI (colV V (n+1-n₀))⟩ := a₂.trans (pick_in (by omega) (by
      change n-n₀+1 < k at h₄;omega))
    rw [show n+1-n₀ = n-n₀+1 by omega] at b₂
    refine ⟨_,_,H,fun w s hs hw => ⟨?_,by rw [b₁];rfl,by rw [b₂];rfl⟩⟩
    have hsub : (IS.mk (g:ℤ) h).sub (Col.gapOf R G) = true := by
      unfold IS.sub Col.gapOf
      simp only [Nat.mul_eq,Nat.add_eq] at h₅ h₆
      have h₅ : (G:ℤ)*2097152 ≤ g+R*2097152 := by exact_mod_cast h₅
      have h₆ : (h:ℤ) ≤ (G+R)*2097152 := by exact_mod_cast h₆
      simp only [Bool.and_eq_true,decide_eq_true_eq]
      exact ⟨by linarith only [h₅],h₆⟩
    unfold Hint.fits
    simp only [b₁,b₂,hsub,Bool.and_eq_true,decide_eq_true_eq,and_true]
    change e+1 < 256*cnt at h₁
    refine ⟨by exact_mod_cast hs,h₂,hw,?_,?_⟩
    · change e < 256*cnt;omega
    exact h₁

/-! ### Mesh sums -/
def zlo (a₁ a₂ : ℕ) (z : ℤ) : ℤ := Int.rec (motive := fun _ => ℤ) (fun n => Int.ofNat (Nat.div (Nat.mul a₁ n) 2097152000))
  (fun n => Int.negOfNat (Nat.div (Nat.add (Nat.mul a₂ (Nat.succ n)) 2097151999) 2097152000)) z
def zhi (a₁ a₂ : ℕ) (z : ℤ) : ℤ := Int.rec (motive := fun _ => ℤ) (fun n => Int.ofNat (Nat.div (Nat.add (Nat.mul a₂ n) 2097151999) 2097152000))
  (fun n => Int.negOfNat (Nat.div (Nat.mul a₁ (Nat.succ n)) 2097152000)) z
theorem dn_mono_nn {a b z : ℤ} (h : a ≤ b) (hz : 0 ≤ z) : dn a z ≤ dn b z :=
  Int.ediv_le_ediv (by norm_num) (mul_le_mul_of_nonneg_right h hz)
theorem dn_mono_np {a b z : ℤ} (h : a ≤ b) (hz : z ≤ 0) : dn b z ≤ dn a z :=
  Int.ediv_le_ediv (by norm_num) (mul_le_mul_of_nonpos_right h hz)
theorem up_neg (a z : ℤ) : up a z = -dn a (-z) := by unfold up dn cup;rw [mul_neg]
theorem dn_nat (a n : ℕ) : dn a n = ((a*n/2097152000:ℕ):ℤ) := by unfold dn;norm_cast
theorem up_nat (a n : ℕ) : up a n = (((a*n+2097151999)/2097152000:ℕ):ℤ) := nc_cup (d:=2097152000) (by norm_num) (Nat.cast_mul _ _) rfl
theorem zlo_eq {a₁ a₂ : ℕ} (h : a₁ ≤ a₂) (z : ℤ) : zlo a₁ a₂ z = min (dn a₁ z) (dn a₂ z) := by
  have h' : (a₁:ℤ) ≤ a₂ := by exact_mod_cast h
  cases z with
  | ofNat n =>
    refine Eq.trans ?_ (min_eq_left (dn_mono_nn h' (Int.natCast_nonneg n))).symm
    exact (dn_nat a₁ n).symm
  | negSucc n =>
    rw [min_eq_right (dn_mono_np h' (Int.negSucc_lt_zero n).le)]
    have e : dn a₂ (Int.negSucc n) = -up a₂ ((n+1:ℕ):ℤ) := by rw [up_neg,neg_neg];rfl
    rw [e,up_nat]
    exact Int.negOfNat_eq
theorem zhi_eq {a₁ a₂ : ℕ} (h : a₁ ≤ a₂) (z : ℤ) : zhi a₁ a₂ z = max (up a₁ z) (up a₂ z) := by
  have h' : (a₁:ℤ) ≤ a₂ := by exact_mod_cast h
  cases z with
  | ofNat n =>
    refine Eq.trans ?_ (max_eq_right (a:=up a₁ (n:ℤ)) (by rw [up_neg,up_neg];exact neg_le_neg (dn_mono_np h' (by simp)))).symm
    exact (up_nat a₂ n).symm
  | negSucc n =>
    have e : ∀ a : ℕ, up a (Int.negSucc n) = -dn a ((n+1:ℕ):ℤ) := fun a => by rw [up_neg];rfl
    rw [e,e,max_eq_left (neg_le_neg (dn_mono_nn h' (Int.natCast_nonneg _))),dn_nat]
    exact Int.negOfNat_eq
def floorF (a₁ a₂ b₁ b₂ v : ℕ) : ℤ := zs (za (za (claim v 0) (zlo a₁ a₂ (claim v 2))) (zlo b₁ b₂ (claim v 4))) (ce (zm 4 (claim v 6)) 10000)
def roofF (a₁ a₂ b₁ b₂ v : ℕ) : ℤ := za (za (za (claim v 1) (zhi a₁ a₂ (claim v 3))) (zhi b₁ b₂ (claim v 5))) (ce (zm 4 (claim v 6)) 10000)
theorem floorF_eq {a₁ a₂ b₁ b₂ : ℕ} (h : a₁ ≤ a₂) (h' : b₁ ≤ b₂) (v : ℕ) : floorF a₁ a₂ b₁ b₂ v = (colI v).floor ⟨a₁,a₂⟩ ⟨b₁,b₂⟩ := by
  unfold floorF IC.floor colI
  rw [zs_eq,za_eq,za_eq,zlo_eq h,zlo_eq h',ce_eq _ (by norm_num),zm_eq]
  rfl
theorem roofF_eq {a₁ a₂ b₁ b₂ : ℕ} (h : a₁ ≤ a₂) (h' : b₁ ≤ b₂) (v : ℕ) : roofF a₁ a₂ b₁ b₂ v = (colI v).roof ⟨a₁,a₂⟩ ⟨b₁,b₂⟩ := by
  unfold roofF IC.roof colI
  rw [za_eq,za_eq,za_eq,zhi_eq h,zhi_eq h',ce_eq _ (by norm_num),zm_eq]
  rfl
def mixF (s w : ℕ) (f g : ℤ) : ℤ := zm (Int.ofNat s) (za (zm (Int.ofNat (Nat.sub 512 w)) f) (zm (Int.ofNat w) g))
theorem mixF_eq (s : ℕ) {w : ℕ} (hw : w ≤ 512) (f g : ℤ) : mixF s w f g = s*mix w f g := by
  unfold mixF mix
  simp only [zm_eq,za_eq,Nat.sub_eq,Int.ofNat_eq_coe]
  rw [Nat.cast_sub hw]
  rfl
end Wits.Gaussian.V14.Inward.Reach.Joint.CutData.Sweep.Light.Red
