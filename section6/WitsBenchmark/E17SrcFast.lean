/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.E17SrcTail

@[expose] public section

/-! E.17, light route: the functions of E17SrcTail with natural numbers only, for the kernel. Subtraction
is cut off at 0, which keeps every lower bound true because the bounded quantity is positive. -/
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Inward.Reach.Joint.CutData.Sweep.Light.Src
open Parameters Reference Remote Trace Gain MatrixProof Adjacent Transfer Central Local TableBound
set_option maxHeartbeats 4000000
set_option maxRecDepth 50000
set_option autoImplicit false

variable {n r m : ℕ} {x : ℝ}

def upF (w Y : ℕ) : ℕ :=
  Nat.add (Nat.add (Nat.div (Nat.add (Nat.mul w (Nat.sub (Nat.add 80000000000000000 (Nat.mul Y Y)) (Nat.mul 400000000 Y)))
    79999999999999999) 80000000000000000) (Nat.div w 67108864)) 1
def dnF (w Y : ℕ) : ℕ :=
  Nat.sub (Nat.div (Nat.mul w (Nat.sub (Nat.add 48000000000000000000000000 (Nat.mul 600000000 (Nat.mul Y Y)))
    (Nat.add (Nat.mul 240000000000000000 Y) (Nat.mul Y (Nat.mul Y Y))))) 48000000000000000000000000)
    (Nat.add (Nat.div w 67108864) 1)
def turnF (n r : ℕ) : ℕ := Nat.mul r (Nat.add (Nat.mul 10 n) r)
def fhN (n r : ℕ) : ℕ := upF (wt n) (turnF n r)
def flN (n r : ℕ) : ℕ := dnF (wt n) (turnF n r)
def thG (d f r : ℕ) : ℕ := Nat.sub (Nat.add (Nat.add d (Nat.div d 8388608)) 137217579779831) (Nat.div (Nat.mul r f) 2000)
def tlG (d f r : ℕ) : ℕ :=
  Nat.sub (Nat.sub (Nat.add d 137216400802480) (Nat.add (Nat.div d 8388608) 1)) (Nat.div (Nat.add (Nat.mul r f) 1999) 2000)
def gapF (n : ℕ) : ℕ := Nat.sub 8134473822189166639563769104686872 (jt n)
/-- Upper and lower bound of the tail at `m/2000`, `m ≤ 92805`; the density is read only between grid points. -/
def thF (m : ℕ) : ℕ :=
  cond (Nat.beq (Nat.mod m 5) 0) (thG (gapF (Nat.div m 5)) 0 0) (thG (gapF (Nat.div m 5)) (flN (Nat.div m 5) (Nat.mod m 5)) (Nat.mod m 5))
def tlF (m : ℕ) : ℕ :=
  cond (Nat.beq (Nat.mod m 5) 0) (tlG (gapF (Nat.div m 5)) 0 0) (tlG (gapF (Nat.div m 5)) (fhN (Nat.div m 5) 0) (Nat.mod m 5))

/-- Clamped positions. -/
def fhP (m : ℕ) : ℕ := cond (Nat.ble m 92805) (fhN (Nat.div m 5) (Nat.mod m 5)) (fhN 18561 0)
def flP (m : ℕ) : ℕ := cond (Nat.ble m 92805) (flN (Nat.div m 5) (Nat.mod m 5)) 0
def thP (m : ℕ) : ℕ := cond (Nat.ble m 92805) (thF m) (thF 92805)
def tlP (m : ℕ) : ℕ := cond (Nat.ble m 92805) (tlF m) 0

def fhi : ℤ → ℤ
  | .ofNat m => .ofNat (fhP m)
  | .negSucc m => .ofNat (fhP (Nat.succ m))
def flo : ℤ → ℤ
  | .ofNat m => .ofNat (flP m)
  | .negSucc m => .ofNat (flP (Nat.succ m))
def qhi : ℤ → ℤ
  | .ofNat m => .ofNat (thP m)
  | .negSucc m => .ofNat (Nat.sub 16268947644851398842291782391998185 (tlP (Nat.succ m)))
def qlo : ℤ → ℤ
  | .ofNat m => .ofNat (tlP m)
  | .negSucc m => .ofNat (Nat.sub 16268947644851398842265889446024042 (thP (Nat.succ m)))

/-! ### Comparison with the integer functions -/
theorem ndiv (a b : ℕ) : Nat.div a b = a/b := rfl
theorem nmod (a b : ℕ) : Nat.mod a b = a%b := rfl
theorem turn_cast (n r : ℕ) : ((turnF n r:ℕ):ℤ) = turn n r := by
  unfold turnF turn
  simp only [Nat.mul_eq,Nat.add_eq]
  push_cast
  ring
theorem turn_le (h : n ≤ 18561) (h' : r ≤ 4) : turnF n r ≤ 928000 := by
  unfold turnF
  simp only [Nat.mul_eq,Nat.add_eq]
  have : r*(10*n+r) ≤ 4*(10*18561+4) := Nat.mul_le_mul h' (by omega)
  omega
theorem Wz_cast (n : ℕ) : Wz wt n = wt n := by simp [Wz]
theorem Jz_cast (n : ℕ) : Jz jt n = jt n := by simp [Jz]

theorem up_cast {w Y : ℕ} (h : Y ≤ 928000) : ((upF w Y:ℕ):ℤ) = fUpG Y w := by
  unfold upF fUpG cup
  simp only [Nat.mul_eq,Nat.add_eq,Nat.sub_eq,ndiv]
  have h₁ : 400000000*Y ≤ 80000000000000000+Y*Y := by omega
  have e : ((w*(80000000000000000+Y*Y-400000000*Y):ℕ):ℤ) = (w:ℤ)*(80000000000000000-400000000*(Y:ℤ)+(Y:ℤ)^2) := by
    rw [Nat.cast_mul,Nat.cast_sub h₁]
    push_cast
    ring
  rw [←e]
  generalize w*(80000000000000000+Y*Y-400000000*Y) = P
  omega
theorem dn_cast {w Y : ℕ} (h : Y ≤ 928000) : ((dnF w Y:ℕ):ℤ) = max 0 (fDnG Y w) := by
  unfold dnF fDnG
  simp only [Nat.mul_eq,Nat.add_eq,Nat.sub_eq,ndiv]
  have h₁ : 240000000000000000*Y+Y*(Y*Y) ≤ 48000000000000000000000000+600000000*(Y*Y) := by
    have h₂ : Y*(Y*Y) ≤ 928000*(Y*Y) := Nat.mul_le_mul_right _ h
    generalize Y*Y = Z at *
    generalize Y*Z = X at *
    omega
  have e : ((w*(48000000000000000000000000+600000000*(Y*Y)-(240000000000000000*Y+Y*(Y*Y))):ℕ):ℤ) =
      (w:ℤ)*(48000000000000000000000000-240000000000000000*(Y:ℤ)+600000000*(Y:ℤ)^2-(Y:ℤ)^3) := by
    rw [Nat.cast_mul,Nat.cast_sub h₁]
    push_cast
    ring
  rw [←e]
  generalize w*(48000000000000000000000000+600000000*(Y*Y)-(240000000000000000*Y+Y*(Y*Y))) = P
  omega

theorem fh_cast (h : n ≤ 18561) (h' : r ≤ 4) : ((fhN n r:ℕ):ℤ) = fUpN n r := by
  unfold fhN fUpN
  rw [up_cast (turn_le h h'),turn_cast,Wz_cast]
theorem fl_cast (h : n ≤ 18561) (h' : r ≤ 4) : ((flN n r:ℕ):ℤ) = max 0 (fDnN n r) := by
  unfold flN fDnN
  rw [dn_cast (turn_le h h'),turn_cast,Wz_cast]

theorem jt_le (h : n ≤ 18561) : (jt n:ℤ) ≤ jEnd := by
  obtain ⟨g₁,_⟩ := jz_ok table_ok (l:=n) (k:=18561) (by omega) (by omega) le_rfl
  rw [jEnd_eq,Jz_cast] at g₁
  have hi : 0 ≤ In (gz n) (gz 18561) := by
    refine in_nonneg ?_
    have : ((n:ℤ):ℝ) ≤ ((18561:ℤ):ℝ) := by exact_mod_cast h
    unfold gz
    exact div_le_div_of_nonneg_right this (by norm_num)
  have : (0:ℝ) ≤ ((jEnd-jt n:ℤ):ℝ) := le_trans (mul_nonneg (by norm_num) (by positivity)) g₁
  have : 0 ≤ jEnd-(jt n:ℤ) := by exact_mod_cast this
  omega
theorem gap_cast (h : n ≤ 18561) : ((gapF n:ℕ):ℤ) = jEnd-Jz jt n := by
  have h₁ := jt_le h
  rw [Jz_cast]
  unfold gapF
  simp only [Nat.sub_eq]
  unfold jEnd at *
  omega

/-- The two tail bounds at a table position. -/
theorem tail_fast (h : n ≤ 18561) (h' : r ≤ 4) :
    ((tlG (gapF n) (fhN n 0) r:ℕ):ℝ) ≤ 2^110*tl (((5*(n:ℤ)+(r:ℤ):ℤ):ℝ)/2000) ∧
    2^110*tl (((5*(n:ℤ)+(r:ℤ):ℤ):ℝ)/2000) ≤ (thG (gapF n) (flN n r) r:ℕ) := by
  obtain ⟨h₁,h₂⟩ := tail_ok (n:=n) (r:=r) (by omega) (by omega) (by omega) (by omega)
  have h₃ : 0 < 2^110*tl (((5*(n:ℤ)+(r:ℤ):ℤ):ℝ)/2000) := mul_pos (by positivity) (tl_pos _)
  have f₁ := fh_cast (n:=n) (r:=0) h (by omega)
  have f₂ := fl_cast h h'
  have g := gap_cast h
  have a₁ : ((r*fhN n 0:ℕ):ℤ) = (r:ℤ)*fUpN n 0 := by rw [Nat.cast_mul,f₁];rfl
  have b₁ : ((tlG (gapF n) (fhN n 0) r:ℕ):ℤ) = max 0 (tDnN n r) := by
    unfold tlG tDnN gm cup eLow
    simp only [Nat.mul_eq,Nat.add_eq,Nat.sub_eq,ndiv]
    rw [←g,←a₁]
    generalize r*fhN n 0 = P
    generalize gapF n = d
    omega
  constructor
  · have : ((tlG (gapF n) (fhN n 0) r:ℕ):ℝ) = max 0 (tDnN n r:ℝ) := by exact_mod_cast b₁
    rw [this]
    exact max_le h₃.le h₁
  rcases le_total 0 (fDnN n r) with k|k
  · refine h₂.trans ?_
    have a₂ : ((r*flN n r:ℕ):ℤ) = (r:ℤ)*fDnN n r := by rw [Nat.cast_mul,f₂,max_eq_right k]
    have : tUpN n r ≤ ((thG (gapF n) (flN n r) r:ℕ):ℤ) := by
      unfold thG tUpN gp eHigh
      simp only [Nat.mul_eq,Nat.add_eq,Nat.sub_eq,ndiv]
      rw [←g,←a₂]
      generalize r*flN n r = P
      generalize gapF n = d
      omega
    exact_mod_cast this
  obtain ⟨_,h₄⟩ := tail_ok (n:=n) (r:=0) (by omega) (by omega) le_rfl (by omega)
  have a₂ : flN n r = 0 := by
    rw [max_eq_left k] at f₂
    exact_mod_cast f₂
  have : tUpN n 0 ≤ ((thG (gapF n) (flN n r) r:ℕ):ℤ) := by
    rw [a₂]
    unfold thG tUpN gp eHigh
    simp only [Nat.mul_eq,Nat.add_eq,Nat.sub_eq,ndiv]
    rw [←g]
    generalize gapF n = d
    omega
  refine (mul_le_mul_of_nonneg_left (tl_anti ?_) (by positivity)).trans (h₄.trans (by exact_mod_cast this))
  refine div_le_div_of_nonneg_right ?_ (by norm_num)
  exact_mod_cast (by omega : 5*(n:ℤ)+0 ≤ 5*(n:ℤ)+(r:ℤ))

theorem edge_fast (h : n ≤ 18561) :
    ((tlG (gapF n) 0 0:ℕ):ℝ) ≤ 2^110*tl (((5*(n:ℤ)+((0:ℕ):ℤ):ℤ):ℝ)/2000) ∧
    2^110*tl (((5*(n:ℤ)+((0:ℕ):ℤ):ℤ):ℝ)/2000) ≤ (thG (gapF n) 0 0:ℕ) := by
  have h₁ := tail_fast (n:=n) (r:=0) h (by omega)
  have e₁ (f : ℕ) : tlG (gapF n) f 0 = tlG (gapF n) 0 0 := by
    unfold tlG;simp only [Nat.mul_eq,Nat.zero_mul]
  have e₂ (f : ℕ) : thG (gapF n) f 0 = thG (gapF n) 0 0 := by
    unfold thG;simp only [Nat.mul_eq,Nat.zero_mul]
  rwa [e₁,e₂] at h₁

theorem cond_in (h : m ≤ 92805) (a b : ℕ) : cond (Nat.ble m 92805) a b = a := by
  rw [Nat.ble_eq_true_of_le h,cond_true]
theorem cond_out (h : 92805 < m) (a b : ℕ) : cond (Nat.ble m 92805) a b = b := by
  have k : Nat.ble m 92805 = false := by
    rw [←Bool.not_eq_true,Nat.ble_eq]
    exact not_le.mpr h
  rw [k,cond_false]
theorem cond_zero (h : m = 0) (a b : ℕ) : cond (Nat.beq m 0) a b = a := by rw [h];rfl
theorem cond_some (h : m ≠ 0) (a b : ℕ) : cond (Nat.beq m 0) a b = b := by
  have k : Nat.beq m 0 = false := by
    rw [←Bool.not_eq_true]
    exact fun g => h (Nat.eq_of_beq_eq_true g)
  rw [k,cond_false]

theorem spot_fast (h : m ≤ 92805) :
    ((tlF m:ℕ):ℝ) ≤ 2^110*tl (((m:ℤ):ℝ)/2000) ∧ 2^110*tl (((m:ℤ):ℝ)/2000) ≤ (thF m:ℕ) := by
  unfold tlF thF
  rw [ndiv,nmod]
  by_cases k : m%5 = 0
  · have h₁ := edge_fast (n:=m/5) (by omega)
    have e : 5*((m/5:ℕ):ℤ)+((0:ℕ):ℤ) = m := by omega
    rw [e] at h₁
    rw [cond_zero k,cond_zero k]
    exact h₁
  have h₁ := tail_fast (n:=m/5) (r:=m%5) (by omega) (by omega)
  have e : 5*((m/5:ℕ):ℤ)+((m%5:ℕ):ℤ) = m := by omega
  rw [e] at h₁
  rw [cond_some k,cond_some k]
  exact h₁

theorem half_fast (m : ℕ) :
    ((tlP m:ℕ):ℝ) ≤ 2^110*tl (((m:ℤ):ℝ)/2000) ∧ 2^110*tl (((m:ℤ):ℝ)/2000) ≤ (thP m:ℕ) := by
  unfold tlP thP
  rcases le_or_gt m 92805 with h|h
  · rw [cond_in h,cond_in h]
    exact spot_fast h
  rw [cond_out h,cond_out h]
  have ho := tl_pos (((m:ℤ):ℝ)/2000)
  refine ⟨by rw [Nat.cast_zero];positivity,le_trans (mul_le_mul_of_nonneg_left (tl_anti ?_)
    (by positivity)) (spot_fast (m:=92805) le_rfl).2⟩
  refine div_le_div_of_nonneg_right ?_ (by norm_num)
  exact_mod_cast h.le

theorem side_fast (m : ℕ) :
    ((flP m:ℕ):ℝ) ≤ 2^110*om (((m:ℤ):ℝ)/2000) ∧ 2^110*om (((m:ℤ):ℝ)/2000) ≤ (fhP m:ℕ) := by
  have ho := om_pos (((m:ℤ):ℝ)/2000)
  have key (n r : ℕ) (h : n ≤ 18561) (h' : r ≤ 4) :
      ((flN n r:ℕ):ℝ) ≤ 2^110*om (((5*(n:ℤ)+(r:ℤ):ℤ):ℝ)/2000) ∧
      2^110*om (((5*(n:ℤ)+(r:ℤ):ℤ):ℝ)/2000) ≤ (fhN n r:ℕ) := by
    obtain ⟨h₁,h₂⟩ := node_ok (n:=n) (r:=r) (by omega) (by omega) (by omega) (by omega)
    have e₁ : ((flN n r:ℕ):ℝ) = max 0 (fDnN n r:ℝ) := by exact_mod_cast fl_cast h h'
    have e₂ : ((fhN n r:ℕ):ℝ) = fUpN n r := by exact_mod_cast fh_cast h h'
    rw [e₁,e₂]
    exact ⟨max_le (mul_pos (by positivity) (om_pos _)).le h₁,h₂⟩
  unfold flP fhP
  rcases le_or_gt m 92805 with h|h
  · rw [cond_in h,cond_in h,ndiv,nmod]
    have h₁ := key (m/5) (m%5) (by omega) (by omega)
    have e : 5*((m/5:ℕ):ℤ)+((m%5:ℕ):ℤ) = m := by omega
    rw [e] at h₁
    exact h₁
  rw [cond_out h,cond_out h]
  refine ⟨by rw [Nat.cast_zero];positivity,le_trans (mul_le_mul_of_nonneg_left (om_anti ?_ ?_)
    (by positivity)) (key 18561 0 le_rfl (by omega)).2⟩
  · norm_num
  refine div_le_div_of_nonneg_right ?_ (by norm_num)
  exact_mod_cast h.le

theorem flip_pos (m : ℕ) : ((Int.negSucc m:ℤ):ℝ)/2000 = -((((Nat.succ m:ℕ):ℤ):ℝ)/2000) := by
  rw [Int.negSucc_eq]
  push_cast
  ring

/-- The survival function and the density of the source in the common scale `κ`, for the kernel. -/
theorem src_fast : ∃ κ : ℝ, 0 < κ ∧ κ ≤ qTot ∧ ∀ k : ℤ,
    ((qlo k:ℝ) ≤ κ*Q₀ ((k:ℝ)/2000) ∧ κ*Q₀ ((k:ℝ)/2000) ≤ qhi k) ∧
    ((flo k:ℝ) ≤ κ*dens classical ((k:ℝ)/2000) ∧ κ*dens classical ((k:ℝ)/2000) ≤ fhi k) := by
  refine ⟨2^110/dens classical 0,div_pos (by positivity) dens_zero_pos,kappa_ok.2,fun k => ?_⟩
  have e₁ : 2^110/dens classical 0*Q₀ ((k:ℝ)/2000) = 2^110*tl ((k:ℝ)/2000) := by
    change _*Geo.tail classical _ = _
    unfold tl
    ring
  have e₂ : 2^110/dens classical 0*dens classical ((k:ℝ)/2000) = 2^110*om ((k:ℝ)/2000) := by
    rw [dens_om ((k:ℝ)/2000)]
    field_simp [dens_zero_pos.ne']
    try ring
  rw [e₁,e₂]
  cases k with
  | ofNat m =>
    have h₁ := half_fast m
    have h₂ := side_fast m
    exact ⟨h₁,h₂⟩
  | negSucc m =>
    obtain ⟨h₁,h₂⟩ := half_fast (Nat.succ m)
    have h₃ := side_fast (Nat.succ m)
    obtain ⟨h₄,h₅⟩ := half_ok
    have p := tl_pos (((Int.negSucc m:ℤ):ℝ)/2000)
    rw [flip_pos] at p ⊢
    rw [om_neg]
    refine ⟨?_,h₃⟩
    rw [tl_neg] at p ⊢
    have p' := mul_pos (by positivity : (0:ℝ) < 2^110) p
    have q₁ : ((qlo (Int.negSucc m):ℤ):ℝ) = max 0 ((halfLo:ℝ)-(thP (Nat.succ m):ℕ)) := by
      have : qlo (Int.negSucc m) = max 0 (halfLo-(thP (Nat.succ m):ℕ)) := by
        change ((16268947644851398842265889446024042-thP (Nat.succ m):ℕ):ℤ) = _
        unfold halfLo
        generalize thP (Nat.succ m) = P
        omega
      rw [this]
      push_cast
      rfl
    have q₂ : (halfHi:ℝ)-(tlP (Nat.succ m):ℕ) ≤ ((qhi (Int.negSucc m):ℤ):ℝ) := by
      have : halfHi-(tlP (Nat.succ m):ℕ) ≤ qhi (Int.negSucc m) := by
        change _ ≤ ((16268947644851398842291782391998185-tlP (Nat.succ m):ℕ):ℤ)
        unfold halfHi
        generalize tlP (Nat.succ m) = P
        omega
      exact_mod_cast this
    constructor
    · rw [q₁]
      exact max_le p'.le (by linarith only [h₂,h₄])
    linarith only [h₁,h₅,q₂]

end Wits.Gaussian.V14.Inward.Reach.Joint.CutData.Sweep.Light.Src
end
