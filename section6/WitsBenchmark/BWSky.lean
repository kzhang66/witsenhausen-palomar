/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.PracRiseRaw
public import WitsBenchmark.BWRaw

@[expose] public section

/-! Fast form of `Rise.accept` (180 cells of the reward height test), raw `Nat` arithmetic. Statement: `accept_of`, `all_of`. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 48000
namespace BW.Sky
open Wits.Gaussian.Local.Low.Rise
def ab (a b : Nat) : Nat := raw% (a-b)+(b-a)
def sqF (a b : Nat) : Nat := raw% ab a b*ab a b
def pe (v : Nat) : Nat := raw% 48384000000000000000000000000000000000000000000000000000+v*(16800000000000000000000000000000000+500000000000*v)
def po (v : Nat) : Nat := raw% 1344000000000000000000000000000000000000000000+v*(120000000000000000000000+v)
def qe (v : Nat) : Nat := raw% 48384000000000000000000000000000000000000000000000000000+v*(10080000000000000000000000000000000+100000000000*v)
def qo (v : Nat) : Nat := raw% 1075200000000000000000000000000000000000000000+48000000000000000000000*v
def p4 (q : Nat) : Nat := raw% (q*q)*(q*q)
/-- `P (a-b)`: positive and negative part, `Q (a-b)` likewise -/
def pp (a b : Nat) : Nat := raw% pe (sqF a b)+(a-b)*po (sqF a b)
def pn (a b : Nat) : Nat := raw% (b-a)*po (sqF a b)
def qp (a b : Nat) : Nat := raw% qe (sqF a b)+(b-a)*qo (sqF a b)
def qn (a b : Nat) : Nat := raw% (a-b)*qo (sqF a b)
def cdiv (n d : Nat) : Nat := raw% (n+(d-1))/d
def upF (m d a b : Nat) : Nat := cdiv (raw% m*1000000000*p4 (ab (qp a b) (qn a b))) (raw% d*p4 (ab (pp a b) (pn a b)))
def dnF (m a b : Nat) : Nat := raw% (m*1000000000*p4 (pp a b-pn a b))/(10000*p4 (ab (qp a b) (qn a b)))
def mx (a b : Nat) : Nat := raw% a+(b-a)
def mn (a b : Nat) : Nat := raw% a-(a-b)
def off (B s : Nat) : Nat := raw% s*(2*B+s)
def rf (k s : Nat) : Nat := mx 600 (raw% 1+(10000*s)/k)
def cAll (l c zp zn s d : Nat) : Bool := pick (Nat.ble l s) true (both (Nat.ble c d) (Nat.ble 100000001 (raw% (d-c)*(d+zn-zp))))
def bUp (B zp zn c n d : Nat) : Nat := upF (Nat.sub d c) 10000 (raw% 50*(d*zn)+25*(d*d)+off B (500*n)) (raw% 50*(d*zp))
def bDn (B zp zn c n d : Nat) : Nat := dnF (Nat.sub c d) (raw% 50*(d*zp)) (raw% 50*(d*zn)+25*(d*d)+off B (500*(n+1)))
def ray0 (B L p q s : Nat) : Nat := upF 10000 L (raw% off B s+q) p
def cP (B l j zp zn c L F ap an fp fn n d : Nat) : Nat :=
  pick (cAll l c zp zn (raw% 500*(n+1)) d) (ray0 B L ap an (raw% 500*n))
    (pick (Nat.ble c d) (pick (Nat.ble j (raw% 500*(n+1))) (mx (bUp B zp zn c n d) (ray0 B F fp fn (raw% 500*n))) (bUp B zp zn c n d))
      (pick (Nat.ble j (raw% 500*(n+1))) (ray0 B F fp fn (raw% 500*n)) 0))
def cN (B l j zp zn c n d : Nat) : Nat :=
  pick (cAll l c zp zn (raw% 500*(n+1)) d) 0 (pick (Nat.ble c d) 0
    (pick (Nat.ble j (raw% 500*(n+1))) 0 (mn (dnF c 0 (off B (raw% 500*(n+1)))) (bDn B zp zn c n d))))
def fP (B k l j zp zn c L F ap an fp fn n : Nat) : Nat := force (rf k (raw% 500*(n+1))) (cP B l j zp zn c L F ap an fp fn n)
def fN (B k l j zp zn c n : Nat) : Nat := force (rf k (raw% 500*(n+1))) (cN B l j zp zn c n)
def run (B k l j zp zn c L F ap an fp fn : Nat) : Bool :=
  Nat.ble (raw% sum (fP B k l j zp zn c L F ap an fp fn) 0 180+40*ray0 B L ap an 90000)
    (sum (fN B k l j zp zn c) 0 180)
def test (u : Band) (w : Attempt) : Bool :=
  both (decide (0 ≤ u.base ∧ 0 ≤ u.k ∧ 0 ≤ u.l ∧ 0 ≤ u.j ∧ 600 ≤ w.c ∧ 0 < w.allL ∧ 0 < w.farL ∧ -40000 ≤ w.z ∧ w.z ≤ 40000 ∧
    peak w.z w.c w.allL 0 ≤ 12*den ∧ peak w.z w.c w.farL 34000 ≤ 12*den))
  (force (peak w.z w.c w.allL 0).toNat fun ap => force (-peak w.z w.c w.allL 0).toNat fun an =>
   force (peak w.z w.c w.farL 34000).toNat fun fp => force (-peak w.z w.c w.farL 34000).toNat fun fn =>
   force w.z.toNat fun zp => force (-w.z).toNat fun zn => force w.c.toNat fun c => force w.allL.toNat fun L => force w.farL.toNat fun F =>
   run u.base.toNat u.k.toNat u.l.toNat u.j.toNat zp zn c L F ap an fp fn)
def tests (u : Band) (A : List Attempt) : Bool := List.rec true (fun w _ ih => both (test u w) ih) A
/-! ### Algebra -/
theorem mx_eq (a b : Nat) : mx a b = max a b := by show a+(b-a) = _; omega
theorem mn_eq (a b : Nat) : mn a b = min a b := by show a-(a-b) = _; omega
theorem pow4 {z : Int} {a b : Nat} (h : z = (a:Int)-b) : z^4 = (p4 (ab a b) : Nat) := by
  have e : ((ab a b : Nat) : Int) = |z| := by
    rw [show ab a b = (a-b)+(b-a) from rfl,h]
    rcases le_total b a with k | k
    · rw [abs_of_nonneg (by omega)]; omega
    · rw [abs_of_nonpos (by omega)]; omega
  rw [show p4 (ab a b) = (ab a b*ab a b)*(ab a b*ab a b) from rfl]
  push_cast; rw [e]
  rw [abs_mul_abs_self]; ring
theorem pow4_pos {z : Int} {a b : Nat} (h : z = (a:Int)-b) : (max 0 z)^4 = (p4 (a-b) : Nat) := by
  have e : ((a-b : Nat) : Int) = max 0 z := by omega
  rw [← e,show p4 (a-b) = ((a-b)*(a-b))*((a-b)*(a-b)) from rfl]
  generalize a-b = t
  push_cast; ring
theorem sq_cast (a b : Nat) : ((sqF a b : Nat) : Int) = ((a:Int)-b)^2 := by
  rw [show sqF a b = ((a-b)+(b-a))*((a-b)+(b-a)) from rfl]
  rcases le_total b a with k | k
  · rw [Nat.sub_eq_zero_of_le k]; push_cast [Nat.cast_sub k]; ring
  · rw [Nat.sub_eq_zero_of_le k]; push_cast [Nat.cast_sub k]; ring
theorem dif_cast (a b : Nat) : ((a-b : Nat) : Int)-((b-a : Nat) : Int) = (a:Int)-b := by omega
theorem P_cast (a b : Nat) : P ((a:Int)-b) = ((pp a b : Nat) : Int)-(pn a b : Nat) := by
  rw [show pp a b = pe (sqF a b)+(a-b)*po (sqF a b) from rfl,show pn a b = (b-a)*po (sqF a b) from rfl,
    show pe (sqF a b) = 48384000000000000000000000000000000000000000000000000000+sqF a b*(16800000000000000000000000000000000+500000000000*sqF a b) from rfl,show po (sqF a b) = 1344000000000000000000000000000000000000000000+sqF a b*(120000000000000000000000+sqF a b) from rfl]
  have h := dif_cast a b
  have h2 := sq_cast a b
  push_cast
  generalize ((a-b : Nat) : Int) = p at h ⊢
  generalize ((b-a : Nat) : Int) = q at h ⊢
  generalize ((sqF a b : Nat) : Int) = v at h2 ⊢
  generalize (a:Int)-b = y at h h2 ⊢
  subst h2
  obtain rfl : p = q+y := by linarith
  unfold P den; ring
theorem Q_cast (a b : Nat) : Q ((a:Int)-b) = ((qp a b : Nat) : Int)-(qn a b : Nat) := by
  rw [show qp a b = qe (sqF a b)+(b-a)*qo (sqF a b) from rfl,show qn a b = (a-b)*qo (sqF a b) from rfl,
    show qe (sqF a b) = 48384000000000000000000000000000000000000000000000000000+sqF a b*(10080000000000000000000000000000000+100000000000*sqF a b) from rfl,show qo (sqF a b) = 1075200000000000000000000000000000000000000000+48000000000000000000000*sqF a b from rfl]
  have h := dif_cast a b
  have h2 := sq_cast a b
  push_cast
  generalize ((a-b : Nat) : Int) = p at h ⊢
  generalize ((b-a : Nat) : Int) = q at h ⊢
  generalize ((sqF a b : Nat) : Int) = v at h2 ⊢
  generalize (a:Int)-b = y at h h2 ⊢
  subst h2
  obtain rfl : p = q+y := by linarith
  unfold Q den; ring
theorem cdiv_eq (n d : Nat) : -((-(n:Int))/(d:Int)) = (cdiv n d : Nat) := by
  show _ = (((n+(d-1))/d : Nat) : Int)
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · simp
  · have d1 := Nat.div_mul_le_self (n+(d-1)) d
    have d2 := Nat.lt_div_mul_add (a:=n+(d-1)) hd
    generalize (n+(d-1))/d = Q at d1 d2 ⊢
    obtain ⟨e,rfl⟩ : ∃ e, d = e+1 := ⟨d-1,by omega⟩
    have d1' : (Q:Int)*(e+1) ≤ n+e := by exact_mod_cast d1
    have d2' : (n:Int)+e < Q*(e+1)+(e+1) := by exact_mod_cast d2
    rw [neg_eq_iff_eq_neg]
    refine le_antisymm ?_ ?_
    · refine Int.lt_add_one_iff.mp (Int.ediv_lt_of_lt_mul (by push_cast; positivity) ?_)
      push_cast; nlinarith
    · refine Int.le_ediv_of_mul_le (by push_cast; positivity) ?_
      push_cast; nlinarith
theorem up_eq {m d a b : Nat} {x : Int} (h : x = (b:Int)-a) : roundTop m d x = (upF m d a b : Nat) := by
  unfold roundTop
  rw [if_neg (by omega),show -x = (a:Int)-b by omega,pow4 (Q_cast a b),pow4 (P_cast a b)]
  unfold upF
  rw [← cdiv_eq]
  congr 2
  · show _ = -(((m*1000000000*p4 (ab (qp a b) (qn a b)) : Nat)) : Int)
    unfold scale; push_cast <;> ring
theorem dn_eq {m a b : Nat} {x : Int} (hm : 0 < m) (h : x = (a:Int)-b) : roundTop (-(m:Int)) 10000 x = -((dnF m a b : Nat) : Int) := by
  unfold roundTop
  rw [if_pos (by omega),h,pow4 (Q_cast a b),pow4_pos (P_cast a b)]
  congr 1
  rw [show dnF m a b = (m*1000000000*p4 (pp a b-pn a b))/(10000*p4 (ab (qp a b) (qn a b))) from rfl,Int.natCast_div]
  congr 1
  unfold scale; push_cast; ring

theorem off_cast (B s : Nat) : ((off B s : Nat) : Int) = (s:Int)*(2*B+s) := by
  rw [show off B s = s*(2*B+s) from rfl]; push_cast; ring
section Cell
variable {B k l j c L F n : Nat} {z : Int}
theorem ray_eq {p : Int} {s : Nat} {i : Int} (hi : i = (off B s : Nat)) :
    roundTop 10000 L (p-i) = (ray0 B L p.toNat (-p).toNat s : Nat) := by
  refine up_eq (m:=10000) (h:=?_)
  show _ = (p.toNat:Int)-((off B s+(-p).toNat : Nat) : Int)
  rw [hi]; push_cast; omega
theorem roof_eq (s : Nat) : max (600:Int) (1+(10000*(s:Int))/(k:Int)) = (rf k s : Nat) := by
  unfold rf; rw [mx_eq]
  show _ = ((max 600 (1+(10000*s)/k) : Nat) : Int)
  push_cast; rfl
theorem all_iff (s d : Nat) : cAll l c z.toNat (-z).toNat s d = true ↔ ((l:Int) ≤ s ∨ ((c:Int) ≤ d ∧ 100000000 < ((d:Int)-c)*((d:Int)-z))) := by
  unfold cAll
  rw [pick_ble]
  by_cases h : l ≤ s
  · rw [if_pos h]; exact ⟨fun _ => .inl (by omega),fun _ => rfl⟩
  rw [if_neg h,both_iff,ble_iff,ble_iff]
  show _ ∧ 100000001 ≤ (d-c)*(d+(-z).toNat-z.toNat) ↔ _
  constructor
  · rintro ⟨h₁,h₂⟩
    refine .inr ⟨by omega,?_⟩
    have p : 0 < d+(-z).toNat-z.toNat := by
      rcases Nat.eq_zero_or_pos (d+(-z).toNat-z.toNat) with e | e
      · rw [e] at h₂; omega
      · exact e
    have e₁ : ((d-c : Nat) : Int) = (d:Int)-c := by omega
    have e₂ : ((d+(-z).toNat-z.toNat : Nat) : Int) = (d:Int)-z := by omega
    rw [← e₁,← e₂]; exact_mod_cast h₂
  · rintro (h' | ⟨h₁,h₂⟩)
    · exact absurd (by omega) h
    · refine ⟨by omega,?_⟩
      have p : 0 < (d:Int)-z := by
        by_contra q
        have : ((d:Int)-c)*((d:Int)-z) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by omega) (by omega)
        omega
      have e₁ : ((d-c : Nat) : Int) = (d:Int)-c := by omega
      have e₂ : ((d+(-z).toNat-z.toNat : Nat) : Int) = (d:Int)-z := by omega
      rw [← e₁,← e₂] at h₂; exact_mod_cast h₂
theorem bUp_eq {d : Nat} (h : c ≤ d) {i : Int} (hi : i = (off B (500*n) : Nat)) :
    roundTop ((d:Int)-c) 10000 (arg z c d-i) = (bUp B z.toNat (-z).toNat c n d : Nat) := by
  rw [show (d:Int)-c = ((d-c : Nat) : Int) by omega]
  refine up_eq (d:=10000) ?_
  show _ = ((50*(d*z.toNat) : Nat) : Int)-((50*(d*(-z).toNat)+25*(d*d)+off B (500*n) : Nat) : Int)
  unfold arg
  rw [hi]; push_cast
  have e : z = (z.toNat:Int)-(-z).toNat := by omega
  linear_combination (50*(d:Int))*e
theorem bDn_eq {d : Nat} (h : d < c) {i : Int} (hi : i = (off B (500*(n+1)) : Nat)) :
    roundTop ((d:Int)-c) 10000 (arg z c d-i) = -((bDn B z.toNat (-z).toNat c n d : Nat) : Int) := by
  rw [show (d:Int)-c = -((c-d : Nat) : Int) by omega]
  refine dn_eq (by omega) ?_
  show _ = ((50*(d*z.toNat) : Nat) : Int)-((50*(d*(-z).toNat)+25*(d*d)+off B (500*(n+1)) : Nat) : Int)
  unfold arg
  rw [hi]; push_cast
  have e : z = (z.toNat:Int)-(-z).toNat := by omega
  linear_combination (50*(d:Int))*e
end Cell
theorem pick_eq {α : Type} (c : Bool) (a b : α) : pick c a b = if c = true then a else b := by cases c <;> rfl
theorem cell_eq {u : Band} {w : Attempt} (hB : 0 ≤ u.base) (hk : 0 ≤ u.k) (hl : 0 ≤ u.l) (hj : 0 ≤ u.j) (hc : 600 ≤ w.c) (hL : 0 < w.allL) (hF : 0 < w.farL) (n : Nat) :
    sumCell u w n = ((cP u.base.toNat u.l.toNat u.j.toNat w.z.toNat (-w.z).toNat w.c.toNat w.allL.toNat w.farL.toNat
      (peak w.z w.c w.allL 0).toNat (-peak w.z w.c w.allL 0).toNat (peak w.z w.c w.farL 34000).toNat (-peak w.z w.c w.farL 34000).toNat n
      (rf u.k.toNat (500*(n+1))) : Nat) : Int)-(cN u.base.toNat u.l.toNat u.j.toNat w.z.toNat (-w.z).toNat w.c.toNat n (rf u.k.toNat (500*(n+1))) : Nat) := by
  obtain ⟨B,k,l,j⟩ := u
  obtain ⟨z,c,L,F⟩ := w
  simp only at *
  obtain ⟨B,rfl⟩ := Int.eq_ofNat_of_zero_le hB
  obtain ⟨k,rfl⟩ := Int.eq_ofNat_of_zero_le hk
  obtain ⟨l,rfl⟩ := Int.eq_ofNat_of_zero_le hl
  obtain ⟨j,rfl⟩ := Int.eq_ofNat_of_zero_le hj
  obtain ⟨c,rfl⟩ := Int.eq_ofNat_of_zero_le (by omega : 0 ≤ c)
  obtain ⟨L,rfl⟩ := Int.eq_ofNat_of_zero_le hL.le
  obtain ⟨F,rfl⟩ := Int.eq_ofNat_of_zero_le hF.le
  simp only [Int.toNat_natCast]
  unfold sumCell
  simp only
  have s₁ : spot (n+1) = ((500*(n+1) : Nat) : Int) := by unfold spot; push_cast; rfl
  have o₀ : offset ⟨B,k,l,j⟩ (spot n) = (off B (500*n) : Nat) := by
    show _ = (((500*n)*(2*B+500*n) : Nat) : Int)
    unfold offset spot; push_cast; rfl
  have o₁ : offset ⟨B,k,l,j⟩ (spot (n+1)) = (off B (500*(n+1)) : Nat) := by
    show _ = (((500*(n+1))*(2*B+500*(n+1)) : Nat) : Int)
    unfold offset spot; push_cast; rfl
  have r₁ : roof ⟨B,k,l,j⟩ (spot (n+1)) = (rf k (500*(n+1)) : Nat) := by
    rw [← roof_eq]; unfold roof; rw [s₁]
  rw [o₀,o₁,r₁,s₁]
  generalize rf k (500*(n+1)) = d
  unfold cP cN
  have a₁ : cAll l c z.toNat (-z).toNat (Nat.mul 500 (Nat.add n 1)) d = cAll l c z.toNat (-z).toNat (500*(n+1)) d := rfl
  rw [a₁]
  simp only [pick_eq,ble_iff,all_iff]
  have ra : ray z c L 0 (off B (500*n) : Nat) = (ray0 B L (peak z c L 0).toNat (-peak z c L 0).toNat (Nat.mul 500 n) : Nat) := ray_eq rfl
  have rb : ray z c F 34000 (off B (500*n) : Nat) = (ray0 B F (peak z c F 34000).toNat (-peak z c F 34000).toNat (Nat.mul 500 n) : Nat) := ray_eq rfl
  rw [ra,rb]
  generalize ray0 B L (peak z c L 0).toNat (-peak z c L 0).toNat (Nat.mul 500 n) = RA
  generalize ray0 B F (peak z c F 34000).toNat (-peak z c F 34000).toNat (Nat.mul 500 n) = RB
  by_cases q : ((l:Int) ≤ ((500*(n+1) : Nat) : Int) ∨ ((c:Int) ≤ d ∧ 100000000 < ((d:Int)-c)*((d:Int)-z)))
  · rw [if_pos q,if_pos q,if_pos q]; omega
  rw [if_neg q,if_neg q,if_neg q]
  have ej : ((j:Int) ≤ ((500*(n+1) : Nat) : Int)) ↔ j ≤ Nat.mul 500 (Nat.add n 1) := by
    show _ ↔ j ≤ 500*(n+1)
    omega
  have h1 : roundTop (-(c:Int)) 10000 (-((off B (500*(n+1)) : Nat) : Int)) = -((dnF c 0 (off B (Nat.mul 500 (Nat.add n 1))) : Nat) : Int) :=
    dn_eq (by omega) (by rw [Nat.cast_zero,zero_sub]; rfl)
  unfold capR
  rw [h1]
  simp only [ej]
  generalize dnF c 0 (off B (Nat.mul 500 (Nat.add n 1))) = A
  by_cases g : c ≤ d
  · rw [if_pos g,if_pos g,if_neg (show ¬((d:Int) < c) by omega),bUp_eq g rfl]
    generalize bUp B z.toNat (-z).toNat c n d = E
    by_cases y : j ≤ Nat.mul 500 (Nat.add n 1)
    · rw [if_pos y,if_pos y,mx_eq]; omega
    · rw [if_neg y,if_neg y]; omega
  · rw [if_neg g,if_neg g,if_pos (show (d:Int) < c by omega),bDn_eq (by omega) rfl]
    generalize bDn B z.toNat (-z).toNat c n d = E
    by_cases y : j ≤ Nat.mul 500 (Nat.add n 1)
    · rw [if_pos y,if_pos y,if_pos y]; omega
    · rw [if_neg y,if_neg y,if_neg y,mn_eq]; omega
theorem sum_cast {f : Nat → Int} {p q : Nat → Nat} (h : ∀ n, f n = (p n : Int)-q n) (n : Nat) :
    ((List.range n).map f).sum = ((sum p 0 n : Nat) : Int)-(sum q 0 n : Nat) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.range_succ,List.map_append,List.sum_append,ih,sum_succ,sum_succ]
    simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero,Nat.zero_add]
    rw [h]; push_cast; ring
attribute [local irreducible] BW.sum
theorem fP_eq (B k l j zp zn c L F ap an fp fn n : Nat) : fP B k l j zp zn c L F ap an fp fn n = cP B l j zp zn c L F ap an fp fn n (rf k (500*(n+1))) := by
  unfold fP; rw [force_eq]; rfl
theorem fN_eq (B k l j zp zn c n : Nat) : fN B k l j zp zn c n = cN B l j zp zn c n (rf k (500*(n+1))) := by
  unfold fN; rw [force_eq]; rfl
theorem run_le {B k l j zp zn c L F ap an fp fn : Nat} (h : run B k l j zp zn c L F ap an fp fn = true) :
    ((sum (fP B k l j zp zn c L F ap an fp fn) 0 180 : Nat) : Int)+40*(ray0 B L ap an 90000 : Nat) ≤
      (sum (fN B k l j zp zn c) 0 180 : Nat) := by
  unfold run at h
  have h' := ble_iff.mp h
  generalize sum (fP B k l j zp zn c L F ap an fp fn) 0 180 = a at h' ⊢
  generalize sum (fN B k l j zp zn c) 0 180 = b at h' ⊢
  generalize ray0 B L ap an 90000 = r at h' ⊢
  have t : a+40*r ≤ b := h'
  exact_mod_cast t
theorem accept_of {u : Band} {w : Attempt} (h : test u w = true) : accept u w = true := by
  unfold test at h
  rw [both_iff,decide_eq_true_eq] at h
  obtain ⟨⟨hB,hk,hl,hj,hc,hL,hF,h₁,h₂,h₃,h₄⟩,h⟩ := h
  simp only [force_eq] at h
  have h := run_le h
  refine decide_eq_true ⟨hc,hL,hF,h₁,h₂,h₃,h₄,?_⟩
  have t : sumTop u w 180 = _ := sum_cast (p:=fP u.base.toNat u.k.toNat u.l.toNat u.j.toNat w.z.toNat (-w.z).toNat w.c.toNat w.allL.toNat w.farL.toNat
      (peak w.z w.c w.allL 0).toNat (-peak w.z w.c w.allL 0).toNat (peak w.z w.c w.farL 34000).toNat (-peak w.z w.c w.farL 34000).toNat)
    (q:=fN u.base.toNat u.k.toNat u.l.toNat u.j.toNat w.z.toNat (-w.z).toNat w.c.toNat) (fun n => by rw [fP_eq,fN_eq]; exact cell_eq hB hk hl hj hc hL hF n) 180
  rw [t]
  have e : ray w.z w.c w.allL 0 (offset u 90000) = (ray0 u.base.toNat w.allL.toNat (peak w.z w.c w.allL 0).toNat (-peak w.z w.c w.allL 0).toNat 90000 : Nat) := by
    have t := ray_eq (B:=u.base.toNat) (L:=w.allL.toNat) (p:=peak w.z w.c w.allL 0) (s:=90000) (i:=offset u 90000)
      (by rw [off_cast,Int.toNat_of_nonneg hB]; rfl)
    rw [Int.toNat_of_nonneg hL.le] at t
    exact t
  rw [e]
  linarith
theorem all_of {u : Band} {A : List Attempt} (h : tests u A = true) : A.all (accept u) = true := by
  induction A with
  | nil => rfl
  | cons w A ih =>
    replace h : both (test u w) (tests u A) = true := h
    rw [both_iff] at h
    rw [List.all_cons,accept_of h.1,ih h.2]; rfl
end BW.Sky
end
