/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14CP98Proof012Part02

@[expose] public section

/- V14FitPathAffineBlend -/
section

namespace Wits.Gaussian.V14.FitPath.Affine.Mix
open Local Local.Numbers Local.Route Local.Table Local.Chain Local.Location Local.Marked Pool
set_option maxHeartbeats 1100000
set_option Elab.async false
variable {v b : Bool} {z : Shape} {f p c u w : ℕ}

def Bracket (z : Shape) (f : ℕ) := z.a ≤ f ∧ f ≤ z.d ∧ z.d-z.a ≤ 6000000

theorem Bracket.sizes (h : Bracket z f) :
    0 < cd z f ∧ cd z f ≤ 6000000 ∧ ca z f ≤ 6000000 ∧ cb z f ≤ 6000000 := by
  unfold Bracket at h
  unfold cd ca cb
  split <;> omega

theorem balance (h : Bracket z f) : ca z f*z.a + cb z f*z.d = cd z f*f := by
  unfold Bracket at h
  by_cases hd : z.a = z.d
  · rw [cd,show f=z.a by omega,←hd,add_mul]
  have a : ca z f + f = z.d := by rw [ca,if_neg hd];omega
  have d : cb z f + z.a = f := by rw [cb];omega
  calc
    _ = ca z f*z.a + cb z f*(ca z f+f) := by rw [a]
    _ = ca z f*(cb z f+z.a) + cb z f*f := by ring
    _ = cd z f*f := by rw [d,cd,add_mul]

theorem balance_floor (h : Bracket z f) (m : ℕ) :
    ca z f*pay m z.a + cb z f*pay m z.d ≤ cd z f*(pay m f + rounded z) := by
  by_cases hd : z.a = z.d
  · have ha : z.a = f := by unfold Bracket at h;omega
    rw [hd,cd,show z.d = f by omega,←add_mul]
    exact Nat.mul_le_mul_left _ (Nat.le_add_right _ _)
  have ha (p : ℕ) : pay m p * 10^8 ≤ m*p := Nat.div_mul_le_self _ _
  have hf : m*f ≤ (pay m f + rounded z)*10^8 := by rw [rounded,if_neg hd,pay];omega
  apply Nat.le_of_mul_le_mul_right _ (by decide : 0 < 10^8)
  calc
    _ = ca z f*(pay m z.a*10^8) + cb z f*(pay m z.d*10^8) := by ring
    _ ≤ ca z f*(m*z.a) + cb z f*(m*z.d) :=
      Nat.add_le_add (Nat.mul_le_mul_left _ (ha _)) (Nat.mul_le_mul_left _ (ha _))
    _ = m*(ca z f*z.a + cb z f*z.d) := by ring
    _ = cd z f*(m*f) := by rw [balance h];ring
    _ ≤ cd z f*((pay m f + rounded z)*10^8) := Nat.mul_le_mul_left _ hf
    _ = _ := by ring

def Prepared (v b : Bool) (c p : ℕ) :=
  Lane.limit p 280000000000 = true ∧ ∀ (y : Fin 1201) (l r : Fin 51),
    (read p y.val:ℤ) ≤ 2*(bias:ℤ) + read (funds b) (y.val-l.val-39) + take v y l r +
      pay (massKey (greenAt y l r)) c

theorem prepare (h : Valid v b c u w p) (hc : c < 16777216) :
    Prepared v b c p := ⟨h.2.2.1,green_page h hc⟩

def Accurate (z : Shape) (b : Bool) :=
  Prepared false b z.a z.leftP ∧ Prepared true b z.a z.leftQ ∧
  Prepared false b z.d z.rightP ∧ Prepared true b z.d z.rightQ

theorem Accurate.left (h : Accurate z b) (v : Bool) :
    Prepared v b z.a (if v then z.leftQ else z.leftP) := by
  cases v
  · exact h.1
  exact h.2.1

theorem Accurate.right (h : Accurate z b) (v : Bool) :
    Prepared v b z.d (if v then z.rightQ else z.rightP) := by
  cases v
  · exact h.2.2.1
  exact h.2.2.2

def blendAt (z : Shape) (v : Bool) (f y : ℕ) :=
  ca z f * read (if v then z.leftQ else z.leftP) y +
  cb z f * read (if v then z.rightQ else z.rightP) y

theorem blend_bound (h : Bracket z f) (h₀ : Accurate z b) (v : Bool) (y : Fin 1201) (l r : Fin 51) :
    (blendAt z v f y.val : ℤ) ≤ cd z f *
      (2*(bias:ℤ) + read (funds b) (y.val-l.val-39) + take v y l r +
        pay (massKey (greenAt y l r)) f + rounded z) := by
  have ha := Int.mul_le_mul_of_nonneg_left ((h₀.left v).2 y l r) (Int.natCast_nonneg (ca z f))
  have hb := Int.mul_le_mul_of_nonneg_left ((h₀.right v).2 y l r) (Int.natCast_nonneg (cb z f))
  have hh := Int.ofNat_le.mpr (balance_floor h (massKey (greenAt y l r)))
  simp only [blendAt,cd,Int.ofNat_eq_coe,Nat.cast_add,Nat.cast_mul] at hh ⊢
  linarith only [ha,hb,hh]

end Wits.Gaussian.V14.FitPath.Affine.Mix
end

/- V14FitPathAffinePair -/
section

namespace Wits.Gaussian.V14.FitPath.Affine.Mix
open Pool
set_option maxHeartbeats 1400000
set_option Elab.async false
variable {x s t skip c f : ℕ} {v q b : Bool} {z : Shape}

theorem live (b : Bool) (hx : x < 1203) :
    Entry x (funds b) 45000000000 (read (funds b) x) :=
  Entry.limit (reserves b) (by decide) hx

theorem receded (b : Bool) (hs : 102 ≤ s) (hx : x+s ≤ 1200) :
    Entry x (look (funds b) (s-90)) 45000000000 (read (funds b) (x+s-90)) := by
  rw [show x+s-90 = s-90+x by omega]
  exact (live b (by omega)).look (by omega)

def headAt (q : Bool) (x t : ℕ) := if q then ownAt x t else coarseRaw x t
def tailAt (q v : Bool) (x y t : ℕ) :=
  if q then bias + coarseRaw (1200-x) t
  else 3*bias + (if v then toll x y else 0)

theorem note (q : Bool) (ht : t < 19) (hd : deckTest t = true) (hx : x < 1201) :
    Entry x (if q then cacheOwn t else coarsePage t) 68719476735 (headAt q x t) := by
  cases q
  · exact cache_direct ht (by omega)
  exact cache_own hd hx

theorem back (v q : Bool) (hd : deckTest t = true) (hs : s < 200) (hx : x < 1201) :
    Entry x (if q then bias*Lane.ones+cacheRev t else 3*bias*Lane.ones+
      (if v then tollWord s else 0)) 121000000000 (tailAt q v x (x+s) t) := by
  have hi : x < 1203 := by omega
  cases q
  · exact (((Law.const (3*bias) (by decide)).entry hi).plus
      (mark_cost v hs hi) hi (by decide)).raised (by decide)
  exact (((Law.const bias (by decide)).entry hi).plus (cache_rev hd hx) hi (by decide)).raised (by decide)

theorem admit_receipt (q : Bool) (ht : t < 19) (hd : deckTest t = true)
    (hs : 102 ≤ s) (hx : x+s ≤ 1200)
    (hp : Lane.limit skip 360000000000 = true) (hz : read skip x = 0) :
    Entry x (receipt s t skip q) 834000000000
      (headAt q x t + read (funds false) (x+s-90)) := by
  have hi : x < 1203 := by omega
  have ha := ((Law.const 360000000000 (by decide)).pad (1201-s)).entry hi
  rw [if_neg (by omega)] at ha
  have hb := (Entry.limit hp (by decide) hi).plus ha hi (by decide)
  rw [hz,Nat.add_zero] at hb
  have hc := ((note q ht hd (by omega)).plus (receded false hs hx) hi (by decide)).plus hb hi (by decide)
  rw [Nat.add_zero] at hc
  exact hc.raised (by decide)

def needed (z : Shape) (b : Bool) (x s t c : ℕ) :=
  read (funds false) x + read (lossWord b s t) x + read (funds b) (x+s-90)
    + (charge c b + rounded z)

theorem admit_due (z : Shape) (b v q : Bool) (c : ℕ) (hd : deckTest t = true)
    (hs : 102 ≤ s) (hu : s < 200) (hx : x+s ≤ 1200) :
    Entry x (due z b v q s t c) 352000000000
      (needed z b x s t c + tailAt q v x (x+s) t) := by
  have hi : x < 1203 := by omega
  have ha : Entry x (lossWord b s t) 140000000000 (read (lossWord b s t) x) :=
    ⟨fun i hh => ⟨rfl,loss_bound b s t hh⟩,rfl⟩
  have hc : charge c b + rounded z ≤ 2 := by unfold charge rounded;split_ifs <;> decide
  have hb := (((live false hi).plus ha hi (by decide)).plus (receded b hs hx) hi
    (by decide)).plus (Entry.scalar hc (by decide) hi) hi (by decide)
  exact (hb.plus (back v q hd hu (by omega)) hi (by decide)).raised (by decide)

theorem admit_blend (v : Bool) (h : Bracket z f) (ha : Accurate z b) (hx : x+s ≤ 1200) :
    Entry x (blend z v f s) 3360000000000000000 (blendAt z v f (x+s)) := by
  have hi : x < 1203 := by omega
  have hj : s+x < 1203 := by omega
  have l := ((Entry.limit (ha.left v).1 (by decide) hj).look hj).times hi h.sizes.2.2.1 (by decide)
  have r := ((Entry.limit (ha.right v).1 (by decide) hj).look hj).times hi h.sizes.2.2.2 (by decide)
  rw [Nat.add_comm x s]
  exact l.plus r hi (by decide)

end Wits.Gaussian.V14.FitPath.Affine.Mix
end

/- V14FitPathAffineReleased -/
section

namespace Wits.Gaussian.V14.FitPath.Affine.Mix
open Local Local.Numbers Local.Route Local.Table Local.Chain Local.Location Local.Marked Pool
set_option maxHeartbeats 1600000
set_option Elab.async false
variable {x s t skip c f : ℕ} {v q b : Bool} {z : Shape}

theorem row_verified (h : rowTest z b v q s t c skip = true)
    (h₀ : Bracket z (effective c b)) (h₁ : Accurate z b)
    (ht : t < 19) (hd : deckTest t = true) (hs : 102 ≤ s) (hu : s < 200)
    (hx : x+s ≤ 1200) (hp : Lane.limit skip 360000000000 = true) (hz : read skip x = 0) :
    cd z (effective c b)*(needed z b x s t c + tailAt q v x (x+s) t) ≤
      blendAt z v (effective c b) (x+s) +
      cd z (effective c b)*(headAt q x t + read (funds false) (x+s-90)) := by
  have hi : x < 1203 := by omega
  have a := admit_blend v h₀ h₁ hx
  have l := (admit_receipt q ht hd hs hx hp hz).times hi h₀.sizes.2.1 (by decide)
  have r := (admit_due z b v q c hd hs hu hx).times hi h₀.sizes.2.1 (by decide)
  have g := a.plus l hi (by decide)
  have hh := Lane.ordered (g.1.top (by decide)) (r.1.top (by decide)) h hi
  rw [g.2,r.2] at hh
  exact hh

theorem red_choice (v : Bool) (x y t : ℕ) :
    ∃ q : Bool, (v=false → q=false) ∧
      redPart v x y t = (headAt q x t : ℤ) + 2*(bias:ℤ) - tailAt q v x y t := by
  cases v
  · refine ⟨false,fun _ => rfl,?_⟩
    simp only [redPart,headAt,tailAt,Bool.false_eq_true,if_false,redBill,Int.ofNat_eq_coe]
    omega
  rcases le_total ((ownAt x t : ℤ) - redBill (1200-x) t) (redBill x t - toll x y) with h|h
  · refine ⟨true,by simp,?_⟩
    simp only [redPart,headAt,tailAt,if_true,min_eq_left h]
    rw [redBill,Int.ofNat_eq_coe]
    omega
  refine ⟨false,fun _ => rfl,?_⟩
  simp only [redPart,headAt,tailAt,Bool.false_eq_true,if_false,if_true,min_eq_right h]
  rw [redBill,Int.ofNat_eq_coe]
  omega

theorem from_suite {i j : Fin 1201} {k : Fin 19}
    (h : suite z b (j.val-i.val) k.val c skip = true) (h₁ : Accurate z b)
    (hd : deckTest k.val = true) (hs : 102 ≤ j.val-i.val) (hu : j.val-i.val < 200)
    (hz : read skip i.val = 0) (l r : Fin 51) :
    tile i j k l r c (min (j.val-i.val-l.val-39) 73) b := by
  simp only [suite,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨hp,h₀⟩,hP⟩,hQ⟩,hR⟩ := h
  change Bracket z (effective c b) at h₀
  apply weaken (n:=73) (Or.inr le_rfl)
  apply settled_tile hs
  intro v
  obtain ⟨q,hq,he⟩ := red_choice v i.val j.val k.val
  have ht : rowTest z b v q (j.val-i.val) k.val c skip = true := by
    cases v
    · rw [hq rfl];exact hP
    cases q
    · exact hQ
    exact hR
  have hv := row_verified ht h₀ h₁ k.isLt hd hs hu (by omega) hp hz
  rw [needed,show i.val+(j.val-i.val)=j.val by omega] at hv
  have ha := Int.ofNat_le.mpr hv
  have hb := blend_bound h₀ h₁ v j l r
  have hc : (0:ℤ) < cd z (effective c b) := by exact_mod_cast h₀.sizes.1
  have hh := Int.mul_le_mul_of_nonneg_left
    (Int.ofNat_le.mpr (loss_le b k (show i.val ≤ j.val by omega) (by omega))) hc.le
  simp only [Int.ofNat_eq_coe,Nat.cast_add,Nat.cast_mul] at ha hh
  rw [settled,he]
  apply le_of_mul_le_mul_left _ hc
  linarith only [ha,hb,hh]

end Wits.Gaussian.V14.FitPath.Affine.Mix
end

/- V14FitPathAffineWindows -/
section

namespace Wits.Gaussian.V14.FitPath.Affine.Mix
open Local Local.Numbers Local.Route Local.Table Local.Chain Local.Location Local.Marked Pool
set_option maxHeartbeats 2000000
set_option maxRecDepth 2000
set_option Elab.async false
variable {x s t n k i : ℕ}

theorem minimum_legal : ∀ z : Fin 98, ∀ j : Fin 19,
    let d := z.val+102
    Cutoff.cutoff d ≤ 1000000*(33+j.val) → firstLegal d ≤ j.val := by decide +kernel

theorem maskEq (x : ℕ) (xs : List ℕ) (h : x ∉ xs) : read (maskOut xs) x = 0 := by
  induction xs with
  | nil => simp [maskOut,Pool.read]
  | cons i xs ih =>
    simp only [List.mem_cons,not_or] at h
    have clear : read (360000000000 <<< (64*i)) x = 0 := by
      rcases lt_or_gt_of_ne h.1 with hx|hx
      · exact Lane.blank _ hx
      obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le hx.le
      rw [Lane.lift,digits,Nat.div_eq_of_lt (show 360000000000 < Pool.base^d from by
        apply lt_of_lt_of_le (show 360000000000 < Pool.base^1 by decide)
        exact Nat.pow_le_pow_right (by decide) (by omega)),Nat.zero_mod]
    have read_or (a b : ℕ) : read (a ||| b) x = (read a x ||| read b x) := by
      rw [Pool.read,Pool.read,Pool.read,Pool.base,Nat.shiftRight_or_distrib,Nat.or_mod_two_pow]
    rw [maskOut,read_or,clear,ih h.2]
    rfl

theorem batch_at (h : batch s n = true) (hi : i < n) : perRow (s+i/19) (i%19) = true := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [batch,Bool.and_eq_true] at h
    by_cases he : i=n
    · rw [he];exact h.1
    exact ih h.2 (by omega)

def Section (l u : ℕ) := ∀ s, l ≤ s → s < u → ∀ t : Fin 19, perRow s t.val = true

theorem cover (h : batch s n = true) {u : ℕ} (hu : 19*(u-s) ≤ n) : Section s u := by
  intro d h₀ h₁ j
  have hh := batch_at h (show 19*(d-s)+j.val < n by omega)
  rw [show s+(19*(d-s)+j.val)/19=d by omega,show (19*(d-s)+j.val)%19=j.val by omega] at hh
  exact hh

theorem join {l m u : ℕ} (h : Section l m) (d : Section m u) : Section l u := by
  intro s hl hu
  rcases lt_or_ge s m with hh|hh
  · exact h s hl hh
  exact d s hh hu

def Ready := ∀ (b : Bool) (f : ℕ), Accurate (choosePages b f) b

theorem resolve (hw : Warm) (hd : ∀ t : Fin 19, deckTest t.val = true) (hr : Ready)
    (hall : Section 102 200) : RateChecks := by
  intro x y t hs l r b hb
  have hl := minimum_legal ⟨y.val-x.val-102,by unfold Legal at hs;omega⟩ t
  dsimp only at hl
  rw [show y.val-x.val-102+102=y.val-x.val by unfold Legal at hs;omega] at hl
  have hp := hall _ hs.1 hs.2.1 t
  rw [perRow,if_neg (not_lt_of_ge (hl hs.2.2)),Bool.and_eq_true] at hp
  have hc : subTest (y.val-x.val) t.val b = true := by
    cases b
    · exact hp.1
    exact hp.2
  unfold uses at hb
  simp only [subTest,if_neg (show ¬(b=true ∧ 1450000 ≤ Anchor.fee (y.val-x.val) t.val)
    from fun h => (Nat.not_le.mpr (hb h.1)) h.2),Bool.and_eq_true,List.all_eq_true] at hc
  by_cases h : x.val ∈ exclude (y.val-x.val) t.val b
  · exact inspect_done hw hs.1 (hc.2 _ h) l r
  exact from_suite hc.1 (hr b _) (hd t) hs.1 hs.2.1 (maskEq _ _ h) l r

end Wits.Gaussian.V14.FitPath.Affine.Mix
end

/- V14FitPathAffineReady -/
section

namespace Wits.Gaussian.V14.FitPath.Affine.Mix
set_option maxHeartbeats 3000000
set_option maxRecDepth 2300
set_option Elab.async false

theorem ready_done : Ready := by
  have h00X1450000 := prepare (regular warm_done asset00X1450000Passed) (by decide)
  have h10X1450000 := prepare (regular warm_done asset10X1450000Passed) (by decide)
  have h00X3000000 := prepare (regular warm_done asset00X3000000Passed) (by decide)
  have h10X3000000 := prepare (regular warm_done asset10X3000000Passed) (by decide)
  have h00X6000000 := prepare (regular warm_done asset00X6000000Passed) (by decide)
  have h10X6000000 := prepare (regular warm_done asset10X6000000Passed) (by decide)
  have h00X12000000 := prepare (regular warm_done asset00X12000000Passed) (by decide)
  have h10X12000000 := prepare (regular warm_done asset10X12000000Passed) (by decide)
  have h01X0 := prepare (regular warm_done asset01X0Passed) (by decide)
  have h11X0 := prepare (regular warm_done asset11X0Passed) (by decide)
  have h01X10000 := prepare (regular warm_done asset01X10000Passed) (by decide)
  have h11X10000 := prepare (regular warm_done asset11X10000Passed) (by decide)
  have h01X100000 := prepare (regular warm_done asset01X100000Passed) (by decide)
  have h11X100000 := prepare (regular warm_done asset11X100000Passed) (by decide)
  have h01X500000 := prepare (regular warm_done asset01X500000Passed) (by decide)
  have h11X500000 := prepare (regular warm_done asset11X500000Passed) (by decide)
  have h01X1450000 := prepare (regular warm_done asset01X1450000Passed) (by decide)
  have h11X1450000 := prepare (regular warm_done asset11X1450000Passed) (by decide)
  intro b f
  cases b <;> simp only [choosePages,if_true,Bool.false_eq_true,if_false]
  · split_ifs
    · exact ⟨h00X1450000,h10X1450000,h00X1450000,h10X1450000⟩
    · exact ⟨h00X1450000,h10X1450000,h00X3000000,h10X3000000⟩
    · exact ⟨h00X3000000,h10X3000000,h00X6000000,h10X6000000⟩
    · exact ⟨h00X6000000,h10X6000000,h00X12000000,h10X12000000⟩
  · split_ifs
    · exact ⟨h01X0,h11X0,h01X0,h11X0⟩
    · exact ⟨h01X0,h11X0,h01X10000,h11X10000⟩
    · exact ⟨h01X10000,h11X10000,h01X100000,h11X100000⟩
    · exact ⟨h01X100000,h11X100000,h01X500000,h11X500000⟩
    · exact ⟨h01X500000,h11X500000,h01X1450000,h11X1450000⟩

end Wits.Gaussian.V14.FitPath.Affine.Mix
end

/- V14FitPathAffineChecks -/
section

namespace Wits.Gaussian.V14.FitPath.Affine.Mix
set_option maxHeartbeats 3000000
set_option maxRecDepth 2300
set_option Elab.async false

theorem sections_done : Section 102 200 :=
  (join (join (join (join (join (join (cover (u:=103) checkedBatch102 (by decide))
     (join (cover (u:=104) checkedBatch103 (by decide))
     (cover (u:=105) checkedBatch104 (by decide))))
     (join (cover (u:=106) checkedBatch105 (by decide))
     (join (cover (u:=107) checkedBatch106 (by decide))
     (cover (u:=108) checkedBatch107 (by decide)))))
     (join (join (cover (u:=109) checkedBatch108 (by decide))
     (join (cover (u:=110) checkedBatch109 (by decide))
     (cover (u:=111) checkedBatch110 (by decide))))
     (join (cover (u:=112) checkedBatch111 (by decide))
     (join (cover (u:=113) checkedBatch112 (by decide))
     (cover (u:=114) checkedBatch113 (by decide))))))
     (join (join (join (cover (u:=115) checkedBatch114 (by decide))
     (join (cover (u:=116) checkedBatch115 (by decide))
     (cover (u:=117) checkedBatch116 (by decide))))
     (join (cover (u:=118) checkedBatch117 (by decide))
     (join (cover (u:=119) checkedBatch118 (by decide))
     (cover (u:=120) checkedBatch119 (by decide)))))
     (join (join (cover (u:=121) checkedBatch120 (by decide))
     (join (cover (u:=122) checkedBatch121 (by decide))
     (cover (u:=123) checkedBatch122 (by decide))))
     (join (cover (u:=124) checkedBatch123 (by decide))
     (join (cover (u:=125) checkedBatch124 (by decide))
     (cover (u:=126) checkedBatch125 (by decide)))))))
     (join (join (join (join (cover (u:=127) checkedBatch126 (by decide))
     (join (cover (u:=128) checkedBatch127 (by decide))
     (cover (u:=129) checkedBatch128 (by decide))))
     (join (cover (u:=130) checkedBatch129 (by decide))
     (join (cover (u:=131) checkedBatch130 (by decide))
     (cover (u:=132) checkedBatch131 (by decide)))))
     (join (join (cover (u:=133) checkedBatch132 (by decide))
     (join (cover (u:=134) checkedBatch133 (by decide))
     (cover (u:=135) checkedBatch134 (by decide))))
     (join (cover (u:=136) checkedBatch135 (by decide))
     (join (cover (u:=137) checkedBatch136 (by decide))
     (cover (u:=138) checkedBatch137 (by decide))))))
     (join (join (join (cover (u:=139) checkedBatch138 (by decide))
     (join (cover (u:=140) checkedBatch139 (by decide))
     (cover (u:=141) checkedBatch140 (by decide))))
     (join (cover (u:=142) checkedBatch141 (by decide))
     (join (cover (u:=143) checkedBatch142 (by decide))
     (cover (u:=144) checkedBatch143 (by decide)))))
     (join (join (cover (u:=145) checkedBatch144 (by decide))
     (join (cover (u:=146) checkedBatch145 (by decide))
     (cover (u:=147) checkedBatch146 (by decide))))
     (join (join (cover (u:=148) checkedBatch147 (by decide))
     (cover (u:=149) checkedBatch148 (by decide)))
     (join (cover (u:=150) checkedBatch149 (by decide))
     (cover (u:=151) checkedBatch150 (by decide))))))))
     (join (join (join (join (join (cover (u:=152) checkedBatch151 (by decide))
     (join (cover (u:=153) checkedBatch152 (by decide))
     (cover (u:=154) checkedBatch153 (by decide))))
     (join (cover (u:=155) checkedBatch154 (by decide))
     (join (cover (u:=156) checkedBatch155 (by decide))
     (cover (u:=157) checkedBatch156 (by decide)))))
     (join (join (cover (u:=158) checkedBatch157 (by decide))
     (join (cover (u:=159) checkedBatch158 (by decide))
     (cover (u:=160) checkedBatch159 (by decide))))
     (join (cover (u:=161) checkedBatch160 (by decide))
     (join (cover (u:=162) checkedBatch161 (by decide))
     (cover (u:=163) checkedBatch162 (by decide))))))
     (join (join (join (cover (u:=164) checkedBatch163 (by decide))
     (join (cover (u:=165) checkedBatch164 (by decide))
     (cover (u:=166) checkedBatch165 (by decide))))
     (join (cover (u:=167) checkedBatch166 (by decide))
     (join (cover (u:=168) checkedBatch167 (by decide))
     (cover (u:=169) checkedBatch168 (by decide)))))
     (join (join (cover (u:=170) checkedBatch169 (by decide))
     (join (cover (u:=171) checkedBatch170 (by decide))
     (cover (u:=172) checkedBatch171 (by decide))))
     (join (cover (u:=173) checkedBatch172 (by decide))
     (join (cover (u:=174) checkedBatch173 (by decide))
     (cover (u:=175) checkedBatch174 (by decide)))))))
     (join (join (join (join (cover (u:=176) checkedBatch175 (by decide))
     (join (cover (u:=177) checkedBatch176 (by decide))
     (cover (u:=178) checkedBatch177 (by decide))))
     (join (cover (u:=179) checkedBatch178 (by decide))
     (join (cover (u:=180) checkedBatch179 (by decide))
     (cover (u:=181) checkedBatch180 (by decide)))))
     (join (join (cover (u:=182) checkedBatch181 (by decide))
     (join (cover (u:=183) checkedBatch182 (by decide))
     (cover (u:=184) checkedBatch183 (by decide))))
     (join (cover (u:=185) checkedBatch184 (by decide))
     (join (cover (u:=186) checkedBatch185 (by decide))
     (cover (u:=187) checkedBatch186 (by decide))))))
     (join (join (join (cover (u:=188) checkedBatch187 (by decide))
     (join (cover (u:=189) checkedBatch188 (by decide))
     (cover (u:=190) checkedBatch189 (by decide))))
     (join (cover (u:=191) checkedBatch190 (by decide))
     (join (cover (u:=192) checkedBatch191 (by decide))
     (cover (u:=193) checkedBatch192 (by decide)))))
     (join (join (cover (u:=194) checkedBatch193 (by decide))
     (join (cover (u:=195) checkedBatch194 (by decide))
     (cover (u:=196) checkedBatch195 (by decide))))
     (join (join (cover (u:=197) checkedBatch196 (by decide))
     (cover (u:=198) checkedBatch197 (by decide)))
     (join (cover (u:=199) checkedBatch198 (by decide))
     (cover (u:=200) checkedBatch199 (by decide)))))))))

theorem rate_checks : RateChecks := resolve warm_done deck_done ready_done sections_done

end Wits.Gaussian.V14.FitPath.Affine.Mix
end
