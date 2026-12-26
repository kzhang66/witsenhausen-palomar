/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14CP98Proof012Part01_T

@[expose] public section

/- V14FitPathAffineAttach -/
section

namespace Wits.Gaussian.V14.FitPath.Affine.Mix
open Local Local.Numbers Local.Route Local.Table Local.Chain Local.Location Local.Marked Pool
set_option maxHeartbeats 260000
set_option Elab.async false
variable {v b f : Bool} {c u s k n z : ℕ} {y : Fin 1201} {l r : Fin 51}

def Pass (v b f : Bool) (c page : ℕ) :=
  Lane.limit page 140000000000 = true ∧ trial v b f c page 0 51 = true

theorem select (h : trial v b f c s n z = true) (hn : n ≤ k) (hz : k < n+z) :
    control v b f c s k = true := by
  induction z with
  | zero => exact (Nat.not_lt_of_ge hn hz).elim
  | succ z ih =>
    rw [trial,Bool.and_eq_true] at h
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hz) with hk|hk
    · rw [hk]
      exact h.1
    exact ih h.2 hk

end Wits.Gaussian.V14.FitPath.Affine.Mix
end

/- V14FitPathAffineGifts -/
section
namespace Wits.Gaussian.V14.FitPath.Affine.Mix
open Local Local.Numbers Local.Route Local.Table Local.Chain Local.Location Local.Marked Pool
set_option maxHeartbeats 260000
set_option Elab.async false
variable {v b f : Bool} {c u s k n z : ℕ} {y : Fin 1201} {l r : Fin 51}

def inside (v f : Bool) (y k z : ℕ) :=
  if f != v then leftRaw (zone (turn v y) z) k else rightRaw (turn v y) k

theorem give (v f : Bool) (y : Fin 1201) (k z : ℕ) :
    read (credit v f k) (index v y.val z) =
    (if v then inside v f y.val k z else 2*bias) := by
  have hy : y.val ≤ 1200 := Nat.le_of_lt_succ y.isLt
  cases v <;> simp only [credit,Bool.false_eq_true,if_false,if_true]
  · exact Lane.same (show 2*bias < Pool.base by decide) (source_index false hy z).1
  unfold inside
  exact side_value true f hy k z

theorem draw (v f : Bool) (y : Fin 1201) (k z : ℕ) :
    read (minus v f k) (index v y.val z) =
    (if v then 0 else inside v f y.val k z) := by
  cases v <;> simp only [minus,Bool.false_eq_true,if_false,if_true]
  · unfold inside
    exact side_value false f (Nat.le_of_lt_succ y.isLt) k z
  simp [Pool.read]

end Wits.Gaussian.V14.FitPath.Affine.Mix
end

/- V14FitPathAffineSide -/
section
namespace Wits.Gaussian.V14.FitPath.Affine.Mix
open Local Local.Numbers Local.Route Local.Table Local.Chain Local.Location Local.Marked Pool
set_option maxHeartbeats 260000
set_option Elab.async false
variable {v b f : Bool} {c u s k n z : ℕ} {y : Fin 1201} {l r : Fin 51}

theorem side (hp : Pass v b f c s) (y : Fin 1201) (k : Fin 51) (z : ℕ) (hz : f=v → k.val=z) :
    read s (index v y.val z) + (if v then 0 else inside v f y.val k.val z) ≤
    read (gain c f k.val) y.val +
      (if f then read (funds b) (y.val-k.val-39) else 0) +
      read (actual v f k.val) y.val + (if v then inside v f y.val k.val z else 2*bias) := by
  have hy : y.val ≤ 1200 := Nat.le_of_lt_succ y.isLt
  have hy' : y.val < 1203 := Nat.lt_trans y.isLt (by decide)
  have hi := (source_index v hy z).1
  have h := checked k.isLt hp.1 (select hp.2 (Nat.zero_le _) k.isLt) hi
  rw [plus_eq _ _ _ _ k.isLt hi,extra_zero _ _ _ hy _ hz,Nat.add_zero,
    doubled _ _ hi,(source_index v hy z).2,cash_eq _ _ _ _ k.isLt hy',
    supply_eq _ _ _ hy'] at h
  rw [draw v f y,give v f y] at h
  exact h

end Wits.Gaussian.V14.FitPath.Affine.Mix
end

/- V14FitPathAffineClaim -/
section

namespace Wits.Gaussian.V14.FitPath.Affine.Mix
open Local Local.Numbers Local.Route Local.Table Local.Chain Local.Location Local.Marked Pool
set_option maxHeartbeats 260000
set_option Elab.async false
variable {v b f : Bool} {c u s k n z : ℕ} {y : Fin 1201} {l r : Fin 51}

theorem divcmp {a b : ℕ} (h : a*10^8 ≤ b*2^31) : a/2^31 ≤ b/10^8 := by
  apply (Nat.le_div_iff_mul_le (show 0 < 10^8 by decide)).mpr
  apply Nat.le_of_mul_le_mul_right _ (by decide : 0 < 2^31)
  linarith only [Nat.mul_le_mul_right (10^8) (Nat.div_mul_le_self a (2^31)),h]

theorem combine {a b m : ℕ} (c : ℕ) (ha : a+b ≤ m) :
    c*2^31/10^8*a/2^31 + c*2^31/10^8*b/2^31 ≤ m*c/10^8 := by
  apply (Nat.add_div_le_add_div _ _ _).trans
  rw [←Nat.mul_add]
  apply (Nat.div_le_div_right (Nat.mul_le_mul_left _ ha)).trans
  apply divcmp
  linarith only [Nat.mul_le_mul_right m (Nat.div_mul_le_self (c*2^31) (10^8))]

theorem pay_join (l r : Fin 51) (hc : c < 16777216) (i : Fin 1201) :
    read (gain c true l.val) i.val + read (gain c false r.val) i.val ≤
      pay (massKey (greenAt i l r)) c := by
  have hi : i.val < 1203 := Nat.lt_trans i.isLt (by decide)
  have ha := Gallop.static_mass i l r
  rw [gain_eq true l.isLt hc hi,gain_eq false r.isLt hc hi,pay]
  exact combine c ha

def take (v : Bool) (y : Fin 1201) (l r : Fin 51) :=
  if v then potential (mirror (greenAt y l r))
  else (vertexPay (greenAt y l r):ℤ)-potential (greenAt y l r)

end Wits.Gaussian.V14.FitPath.Affine.Mix
end

/- V14FitPathAffineGreen -/
section

namespace Wits.Gaussian.V14.FitPath.Affine.Mix
open Local Local.Numbers Local.Route Local.Table Local.Chain Local.Location Local.Marked Pool
set_option maxHeartbeats 1300000
set_option Elab.async false
variable {v b : Bool} {c u w s : ℕ}

def branch (v : Bool) (l r : Fin 51) := if v then l.val else r.val

theorem ledger_L {U W G H X Y K D A B F P : ℕ}
    (h1 : U + A ≤ G + F + X + 2*D) (h2 : W + B ≤ H + 0 + Y + 2*D)
    (h3 : G + H ≤ P) (hk : K = X+Y) :
    (U:ℤ) + W ≤ 2*(D:ℤ) + F + ((K:ℤ) - ((Int.ofNat A - D) + (Int.ofNat B - D))) + P := by
  have coe (x : ℕ) : Int.ofNat x = (x:ℤ) := rfl
  simp only [coe]
  omega

theorem ledger_R {U W G H D A B F P : ℕ}
    (h1 : U + 0 ≤ G + F + 0 + B) (h2 : W + 0 ≤ H + 0 + 0 + A)
    (h3 : G + H ≤ P) :
    (U:ℤ) + W ≤ 2*(D:ℤ) + F + ((Int.ofNat A - D) + (Int.ofNat B - D)) + P := by
  have coe (x : ℕ) : Int.ofNat x = (x:ℤ) := rfl
  simp only [coe]
  omega

theorem out0 (y : Fin 1201) (l r : Fin 51) : take false y l r =
    (vertexPay (greenAt y l r):ℤ) - greenBill y.val l.val r.val := by
  simp only [take,Bool.false_eq_true,if_false,affine_green]

theorem out1 (y : Fin 1201) (l r : Fin 51) : take true y l r =
    greenBill (1200-y.val) r.val l.val := by
  have hi : mirror (greenAt y l r) = greenAt ⟨1200-y.val,by omega⟩ r l := rfl
  simp only [take,if_true,hi,affine_green]

theorem step_left (hl : Pass false b true c u) (hr : Pass false b false c w)
    (hc : c < 16777216) (y : Fin 1201) (l r : Fin 51) :
    (read u (index false y.val r.val):ℤ) + read w (index false y.val r.val) ≤
      2*(bias:ℤ) + read (funds b) (y.val-l.val-39) +
      take false y l r + pay (massKey (greenAt y l r)) c := by
  have h1 := side hl y l r.val (by simp)
  have h2 := side hr y r r.val (fun _ => rfl)
  simp only [actual,inside,turn,Bool.false_eq_true,if_true,if_false,
    show (true != false) = true from rfl,show (false != false) = false from rfl] at h1 h2
  rw [Lane.reverse _ (by omega)] at h1
  have he := Ends.price_eq y l r
  have bus (a n : ℕ) : Ends.bus a n = read a n := rfl
  rw [bus,bus] at he
  rw [out0,greenBill,lhs,rhs]
  exact ledger_L h1 h2 (pay_join l r hc y) he

theorem step_right (hl : Pass true b true c u) (hr : Pass true b false c w)
    (hc : c < 16777216) (y : Fin 1201) (l r : Fin 51) :
    (read u (index true y.val l.val):ℤ) + read w (index true y.val l.val) ≤
      2*(bias:ℤ) + read (funds b) (y.val-l.val-39) +
      take true y l r + pay (massKey (greenAt y l r)) c := by
  have h1 := side hl y l l.val (fun _ => rfl)
  have h2 := side hr y r l.val (by simp)
  have empty : read 0 y.val = 0 := by simp [Pool.read]
  simp only [actual,inside,turn,Bool.false_eq_true,if_true,if_false,empty,
    show (false != true) = true from rfl,show (true != true) = false from rfl] at h1 h2
  rw [out1,greenBill,lhs,rhs]
  exact ledger_R h1 h2 (pay_join l r hc y)

theorem green_side (hl : Pass v b true c u) (hr : Pass v b false c w) (hc : c < 16777216)
    (y : Fin 1201) (l r : Fin 51) :
    (read u (index v y.val (branch v l r)):ℤ) + read w (index v y.val (branch v l r)) ≤
    2*(bias:ℤ) + read (funds b) (y.val-l.val-39) + take v y l r +
      pay (massKey (greenAt y l r)) c := by
  cases v
  · simp only [branch,Bool.false_eq_true,if_false]
    exact step_left hl hr hc y l r
  simp only [branch,if_true]
  exact step_right hl hr hc y l r

def Valid (v b : Bool) (c u w s : ℕ) :=
  Pass v b true c u ∧ Pass v b false c w ∧ Lane.limit s 280000000000 = true ∧
    Lane.order (u+w) (dup v s) = true

theorem green_page (h : Valid v b c u w s) (hc : c < 16777216) (y : Fin 1201) (l r : Fin 51) :
    (read s y.val:ℤ) ≤ 2*(bias:ℤ) + read (funds b) (y.val-l.val-39) + take v y l r +
    pay (massKey (greenAt y l r)) c := by
  obtain ⟨hl,hr,hs,hm⟩ := h
  have sums (i : ℕ) (hi : i < 1203) : read u i + read w i ≤ 280000000000 :=
    Nat.add_le_add (Lane.bound (by decide) hl.1 hi) (Lane.bound (by decide) hr.1 hi)
  have fit (i : ℕ) (hi : i < 1203) : read u i + read w i < Pool.base :=
    lt_of_le_of_lt (sums i hi) (by decide)
  have upper (i : ℕ) (hi : i < 1203) : read (u+w) i < Lane.top := by
    rw [Lane.add fit hi]
    exact lt_of_le_of_lt (sums i hi) (by decide)
  have lower (i : ℕ) (hi : i < 1203) : read (dup v s) i < Lane.top := by
    rw [doubled _ _ hi]
    have pp := physical_lt v hi
    exact lt_of_le_of_lt (Lane.bound (by decide) hs (by omega)) (by decide)
  obtain ⟨hi,he⟩ := source_index v (show y.val ≤ 1200 by omega) (branch v l r)
  have ho := Lane.ordered upper lower hm hi
  rw [doubled _ _ hi,he,Lane.add fit hi] at ho
  apply le_trans _ (green_side hl hr hc y l r)
  exact_mod_cast ho

end Wits.Gaussian.V14.FitPath.Affine.Mix
end

/- V14FitPathAffineWarm -/
section

namespace Wits.Gaussian.V14.FitPath.Affine.Mix
set_option maxHeartbeats 800000
set_option Elab.async false
variable {v b f : Bool} {c p u w n i k : ℕ}

theorem series_entry (h : series i n = true) (hi : i ≤ k) (hn : k < i+n) : sweep k = true := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [series,Bool.and_eq_true] at h
    by_cases he : k=i+n
    · rw [he];exact h.1
    exact ih h.2 (by omega)

theorem accelerated (h : sweep k = true) (v b f : Bool) (c p : ℕ) :
    fastControl v b f c p k = control v b f c p k := by
  simp only [sweep,Bool.and_eq_true,beq_iff_eq] at h
  obtain ⟨⟨⟨⟨h₁,h₂⟩,h₃⟩,h₄⟩,h₅⟩ := h
  unfold fastControl fastBasis fastActual fastGain
  rw [h₁,h₂,h₃,h₄,h₅]
  rfl

def Warm := ∀ i < 51, sweep i = true

theorem ordinary (h : Warm) (hn : i+n ≤ 51) (v b f : Bool) (c p : ℕ) :
    fastTrial v b f c p i n = trial v b f c p i n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [fastTrial,trial,accelerated (h _ (by omega)),ih (by omega)]

theorem slowPass (h : Warm) (h₁ : fastPass v b f c p = true) : Pass v b f c p := by
  rw [fastPass,ordinary h (by decide),Bool.and_eq_true] at h₁
  exact h₁

theorem regular (h : Warm) (h₁ : fastValid v b c u w p = true) : Valid v b c u w p := by
  simp only [fastValid,Bool.and_eq_true] at h₁
  exact ⟨slowPass h h₁.1.1.1,slowPass h h₁.1.1.2,h₁.1.2,h₁.2⟩

end Wits.Gaussian.V14.FitPath.Affine.Mix
end

/- V14FitPathAffineWarmed -/
section

namespace Wits.Gaussian.V14.FitPath.Affine.Mix
set_option maxHeartbeats 3000000
set_option maxRecDepth 2300
set_option Elab.async false

theorem warm_done : Warm := by
  intro k hk
  by_cases h0 : k < 4
  · exact series_entry sweep00 (by omega) (by omega)
  by_cases h4 : k < 8
  · exact series_entry sweep04 (by omega) (by omega)
  by_cases h8 : k < 12
  · exact series_entry sweep08 (by omega) (by omega)
  by_cases h12 : k < 16
  · exact series_entry sweep12 (by omega) (by omega)
  by_cases h16 : k < 20
  · exact series_entry sweep16 (by omega) (by omega)
  by_cases h20 : k < 24
  · exact series_entry sweep20 (by omega) (by omega)
  by_cases h24 : k < 28
  · exact series_entry sweep24 (by omega) (by omega)
  by_cases h28 : k < 32
  · exact series_entry sweep28 (by omega) (by omega)
  by_cases h32 : k < 36
  · exact series_entry sweep32 (by omega) (by omega)
  by_cases h36 : k < 40
  · exact series_entry sweep36 (by omega) (by omega)
  by_cases h40 : k < 44
  · exact series_entry sweep40 (by omega) (by omega)
  by_cases h44 : k < 48
  · exact series_entry sweep44 (by omega) (by omega)
  exact series_entry sweep48 (by omega) (by omega)

theorem deck_done (j : Fin 19) : deckTest j.val = true := by
  by_cases h0 : j.val < 4
  · have v := verifiedDeck0 ⟨j.val-0,by omega⟩
    dsimp only at v
    rw [show 0+(j.val-0)=j.val by omega] at v
    exact v
  by_cases h4 : j.val < 8
  · have v := verifiedDeck4 ⟨j.val-4,by omega⟩
    dsimp only at v
    rw [show 4+(j.val-4)=j.val by omega] at v
    exact v
  by_cases h8 : j.val < 12
  · have v := verifiedDeck8 ⟨j.val-8,by omega⟩
    dsimp only at v
    rw [show 8+(j.val-8)=j.val by omega] at v
    exact v
  by_cases h12 : j.val < 16
  · have v := verifiedDeck12 ⟨j.val-12,by omega⟩
    dsimp only at v
    rw [show 12+(j.val-12)=j.val by omega] at v
    exact v
  have v := verifiedDeck16 ⟨j.val-16,by omega⟩
  dsimp only at v
  rw [show 16+(j.val-16)=j.val by omega] at v
  exact v

end Wits.Gaussian.V14.FitPath.Affine.Mix
end

/- V14FitPathAffinePieces -/
section

namespace Wits.Gaussian.V14.FitPath.Affine.Mix
open Local Local.Numbers Local.Route Local.Table Local.Chain Local.Location Local.Marked Pool
set_option maxHeartbeats 1250000
set_option Elab.async false
variable {x s n k d : ℕ} {v f b a : Bool}

theorem item_eq (b : Bool) (t : Fin 19) (hx : x+s ≤ 1200) (hs : 102 ≤ s) (hd : d ≤ 73) :
    piece b x s t.val d = deduction b x (x+s) t.val (x+d) := by
  have hp : digit Gallop.stations (x+d) = pw (x+d) := Duplex.wire ⟨x+d,by omega⟩
  have hc : capAt b s d = limit b (x+s) (x+d) := by
    unfold capAt limit
    simp only [show x+s ≤ x+d+89 ↔ s ≤ d+89 by omega]
  have hh := profiles t ⟨d,by omega⟩
  dsimp only at hh
  simp only [piece,deduction,Mix.base,term,part,Nat.add_sub_cancel_left,hp,hc,hh,pay]

theorem cum_eq (b : Bool) (t : Fin 19) (hx : x+s ≤ 1200) (hs : 102 ≤ s) (hn : n ≤ 73) :
    dueSum b x s t.val n = lost b x (x+s) t.val n := by
  induction n with
  | zero => simp [dueSum,lost]
  | succ n ih =>
    rw [dueSum,ih (by omega),item_eq b t hx hs hn,lost,lost,
      show x+1+(n+1)=x+1+n+1 by omega,
      Finset.sum_Ico_succ_top (show x+1 ≤ x+1+n by omega),show x+1+n=x+(n+1) by omega]

theorem least_le (p : ℕ → ℤ) (e : Bool) (hk : k < n) (he : e → k ≠ 43) :
    leastSide p e n ≤ p k := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [leastSide]
    by_cases h : k=n
    · subst k
      rw [if_neg (by rintro ⟨h,h'⟩;exact he h h')]
      exact min_le_left _ _
    exact le_trans (min_le_right _ _) (ih (by omega))

set_option backward.isDefEq.respectTransparency false in
theorem possible_branch (v : Bool) (y k : ℕ) (h : atBranch v y k = true) :
    possible v y = true := by
  simp only [atBranch,possible,decide_eq_true_eq,zone] at h ⊢
  split_ifs at h <;> omega

theorem seen (v b : Bool) (x s t c k : ℕ) (h : focus v b x s t c = true) :
    edgeProbe v (atBranch v (x+s) k) b x s t c = true := by
  rw [focus,Bool.and_eq_true] at h
  cases he : atBranch v (x+s) k
  · exact h.1
  have hh := h.2
  rw [if_pos (possible_branch _ _ _ he)] at hh
  exact hh

def bonus (b : Bool) (x s c l r : ℕ) : ℕ :=
  if hardRow b x s c ∧ l=43 ∧ r=43 then 147 else 0

theorem evaluate {t c : ℕ} (h : edgeProbe v a b x s t c = true) (l r : Fin 51) :
    bill v b x s t c ≤ pieceSide v true a b x s t c l.val +
      pieceSide v false a b x s t c r.val + bonus b x s c l.val r.val := by
  simp only [edgeProbe] at h
  let P := pieceSide v true a b x s t c
  let Q := pieceSide v false a b x s t c
  have hl := least_le P false l.isLt (by simp)
  have hr := least_le Q false r.isLt (by simp)
  change bill v b x s t c ≤ P l.val + Q r.val + bonus b x s c l.val r.val
  split at h
  next hh =>
    rw [decide_eq_true_eq] at h
    change bill v b x s t c ≤ leastSide P true 51 + leastSide Q false 51 ∧
      bill v b x s t c ≤ leastSide P false 51 + leastSide Q true 51 ∧
      bill v b x s t c ≤ P 43 + Q 43 + 147 at h
    by_cases a : l.val=43
    · by_cases u : r.val=43
      · rw [bonus,if_pos ⟨hh,a,u⟩,a,u]
        exact h.2.2
      have := least_le Q true r.isLt (fun _ => u)
      omega
    have := least_le P true l.isLt (fun _ => a)
    omega
  rw [decide_eq_true_eq] at h
  change bill v b x s t c ≤ leastSide P false 51 + leastSide Q false 51 at h
  omega

end Wits.Gaussian.V14.FitPath.Affine.Mix
end

/- V14FitPathAffineSettle -/
section

namespace Wits.Gaussian.V14.FitPath.Affine.Mix
open Local Local.Numbers Local.Route Local.Table Local.Chain Local.Location Local.Marked Pool
set_option maxHeartbeats 1300000
set_option Elab.async false
variable {x y : Fin 1201} {j : Fin 19} {l r : Fin 51} {c n : ℕ} {b : Bool}

theorem toll_price (x y : Fin 1201) (j : Fin 19) (l r : Fin 51) :
    Mark (coord (redAt x j)) (coord (greenAt y l r)) = toll x.val y.val := by
  simp only [Mark,coord,greenAt,redAt,toll,Nat.cast_ofNat,
    show (x.val - 600 ≤ (100:ℤ) ∧ -(100:ℤ) ≤ y.val - 600) ↔ x.val ≤ 700 ∧ 500 ≤ y.val by omega,
    show (x.val - 600 ≤ (130:ℤ) ∧ -(130:ℤ) ≤ y.val - 600) ↔ x.val ≤ 730 ∧ 470 ≤ y.val by omega,
    show ((130:ℤ) ≤ -(y.val - 600:ℤ) ∧ -(y.val - 600:ℤ) ≤ 163 ∧
      (y.val - 600:ℤ) - (x.val - 600:ℤ) ≤ 145) ↔
      437 ≤ y.val ∧ y.val ≤ 470 ∧ y.val-x.val ≤ 145 by omega,
    show ((163:ℤ) ≤ -(y.val - 600:ℤ) ∧ -(y.val - 600:ℤ) ≤ 200 ∧
      (y.val - 600:ℤ) - (x.val - 600:ℤ) ≤ 140) ↔
      400 ≤ y.val ∧ y.val ≤ 437 ∧ y.val-x.val ≤ 140 by omega]
  split_ifs <;> omega

theorem own_price (x : Fin 1201) (j : Fin 19) :
    vertexPay (redAt x j) = ownAt x.val j.val := Duplex.price _ _

def settled (v b : Bool) (x y : Fin 1201) (j : Fin 19) (l r : Fin 51) (c n : ℕ) :=
  (read (funds false) x.val:ℤ) + lost b x.val y.val j.val n + charge c b +
    read (funds b) (y.val-90) ≤
  redPart v x.val y.val j.val + read (funds false) (y.val-90) +
    (read (funds b) (y.val-l.val-39) + take v y l r +
      (pay (massKey (greenAt y l r)) (effective c b) : ℤ))

theorem settled_tile (hs : 102 ≤ y.val-x.val)
    (h : ∀ v, settled v b x y j l r c n) :
    tile x y j l r c n b := by
  have a := h false
  have d := h true
  have mp : massKey (greenAt y l r) = weight y.val l.val r.val :=
    Wedge.green_mass y l r (by omega)
  have rp : potential (mirror (redAt x j)) = redBill (1200-x.val) j.val := rfl
  simp only [settled,redPart,take,mp,Bool.false_eq_true,if_false,if_true,paid (show x.val ≤ 1200 by omega)] at a d
  have h₁ := expense b (show 102 ≤ y.val by omega) (by omega) l.isLt
  have h₂ := paid_up b c (weight y.val l.val r.val)
  rw [tile,Need,toll_price,own_price,affine_red,rp]
  omega

end Wits.Gaussian.V14.FitPath.Affine.Mix
end

/- V14FitPathAffineClose -/
section

namespace Wits.Gaussian.V14.FitPath.Affine.Mix
open Local Local.Numbers Local.Route Local.Table Local.Chain Local.Location Local.Marked Pool
set_option maxHeartbeats 1300000
set_option maxRecDepth 3000
set_option Elab.async false
variable {x s c : ℕ} {v f b : Bool} {y : Fin 1201} {l r : Fin 51}

theorem collision :
    unitPay true 306 32108 43 + unitPay false 306 32108 43 + 147 =
      pay (massAt 306 81 81) 32108 := by decide +kernel

theorem joint_floor (h : Warm) (c : ℕ) (y : Fin 1201) (l r : Fin 51) :
    unitPay true y.val c l.val + unitPay false y.val c r.val ≤
      pay (massKey (greenAt y l r)) c := by
  have hm := h l.val l.isLt
  have hn := h r.val r.isLt
  simp only [sweep,Bool.and_eq_true,beq_iff_eq] at hm hn
  simp only [unitPay,part,if_true,Bool.false_eq_true,if_false,hm.1.2,hn.2]
  change read (Gallop.leftMass l.val) y.val*c/10^8 + read (Gallop.rightMass r.val) y.val*c/10^8 ≤ _
  apply (Nat.add_div_le_add_div _ _ _).trans
  rw [←Nat.add_mul]
  exact Nat.div_le_div_right (Nat.mul_le_mul_right _ (Gallop.static_mass y l r))

theorem full_bonus (h : Warm) (b : Bool) (c : ℕ) (hy : x+s = y.val)
    (l r : Fin 51) :
    unitPay true y.val (effective c b) l.val + unitPay false y.val (effective c b) r.val +
      bonus b x s c l.val r.val ≤ pay (massKey (greenAt y l r)) (effective c b) := by
  rw [bonus]
  split
  next ht =>
    simp only [hardRow,decide_eq_true_eq] at ht
    obtain ⟨⟨hx,hf⟩,hl,hr⟩ := ht
    rw [Wedge.green_mass y l r (by omega),←hy,hx,hf,hl,hr]
    exact collision.le
  rw [Nat.add_zero]
  exact joint_floor h _ _ _ _

set_option backward.isDefEq.respectTransparency false in
theorem zone_pos (v : Bool) (y k : ℕ) :
    (if atBranch v y k then if turn v y=700 then 1201 else 1202 else turn v y) =
      zone (turn v y) k := by
  simp only [atBranch,decide_eq_true_eq,zone]
  split_ifs <;> omega

theorem side_sum (h : Warm) (v : Bool) (y : Fin 1201) (l r : Fin 51) :
    unitSide v true (atBranch v y.val (branch v l r)) y.val l.val +
    unitSide v false (atBranch v y.val (branch v l r)) y.val r.val = take v y l r := by
  have hm := h l.val l.isLt
  simp only [sweep,Bool.and_eq_true,beq_iff_eq] at hm
  unfold unitSide
  dsimp only
  rw [zone_pos]
  cases v
  · change ((digit (cachedCost l.val) y.val:ℤ) + bias - leftRaw (zone y.val r.val) l.val) +
      ((digit (Ends.cost r.val) y.val:ℤ) + bias - rightRaw y.val r.val) =
      (vertexPay (greenAt y l r):ℤ) - greenBill y.val l.val r.val
    have he : digit (cachedCost l.val) y.val = Ends.bus (Ends.cost l.val) (1200-y.val) := by
      rw [hm.1.1.2]
      exact Lane.reverse _ (by omega : y.val ≤ 1200)
    have hh : digit (Ends.cost r.val) y.val = Ends.bus (Ends.cost r.val) y.val := rfl
    rw [he,hh,Ends.price_eq,greenBill,lhs,rhs]
    simp only [Int.ofNat_eq_coe,Nat.cast_add]
    ring
  change ((rightRaw (1200-y.val) l.val:ℤ)-bias) +
      ((leftRaw (zone (1200-y.val) l.val) r.val:ℤ)-bias) =
      greenBill (1200-y.val) r.val l.val
  rw [greenBill,lhs,rhs]
  simp only [Int.ofNat_eq_coe]
  ring

theorem appropriate (v f b : Bool) (x s t c : ℕ) (l r : Fin 51) (k : ℕ)
    (hk : f=v → k=branch v l r) :
    pieceSide v f (atBranch v (x+s) (branch v l r)) b x s t c k =
      liveSide v f (atBranch v (x+s) (branch v l r)) b x s t c k := by
  rw [pieceSide,if_neg]
  intro h
  exact h.2 (congrArg _ (hk h.1))

end Wits.Gaussian.V14.FitPath.Affine.Mix
end

/- V14FitPathAffineInspect -/
section

namespace Wits.Gaussian.V14.FitPath.Affine.Mix
open Local Local.Numbers Local.Route Local.Table Local.Chain Local.Location Local.Marked Pool
set_option maxHeartbeats 1000000
set_option Elab.async false
variable {x y : Fin 1201} {k : Fin 19} {b : Bool} {c : ℕ}

theorem scalar_settled (h : Warm) (hs : 102 ≤ y.val-x.val)
    (v : Bool) (hd : focus v b x.val (y.val-x.val) k.val c = true) (l r : Fin 51) :
    settled v b x y k l r c (min (y.val-x.val-l.val-39) 73) := by
  have he : x.val+(y.val-x.val)=y.val := by omega
  have ha := evaluate (seen _ _ _ _ _ _ (branch v l r) hd) l r
  rw [appropriate v true _ _ _ _ _ l r _ (by rintro rfl;rfl),
      appropriate v false _ _ _ _ _ l r _ (by rintro rfl;rfl)] at ha
  have hdue := cum_eq b k (show x.val+(y.val-x.val) ≤ 1200 by omega)
    hs (min_le_right (y.val-x.val-l.val-39) 73)
  rw [he] at hdue
  have hv (a i : ℕ) : digit a i = read a i := rfl
  simp only [liveSide,bill,he,hv,if_true,hdue,Bool.false_eq_true,if_false] at ha
  have hb := side_sum h v y l r
  have hj := full_bonus h b c he l r
  rw [settled]
  omega

theorem inspect_done (h : Warm) (hs : 102 ≤ y.val-x.val)
    (hd : inspectRow b x.val (y.val-x.val) k.val c = true) (l r : Fin 51) :
    tile x y k l r c (min (y.val-x.val-l.val-39) 73) b := by
  rw [inspectRow,Bool.and_eq_true] at hd
  apply settled_tile hs
  intro v
  cases v
  · exact scalar_settled h hs false hd.1 l r
  exact scalar_settled h hs true hd.2 l r

end Wits.Gaussian.V14.FitPath.Affine.Mix
end
