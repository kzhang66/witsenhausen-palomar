/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.E17RiskEdge
public import WitsBenchmark.E17RiskLayer
public import WitsBenchmark.E17RiskTab
public import WitsBenchmark.E17SharpFaced

@[expose] public section

/-! E.17, risk tables, step 10: from the cell tests of a column to the statement of `RTabs.OK`.
A row (class, side, `k`) is one packed number with 40-bit entries; entry 0 = no value. -/
open MeasureTheory ProbabilityTheory Set
noncomputable section
namespace Wits.Gaussian.V14.Inward.Reach.Joint.CutData.Sweep.Light.Risk
open Adjacent
set_option maxHeartbeats 1000000
set_option autoImplicit false
set_option exponentiation.threshold 2000

inductive RT where
  | nil : RT
  | leaf (s m N : ℕ) : RT
  | node (p : ℕ) (a b : RT) : RT

/-- `up` table: no value below `s`, constant above `m`. -/
def leafHi (s m N i : ℕ) : ℕ := cond (Nat.ble s i)
  (Nat.land (Nat.shiftRight N (Nat.mul 40 (Nat.sub (cond (Nat.ble i m) i m) s))) 1099511627775) 0
/-- `lo` table: constant below `s`, no value above `m`. -/
def leafLo (s m N i : ℕ) : ℕ := cond (Nat.ble i m)
  (Nat.land (Nat.shiftRight N (Nat.mul 40 (Nat.sub i s))) 1099511627775) 0

def RT.at (g : ℕ → ℕ → ℕ → ℕ → ℕ) (t : RT) : ℕ → ℕ → ℕ :=
  RT.rec (motive := fun _ => ℕ → ℕ → ℕ) (fun _ _ => 0) (fun s m N _ i => g s m N i)
    (fun p _ _ f h k i => cond (Nat.ble p k) (h k i) (f k i)) t

/-- A value of an upper table: `2^48` when there is none. -/
def dHi (x : ℕ) : ℕ := cond (Nat.ble 1 x) x 281474976710656

/-! ### Rows are antitone -/
def rowTest (s m N : ℕ) : Bool := also (Nat.ble s m) (also
  (Nat.ble 1 (Nat.land (Nat.shiftRight N (Nat.mul 40 (Nat.sub m s))) 1099511627775))
  (allB (Nat.sub m s) fun t => Nat.ble (Nat.land (Nat.shiftRight N (Nat.mul 40 (Nat.succ t))) 1099511627775)
    (Nat.land (Nat.shiftRight N (Nat.mul 40 t)) 1099511627775)))
def RT.good (t : RT) : Bool := RT.rec (motive := fun _ => Bool) true (fun s m N => rowTest s m N) (fun _ _ _ a b => also a b) t

def ent (N t : ℕ) : ℕ := Nat.land (Nat.shiftRight N (Nat.mul 40 t)) 1099511627775
theorem ent_le (N t : ℕ) : ent N t ≤ 1099511627775 := Nat.and_le_right

theorem rowTest_anti {s m N : ℕ} (h : rowTest s m N = true) :
    s ≤ m ∧ 1 ≤ ent N (m-s) ∧ ∀ a b : ℕ, a ≤ b → b ≤ m-s → ent N b ≤ ent N a := by
  obtain ⟨h₁,h⟩ := also_true h
  obtain ⟨h₂,h₃⟩ := also_true h
  refine ⟨le_of_ble h₁,le_of_ble h₂,?_⟩
  intro a b hab
  induction b,hab using Nat.le_induction with
  | base => intro _;exact le_rfl
  | succ b _ ih => intro hb;exact (le_of_ble (allB_ok h₃ b hb)).trans (ih (by omega))

theorem leafHi_anti {s m N : ℕ} (h : rowTest s m N = true) {a b : ℕ} (hab : a ≤ b) :
    dHi (leafHi s m N b) ≤ dHi (leafHi s m N a) := by
  obtain ⟨h₁,h₂,h₃⟩ := rowTest_anti h
  have hv (i : ℕ) (hi : s ≤ i) : leafHi s m N i = ent N (min i m-s) := by
    rw [leafHi,cond_tru (Nat.ble_eq_true_of_le hi)]
    rcases hb : Nat.ble i m with _|_
    · rw [min_eq_right (not_ble hb)];rfl
    rw [min_eq_left (le_of_ble hb)];rfl
  have hp (i : ℕ) (hi : s ≤ i) : dHi (leafHi s m N i) = ent N (min i m-s) := by
    rw [hv i hi,dHi,cond_tru (Nat.ble_eq_true_of_le (h₂.trans (h₃ _ _ (by omega) le_rfl)))]
  rcases ha : Nat.ble s a with _|_
  · have : dHi (leafHi s m N a) = 281474976710656 := by rw [leafHi,cond_false ha];rfl
    rw [this]
    rcases hb : Nat.ble s b with _|_
    · rw [leafHi,cond_false hb];exact le_rfl
    rw [hp b (le_of_ble hb)]
    exact (ent_le _ _).trans (by norm_num)
  have ha := le_of_ble ha
  rw [hp a ha,hp b (ha.trans hab)]
  exact h₃ _ _ (by omega) (by omega)

theorem leafLo_anti {s m N : ℕ} (h : rowTest s m N = true) {a b : ℕ} (hab : a ≤ b) :
    leafLo s m N b ≤ leafLo s m N a := by
  obtain ⟨h₁,h₂,h₃⟩ := rowTest_anti h
  rcases hb : Nat.ble b m with _|_
  · rw [leafLo,cond_false hb];exact Nat.zero_le _
  have hb' := le_of_ble hb
  rw [leafLo,cond_tru hb,leafLo,cond_tru (Nat.ble_eq_true_of_le (hab.trans hb'))]
  exact h₃ (a-s) (b-s) (by omega) (by omega)

theorem atHi_anti : ∀ {t : RT}, t.good = true → ∀ (k : ℕ) {a b : ℕ}, a ≤ b →
    dHi (t.at leafHi k b) ≤ dHi (t.at leafHi k a)
  | .nil,_,_,_,_,_ => le_rfl
  | .leaf _ _ _,h,_,_,_,hab => leafHi_anti h hab
  | .node p l r,h,k,a,b,hab => by
    obtain ⟨h₁,h₂⟩ := also_true (show also l.good r.good = true from h)
    change dHi (cond (Nat.ble p k) (r.at leafHi k b) (l.at leafHi k b)) ≤ dHi (cond (Nat.ble p k) (r.at leafHi k a) (l.at leafHi k a))
    cases Nat.ble p k
    · exact atHi_anti h₁ k hab
    exact atHi_anti h₂ k hab
theorem atLo_anti : ∀ {t : RT}, t.good = true → ∀ (k : ℕ) {a b : ℕ}, a ≤ b →
    t.at leafLo k b ≤ t.at leafLo k a
  | .nil,_,_,_,_,_ => le_rfl
  | .leaf _ _ _,h,_,_,_,hab => leafLo_anti h hab
  | .node p l r,h,k,a,b,hab => by
    obtain ⟨h₁,h₂⟩ := also_true (show also l.good r.good = true from h)
    change (cond (Nat.ble p k) (r.at leafLo k b) (l.at leafLo k b)) ≤ (cond (Nat.ble p k) (r.at leafLo k a) (l.at leafLo k a))
    cases Nat.ble p k
    · exact atLo_anti h₁ k hab
    exact atLo_anti h₂ k hab

/-- All rows of a tree for `lo ≤ k < hi`: `P k s m` for each present row. -/
inductive Cols (P : ℕ → ℕ → ℕ → Prop) : ℕ → ℕ → RT → Prop
  | nil {a b : ℕ} : Cols P a b .nil
  | leaf {k s m N : ℕ} : P k s m → Cols P k (k+1) (.leaf s m N)
  | node {a p b : ℕ} {l r : RT} : Cols P a p l → Cols P p b r → Cols P a b (.node p l r)

theorem Cols.hi {P : ℕ → ℕ → ℕ → Prop} : ∀ {a b : ℕ} {t : RT}, Cols P a b t → ∀ k, a ≤ k → k < b →
    (∀ i, t.at leafHi k i = 0) ∨ ∃ s m, P k s m ∧ ∀ i < s, t.at leafHi k i = 0
  | _,_,_,.nil,_,_,_ => .inl fun _ => rfl
  | _,_,_,.leaf (k:=k') (s:=s) (m:=m) (N:=N) hp,k,h₁,h₂ => by
    obtain rfl : k = k' := by omega
    refine .inr ⟨s,m,hp,fun i hi => ?_⟩
    change leafHi s m N i = 0
    rw [leafHi,cond_false]
    rcases h : Nat.ble s i with _|_
    · rfl
    exact absurd (le_of_ble h) (not_le.mpr hi)
  | _,_,_,.node (p:=p) (l:=l) (r:=r) hl hr,k,h₁,h₂ => by
    have e (i : ℕ) : (RT.node p l r).at leafHi k i = cond (Nat.ble p k) (r.at leafHi k i) (l.at leafHi k i) := rfl
    rcases h : Nat.ble p k with _|_
    · simp only [e,h,Bool.cond_false]
      refine hl.hi k h₁ ?_
      by_contra h₃
      rw [Nat.ble_eq_true_of_le (not_lt.mp h₃)] at h
      exact absurd h (by decide)
    simp only [e,h,Bool.cond_true]
    exact hr.hi k (le_of_ble h) h₂
theorem Cols.lo {P : ℕ → ℕ → ℕ → Prop} : ∀ {a b : ℕ} {t : RT}, Cols P a b t → ∀ k, a ≤ k → k < b →
    (∀ i, t.at leafLo k i = 0) ∨ ∃ s m, P k s m ∧ ∀ i, m < i → t.at leafLo k i = 0
  | _,_,_,.nil,_,_,_ => .inl fun _ => rfl
  | _,_,_,.leaf (k:=k') (s:=s) (m:=m) (N:=N) hp,k,h₁,h₂ => by
    obtain rfl : k = k' := by omega
    refine .inr ⟨s,m,hp,fun i hi => ?_⟩
    change leafLo s m N i = 0
    rw [leafLo,cond_false]
    rcases h : Nat.ble i m with _|_
    · rfl
    exact absurd (le_of_ble h) (not_le.mpr hi)
  | _,_,_,.node (p:=p) (l:=l) (r:=r) hl hr,k,h₁,h₂ => by
    have e (i : ℕ) : (RT.node p l r).at leafLo k i = cond (Nat.ble p k) (r.at leafLo k i) (l.at leafLo k i) := rfl
    rcases h : Nat.ble p k with _|_
    · simp only [e,h,Bool.cond_false]
      refine hl.lo k h₁ ?_
      by_contra h₃
      rw [Nat.ble_eq_true_of_le (not_lt.mp h₃)] at h
      exact absurd h (by decide)
    simp only [e,h,Bool.cond_true]
    exact hr.lo k (le_of_ble h) h₂

/-! ### Classes and columns -/
def vz (c : ℕ) : ℕ := cond (Nat.ble 2 c) 8178893 (cond (Nat.ble 1 c) 13631488 21390951)
def kz (c : ℕ) : ℕ := cond (Nat.ble 2 c) 4296473577 (cond (Nat.ble 1 c) 7170128499 11272508714)
def vR (c : ℕ) : ℝ := (vz c:ℝ)/2097152000

theorem class_ok (c : ℕ) : 0 ≤ vR c ∧ vR c < 2 ∧ vR c/(1-vR c/2)*2^40 ≤ kz c := by
  unfold vR vz kz
  cases Nat.ble 2 c
  · cases Nat.ble 1 c
    all_goals
      simp only [Bool.cond_false,Bool.cond_true]
      norm_num
  simp only [Bool.cond_true]
  norm_num

/-- Upper risk of class `c` at the row `K = k+160`, for all gaps from `a/100`: the value of the tree `t` is a bound. -/
def ColHi (t : RT) (c K a : ℕ) : Prop := ∀ (Φ : Measure ℝ) (y r u : ℝ), sharpPacket (vR c) Φ y r →
  (a:ℝ)/100 ≤ y → y ≤ 12.1 → 0 ≤ u → u ≤ 1 → r ≤ Real.exp (((K:ℝ)-(160:ℕ))/10+u/10) → ∀ i : ℕ, (i:ℝ)/100 ≤ y →
    halfPaid Φ ≤ (1-u)*((dHi (t.at leafHi K i):ℝ)/2097152000)+u*((dHi (t.at leafHi (K+1) i):ℝ)/2097152000)

/-- Values at the last gap index of a cell. -/
def atTestHi (t : RT) (K b T₀ T₁ : ℕ) : Bool :=
  also (Nat.ble T₀ (dHi (t.at leafHi K (Nat.pred b)))) (Nat.ble T₁ (dHi (t.at leafHi (Nat.succ K) (Nat.pred b))))

theorem mixR {u a b a' b' : ℝ} (h₀ : 0 ≤ u) (h₁ : u ≤ 1) (ha : a ≤ a') (hb : b ≤ b') :
    (1-u)*(a/2097152000)+u*(b/2097152000) ≤ (1-u)*(a'/2097152000)+u*(b'/2097152000) :=
  add_le_add (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right ha (by norm_num)) (sub_nonneg.mpr h₁))
    (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hb (by norm_num)) h₀)

theorem below {y : ℝ} {i b : ℕ} (hi : (i:ℝ)/100 ≤ y) (hy : y < (b:ℝ)/100) : i ≤ Nat.pred b := by
  have : (i:ℝ) < b := by linarith only [hi,hy]
  exact Nat.le_pred_of_lt (by exact_mod_cast this)



/-- A value of a lower table: `-2^52` when there is none. -/
def dLo (x : ℕ) : ℤ := cond (Nat.ble 1 x) (Int.ofNat x) (-4503599627370496)
theorem dLo_le {x T : ℕ} (h : x ≤ T) : (dLo x:ℝ) ≤ T := by
  unfold dLo
  cases Nat.ble 1 x
  · simp only [Bool.cond_false]
    push_cast
    exact (by norm_num : (-4503599627370496:ℝ) ≤ 0).trans (Nat.cast_nonneg T)
  simp only [Bool.cond_true,Int.ofNat_eq_coe,Int.cast_natCast]
  exact_mod_cast h

/-- Lower risk of class `c` at the row `K = k+160`, for all gaps up to `b/100`. -/
def ColLo (t : RT) (c K b : ℕ) : Prop := ∀ (Φ : Measure ℝ) (y r u : ℝ), sharpPacket (vR c) Φ y r →
  4.2 ≤ y → y ≤ (b:ℝ)/100 → 0 ≤ u → u ≤ 1 → Real.exp (((K:ℝ)-(160:ℕ))/10+u/10) ≤ r → ∀ i : ℕ, y ≤ (i:ℝ)/100 →
    (1-u)*((dLo (t.at leafLo K i):ℝ)/2097152000)+u*((dLo (t.at leafLo (K+1) i):ℝ)/2097152000) ≤ halfPaid Φ

def atTestLo (t : RT) (K a T₀ T₁ : ℕ) : Bool :=
  also (Nat.ble (t.at leafLo K a) T₀) (Nat.ble (t.at leafLo (Nat.succ K) a) T₁)



/-! ### Assembly -/
/-- The table of one class and side as a function of the integers `i`, `k`. -/
def valHi (t : RT) (i k : ℤ) : ℤ :=
  cond (Nat.ble 320 (Int.toNat (k+160))) 281474976710656 (Int.ofNat (dHi (t.at leafHi (Int.toNat (k+160)) (Int.toNat i))))
def valLo (t : RT) (i k : ℤ) : ℤ :=
  cond (Nat.ble 320 (Int.toNat (k+160))) (-4503599627370496) (dLo (t.at leafLo (Int.toNat (k+160)) (Int.toNat i)))

/-- The rows of one tree: `P K s m` for all present rows, none at `K = 0`. -/
structure HiOK (t : RT) (c : ℕ) : Prop where
  good : t.good = true
  cols : Cols (fun K s _ => ColHi t c K s) 0 320 t
  zero : ∀ i, t.at leafHi 0 i = 0
structure LoOK (t : RT) (c : ℕ) : Prop where
  good : t.good = true
  cols : Cols (fun K _ m => ColLo t c K m) 0 320 t
  zero : ∀ i, t.at leafLo 0 i = 0

theorem valHi_nonneg (t : RT) (i k : ℤ) : 0 ≤ valHi t i k := by
  unfold valHi
  cases Nat.ble 320 (Int.toNat (k+160))
  · exact Int.ofNat_nonneg _
  norm_num

theorem leafHi_le (s m N i : ℕ) : leafHi s m N i ≤ 281474976710656 := by
  unfold leafHi
  cases Nat.ble s i
  · exact Nat.zero_le _
  exact Nat.and_le_right.trans (by norm_num)
theorem atHi_le : ∀ (t : RT) (k i : ℕ), t.at leafHi k i ≤ 281474976710656
  | .nil,_,_ => Nat.zero_le _
  | .leaf s m N,_,i => leafHi_le s m N i
  | .node p l r,k,i => by
    change (cond (Nat.ble p k) (r.at leafHi k i) (l.at leafHi k i)) ≤ _
    cases Nat.ble p k
    · exact atHi_le l k i
    exact atHi_le r k i
theorem dHi_le {x : ℕ} (h : x ≤ 281474976710656) : dHi x ≤ 281474976710656 := by
  unfold dHi
  cases Nat.ble 1 x
  · exact le_rfl
  exact h

/-- One upper node or chord: either the value is the trivial one, or it is a bound. -/
theorem hi_cell {t : RT} {c : ℕ} (o : HiOK t c) {Φ : Measure ℝ} {y r u : ℝ} (hp : sharpPacket (vR c) Φ y r)
    (hy : y ≤ 12.1) {i k : ℤ} (hi : (i:ℝ)/100 ≤ y) (y0 : 0 ≤ y) (u0 : 0 ≤ u) (u1 : u ≤ 1) (hr : r ≤ Real.exp ((k:ℝ)/10+u/10)) :
    valHi t i k = 281474976710656 ∨ halfPaid Φ ≤ (1-u)*((valHi t i k:ℝ)/2097152000)+u*((valHi t i (k+1):ℝ)/2097152000) := by
  have hi' : ((Int.toNat i:ℕ):ℝ)/100 ≤ y := by
    rcases le_total 0 i with h|h
    · have : ((Int.toNat i:ℕ):ℝ) = i := by exact_mod_cast Int.toNat_of_nonneg h
      rw [this];exact hi
    rw [Int.toNat_of_nonpos h];simpa using y0
  rcases hb : Nat.ble 320 (Int.toNat (k+160)) with _|_
  swap
  · left;rw [valHi,hb];rfl
  have hk : Int.toNat (k+160) < 320 := by
    by_contra h₃
    rw [Nat.ble_eq_true_of_le (not_lt.mp h₃)] at hb
    exact absurd hb (by decide)
  have e₁ : valHi t i k = Int.ofNat (dHi (t.at leafHi (Int.toNat (k+160)) (Int.toNat i))) := by rw [valHi,hb];rfl
  rcases le_or_gt k (-160) with h₀|h₀
  · left
    rw [e₁,Int.toNat_of_nonpos (by omega),o.zero];rfl
  have hK : ((Int.toNat (k+160):ℕ):ℤ) = k+160 := Int.toNat_of_nonneg (by omega)
  have hK' : Int.toNat (k+1+160) = Int.toNat (k+160)+1 := by omega
  rcases o.cols.hi _ (Nat.zero_le _) hk with h|⟨s,m,hc,hs⟩
  · left;rw [e₁,h];rfl
  rcases lt_or_ge (Int.toNat i) s with h|h
  · left;rw [e₁,hs _ h];rfl
  right
  have hKr : ((Int.toNat (k+160):ℕ):ℝ) = k+160 := by exact_mod_cast hK
  have hs' : (s:ℝ)/100 ≤ y := le_trans (div_le_div_of_nonneg_right (Nat.cast_le.mpr h) (by norm_num)) hi'
  have key := hc Φ y r u hp hs' hy u0 u1 (by rw [hKr];push_cast;rwa [add_sub_cancel_right]) _ hi'
  refine key.trans (mixR u0 u1 ?_ ?_)
  · rw [e₁];exact le_of_eq (by simp)
  rw [valHi,hK']
  rcases Nat.ble 320 (Int.toNat (k+160)+1) with _|_
  · exact le_of_eq (by simp)
  have := dHi_le (atHi_le t (Int.toNat (k+160)+1) (Int.toNat i))
  rw [Bool.cond_true]
  exact_mod_cast this

theorem lo_cell {t : RT} {c : ℕ} (o : LoOK t c) {Φ : Measure ℝ} {y r u : ℝ} (hp : sharpPacket (vR c) Φ y r)
    (hy : 4.2 ≤ y) {i k : ℤ} (hi : y ≤ (i:ℝ)/100) (u0 : 0 ≤ u) (u1 : u ≤ 1) (hr : Real.exp ((k:ℝ)/10+u/10) ≤ r) :
    valLo t i k = -4503599627370496 ∨ (1-u)*((valLo t i k:ℝ)/2097152000)+u*((valLo t i (k+1):ℝ)/2097152000) ≤ halfPaid Φ := by
  have i₀ : 0 ≤ i := by
    have : (0:ℝ) ≤ i := by linarith only [hi,hy]
    exact_mod_cast this
  have hi' : y ≤ ((Int.toNat i:ℕ):ℝ)/100 := by
    have : ((Int.toNat i:ℕ):ℝ) = i := by exact_mod_cast Int.toNat_of_nonneg i₀
    rw [this];exact hi
  rcases hb : Nat.ble 320 (Int.toNat (k+160)) with _|_
  swap
  · left;rw [valLo,hb];rfl
  have hk : Int.toNat (k+160) < 320 := by
    by_contra h₃
    rw [Nat.ble_eq_true_of_le (not_lt.mp h₃)] at hb
    exact absurd hb (by decide)
  have e₁ : valLo t i k = dLo (t.at leafLo (Int.toNat (k+160)) (Int.toNat i)) := by rw [valLo,hb];rfl
  rcases le_or_gt k (-160) with h₀|h₀
  · left
    rw [e₁,Int.toNat_of_nonpos (by omega),o.zero];rfl
  have hK : ((Int.toNat (k+160):ℕ):ℤ) = k+160 := Int.toNat_of_nonneg (by omega)
  have hK' : Int.toNat (k+1+160) = Int.toNat (k+160)+1 := by omega
  rcases o.cols.lo _ (Nat.zero_le _) hk with h|⟨s,m,hc,hs⟩
  · left;rw [e₁,h];rfl
  rcases lt_or_ge m (Int.toNat i) with h|h
  · left;rw [e₁,hs _ h];rfl
  right
  have hKr : ((Int.toNat (k+160):ℕ):ℝ) = k+160 := by exact_mod_cast hK
  have hs' : y ≤ (m:ℝ)/100 := hi'.trans (div_le_div_of_nonneg_right (Nat.cast_le.mpr h) (by norm_num))
  have key := hc Φ y r u hp hy hs' u0 u1 (by rw [hKr];push_cast;rwa [add_sub_cancel_right]) _ hi'
  refine (mixR u0 u1 ?_ ?_).trans key
  · rw [e₁]
  rw [valLo,hK']
  rcases Nat.ble 320 (Int.toNat (k+160)+1) with _|_
  · exact le_rfl
  rw [Bool.cond_true]
  unfold dLo
  cases Nat.ble 1 (t.at leafLo (Int.toNat (k+160)+1) (Int.toNat i))
  · exact le_rfl
  rw [Bool.cond_true]
  push_cast
  exact (by norm_num : (-4503599627370496:ℝ) ≤ 0).trans (Nat.cast_nonneg _)

theorem valLo_le (t : RT) (i k : ℤ) : valLo t i k ≤ 1099511627775 := by
  have h (x : ℕ) (hx : x ≤ 1099511627775) : dLo x ≤ 1099511627775 := by
    unfold dLo
    cases Nat.ble 1 x
    · norm_num
    rw [Bool.cond_true]
    exact Int.ofNat_le.mpr hx
  have hl : ∀ (t : RT) (k i : ℕ), t.at leafLo k i ≤ 1099511627775 := by
    intro t
    induction t with
    | nil => intro k i;exact Nat.zero_le _
    | leaf s m N =>
      intro k i
      change leafLo s m N i ≤ _
      unfold leafLo
      cases Nat.ble i m
      · exact Nat.zero_le _
      exact Nat.and_le_right
    | node p l r hl hr =>
      intro k i
      change (cond (Nat.ble p k) (r.at leafLo k i) (l.at leafLo k i)) ≤ _
      cases Nat.ble p k
      · exact hl k i
      exact hr k i
  unfold valLo
  cases Nat.ble 320 (Int.toNat (k+160))
  · exact h _ (hl _ _ _)
  norm_num

theorem chord_real_up {w : ℕ} (f g : ℤ) :
    (1-(w:ℝ)/512)*((f:ℝ)/2097152000)+(w:ℝ)/512*((g:ℝ)/2097152000) ≤ rd (chordUp w f g) := by
  have := rd_cup (n:=mix w f g) (d:=512) (by norm_num)
  refine le_trans (le_of_eq ?_) this
  unfold mix
  push_cast
  ring
theorem chord_real_dn {w : ℕ} (f g : ℤ) :
    rd (chordDn w f g) ≤ (1-(w:ℝ)/512)*((f:ℝ)/2097152000)+(w:ℝ)/512*((g:ℝ)/2097152000) := by
  have := rd_floor (n:=mix w f g) (d:=512) (by norm_num)
  refine this.trans (le_of_eq ?_)
  unfold mix
  push_cast
  ring

/-- Six proved trees give the risk tables. -/
theorem rtabs_ok (H L : ℕ → RT) (h : ∀ c, HiOK (H c) c) (l : ∀ c, LoOK (L c) c) :
    RTabs.OK ⟨fun c => (vz c:ℤ),fun c => valHi (H c),fun c => valLo (L c)⟩ := by
  have hv (c : ℕ) : rd ((vz c:ℕ):ℤ) = vR c := by unfold rd vR;push_cast;rfl
  constructor
  · intro c i k w hw Φ y r hF hi hr
    have hp := hF.sharp
    change sharpPacket (rd ((vz c:ℕ):ℤ)) Φ y r at hp
    rw [hv] at hp
    have hy := hF.range
    have hw' : (w:ℝ) ≤ 512 := by exact_mod_cast hw
    have w₀ : (0:ℝ) ≤ w := Nat.cast_nonneg w
    have hr' : r ≤ Real.exp ((k:ℝ)/10+(w:ℝ)/512/10) := by
      refine hr.trans (le_of_eq ?_)
      unfold xr
      congr 1
      ring
    refine le_trans ?_ (chord_real_up (valHi (H c) i k) (valHi (H c) i (k+1)))
    have cap := hF.cap
    rcases hi_cell (h c) hp hy.2 hi (by linarith only [hy.1]) (by positivity) (by linarith only [hw']) hr' with h₁|h₁
    swap
    · exact h₁
    have g₀ : (0:ℝ) ≤ valHi (H c) i (k+1) := by exact_mod_cast valHi_nonneg _ _ _
    rw [h₁]
    rcases Nat.lt_or_ge w 512 with h₂|h₂
    · have h₃ : (w:ℝ) ≤ 511 := by exact_mod_cast Nat.le_of_lt_succ h₂
      refine cap.trans ?_
      have h₄ : (0:ℝ) ≤ w/512*((valHi (H c) i (k+1):ℝ)/2097152000) := by positivity
      push_cast
      linarith only [h₃,h₄]
    obtain rfl : w = 512 := le_antisymm hw h₂
    have h₅ : r ≤ Real.exp (((k+1:ℤ):ℝ)/10+0/10) := by
      refine hr'.trans (le_of_eq ?_)
      congr 1
      push_cast
      ring
    push_cast
    norm_num only [sub_self,zero_mul,zero_add,one_mul,div_self]
    rcases hi_cell (h c) hp hy.2 hi (by linarith only [hy.1]) le_rfl zero_le_one h₅ with h₆|h₆
    · rw [h₆]
      refine cap.trans ?_
      norm_num
    refine h₆.trans (le_of_eq ?_)
    ring
  intro c i k w hw Φ y r hF hi hr
  have hp := hF.sharp
  change sharpPacket (rd ((vz c:ℕ):ℤ)) Φ y r at hp
  rw [hv] at hp
  have hy := hF.range
  have hw' : (w:ℝ) ≤ 512 := by exact_mod_cast hw
  have w₀ : (0:ℝ) ≤ w := Nat.cast_nonneg w
  have hr' : Real.exp ((k:ℝ)/10+(w:ℝ)/512/10) ≤ r := by
    refine le_trans (le_of_eq ?_) hr
    unfold xr
    congr 1
    ring
  refine (chord_real_dn (valLo (L c) i k) (valLo (L c) i (k+1))).trans ?_
  have z₀ := half_nonneg Φ
  rcases lo_cell (l c) hp hy.1 hi (by positivity) (by linarith only [hw']) hr' with h₁|h₁
  swap
  · exact h₁
  have g₀ : (valLo (L c) i (k+1):ℝ) ≤ 1099511627775 := by exact_mod_cast valLo_le _ _ _
  rw [h₁]
  rcases Nat.lt_or_ge w 512 with h₂|h₂
  · have h₃ : (w:ℝ) ≤ 511 := by exact_mod_cast Nat.le_of_lt_succ h₂
    refine le_trans ?_ z₀
    have h₄ : (w:ℝ)/512*((valLo (L c) i (k+1):ℝ)/2097152000) ≤ w/512*(1099511627775/2097152000) := by gcongr
    push_cast
    linarith only [h₃,h₄]
  obtain rfl : w = 512 := le_antisymm hw h₂
  have h₅ : Real.exp (((k+1:ℤ):ℝ)/10+0/10) ≤ r := by
    refine le_trans (le_of_eq ?_) hr'
    congr 1
    push_cast
    ring
  push_cast
  norm_num only [sub_self,zero_mul,zero_add,one_mul,div_self]
  rcases lo_cell (l c) hp hy.1 hi le_rfl zero_le_one h₅ with h₆|h₆
  · rw [h₆]
    refine le_trans ?_ z₀
    norm_num
  refine le_trans (le_of_eq ?_) h₆
  ring

end Wits.Gaussian.V14.Inward.Reach.Joint.CutData.Sweep.Light.Risk
end
