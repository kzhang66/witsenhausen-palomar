/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.FW3

@[expose] public section

/-! ### BP94 -/
section
set_option autoImplicit false
set_option maxRecDepth 20000
set_option exponentiation.threshold 100000
/-! Fast tests of the routes and of the lock tickets of family P94. -/
namespace Wits.Gaussian.V14.P1B94.Isolated.Fast
open Wits.Gaussian.V14.Geo.Bare Wits.Gaussian.V14.Geo.Bare.Fast
noncomputable section
def tickF (W N i : Nat) : Nat := Nat.land (Nat.shiftRight W (Nat.mul 80 (Nat.mod i N))) 1208925819614629174706175
def routeF (P : Nat → Nat) (r : Route) : Bool :=
  Route.rec (fun w a b c e steps code => verifyF P w (Nat.add a 120) (Nat.add b 120) c e steps code) r
def seenF (x : Nat) : Nat := slimF (Nat.add (Nat.sub x 490) (Nat.sub 490 x))
def heapF (D T n : Nat) : Nat := Nat.rec 0 (fun i v => Nat.add v
  (tightF T (seenF (Nat.add D (Nat.mul 20 i))) (seenF (Nat.add D (Nat.mul 20 (Nat.sub 49 i)))))) n
def shareF (D T : Nat) : Nat := Nat.div (Nat.mul (Nat.sub 95960000 (Nat.mul D D)) (heapF D T 50)) 960000000
def paperF (p : Nat) : Bool :=
  both (both (Nat.ble (Nat.land p 1023) 1000) (Nat.ble (Nat.land (Nat.shiftRight p 10) 31) 29))
    (Nat.beq (Nat.shiftRight p 15) (shareF (Nat.land p 1023) (rateF (Nat.land (Nat.shiftRight p 10) 31))))
end
theorem tick_eq (W N : Nat) : tickF W N = ticket W N := funext fun _ => land_mask _ 80
theorem routes_of {W N : Nat} {g : Nat → Route} {n : Nat} (h : allF (fun i => routeF (tickF W N) (g i)) n = true) :
    inspectAll (fun x => (g x).approved (ticket W N)) n = true := by
  rw [all_eq] at h
  rw [← h]
  congr 1
  funext i
  rw [← tick_eq]
  generalize g i = r
  obtain ⟨w,a,b,c,e,s,q⟩ := r
  exact verify_eq.symm
theorem seen_eq (D n : Nat) : seenF (Nat.add D (Nat.mul 20 n)) = slim (centerNat D n) := by
  refine (slim_eq _).trans (congrArg slim ?_)
  show ((D+20*n)-490)+(490-(D+20*n)) = max (D+20*n-490) (490-(D+20*n))
  omega
theorem heap_eq (D T n : Nat) : heapF D T n = serial (meetCode D T) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    unfold serial
    rw [← ih]
    show heapF D T n + tightF T (seenF (Nat.add D (Nat.mul 20 n))) (seenF (Nat.add D (Nat.mul 20 (49-n)))) = _
    rw [seen_eq,seen_eq]
    rfl
theorem share_eq (D T : Nat) : shareF D T = overlapCode D T := by
  unfold shareF overlapCode
  rw [heap_eq]
  rfl
theorem paper_eq (p : Nat) : paperF p = ticketOK p := by
  unfold paperF ticketOK
  rw [both_eq,both_eq,share_eq,rate_eq,show Nat.land p 1023 = spanD p from land_mask p 10,
    show Nat.land (Nat.shiftRight p 10) 31 = spanK p from land_mask (p>>>10) 5,Bool.eq_iff_iff,decide_eq_true_eq,
    Bool.and_eq_true,Bool.and_eq_true,ble_iff,ble_iff,beq_iff]
  show (spanD p ≤ 1000 ∧ spanK p ≤ 29) ∧ spanZ p = _ ↔ _
  constructor
  · rintro ⟨⟨a,b⟩,c⟩; exact ⟨a,by omega,c⟩
  · rintro ⟨a,b,c⟩; exact ⟨⟨a,by omega⟩,c⟩
theorem tickets_of {W N : Nat} {g : Nat → Nat} {n : Nat} (h : allF (fun i => paperF (tickF W N (g i))) n = true) :
    inspectAll (fun x => ticketOK (ticket W N (g x))) n = true := by
  rw [all_eq] at h
  rw [← h]
  congr 1
  funext i
  rw [paper_eq,tick_eq]
/-- The locks of V14GeoBareLocks. -/
theorem locks_of {g : Nat → Nat} {n : Nat} (h : allF (fun i => paperF (ringF (g i))) n = true) (b : ∀ i, i < n → g i < 4241) :
    inspectAll (fun x => ticketOK (lockAt (g x))) n = true := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have k := (both_eq _ _).symm.trans h
    rw [Bool.and_eq_true] at k
    unfold inspectAll
    rw [Bool.and_eq_true]
    refine ⟨?_,ih k.2 fun i hi => b i (by omega)⟩
    have e : paperF (ringF (g n)) = true := k.1
    rw [paper_eq,ring_eq] at e
    unfold ringAt at e
    rwa [Nat.mod_eq_of_lt (b n (by omega))] at e
end Wits.Gaussian.V14.P1B94.Isolated.Fast
end

/-! ### BTiny -/
section
set_option autoImplicit false
set_option maxRecDepth 20000
set_option exponentiation.threshold 100000
/-! Fast test of the bills with `fine = true` of family P94. -/
namespace Wits.Gaussian.V14.P1B94.Isolated.Fast
open Wits.Gaussian.V14.Geo.Bare Wits.Gaussian.V14.Geo.Bare.Fast
variable {f : Nat → Nat → Nat} {w j₀ j₁ l n u m s d D K T z N B i : Nat}
noncomputable section
def lookT (x : Nat) : Nat := sheetF (Nat.add (Nat.sub x 4975) (Nat.sub 4975 x))
def pileT (D T n : Nat) : Nat := Nat.rec 0 (fun i v => Nat.add v
  (tightF T (lookT (Nat.add D (Nat.mul 50 i))) (lookT (Nat.add D (Nat.mul 50 (Nat.sub 199 i)))))) n
def overT (D T : Nat) : Nat := Nat.div (Nat.mul (Nat.sub 153596000000 (Nat.mul D D)) (pileT D T 200)) 6144000000000
def rebT (m s d D K T : Nat) : Nat :=
  Nat.div (Nat.mul m (Nat.sub (Nat.mul (Nat.mul (Nat.sub (Nat.mul 2500 d) 17500) (Nat.sub (Nat.mul 2500 d) 17500))
    (Nat.sub (Nat.mul (overT (Nat.div (Nat.add (Nat.add (Nat.mul 250 (Nat.add D 2)) s) 9) 10) T) 1000000000) (Nat.mul T (tailF d))))
    (Nat.mul (Nat.mul T (Nat.succ K)) 100000000000000000000000))) 100000000000000000000000000
def meterT (w j₀ j₁ l n u m s d D K T : Nat) : Bool :=
  both (both (Nat.ble n 74) (Nat.ble (Nat.div (Nat.add (Nat.add (Nat.mul 250 (Nat.add D 2)) s) 9) 10) 10000)) (both (Nat.ble 1 T)
    (Nat.ble (Nat.succ (Nat.mul (Nat.add (Nat.mul 10 u) 6002) 10000000000))
      (Nat.add (salaryF w (Nat.add (Nat.mul 4 (Nat.add l 40)) j₀)
        (Nat.mul 5 (Nat.add (quantF (Nat.add (Nat.mul 4 (Nat.add l 40)) j₀)) 10))
        (Nat.add (Nat.mul 4 (Nat.add n 40)) (Nat.succ j₁))
        (Nat.mul 5 (Nat.add (quantF (Nat.add (Nat.mul 4 (Nat.add n 40)) (Nat.succ j₁))) 10))) (rebT m s d D K T))))
def bandsT (f : Nat → Nat → Nat) (w j₀ j₁ d D K z N : Nat) : Nat → Nat → Bool :=
  Nat.rec (fun l _ => Nat.ble z l) (fun _ ih l B =>
    both (both (billedF f j₀ j₁ l (Nat.land B 127) (Nat.land (Nat.shiftRight B 7) 1048575) (Nat.land (Nat.shiftRight B 27) 68719476735) (Nat.land (Nat.shiftRight B 63) 1023))
      (meterT w j₀ j₁ l (Nat.land B 127) (Nat.land (Nat.shiftRight B 7) 1048575) (Nat.land (Nat.shiftRight B 27) 68719476735) (Nat.land (Nat.shiftRight B 63) 1023)
        d D K (Nat.land (Nat.shiftRight B 73) 17179869183)))
      (ih (Nat.land B 127) (Nat.shiftRight B 107))) N
/-- The whole bill, both kinds. -/
def billG (f : Nat → Nat → Nat) (x : BillSet) : Bool :=
  BillSet.rec (fun w j₀ j₁ d D K l z n B fine =>
    both (both (both (Nat.ble 60 j₀) (Nat.ble j₁ 167)) (both (Nat.ble j₁ (Nat.succ j₀)) (both (Nat.ble 126 d) (Nat.ble d 299))))
      (Bool.rec (bandsF f w j₀ j₁ d D K z n l B) (bandsT f w j₀ j₁ d D K z n l B) fine)) x
end
theorem lookT_eq (D n : Nat) : lookT (Nat.add D (Nat.mul 50 n)) = sheetLo (Tiny.centerNat D n) := by
  refine (sheet_eq _).trans (congrArg sheetLo ?_)
  show ((D+50*n)-4975)+(4975-(D+50*n)) = max (D+50*n-4975) (4975-(D+50*n))
  omega
theorem pileT_eq (D T n : Nat) : pileT D T n = serial (Tiny.meetCode D T) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    unfold serial
    rw [← ih]
    show pileT D T n + tightF T (lookT (Nat.add D (Nat.mul 50 n))) (lookT (Nat.add D (Nat.mul 50 (199-n)))) = _
    rw [lookT_eq,lookT_eq]
    rfl
theorem overT_eq (D T : Nat) : overT D T = Tiny.overlapCode D T := by
  unfold overT Tiny.overlapCode; rw [pileT_eq]; rfl
theorem rebT_eq (h : 126 ≤ d) (h' : d ≤ 299) : rebT m s d D K T = Tiny.rebate m s d D K T := by
  unfold rebT
  rw [overT_eq,tail_eq h h']
  unfold Tiny.rebate
  rw [Nat.pow_two]
  rfl
theorem meterT_ok (h : 126 ≤ d) (h' : d ≤ 299) (k : meterT w j₀ j₁ l n u m s d D K T = true) :
    Tiny.meter w j₀ j₁ l n u m s d D K T := by
  unfold meterT at k
  simp only [both_eq,Bool.and_eq_true,ble_iff] at k
  rw [salary_eq,rebT_eq h h'] at k
  exact ⟨k.1.1,h,k.1.2,k.2.1,k.2.2⟩
theorem lag_tab : ∀ i : Fin 74, fold (lagFee (i.val+40)) 27 ≤ Quick.lagTab i.val := by decide +kernel
theorem due_prior (hi : i < 74) (h : Quick.due f j₀ j₁ i u m s = true) : priorTest (i+40) j₀ m s ∧ f i j₀ ≤ u ∧ f i j₁ ≤ u := by
  have h := of_decide_eq_true h
  exact ⟨⟨h.1,Nat.le_trans (Nat.add_le_add_right (lag_tab ⟨i,hi⟩) _) h.2.1⟩,h.2.2⟩
theorem quick_all (N : Nat) (h : Nat.rec (motive := fun _ => Bool) true (fun z b => b && Quick.due f j₀ j₁ (l+z) u m s) N = true) :
    ∀ z, z < N → Quick.due f j₀ j₁ (l+z) u m s = true := by
  induction N with
  | zero => intro z hz; omega
  | succ N ih =>
    intro z hz
    replace h := (Bool.and_eq_true _ _).mp h
    by_cases e : z = N
    · exact e ▸ h.2
    · exact ih h.1 z (by omega)
theorem billed_ok (hn : n ≤ 74) (h : billedF f j₀ j₁ l n u m s = true) : billed f j₀ j₁ l n u m s := by
  rw [billed_eq] at h
  intro z
  exact due_prior (by have := z.isLt; omega) (quick_all _ h z.val z.isLt)
theorem bandsT_ok (h : 126 ≤ d) (h' : d ≤ 299) (N : Nat) : ∀ l B, bandsT f w j₀ j₁ d D K z N l B = true →
    Tiny.meterBands f w j₀ j₁ d D K z N l B = true := by
  induction N with
  | zero =>
    intro l B k
    unfold Tiny.meterBands
    exact decide_eq_true (ble_iff.mp k)
  | succ N ih =>
    intro l B k
    unfold Tiny.meterBands
    have k₁ := (both_eq _ _).symm.trans k
    rw [Bool.and_eq_true,both_eq,Bool.and_eq_true] at k₁
    obtain ⟨⟨a,b⟩,c⟩ := k₁
    rw [show Nat.land B 127 = stepTop B from land_mask B 7,
      show Nat.land (Nat.shiftRight B 7) 1048575 = stepBill B from land_mask _ 20,
      show Nat.land (Nat.shiftRight B 27) 68719476735 = stepMass B from land_mask _ 36,
      show Nat.land (Nat.shiftRight B 63) 1023 = stepLag B from land_mask _ 10] at a b
    rw [show Nat.land (Nat.shiftRight B 73) 17179869183 = stepRate B from land_mask _ 34] at b
    rw [show Nat.land B 127 = stepTop B from land_mask B 7] at c
    have b' := meterT_ok h h' b
    rw [Bool.and_eq_true]
    exact ⟨decide_eq_true ⟨billed_ok b'.1 a,b'⟩,ih _ _ c⟩
theorem billG_ok {x : BillSet} (h : billG f x = true) : x.approved f = true := by
  obtain ⟨w,j₀,j₁,d,D,K,l,z,n,B,fine⟩ := x
  cases fine with
  | false =>
    refine bill_ok ?_
    exact h
  | true =>
    have k := (both_eq _ _).symm.trans h
    simp only [both_eq,Bool.and_eq_true,ble_iff] at k
    obtain ⟨⟨⟨a,b⟩,c,e,g⟩,k⟩ := k
    unfold BillSet.approved
    rw [Bool.and_eq_true]
    exact ⟨decide_eq_true ⟨a,b,c⟩,bandsT_ok e g _ _ _ k⟩
theorem bills_all {g : Nat → BillSet} {n : Nat} (h : allF (fun i => billG f (g i)) n = true) :
    inspectAll (fun i => (g i).approved f) n = true := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have k := (both_eq _ _).symm.trans h
    rw [Bool.and_eq_true] at k
    unfold inspectAll
    rw [Bool.and_eq_true]
    exact ⟨billG_ok k.1,ih k.2⟩
end Wits.Gaussian.V14.P1B94.Isolated.Fast
end
