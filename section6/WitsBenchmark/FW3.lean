/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.FW2

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 20000
set_option exponentiation.threshold 100000
/-! `billF` implies the old bill test. -/
namespace Wits.Gaussian.V14.P1B94.Isolated.Fast
open Wits.Gaussian.V14.Geo.Bare Wits.Gaussian.V14.Geo.Bare.Fast
variable {f : Nat → Nat → Nat} {w j₀ j₁ l n u m s d D K T z N B i : Nat}

theorem pick_eq : ∀ r : Nat, pickF r = pdfSheet r
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15 => rfl
  | _+16 => rfl
theorem sheet_eq (d : Nat) : sheetF d = sheetLo d := by
  refine (land_mask _ 50).trans ?_
  rw [pick_eq]
  unfold sheetLo sheetPair
  rw [← Nat.shiftRight_add]
  rfl
theorem look_eq (D n : Nat) : lookF (Nat.add D (Nat.mul 200 n)) = sheetLo (Fine.centerNat D n) := by
  refine (sheet_eq _).trans (congrArg sheetLo ?_)
  show ((D+200*n)-4900)+(4900-(D+200*n)) = max (D+200*n-4900) (4900-(D+200*n))
  omega
theorem pile_eq (D T n : Nat) : pileF D T n = serial (Fine.meetCode D T) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    unfold serial
    rw [← ih]
    show pileF D T n + tightF T (lookF (Nat.add D (Nat.mul 200 n))) (lookF (Nat.add D (Nat.mul 200 (49-n)))) = _
    rw [look_eq,look_eq]
    rfl
theorem overlap_eq (D T : Nat) : overlapF D T = Fine.overlapCode D T := by
  unfold overlapF Fine.overlapCode
  rw [pile_eq]
  rfl
theorem slim_eq (k : Nat) : slimF k = slim k := land_mask _ 50
theorem quant_eq (k : Nat) : quantF k = qLower40 k := land_mask _ 50
theorem lag_eq (k : Nat) : lagF k = Quick.lagTab k := land_mask _ 64
theorem tail_tab : ∀ i : Fin 174, tailF (126+i.val) = tailBound (126+i.val) := by decide +kernel
theorem tail_eq (h : 126 ≤ d) (h' : d ≤ 299) : tailF d = tailBound d := by
  have k := tail_tab ⟨d-126,by omega⟩
  rwa [show 126+(d-126) = d by omega] at k
theorem min_eq (a b : Nat) : minF a b = min a b := by
  unfold minF
  rw [ble_dec]
  by_cases h : a ≤ b
  · rw [decide_eq_true h,Nat.min_eq_left h]
  · rw [decide_eq_false h,Nat.min_eq_right (by omega)]
theorem leaf_eq (p q a : Nat) (n : Nat) (ha : a = 29999*sourceAdjust n) :
    leafF p (Nat.mul 5 (Nat.add (quantF p) 10)) q (Nat.mul 5 (Nat.add (quantF q) 10)) n a = leafValue slim p q n := by
  unfold leafF
  rw [min_eq,min_eq,quant_eq,quant_eq]
  unfold costF
  rw [slim_eq,slim_eq,ha]
  rfl
theorem word_eq' (w n : Nat) : wordF w n = wordAt w n := land_mask _ 128
theorem fold_succ (g : Nat → Nat) (n : Nat) : fold g (n+1) = fold g n + g n := rfl
theorem fold_split (g : Nat → Nat) (n : Nat) : fold g (n+1) = g 0 + fold (fun i => g (i+1)) n := by
  induction n with
  | zero => show 0+g 0 = g 0+0; omega
  | succ n ih => rw [fold_succ,ih,fold_succ (fun i => g (i+1)) n]; omega
theorem fold_congr {g h : Nat → Nat} {n : Nat} (e : ∀ i, i < n → g i = h i) : fold g n = fold h n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [fold_succ,fold_succ,ih fun i hi => e i (by omega),e n (by omega)]
theorem salary_eq (p q : Nat) :
    salaryF w p (Nat.mul 5 (Nat.add (quantF p) 10)) q (Nat.mul 5 (Nat.add (quantF q) 10)) =
      fold (fun r => wordAt w r*leafValue slim p q r) 81 := by
  rw [fold_split _ 80,fold_succ _ 79]
  unfold salaryF
  rw [leaf_eq p q 29309023 0 rfl,leaf_eq p q 29999000 80 rfl,word_eq',word_eq']
  rw [← Nat.add_assoc]
  refine (fun {a c x y : Nat} (h : x = y) => (h ▸ rfl : a+x+c = a+y+c)) ?_
  show fold (fun i => wordF w (i+1)*leafF p _ q _ (i+1) 59998000) 79 = _
  refine fold_congr fun i hi => ?_
  rw [leaf_eq p q _ (i+1) ?_,word_eq']
  unfold sourceAdjust
  rw [if_neg (by omega),if_neg (by omega)]
theorem rebate_eq (h : 126 ≤ d) (h' : d ≤ 299) : rebateF m s d D K T = Fine.rebate m s d D K T := by
  unfold rebateF
  rw [overlap_eq,tail_eq h h']
  unfold Fine.rebate
  rw [Nat.pow_two]
  rfl
theorem meter_ok (h : 126 ≤ d) (h' : d ≤ 299) (k : meterF w j₀ j₁ l n u m s d D K T = true) :
    Fine.meter w j₀ j₁ l n u m s d D K T := by
  unfold meterF at k
  simp only [both_eq,Bool.and_eq_true,ble_iff] at k
  rw [salary_eq,rebate_eq h h'] at k
  exact ⟨k.1.1,h,k.1.2,k.2.1,k.2.2⟩
theorem due_eq (i : Nat) : dueF f j₀ j₁ i u m s = Quick.due f j₀ j₁ i u m s := by
  unfold dueF Quick.due
  rw [quant_eq,quant_eq,lag_eq]
  simp only [both_eq,ble_dec,Bool.decide_and,Bool.and_assoc]
  rfl
theorem billed_eq : billedF f j₀ j₁ l n u m s = Quick.quickBilled f j₀ j₁ l n u m s := by
  have e : (fun (z : Nat) (b : Bool) => both b (dueF f j₀ j₁ (Nat.add l z) u m s)) =
      (fun (z : Nat) (b : Bool) => b && Quick.due f j₀ j₁ (l+z) u m s) := by
    funext z b
    exact (both_eq _ _).trans (congrArg (b && ·) (due_eq _))
  exact congrArg (fun g => Nat.rec (motive := fun _ => Bool) true g (n-l)) e
theorem bands_ok (h : 126 ≤ d) (h' : d ≤ 299) (N : Nat) : ∀ l B, bandsF f w j₀ j₁ d D K z N l B = true →
    Quick.meterBands f w j₀ j₁ d D K z N l B = true := by
  induction N with
  | zero =>
    intro l B k
    unfold Quick.meterBands
    exact decide_eq_true (ble_iff.mp k)
  | succ N ih =>
    intro l B k
    unfold Quick.meterBands
    have k₁ := (both_eq _ _).symm.trans k
    rw [Bool.and_eq_true,both_eq,Bool.and_eq_true] at k₁
    obtain ⟨⟨a,b⟩,c⟩ := k₁
    rw [show Nat.land B 127 = stepTop B from land_mask B 7,
      show Nat.land (Nat.shiftRight B 7) 1048575 = stepBill B from land_mask _ 20,
      show Nat.land (Nat.shiftRight B 27) 68719476735 = stepMass B from land_mask _ 36,
      show Nat.land (Nat.shiftRight B 63) 1023 = stepLag B from land_mask _ 10] at a b
    rw [show Nat.land (Nat.shiftRight B 73) 17179869183 = stepRate B from land_mask _ 34] at b
    rw [show Nat.land B 127 = stepTop B from land_mask B 7] at c
    rw [Bool.and_eq_true,Bool.and_eq_true]
    exact ⟨⟨billed_eq ▸ a,decide_eq_true (meter_ok h h' b)⟩,ih _ _ c⟩
/-- The plain test of one bill from the fast one. -/
theorem bill_ok {x : BillSet} (h : billF f x = true) : x.approved f = true := by
  obtain ⟨w,j₀,j₁,d,D,K,l,z,n,B,fine⟩ := x
  have k := (both_eq _ _).symm.trans h
  simp only [both_eq,Bool.and_eq_true,ble_iff] at k
  obtain ⟨⟨⟨a,b⟩,c,e,g⟩,k⟩ := k
  cases fine with
  | true => cases k
  | false =>
    unfold BillSet.approved
    rw [Bool.and_eq_true]
    exact ⟨decide_eq_true ⟨a,b,c⟩,bands_ok e g _ _ _ k⟩
theorem bills_of {g : Nat → BillSet} {n : Nat} (h : allF (fun i => billF f (g i)) n = true) :
    inspectAll (fun i => (g i).approved f) n = true := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have k := (both_eq _ _).symm.trans h
    rw [Bool.and_eq_true] at k
    unfold inspectAll
    rw [Bool.and_eq_true]
    exact ⟨bill_ok k.1,ih k.2⟩
/-- Routes: `P` the old lock table, `Q` its fast form. -/
theorem route_ok {r : Route} {P : Nat → Nat} (h : verifyF P r.w (Nat.add r.a 120) (Nat.add r.b 120) r.c r.e r.steps r.code = true) :
    r.approved P = true := (verify_eq).symm.trans h
end Wits.Gaussian.V14.P1B94.Isolated.Fast
