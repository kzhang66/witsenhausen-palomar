/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14RayBox

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.RayProof.Midpoint.Compact.Integer
open Parameters Reference Central Outer Signal Packet Source Allocation
set_option maxRecDepth 32000
set_option maxHeartbeats 8000000
variable {x a b c d t y : ℝ} {j : Bin} {n r k m : ℕ} {i : Bool}
namespace Box
variable {p : Row} {v N : ℕ}

def ordered (i : Bool) (m : ℕ) :=
  decide (H i m 0 + 6825 ≤ 102362000 ∧ H i m 200 + 6825 ≤ 3559300 ∧
    rises (H i m) 53900 0 = false ∧ rises (H i m) 55000 199 = true)

theorem ordered_ok (i : Bool) : scan (ordered i) 10 = true := by cases i <;> decide +kernel

theorem anchors (i : Bool) (hm : m ≤ 9) :
    H i m 0 + 6825 ≤ 102362000 ∧ H i m 200 + 6825 ≤ 3559300 ∧
    rises (H i m) 53900 0 = false ∧ rises (H i m) 55000 199 = true :=
  of_decide_eq_true (scan_elim (ordered_ok i) (show m < 10 by omega))

theorem lower_end (i : Bool) :
    L i 40 + 3725 ≤ 133460000 ∧ rises (L i) 44900 39 = true := by
  cases i <;> decide +kernel

theorem no_rise (h : ∀ x, x+2 ≤ N → curved p x = true) (hr : rises p v 0 = false)
    (hk : k < N) : rises p v k = false := by
  induction k with
  | zero => exact hr
  | succ k ih =>
    have hx := h k (by omega)
    have ht := ih (by omega)
    simp only [curved,rises,decide_eq_true_eq,decide_eq_false_iff_not] at hx ht ⊢
    rw [show k+1+1=k+2 by omega]
    omega

theorem at_first (h : ∀ x, x+2 ≤ N → curved p x = true) (hr : rises p v 0 = false) :
    peak p v N = 0 := by
  induction N with
  | zero => rfl
  | succ N ih =>
    rw [peak,no_rise h hr (show N < N+1 by omega)]
    simp only [Bool.false_eq_true,↓reduceIte]
    exact ih (fun x hx => h x (by omega))

theorem rise_le (p : Row) {s v : ℕ} (h : s ≤ v) (k : ℕ)
    (hr : rises p s k = true) : rises p v k = true := by
  simp only [rises,decide_eq_true_eq] at hr ⊢
  omega

theorem front_peak (i : Bool) (hm : m ≤ 9) (hn : n ≤ 4400) :
    peak (H i m) (49500+n) 200 = 0 := by
  apply at_first (high_shape i hm)
  have h := (anchors i hm).2.2.1
  simp only [rises,decide_eq_false_iff_not] at h ⊢
  omega

theorem rear_peak (i : Bool) (hm : m ≤ 9) (hn : 5500 ≤ n) :
    peak (H i m) (49500+n) 200 = 200 := by
  rw [show 200 = 199+1 by decide,peak,if_pos (rise_le _ (by omega : 55000 ≤ 49500+n) _ (anchors i hm).2.2.2)]

theorem low_peak (i : Bool) (hn : 410 ≤ n) : peak (L i) (44490+n) 40 = 40 := by
  rw [show 40 = 39+1 by decide,peak,if_pos (rise_le _ (by omega : 44900 ≤ 44490+n) _ (lower_end i).2)]
end Box
end Wits.Gaussian.V14.RayProof.Midpoint.Compact.Integer
end
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.RayProof.Midpoint.Compact.Integer
open Parameters Reference Central Outer Signal Packet Source Allocation
set_option maxRecDepth 32000
set_option maxHeartbeats 8000000
variable {x a b c d t y : ℝ} {j : Bin} {n r k m : ℕ} {i : Bool}
namespace Box
open Finset

def credit (a b z s lo wid count w : ℕ) :=
  wid * fold (fun j => subtotal a b (z+s*(lo+j*wid)) (z+s*(lo+j*wid+wid)) w) count

def lowerBill (a b lo wid count : ℕ) :=
  credit (444900+10*a) (444900+10*b) 380000 20 lo wid count 63541143410104

def upperBill (a b lo wid count : ℕ) :=
  credit (495000+10*a) (495000+10*b) 470000 100 lo wid count 25426628016

theorem group_rows (f : ℕ → ℝ) (lo wid count : ℕ) :
    (∑ k ∈ range (count*wid), f (lo+k)) =
    ∑ j ∈ range count, ∑ k ∈ range wid, f (lo+j*wid+k) := by
  induction count with
  | zero => simp
  | succ count ih =>
    rw [Nat.succ_mul,sum_range_add,ih]
    conv_rhs => rw [sum_range_succ]
    simp only [add_assoc]

theorem cover (f : ℕ → ℝ) (q : Row) {lo wid count N : ℕ} {c : ℝ}
    (hn : ∀ j, 0 ≤ f j) (hs : lo + count*wid ≤ N)
    (hq : ∀ j < count, ∀ k < wid, c * q j ≤ f (lo+j*wid+k)) :
    c * (↑(wid * fold q count:ℕ):ℝ) ≤ ∑ k ∈ range N, f k := by
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (range_mono hs) (fun k _ _ => hn k))
  rw [sum_range_add,group_rows]
  refine le_trans ?_ (le_add_of_nonneg_left (sum_nonneg fun k _ => hn k))
  rw [Nat.cast_mul,fold_eq,Nat.cast_sum,mul_sum,mul_sum]
  apply sum_le_sum
  intro j hj
  refine le_trans ?_ (sum_le_sum (fun k hk => hq j (mem_range.mp hj) k (mem_range.mp hk)))
  rw [sum_const,card_range,nsmul_eq_mul]
  exact le_of_eq (by ring)

theorem vlow {a b n : ℕ} (ha : a ≤ n) (hb : n ≤ b) :
    node 44.49 n ∈ Icc (coord (444900+10*a)) (coord (444900+10*b)) := by
  have h : node 44.49 n = coord (444900+10*n) := by
    unfold node coord
    push_cast
    ring
  rw [h]
  exact ⟨coord_mono (by omega),coord_mono (by omega)⟩

theorem vhigh {a b n : ℕ} (ha : a ≤ n) (hb : n ≤ b) :
    node 49.5 n ∈ Icc (coord (495000+10*a)) (coord (495000+10*b)) := by
  have h : node 49.5 n = coord (495000+10*n) := by
    unfold node coord
    push_cast
    ring
  rw [h]
  exact ⟨coord_mono (by omega),coord_mono (by omega)⟩

theorem ylow {δ : ℝ} (hd : δ ∈ Icc (0:ℝ) 0.002) (u : ℕ) {k wid : ℕ} (hk : k < wid) :
    mesh 38 0.002 (u+k+1) - δ ∈
      Icc (coord (380000+20*u)) (coord (380000+20*(u+wid))) := by
  have hr : (k:ℝ)+1 ≤ wid := by exact_mod_cast hk
  unfold mesh coord
  push_cast
  constructor <;> linarith only [hd.1,hd.2,hr,Nat.cast_nonneg (α:=ℝ) k]

theorem yhigh (u : ℕ) {k wid : ℕ} (hk : k < wid) :
    mesh 47 0.01 (u+k+1) - 0.005 ∈
      Icc (coord (470000+100*u)) (coord (470000+100*(u+wid))) := by
  have hr : (k:ℝ)+1 ≤ wid := by exact_mod_cast hk
  unfold mesh coord
  push_cast
  constructor <;> linarith only [hr,Nat.cast_nonneg (α:=ℝ) k]

theorem lower_low {a b lo wid count n : ℕ} (ha : a ≤ n) (hb : n ≤ b)
    (hs : lo + count*wid ≤ 7500) (i : Bool) :
    (0.002*0.99992/10^29) * (lowerBill a b lo wid count:ℝ) ≤ lowBill i n := by
  unfold lowerBill credit lowBill bill
  refine cover _ _ ?_ hs ?_
  swap
  · intro j _ k hk
    let z := mesh 38 0.002 (lo+j*wid+k+1)
    have h₁ := ylow (δ:=0) (by norm_num) (lo+j*wid) hk
    rw [sub_zero] at h₁
    have h₂ := ylow (δ:=0.002) (by norm_num) (lo+j*wid) hk
    have hf : (floorCode (380000+20*(lo+j*wid)) (380000+20*(lo+j*wid+wid)):ℝ)/10^36 ≤
        floor (rates i) z := by
      unfold floor
      refine le_trans ?_ (le_add_of_nonneg_right (near_pos _))
      rw [mul_min_of_nonneg _ _ (rates_ok i).1.le]
      exact le_min (lower_core (loc_l i) h₁ i) (lower_core (loc_u i) h₂ i)
    have h₃ := subtotal_le (vlow ha hb)
      (ylow (δ:=0.001) (by norm_num) (lo+j*wid) hk) (floor_positive i z) hf
      (cap_upper i z) (by norm_num [shareAll] : 0 ≤ shareAll)
      (by norm_num [shareAll] : shareAll ≤ (↑(63541143410104:ℕ):ℝ)/10^33)
    rw [div_mul_eq_mul_div,mul_div_assoc]
    conv_rhs => rw [lowTerm,mul_assoc]
    exact mul_le_mul_of_nonneg_left h₃ (by norm_num)
  intro j
  unfold lowTerm
  exact mul_nonneg (mul_nonneg (by norm_num)
    (harm_pos (fun _ => floor_positive i _) (by norm_num [shareAll]) _ _).le)
    (sq_nonneg _)

theorem upper_high {a b lo wid count n m : ℕ} (ha : a ≤ n) (hb : n ≤ b) (hm : m ≤ 9)
    (hs : lo + count*wid ≤ 600) (i : Bool) :
    0.99987*((0.01*0.99930/10^29) * (upperBill a b lo wid count:ℝ)) ≤ highBill i m n := by
  unfold upperBill credit highBill bill
  refine mul_le_mul_of_nonneg_left (cover _ _ ?_ hs ?_) (by norm_num)
  · intro j
    unfold highTerm
    exact mul_nonneg (mul_nonneg (by norm_num)
      (harm_pos (D:=(highWindow i).density) (fun _ => mul_pos (rates_ok i).1 (phi_pos ..))
        (by unfold amount; positivity) _ _).le) (sq_nonneg _)
  intro j _ k hk
  have h₁ := yhigh (lo+j*wid) hk
  have hw : amount (10*m) ≤ (↑(25426628016:ℕ):ℝ)/10^33 :=
    (level_order (a:=0) (b:=m) (by omega) (by omega)).trans_eq (by rfl)
  have h₃ := subtotal_le (vhigh ha hb) h₁ (mul_pos (rates_ok i).1 (phi_pos ..))
    (lower_core (loc_l i) h₁ i) (mean_cap i) (by unfold amount; positivity) hw
  rw [div_mul_eq_mul_div,mul_div_assoc]
  conv_rhs => rw [highTerm,mul_assoc]
  exact mul_le_mul_of_nonneg_left h₃ (by norm_num)
end Box
end Wits.Gaussian.V14.RayProof.Midpoint.Compact.Integer
end
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.RayProof.Midpoint.Compact.Integer
open Parameters Reference Central Outer Signal Packet Source Allocation
set_option maxRecDepth 32000
set_option maxHeartbeats 8000000
variable {x a b c d t y : ℝ} {j : Bin} {n r k m : ℕ} {i : Bool}

namespace Box
variable {p : Row} {v g h e c u w a b lo wid count : ℕ}

def highGoal (n : ℕ) := ∀ i, ∀ m ≤ 9,
    request (H i m) (49500+n) (peak (H i m) (49500+n) 200) + 0.000062 ≤ highBill i m n
def lowGoal (n : ℕ) := ∀ i,
    request (L i) (44490+n) (peak (L i) (44490+n) 40) + 0.000031 ≤ lowBill i n

def span (p : ℕ → Prop) (a b : ℕ) := ∀ n, a ≤ n → n ≤ b → p n
theorem join {p : ℕ → Prop} {a b c : ℕ}
    (h₁ : span p a b) (h₂ : span p b c) : span p a c := by
  intro n ha hc
  rcases le_total n b with h|h
  · exact h₁ n ha h
  exact h₂ n h hc

def headOK (a b lo wid count : ℕ) :=
  decide (lo + count*wid ≤ 600 ∧ b ≤ 4400 ∧
    102362000*highDen ≤ 4*(100+a)^2*highDen + 99987*99930*upperBill a b lo wid count)
def tailOK (a b lo wid count : ℕ) :=
  decide (lo + count*wid ≤ 600 ∧ 5500 ≤ a ∧
    3559300*highDen ≤ 4*(a-4900)^2*highDen + 99987*99930*upperBill a b lo wid count)
def lowOK (a b lo wid count : ℕ) :=
  decide (lo + count*wid ≤ 7500 ∧ 410 ≤ a ∧ b ≤ 5010 ∧
    133460000*lowDen ≤ 4*(5910-b)^2*lowDen + 99992*lowerBill a b lo wid count)

theorem cap_charge (hp : p k + e ≤ c) (hd : g ≤ dist v (49400+25*k))
    (ht : c*u ≤ 4*g^2*u+w) : charge p v k e u w = true := by
  apply decide_eq_true
  exact (Nat.mul_le_mul_right u hp).trans (ht.trans
    (Nat.add_le_add_right (Nat.mul_le_mul_right u (Nat.mul_le_mul_left 4
      (Nat.pow_le_pow_left hd 2))) w))

theorem pay_high (ha : a ≤ n) (hb : n ≤ b) (hm : m ≤ 9)
    (hs : lo + count*wid ≤ 600)
    (hc : charge p (49500+n) k 6825 highDen (99987*99930*upperBill a b lo wid count) = true)
    (i : Bool) :
    request p (49500+n) k + 0.000062 ≤ highBill i m n := by
  have he := real_charge hc (by norm_num [highDen])
  refine le_trans ?_ (upper_high ha hb hm hs i)
  unfold highDen at he
  push_cast at he
  linarith only [he]

theorem head_span (h : headOK a b lo wid count = true) : span highGoal a b := by
  intro n ha hb i m hm
  unfold headOK at h
  obtain ⟨hs,hb',ht⟩ := of_decide_eq_true h
  rw [front_peak i hm (hb.trans hb')]
  refine pay_high ha hb hm hs (cap_charge (anchors i hm).1 ?_ ht) i
  unfold dist
  omega

theorem tail_span (h : tailOK a b lo wid count = true) : span highGoal a b := by
  intro n ha hb i m hm
  unfold tailOK at h
  obtain ⟨hs,ha',ht⟩ := of_decide_eq_true h
  rw [rear_peak i hm (ha'.trans ha)]
  refine pay_high ha hb hm hs (cap_charge (anchors i hm).2.1 ?_ ht) i
  unfold dist
  omega

theorem low_span (h : lowOK a b lo wid count = true) : span lowGoal a b := by
  intro n ha hb i
  unfold lowOK at h
  obtain ⟨hs,ha',hb',ht⟩ := of_decide_eq_true h
  rw [low_peak i (ha'.trans ha)]
  have hc := cap_charge (v:=44490+n) (lower_end i).1 (by unfold dist;omega) ht
  have he := real_charge hc (by norm_num [lowDen])
  refine le_trans ?_ (lower_low ha hb hs i)
  unfold lowDen at he
  push_cast at he
  linarith only [he]

end Box
end Wits.Gaussian.V14.RayProof.Midpoint.Compact.Integer
end
