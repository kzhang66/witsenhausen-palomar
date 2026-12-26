/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14RayFastObs005_M
public import WitsBenchmark.V14RayLocal

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.RayProof.Midpoint.Compact.Integer
open Parameters Reference Central Outer Signal Packet Source Allocation
set_option maxRecDepth 32000
set_option maxHeartbeats 8000000
variable {x a b c d t y : ℝ} {j : Bin} {n r k m : ℕ} {i : Bool}
namespace Fast
open Finset
variable {b : ℕ}

theorem weight_eq (hm : m ≤ 9) : weight m = raw (10*m) := by
  interval_cases m <;> decide +kernel

theorem left_eq (i : Bool) : left i = L i := by cases i <;> rfl

theorem goal_eq (i : Bool) (hm : m ≤ 9) : goal i m = H i m := by
  cases i <;> interval_cases m <;> rfl

theorem center_eq (i : Bool) (hm : m ≤ 9) : center i m = Jet.site i m := by
  funext k
  cases i <;> interval_cases m <;> rfl

theorem meanG_eq (i : Bool) : meanG i = Integer.meanG i := by cases i <;> rfl

theorem peak_eq (p : ℕ → ℕ) (v r : ℕ) : peak p v r = Compact.peak p v r := by
  induction r with
  | zero => rfl
  | succ r ih =>
    rw [peak,Compact.peak,ih]
    rfl

theorem bell (h : Ready) {d : ℕ} (hd : d < 8200) :
    cachedLo d = smallQuick (10*d) ∧ cachedHi d = largeQuick (10*d) ∧
      cachedNormal d = normalQuick (10*d) := by
  have he := h.1 d (by omega) hd
  simp only [bellOK,Bool.and_eq_true,beq_iff_eq] at he
  exact ⟨he.1.1,he.1.2,he.2⟩

theorem base (h : Ready) (i : Bool) (hk : k < 600) :
    highAt (pLo i) k = Jet.baseLo i k ∧ highAt (pHi i) k = Jet.baseHi i k := by
  have he := (h.2 i).1 k (by omega) hk
  simp only [highOK,Bool.and_eq_true,beq_iff_eq] at he
  exact he

theorem observed (h : Ready) (i : Bool) (hb : b < 30) (hk : k < 250) :
    packedP (cachedLow i b k) = Integer.densityQuick i (380020+20*(b*250+k)) ∧
    packedM (cachedLow i b k) = Integer.meanQuick i (380020+20*(b*250+k)) := by
  have he := (h.2 i).2 (b*250+k) (by omega) (by omega)
  simp only [lowOK,Bool.and_eq_true,beq_iff_eq] at he
  rw [show (b*250+k)/250 = b by omega,show (b*250+k)%250 = k by omega] at he
  exact he

theorem per_low (h : Ready) (i : Bool) (ha : 311 ≤ n) (hc : n < 480)
    (hb : b < 30) (hk : k < 250) :
    lowItem i n b k = lowQuick i n (b*250+k) := by
  let d := dist (38001+2*(b*250+k)) (44490+n)
  have ht := (bell h (show d < 8200 by unfold d dist;omega)).2.2
  have hd : 10*d = Integer.dist (380010+20*(b*250+k)) (444900+10*n) := by
    unfold d dist Integer.dist
    omega
  rw [hd] at ht
  unfold d at ht
  have ho := observed h i hb hk
  simp only [lowItem,lowQuick,ht,ho.1,ho.2,show 100000*(44490+n) =
    10000*(444900+10*n) by omega]
  rfl

theorem nat_sum (f : ℕ → ℕ) (r : ℕ) : fold f r = ∑ j ∈ range r, f j := fold_eq f r

theorem low_sum_eq (h : Ready) (i : Bool) (ha : 311 ≤ n) (hc : n < 480) :
    lowSum i n = lowInt i n := by
  unfold lowSum lowInt
  change _ = Compact.fold (lowPart i n) (30*250)
  rw [batch_fold,nat_sum,fold_eq]
  apply sum_congr rfl
  intro b hb
  rw [batch,nat_sum,fold_eq]
  exact sum_congr rfl (fun k hk => per_low h i ha hc (mem_range.mp hb) (mem_range.mp hk))

theorem low_eq (h : Ready) (i : Bool) (ha : 311 ≤ n) (hc : n < 480) :
    lowCheck i n = lowTest i n := by
  simp only [lowCheck,lowTest,left_eq,peak_eq,low_sum_eq h i ha hc]
  rfl

theorem position (h : Ready) (ha : 4200 ≤ n) (hc : n ≤ 5640) (hk : k < 600) :
    bellAt (loRow ((n+2495)%10)) ((n+2495)/10-k) =
      Integer.smallQuick (Integer.dist (Jet.Oz k) (Jet.Vx n)) ∧
    bellAt (hiRow ((n+2495)%10)) ((n+2495)/10-k) =
      Integer.largeQuick (Integer.dist (Jet.Oz k) (Jet.Vx n)) := by
  have he := bell h (show n+2495-10*k < 8200 by omega)
  have hd : 10*(n+2495-10*k) = Integer.dist (Jet.Oz k) (Jet.Vx n) := by
    unfold Jet.Oz Jet.Vx Integer.dist
    omega
  rw [hd,cachedLo,cachedHi,show (n+2495-10*k)%10 = (n+2495)%10 by omega,
    show (n+2495-10*k)/10 = (n+2495)/10-k by omega] at he
  exact ⟨he.1,he.2.1⟩

theorem countLo_eq (h : Ready) (i : Bool) (hm : m ≤ 9) (ha : 4200 ≤ n) (hc : n ≤ 5640) :
    countLo i m n = Compact.fold (Jet.cellLo i m n) 600 := by
  rw [countLo,samples,nat_sum,fold_eq,weight_eq hm]
  apply sum_congr rfl
  intro k hk
  rw [show Nat.sub ((n+2495)/10) k = (n+2495)/10-k from rfl,(position h ha hc (mem_range.mp hk)).1,(base h i (mem_range.mp hk)).1]
  rfl

theorem countHi_eq (h : Ready) (i : Bool) (hm : m ≤ 9) (ha : 4200 ≤ n) (hc : n ≤ 5640) :
    countHi i m n = Compact.fold (Jet.cellHi i m n) 600 := by
  rw [countHi,samples,nat_sum,fold_eq,weight_eq hm]
  have he : (600:ℕ) = ∑ _ ∈ range 600, (1:ℕ) := by simp
  conv_lhs => arg 2;rw [he]
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro k hk
  rw [show Nat.sub ((n+2495)/10) k = (n+2495)/10-k from rfl,(position h ha hc (mem_range.mp hk)).2,(base h i (mem_range.mp hk)).2]
  rfl

theorem high_eq (h : Ready) (i : Bool) (hm : m ≤ 9) (hk : k ≤ 200) :
    highCheck i m k = Jet.test i m k := by
  have hs := Jet.site_bounds i hm hk
  simp only [highCheck,Jet.test,goal_eq i hm,center_eq i hm,priceLo,priceHi,
    countHi_eq h i hm hs.1.le hs.2.le,countLo_eq h i hm hs.1.le hs.2.le,
    countLo_eq h i hm (by omega : 4200 ≤ Jet.site i m k-1) (by omega),
    countLo_eq h i hm (by omega : 4200 ≤ Jet.site i m k+1) (by omega)]
  rfl

theorem local_of_fast (h : Ready) (p : Paid) : LocalTests := by
  intro i
  constructor
  · intro n ha hb _ _
    rw [← low_eq h i (by omega) hb]
    exact (p i).1 n (by omega) hb
  intro m hm k hk _ _
  rw [← high_eq h i hm hk]
  exact (p i).2 m hm k (by omega) (by omega)
end Fast
end Wits.Gaussian.V14.RayProof.Midpoint.Compact.Integer
