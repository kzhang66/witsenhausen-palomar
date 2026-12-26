/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14SavingOuterGateRows
public import WitsBenchmark.V14SavingOuterGate
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

@[expose] public section

open Finset
namespace Wits.Gaussian.V14.Geo.OuterTrial.GateCount
set_option maxHeartbeats 250000
set_option maxRecDepth 6000
set_option Elab.async false

def base (i j : ℕ) := i-j + (j-(i+1))
def lower (i j : ℕ) := (4*j*j-5*(base i j+1)*(base i j+1))/2000
def upper (i j : ℕ) := min 160 ((9199+(j+1)*(j+1)-base i j*base i j)/400)

/-- The nearer displacement endpoint has absolute numerator base,
    and the farther one has absolute numerator base + 1. -/
theorem signed_endpoints (i j : ℕ) :
    let z := (i:ℤ) - j
    (if 0 ≤ z then z^2 else (z+1)^2) = (base i j : ℤ)^2 ∧
    (if 0 ≤ z then (z+1)^2 else z^2) = ((base i j:ℤ)+1)^2 := by
  dsimp only
  by_cases h : 0 ≤ (i:ℤ)-j
  · have h' : (base i j : ℤ) = (i:ℤ)-j := by unfold base; omega
    rw [if_pos h, if_pos h,h']
    exact ⟨rfl,rfl⟩
  · have h' : (base i j : ℤ) = -((i:ℤ)-j+1) := by unfold base; omega
    rw [if_neg h, if_neg h,h']
    constructor <;> ring

/-- The shift by 399 implements the strict upper bound after clearing
    denominators. Truncated subtraction also handles an empty interval. -/
theorem slice (i j : ℕ) (hi : i < 480) :
    (range 160).filter (priceGate i j) = Ico (lower i j) (upper i j) := by
  ext k
  obtain ⟨hl,hh⟩ := signed_endpoints i j
  simp only [mem_filter,mem_range,mem_Ico,priceGate,hl,hh,hi,true_and]
  have ru :
      (400*(k:ℤ)+(base i j:ℤ)^2 < 8800+((j:ℤ)+1)^2) ↔
      400*k + base i j * base i j < 8800+(j+1)*(j+1) := by
    simp only [pow_two]
    norm_cast
  have rl :
      (4*(j:ℤ)^2 < 2000*((k:ℤ)+1)+5*((base i j:ℤ)+1)^2) ↔
      4*j*j < 2000*(k+1)+5*(base i j+1)*(base i j+1) := by
    simp only [pow_two,mul_assoc]
    norm_cast
  rw [ru, rl]
  unfold lower upper
  omega

theorem width_eq (i j : ℕ) (hi : i < 480) :
    #((range 160).filter (priceGate i j)) = width i j := by
  rw [slice i j hi,Nat.card_Ico]
  simp only [width]
  rw [Nat.sub_sub_eq_min]
  rfl

theorem block_eq (f : ℕ → ℕ) (n : ℕ) :
    block f n = ∑ i ∈ range n, f i := by
  induction n with
  | zero => simp [block]
  | succ n ih =>
    rw [sum_range_succ,← ih]
    rfl

theorem row_eq (j : ℕ) :
    ∑ i ∈ Ico 101 490, #((range 160).filter (priceGate i j)) =
      block (fun i => width (i+101) j) 379 := by
  rw [← sum_Ico_consecutive _ (by decide : 101 ≤ 480) (by decide : 480 ≤ 490)]
  have ht : ∑ i ∈ Ico 480 490, #((range 160).filter (priceGate i j)) = 0 := by
    refine sum_eq_zero ?_
    intro i hi
    have h : ¬ i < 480 := not_lt.mpr (mem_Ico.mp hi).1
    rw [card_eq_zero,filter_eq_empty_iff]
    exact fun _ _ h' => h h'.1
  rw [ht,add_zero,sum_Ico_eq_sum_range,block_eq]
  refine sum_congr rfl ?_
  intro i hi
  have h : i < 379 := mem_range.mp hi
  rw [Nat.add_comm 101 i,width_eq _ _ (by omega)]

/-- Ordered triples (j,i,k), with both endpoints of each finite range specified. -/
def grid := Ico 48 230 ×ˢ (Ico 101 490 ×ˢ range 160)

def passes (t : ℕ × ℕ × ℕ) := priceGate t.2.1 t.1 t.2.2
instance (t : ℕ × ℕ × ℕ) : Decidable (passes t) := by unfold passes; infer_instance

theorem grid_card : #grid = 11327680 := by
  rw [grid,card_product,card_product,Nat.card_Ico,Nat.card_Ico,card_range]

private theorem ones {α : Type} (s : Finset α) (p : α → Prop) [DecidablePred p] :
    #(s.filter p) = ∑ x ∈ s, if p x then 1 else 0 := by
  rw [← sum_filter]
  simp


private theorem count_product (s t u : Finset ℕ) :
    #((s ×ˢ (t ×ˢ u)).filter passes) =
      ∑ j ∈ s, ∑ i ∈ t, #(u.filter (priceGate i j)) := by
  rw [ones,sum_product]
  refine sum_congr rfl ?_
  intro j _
  rw [sum_product]
  refine sum_congr rfl ?_
  intro i _
  exact (ones u (priceGate i j)).symm

private theorem count_interval (f : ℕ → ℕ) (a b : ℕ) :
    ∑ j ∈ Ico a b, f j = block (fun j => f (j+a)) (b-a) := by
  rw [sum_Ico_eq_sum_range,block_eq]
  exact sum_congr rfl fun j _ => congrArg f (Nat.add_comm a j)

private theorem count_domain (s : Finset ℕ) :
    #((s ×ˢ (Ico 101 490 ×ˢ range 160)).filter passes) =
      ∑ j ∈ s, block (fun i => width (i+101) j) 379 :=
  (count_product s _ _).trans (sum_congr rfl fun j _ => row_eq j)

theorem surviving : #(grid.filter passes) = 1320949 :=
  (count_domain (Ico 48 230)).trans ((count_interval
    (fun j => block (fun i => width (i+101) j) 379) 48 230).trans total)

private theorem partition (s : Finset (ℕ × ℕ × ℕ)) :
    #(s.filter passes) + #(s.filter (fun t => ¬ passes t)) = #s := by
  rw [ones,ones,←sum_add_distrib]
  have aux (t : ℕ × ℕ × ℕ) :
      (if passes t then 1 else 0) + (if ¬ passes t then 1 else 0) = 1 := by
    by_cases ht : passes t <;> simp [ht]
  simp_rw [aux]
  simp

private theorem difference {n m k : ℕ} (h : n + m = k)
    (hn : n = 1320949) (hk : k = 11327680) : m = 10006731 := by omega

theorem discarded : #(grid.filter (fun t => ¬ passes t)) = 10006731 :=
  difference (partition grid) surviving grid_card

open Saving.Near Local Local.Low

/-- All tied candidates lie in the counted set, including those with D < 0. -/
theorem coverage {T f : ℝ → ℝ} {a q u : ℝ}
    (hc : Candidate T (R f) a q u) (hr : R f a < 0.22)
    (hq : 1.2 < q) (hu : q < goal a (R f a)) :
    ∃ i j k : ℕ, (j,i,k) ∈ grid.filter passes ∧
      TieBox i j k q (u-(a+q)) (R f u) := by
  obtain ⟨i,j,k,hb,_⟩ := every_candidate hc hr hq hu
  refine ⟨i,j,k,mem_filter.mpr ⟨?_,price_gate hc hr hq hu hb⟩,hb⟩
  exact mem_product.mpr ⟨mem_Ico.mpr ⟨hb.offset.1,Nat.lt_succ_of_le hb.offset.2⟩,
    mem_product.mpr ⟨mem_Ico.mpr ⟨hb.signal.1,Nat.lt_succ_of_le hb.signal.2⟩,
      mem_range.mpr hb.loss⟩⟩

/-- The excluded cells are impossible for every policy satisfying
    the local hypotheses of the signed candidate argument. -/
theorem exclusion {T f : ℝ → ℝ} {a q u : ℝ} {i j k : ℕ}
    (hm : (j,i,k) ∈ grid.filter (fun t => ¬ passes t))
    (hr : R f a < 0.22) (hq : 1.2 < q) (hu : q < goal a (R f a))
    (hb : TieBox i j k q (u-(a+q)) (R f u)) : ¬ Candidate T (R f) a q u :=
  discard_price hr hq hu (mem_filter.mp hm).2 hb

end Wits.Gaussian.V14.Geo.OuterTrial.GateCount
