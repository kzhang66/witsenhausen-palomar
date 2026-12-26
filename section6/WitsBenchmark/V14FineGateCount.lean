/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14FineGateRisk
public import WitsBenchmark.V14FineGateSum60true

@[expose] public section

open Finset
namespace Wits.Gaussian.V14.Geo.OuterTrial.FineGate
open GateCount
set_option maxHeartbeats 2000000
set_option maxRecDepth 10000
set_option Elab.async false

def endJ (s : ℕ) := if s < 60 then 218 else 230

def accepted (s i j k : ℕ) (fine : Bool) : Prop :=
  priceGate i j k ∧ capped s i j k ∧ (fine → levy i ≤ k)

instance (s i j k : ℕ) (fine : Bool) : Decidable (accepted s i j k fine) := by
  unfold accepted capped
  dsimp only
  infer_instance

def cells (s : ℕ) (fine : Bool) :=
  ((Ico 48 (endJ s)) ×ˢ (Ico 101 480 ×ˢ range 160)).filter
    (fun t => accepted s t.2.1 t.1 t.2.2 fine)

theorem risk_cast (s j : ℕ) :
    (riskUnits s j : ℤ) = min (startUnits s) (cutUnits s j) := by
  unfold riskUnits startUnits cutUnits
  rw [Nat.cast_min]
  split_ifs <;> norm_num

theorem risk_max (s j : ℕ) : riskUnits s j ≤ 8800 := by
  unfold riskUnits
  apply min_le_of_left_le
  split_ifs <;> decide

theorem cap_nat (s i j k : ℕ) :
    capped s i j k ↔ 400*k + base i j*base i j < riskUnits s j+(j+1)*(j+1) := by
  obtain ⟨hl,_⟩ := signed_endpoints i j
  simp only [capped,hl,← risk_cast]
  simp only [pow_two]
  norm_cast

theorem in_slice (s i j k : ℕ) (b : Bool) (hi : i < 480) :
    k < 160 ∧ accepted s i j k b ↔
      max (lower i j) (if b then levy i else 0) ≤ k ∧ k < upperN s i j := by
  have h := Finset.ext_iff.mp (slice i j hi) k
  simp only [mem_filter,mem_range,mem_Ico] at h
  have h₁ := risk_max s j
  have he : k < upperN s i j ↔ k < 160 ∧ capped s i j k := by
    rw [cap_nat]
    unfold upperN base
    dsimp only
    omega
  have hh : capped s i j k → k < 160 → k < upper i j := by
    rw [cap_nat]
    unfold upper
    omega
  rw [he,max_le_iff]
  unfold accepted
  have hb : (if b then levy i else 0) ≤ k ↔ (b → levy i ≤ k) := by cases b <;> simp
  rw [hb]
  constructor
  · rintro ⟨hk,hp,hc,hf⟩
    exact ⟨⟨(h.mp ⟨hk,hp⟩).1,hf⟩,hk,hc⟩
  rintro ⟨⟨hl,hf⟩,hk,hc⟩
  exact ⟨hk,(h.mpr ⟨hl,hh hc hk⟩).2,hc,hf⟩

theorem width_count (s i j : ℕ) (b : Bool) (hi : i < 480) :
    #((range 160).filter (fun k => accepted s i j k b)) = widthN s i j b := by
  have h : (range 160).filter (fun k => accepted s i j k b) =
      Ico (max (lower i j) (if b then levy i else 0)) (upperN s i j) := by
    ext k
    simp only [mem_filter,mem_range,mem_Ico,in_slice s i j k b hi]
  rw [h,Nat.card_Ico]
  rfl

private theorem ones {α : Type} (s : Finset α) (p : α → Prop) [DecidablePred p] :
    #(s.filter p) = ∑ x ∈ s, if p x then 1 else 0 := by
  rw [← sum_filter]
  simp

theorem count_cells (s : ℕ) (b : Bool) :
    #(cells s b) = block (scanN s b) (endJ s-48) := by
  unfold cells
  rw [ones, sum_product, sum_Ico_eq_sum_range,block_eq]
  refine sum_congr rfl ?_
  intro j _
  rw [sum_product,sum_Ico_eq_sum_range,scanN,block_eq]
  refine sum_congr rfl ?_
  intro i hi
  have hi' : i < 379 := mem_range.mp hi
  rw [Nat.add_comm 101 i, Nat.add_comm 48 j]
  rw [← width_count s (i+101) (j+48) b (by omega)]
  exact (ones _ _).symm

theorem final_count : #(cells 60 true) = 1242239 :=
  (count_cells _ _).trans sum60true

end Wits.Gaussian.V14.Geo.OuterTrial.FineGate
