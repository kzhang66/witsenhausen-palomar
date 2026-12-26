/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.V14PhasePackFrame
public import WitsBenchmark.V14PhasePackParts

@[expose] public section

/-! ### V14PhasePackLedger -/
section
namespace Wits.Gaussian.V14.Phase
set_option maxRecDepth 12000
set_option maxHeartbeats 3000000
set_option exponentiation.threshold 3200


def credit7 (c : ℕ) (p : RayRow) := slide7 (rawPulse c p * tag7 p) (anchor7 p)

def passes7 (c H K : ℕ) (p : RayRow) :=
  inDomain7 p = true ∧ charge7 p (rawPulse c p) H K = p.target

def ledger7 (c H K : ℕ) (rows : List RayRow) (d : ℕ) : Prop :=
  (rows.map (credit7 c)).sum = d ∧ ∀ p ∈ rows, passes7 c H K p

theorem slide7_eq (x n : ℕ) : slide7 x n = x * R7^n :=
  (Nat.shiftLeft_eq x (slot*n)).trans (by rw [pow_mul];rfl)

theorem slide7_add (x y n : ℕ) : slide7 (x+y) n = slide7 x n + slide7 y n := by
  simp only [slide7_eq,add_mul]

theorem slide7_slide (x n m : ℕ) : slide7 (slide7 x n) m = slide7 x (n+m) := by
  simp only [slide7_eq,mul_assoc,pow_add]

variable {c H K s d : ℕ} {rows : List RayRow}

theorem acc7_ledger (ha : acc7 c H K s rows = (d,true)) :
    ledger7 c H K rows (slide7 d s) := by
  induction rows generalizing d with
  | nil =>
    rw [acc7,Prod.mk.injEq] at ha
    simp [ledger7,← ha.1,slide7_eq]
  | cons p ps ih =>
    obtain ⟨hd,hh⟩ := Prod.mk.inj ha
    change slide7 (rawPulse c p * tag7 p) (anchor7 p - s) + (acc7 c H K s ps).1 = d at hd
    change (inDomain7 p && Nat.ble s (anchor7 p) &&
      charge7 p (rawPulse c p) H K == p.target && (acc7 c H K s ps).2) = true at hh
    simp only [Bool.and_eq_true,Nat.ble_eq,beq_iff_eq] at hh
    have hl := ih (d:=(acc7 c H K s ps).1) (Prod.ext rfl hh.2)
    constructor
    · rw [List.map_cons,List.sum_cons,hl.1,← hd,slide7_add,slide7_slide,Nat.sub_add_cancel hh.1.1.2]
      rfl
    · exact List.forall_mem_cons.mpr ⟨⟨hh.1.1.1,hh.1.2⟩,hl.2⟩

theorem ledger7_append {more : List RayRow} {e : ℕ}
    (ha : ledger7 c H K rows d) (hb : ledger7 c H K more e) :
    ledger7 c H K (rows ++ more) (d+e) := by
  constructor
  · rw [List.map_append,List.sum_append,ha.1,hb.1]
  · intro p hp
    exact (List.mem_append.mp hp).elim (ha.2 p) (hb.2 p)

end Wits.Gaussian.V14.Phase
end

/-! ### V14PhasePackMoments -/
section
namespace Wits.Gaussian.V14.Phase
set_option maxRecDepth 12000
set_option maxHeartbeats 3000000
set_option exponentiation.threshold 3200


def modifier7 (r : Bool) (k : ℤ) :=
  if k ∈ window7 then if r then (k+8100).toNat else 1 else 0

def wordH7 (r : Bool) (h : ℤ → ℕ) :=
  reversed7 fun k => encode7 (modifier7 r k) (h k)

theorem modifier7_bound (r : Bool) (k : ℤ) : modifier7 r k ≤ 16200 := by
  simp only [modifier7,window7,Finset.mem_Icc]
  split_ifs <;> omega

theorem cell7_eq (a j : ℕ) : cell7 a j = read7 a j := by
  rw [cell7,take7,show slide7 1 1 = R7 by decide +kernel]
  rfl

theorem linear_square {α : Type} (s : Finset α) (a z h : α → ℕ) (v : ℕ) (u : ℤ)
    (he : parts7 v = (momentSum s a z h 0,momentSum s a z h 1,momentSum s a z h 2)) :
    linear7 u v = ∑ p ∈ s, (a p:ℤ) * z p * (u + 64*unit430 - h p) ∧
    square7 u v = ∑ p ∈ s, (a p:ℤ) * z p * (u + 64*unit430 - h p)^2 := by
  have h₀ : lowMap7 v = momentSum s a z h 0 := congrArg Prod.fst he
  have h₁ : middleMap7 v = momentSum s a z h 1 := congrArg (fun w => w.2.1) he
  have h₂ : highMap7 v = momentSum s a z h 2 := congrArg (fun w => w.2.2) he
  rw [linear7,square7,h₀,h₁,h₂]
  simp only [momentSum,Nat.cast_sum,Nat.cast_mul,Nat.cast_pow,
    Finset.mul_sum,← Finset.sum_sub_distrib,← Finset.sum_add_distrib]
  constructor <;> refine Finset.sum_congr rfl fun i _ => ?_ <;> ring

theorem wordH7_result {a : Directions → ℕ} {h : ℤ → ℕ}
    (ha : ∀ p, a p ≤ full7) (hh : ∀ k, h k ≤ hlimit)
    {m : ℤ} (hm : m ≤ 11204) (r : Bool) (u : ℤ) :
    let v := cell7 (packet7 a * wordH7 r h) (focus7 m)
    linear7 u v = ∑ p, (a p:ℤ) * modifier7 r (label7 m p) *
      (u + 64*unit430 - h (label7 m p)) ∧
    square7 u v = ∑ p, (a p:ℤ) * modifier7 r (label7 m p) *
      (u + 64*unit430 - h (label7 m p))^2 := by
  let b k := encode7 (modifier7 r k) (h k)
  have hb : ∀ k ∈ window7, b k ≤ encode7 16200 hlimit :=
    fun k _ => encode7_bound (modifier7_bound r k) (hh k)
  apply linear_square Finset.univ a (fun p => modifier7 r (label7 m p))
    (fun p => h (label7 m p))
  rw [cell7_eq,wordH7,dot_extracted a b hm (extraction_bound ha hb)]
  have he : dot7 a b m =
      ∑ p, a p * encode7 (modifier7 r (label7 m p)) (h (label7 m p)) := by
    refine Finset.sum_congr rfl fun p _ => ?_
    by_cases hl : label7 m p ∈ window7
    · rw [if_pos hl]
    · simp [hl,modifier7,encode7,mix7]
  rw [he]
  exact mixed_parts directions_size.le ha (fun p => modifier7_bound r _) (fun p => hh _)

end Wits.Gaussian.V14.Phase
end
