/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14PhasePackLedger_M

@[expose] public section

namespace Wits.Gaussian.V14.Phase
set_option maxRecDepth 12000
set_option maxHeartbeats 3000000
set_option exponentiation.threshold 3200

def restored7 (h : ℤ → ℕ) (k : ℤ) := (h k:ℤ) - 64 * unit430

def coeff7 (q : Bool) (h : ℤ → ℕ) (u k : ℤ) :=
  let e := u - restored7 h k
  if q then e*(2*135*(unit430:ℤ)^2+e*(k*unit430-u*135)) else e*e

def evalCharge7 (p : RayRow) (s : ℤ) :=
  (if p.q then (p.u-p.x)/25 else (p.u-p.x)^2/(25*(unit430:ℤ))) +
  s/(if p.q then 2*135^2*(unit430:ℤ)^3 else 135*(unit430:ℤ)^2)

def rowSum7 (q : Bool) (h : ℤ → ℕ) (u m : ℤ) (a : Directions → ℕ) :=
  ∑ d, if label7 m d ∈ window7 then (a d:ℤ)*coeff7 q h u (label7 m d) else 0

private theorem keep_fee {x y z w : ℤ} (h : x = y) : z+x/w = z+y/w :=
  congrArg (fun t => z+t/w) h

private theorem value_formula {α : Type} (p : RayRow) (h : ℤ → ℕ)
    (s : Finset α) (a : α → ℕ) (l : α → ℤ) :
    (if p.q then (p.u-p.x)/25 +
      (2*135*(unit430:ℤ)^2*(∑ d ∈ s, (a d:ℤ)*modifier7 false (l d)*(p.u+64*unit430 - h (l d))) +
        (unit430:ℤ)*(∑ d ∈ s, (a d:ℤ)*modifier7 true (l d)*(p.u+64*unit430 - h (l d))^2) -
        (8100*(unit430:ℤ)+p.u*135)*(∑ d ∈ s, (a d:ℤ)*modifier7 false (l d)*(p.u+64*unit430 - h (l d))^2))
        /(2*135^2*(unit430:ℤ)^3)
    else (p.u-p.x)^2/(25*(unit430:ℤ)) +
      (∑ d ∈ s, (a d:ℤ)*modifier7 false (l d)*(p.u+64*unit430 - h (l d))^2)/(135*(unit430:ℤ)^2)) =
    evalCharge7 p (∑ d ∈ s, if l d ∈ window7 then (a d:ℤ)*coeff7 p.q h p.u (l d) else 0) := by
  rw [evalCharge7]
  cases p.q <;> simp only [if_true,if_false,Bool.false_eq_true]
  · apply keep_fee
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hi : l i ∈ window7
    · simp only [modifier7,if_pos hi,Bool.false_eq_true,if_false,coeff7,restored7,Nat.cast_one]
      ring
    · simp [modifier7,hi]
  · apply keep_fee
    simp only [Finset.mul_sum,← Finset.sum_add_distrib,← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hi : l i ∈ window7
    · have hn : 0 ≤ l i + 8100 := by
        have hk := (Finset.mem_Icc.mp hi).1
        omega
      simp only [modifier7,if_pos hi,Bool.false_eq_true,if_false,if_true,coeff7,restored7,
        Nat.cast_one,Int.toNat_of_nonneg hn]
      ring
    · simp [modifier7,hi]

theorem charge_formula (p : RayRow) {a : Directions → ℕ} {h : ℤ → ℕ}
    (ha : ∀ d, a d ≤ full7) (hh : ∀ k, h k ≤ hlimit)
    (h₀ : -7000 ≤ leftIndex p) (h₁ : leftIndex p ≤ 7000) :
    charge7 p (packet7 a) (wordH7 false h) (wordH7 true h) =
      evalCharge7 p (rowSum7 p.q h p.u (leftIndex p) a) := by
  have hm : leftIndex p ≤ 11204 := by omega
  have hf : 18204-anchor7 p = focus7 (leftIndex p) := by rw [anchor7,focus7];omega
  have hb := wordH7_result ha hh hm false p.u
  have ht := wordH7_result ha hh hm true p.u
  have hmul (x y : ℕ) : Nat.mul x y = x * y := rfl
  simp only [charge7,hf,hmul,hb.1,hb.2,ht.2,rowSum7]
  exact value_formula p h Finset.univ a (label7 (leftIndex p))

end Wits.Gaussian.V14.Phase
