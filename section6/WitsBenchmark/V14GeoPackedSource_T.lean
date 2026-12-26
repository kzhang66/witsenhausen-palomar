/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.V14GeoSourceBox

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.V14.Geo
open Parameters Local Local.Low TableBound Real Central
set_option maxHeartbeats 3200000
set_option maxRecDepth 8000
variable {x y z l u a b q r v t d e : ℝ} {p : Parameters}
variable {i j k n m : ℕ}

def shiftFee (i j k n : ℕ) :=
  width40 (s40 i j k) (s40 i j (k+1)) * bandPrice (upperInv (q40 j (k+1))) n

def fullFee (i j n : ℕ) := 150*prec*oldPrice n+
    width40 (a40 i-164) (a40 i)*bandPrice 0 n +
    ∑ k ∈ Finset.range 42, shiftFee i j k n

def serial (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => serial f n + f n

theorem serial_sum (f : ℕ → ℕ) (n : ℕ) :
    serial f n = ∑ k ∈ Finset.range n, f k := by
  induction n with
  | zero => simp [serial]
  | succ n ih => rw [serial,ih,Finset.sum_range_succ]

def packedFee (old : ℕ) (H : ℕ → ℕ) (i j : ℕ) :=
  150*prec*old + width40 (a40 i-164) (a40 i) * H 0 +
    serial (fun k => width40 (s40 i j k) (s40 i j (k+1))*H (q40 j (k+1))) 42

def Ready (H : ℕ → ℕ) (j : ℕ) :=
  H 0 = stripe (bandPrice 0) 1250 ∧
  ∀ k < 42, H (q40 j (k+1)) = stripe (bandPrice (upperInv (q40 j (k+1)))) 1250

theorem full_fee_small (hQ : TailOK) (hi : i ≤ 113) (hj : j ≤ 167) (n : ℕ) :
    fullFee i j n < blockBase := by
  have ho : oldPrice n ≤ prec := upper_bounded _
  have hw : width40 (a40 i-164) (a40 i) ≤ prec :=
    width_bounded hQ (by unfold a40;omega) _
  have hb : bandPrice 0 n ≤ prec := upper_bounded _
  have ht : (∑ k ∈ Finset.range 42, shiftFee i j k n) ≤ 42*(prec*prec) := by
    apply le_trans (b:=∑ _k ∈ Finset.range 42, prec*prec)
    · exact Finset.sum_le_sum fun k _ =>
        Nat.mul_le_mul (width_bounded hQ (s40_cap hi hj k) _) (upper_bounded _)
    simp
  exact lt_of_le_of_lt (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left (150*prec) ho)
    (Nat.mul_le_mul hw hb)) ht) (by decide)

theorem fee_packed {H : ℕ → ℕ} (hH : Ready H j) (i : ℕ) :
    packedFee (stripe oldPrice 1250) H i j = stripe (fullFee i j) 1250 := by
  unfold packedFee fullFee
  rw [stripe_plus,stripe_plus,stripe_times,stripe_times,hH.1,stripe_series,serial_sum]
  apply congrArg (fun x : ℕ => 150*prec*stripe oldPrice 1250 + width40 (a40 i-164) (a40 i)*stripe (bandPrice 0) 1250 + x)
  apply Finset.sum_congr rfl
  intro k hk
  rw [hH.2 k (Finset.mem_range.mp hk)]
  exact (stripe_times _ _ _).symm

theorem fee_unpacked {H : ℕ → ℕ} (hH : Ready H j) (hQ : TailOK)
    (hi : i ≤ 113) (hj : j ≤ 167) (hn : n < 1250) :
    wordAt (packedFee (stripe oldPrice 1250) H i j) n = fullFee i j n := by
  rw [fee_packed hH]
  exact stripe_read _ (fun _ _ => full_fee_small hQ hi hj _) hn

end Wits.Gaussian.V14.Geo
