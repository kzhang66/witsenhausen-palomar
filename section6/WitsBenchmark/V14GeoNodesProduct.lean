/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14GeoMulti_M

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

def offDiagonal (f g : ℕ → ℕ) (N i k : ℕ) :=
  if i ≤ k ∧ k-i < N then f i * g (k-i) else 0

theorem column_sum (f g : ℕ → ℕ) (hi : i < n) :
    stripe (offDiagonal f g n i) (2*n) = f i*blockBase^i * stripe g n := by
  rw [stripe_sum,stripe_sum,Finset.mul_sum]
  have he : 2*n = i+(n+(n-i)) := by omega
  rw [he,Finset.sum_range_add,Finset.sum_range_add]
  have hz : ∀ k < i, offDiagonal f g n i k * blockBase^k = 0 := by
    intro k h
    simp [offDiagonal,not_le.mpr h]
  have hu : ∀ k < n-i, offDiagonal f g n i (i+(n+k))*blockBase^(i+(n+k)) = 0 := by
    intro k _
    simp [offDiagonal]
  rw [Finset.sum_eq_zero (fun k hk => hz k (Finset.mem_range.mp hk)),zero_add,
    Finset.sum_eq_zero (fun k hk => hu k (Finset.mem_range.mp hk)),add_zero]
  apply Finset.sum_congr rfl
  intro k hk
  simp [offDiagonal,Finset.mem_range.mp hk,pow_add]
  ring

theorem stripes_product (f g : ℕ → ℕ) (n : ℕ) :
    stripe f n * stripe g n = stripe (fun k => ∑ i ∈ Finset.range n,
      offDiagonal f g n i k) (2*n) := by
  rw [stripe_series,stripe_sum,Finset.sum_mul]
  exact Finset.sum_congr rfl (fun i hi => (column_sum f g (Finset.mem_range.mp hi)).symm)

def dotNodes (w h : ℕ) := wordAt (w*h) 80

theorem nodes_product (f g : ℕ → ℕ)
    (hf : ∀ i < 81, f i ≤ 10000000) (hg : ∀ i < 81, g i ≤ 100000000000000000000) :
    dotNodes (stripe f 81) (stripe (fun i => g (80-i)) 81) =
    ∑ i ∈ Finset.range 81, f i*g i := by
  let θ := offDiagonal f (fun i => g (80-i)) 81
  have hh (k : ℕ) (_ : k ∈ Finset.range (2*81)) :
      (∑ i ∈ Finset.range 81, θ i k) < blockBase := by
    refine lt_of_le_of_lt (Finset.sum_le_sum (g:=fun _ => 10000000*100000000000000000000)
      (fun i hi => ?_)) ?_
    · unfold θ offDiagonal
      split
      · exact Nat.mul_le_mul (hf i (Finset.mem_range.mp hi)) (hg _ (by omega))
      exact Nat.zero_le _
    rw [Finset.sum_const,Finset.card_range,smul_eq_mul]
    decide
  rw [dotNodes,stripes_product]
  refine (stripe_read _ hh (by decide : 80 < 2*81)).trans ?_
  apply Finset.sum_congr rfl
  intro i hi
  have hh' := Finset.mem_range.mp hi
  simp [θ,offDiagonal,show i ≤ 80 by omega,show 80-i < 81 by omega,
    show 80-(80-i)=i by omega]

end Wits.Gaussian.V14.Geo
