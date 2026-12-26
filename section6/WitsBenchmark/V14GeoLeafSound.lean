/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14GeoLeaf
public import WitsBenchmark.V14GeoRowSound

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
variable {I J X Y : ℕ} {P R : ℕ → ℕ} {s : Record} {t' : Bill}

theorem product_digit (hp : p.σ=5) (hQ : TailOK) (hs : SheetVerified) (ht : Locks P)
    (h : Panel i j I J X Y) (ha : a+120 ∈ Icc (s.H:ℝ) s.A) (hb : b ∈ Icc (s.k:ℝ) s.K)
    (hc : rowTest P s = true) (hn : n < 81) :
    ((wordAt s.nodes n * costUnit (boxDensity i j I J n) n:ℕ):ℝ) ≤
      (tableBase:ℝ)*realPrice p X Y (certLine a b) n := by
  have h1 := row_sound hs ht ha hb hc hn
  have h2 := cost_floor (n:=n) hp hQ h
  have h3 := mul_le_mul h1 h2 (Nat.cast_nonneg _) (le_trans (by positivity) h1)
  unfold realPrice tableBase prec
  push_cast
  linarith only [h3]

theorem product_total (hp : p.σ=5) (hQ : TailOK) (hs : SheetVerified)
    (ht : Locks P) (hr : Matches R) (h : Panel i j I J X Y)
    (ha : a+120 ∈ Icc (s.H:ℝ) s.A) (hb : b ∈ Icc (s.k:ℝ) s.K)
    (hc : rowTest P s = true) (hv : billTest R t' = true)
    (hl : t'.lo = 4*i+j) (hu : t'.hi = r40 I J) :
    (dotNodes s.nodes t'.price:ℝ) ≤
      tableBase*(lowerTable p (rLeft X Y) (rRight X Y) (certLine a b)+0.0001) := by
  have hw := hc
  rw [rowTest,Bool.and_eq_true,decide_eq_true_eq] at hw
  obtain ⟨⟨hH,_,_,hw,hC⟩,_⟩ := hw
  have hf (n : ℕ) (hn : n < 81) : wordAt s.nodes n ≤ 10000000 :=
    (terminal_fit hw hH hC hn).trans ((Nat.pow_le_pow_left
      (by omega : 5*s.H+1000-(600+20*n) ≤ 3000) 2).trans (by decide))
  have hS := (unpack_word s.nodes 81).trans (Nat.mod_eq_of_lt hw.1)
  rw [billTest,decide_eq_true_eq,hl,hu] at hv
  have hg (n : ℕ) (_ : n < 81) : leafValue R (4*i+j) (r40 I J) n ≤ 100000000000000000000 :=
    min_le_left .. 
  have he := nodes_product _ _ hf hg
  rw [hS,← hv.2.2] at he
  rw [he,Nat.cast_sum]
  let f := realPrice p X Y (certLine a b)
  apply le_trans (b:=∑ i ∈ Finset.range 81, (tableBase:ℝ)*f i)
  · apply Finset.sum_le_sum
    intro n hn
    rw [leaf_density hr hv.1 hv.2.1 (Finset.mem_range.mp hn)]
    exact product_digit hp hQ hs ht h ha hb hc (Finset.mem_range.mp hn)
  rw [← Finset.mul_sum,Finset.sum_range_succ,Finset.sum_range_succ',add_comm _ (f 0)]
  exact le_of_eq (congrArg (fun z => (tableBase:ℝ) * z) (real_total p X Y (certLine a b)))

end Wits.Gaussian.V14.Geo
