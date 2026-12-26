/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14PhasePackDensity
public import WitsBenchmark.V14PhasePackLedger_M

@[expose] public section

-- V14PhasePackSlices
section
namespace Wits.Gaussian.V14.Phase
set_option maxRecDepth 12000
set_option maxHeartbeats 3000000
set_option exponentiation.threshold 3200


def sliceDen7 (a : RayRow → ℕ) (rows : List RayRow) :=
  (rows.map (fun p => a p * p.m)).sum

def mom7 (a : RayRow → ℕ) (rows : List RayRow) :=
  (rows.map (fun p => a p * p.m * (p.u+64*unit430).toNat)).sum

theorem slice7_eq (a : RayRow → ℕ) (rows : List RayRow) :
    (rows.map fun p => a p * tag7 p).sum =
      sliceDen7 a rows + unit896 * mom7 a rows := by
  induction rows with
  | nil => simp [sliceDen7,mom7]
  | cons p ps ih =>
    rw [List.map_cons,List.sum_cons,ih,tag7_eq]
    simp only [sliceDen7,mom7,List.map_cons,List.sum_cons]
    ring

theorem den7_bound {a : RayRow → ℕ} {rows : List RayRow} (hs : rows.length ≤ 648)
    (ha : ∀ p ∈ rows, a p ≤ full7) (hp : ∀ p ∈ rows, p.m ≤ full7) :
    sliceDen7 a rows < unit896 := by
  rw [sliceDen7,list7_map]
  have hb := summed_cap (s:=(Finset.univ : Finset (Fin rows.length)))
    (fun i _ => Nat.mul_le_mul (ha _ (List.get_mem rows i)) (hp _ (List.get_mem rows i)))
  rw [Finset.card_univ,Fintype.card_fin] at hb
  exact lt_of_le_of_lt (hb.trans (Nat.mul_le_mul_right _ hs)) (by decide +kernel)

def denRead7 (d : ℕ) := d % (1 <<< 896)
def momRead7 (d : ℕ) := d >>> 896

theorem read7_pair {a : RayRow → ℕ} {rows : List RayRow} {d : ℕ}
    (hd : d = (rows.map fun p => a p * tag7 p).sum)
    (hs : rows.length ≤ 648) (ha : ∀ p ∈ rows, a p ≤ full7)
    (hp : ∀ p ∈ rows, p.m ≤ full7) :
    denRead7 d = sliceDen7 a rows ∧ momRead7 d = mom7 a rows := by
  have hb := den7_bound hs ha hp
  rw [hd,slice7_eq,denRead7,momRead7,show 1 <<< 896 = unit896 by decide +kernel,
    Nat.shiftRight_eq_div_pow,show 2^896=unit896 from rfl,Nat.add_mul_mod_self_left,
    Nat.mod_eq_of_lt hb,Nat.add_mul_div_left _ _ (by decide +kernel : 0 < unit896),
    Nat.div_eq_of_lt hb,zero_add]
  exact ⟨rfl,rfl⟩

def measured7 (m : RayRow → ℤ) (p : RayRow) := m p * p.m
def weightedS7 (m : RayRow → ℤ) (p : RayRow) := measured7 m p * p.u

theorem cast7_pair {a : RayRow → ℕ} {rows : List RayRow} {d : ℕ} {m : RayRow → ℤ}
    (hd : d = (rows.map fun p => a p * tag7 p).sum)
    (hs : rows.length ≤ 648) (ha : ∀ p ∈ rows, a p ≤ full7)
    (hp : ∀ p ∈ rows, inDomain7 p = true)
    (he : ∀ p ∈ rows, (a p:ℤ) = m p) :
    (denRead7 d:ℤ) = (rows.map (measured7 m)).sum ∧
    (momRead7 d:ℤ) = (rows.map (weightedS7 m)).sum +
      64*unit430*(rows.map (measured7 m)).sum := by
  obtain ⟨h₁,h₂⟩ := read7_pair hd hs ha (fun p h => (domain7 (hp p h)).2.2.2.2)
  rw [h₁,h₂,sliceDen7,mom7,list7_map,list7_map,list7_map,list7_map,Nat.cast_sum,Nat.cast_sum,
    Finset.mul_sum,← Finset.sum_add_distrib]
  constructor
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [Nat.cast_mul,he _ (List.get_mem _ _),measured7]
  · refine Finset.sum_congr rfl fun i _ => ?_
    have hl := (domain7 (hp _ (List.get_mem rows i))).2.2.1
    rw [Nat.cast_mul,Nat.cast_mul,he _ (List.get_mem _ _),Int.toNat_of_nonneg (by omega),
      weightedS7,measured7]
    ring

end Wits.Gaussian.V14.Phase

end

-- V14PhasePackDigits
section
namespace Wits.Gaussian.V14.Phase
set_option maxRecDepth 2400
set_option maxHeartbeats 200000
set_option exponentiation.threshold 3200


def decode7 (d : ℕ) :=
  let v := cell7 d 0
  let h := receiverNode v
  (h,decide (0 < denRead7 v ∧ h ≤ hlimit))

def check7 : ℕ → ℕ → ℕ → ℕ → ℕ × ℕ × Bool
  | 0,_,_,_ => (0,0,false)
  | b+1,k,n,d =>
    if n == 1 then
      let g := decode7 d
      (receiverSymbol 1 g.1,receiverSymbol k g.1,g.2)
    else
      let l := n >>> 1
      let a := check7 b k l (take7 d l)
      let z := check7 b (k+l) (n-l) (drop7 d l)
      (z.1 + slide7 a.1 (n-l),z.2.1 + slide7 a.2.1 (n-l),a.2.2 && z.2.2)

def scanD7 (d : ℕ) := take7 (drop7 d 2004) 16201
def receiverCheck7 (d : ℕ) := check7 16 0 16201 (scanD7 d)

theorem read7_eq (x i : ℕ) : read7 x i = x / R7^i % R7 := by
  rw [read7,Nat.shiftRight_eq_div_pow,pow_mul]
  rfl

theorem drop7_eq (x n : ℕ) : drop7 x n = x / R7^n := by
  change x >>> (slot*n) = _
  rw [Nat.shiftRight_eq_div_pow,pow_mul]
  rfl

theorem take7_eq (x n : ℕ) : take7 x n = x % R7^n := by
  change x % slide7 1 n = _
  rw [slide7_eq,one_mul]

theorem read7_drop (x n i : ℕ) : read7 (drop7 x n) i = read7 x (n+i) := by
  rw [read7_eq,drop7_eq,Nat.div_div_eq_div_mul,read7_eq,pow_add]

theorem read7_take (x n i : ℕ) (hi : i < n) : read7 (take7 x n) i = read7 x i := by
  rw [read7_eq,take7_eq,read7_eq]
  have he : R7^n = R7^i*R7^(n-i) := by rw [← pow_add,Nat.add_sub_of_le hi.le]
  rw [he,Nat.mod_mul_right_div_self]
  exact Nat.mod_mod_of_dvd _ (dvd_pow_self _ (show n-i ≠ 0 by omega))

end Wits.Gaussian.V14.Phase

end
