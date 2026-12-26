/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.V14CP98Proof012Part00

@[expose] public section

/- V14FitPathAffineColumn -/
section

namespace Wits.Gaussian.V14.FitPath.Affine.Mix
open Pool
set_option maxHeartbeats 1200000
set_option Elab.async false
variable {y k i : ℕ}

theorem stride_eq : stride = Pool.base^1201 := by decide +kernel

theorem source_index (v : Bool) (hy : y ≤ 1200) (k : ℕ) :
    index v y k < 1203 ∧ physical v (index v y k) = y := by
  cases v <;> simp only [index,physical,first,second,if_true,Bool.false_eq_true,if_false] <;>
    split_ifs <;> omega

theorem physical_lt (v : Bool) (hi : i < 1203) : physical v i ≤ 1200 := by
  unfold physical first second
  split_ifs <;> omega

theorem low_bits (x : ℕ) (hi : i ≤ 1200) : read (x % stride) i = read x i := by
  rw [chunk,chunk,stride_eq,Nat.mod_mod_of_dvd _ (pow_dvd_pow Pool.base (show i+1 ≤ 1201 by omega))]

theorem doubled_low (x : ℕ) : x % stride < Pool.base^1201 := by
  rw [←stride_eq]; exact Nat.mod_lt _ (by decide +kernel)

theorem doubled_digit (x j : ℕ) : digit x j < Pool.base := Nat.mod_lt _ (Nat.two_pow_pos 64)

theorem doubled_same (x j : ℕ) : digit x j = read x j := rfl

theorem doubled_read (x j : ℕ) : read (digit x j) 0 = read x j := by
  rw [digits,pow_zero,Nat.div_one,Nat.mod_eq_of_lt (doubled_digit x j)]
  exact doubled_same x j

theorem doubled_near (v : Bool) (x : ℕ) (h : i ≤ 1200) :
    read (dup v x) i = read x (physical v i) := by
  unfold dup
  rw [Lane.prefix_word _ _ (show i < 1201 by omega),low_bits _ h,physical,if_neg (by omega),if_neg (by omega)]

theorem doubled_first (v : Bool) (x : ℕ) :
    read (dup v x) 1201 = read x (physical v 1201) := by
  unfold dup
  rw [Lane.suffix_word _ 0 (doubled_low x),physical,if_pos rfl,Lane.prefix_word _ _ Nat.zero_lt_one,doubled_read]

theorem doubled_second (v : Bool) (x : ℕ) :
    read (dup v x) 1202 = read x (physical v 1202) := by
  have hd : digit x (first v) < Pool.base^1 := by
    rw [pow_one]
    exact doubled_digit x _
  unfold dup
  rw [Lane.suffix_word _ 1 (doubled_low x),physical,if_neg (by decide),if_pos rfl,
    Lane.suffix_word _ 0 hd,doubled_read]

theorem doubled (v : Bool) (x : ℕ) (hi : i < 1203) :
    read (dup v x) i = read x (physical v i) := by
  rcases le_or_gt i 1200 with h|h
  · exact doubled_near v x h
  rcases show i=1201 ∨ i=1202 by omega with h|h
  · rw [h]
    exact doubled_first v x
  rw [h]
  exact doubled_second v x

theorem rear_read (x z : ℕ) (hi : i < 1203) :
    read (rear x z) i = if i ≤ 1200 then read x i else read z i := by
  have hx : x % stride < Pool.base^1201 := by rw [←stride_eq]; exact Nat.mod_lt _ (by decide +kernel)
  split
  next h => unfold rear;rw [Lane.prefix_word _ _ (show i < 1201 by omega),low_bits _ h]
  next h =>
    have ht : 1201 ≤ i := by omega
    obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le ht
    unfold rear
    rw [Lane.suffix_word _ _ hx,Lane.shift]

theorem flipped (v : Bool) (x : ℕ) (hy : y ≤ 1200) :
    read (if v then Lane.flip x else x) y = read x (turn v y) := by
  cases v
  · rfl
  rw [if_pos rfl,Lane.reverse _ hy,turn,if_pos rfl]

theorem zone_index (v : Bool) (hy : y ≤ 1200) (k : ℕ) :
    zone (turn v y) k = if index v y k ≤ 1200 then turn v (index v y k) else index v y k := by
  cases v <;> simp only [index,turn,zone,first,second,Bool.false_eq_true,if_true,if_false] <;>
    split_ifs <;> omega

theorem side_value (v f : Bool) (hy : y ≤ 1200) (k r : ℕ) :
    read (basis v f k) (index v y r) =
      if f != v then leftRaw (zone (turn v y) r) k else rightRaw (turn v y) k := by
  rw [basis]
  split
  · rw [rear_read _ _ (source_index v hy r).1,zone_index v hy]
    split
    next h => rw [flipped v _ h];rfl
    rfl
  rw [doubled _ _ (source_index v hy r).1,(source_index v hy r).2,flipped v _ hy]
  rfl

theorem basis_bound (v f : Bool) (hk : k < 51) (hi : i < 1203) :
    read (basis v f k) i ≤ 68719476735 := by
  rw [basis]
  split
  · rw [rear_read _ _ hi]
    split
    next hh =>
      rw [flipped v _ hh]
      exact left_bound hk (by unfold turn;split <;> omega)
    exact left_bound hk hi
  rw [doubled _ _ hi,flipped v _ (physical_lt _ hi)]
  exact right_bound hk (by have := physical_lt v hi;unfold turn;split <;> omega)

end Wits.Gaussian.V14.FitPath.Affine.Mix
end

/- V14FitPathAffineBook -/
section

namespace Wits.Gaussian.V14.FitPath.Affine.Mix
open Pool
set_option maxHeartbeats 1100000
set_option Elab.async false
variable {i j a b c k n m x y : ℕ}

def Entry (i x k a : ℕ) := Law x k (read x) ∧ read x i = a

theorem Law.entry {f : ℕ → ℕ} (h : Law x k f) (hi : i < 1203) :
    Entry i x k (f i) :=
  ⟨fun j hj => ⟨rfl,by rw [(h j hj).1];exact (h j hj).2⟩,(h i hi).1⟩

theorem Entry.plus (h : Entry i x k a) (d : Entry i y n b) (hi : i < 1203)
    (hs : k+n < Pool.base) : Entry i (x+y) (k+n) (a+b) := by
  rw [←h.2,←d.2]
  exact (h.1.add d.1 hs).entry hi

theorem Entry.raised (h : Entry i x k a) (hm : k ≤ m) : Entry i x m a :=
  ⟨h.1.boost hm,h.2⟩

theorem Entry.times (h : Entry i x k a) (hi : i < 1203)
    (hn : n ≤ b) (hs : b*k < Pool.base) : Entry i (n*x) (b*k) (n*a) := by
  rw [←h.2]
  have hit := Nat.mul_le_mul_right k hn
  exact ((h.1.mul n (lt_of_le_of_lt hit hs)).entry hi).raised hit

theorem Entry.look (h : Entry (n+i) x k a) (hi : n+i < 1203) :
    Entry i (Mix.look x n) k a := by
  have hh := (h.1.low n).entry (show i < 1203 by omega)
  rw [if_pos hi,h.2] at hh
  exact hh

theorem Entry.limit (h : Lane.limit x k = true) (hk : k < 2^63) (hi : i < 1203) :
    Entry i x k (read x i) := (Law.limit h hk).entry hi

theorem Entry.scalar (hn : n ≤ k) (hk : k < Pool.base) (hi : i < 1203) :
    Entry i (n*Lane.ones) k n :=
  ((Law.const n (lt_of_le_of_lt hn hk)).boost hn).entry hi

theorem deckEntry (h : deckList n m = true) (hi : i < m) :
    digit (cacheOwn n) i = ownAt i n := by
  induction m with
  | zero => omega
  | succ m ih =>
    rw [deckList,Bool.and_eq_true,beq_iff_eq] at h
    by_cases he : i=m
    · rw [he];exact h.1
    exact ih h.2 (by omega)

theorem cache_own (h : deckTest n = true) (hi : i < 1201) :
    Entry i (cacheOwn n) 68719476735 (ownAt i n) := by
  simp only [deckTest,Bool.and_eq_true] at h
  have he : read (cacheOwn n) i = ownAt i n := deckEntry h.2 hi
  rw [←he]
  exact (Entry.limit h.1.1.2 (by decide) (by omega)).raised (by decide)

theorem cache_rev (h : deckTest n = true) (hi : i < 1201) :
    Entry i (cacheRev n) 68719476735 (coarseRaw (1200-i) n) := by
  simp only [deckTest,Bool.and_eq_true,beq_iff_eq] at h
  refine ⟨Law.limit h.1.2 (by decide),?_⟩
  rw [h.1.1.1,Lane.reverse _ (by omega)]
  rfl

theorem cache_direct (hn : n < 19) (_hi : i < 1203) :
    Entry i (coarsePage n) 68719476735 (coarseRaw i n) :=
  ⟨fun _ hj => ⟨rfl,coarse_bound hn hj⟩,rfl⟩

theorem mark_cost (v : Bool) (hs : n < 200) (hi : i < 1203) :
    Entry i (if v then tollWord n else 0) 17000000000 (if v then toll i (i+n) else 0) := by
  cases v
  · exact Law.zero.entry hi
  exact (toll_law hs).entry hi

end Wits.Gaussian.V14.FitPath.Affine.Mix
end

/- V14FitPathAffineCash -/
section
namespace Wits.Gaussian.V14.FitPath.Affine.Mix
open Local Local.Numbers Local.Route Local.Table Local.Chain Local.Location Local.Marked Pool
set_option maxHeartbeats 4000000
set_option maxRecDepth 3400
set_option Elab.async false
variable {x y l t : ℕ}

def bid (b : Bool) : ℕ := if b then 45000000 else 35000000
def cum (b : Bool) (n : ℕ) := ∑ i ∈ Finset.range n, pay (pw i) (bid b)

theorem starting : ∀ b : Bool, read (funds b) 0 = pay (pw 0) (bid b) := by decide +kernel

def fees (b : Bool) (i : ℕ) :=
  read (funds b) (i+1) = read (funds b) i + pay (read tape (i+1)) (bid b)

theorem billed : ∀ b : Bool, ∀ i : Fin 1200, fees b i.val := by unfold fees;decide +kernel

theorem cumulative (b : Bool) (hx : x ≤ 1200) :
    read (funds b) x = cum b (x+1) := by
  induction x with
  | zero => simpa [cum] using starting b
  | succ n ih =>
    have hh := billed b ⟨n,by omega⟩
    have hp := Duplex.wire ⟨n+1,by omega⟩
    dsimp only [fees] at hh
    dsimp only at hp
    rw [hh,hp,ih (by omega),cum,cum,Finset.sum_range_succ _ (n+1)]

theorem paid (hx : x ≤ 1200) : read (funds false) x = prior x :=
  cumulative false hx

theorem split (b : Bool) (hy : 102 ≤ y) (hl : l < 51) :
    free b y l + cum b (y-89) = cum b (y-(l+38)) + cum false (y-89) := by
  have hd : Disjoint (Finset.range (y-89)) (Finset.Ico (y-89) (y-(l+38))) := by
    rw [Finset.disjoint_left]
    intro i hi hh
    rw [Finset.mem_range] at hi
    rw [Finset.mem_Ico] at hh
    omega
  have he : Finset.range (y-(l+38)) = Finset.range (y-89) ∪ Finset.Ico (y-89) (y-(l+38)) := by
    ext i
    simp only [Finset.mem_range,Finset.mem_union,Finset.mem_Ico]
    omega
  have ha : (∑ i ∈ Finset.range (y-89), base b y i) = cum false (y-89) := by
    refine Finset.sum_congr rfl ?_
    intro i hi
    rw [Finset.mem_range] at hi
    rw [base,limit,if_neg (by omega)]
    rfl
  have hb : (∑ i ∈ Finset.Ico (y-89) (y-(l+38)), base b y i) =
      ∑ i ∈ Finset.Ico (y-89) (y-(l+38)), pay (pw i) (bid b) := by
    refine Finset.sum_congr rfl ?_
    intro i hi
    rw [Finset.mem_Ico] at hi
    simp only [base,limit,bid,show y ≤ i+89 by omega,and_true]
  rw [free,cum,cum,he,Finset.sum_union hd,Finset.sum_union hd,ha,hb]
  unfold cum
  omega

theorem expense (b : Bool) (hy : 102 ≤ y) (hu : y ≤ 1200) (hl : l < 51) :
    free b y l + read (funds b) (y-90) =
    read (funds b) (y-l-39) + read (funds false) (y-90) := by
  rw [cumulative b (by omega),cumulative b (by omega),cumulative false (by omega),
    show y-90+1=y-89 by omega,show y-l-39+1=y-(l+38) by omega]
  exact split b hy hl

end Wits.Gaussian.V14.FitPath.Affine.Mix
end

/- V14ChainGallopStatic -/
section

namespace Wits.Gaussian.V14.FitPath.Affine
open Local Local.Numbers Local.Route Local.Table Local.Chain Local.Location Local.Marked
set_option maxHeartbeats 4000000
set_option maxRecDepth 7000
set_option Elab.async false
namespace Gallop
open Local.Chain.Envelope Pool
variable {i k : Fin 1201} {l r : Fin 51} {u v : Vertex}

theorem left_read (l : Fin 51) (i : Fin 1201) :
    read (leftMass l.val) i.val =
      pointMass ((i.val:ℤ)-600) + (sumAt true (fun _ => 1) (38+l.val) i.val +
        sumAt true coeff (38+l.val) i.val / 2^31) := by
  rw [leftMass,Lane.add _ (by omega),station,lump_read _ (by omega) (by omega)]
  intro n hn
  rw [station,lump_read _ (by omega) hn]
  have h0 := point_max ((n:ℤ)-600)
  have h1 := sum_cap (a:=1) true (fun _ => 1) (by omega : 38+l.val ≤ 88) (by intros;(try dsimp only);decide) n
  have h2 := sum_cap true coeff (by omega : 38+l.val ≤ 88) coeff_max n
  unfold base
  omega

theorem right_read (r : Fin 51) (i : Fin 1201) :
    read (rightMass r.val) i.val =
      sumAt false (fun _ => 1) (38+r.val) i.val +
        sumAt false coeff (38+r.val) i.val / 2^31 :=
  lump_read _ (by omega) (by omega)

theorem abs_side (b : Bool) (d : ℕ) : (side b d).natAbs = d := by
  cases b <;> simp [side]

theorem static_mass (i : Fin 1201) (l r : Fin 51) :
    read (leftMass l.val) i.val + read (rightMass r.val) i.val ≤ massKey (greenAt i l r) := by
  let S := Finset.Icc (-((38+l.val:ℕ):ℤ)) ((38+r.val:ℕ):ℤ)
  let N := origin pointMass ((i.val:ℤ)-600)
  have h : massKey (greenAt i l r) = computeMass S N := by
    simp only [massKey,greenAt,coord,stateWeight,S,N,Nat.cast_add,Nat.cast_ofNat,add_comm]
  have hi := sufficient S N
  have hj : zMass S N =
      pointMass ((i.val:ℤ)-600) + sumAt true (fun _ => 1) (38+l.val) i.val +
        sumAt false (fun _ => 1) (38+r.val) i.val := by
    rw [zMass,partition N]
    simp only [N,origin,sumAt,one_mul,add_zero]
  have hk : (∑ z ∈ S, coeff z.natAbs * N z) =
      sumAt true coeff (38+l.val) i.val + sumAt false coeff (38+r.val) i.val := by
    rw [partition (fun z => coeff z.natAbs * N z)]
    simp only [N,origin,sumAt,abs_side,Int.natAbs_zero,show coeff 0=0 by decide,zero_mul,zero_add]
  rw [hk,hj] at hi
  rw [h,computeMass,hj,left_read,right_read]
  omega

end Gallop
end Wits.Gaussian.V14.FitPath.Affine
end

/- V14FitPathAffineSupport -/
section

namespace Wits.Gaussian.V14.FitPath.Affine.Mix
open Pool
set_option maxHeartbeats 1250000
set_option Elab.async false
variable {x y i j k c : ℕ}

theorem pulse (j i : ℕ) :
    read (1099511627776 <<< (64*j)) i = if i=j then 1099511627776 else 0 := by
  rcases lt_or_ge i j with h|h
  · rw [Lane.blank _ h,if_neg h.ne]
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le h
  rw [Lane.lift]
  rcases Nat.eq_zero_or_pos d with hd|hd
  · subst d
    rw [Nat.add_zero,if_pos rfl]
    decide
  rw [if_neg (by omega),digits,Nat.div_eq_of_lt
    (lt_of_lt_of_le (by decide : 1099511627776 < Pool.base^1)
      (Nat.pow_le_pow_right (by decide) hd)),Nat.zero_mod]

theorem extra_eq (v f : Bool) (k : ℕ) (hi : i < 1203) :
    read (extra v f k) i = if f != v then 0 else
    (if i=(if k<42 then 1201 else first v) then 1099511627776 else 0) +
    (if i=(if k<40 then 1202 else second v) then 1099511627776 else 0) := by
  rw [extra]
  split
  · simp [Pool.read]
  rw [Lane.add _ hi,pulse,pulse]
  intro j _
  rw [pulse,pulse]
  split_ifs <;> decide

theorem extra_zero (v f : Bool) (k : ℕ) (hy : y ≤ 1200) (r : ℕ) (hk : f=v → k=r) :
    read (extra v f k) (index v y r) = 0 := by
  rw [extra_eq v f k (source_index v hy r).1]
  by_cases h : f=v
  · subst f
    specialize hk rfl
    subst k
    cases v <;> simp only [first,second,index,Bool.false_eq_true,if_true,if_false,bne_self_eq_false] <;>
      split_ifs <;> omega
  simp [h]

theorem extra_bound (v f : Bool) (k : ℕ) (hi : i < 1203) :
    read (extra v f k) i ≤ 2199023255552 := by
  rw [extra_eq v f k hi]
  split_ifs <;> decide

theorem actual_bound (v f : Bool) (hk : k < 51) (hi : i < 1203) :
    read (actual v f k) i ≤ 4500000000 := by
  unfold actual
  split
  · simp [Pool.read]
  split
  · rcases le_or_gt i 1200 with ht|ht
    · rw [Lane.reverse _ ht]
      exact Ends.bound_cost hk (by omega)
    rw [Lane.void _ ht]
    decide
  exact Ends.bound_cost hk hi

theorem reserves : ∀ b : Bool, Lane.limit (funds b) 45000000000 = true := by decide +kernel

theorem supply_eq (b f : Bool) (k : ℕ) (hi : i < 1203) :
    read (supply b f k) i = if f then read (funds b) (i-k-39) else 0 := by
  rw [supply]
  split
  · rcases lt_or_ge i (k+39) with h|h
    · rw [Lane.blank _ h,show i-k-39=0 by omega]
      cases b <;> decide +kernel
    obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le h
    rw [Lane.lift,show k+39+d-k-39=d by omega]
  simp [Pool.read]

theorem supply_bound (b f : Bool) (k : ℕ) (hi : i < 1203) :
    read (supply b f k) i ≤ 45000000000 := by
  rw [supply_eq _ _ _ hi]
  split
  · exact Lane.bound (by decide) (reserves b) (by omega)
  decide

theorem source_cap (f : Bool) (hk : k < 51) (hi : i < 1203) :
    read (source f k) i ≤ 32000000000 := by
  rw [source]
  split
  · exact Lane.bound (by decide) (Gallop.left_cap ⟨k,hk⟩) hi
  exact Lane.bound (by decide) (Gallop.right_cap ⟨k,hk⟩) hi

theorem gain_eq (f : Bool) (hk : k < 51) (hc : c < 16777216) (hi : i < 1203) :
    read (gain c f k) i = (c*2^31/10^8)*read (source f k) i / 2^31 := by
  rw [gain,Lane.divide _ (by decide) hi,Lane.mul _ hi]
  intro n hn
  exact lt_of_le_of_lt (Nat.mul_le_mul
    (Nat.div_le_div_right (Nat.mul_le_mul_right _ hc.le)) (source_cap f hk hn)) (by decide)

theorem gain_bound (c k : ℕ) (f : Bool) (hi : i < 1203) :
    read (gain c f k) i ≤ 8589934592 := by
  rw [gain,Lane.divide _ (by decide) hi]
  have hh (x : ℕ) : read x i < Pool.base := Nat.mod_lt _ (by decide)
  exact Nat.div_le_div_right (hh _).le

end Wits.Gaussian.V14.FitPath.Affine.Mix
end

/- V14FitPathAffineControl -/
section
namespace Wits.Gaussian.V14.FitPath.Affine.Mix
open Pool
set_option maxHeartbeats 1000000
set_option Elab.async false
variable {y k i c s : ℕ} {v b f : Bool}

def cash (v b f : Bool) (c k : ℕ) :=
  gain c f k + supply b f k + actual v f k

theorem cash_eq (v b f : Bool) (c : ℕ) (hk : k < 51) (hi : i < 1203) :
    read (cash v b f c k) i =
      read (gain c f k) i + read (supply b f k) i + read (actual v f k) i := by
  have h₁ (j : ℕ) (hj : j < 1203) :
      read (gain c f k) j + read (supply b f k) j < Pool.base :=
    lt_of_le_of_lt (Nat.add_le_add (gain_bound c k f hj) (supply_bound b f k hj)) (by decide)
  have h₂ (j : ℕ) (hj : j < 1203) :
      read (gain c f k + supply b f k) j + read (actual v f k) j < Pool.base := by
    rw [Lane.add h₁ hj]
    exact lt_of_le_of_lt (Nat.add_le_add (Nat.add_le_add (gain_bound c k f hj)
      (supply_bound b f k hj)) (actual_bound v f hk hj)) (by decide)
  rw [cash,Lane.add h₂ hi,Lane.add h₁ hi]

theorem cash_bound (v b f : Bool) (c : ℕ) (hk : k < 51) (hi : i < 1203) :
    read (dup v (cash v b f c k)) i ≤ 60000000000 := by
  have hj : physical v i < 1203 := (physical_lt v hi).trans_lt (by decide)
  rw [doubled _ _ hi,cash_eq _ _ _ _ hk hj]
  exact le_trans (Nat.add_le_add (Nat.add_le_add (gain_bound c k f hj)
    (supply_bound b f k hj)) (actual_bound v f hk hj)) (by decide)

def credit (v f : Bool) (k : ℕ) := if v then basis v f k else 2*bias*Lane.ones

theorem credit_bound (v f : Bool) (hk : k < 51) (hi : i < 1203) :
    read (credit v f k) i ≤ 68719476736 := by
  rw [credit]
  split
  · exact (basis_bound v f hk hi).trans (by decide)
  rw [Lane.same (by decide) hi]
  decide

theorem minus_bound (v f : Bool) (hk : k < 51) (hi : i < 1203) :
    read (minus v f k) i ≤ 68719476736 := by
  rw [minus]
  split
  · simp [Pool.read]
  exact (basis_bound v f hk hi).trans (by decide)

theorem plus_eq (v b f : Bool) (c : ℕ) (hk : k < 51) (hi : i < 1203) :
    read (plus v b f c k) i = read (dup v (cash v b f c k)) i + read (credit v f k) i +
      read (extra v f k) i := by
  have h₁ (j : ℕ) (hj : j < 1203) :
      read (dup v (cash v b f c k)) j + read (credit v f k) j < Pool.base :=
    lt_of_le_of_lt (Nat.add_le_add (cash_bound v b f c hk hj) (credit_bound v f hk hj)) (by decide)
  have h₂ (j : ℕ) (hj : j < 1203) :
      read (dup v (cash v b f c k)+credit v f k) j + read (extra v f k) j < Pool.base := by
    rw [Lane.add h₁ hj]
    exact lt_of_le_of_lt (Nat.add_le_add (Nat.add_le_add (cash_bound v b f c hk hj)
      (credit_bound v f hk hj)) (extra_bound v f k hj)) (by decide)
  exact (Lane.add h₂ hi).trans (congrArg (· + read (extra v f k) i) (Lane.add h₁ hi))

theorem checked (hk : k < 51) (hs : Lane.limit s 140000000000 = true)
    (ht : control v b f c s k = true) (hi : i < 1203) :
    read s i + read (minus v f k) i ≤ read (plus v b f c k) i := by
  have hx (j : ℕ) (hj : j < 1203) : read (plus v b f c k) j < Lane.top := by
    rw [plus_eq _ _ _ _ hk hj]
    exact lt_of_le_of_lt (Nat.add_le_add (Nat.add_le_add (cash_bound v b f c hk hj)
      (credit_bound v f hk hj)) (extra_bound v f k hj)) (by decide)
  have hy (j : ℕ) (hj : j < 1203) : read s j + read (minus v f k) j < Lane.top :=
    lt_of_le_of_lt (Nat.add_le_add (Lane.bound (by decide) hs hj) (minus_bound v f hk hj))
      (by decide)
  have hz (j : ℕ) (hj : j < 1203) : read s j + read (minus v f k) j < Pool.base :=
    (hy _ hj).trans (by decide)
  rw [← Lane.add hz hi]
  exact Lane.ordered hx (by intro j hj;rw [Lane.add hz hj];exact hy _ hj) ht hi

end Wits.Gaussian.V14.FitPath.Affine.Mix
end
