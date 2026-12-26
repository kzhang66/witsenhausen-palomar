/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.V14CP98Proof006_T
public import WitsBenchmark.V14CP98Pure049_F

@[expose] public section

/- V14FitPathAffineMixed -/
section

namespace Wits.Gaussian.V14.FitPath.Affine.Mix
open Local Local.Route Local.Table Local.Chain Local.Location Local.Marked
set_option maxHeartbeats 1300000
set_option Elab.async false
variable {u v : Vertex} {x y : Fin 1201} {t : Fin 19} {l r : Fin 51}

def Mark (x y : ℤ) := max
  (max (if x ≤ 100 ∧ -100 ≤ y then (16800307992:ℤ) else 0)
       (if x ≤ 130 ∧ -130 ≤ y then (16698930006:ℤ) else 0))
  (max (if 130 ≤ -y ∧ -y ≤ 163 ∧ y-x ≤ 145 then (16722773451:ℤ) else 0)
       (if 163 ≤ -y ∧ -y ≤ 200 ∧ y-x ≤ 140 then (16715569584:ℤ) else 0))

theorem marks (hu : ¬green u) (hv : green v) :
    edgeTarget u v ≤ Mark (coord u) (coord v) ∧
    edgeTarget (mirror v) (mirror u) = Mark (coord u) (coord v) := by
  have h₁ : green (mirror v) := by
    obtain ⟨l,r,hr⟩ := hv
    exact ⟨r,l,by simp only [mirror,hr,reverseState]⟩
  have h₂ : ¬green (mirror u) := by
    simp only [green,mirror]
    cases hu' : u.kind with
    | fine l r => exact (hu ⟨l,r,hu'⟩).elim
    | coarse t => simp [reverseState]
  constructor
  · simp only [edgeTarget,gate,outerA,outerB,central,extended,hu,false_and,
      if_false,Mark]
    exact max_le_max le_rfl (max_le_max (by split <;> decide) (by split <;> decide))
  simp only [edgeTarget,gate,outerA,outerB,central,extended,h₁,h₂,true_and,
    if_false,mirror_at,Mark,neg_sub_neg]
  simp only [Nat.cast_ofNat,show (-coord v ≤ 100 ∧ -100 ≤ -coord u) ↔ (coord u ≤ 100 ∧ -100 ≤ coord v) by omega,
      show (-coord v ≤ 130 ∧ -130 ≤ -coord u) ↔ (coord u ≤ 130 ∧ -130 ≤ coord v) by omega]

def Need (u v : Vertex) := max (potential v - (vertexPay v:ℤ) - potential u)
    (max (potential (mirror u) - (vertexPay u:ℤ) - potential (mirror v))
      (Mark (coord u) (coord v) - potential u - potential (mirror v)))

theorem paired (hu : ¬ green u) (hv : green v) :
    Need u v ≤ (shortFee u v:ℤ) ↔
      smallTest potential u v ∧ smallTest potential (mirror v) (mirror u) := by
  obtain ⟨h₁,h₂⟩ := marks hu hv
  simp only [Need,smallTest,complement,redCost,mirror_twice,vertex_flip,short_flip,h₂]
  omega

def Legal (x y : Fin 1201) (t : Fin 19) :=
  102 ≤ y.val-x.val ∧ y.val-x.val < 200 ∧
    Cutoff.cutoff (y.val-x.val) ≤ 1000000*(33+t.val)

theorem licensed (he : legal (redAt x t) (greenAt y l r))
    (hs : coord (greenAt y l r)-coord (redAt x t) < 200) : Legal x y t := by
  have hd := he.1
  have hc := (he.2 hs).1
  simp only [redAt,greenAt,coord] at hd hs hc
  change Cutoff.cutoff _ ≤ 1000000*(17+t.val+16) at hc
  rw [show ((y.val:ℤ)-600-((x.val:ℤ)-600)).toNat=y.val-x.val by omega,
      show 17+t.val+16=33+t.val by omega] at hc
  exact ⟨(FitPath.Mix.licensed (s:=y.val-x.val) t (by omega) (by omega) hc).1,by omega,hc⟩

def Checks := ∀ (x y : Fin 1201) (t : Fin 19), Legal x y t → ∀ l r : Fin 51,
  Need (redAt x t) (greenAt y l r) ≤ (dgFee (redAt x t) (greenAt y l r) t:ℤ)

theorem sufficient (h : Checks) (he : legal u v) (hs : coord v-coord u < 200)
    (hu : ¬ green u) (hv : green v) :
    smallTest potential u v ∧ smallTest potential (mirror v) (mirror u) := by
  apply (paired hu hv).mp
  rcases v with ⟨y,k⟩
  obtain ⟨l,r,rfl⟩ : ∃ l r, k = .fine l r := hv
  rcases u with ⟨x,k⟩
  cases k with
  | fine a b => exact (hu ⟨a,b,rfl⟩).elim
  | coarse t => exact h x y t (licensed (l:=l) (r:=r) he hs) l r

theorem both (h : Checks) : DG ∧ GD := by
  constructor
  · intro u v he hs hu hv
    exact (sufficient h he hs hu hv).1
  intro u v he hs hu hv
  have hm : green (mirror u) := by
    obtain ⟨l,r,hr⟩ := hu
    exact ⟨r,l,by simp only [mirror,hr,reverseState]⟩
  have hn : ¬green (mirror v) := by
    simp only [green,mirror]
    cases hv' : v.kind with
    | fine l r => exact (hv ⟨l,r,hv'⟩).elim
    | coarse t => simp [reverseState]
  have hh := (sufficient h (legal_mirror he) (by rw [mirror_at,mirror_at];omega) hn hm).2
  rwa [mirror_twice,mirror_twice] at hh

end Wits.Gaussian.V14.FitPath.Affine.Mix
end

/- V14FitPathDiagonal -/
section

namespace Wits.Gaussian.V14.FitPath.Diagonal
open Local Local.Numbers Local.Table
set_option maxHeartbeats 800000
set_option Elab.async false
variable {s i a : ℕ}

theorem switch (x y z : ℕ) : Table.cell x y 256 256 z = Table.cell y x 256 256 z := by
  unfold Table.cell
  rw [show x*(256*256)+256*256*y=y*(256*256)+256*256*x by ring]

theorem reflect_raw (s : ℕ) (hi : i < 4200) : raw s 256 (4200-1-i) = raw s 256 i := by
  simp only [raw,cellPay,denB,Bool.false_eq_true,if_false,reverse_factor s hi,
    show 4200-1-(4200-1-i)=i by omega]
  exact switch _ _ _

theorem bisect (f : ℕ → ℕ) (h : ∀ i < 4200, f (4200-1-i) = f i) :
    (∑ i ∈ Finset.range 4200, f i) = 2*run f 2100 := by
  have hh : (∑ i ∈ Finset.range 2100, f (2100+i)) =
      ∑ i ∈ Finset.range 2100, f i := by
    refine Finset.sum_bij (fun i _ => 2100-1-i) ?_ ?_ ?_ ?_
    · intro i hi; rw [Finset.mem_range] at hi ⊢; (try dsimp only); omega
    · intro i hi k hk; rw [Finset.mem_range] at hi hk; (try dsimp only); omega
    · intro i hi; rw [Finset.mem_range] at hi
      refine ⟨2100-1-i,Finset.mem_range.mpr (by omega),?_⟩
      (try dsimp only); omega
    intro i hi
    rw [Finset.mem_range] at hi
    try dsimp only
    rw [show 2100-1-i=4200-1-(2100+i) by omega, h _ (by omega)]
  rw [show 4200=2100+2100 by decide,Finset.sum_range_add,hh,run_eq,two_mul]

theorem diagonal_half (s : ℕ) : rawSum s 256 = 2*run (raw s 256) 2100 :=
  bisect _ (fun _ hi => reflect_raw s hi)

end Wits.Gaussian.V14.FitPath.Diagonal
end

/- V14FitPathDiagonalHalf -/
section
namespace Wits.Gaussian.V14.FitPath.Diagonal
open Local Local.Numbers Local.Table
set_option maxHeartbeats 800000
set_option Elab.async false
variable {s i a : ℕ}

theorem lower_half (hs : 88 ≤ s) (hS : s ≤ 200) {n : ℕ} (hn : n ≤ 300) :
    7*Bare.total s n ≤ run (raw s 256) (7*n) := by
  induction n with
  | zero => simp [Bare.total,run]
  | succ n ih =>
    specialize ih (by omega)
    have h (k : ℕ) (hk : k < 7) : Bare.reduced s n ≤ raw s 256 (7*n+k) :=
      lower_cell hs hS (by omega) (by omega) (by omega)
    have h0 := h 0 (by decide)
    rw [Nat.add_zero] at h0
    have h1 := h 1 (by decide)
    have h2 := h 2 (by decide)
    have h3 := h 3 (by decide)
    have h4 := h 4 (by decide)
    have h5 := h 5 (by decide)
    have h6 := h 6 (by decide)
    rw [Bare.total,show 7*(n+1)=7*n+7 by omega,run,run,run,run,run,run,run]
    omega

theorem price (hs : 88 ≤ s) (hS : s ≤ 200) (h : Bare.passes s a = true) :
    74752*a+1 ≤ intGrid s 256 := by
  have hh : 14*Bare.total s 300 ≤ rawSum s 256 := by
    rw [diagonal_half]
    have hl := lower_half hs hS (n:=300) (le_refl _)
    rw [show 7*300=2100 by decide] at hl
    exact le_trans (le_of_eq (by ring)) (Nat.mul_le_mul_left 2 hl)
  rw [Bare.passes,decide_eq_true_eq] at h
  change 74752*a+1 ≤ pref s * rawSum s 256 / denominator 4200
  rw [Nat.le_div_iff_mul_le (den_positive (by decide : 0 < 4200))]
  exact (show (74752*a+1)*denominator 4200 ≤ pref s*(14*Bare.total s 300) from h).trans
    (Nat.mul_le_mul_left _ hh)

end Wits.Gaussian.V14.FitPath.Diagonal
end

/- V14FitPathDiagonalBill -/
section

namespace Wits.Gaussian.V14.FitPath.Diagonal
open Local Local.Route Local.Table Local.Chain Local.Chain.Envelope Local.Location Local.Marked
set_option maxHeartbeats 2200000
set_option Elab.async false
variable {s i j : ℕ} {u v : Vertex}

theorem numerical (hs : 119 ≤ s) (hS : s ≤ 138) : 74752*Bare.coupon s+1 ≤ intGrid s 256 := by
  apply price (by omega) (by omega)
  interval_cases s
  · exact Bare.s119
  · exact Bare.s120
  · exact Bare.s121
  · exact Bare.s122
  · exact Bare.s123
  · exact Bare.s124
  · exact Bare.s125
  · exact Bare.s126
  · exact Bare.s127
  · exact Bare.s128
  · exact Bare.s129
  · exact Bare.s130
  · exact Bare.s131
  · exact Bare.s132
  · exact Bare.s133
  · exact Bare.s134
  · exact Bare.s135
  · exact Bare.s136
  · exact Bare.s137
  · exact Bare.s138

theorem standard (hu : green u) (hv : green v) :
    Collar.overlapBill u v ≤ baseline (betweenSet u v) 45000000 := by
  obtain ⟨_,_,hu⟩ := hu
  obtain ⟨_,_,hv⟩ := hv
  simp only [Collar.overlapBill,Collar.piece,hu,hv,min_self,baseline,Route.pay]
  apply (Nat.le_div_iff_mul_le (by decide : 0 < 10^8)).mpr
  rw [zMass, Finset.sum_mul, Finset.sum_mul]
  exact Finset.sum_le_sum (fun k _ =>
    (Nat.div_mul_le_self _ _).trans (Nat.mul_le_mul_left _ (by decide)))

theorem reserved (hu : green u) (W : Finset ℤ) :
    Collar.extraBill u W ≤ massKey u * 1450000 / 10^8 := by
  obtain ⟨_,_,hh⟩ := hu
  rw [Collar.extraBill,hh]
  exact min_le_left _ _

end Wits.Gaussian.V14.FitPath.Diagonal
end

/- V14FitPathDiagonalTarget -/
section

namespace Wits.Gaussian.V14.FitPath.Diagonal
open Local Local.Route Local.Table Local.Chain Local.Chain.Envelope Local.Location Local.Marked
set_option maxHeartbeats 2500000
set_option Elab.async false
variable {s i j : ℕ} {u v : Vertex}

theorem costs (hu : green u) (hv : green v) (hx : coord u ≤ 0)
    (hd : coord v - coord u ≤ 138) : edgeTarget u v ≤ 16713461007 := by
  have hc : coord v-coord u ≤ central.i := hd.trans (by decide)
  have he : coord v-coord u ≤ extended.i := hd.trans (by decide)
  have ha : outerA u v = 0 := by unfold outerA;split <;> omega
  have hb : outerB u v = 0 := by unfold outerB;split <;> omega
  rw [edgeTarget,ha,hb,gate,gate]
  simp only [if_pos (And.intro hu hv),Marked.Band.floor,if_pos hc,if_pos he,Int.floor_natCast]
  split_ifs <;> exact (by decide)

theorem reversed_green (hu : green u) : green (mirror u) := by
  obtain ⟨l,r,h⟩ := hu
  exact ⟨r,l,by simp [mirror,h,reverseState]⟩

theorem both (hu : green u) (hv : green v) (hx : coord u ≤ 0) (hy : 0 ≤ coord v)
    (hd : coord v - coord u ≤ 138) : bothTargets u v ≤ 16713461007 :=
  max_le (costs hu hv hx hd) (costs (reversed_green hv) (reversed_green hu)
    (by rw [mirror_at];omega) (by rw [mirror_at,mirror_at];omega))

end Wits.Gaussian.V14.FitPath.Diagonal
end

/- V14FitPathDiagonalFinish -/
section

namespace Wits.Gaussian.V14.FitPath.Diagonal
open Local Local.Route Local.Table Local.Chain Local.Chain.Envelope Local.Location Local.Marked
set_option maxHeartbeats 2500000
set_option Elab.async false
variable {s i j : ℕ} {u v : Vertex}

/-- A pair of coordinates on the nonpositive-midpoint side of the reflection
    cut. Both exterior cell counts and every legal pair of interior counts
    are covered by the same diagonal inequality. -/
def accounts (u v : Vertex) :=
  green u ∧ green v ∧ ∃ s t : ℕ, 119 ≤ s ∧ s ≤ 138 ∧ coord v - coord u = s ∧
    t < Bare.width s ∧ coord u = -(↑((s+1)/2:ℕ):ℤ) - t

def leftover :=
  ∀ u v, legal u v → coord v - coord u < 200 → coord u + coord v ≤ 0 →
    (green u ∨ green v ∨ (coord v - coord u < 198 ∧ ¬Envelope.Red.qualifies (coord u) (coord v))) →
    (coord v - coord u < 179 ∨ ¬Collar.funded (Collar.full u v) (coord u) (coord v)) →
    label u + label (mirror v) < bothTargets u v → ¬accounts u v →
    bothTargets u v ≤ label u + (shortFee u v : ℤ) + label (mirror v)

end Wits.Gaussian.V14.FitPath.Diagonal
end

/- V14FitPathWedgeDue -/
section

noncomputable section
namespace Wits.Gaussian.V14.FitPath.Wedge
open Local Local.Route Local.Table Local.Chain Local.Chain.Envelope Local.Location Local.Marked
set_option maxHeartbeats 2500000
set_option Elab.async false

def due (S : Finset ℤ) (t : Fin 6) := ∑ k ∈ S, pay (pointMass k) (demand t)
structure Earliest (v : Vertex) (S : Finset ℤ) (t : Fin 6) : Prop where
  type : green v
  left : coord v ≤ -412
  side : ∀ k ∈ S, -500 ≤ k ∧ k < lo v ∧ |k-coord v| ≤ 88 ∧ 100000 ≤ pointMass k
  mass : 100000 ≤ zMass S pointMass
  ratio : zMass S pointMass * multiple t ≤ massKey v
  start : 100*due S t ≤ 35*zMass S pointMass+100*(∑ k ∈ S, pay (pointMass k) 10000000)

variable {u v : Vertex} {S : Finset ℤ} {t : Fin 6}

theorem high_bound (hs : S ⊆ untilFirst v) :
    35*(zMass S pointMass:ℤ) ≤ standard100 (untilFirst v) := by
  rw [standard100,←Finset.mul_sum,←Nat.cast_sum,zMass]
  exact mul_le_mul_of_nonneg_left (Int.ofNat_le.mpr (Finset.sum_le_sum_of_subset hs)) (by decide)

theorem start_fee (h : Earliest v S t) :
    (due S t:ℤ) ≤ opening v / 100 - Envelope.loss (coord v-200) := by
  have hl := h.left
  have hs : S ⊆ untilFirst v := by
    intro k hk
    have hh := h.side k hk
    rw [untilFirst,Finset.mem_Ico]
    omega
  have hu := high_bound hs
  have hr : (∑ k ∈ S, pay (pointMass k) 10000000) ≤
      ∑ k ∈ fringe (untilFirst v) v, extraCost (coord v) k := by
    refine le_trans ?_ (Finset.sum_le_sum_of_subset (show S ⊆ fringe (untilFirst v) v from ?_))
    · apply Finset.sum_le_sum
      intro k hk
      have hh : (k-coord v).natAbs ≤ 88 := by have := abs_le.mp (h.side k hk).2.2.1;omega
      rw [extraCost,extraUnit,Table.reserve,min_eq_left]
      have hp : 164 ≤ 520-4*((k-coord v).natAbs+1) := by omega
      exact le_trans (by decide : 10000000 ≤ 400*164*164)
        (Nat.mul_le_mul (Nat.mul_le_mul_left _ hp) hp)
    · intro k hk
      exact Finset.mem_filter.mpr ⟨hs hk,(h.side k hk).2.2.1.trans (by decide)⟩
  have hg : 100*due S t ≤ 35*zMass S pointMass+100*(massKey v * 1450000 / 10^8) := by
    have hn : due S t ≤ pay (zMass S pointMass) 45000000 :=
      (sum_pay S _).trans (Nat.div_le_div_right (Nat.mul_le_mul_left _ (sizes t).1))
    have hv := (Nat.mul_le_mul_left _ (sizes t).2.1).trans h.ratio
    have hw := h.mass
    rw [pay] at hn
    rw [show (10:ℕ)^8=100000000 by decide] at hn ⊢
    omega
  have hp := h.start
  obtain ⟨a,b,hf⟩ := h.type
  have hz : Envelope.loss (coord v-200)=0 := by
    rw [Envelope.loss,Int.toNat_eq_zero.mpr (by omega)];decide +kernel
  have hmin : 100*due S t ≤ 35*zMass S pointMass +
      100*ending (∑ k ∈ fringe (untilFirst v) v, extraCost (coord v) k) (massKey v) := by
    have hp' := hp.trans (Nat.add_le_add_left (Nat.mul_le_mul_left 100 hr) _)
    rw [ending,show (10:ℕ)^8=100000000 by decide,mul_min_of_nonneg _ _ (Nat.zero_le _),
      ← min_add_add_left]
    exact le_min hg hp'
  have hn := Int.ofNat_le.mpr hmin
  simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat] at hn
  simp only [opening,tail100,hf,hz,endFee,sub_zero]
  rw [Int.le_ediv_iff_mul_le (by decide : 0 < (100:ℤ))]
  linarith only [hu,hn]

end Wits.Gaussian.V14.FitPath.Wedge
end
end

/- V14FitPathWedgeGreen -/
section

noncomputable section
namespace Wits.Gaussian.V14.FitPath.Wedge
open Local Local.Route Local.Table Local.Chain Local.Chain.Envelope Local.Location Local.Marked
set_option maxHeartbeats 2700000
set_option Elab.async false

variable {u v : Vertex} {S : Finset ℤ} {t : Fin 6} {s : ℕ}

theorem assigned (h : Earliest v S t) (hu : green u) (hd : coord v - coord u = s)
    (hs : 117 ≤ s) :
    due (S ∩ occupied u) t ≤ vertexPay u + charge (tableList s) (massKey u) (massKey v) := by
  have hp (k : ℤ) (hk : k ∈ S ∩ occupied u) :
      pay (pointMass k) (demand t) ≤ vertexTerm (coord u) k + pay (pointMass k) (supplement s t) := by
    obtain ⟨ha,hb⟩ := Finset.mem_inter.mp hk
    have hh := h.side k ha
    have hdd := abs_le.mp hh.2.2.1
    have hv := surrounding u
    rw [occupied,Finset.mem_Icc] at hb
    rw [vertexTerm]
    exact split_pay hh.2.2.2 (right_rate hs (by omega) (by omega) _)
  have hn := Finset.sum_le_sum hp
  rw [Finset.sum_add_distrib] at hn
  have hc : zMass (S ∩ occupied u) pointMass ≤ massKey u :=
    (show zMass (S ∩ occupied u) pointMass ≤ zMass (occupied u) pointMass from Finset.sum_le_sum_of_subset Finset.inter_subset_right).trans
      (nominal hu)
  have hd' : zMass (S ∩ occupied u) pointMass ≤ zMass S pointMass :=
    Finset.sum_le_sum_of_subset Finset.inter_subset_left
  have hm := supported hs hc ((Nat.mul_le_mul_right _ hd').trans h.ratio)
  have he : vertexTotal (occupied u) (coord u) = vertexPay u := by
    obtain ⟨a,b,hu⟩ := hu
    simp only [vertexPay,rowPrice,occupied,lo,hi,hu,spaceL,spaceR]
  rw [←he]
  exact hn.trans (Nat.add_le_add (Finset.sum_le_sum_of_subset Finset.inter_subset_right)
    ((sum_pay _ _).trans hm))

theorem baseline_left {T : Finset ℤ} (t : Fin 6) (h : S ⊆ T) :
    due S t ≤ baseline T 45000000 := by
  have hm : zMass S pointMass ≤ zMass T pointMass := Finset.sum_le_sum_of_subset h
  exact (sum_pay _ _).trans (Nat.div_le_div_right (Nat.mul_le_mul hm (sizes t).1))

theorem green_fee (h : Earliest v S t) (he : legal u v) (hu : green u) :
    due S t ≤ vertexPay u + shortFee u v := by
  have hd := gap he hu h.type
  have ha := assigned (u:=u) (s:=(coord v - coord u).toNat) h hu (by omega) (by omega)
  have hb : S \ occupied u ⊆ betweenSet u v := by
    intro k hk
    obtain ⟨hz,hw⟩ := Finset.mem_sdiff.mp hk
    have hh := h.side k hz
    have hv := h.left
    have ht := surrounding u
    rw [occupied,Finset.mem_Icc] at hw
    rw [betweenSet,Finset.mem_Ioo]
    omega
  have hc := baseline_left t hb
  have hm : due (S \ occupied u) t + due (S ∩ occupied u) t = due S t :=
    by
      have hn : Disjoint (S \ occupied u) (S ∩ occupied u) := by
        rw [Finset.disjoint_left]
        exact fun _ hm hp => (Finset.mem_sdiff.mp hm).2 (Finset.mem_inter.mp hp).2
      have hq : (S \ occupied u) ∪ (S ∩ occupied u) = S := by
        ext k
        simp only [Finset.mem_union,Finset.mem_sdiff,Finset.mem_inter]
        tauto
      unfold due
      rw [←Finset.sum_union hn,hq]
  obtain ⟨_,_,hu⟩ := hu
  obtain ⟨_,_,hv⟩ := h.type
  rw [←fee_at_key,virtualFee,hu,hv]
  dsimp only
  omega

end Wits.Gaussian.V14.FitPath.Wedge
end
end

/- V14FitPathWedgeBase -/
section

namespace Wits.Gaussian.V14.FitPath.Wedge
open Local Local.Route Local.Table Local.Chain Local.Chain.Envelope Local.Location Local.Marked
set_option maxHeartbeats 18000000
set_option maxRecDepth 3600
set_option Elab.async false

def matchesAt (i l : ℕ) :=
  part i l 0 = nAt i l 73 ∧ part i l 1 = linAt i l 73 ∧ part i l 2 = uAt i l 73 ∧
  part i l 3 = priceAt i l 73 ∧ part i l 4 = priceAt i l 85 ∧ part i l 5 = nAt i l 38

private def c98_2110_matchTest (w : ℕ → ℕ) (i l : ℕ) :=
  let m := fun (b : ℕ → ℕ) r => run (fun j => b j*w (i+j-l)) (l+r+1)
  let p := fun r => run (fun j => pay (w (i+j-l)) (Route.unitG (dist j l))) (l+r+1)
  decide (part i l 0 = m (fun _ => 1) 73 ∧ part i l 1 = m id 73 ∧
    part i l 2 = m (fun j => dist j l ^ 2) 73 ∧
    part i l 3 = p 73 ∧ part i l 4 = p 85 ∧ part i l 5 = m (fun _ => 1) 38)

theorem base (d : Fin 45) : matchesAt (144+d.val) 43 := by
  have hh : ∀ k : Fin 45, c98_2110_matchTest Red.mass (144+k.val) 43 = true := by decide +kernel
  rw [Red.mass_eq] at hh
  specialize hh d
  simp only [c98_2110_matchTest,decide_eq_true_eq] at hh
  exact hh

end Wits.Gaussian.V14.FitPath.Wedge
end

/- V14FitPathWedgeStep -/
section

namespace Wits.Gaussian.V14.FitPath.Wedge
open Local Local.Route Local.Table Local.Chain Local.Chain.Envelope Local.Location Local.Marked
set_option maxHeartbeats 10500000
set_option maxRecDepth 3100
set_option Elab.async false

def follow (w : ℕ → ℕ) (i l : ℕ) :=
  let a := w (i-(l+1))
  let b := pay a (Route.unitG (l+1))
  decide (part i (l+1) 0 = a + part i l 0 ∧
    part i (l+1) 1 = part i l 1 + part i l 0 ∧
    part i (l+1) 2 = (l+1)^2*a + part i l 2 ∧
    part i (l+1) 3 = b + part i l 3 ∧
    part i (l+1) 4 = b + part i l 4 ∧
    part i (l+1) 5 = a + part i l 5)

theorem edges : ∀ d : Fin 45, ∀ t : Fin d.val, follow pw (144+d.val) (43+t.val) = true := by
  rw [←Red.mass_eq]
  decide +kernel

theorem step_run (f : ℕ → ℕ) (n : ℕ) :
    run f (n+1) = f 0 + run (fun j => f (j+1)) n := by
  rw [←run_eq,Finset.sum_range_succ',add_comm,run_eq]

theorem next (i l r : ℕ) (f : ℕ → ℕ) :
    block i (l+1) r f = f 0 * pw (i-(l+1)) + block i l r (fun j => f (j+1)) := by
  rw [block,show l+1+r+1=l+r+1+1 by omega,step_run,block]
  simp only [Nat.add_zero,show ∀ j : ℕ, i+(j+1)-(l+1) = i+j-l by intro;omega]

theorem step_price (i l r : ℕ) :
    priceAt i (l+1) r = pay (pw (i-(l+1))) (Route.unitG (l+1)) + priceAt i l r := by
  rw [priceAt, show l+1+r+1=l+r+1+1 by omega,step_run,priceAt]
  simp only [Nat.add_zero,show ∀ j : ℕ, i+(j+1)-(l+1) = i+j-l by intro;omega,
    show dist 0 (l+1)=l+1 by unfold dist;omega,
    show ∀ j : ℕ, dist (j+1) (l+1)=dist j l by intro;unfold dist;omega]

theorem step_linear (i l r : ℕ) :
    linAt i (l+1) r = linAt i l r + nAt i l r := by
  rw [linAt,next,linAt,nAt]
  simp only [id_eq,zero_mul,zero_add,block,←run_eq,add_mul,Finset.sum_add_distrib]

theorem step_moment (i l r : ℕ) :
    uAt i (l+1) r = (l+1)^2*pw (i-(l+1)) + uAt i l r := by
  rw [uAt,next,uAt]
  simp only [show dist 0 (l+1)=l+1 by unfold dist;omega,
    show ∀ j : ℕ, dist (j+1) (l+1)=dist j l by intro;unfold dist;omega]

theorem subsequent {i l : ℕ} (hm : matchesAt i l) (he : follow pw i l = true) :
    matchesAt i (l+1) := by
  simp only [follow,decide_eq_true_eq,hm.1,hm.2.1,hm.2.2.1,hm.2.2.2.1,hm.2.2.2.2.1,
    hm.2.2.2.2.2] at he
  rw [matchesAt,step_linear,step_moment,step_price,step_price]
  simp only [nAt,next,one_mul] at he ⊢
  exact he

theorem all_entries (d : Fin 45) (t : Fin (d.val+1)) :
    matchesAt (144+d.val) (43+t.val) := by
  rcases t with ⟨t,ht⟩
  dsimp only
  induction t with
  | zero => exact base d
  | succ t ih =>
    rw [←Nat.add_assoc]
    exact subsequent (ih (by omega)) (edges d ⟨t,by omega⟩)

end Wits.Gaussian.V14.FitPath.Wedge
end

/- V14FitPathWedgeRows -/
section

namespace Wits.Gaussian.V14.FitPath.Wedge
open Local Local.Route Local.Table Local.Chain Local.Chain.Envelope Local.Location Local.Marked
set_option maxHeartbeats 3000000
set_option maxRecDepth 2700
set_option Elab.async false

def boundary (w : ℕ → ℕ) (i l b : ℕ) :=
  run (fun j => pay (w (100+j)) b) (i-l-100)
def outside (w : ℕ → ℕ) (i : ℕ) :=
  run (fun j => pay (w (i+(86+j)))
    (min 10000000 (400*(520-4*(86+j+1))*(520-4*(86+j+1))))) 14

def test (w : ℕ → ℕ) (i l : ℕ) :=
  let n := part i l 0
  let u := n+delta n (dist (part i l 1) (l*n)) (part i l 2)
  let m := Red.cells (i-l-100)
  let b := boundary w i l (demand (groupAt l))
  decide (100000 ≤ m ∧ m * multiple (groupAt l) ≤ part i l 5 ∧
    100*b ≤ 35*m + 100*boundary w i l 10000000 ∧
    35 * Red.cells (i+73-99) ≤ 100 * (cap (i+1)+b+part i l 3+capCost u) ∧
    35 * Red.cells (i+85-99) ≤ 100 * (cap (i+1)+b+part i l 4+outside w i))


end Wits.Gaussian.V14.FitPath.Wedge
end

/- V14FitPathWedgeRowsAlpha -/
section

namespace Wits.Gaussian.V14.FitPath.Wedge
open Local Local.Route Local.Table Local.Chain Local.Chain.Envelope Local.Location Local.Marked
set_option maxHeartbeats 3000000
set_option maxRecDepth 2700
set_option Elab.async false

theorem chunkAlpha : ∀ d : Fin 20, ∀ t : Fin (0+d.val+1),
    test Red.mass (144+(0+d.val)) (43+t.val) = true := by decide +kernel

end Wits.Gaussian.V14.FitPath.Wedge
end

/- V14FitPathWedgeRowsBeta -/
section

namespace Wits.Gaussian.V14.FitPath.Wedge
open Local Local.Route Local.Table Local.Chain Local.Chain.Envelope Local.Location Local.Marked
set_option maxHeartbeats 3000000
set_option maxRecDepth 2700
set_option Elab.async false

theorem chunkBeta : ∀ d : Fin 11, ∀ t : Fin (20+d.val+1),
    test Red.mass (144+(20+d.val)) (43+t.val) = true := by decide +kernel

end Wits.Gaussian.V14.FitPath.Wedge
end

/- V14FitPathWedgeRowsDelta -/
section

namespace Wits.Gaussian.V14.FitPath.Wedge
open Local Local.Route Local.Table Local.Chain Local.Chain.Envelope Local.Location Local.Marked
set_option maxHeartbeats 3000000
set_option maxRecDepth 2700
set_option Elab.async false

theorem chunkDelta : ∀ d : Fin 6, ∀ t : Fin (39+d.val+1),
    test Red.mass (144+(39+d.val)) (43+t.val) = true := by decide +kernel

end Wits.Gaussian.V14.FitPath.Wedge
end

/- V14FitPathWedgeRowsGamma -/
section

namespace Wits.Gaussian.V14.FitPath.Wedge
open Local Local.Route Local.Table Local.Chain Local.Chain.Envelope Local.Location Local.Marked
set_option maxHeartbeats 3000000
set_option maxRecDepth 2700
set_option Elab.async false

theorem chunkGamma : ∀ d : Fin 8, ∀ t : Fin (31+d.val+1),
    test Red.mass (144+(31+d.val)) (43+t.val) = true := by decide +kernel

end Wits.Gaussian.V14.FitPath.Wedge
end

/- V14FitPathWedgeValid -/
section

namespace Wits.Gaussian.V14.FitPath.Wedge
open Local Local.Route Local.Table Local.Chain Local.Chain.Envelope Local.Location Local.Marked
set_option maxHeartbeats 3000000
set_option maxRecDepth 2700
set_option Elab.async false

theorem numeric : ∀ d : Fin 45, ∀ t : Fin (d.val+1), test pw (144+d.val) (43+t.val) = true := by
  rw [←Red.mass_eq]
  intro d
  rcases lt_or_ge d.val 20 with h|h
  · have hh := chunkAlpha ⟨d.val,h⟩
    dsimp only at hh
    rw [Nat.zero_add] at hh
    exact hh
  rcases lt_or_ge d.val 31 with h1|h1
  · have hh := chunkBeta ⟨d.val-20,by omega⟩
    dsimp only at hh
    rw [show 20+(d.val-20)=d.val by omega] at hh
    exact hh
  rcases lt_or_ge d.val 39 with h2|h2
  · have hh := chunkGamma ⟨d.val-31,by omega⟩
    dsimp only at hh
    rw [show 31+(d.val-31)=d.val by omega] at hh
    exact hh
  have hh := chunkDelta ⟨d.val-39,by omega⟩
  dsimp only at hh
  rw [show 39+(d.val-39)=d.val by omega] at hh
  exact hh

def remnant (i l : ℕ) := boundary pw i l (demand (groupAt l))
end Wits.Gaussian.V14.FitPath.Wedge
end

/- V14FitPathWedgeLink -/
section

noncomputable section
namespace Wits.Gaussian.V14.FitPath.Wedge
open Local Local.Route Local.Table Local.Chain Local.Chain.Envelope Local.Location Local.Marked
set_option maxHeartbeats 850000
set_option maxRecDepth 3800
set_option Elab.async false

def strip (i l : ℕ) := Finset.Icc (-500:ℤ) ((i:ℤ)-600-l-1)

variable {i l : ℕ}
theorem stripped (hl : l < i) (f : ℕ → ℕ) :
    (∑ k ∈ strip i l, f (pointMass k)) = run (fun j => f (pw (100+j))) (i-l-100) := by
  rw [strip,show (-500:ℤ) = (↑(100:ℕ):ℤ)-600 by norm_num,
    show (i:ℤ)-600-l-1=↑(i-l-1:ℕ)-600 by omega]
  rw [shift_sum 100 (i-l-1) _ (fun j => f (pw (100+j))) ?_,
    show i-l-1+1-100=i-l-100 by omega]
  intro j
  rw [at_site (i:=100+j) (by omega)]

theorem paid_strip (hl : l < i) (b : ℕ) :
    (∑ k ∈ strip i l, pay (pointMass k) b) = boundary pw i l b :=
  stripped hl (fun n => pay n b)

theorem strip_mass (hl : l < i) :
    zMass (strip i l) pointMass = shell 100 (i-l-1) := by
  rw [shell,show i-l-1+1-100=i-l-100 by omega]
  unfold zMass
  exact stripped (i:=i) (l:=l) hl (fun n => n)

theorem nonzero : ∀ d : Fin 45, 100000 ≤ pw (100+d.val) := by decide +kernel

theorem edge_mass {k : ℤ} (hl : -500 ≤ k) (hu : k < -455) : 100000 ≤ pointMass k := by
  rw [at_site (i:=100+(k+500).toNat) (by omega)]
  exact nonzero ⟨(k+500).toNat,by omega⟩

end Wits.Gaussian.V14.FitPath.Wedge
end
end

/- V14ChainShieldValues -/
section

noncomputable section
namespace Wits.Gaussian.V14.FitPath.Pool.Shield
open Local Local.Route Local.Table Local.Chain Local.Chain.Envelope Local.Location Local.Marked
set_option maxHeartbeats 36000000
set_option maxRecDepth 4800
set_option Elab.async false
variable {u : Vertex} {i : Fin 1201} {j : Fin 19} {k : Fin 27} {g : Fin 5}

def sample0 : Fin 27 → ℕ × ℕ := ![(27, 3545023945583),
  (30, 4167576449856),
  (32, 4372179192344),
  (32, 4285224494217),
  (31, 3807139344221),
  (29, 3210011878752),
  (29, 3132950603827),
  (28, 2798497654484),
  (28, 2814665847085),
  (25, 2183344144314),
  (23, 1825372378457),
  (21, 1508227185473),
  (19, 1229084982742),
  (17, 986016061391),
  (16, 835589943254),
  (14, 649928678013),
  (13, 539930798997),
  (11, 401719360643),
  (9, 261176715195),
  (8, 194013407270),
  (6, 117095153313),
  (5, 79712677792),
  (4, 51375120787),
  (3, 27690134896),
  (2, 12055465505),
  (1, 3074654894),
  (40, 39631377256)]

def sample1 : Fin 27 → ℕ × ℕ := ![(21, 2880541686770),
  (23, 3299847091228),
  (23, 3204047829260),
  (23, 3097466360674),
  (22, 2677709197592),
  (20, 2161582978226),
  (20, 2099394780293),
  (18, 1720970007776),
  (18, 1728538081873),
  (16, 1323783547519),
  (14, 1038796107150),
  (13, 871081319387),
  (12, 723649280320),
  (11, 594916619094),
  (10, 483205084166),
  (9, 386944098497),
  (8, 304581636690),
  (7, 234678736902),
  (5, 128466677792),
  (4, 83564101014),
  (4, 71388394795),
  (3, 42472550003),
  (2, 21606222202),
  (2, 16677572350),
  (1, 4975589852),
  (1, 3074654894),
  (40, 39631377256)]

def allowance (t : Fin 27) (r : Fin 5) :=
  max (credit (sample0 t) (highest r)) (credit (sample1 t) (highest r))

def requiredScore (t : Fin 27) := score t (sample0 t) ∧ score t (sample1 t)

end Wits.Gaussian.V14.FitPath.Pool.Shield
end
end

/- V14ChainShieldRates00 -/
section

noncomputable section
namespace Wits.Gaussian.V14.FitPath.Pool.Shield
open Local Local.Route Local.Table Local.Chain Local.Chain.Envelope Local.Location Local.Marked
set_option maxHeartbeats 36000000
set_option maxRecDepth 4800
set_option Elab.async false
variable {u : Vertex} {i : Fin 1201} {j : Fin 19} {k : Fin 27} {g : Fin 5}

theorem paid0 : requiredScore 0 := by unfold requiredScore score;decide +kernel
theorem paid1 : requiredScore 1 := by unfold requiredScore score;decide +kernel
theorem paid2 : requiredScore 2 := by unfold requiredScore score;decide +kernel

end Wits.Gaussian.V14.FitPath.Pool.Shield
end
end

/- V14ChainShieldRates03 -/
section

noncomputable section
namespace Wits.Gaussian.V14.FitPath.Pool.Shield
open Local Local.Route Local.Table Local.Chain Local.Chain.Envelope Local.Location Local.Marked
set_option maxHeartbeats 36000000
set_option maxRecDepth 4800
set_option Elab.async false
variable {u : Vertex} {i : Fin 1201} {j : Fin 19} {k : Fin 27} {g : Fin 5}

theorem paid3 : requiredScore 3 := by unfold requiredScore score;decide +kernel
theorem paid4 : requiredScore 4 := by unfold requiredScore score;decide +kernel
theorem paid5 : requiredScore 5 := by unfold requiredScore score;decide +kernel

end Wits.Gaussian.V14.FitPath.Pool.Shield
end
end

/- V14ChainShieldRates06 -/
section

noncomputable section
namespace Wits.Gaussian.V14.FitPath.Pool.Shield
open Local Local.Route Local.Table Local.Chain Local.Chain.Envelope Local.Location Local.Marked
set_option maxHeartbeats 36000000
set_option maxRecDepth 4800
set_option Elab.async false
variable {u : Vertex} {i : Fin 1201} {j : Fin 19} {k : Fin 27} {g : Fin 5}

theorem paid6 : requiredScore 6 := by unfold requiredScore score;decide +kernel
theorem paid7 : requiredScore 7 := by unfold requiredScore score;decide +kernel
theorem paid8 : requiredScore 8 := by unfold requiredScore score;decide +kernel

end Wits.Gaussian.V14.FitPath.Pool.Shield
end
end

/- V14ChainShieldRates09 -/
section

noncomputable section
namespace Wits.Gaussian.V14.FitPath.Pool.Shield
open Local Local.Route Local.Table Local.Chain Local.Chain.Envelope Local.Location Local.Marked
set_option maxHeartbeats 36000000
set_option maxRecDepth 4800
set_option Elab.async false
variable {u : Vertex} {i : Fin 1201} {j : Fin 19} {k : Fin 27} {g : Fin 5}

theorem paid9 : requiredScore 9 := by unfold requiredScore score;decide +kernel
theorem paid10 : requiredScore 10 := by unfold requiredScore score;decide +kernel
theorem paid11 : requiredScore 11 := by unfold requiredScore score;decide +kernel

end Wits.Gaussian.V14.FitPath.Pool.Shield
end
end

/- V14ChainShieldRates12 -/
section

noncomputable section
namespace Wits.Gaussian.V14.FitPath.Pool.Shield
open Local Local.Route Local.Table Local.Chain Local.Chain.Envelope Local.Location Local.Marked
set_option maxHeartbeats 36000000
set_option maxRecDepth 4800
set_option Elab.async false
variable {u : Vertex} {i : Fin 1201} {j : Fin 19} {k : Fin 27} {g : Fin 5}

theorem paid12 : requiredScore 12 := by unfold requiredScore score;decide +kernel
theorem paid13 : requiredScore 13 := by unfold requiredScore score;decide +kernel
theorem paid14 : requiredScore 14 := by unfold requiredScore score;decide +kernel

end Wits.Gaussian.V14.FitPath.Pool.Shield
end
end

/- V14ChainShieldRates15 -/
section

noncomputable section
namespace Wits.Gaussian.V14.FitPath.Pool.Shield
open Local Local.Route Local.Table Local.Chain Local.Chain.Envelope Local.Location Local.Marked
set_option maxHeartbeats 36000000
set_option maxRecDepth 4800
set_option Elab.async false
variable {u : Vertex} {i : Fin 1201} {j : Fin 19} {k : Fin 27} {g : Fin 5}

theorem paid15 : requiredScore 15 := by unfold requiredScore score;decide +kernel
theorem paid16 : requiredScore 16 := by unfold requiredScore score;decide +kernel
theorem paid17 : requiredScore 17 := by unfold requiredScore score;decide +kernel

end Wits.Gaussian.V14.FitPath.Pool.Shield
end
end

/- V14ChainShieldRates18 -/
section

noncomputable section
namespace Wits.Gaussian.V14.FitPath.Pool.Shield
open Local Local.Route Local.Table Local.Chain Local.Chain.Envelope Local.Location Local.Marked
set_option maxHeartbeats 36000000
set_option maxRecDepth 4800
set_option Elab.async false
variable {u : Vertex} {i : Fin 1201} {j : Fin 19} {k : Fin 27} {g : Fin 5}

theorem paid18 : requiredScore 18 := by unfold requiredScore score;decide +kernel
theorem paid19 : requiredScore 19 := by unfold requiredScore score;decide +kernel
theorem paid20 : requiredScore 20 := by unfold requiredScore score;decide +kernel

end Wits.Gaussian.V14.FitPath.Pool.Shield
end
end

/- V14ChainShieldRates21 -/
section

noncomputable section
namespace Wits.Gaussian.V14.FitPath.Pool.Shield
open Local Local.Route Local.Table Local.Chain Local.Chain.Envelope Local.Location Local.Marked
set_option maxHeartbeats 36000000
set_option maxRecDepth 4800
set_option Elab.async false
variable {u : Vertex} {i : Fin 1201} {j : Fin 19} {k : Fin 27} {g : Fin 5}

theorem paid21 : requiredScore 21 := by unfold requiredScore score;decide +kernel
theorem paid22 : requiredScore 22 := by unfold requiredScore score;decide +kernel
theorem paid23 : requiredScore 23 := by unfold requiredScore score;decide +kernel

end Wits.Gaussian.V14.FitPath.Pool.Shield
end
end

/- V14ChainShieldRates24 -/
section

noncomputable section
namespace Wits.Gaussian.V14.FitPath.Pool.Shield
open Local Local.Route Local.Table Local.Chain Local.Chain.Envelope Local.Location Local.Marked
set_option maxHeartbeats 36000000
set_option maxRecDepth 4800
set_option Elab.async false
variable {u : Vertex} {i : Fin 1201} {j : Fin 19} {k : Fin 27} {g : Fin 5}

theorem paid24 : requiredScore 24 := by unfold requiredScore score;decide +kernel
theorem paid25 : requiredScore 25 := by unfold requiredScore score;decide +kernel
theorem paid26 : requiredScore 26 := by unfold requiredScore score;decide +kernel

end Wits.Gaussian.V14.FitPath.Pool.Shield
end
end

/- V14ChainShieldRatesAll -/
section

noncomputable section
namespace Wits.Gaussian.V14.FitPath.Pool.Shield
open Local Local.Route Local.Table Local.Chain Local.Chain.Envelope Local.Location Local.Marked
set_option maxHeartbeats 36000000
set_option maxRecDepth 4800
set_option Elab.async false
variable {u : Vertex} {i : Fin 1201} {j : Fin 19} {k : Fin 27} {g : Fin 5}

theorem paid_all (t : Fin 27) : requiredScore t := by
  fin_cases t
  · exact paid0
  · exact paid1
  · exact paid2
  · exact paid3
  · exact paid4
  · exact paid5
  · exact paid6
  · exact paid7
  · exact paid8
  · exact paid9
  · exact paid10
  · exact paid11
  · exact paid12
  · exact paid13
  · exact paid14
  · exact paid15
  · exact paid16
  · exact paid17
  · exact paid18
  · exact paid19
  · exact paid20
  · exact paid21
  · exact paid22
  · exact paid23
  · exact paid24
  · exact paid25
  · exact paid26

end Wits.Gaussian.V14.FitPath.Pool.Shield
end
end

/- V14FitPathWedgeBand -/
section

namespace Wits.Gaussian.V14.FitPath.Wedge
open Local Local.Numbers Local.Route Local.Table Local.Chain Local.Chain.Envelope Local.Location Local.Marked
open Pool.Shield
set_option maxHeartbeats 950000
set_option Elab.async false

def plus (t : Fin 6) (k : Fin 27) (g : Fin 5) := multiple t * allowance k g
def creditD (t : Fin 6) := multiple t * 1450000-2000

theorem base_rate : ∀ k : Fin 27, ∀ g : Fin 5, allowance k 4 ≤ allowance k g := by decide +kernel
theorem qualify : ∀ k : Fin 27, ∀ t : Fin 6,
    let f := profileInt 16 (starts k - 88)
    (demand t ≤ min f 45000000 ∨ demand t+1000 ≤ min f 45000000 + plus t k 4) ∧
    (demand t ≤ min f 35000000 ∨ demand t+1000 ≤ min f 35000000 + creditD t) := by
  decide +kernel

theorem rising : ∀ d : Fin 200, profileInt 16 d.val ≤ profileInt 16 (d.val+1) := by decide +kernel

end Wits.Gaussian.V14.FitPath.Wedge
end

/- V14FitPathWedgeShield -/
section

namespace Wits.Gaussian.V14.FitPath.Wedge
open Local Local.Numbers Local.Route Local.Table Local.Chain Local.Chain.Envelope Local.Location Local.Marked
open Pool.Shield
set_option maxHeartbeats 950000
set_option Elab.async false

theorem p_le {a d : ℕ} (ha : a ≤ d) (hd : d ≤ 200) (r : Fin 19) :
    profileInt 16 a ≤ profileInt (16+r.val) d := by
  refine le_trans ?_ (profile_order r ⟨d,by omega⟩).2
  induction d,ha using Nat.le_induction with
  | base => exact le_rfl
  | succ d _ ih => exact (ih (by omega)).trans (rising ⟨d,by omega⟩)

theorem widen {t a b c d : ℕ} (ha : a ≤ b) (hc : c ≤ d)
    (h : t ≤ a ∨ t+1000 ≤ a+c) : t ≤ b ∨ t+1000 ≤ b+d :=
  h.imp (fun z => z.trans ha) (fun z => z.trans (Nat.add_le_add ha hc))

variable {x y z : ℤ} {k : Fin 27} {t : Fin 6}
theorem bracket (r : Fin 19) (hw : 100000 ≤ pointMass z)
    (hx : |z-x| ≤ 88) (hd : starts k - 88 ≤ (z-y).natAbs)
    (hu : (z-y).natAbs ≤ 200) :
    pay (pointMass z) (demand t) ≤ lowNat y (16+r.val) z + pay (pointMass z) (creditD t) ∧
    pay (pointMass z) (demand t) ≤ highNat x y (16+r.val) z +
      pay (pointMass z) (plus t k (tier r)) := by
  have hh := qualify k t
  have hm := p_le hd hu r
  have ha : plus t k 4 ≤ plus t k (tier r) := Nat.mul_le_mul_left _ (base_rate _ _)
  rw [lowNat,highNat,if_pos (hx.trans (by decide : (88:ℤ) ≤ 89)),dUnit]
  exact ⟨split_pay hw (widen (min_le_min hm le_rfl) le_rfl hh.2),
    split_pay hw (widen (min_le_min hm le_rfl) ha hh.1)⟩

theorem low_claim {n x c : ℕ} (hn : 100000 ≤ n) (hx : n * multiple t ≤ x) :
    pay n (creditD t) ≤ x*c/10^8 + x*(1450000-c)/10^8 := by
  have hv : n * (creditD t) + n * 2000 ≤ x*1450000 := by
    have hm : creditD t + 2000 = multiple t * 1450000 := by
      have hh := (sizes t).2.1
      unfold creditD
      omega
    rw [←Nat.mul_add,hm,←Nat.mul_assoc]
    exact Nat.mul_le_mul_right _ hx
  have ht : x*1450000 ≤ x*c+x*(1450000-c) := by
    rw [← Nat.mul_add]
    exact Nat.mul_le_mul_left _ (by omega)
  rw [pay,show (10:ℕ)^8=100000000 by decide]
  omega

end Wits.Gaussian.V14.FitPath.Wedge
end

/- V14FitPathWedgeMixed -/
section

noncomputable section
namespace Wits.Gaussian.V14.FitPath.Wedge
open Local Local.Route Local.Table Local.Chain Local.Chain.Envelope Local.Location Local.Marked
set_option maxHeartbeats 2500000
set_option Elab.async false

variable {u v : Vertex} {S U : Finset ℤ} {t : Fin 6} {j : Fin 19}

theorem combine (h : S ⊆ U) {f : ℤ → ℕ} {a : ℕ}
    (hp : ∀ k ∈ S, pay (pointMass k) (demand t) ≤ f k + pay (pointMass k) a) :
    due S t ≤ (∑ k ∈ U, f k) + pay (zMass S pointMass) a := by
  have hh := Finset.sum_le_sum hp
  rw [Finset.sum_add_distrib] at hh
  exact le_trans hh (Nat.add_le_add (Finset.sum_le_sum_of_subset h) (sum_pay _ _))

end Wits.Gaussian.V14.FitPath.Wedge
end
end

/- V14FitPathWedgeIncoming -/
section

noncomputable section
namespace Wits.Gaussian.V14.FitPath.Wedge
open Local Local.Route Local.Table Local.Chain Local.Chain.Envelope Local.Location Local.Marked
set_option maxHeartbeats 2400000
set_option Elab.async false

variable {v : Vertex} {S : Finset ℤ} {t : Fin 6} {z : ℤ}

end Wits.Gaussian.V14.FitPath.Wedge
end
end

/- V14FitPathWedgeFinish -/
section

noncomputable section
namespace Wits.Gaussian.V14.FitPath.Wedge
open Local Local.Route Local.Table Local.Chain Local.Chain.Envelope Local.Location Local.Marked
set_option maxHeartbeats 2500000
set_option Elab.async false

theorem green_bill (i : Fin 1201) (l r : Fin 51) (hl : l.val+38 ≤ i.val) :
    vertexPay (greenAt i l r) = priceAt i.val (l.val+38) (r.val+38) := by
  simp only [vertexPay,greenAt,rowPrice,coord]
  simpa only [Nat.cast_add,Nat.cast_ofNat] using price_eq i.val (l.val+38) (r.val+38) hl

theorem green_mass (i : Fin 1201) (l r : Fin 51) (hl : l.val+38 ≤ i.val) :
    massKey (greenAt i l r) = massAt i.val (l.val+38) (r.val+38) := by
  simp only [greenAt,massKey,coord]
  simpa only [Nat.cast_add,Nat.cast_ofNat] using mass_eq i.val (l.val+38) (r.val+38) hl

end Wits.Gaussian.V14.FitPath.Wedge
end
end

/- V14FitPathAffineDebit -/
section

namespace Wits.Gaussian.V14.FitPath.Affine.Mix
open Local Local.Numbers Local.Route Local.Table Local.Chain Local.Location Local.Marked
set_option maxHeartbeats 1500000
set_option Elab.async false
variable {x y : Fin 1201} {t : Fin 19} {l r : Fin 51}

def limit (b : Bool) (y i : ℕ) :=
  if b ∧ y ≤ i+89 then 45000000 else 35000000

def term (b : Bool) (x y t i : ℕ) :=
  pay (pw i) (min (profileInt (16+t) (i-x)) (limit b y i))

def gap (b : Bool) (x y t l : ℕ) :=
  ∑ i ∈ Finset.Ico (x+1) (y-(l+38)), term b x y t i

def guards (b : Bool) (x y : ℤ) (r : ℕ) (k : ℤ) :=
  if b then highNat y x r k else lowNat x r k

theorem term_eq (b : Bool) {i : ℕ} (hx : x.val < i) (hy : i < y.val) :
    term b x.val y.val t.val i =
      guards b (coord (redAt x t)) (coord (greenAt y l r)) (16+t.val) (i-600) := by
  simp only [term,guards,redAt,greenAt,coord,highNat,lowNat,dUnit,limit,at_site (i:=i) rfl,
    show ((i:ℤ)-600-(x.val-600:ℤ)).natAbs=i-x.val by omega]
  cases b
  · simp
  simp only [if_true,true_and]
  split
  next hh => rw [if_pos (by rw [abs_le];omega)]
  next hh => rw [if_neg (by rw [abs_le];omega)]

theorem gap_eq (b : Bool) (x y : Fin 1201) (t : Fin 19) (l r : Fin 51) :
    gap b x.val y.val t.val l.val =
    ∑ k ∈ betweenSet (redAt x t) (greenAt y l r),
      guards b (coord (redAt x t)) (coord (greenAt y l r)) (16+t.val) k := by
  refine Finset.sum_bij (fun i _ => (i:ℤ)-600) ?_ ?_ ?_ ?_
  · intro i hi
    simp only [Finset.mem_Ico,betweenSet,redAt,greenAt,Finset.mem_Ioo,Chain.hi,lo,
      spaceL,spaceR,coord] at hi ⊢
    omega
  · intro i _ j _ h;(try dsimp only at h);omega
  · intro k hk
    simp only [betweenSet,redAt,greenAt,Finset.mem_Ioo,Chain.hi,lo,spaceL,spaceR,coord] at hk
    refine ⟨(k+600).toNat,Finset.mem_Ico.mpr (by omega),?_⟩
    (try dsimp only);omega
  intro i hi
  rw [Finset.mem_Ico] at hi
  exact term_eq b (by omega) (by omega)

def weight (y l r : ℕ) := massAt y (l+38) (r+38)

theorem dg_eq (h : Legal x y t) (l r : Fin 51) :
    dgFee (redAt x t) (greenAt y l r) t =
    let d := gap false x.val y.val t.val l.val
    let e := gap true x.val y.val t.val l.val
    d + mixed (e-d) (mixedEntry (y.val-x.val) (16+t.val)) (weight y.val l.val r.val) := by
  have he := h.1
  have hh : (coord (greenAt y l r)-coord (redAt x t)).toNat = y.val-x.val := by
    simp only [coord,greenAt,redAt];omega
  rw [dgFee,hh,Wedge.green_mass y l r (by omega),gap_eq false x y t l r,gap_eq true x y t l r]
  simp only [mixedPrice,guards,weight,Bool.false_eq_true,if_true,if_false]

end Wits.Gaussian.V14.FitPath.Affine.Mix
end

/- V14FitPathAffineSlice -/
section

namespace Wits.Gaussian.V14.FitPath.Affine.Mix
open Local Local.Numbers Local.Route Local.Table Local.Chain Local.Location Local.Marked
set_option maxHeartbeats 1300000
set_option Elab.async false
variable {x y l t : ℕ}

def base (b : Bool) (y i : ℕ) := pay (pw i) (limit b y i)
def deduction (b : Bool) (x y t i : ℕ) := base b y i - term b x y t i
def prior (x : ℕ) := ∑ i ∈ Finset.range (x+1), pay (pw i) 35000000
def free (b : Bool) (y l : ℕ) := ∑ i ∈ Finset.range (y-(l+38)), base b y i
def lost (b : Bool) (x y t n : ℕ) := ∑ i ∈ Finset.Ico (x+1) (x+1+n), deduction b x y t i

theorem pay_le (b : Bool) (x y t i : ℕ) : term b x y t i ≤ base b y i :=
  Nat.div_le_div_right (Nat.mul_le_mul_left _ (min_le_right _ _))

theorem sum_base (b : Bool) (hs : 102 ≤ y-x) (hl : l < 51) :
    free b y l = prior x + ∑ i ∈ Finset.Ico (x+1) (y-(l+38)), base b y i := by
  have he : Finset.range (y-(l+38)) = Finset.range (x+1) ∪ Finset.Ico (x+1) (y-(l+38)) := by
    ext i
    simp only [Finset.mem_range,Finset.mem_union,Finset.mem_Ico]
    omega
  have hd : Disjoint (Finset.range (x+1)) (Finset.Ico (x+1) (y-(l+38))) := by
    rw [Finset.disjoint_left]
    intro i hi h
    rw [Finset.mem_range] at hi
    rw [Finset.mem_Ico] at h
    omega
  rw [free,he,Finset.sum_union hd,prior]
  congr 1
  refine Finset.sum_congr rfl ?_
  intro i hi
  rw [Finset.mem_range] at hi
  rw [base,limit,if_neg (by omega)]

theorem exact_gap (b : Bool) (hs : 102 ≤ y-x) (hl : l < 51) (t : ℕ) :
    free b y l = prior x + (gap b x y t l + lost b x y t (y-x-l-39)) := by
  rw [sum_base b hs hl,gap,lost,show x+1+(y-x-l-39)=y-(l+38) by omega,
    ←Finset.sum_add_distrib]
  apply congrArg (prior x + ·)
  exact Finset.sum_congr rfl (fun i _ => (Nat.add_sub_of_le (pay_le b x y t i)).symm)

theorem high : ∀ j : Fin 19, 45000000 ≤ profileInt (16+j.val) 74 := by decide +kernel

theorem full (j : Fin 19) {d : ℕ} (hd : 74 ≤ d) :
    45000000 ≤ profileInt (16+j.val) d :=
  (high j).trans (profile_rises (by omega) hd)

theorem no_loss (b : Bool) (x y : ℕ) (j : Fin 19) {i : ℕ} (hi : x+74 ≤ i) :
    deduction b x y j.val i = 0 := by
  have h : limit b y i ≤ profileInt (16+j.val) (i-x) :=
    le_trans (by unfold limit;split <;> decide : limit b y i ≤ 45000000) (full j (by omega))
  rw [deduction,base,term,min_eq_right h,Nat.sub_self]

theorem truncate (b : Bool) (x y : ℕ) (j : Fin 19) (n : ℕ) :
    lost b x y j.val n = lost b x y j.val (min n 73) := by
  symm
  apply Finset.sum_subset
  · intro i hi
    rw [Finset.mem_Ico] at hi ⊢
    omega
  intro i hi hn
  rw [Finset.mem_Ico] at hi hn
  exact no_loss b x y j (by omega)

theorem bound_gap (b : Bool) (hs : 102 ≤ y-x) (hl : l < 51) (j : Fin 19) :
    free b y l ≤ prior x + (gap b x y j.val l + lost b x y j.val 73) := by
  rw [exact_gap b hs hl j.val,truncate _ _ _ _ (y-x-l-39)]
  refine Nat.add_le_add_left (Nat.add_le_add_left (Finset.sum_le_sum_of_subset ?_) _) _
  intro i hi
  rw [Finset.mem_Ico] at hi ⊢
  omega

end Wits.Gaussian.V14.FitPath.Affine.Mix
end

