/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.CP52Digits
public import WitsBenchmark.CP52OuterAll_T
public import WitsBenchmark.V14PhasePackBounds

@[expose] public section

-- V14PhasePackArrays
section
namespace Wits.Gaussian.V14.Phase
set_option maxRecDepth 2400
set_option maxHeartbeats 200000
set_option exponentiation.threshold 3200


def symbol7 (r : Bool) (k i d : ℕ) :=
  receiverSymbol (if r then k+i else 1) (receiverNode (read7 d i))

def array7 (r : Bool) (k n d : ℕ) :=
  ∑ i ∈ Finset.range n, symbol7 r k i d * R7^(n-1-i)

theorem array7_one (r : Bool) (k d : ℕ) :
    array7 r k 1 d = receiverSymbol (if r then k else 1) (decode7 d).1 := by
  simp [array7,symbol7,decode7,cell7_eq]

theorem array7_add (r : Bool) (k n d l : ℕ) (hl : l ≤ n) :
    array7 r k n d = array7 r (k+l) (n-l) (drop7 d l) +
      slide7 (array7 r k l (take7 d l)) (n-l) := by
  rw [array7,show Finset.range n=Finset.range (l+(n-l)) from
    congrArg Finset.range (Nat.add_sub_of_le hl).symm,Finset.sum_range_add,
    array7,array7,slide7_eq,Finset.sum_mul,add_comm]
  apply congrArg₂ Nat.add
  · refine Finset.sum_congr rfl fun i hi => ?_
    rw [symbol7,symbol7,read7_drop,add_assoc k,show n-1-(l+i) = n-l-1-i by omega]
  · refine Finset.sum_congr rfl fun i hi => ?_
    have hi' := Finset.mem_range.mp hi
    rw [symbol7,symbol7,read7_take _ _ _ hi',mul_assoc,← pow_add,
      show l-1-i+(n-l)=n-1-i by omega]

end Wits.Gaussian.V14.Phase

end

-- V14PhasePackReadback
section
namespace Wits.Gaussian.V14.Phase
set_option maxRecDepth 12000
set_option maxHeartbeats 3000000
set_option exponentiation.threshold 3200


def scanValid7 (d n : ℕ) :=
  ∀ i < n, 0 < denRead7 (read7 d i) ∧ receiverNode (read7 d i) ≤ hlimit

theorem check7_spec {b k n d : ℕ} (ht : (check7 b k n d).2.2 = true) :
    (check7 b k n d).1 = array7 false k n d ∧
    (check7 b k n d).2.1 = array7 true k n d ∧ scanValid7 d n := by
  induction b generalizing k n d with
  | zero => simp [check7] at ht
  | succ b ih =>
    by_cases hn : n = 1
    · subst n
      simp only [check7,if_true,beq_self_eq_true] at ht ⊢
      rw [array7_one,array7_one]
      refine ⟨rfl,rfl,?_⟩
      intro i hi
      rw [show i = 0 from by omega,← cell7_eq]
      exact of_decide_eq_true ht
    · simp only [check7,if_neg (by simpa using hn : ¬(n == 1) = true),Bool.and_eq_true] at ht ⊢
      let l := n >>> 1
      have hl : l ≤ n := by rw [show l = n/2 by rw [← Nat.shiftRight_one]]; omega
      obtain ⟨ha,hb,hc⟩ := ih ht.1
      obtain ⟨he,hf,hg⟩ := ih ht.2
      rw [array7_add false k n d l hl,array7_add true k n d l hl,ha,hb,he,hf]
      refine ⟨rfl,rfl,?_⟩
      intro i hi
      by_cases hj : i < l
      · rw [← read7_take d l i hj]
        exact hc _ hj
      · have hi' : i-l < n-l := by omega
        have gx := hg _ hi'
        rw [read7_drop,show n >>> 1 + (i-l) = i by change l+(i-l) = i;omega] at gx
        exact gx

def recovered7 (d : ℕ) (k : ℤ) :=
  if k ∈ window7 then receiverNode (read7 d (k+10104).toNat) else 0

theorem symbol7_eq (z h : ℕ) : receiverSymbol z h = encode7 z h := by
  unfold receiverSymbol
  rw [encode7,mix7,Nat.shiftLeft_eq,Nat.shiftLeft_eq,quota,quota1]
  ring

theorem read7_window (d i : ℕ) (hi : i < 16201) :
    read7 (scanD7 d) i = read7 d (2004+i) := by
  rw [scanD7,read7_take _ _ _ hi,read7_drop]

theorem recovered7_ok {d : ℕ} (hc : scanValid7 (scanD7 d) 16201) :
    (∀ k, recovered7 d k ≤ hlimit) ∧
    (∀ k ∈ window7, 0 < denRead7 (read7 d (k+10104).toNat)) := by
  have hv (k : ℤ) (hk : k ∈ window7) :
      0 < denRead7 (read7 d (k+10104).toNat) ∧
      receiverNode (read7 d (k+10104).toNat) ≤ hlimit := by
    obtain ⟨h₁,h₂⟩ := Finset.mem_Icc.mp hk
    have hi : (k+8100).toNat < 16201 := by omega
    have he := hc _ hi
    rw [read7_window _ _ hi,show 2004+(k+8100).toNat=(k+10104).toNat by omega] at he
    exact he
  refine ⟨fun k => ?_,fun k hk => (hv k hk).1⟩
  rw [recovered7]
  split
  · exact (hv k ‹_›).2
  · exact Nat.zero_le _

end Wits.Gaussian.V14.Phase

end

-- V14PhasePackHits
section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Phase
set_option maxRecDepth 12000
set_option maxHeartbeats 3000000
set_option exponentiation.threshold 3200
open Parameters

open V13.FixedPath

def offsetSlot7 (k : ℤ) := (k+10104).toNat

theorem index_slot7 (p : RayRow) (hp : inDomain7 p = true)
    (k : ℤ) (hk : k ∈ window7) (j : Directions) :
    anchor7 p + place j = offsetSlot7 k ↔ locate p.u j = k := by
  have hk₀ := (Finset.mem_Icc.mp hk).1
  have hm : -7000 ≤ left135 p.u := (domain7 hp).1
  rw [← locate7_eq,anchor7,offsetSlot7,label7,show leftIndex p = left135 p.u from rfl]
  omega

theorem hit_eq7 (p : RayRow) (hp : inDomain7 p = true)
    (k : ℤ) (hk : k ∈ window7) :
    (hits7 (coeffs7 p.u) (anchor7 p) (offsetSlot7 k):ℤ) = mesh7 p.u k := by
  rw [hits7,Nat.cast_sum]
  simp only [index_slot7 p hp k hk,Nat.cast_ite,Nat.cast_zero]
  by_cases he : distance135 p.u k < 3105
  · let j : Directions := (decide (left135 p.u < k),⟨distance135 p.u k,he⟩)
    have hi : locate p.u j = k := index_at p.u k
    rw [Finset.sum_eq_single j,if_pos hi,coeffs7,A7_eq,mesh7,if_pos he]
    · intro i _ hn
      exact if_neg (fun he => hn (locate_inj p.u (he.trans hi.symm)))
    · intro h
      exact False.elim (h (Finset.mem_univ _))
  · rw [mesh7,if_neg he]
    refine Finset.sum_eq_zero fun i _ => if_neg ?_
    intro hi
    rw [← hi] at he
    exact he ((distance_at p.u i.1 i.2.val).1.symm ▸ i.2.isLt)

theorem mesh_le7 (u k : ℤ) (ha : ∀ j, coeffs7 u j ≤ full7) :
    mesh7 u k ≤ full7 := by
  rw [mesh7]
  split
  · rename_i h
    have hb := ha (decide (left135 u < k),⟨distance135 u k,h⟩)
    exact (A7_eq u _ _).symm.trans_le (Int.ofNat_le.mpr hb)
  · exact Int.natCast_nonneg _

def rowMesh7 (k : ℤ) (p : RayRow) := mesh7 p.u k

theorem reads_eq7 {rows : List RayRow} {H K d : ℕ} (hs : rows.length ≤ 648)
    (hc : ledger7 attenuation.toNat H K rows d) (hseed : ∀ p ∈ rows, isSeed7 p)
    (ha : ∀ u j, coeffs7 u j ≤ full7) {k : ℤ} (hk : k ∈ window7) :
    let v := read7 d (offsetSlot7 k)
    (denRead7 v:ℤ) = (rows.map (measured7 (rowMesh7 k))).sum ∧
    (momRead7 v:ℤ) = (rows.map (weightedS7 (rowMesh7 k))).sum +
      64*unit430*(rows.map (measured7 (rowMesh7 k))).sum := by
  have hp : ∀ p ∈ rows, inDomain7 p = true := fun p h => (hc.2 p h).1
  have hd := density_read rows (fun p => coeffs7 p.u) hs (fun p _ => ha p.u) hp
    (fun p h => pulse_formula p (hseed p h)) hc.1 (offsetSlot7 k)
  exact cast7_pair hd hs (fun p h => Int.ofNat_le.mp
    ((hit_eq7 p (hp p h) k hk).trans_le (mesh_le7 p.u k (ha p.u)))) hp
    (fun p h => hit_eq7 p (hp p h) k hk)

end Wits.Gaussian.V14.Phase

end
end

-- V14PhasePackDecode
section
namespace Wits.Gaussian.V14.Phase
set_option maxRecDepth 12000
set_option maxHeartbeats 3000000
set_option exponentiation.threshold 3200


theorem map_window7 (f : ℕ → ℕ) (g : ℤ → ℕ)
    (h : ∀ i ∈ Finset.range 16201, f i = g (i-8100:ℤ)) :
    ∑ i ∈ Finset.range 16201, f i = ∑ k ∈ window7, g k := by
  refine Finset.sum_bij (fun i _ => (i-8100:ℤ)) ?_ ?_ ?_ h
  · intro i hi
    have he := Finset.mem_range.mp hi
    change (i-8100:ℤ) ∈ window7
    exact Finset.mem_Icc.mpr (by constructor <;> omega)
  · intro i _ j _ h
    change (i-8100:ℤ) = j-8100 at h
    omega
  · intro k hk
    obtain ⟨h₁,h₂⟩ := Finset.mem_Icc.mp hk
    exact ⟨(k+8100).toNat,Finset.mem_range.mpr (by omega),by change ((k+8100).toNat:ℤ)-8100=k;omega⟩

theorem array7_decode (d : ℕ) (r : Bool) :
    array7 r 0 16201 (scanD7 d) = wordH7 r (recovered7 d) := by
  apply map_window7 _ (fun k => encode7 (modifier7 r k) (recovered7 d k) * R7^reverse7 k)
  intro i hi
  have he := Finset.mem_range.mp hi
  have hw : (i-8100:ℤ) ∈ window7 := Finset.mem_Icc.mpr (by constructor <;> omega)
  rw [symbol7,read7_window _ _ he,symbol7_eq,modifier7,if_pos hw,recovered7,if_pos hw,
    Nat.zero_add,reverse7,show ((i-8100:ℤ)+8100).toNat = i by omega,
    show ((i-8100:ℤ)+10104).toNat = 2004+i by omega,
    show (8100-(i-8100:ℤ)).toNat = 16201-1-i by omega]

theorem receiver7_ok {d H K : ℕ} (he : receiverCheck7 d = (H,K,true)) :
    H = wordH7 false (recovered7 d) ∧ K = wordH7 true (recovered7 d) ∧
    (∀ k, recovered7 d k ≤ hlimit) ∧
    (∀ k ∈ window7, 0 < denRead7 (read7 d (k+10104).toNat)) := by
  rw [receiverCheck7] at he
  have hs := check7_spec (b:=16) (k:=0) (n:=16201) (d:=scanD7 d)
    (by rw [he])
  rw [he,array7_decode,array7_decode] at hs
  exact ⟨hs.1,hs.2.1,recovered7_ok hs.2.2⟩

theorem receiver7_ineq {d : ℕ} {k : ℤ} {d₀ m₀ : ℤ}
    (hp : 0 < denRead7 (read7 d (k+10104).toNat)) (hk : k ∈ window7)
    (hd : (denRead7 (read7 d (k+10104).toNat):ℤ) = d₀)
    (hm : (momRead7 (read7 d (k+10104).toNat):ℤ) = m₀ + 64*unit430*d₀) :
    0 < d₀ ∧ restored7 (recovered7 d) k * d₀ ≤ m₀ ∧
      m₀ < restored7 (recovered7 d) k * d₀ + d₀ := by
  have hpos : 0 < d₀ := hd ▸ Int.natCast_pos.mpr hp
  have hv : recovered7 d k = momRead7 (read7 d (k+10104).toNat) /
      denRead7 (read7 d (k+10104).toNat) := by
    rw [recovered7,if_pos hk]
    rfl
  have he : (m₀ + 64*unit430*d₀) / d₀ = (recovered7 d k:ℤ) := by
    rw [hv,Int.natCast_ediv,hm,hd]
  have hr := (Int.ediv_eq_iff_of_pos hpos).mp he
  rw [restored7,sub_mul]
  exact ⟨hpos,by omega,by omega⟩

end Wits.Gaussian.V14.Phase

end

-- V14PhasePackBridge
section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Phase
set_option maxRecDepth 12000
set_option maxHeartbeats 3000000
open Parameters

open V13.FixedPath

set_option exponentiation.threshold 3200

theorem board7_density {rows : List RayRow} {n : Fin 7} {v : Fin 12 → ℤ}
    (he : rows.map fields7 = board7 n v) (k : ℤ) :
    (rows.map (measured7 (rowMesh7 k))).sum = density7 n k ∧
    (rows.map (weightedS7 (rowMesh7 k))).sum = moment7 n k := by
  let f (p : Fields7) := mesh7 p.u k * p.m
  let g (p : Fields7) := f p * p.u
  have hf := board7_map n v f (fun p h => by simp [f,h])
  have hg := board7_map n v g (fun p h => by simp [f,g,h])
  rw [← he,List.map_map] at hf hg
  exact ⟨hf,hg⟩

theorem board7_charge {rows : List RayRow} {n : Fin 7} {v : Fin 12 → ℤ}
    (he : rows.map fields7 = board7 n v) {h : ℤ → ℤ}
    (hc : ∀ p ∈ rows, row7 p.q h p.x p.u = p.target) (p : Fields7) (hp : p ∈ board7 n v) :
    row7 p.q h p.x p.u = p.target := by
  rw [← he] at hp
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hp
  exact hc _ hr

end Wits.Gaussian.V14.Phase

end
end

-- CP52WidePacked
section
/-! Integer geometry for each of the eight outer sample phases. -/
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V13.FixedPath.WideSample
open Parameters V14.Phase V14.Inward.Reach.Joint Wide
set_option maxRecDepth 24000
set_option maxHeartbeats 12000000
set_option autoImplicit false
set_option Elab.async false
set_option exponentiation.threshold 3200

theorem outer_board7_density {rows : List RayRow} {n : Fin 8} {v : Targets}
    (he : rows.map fields7 = outer_board7 n v) (k : ℤ) :
    (rows.map (measured7 (rowMesh7 k))).sum = outer_density7 n k ∧
    (rows.map (weightedS7 (rowMesh7 k))).sum = outer_moment7 n k := by
  let f (p : Fields7) := mesh7 p.u k * p.m
  let g (p : Fields7) := f p * p.u
  have hf := outer_board7_map n v f (fun p h => by simp [f,h])
  have hg := outer_board7_map n v g (fun p h => by simp [f,g,h])
  rw [← he,List.map_map] at hf hg
  exact ⟨hf,hg⟩

theorem outer_board7_charge {rows : List RayRow} {n : Fin 8} {v : Targets}
    (he : rows.map fields7 = outer_board7 n v) {h : ℤ → ℤ}
    (hc : ∀ p ∈ rows, row7 p.q h p.x p.u = p.target) (p : Fields7) (hp : p ∈ outer_board7 n v) :
    row7 p.q h p.x p.u = p.target := by
  rw [← he] at hp
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hp
  exact hc _ hr

theorem outer_board7_matches {rows : List RayRow} {n : Fin 8} {v : Targets} {d H K : ℕ}
    (hi : outer_rightInputs7 n v rows)
    (hc : ledger7 attenuation.toNat H K rows d)
    (ha : ∀ u j, coeffs7 u j ≤ full7)
    (hr : receiverCheck7 d = (H,K,true)) :
    Matches7 n v (restored7 (recovered7 d)) := by
  obtain ⟨hH,hK,hh,hp⟩ := receiver7_ok hr
  obtain ⟨he,hs,hl⟩ := hi
  have hall : ∀ p ∈ rows, isSeed7 p :=
    fun p h => by unfold isSeed7;exact of_decide_eq_true (List.all_eq_true.mp hs p h)
  have ht (p : RayRow) (h : p ∈ rows) :
      row7 p.q (restored7 (recovered7 d)) p.x p.u = p.target := by
    have hv := domain7 (hc.2 p h).1
    have hh₀ := (hc.2 p h).2
    rw [hH,hK] at hh₀
    exact (charge_row p (hall p h) (ha _) hh hv.1 hv.2.1).symm.trans hh₀
  have hx := outer_board7_charge he ht
  constructor
  · intro k hk
    obtain ⟨hd,hm⟩ := reads_eq7 hl hc hall ha hk
    obtain ⟨h₀,h₁⟩ := outer_board7_density he k
    rw [h₀] at hd
    rw [h₀,h₁] at hm
    exact receiver7_ineq (hp k hk) hk hd hm
  · intro i j
    exact hx _ (outer_core7_mem n v i j)
  · intro k
    obtain ⟨hl,hr⟩ := outer_ends7_mem n v k
    have hv := congrArg₂ (fun a b : ℤ => a-b) (hx _ hl) (hx _ hr)
    exact hv.trans (sub_sub_cancel _ _)

theorem outer_evaluated_board {rows : List RayRow} {n : Fin 8} {v : Targets} {d H K : ℕ}
    (hi : outer_rightInputs7 n v rows)
    (hc : ledger7 attenuation.toNat H K rows d)
    (hr : receiverCheck7 d = (H,K,true))
    (hb : outer_aggregateBody n v = candidateBody n)
    (hs : outer_aggregateSeam n v = candidateSeam n) :
    force430 (observation n) = candidateForce n := by
  rw [outer_forces_of_targets (outer_board7_matches hi hc weights7_bound hr),hb,hs]
  exact (arithmetic_candidates n).1

end Wits.Gaussian.V13.FixedPath.WideSample

end
end

