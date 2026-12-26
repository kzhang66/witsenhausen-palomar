/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.BWCP59Beyond_M
public import WitsBenchmark.V14CP58Advance

@[expose] public section

open MeasureTheory ProbabilityTheory Set
noncomputable section
namespace Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.CutBills.Reserve
open Parameters Local Local.Low TableBound Trace Packet Central Saving.Near
set_option maxHeartbeats 18000000
set_option maxRecDepth 65000
set_option Elab.async false
variable {p : Parameters} {T : ℝ → ℝ}
variable {s i j k : ℕ} {a q r u m M β ξ c y w : ℝ}

theorem second_strip (ht : T ∈ p.canonical) (hp : p.σ=5) (hk : p.k=0.2)
    (hi : IncomingData T (R (p.fit T)) r a) (ho : Reach T (R (p.fit T)) a q)
    (ha : a ∈ Icc (centerLo s) (centerHi s)) (hb : Bands a (a-r) (centerHi s) m M β ξ c)
    (hq : 1.2 < q) (hc : Candidate T (R (p.fit T)) a q u)
    (hh : TieBox i j k q (u-(a+q)) (R (p.fit T) u))
    (hr : RowCode s m M β ξ c) (hs : s < 40) (hK : 27 ≤ k)
    (hn : Necessary p false s i j k m M β ξ c y w)
    (hm : Marked.ThreeBounds (R (p.fit T)) a) (hj : 102 ≤ j) :
    103 ≤ j ∧ (s ≤ 6 → 104 ≤ j) := by
  have hg := span700 hp hr hs hK hn
  unfold spanGap at hg
  have hl : 161 ≤ i := by omega
  obtain ⟨b,hw,rfl,rfl,rfl,rfl,rfl⟩ := CP50Entry.unpack hr
  simp only [CP50Entry.bands,if_pos hs,List.mem_cons,List.not_mem_nil,or_false] at hw
  have hm₀ : (width b:ℝ)/40 ≤ (CP50Entry.width b:ℝ)/40 := le_rfl
  by_cases hs' : s ≤ 6
  · suffices h : 104 ≤ j from ⟨by omega,fun _ => h⟩
    apply le_of_not_gt
    intro h
    have h1 : j ≤ 103 := by omega
    have hu := dual_bound hs' h1 (by omega) hn
    rw [show topRisk 6 + (103+1)*(103+1) = 17616 by decide] at hu
    have hI : i < 161+25 := by
      apply lt_of_not_ge
      intro hh'
      have h₂ := Nat.mul_le_mul (show 83 ≤ i-j by omega) (show 83 ≤ i-j by omega)
      omega
    have he : R (p.fit T) a < ((6800:ℕ):ℝ)/40000 := by
      have ha' := ha.2
      have h₀ : (s:ℝ) ≤ 6 := by exact_mod_cast hs'
      unfold centerHi centerLo at ha'
      have h₁ : |a| ≤ 11.80 := by
        rw [abs_of_nonneg (by linarith only [hi.first] : (0:ℝ) ≤ a)]
        linarith only [ha',h₀]
      linarith only [hm.2.1 h₁]
    have H {z : ℕ} (hz : Dense 0 102 103 b z 6800 25) :=
      reject_dense ht hp hk hi ho ha hb hq hc hh hz (Nat.zero_le _) hj h1 (by decide)
        hl hI hm₀ rfl he
    rcases hw with rfl|rfl|rfl
    · exact H dense0x5
    · exact H dense0x7
    exact H dense0x10
  refine ⟨?_,fun he => False.elim (hs' he)⟩
  apply le_of_not_gt
  intro h
  have h1 : j ≤ 102 := by omega
  have hu := dual_bound (show s ≤ 39 by omega) h1 (by omega) hn
  rw [show topRisk 39 + (102+1)*(102+1) = 19409 by decide] at hu
  have hI : i < 161+34 := by
    apply lt_of_not_ge
    intro hh'
    have h₂ := Nat.mul_le_mul (show 93 ≤ i-j by omega) (show 93 ≤ i-j by omega)
    omega
  have he : R (p.fit T) a < ((8800:ℕ):ℝ)/40000 := by linarith only [hi.risk]
  have H {z : ℕ} (hz : Dense 7 102 102 b z 8800 34) :=
    reject_dense ht hp hk hi ho ha hb hq hc hh hz (by omega) hj h1 (by decide)
      hl hI hm₀ rfl he
  rcases hw with rfl|rfl|rfl
  · exact H dense7x5
  · exact H dense7x7
  exact H dense7x10
end Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.CutBills.Reserve

namespace Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.Screen
open Parameters Local Local.Low TableBound Trace Packet Central Saving.Near
set_option maxHeartbeats 12000000
set_option maxRecDepth 52000
set_option Elab.async false
variable {p : Parameters} {T : ℝ → ℝ} {r a q u : ℝ}

theorem advance2575 (ht : T ∈ p.canonical) (hp : p.σ=5) (hk : p.k=0.2)
    (hi : IncomingData T (R (p.fit T)) r a) (ha : a ≤ 28.75)
    (ho : Reach T (R (p.fit T)) a q) (hq : 1.2 < q)
    (hu : q < goal a (R (p.fit T) a))
    (hm : Marked.ThreeBounds (R (p.fit T)) a)
    (hc : Candidate T (R (p.fit T)) a q u) (hv : 0.27 ≤ R (p.fit T) u) :
    a < 20 ∧ q ∈ Ico (2.575:ℝ) 4.55 ∧ (a < 11.75 → 2.60 ≤ q) ∧
      R (p.fit T) u < 0.70 := by
  obtain ⟨hA,hQ,hv'⟩ := advance255 ht hp hk hi ha ho hq hu hm hc hv
  obtain ⟨_,_,_,_,_,s,i,j,k,m,M,β,ξ,c,y,w,hs,he,hb,hr,_,_,_,_,_,_,hK,_,hh,hn⟩ :=
    early70 ht hp hk hi hA ho hq hu hm hc hv
  have hj : 102 ≤ j := by
    have hv'' := hh.qCell.2
    unfold node at hv''
    have h : (101:ℝ) < j := by linarith only [hv'',hQ.1]
    have : 101 < j := by exact_mod_cast h
    omega
  obtain ⟨hj',hj''⟩ := CutBills.Reserve.second_strip ht hp hk hi ho he hb hq hc hh hr hs hK hn hm hj
  have h₁ := hh.qCell.1
  unfold node at h₁
  have h₂ : (103:ℝ) ≤ j := by exact_mod_cast hj'
  refine ⟨hA,⟨by linarith only [h₁,h₂],hQ.2⟩,?_,hv'⟩
  intro h
  have h₃ : s ≤ 6 := by
    have h₀ := he.1
    unfold centerLo at h₀
    have ht' : (s:ℝ) < 7 := by linarith only [h₀,h]
    have : s < 7 := by exact_mod_cast ht'
    omega
  have h₄ : (104:ℝ) ≤ j := by exact_mod_cast hj'' h₃
  linarith only [h₁,h₄]
end Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.Screen
