/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.V14CP98Proof004_T
public import WitsBenchmark.WarmReplayAffine_T
public import WitsBenchmark.V14CP98Pure001
public import WitsBenchmark.V14CP98Pure002_M
public import WitsBenchmark.V14CP98Pure005
public import WitsBenchmark.PracChainGrouped

@[expose] public section

/- V14ChainDuplexPay08 -/
section

namespace Wits.Gaussian.V14.FitPath.Affine
open Local Local.Numbers Local.Route Local.Table Local.Chain Local.Location Local.Marked
set_option maxHeartbeats 42000000
set_option maxRecDepth 7000
set_option Elab.async false
namespace Duplex
open Local.Chain.Envelope Pool
variable {i k : Fin 1201} {j t : Fin 19} {u v : Vertex}

theorem pass7 : passes 7 := by unfold passes;decide +kernel

theorem pass8 : passes 8 := by unfold passes;decide +kernel

end Duplex
end Wits.Gaussian.V14.FitPath.Affine
end

/- V14ChainDuplexPay10 -/
section

namespace Wits.Gaussian.V14.FitPath.Affine
open Local Local.Numbers Local.Route Local.Table Local.Chain Local.Location Local.Marked
set_option maxHeartbeats 42000000
set_option maxRecDepth 7000
set_option Elab.async false
namespace Duplex
open Local.Chain.Envelope Pool
variable {i k : Fin 1201} {j t : Fin 19} {u v : Vertex}

theorem pass9 : passes 9 := by unfold passes;decide +kernel

theorem pass10 : passes 10 := by unfold passes;decide +kernel

end Duplex
end Wits.Gaussian.V14.FitPath.Affine
end

/- V14ChainDuplexPay12 -/
section

namespace Wits.Gaussian.V14.FitPath.Affine
open Local Local.Numbers Local.Route Local.Table Local.Chain Local.Location Local.Marked
set_option maxHeartbeats 42000000
set_option maxRecDepth 7000
set_option Elab.async false
namespace Duplex
open Local.Chain.Envelope Pool
variable {i k : Fin 1201} {j t : Fin 19} {u v : Vertex}

theorem pass11 : passes 11 := by unfold passes;decide +kernel

theorem pass12 : passes 12 := by unfold passes;decide +kernel

end Duplex
end Wits.Gaussian.V14.FitPath.Affine
end

/- V14ChainDuplexPay14 -/
section

namespace Wits.Gaussian.V14.FitPath.Affine
open Local Local.Numbers Local.Route Local.Table Local.Chain Local.Location Local.Marked
set_option maxHeartbeats 42000000
set_option maxRecDepth 7000
set_option Elab.async false
namespace Duplex
open Local.Chain.Envelope Pool
variable {i k : Fin 1201} {j t : Fin 19} {u v : Vertex}

theorem pass13 : passes 13 := by unfold passes;decide +kernel

theorem pass14 : passes 14 := by unfold passes;decide +kernel

end Duplex
end Wits.Gaussian.V14.FitPath.Affine
end

/- V14ChainDuplexPay16 -/
section

namespace Wits.Gaussian.V14.FitPath.Affine
open Local Local.Numbers Local.Route Local.Table Local.Chain Local.Location Local.Marked
set_option maxHeartbeats 42000000
set_option maxRecDepth 7000
set_option Elab.async false
namespace Duplex
open Local.Chain.Envelope Pool
variable {i k : Fin 1201} {j t : Fin 19} {u v : Vertex}

theorem pass15 : passes 15 := by unfold passes;decide +kernel

theorem pass16 : passes 16 := by unfold passes;decide +kernel

end Duplex
end Wits.Gaussian.V14.FitPath.Affine
end

/- V14ChainDuplexPay18 -/
section

namespace Wits.Gaussian.V14.FitPath.Affine
open Local Local.Numbers Local.Route Local.Table Local.Chain Local.Location Local.Marked
set_option maxHeartbeats 42000000
set_option maxRecDepth 7000
set_option Elab.async false
namespace Duplex
open Local.Chain.Envelope Pool
variable {i k : Fin 1201} {j t : Fin 19} {u v : Vertex}

theorem pass17 : passes 17 := by unfold passes;decide +kernel

theorem pass18 : passes 18 := by unfold passes;decide +kernel

end Duplex
end Wits.Gaussian.V14.FitPath.Affine
end

/- V14ChainDuplexLedger -/
section

namespace Wits.Gaussian.V14.FitPath.Affine
open Local Local.Numbers Local.Route Local.Table Local.Chain Local.Location Local.Marked
set_option maxHeartbeats 4000000
set_option maxRecDepth 7000
set_option Elab.async false
namespace Duplex
open Local.Chain.Envelope Pool
variable {i k : Fin 1201} {j t : Fin 19} {u v : Vertex}

theorem checked (j : Fin 19) : passes j := by
  fin_cases j
  · exact pass0
  · exact pass1
  · exact pass2
  · exact pass3
  · exact pass4
  · exact pass5
  · exact pass6
  · exact pass7
  · exact pass8
  · exact pass9
  · exact pass10
  · exact pass11
  · exact pass12
  · exact pass13
  · exact pass14
  · exact pass15
  · exact pass16
  · exact pass17
  · exact pass18

theorem every (i : Fin 1201) (j : Fin 19) : site i.val j :=
  of_decide_eq_true (tested (checked j) i.isLt)

end Duplex
end Wits.Gaussian.V14.FitPath.Affine
end

/- V14ChainDuplexFinal -/
section

namespace Wits.Gaussian.V14.FitPath.Affine
open Local Local.Numbers Local.Route Local.Table Local.Chain Local.Location Local.Marked
set_option maxHeartbeats 4000000
set_option maxRecDepth 7000
set_option Elab.async false
namespace Duplex
open Local.Chain.Envelope Pool
variable {i k : Fin 1201} {j t : Fin 19} {u v : Vertex}

theorem red_ends (i : Fin 1201) (j : Fin 19) :
    -(Ends.capLeft i.val : ℤ) ≤ left100 potential (redAt i j) ∧
    (Ends.capRight i.val : ℤ) ≤ right100 potential (redAt i j) ∧
    vertexTarget (redAt i j) + redCost potential (redAt i j) ≤ potential (mirror (redAt i j)) :=
  ⟨(due_out (every i j)).1,(due_in (every i j)).1,marked_bill (every i j)⟩

theorem red_single (i : Fin 1201) (j : Fin 19) : singleTest potential (redAt i j) :=
  ⟨le_trans (Int.natCast_nonneg _) (red_ends i j).2.1,
    (due_out (every i j)).2.1,(red_ends i j).2.2⟩

end Duplex
end Wits.Gaussian.V14.FitPath.Affine
end

/- V14ChainEndsNumeric -/
section

namespace Wits.Gaussian.V14.FitPath.Affine.Ends
open Local Local.Numbers Local.Route Local.Table Local.Chain Local.Location Local.Marked
open Local.Chain.Envelope
set_option maxHeartbeats 28000000
set_option maxRecDepth 7200
set_option Elab.async false

def All := ∀ k < 51, column k = true

structure Prices (i l r : ℕ) : Prop where
  finish : 671*(postVol i r:ℤ) + 29*preVol i l + 2000 ≤
    2000*greenBill i l r + 20*capLeft i
  outer : 35*(postVol i r:ℤ) ≤
    100*greenBill i l r + 100*bus (tip r) i + capLeft i
  start : 2000*greenBill i l r + 20*capRight i +
    (if postVol i r = 0 then 0 else 2000) ≤
    2000*((bus (cost l) (1200-i):ℤ)+bus (cost r) i) + 671*preVol i l + 29*postVol i r
  inner : 100*greenBill i l r + capRight i ≤
    100*((bus (cost l) (1200-i):ℤ)+bus (cost r) i + bus (tip l) (1200-i)) + 35*preVol i l
  floor : (bus face i:ℤ) ≤ greenBill i l r + 68719476736
  small : bus (cost r) i ≤ 4500000000

theorem keys {i r : ℕ} (hi : i < 1201) :
    zone i r < 1203 ∧ leftRow (zone i r) = i := by
  unfold zone leftRow
  split_ifs <;> omega

theorem prices (h : All) {i l r : ℕ} (hi : i < 1201) (hl : l < 51) (hr : r < 51) :
    Prices i l r := by
  have hx := h l hl
  have hy := h r hr
  rw [column,Bool.and_eq_true] at hx hy
  have hp := tested hx.1 (keys (r:=r) hi).1
  have hq := tested hy.2 hi
  simp only [leftTest,(keys hi).2,decide_eq_true_eq] at hp
  simp only [rightTest,decide_eq_true_eq] at hq
  obtain ⟨h₁,h₂,h₃,h₄⟩ := hp
  obtain ⟨k₁,k₂,k₃,k₄,k₅,k₆⟩ := hq
  constructor
  · simp only [greenBill,lhs,rhs,bias,Int.ofNat_eq_natCast]; omega
  · simp only [greenBill,lhs,rhs,bias,Int.ofNat_eq_natCast]; omega
  · simp only [greenBill,lhs,rhs,bias,Int.ofNat_eq_natCast]
    by_cases ha : i < 20
    · have ht : scan (little r) 20 = true := tested (f:=fun t => scan (little t) 20) (m:=r) tiny hr
      have hh := tested ht ha
      simp only [little,decide_eq_true_eq] at hh
      split <;> omega
    rw [if_neg ha] at k₃
    split <;> omega
  · simp only [greenBill,lhs,rhs,bias,Int.ofNat_eq_natCast]; omega
  · simp only [greenBill,lhs,rhs,bias,Int.ofNat_eq_natCast]; omega
  exact k₆

theorem face_sum {i l r : ℕ} (h : All) (hi : i < 1201) (hl : l < 51) (hr : r < 51) :
    (bus (cost l) (1200-i):ℤ)+bus (cost r) i ≤
      greenBill i l r + greenBill (1200-i) r l := by
  have ha := prices h hi hl hr
  have hb := prices h (show 1200-i < 1201 by omega) hr hl
  have hc := of_decide_eq_true (tested vertex_cost hi)
  have hd := ha.floor
  have he := hb.floor
  have hf := ha.small
  have hg := hb.small
  omega

end Wits.Gaussian.V14.FitPath.Affine.Ends
end

/- V14ChainEndsChecks -/
section

namespace Wits.Gaussian.V14.FitPath.Affine.Ends
set_option maxHeartbeats 28000000
set_option maxRecDepth 7200
set_option Elab.async false

private theorem c98_91_piece {j k n : Nat} (h : approved j n = true) (ha : j ≤ k) (hb : k < j+n) :
    column k = true := by
  have hv := tested (f:=fun t => column (j+t)) h (show k-j < n by omega)
  change column (j+(k-j)) = true at hv
  rwa [show j+(k-j)=k by omega] at hv

theorem checks : All := by
  intro k hk
  by_cases h0 : k < 25
  · by_cases h1 : k < 12
    · by_cases h2 : k < 6
      · by_cases h3 : k < 3
        · by_cases h4 : k < 1
          · exact c98_91_piece run00 (by omega) (by omega)
          · by_cases h5 : k < 2
            · exact c98_91_piece run01 (by omega) (by omega)
            · exact c98_91_piece run02 (by omega) (by omega)
        · by_cases h4 : k < 4
          · exact c98_91_piece run03 (by omega) (by omega)
          · by_cases h5 : k < 5
            · exact c98_91_piece run04 (by omega) (by omega)
            · exact c98_91_piece run05 (by omega) (by omega)
      · by_cases h3 : k < 9
        · by_cases h4 : k < 7
          · exact c98_91_piece run06 (by omega) (by omega)
          · by_cases h5 : k < 8
            · exact c98_91_piece run07 (by omega) (by omega)
            · exact c98_91_piece run08 (by omega) (by omega)
        · by_cases h4 : k < 10
          · exact c98_91_piece run09 (by omega) (by omega)
          · by_cases h5 : k < 11
            · exact c98_91_piece run10 (by omega) (by omega)
            · exact c98_91_piece run11 (by omega) (by omega)
    · by_cases h2 : k < 18
      · by_cases h3 : k < 15
        · by_cases h4 : k < 13
          · exact c98_91_piece run12 (by omega) (by omega)
          · by_cases h5 : k < 14
            · exact c98_91_piece run13 (by omega) (by omega)
            · exact c98_91_piece run14 (by omega) (by omega)
        · by_cases h4 : k < 16
          · exact c98_91_piece run15 (by omega) (by omega)
          · by_cases h5 : k < 17
            · exact c98_91_piece run16 (by omega) (by omega)
            · exact c98_91_piece run17 (by omega) (by omega)
      · by_cases h3 : k < 21
        · by_cases h4 : k < 19
          · exact c98_91_piece run18 (by omega) (by omega)
          · by_cases h5 : k < 20
            · exact c98_91_piece run19 (by omega) (by omega)
            · exact c98_91_piece run20 (by omega) (by omega)
        · by_cases h4 : k < 23
          · by_cases h5 : k < 22
            · exact c98_91_piece run21 (by omega) (by omega)
            · exact c98_91_piece run22 (by omega) (by omega)
          · by_cases h5 : k < 24
            · exact c98_91_piece run23 (by omega) (by omega)
            · exact c98_91_piece run24 (by omega) (by omega)
  · by_cases h1 : k < 38
    · by_cases h2 : k < 31
      · by_cases h3 : k < 28
        · by_cases h4 : k < 26
          · exact c98_91_piece run25 (by omega) (by omega)
          · by_cases h5 : k < 27
            · exact c98_91_piece run26 (by omega) (by omega)
            · exact c98_91_piece run27 (by omega) (by omega)
        · by_cases h4 : k < 29
          · exact c98_91_piece run28 (by omega) (by omega)
          · by_cases h5 : k < 30
            · exact c98_91_piece run29 (by omega) (by omega)
            · exact c98_91_piece run30 (by omega) (by omega)
      · by_cases h3 : k < 34
        · by_cases h4 : k < 32
          · exact c98_91_piece run31 (by omega) (by omega)
          · by_cases h5 : k < 33
            · exact c98_91_piece run32 (by omega) (by omega)
            · exact c98_91_piece run33 (by omega) (by omega)
        · by_cases h4 : k < 36
          · by_cases h5 : k < 35
            · exact c98_91_piece run34 (by omega) (by omega)
            · exact c98_91_piece run35 (by omega) (by omega)
          · by_cases h5 : k < 37
            · exact c98_91_piece run36 (by omega) (by omega)
            · exact c98_91_piece run37 (by omega) (by omega)
    · by_cases h2 : k < 44
      · by_cases h3 : k < 41
        · by_cases h4 : k < 39
          · exact c98_91_piece run38 (by omega) (by omega)
          · by_cases h5 : k < 40
            · exact c98_91_piece run39 (by omega) (by omega)
            · exact c98_91_piece run40 (by omega) (by omega)
        · by_cases h4 : k < 42
          · exact c98_91_piece run41 (by omega) (by omega)
          · by_cases h5 : k < 43
            · exact c98_91_piece run42 (by omega) (by omega)
            · exact c98_91_piece run43 (by omega) (by omega)
      · by_cases h3 : k < 47
        · by_cases h4 : k < 45
          · exact c98_91_piece run44 (by omega) (by omega)
          · by_cases h5 : k < 46
            · exact c98_91_piece run45 (by omega) (by omega)
            · exact c98_91_piece run46 (by omega) (by omega)
        · by_cases h4 : k < 49
          · by_cases h5 : k < 48
            · exact c98_91_piece run47 (by omega) (by omega)
            · exact c98_91_piece run48 (by omega) (by omega)
          · by_cases h5 : k < 50
            · exact c98_91_piece run49 (by omega) (by omega)
            · exact c98_91_piece run50 (by omega) (by omega)

end Wits.Gaussian.V14.FitPath.Affine.Ends
end

/- V14ChainEndsCombine -/
section

namespace Wits.Gaussian.V14.FitPath.Affine.Ends
open Local Local.Numbers Local.Route Local.Table Local.Chain Local.Location Local.Marked
open Local.Chain.Envelope
set_option maxHeartbeats 28000000
set_option maxRecDepth 7200
set_option Elab.async false

variable {u v : Vertex}

def Point (v : Vertex) : Prop :=
    -(capLeft v.coord.val:ℤ) ≤ left100 potential v ∧
    (capRight v.coord.val:ℤ) ≤ right100 potential v ∧
    vertexTarget v + redCost potential v ≤ potential (mirror v)

theorem single (h : Point v) : singleTest potential v := by
  obtain ⟨hl,hr,hv⟩ := h
  refine ⟨le_trans (Int.ofNat_nonneg _) hr,?_,hv⟩
  obtain ⟨hm,hn⟩ := cap_max
  unfold left100 at hl
  unfold finalTarget coord
  split
  · have := grows_to (show v.coord.val ≤ 730 by omega) (by omega)
    omega
  have := grows_to (show v.coord.val ≤ 1200 by omega) le_rfl
  omega

theorem goal_pair (h : 200 ≤ coord v - coord u) :
    (capLeft u.coord.val : ℤ) + capLeft (mirror v).coord.val +
      100*edgeTarget u v ≤ 3499781991720 := by
  have ht := far_target h
  have hm := mirror_at v
  unfold coord at h hm
  have his : u.coord.val ≤ 1000 := by omega
  unfold farGoal coord at ht
  split at ht
  · have ha := of_decide_eq_true (tested core (show u.coord.val < 701 by omega))
    have hb := grows_to (show (mirror v).coord.val ≤ min 700 (1000-u.coord.val) by omega)
      (by omega)
    omega
  split at ht
  · have ha := of_decide_eq_true (tested mid (show u.coord.val < 731 by omega))
    have hb := grows_to (show (mirror v).coord.val ≤ min 730 (1000-u.coord.val) by omega)
      (by omega)
    omega
  have ha := of_decide_eq_true (tested side (show u.coord.val < 1001 by omega))
  have hb := grows_to (show (mirror v).coord.val ≤ 1000-u.coord.val by omega) (by omega)
  omega

theorem pair (p : ∀ v, Point v) (h : 200 ≤ coord v - coord u) : bigTest potential u v := by
  have ht := goal_pair h
  have hv := (p v).2.1
  have hu := (p u).1
  have hm := (p (mirror v)).1
  have he := reverse_end potential v
  unfold coord at h
  rw [capRight,if_neg (by omega)] at hv
  have hh := grows_to (show u.coord.val ≤ v.coord.val-200 by omega) (by omega)
  unfold bigTest
  omega

theorem conclusions (hg : ∀ i l r, Point (greenAt i l r)) (hd : ∀ i j, Point (redAt i j)) :
    Single ∧ Far := by
  have h (v : Vertex) : Point v := by
    rcases v with ⟨i,k⟩
    cases k with
    | fine l r => exact hg i l r
    | coarse j => exact hd i j
  exact ⟨fun v => single (h v),fun _ _ hj => pair h hj⟩

end Wits.Gaussian.V14.FitPath.Affine.Ends
end

/- V14FitPathQuotePotential -/
section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.FitPath.Refine
open Local Local.Low Local.Sites Local.Route Local.Chain Local.Location Local.Marked Local.Table Parameters
set_option maxHeartbeats 2400000
set_option Elab.async false

structure Allow (A : Prices) (w : Vertex → ℤ) (q : ℤ) : Prop where
  first : ∀ v, A.price v + A.start v ≤ costs.price v + costs.start v + w v
  next : ∀ u v, legal u v → A.price v + A.between u v + w u ≤
    costs.price v + costs.between u v + w v
  last : ∀ v, w v + A.finish v ≤ costs.finish v + q
  none : A.empty ≤ costs.empty + q

variable {A : Prices} {q : ℤ} {w : Vertex → ℤ} {S : Finset ℝ} {V : ℝ → Vertex}
  {a : ℝ} {T : ℝ → ℝ} {p : Parameters}

theorem prefix_le (h : Allow A w q) (hl : linked costs.program S V) (ha : a ∈ S) :
    initialCost A.program S V a ≤ initialCost costs.program S V a + w (V a) := by
  suffices ∀ n : ℕ, ∀ v ∈ S, (V v).coord.val=n →
      initialCost A.program S V v ≤ initialCost costs.program S V v + w (V v)
    from this _ a ha rfl
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro z hz hn
    cases hp : predC S z with
    | none =>
      rw [initial hz hp,initial hz hp]
      exact h.first _
    | some x =>
      have he := prev_link hz hp
      have hv := hl x z he
      have hr := ih _ (hn ▸ costs.program.increasing _ _ hv) _ he.1 rfl
      have ht := h.next _ _ hv
      rw [increase he,increase he]
      change A.price (V z) + (_ + A.between (V x) (V z)) ≤
        costs.price (V z) + (_ + costs.between (V x) (V z)) + _
      omega

theorem total (h : Allow A w q) (hl : linked costs.program S V) :
    lengthCost A.program S V ≤ lengthCost costs.program S V + q := by
  by_cases hn : S.Nonempty
  · let z := S.max' hn
    have hz : z ∈ S := Finset.max'_mem _ _
    have hh : succC S z=none := ends_here.mpr (fun _ hy => Finset.le_max' _ _ hy)
    have h₁ := prefix_le h hl hz
    have h₂ := h.last (V z)
    rw [finish_cost hz hh,finish_cost hz hh]
    change _ + A.finish (V z) ≤ _ + costs.finish (V z) + _
    omega
  rw [lengthCost,lengthCost,dif_neg hn,dif_neg hn]
  exact h.none

def raisedCost (S : Finset ℝ) (h : ℝ → ℝ) (q : ℤ) (t : ℝ) := fullCost S h t + money q

theorem covered (ht : T ∈ p.canonical) (hS : CompleteCenters S (R (p.fit T)))
    (h : Allow A w q) : Billed A S (p.fit T) (raisedCost S (p.fit T) q) := by
  intro t hs V hV
  letI : IsProbabilityMeasure (p.source.map T) := (Measure.isProbabilityMeasure_map_iff ht.1.sig.aemeasurable).mpr inferInstance
  have hh := (Remote.canonical_policy ht).recv
  have hl : linked costs.program S V := fun _ _ =>
    actual_link (post_cont _) (post_mono _) (by have := p.hs;positivity) hh hS hs hV
  have hm : money (lengthCost costs.program S V) ≤ fullCost S (p.fit T) t :=
    total_paid hl (assembled (post_cont _) (post_mono _) (by have := p.hs;positivity) hh hS hs hV)
  have hg : money (lengthCost A.program S V) ≤ money (lengthCost costs.program S V + q) :=
    div_le_div_of_nonneg_right (Int.cast_le.mpr (total h hl)) (by norm_num : (0:ℝ) ≤ 10^11)
  rw [money_add] at hg
  rw [mul_comm]
  exact (div_le_iff₀ (by norm_num : (0:ℝ)<10^11)).mp
    (show money (lengthCost A.program S V) ≤ raisedCost S (p.fit T) q t from
      le_trans hg (by unfold raisedCost;linarith only [hm]))

def linear (v : Vertex) : ℤ := 482+26*(coord v+600)

theorem coordinate (A : Prices)
    (hf : ∀ v, A.price v + A.start v ≤ costs.price v + costs.start v + 482)
    (he : ∀ u v, legal u v → A.price v + A.between u v ≤
      costs.price v + costs.between u v + 2288)
    (hl : ∀ v, A.finish v ≤ costs.finish v + 482) (hv : A.empty ≤ costs.empty + 32164) :
    Allow A linear 32164 := by
  constructor
  · intro v
    unfold linear
    have := hf v
    unfold coord
    omega
  · intro u v h
    have hx := h.1
    have := he u v h
    unfold linear
    omega
  · intro v
    have := hl v
    unfold linear coord
    omega
  exact hv

end Wits.Gaussian.V14.FitPath.Refine
end
end

/- V14FitPathQuoteRelax -/
section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.FitPath.Refine
open Local Local.Low Local.Sites Local.Route Local.Chain Local.Location Local.Marked Local.Table Parameters
set_option maxHeartbeats 2300000
set_option Elab.async false

def padded : Prices :=
  { costs with start := fun v => costs.start v + 16082
               finish := fun v => costs.finish v + 16082 }

def raiseLabel (D : Vertex → ℤ) (v : Vertex) := D v + 16082

theorem padded_allow : Allow padded (fun _ => 16082) 32164 := by
  constructor
  · intro v;dsimp only [padded];omega
  · intro u v _;exact le_refl _
  · intro v;dsimp only [padded];omega
  change costs.empty ≤ costs.empty + _
  omega

theorem padded_reverse : Reversible padded.program := by
  refine ⟨actual_reversal.money,?_,actual_reversal.feasible,actual_reversal.fee⟩
  intro v
  exact congrArg (fun z => z + 16082) (actual_reversal.ends v)

structure Reduced (D : Vertex → ℤ) : Prop where
  lower : costs.program.Lower D 16579794487
  nodes : ∀ v, vertexTarget v - 32164 ≤ vertexLabel costs.program D v
  pairs : ∀ u v, legal u v → edgeTarget u v - 32164 ≤ edgeLabel costs.program D u v
  ends : ∀ v, coord v ≤ 130 → 16698897842 ≤ D v + costs.program.finish v

variable {D : Vertex → ℤ} {u v : Vertex}

theorem pad_lower (h : Reduced D) : padded.program.Lower (raiseLabel D) 16579261002 := by
  constructor
  · intro v
    change D v + 16082 ≤ costs.program.price v + (costs.program.start v + 16082)
    have := h.lower.initial v
    omega
  · intro a b he
    change D b + 16082 ≤ costs.program.price b + (D a + 16082 + costs.program.between a b)
    have := h.lower.transition a b he
    omega
  · intro v
    change _ ≤ D v + 16082 + (costs.program.finish v + 16082)
    have := h.lower.terminal v
    omega
  change _ ≤ costs.program.empty
  rw [empty_price];decide

theorem pad_vertex (h : Reduced D) (v : Vertex) :
    vertexTarget v ≤ vertexLabel padded.program (raiseLabel D) v := by
  have hh := h.nodes v
  unfold vertexLabel at hh ⊢
  change _ ≤ D v + 16082 + (D (mirror v) + 16082) - costs.program.price v
  omega

theorem pad_edge (h : Reduced D) (he : legal u v) :
    edgeTarget u v ≤ edgeLabel padded.program (raiseLabel D) u v := by
  have hh := h.pairs u v he
  unfold edgeLabel at hh ⊢
  change _ ≤ D u + 16082 + costs.program.between u v + (D (mirror v) + 16082)
  omega

theorem pad_pair (h : Reduced D) (W : Marked.Band)
    (hw : ∀ u v, gate W u v ≤ edgeTarget u v) : PairTest padded.program (raiseLabel D) W := by
  intro u v he hu hv
  have hh := (hw u v).trans (pad_edge h he)
  rw [gate,if_pos ⟨hu,hv⟩] at hh
  constructor
  · intro hg
    rw [if_pos hg] at hh
    exact (exact_band W _).symm.trans_le (Int.cast_le.mpr hh)
  intro hg
  rw [if_neg hg] at hh
  exact_mod_cast hh

theorem reduced_tests (h : Reduced D) : Tests padded.program (raiseLabel D) := by
  refine ⟨pad_lower h,padded_reverse,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · intro v hv hj
    have hh := (le_max_left _ _).trans (pad_vertex h v)
    rw [mark,if_pos ⟨hv,hj⟩] at hh
    exact hh
  · intro v hv hj
    have hh := (le_max_left _ _).trans ((le_max_right _ _).trans (pad_vertex h v))
    rw [mark,if_pos ⟨hv,hj⟩] at hh
    exact hh
  · intro v hv hj
    have hh := (le_max_right _ _).trans ((le_max_right _ _).trans (pad_vertex h v))
    rw [mark,if_pos ⟨hv,hj⟩] at hh
    exact hh
  · exact pad_pair h _ (fun _ _ => le_trans (le_max_left _ _) (le_max_left _ _))
  · exact pad_pair h _ (fun _ _ => le_trans (le_max_right _ _) (le_max_left _ _))
  · intro u v he hg hx hy hs
    have hh := (le_max_left _ _).trans ((le_max_right _ _).trans (pad_edge h he))
    rw [outerA,if_pos ⟨hg,hx,hy,hs⟩] at hh
    exact hh
  · intro u v he hg hx hy hs
    have hh := (le_max_right _ _).trans ((le_max_right _ _).trans (pad_edge h he))
    rw [outerB,if_pos ⟨hg,hx,hy,hs⟩] at hh
    exact hh
  · intro v hv
    have hh := h.ends v hv
    change _ ≤ D v + 16082 + (costs.program.finish v + 16082)
    omega
  change _ ≤ costs.program.empty
  rw [empty_price];decide

end Wits.Gaussian.V14.FitPath.Refine
end
end

/- V14FitPathGrid -/
section
namespace Wits.Gaussian.V14.FitPath
open Local Local.Table Local.Route Local.Numbers
set_option maxHeartbeats 40000000
set_option maxRecDepth 7500
set_option Elab.async false
def nj (s j : ℕ) :=
  pref s * run (fun i => cellPay false s 256 j 4200 i (intFactor s 4200 i)) 4200 / denominator 4200

theorem nj_eq (s j : ℕ) : intGrid s j = nj s j := by rw [nj,intGrid,value,run_eq]

theorem loc {p q i : ℕ} (h : i*i ≤ 65536*q/p ∧ 65536*q/p < (i+1)*(i+1)) :
    address p q = i :=
  Nat.le_antisymm (Nat.le_of_lt_succ (Nat.sqrt_lt'.mpr (by rw [sq]; exact h.2))) (Nat.le_sqrt.mpr h.1)



theorem payment_at {p q i : ℕ} (l : List ℕ) (hn : 0 < q) (hp : q < p)
    (h : i*i ≤ 65536*q/p ∧ 65536*q/p < (i+1)*(i+1)) :
    payment l p q = tabCharge p q i (entry (0::l) i) (entry (0::l) (i+1)) := by
  simp only [payment,if_neg hn.ne',if_neg hp.ne,loc h]


end Wits.Gaussian.V14.FitPath
end

/- V14FitPathCurve -/
section

noncomputable section
namespace Wits.Gaussian.V14.FitPath
open Local Local.Table Local.Route Local.Numbers
set_option maxHeartbeats 3000000
set_option maxRecDepth 7500
set_option Elab.async false

/-- The successive slopes of a grid on squared indices are nonincreasing.
    Its reflected homogeneous extension is concave at mass ratio one too. -/
structure Slopes (Y : ℕ → ℝ) : Prop where
  fall : ∀ i, i+1 < 256 → gradient Y (i+1) ≤ gradient Y i
  meet : offset Y 255 ≤ 65536 * gradient Y 255

def test : ℕ → ℕ → List ℕ → Bool
  | _,_,[] => false
  | k,a,[b] => decide (65536*2*(b-a) ≥ (2*k+1)*b ∧ a ≤ b)
  | k,a,b::c::t =>
    decide (a ≤ b ∧ (c-b)*(2*k+1) ≤ (b-a)*(2*k+3)) && test (k+1) b (c::t)

def differences (l : List ℕ) := test 0 0 l

theorem lastcheck {k a : ℕ} {l : List ℕ} (h : test k a l = true) {i : ℕ} (hi : i+1 = l.length) :
    let A := entry (a::l) i
    let B := entry (a::l) (i+1)
    (2*(k+i)+1)*B ≤ 65536*2*(B-A) ∧ A ≤ B := by
  induction i generalizing k a l with
  | zero =>
    cases l with
    | nil => contradiction
    | cons b t =>
      cases t with
      | nil => simpa [test,entry] using h
      | cons c u => simp at hi
  | succ i ih =>
    cases l with
    | nil => contradiction
    | cons b t =>
      cases t with
      | nil => simp at hi
      | cons c u =>
        rw [test,Bool.and_eq_true] at h
        have h' := ih h.2 (by simpa using hi)
        rw [show k+1+i=k+(i+1) by omega] at h'
        exact h'

theorem stepcheck {k a : ℕ} {l : List ℕ} (h : test k a l = true) {i : ℕ} (hi : i+1 < l.length) :
    let A := entry (a::l) i
    let B := entry (a::l) (i+1)
    let C := entry (a::l) (i+2)
    (C-B)*(2*(k+i)+1) ≤ (B-A)*(2*(k+i)+3) ∧ A ≤ B := by
  induction i generalizing k a l with
  | zero =>
    cases l with
    | nil => simp at hi
    | cons b t =>
      cases t with
      | nil => simp at hi
      | cons c u =>
        rw [test,Bool.and_eq_true,decide_eq_true_eq] at h
        exact ⟨h.1.2,h.1.1⟩
  | succ i ih =>
    cases l with
    | nil => simp at hi
    | cons b t =>
      cases t with
      | nil => simp at hi
      | cons c u =>
        rw [test,Bool.and_eq_true] at h
        have h' := ih h.2 (by simpa using hi)
        rw [show k+1+i=k+(i+1) by omega] at h'
        exact h'

theorem axis_inc (j : ℕ) : axis (j+1) - axis j = 2*(j:ℝ)+1 := by
  unfold axis
  push_cast
  ring

theorem slopes {l : List ℕ} (hc : checked l = true) (h : differences l = true) :
    Slopes (ordinateRow l) := by
  have hgrid := valid_grid hc
  rw [checked, Bool.and_eq_true, beq_iff_eq] at hc
  constructor
  · intro i hi
    have ht := stepcheck h (i := i) (by rw [hc.1];exact hi)
    have hmono := hgrid.up (i+1) hi
    have hb : entry (0::l) (i+1) ≤ entry (0::l) (i+2) := Nat.cast_le.mp hmono
    simp only [Nat.zero_add] at ht
    have hn := (Nat.cast_le (α := ℝ)).mpr ht.1
    rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_sub hb,Nat.cast_sub ht.2] at hn
    rw [gradient,gradient,div_le_div_iff₀ (sub_pos.mpr (axis_step _)) (sub_pos.mpr (axis_step _)),
      axis_inc,axis_inc]
    unfold ordinateRow
    push_cast at *
    linarith only [hn]
  have ht := lastcheck h (i := 255) (by rw [hc.1])
  have hn := (Nat.cast_le (α := ℝ)).mpr ht.1
  rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_sub ht.2] at hn
  rw [offset_next,gradient,axis_inc]
  unfold axis ordinateRow
  push_cast at *
  linarith only [hn]

theorem Slopes.decrease {Y : ℕ → ℝ} (h : Slopes Y) {i j : ℕ}
    (hi : i ≤ j) (hj : j < 256) : gradient Y j ≤ gradient Y i := by
  induction j,hi using Nat.le_induction with
  | base => exact le_rfl
  | succ j _ ih => exact le_trans (h.fall _ hj) (ih (by omega))

theorem Slopes.increase {Y : ℕ → ℝ} (h : Slopes Y) {i j : ℕ}
    (hi : i ≤ j) (hj : j < 256) : offset Y i ≤ offset Y j := by
  induction j,hi using Nat.le_induction with
  | base => exact le_rfl
  | succ j _ ih =>
    apply le_trans (ih (by omega))
    rw [offset_next,offset]
    exact sub_le_sub_left (mul_le_mul_of_nonneg_right (h.fall j hj) (axis_pos (by omega)).le) _

theorem Slopes.balanced {Y : ℕ → ℝ} (h : Slopes Y) {i : ℕ} (hi : i < 256) :
    offset Y i ≤ 65536 * gradient Y i :=
  (h.increase (by omega : i ≤ 255) (by decide)).trans
    (h.meet.trans (mul_le_mul_of_nonneg_left (h.decrease (by omega) (by decide)) (by norm_num)))

end Wits.Gaussian.V14.FitPath
end
end

/- V14FitPathRows -/
section
noncomputable section
namespace Wits.Gaussian.V14.FitPath
open Local Local.Route
set_option maxHeartbeats 40000000
set_option maxRecDepth 7500
set_option Elab.async false

end Wits.Gaussian.V14.FitPath
end
end

/- V14FitPathDual -/
section
noncomputable section
namespace Wits.Gaussian.V14.FitPath
open Local Local.Route
set_option maxHeartbeats 3200000
set_option Elab.async false

variable {Y : ℕ → ℝ} {i j : ℕ} {x y : ℝ}

theorem Slopes.optimize (h : Slopes Y) (hi : Fits i x y) (hj : j < 256) :
    fee Y i x y ≤ fee Y j x y := by
  rcases le_total i j with hl|hr
  · induction j,hl using Nat.le_induction with
    | base => exact le_rfl
    | succ k hk ih =>
      refine le_trans (ih (by omega)) ?_
      have ht : y ≤ x * axis (k+1) := hi.2.2.2.2.trans
        (mul_le_mul_of_nonneg_left (by unfold axis; gcongr) hi.2.1)
      rw [fee_upper,fee_lower Y (k+1)]
      exact add_le_add le_rfl (mul_le_mul_of_nonpos_left (h.fall _ hj) (sub_nonpos.mpr ht))
  induction i,hr using Nat.le_induction generalizing y with
  | base => exact le_rfl
  | succ k hk ih =>
    have hu := hi.1
    have hm : Fits k x (x*axis (k+1)) :=
      ⟨by omega,hi.2.1,mul_nonneg hi.2.1 (axis_pos (by omega)).le,
       mul_le_mul_of_nonneg_left (axis_step _).le hi.2.1,le_rfl⟩
    have hp := ih hm
    rw [fee_upper] at hp
    rw [fee_lower]
    have ht := mul_le_mul_of_nonneg_left (h.decrease (by omega : j ≤ k+1) hu)
      (sub_nonneg.mpr hi.2.2.2.1)
    unfold fee at hp ⊢
    linarith only [hp,ht]

def lineBill (Y : ℕ → ℝ) (i : ℕ) (x y : ℝ) := fee Y i x (65536*y)/10^8

theorem Slopes.flip (h : Slopes Y) (hi : i < 256) (hx : y ≤ x) :
    lineBill Y i x y ≤ lineBill Y i y x := by
  unfold lineBill fee
  apply div_le_div_of_nonneg_right _ (by norm_num)
  linarith only [mul_nonneg (sub_nonneg.mpr hx) (sub_nonneg.mpr (h.balanced hi))]

def allLines (Y : ℕ → ℝ) (x y b : ℝ) :=
  ∀ i < 256, b ≤ lineBill Y i x y ∧ b ≤ lineBill Y i y x

theorem line_equiv {b : ℝ} (h : Slopes Y)
    (hf : Fits i (max x y) (65536*min x y)) :
    b ≤ lineBill Y i (max x y) (min x y) ↔ allLines Y x y b := by
  constructor
  · intro hb j hj
    have hh : b ≤ lineBill Y j (max x y) (min x y) :=
      hb.trans (div_le_div_of_nonneg_right (h.optimize hf hj) (by norm_num))
    have hr := hh.trans (h.flip hj min_le_max)
    rcases le_total x y with hx|hx
    · rw [max_eq_right hx,min_eq_left hx] at hh hr
      exact ⟨hr,hh⟩
    rw [max_eq_left hx,min_eq_right hx] at hh hr
    exact ⟨hh,hr⟩
  intro hb
  rcases le_total x y with hx|hx
  · rw [max_eq_right hx,min_eq_left hx]
    exact (hb i hf.1).2
  rw [max_eq_left hx,min_eq_right hx]
  exact (hb i hf.1).1

theorem charge_iff {l : List ℕ} (h : checked l = true) (hs : Slopes (ordinateRow l))
    (p q : ℕ) (z : ℤ) :
    z ≤ (charge l p q:ℤ) ↔ allLines (ordinateRow l) p q z := by
  have hf := band_fits (min_le_max : min p q ≤ max p q)
  rw [charge,charge_price h min_le_max,Price,Int.le_floor]
  have hm : ((min p q:ℕ):ℝ) ≤ max p q := by exact_mod_cast (min_le_max : min p q ≤ max p q)
  rw [max_eq_left hm,min_eq_right hm]
  rw [Nat.cast_max,Nat.cast_min] at hf ⊢
  exact line_equiv hs hf

end Wits.Gaussian.V14.FitPath
end
end

/- V14FitPathSplit -/
section
noncomputable section
namespace Wits.Gaussian.V14.FitPath
open Local Local.Route Local.Table Local.Chain Local.Location Local.Marked
set_option maxHeartbeats 3200000
set_option Elab.async false

variable {α β : Type} {A : Finset α} {B : Finset β} {Y : ℕ → ℝ} {l : List ℕ}

/-- Cost of a single affine support, with the two directions corresponding to
    which signal has the smaller mass. -/
def rate (Y : ℕ → ℝ) (i : ℕ) (b : Bool) :=
  if b then offset Y i / 10^8 else 65536*gradient Y i / 10^8

theorem bill_iff (x y z : ℝ) :
    allLines Y x y z ↔ ∀ i < 256, ∀ b, z ≤ x*rate Y i b + y*rate Y i (!b) := by
  constructor
  · intro h i hi b
    obtain ⟨ha,hb⟩ := h i hi
    unfold lineBill fee at ha hb
    cases b <;> simp [rate] <;> linarith only [ha,hb]
  intro h i hi
  have ha := h i hi true
  have hb := h i hi false
  simp [rate] at ha hb
  unfold lineBill fee
  constructor <;> linarith only [ha,hb]

def separate (Y : ℕ → ℝ) (A : Finset α) (B : Finset β) (x : α → ℕ) (y : β → ℕ)
    (P : α → ℤ) (Q : β → ℤ) (target : ℤ) :=
  ∀ i < 256, ∀ b, ∃ t : ℝ,
    (∀ a ∈ A, t ≤ P a + (x a:ℝ)*rate Y i b) ∧
    (∀ a ∈ B, target-t ≤ Q a + (y a:ℝ)*rate Y i (!b))

theorem reduce_pair (hc : checked l = true) (hs : Slopes (ordinateRow l)) (ha : A.Nonempty)
    (x : α → ℕ) (y : β → ℕ) (P : α → ℤ) (Q : β → ℤ) (target : ℤ) :
    (∀ u ∈ A, ∀ v ∈ B, target ≤ P u + Q v + (charge l (x u) (y v):ℤ)) ↔
    separate (ordinateRow l) A B x y P Q target := by
  constructor
  · intro h i hi b
    obtain ⟨u,hu,hm⟩ := Finset.exists_min_image A
      (fun u => (P u:ℝ) + (x u:ℝ)*rate (ordinateRow l) i b) ha
    refine ⟨_,hm,?_⟩
    intro v hv
    have ht := h u hu v hv
    have he := sub_le_iff_le_add'.mpr ht
    rw [charge_iff hc hs,bill_iff] at he
    have hf := he i hi b
    push_cast at hf
    linarith only [hf]
  intro h u hu v hv
  rw [← sub_le_iff_le_add',charge_iff hc hs,bill_iff]
  intro i hi b
  obtain ⟨t,hx,hy⟩ := h i hi b
  push_cast
  linarith only [hx u hu,hy v hv]

theorem grouped_bill {a b u v : Vertex} (ha : grouped u a) (hb : incomingGroup v b)
    (hg : green a) (hf : green b) :
    shortFee u v = baseline (betweenSet a b) 45000000 +
      charge (tableList (coord b-coord a).toNat) (massKey u) (massKey v) := by
  obtain ⟨_,_,ha'⟩ := hg
  obtain ⟨_,_,hb'⟩ := hf
  rw [← fee_at_key,grouped_fee ha hb,virtualFee,ha',hb']
  
end Wits.Gaussian.V14.FitPath
end
end

/- V14FitPathContact -/
section
noncomputable section
namespace Wits.Gaussian.V14.FitPath.Contact
open Local Local.Route Local.Table Local.Chain Local.Location Local.Marked
set_option maxHeartbeats 2700000
set_option Elab.async false

variable {s p q : ℕ} {u v : Vertex} {z : ℤ}

def ordinates (s : ℕ) := ordinateRow (tableList s)

/-- For the true path fee, testing all supports suffices even without the
    separate concavity checks on the serialized candidate rows. -/
theorem pay (h : allLines (ordinates s) p q z) :
    z ≤ (charge (tableList s) p q:ℤ) := by
  have hf := band_fits (min_le_max : min p q ≤ max p q)
  rw [charge,bill_formula _ min_le_max,Price,Int.le_floor]
  have hm : ((min p q:ℕ):ℝ) ≤ max p q := by exact_mod_cast (min_le_max : min p q ≤ max p q)
  rw [max_eq_left hm,min_eq_right hm]
  rw [Nat.cast_max,Nat.cast_min] at hf ⊢
  rcases le_total (p:ℝ) (q:ℝ) with hx|hx
  · rw [max_eq_right hx,min_eq_left hx]
    exact (h _ hf.1).2
  rw [max_eq_left hx,min_eq_right hx]
  exact (h _ hf.1).1

def cumulative (x : ℤ) : ℤ :=
  (zMass (Finset.Icc (-800) x) pointMass : ℤ)

theorem sum_gap (he : legal u v) :
    cumulative (hi u) + zMass (betweenSet u v) pointMass = cumulative (lo v-1) := by
  have ha := (surrounding u).2.2.1
  have hb : -600 ≤ coord u := by unfold coord; omega
  have hc := separated_blocks he
  have hd : Disjoint (Finset.Icc (-800) (hi u)) (betweenSet u v) := by
    rw [Finset.disjoint_left]
    intro k hk hl
    simp only [betweenSet,Finset.mem_Icc,Finset.mem_Ioo] at hk hl
    omega
  have hh : Finset.Icc (-800) (lo v-1) = Finset.Icc (-800) (hi u) ∪ betweenSet u v := by
    ext
    simp only [betweenSet,Finset.mem_Icc,Finset.mem_Ioo,Finset.mem_union]
    omega
  unfold cumulative zMass
  rw [hh,Finset.sum_union hd,Nat.cast_add]

theorem gap_price (he : legal u v) :
    45*(cumulative (lo v-1)-cumulative (hi u)) ≤
      100*(baseline (betweenSet u v) 45000000:ℤ) + 99 := by
  have hh := sum_gap he
  rw [baseline,Route.pay,show (10:ℕ)^8=100000000 by decide]
  omega

theorem true_pay {P Q T : ℤ} (hg : green u) (hf : green v) (he : legal u v)
    (hs : (coord v-coord u).toNat = s)
    (h : ∀ i < 256, ∀ b : Bool,
      100*(T:ℝ)+99 ≤ 100*P+100*Q+
        45*((cumulative (lo v-1):ℝ) - cumulative (hi u))+
        100*((massKey u:ℝ)*rate (ordinates s) i b + (massKey v:ℝ)*rate (ordinates s) i (!b))) :
    T ≤ P + Q + (shortFee u v:ℤ) := by
  obtain ⟨_,_,hu⟩ := hg
  obtain ⟨_,_,hv⟩ := hf
  rw [←fee_at_key,virtualFee,hu,hv,hs]
  dsimp only
  rw [Nat.cast_add,←add_assoc,←sub_le_iff_le_add']
  apply pay
  rw [bill_iff]
  intro i hi b
  have ht := Int.cast_le (R:=ℝ) |>.mpr (gap_price he)
  push_cast at ht ⊢
  linarith only [h i hi b,ht]

end Wits.Gaussian.V14.FitPath.Contact
end
end

