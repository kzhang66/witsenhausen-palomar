/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14NewRapidRows40Upper27
public import WitsBenchmark.V14CP54Final

@[expose] public section

open MeasureTheory ProbabilityTheory Set
noncomputable section
namespace Wits.Gaussian.V14.Geo.OuterTrial.Rows34
open Parameters Local Local.Low TableBound Trace Packet Central Saving.Near
open FineGate.Force FineGate.Force.Curved.Rows60Fine FineGate.Force.Curved.CutBills
set_option maxHeartbeats 20000000
set_option maxRecDepth 54000
set_option Elab.async false
variable {p : Parameters} {T : ℝ → ℝ} {A s i j k : ℕ} {m L β ξ c y w r a q u : ℝ}
variable {B x h l U K H z n W : ℕ}

def Below (A K : ℕ) : Prop :=
  ∀ {p : Parameters} {s i j k : ℕ} {m L β ξ c y w : ℝ}, p.σ=5 →
    RowCode s m L β ξ c → A ≤ s → s < 40 →
      Necessary p false s i j k m L β ξ c y w → k < K

theorem below70 (A : ℕ) : Below A 70 :=
  fun hp hr _ hS hn => FineGate.Force.Curved.CutBills.below70 hp hr hS hn

theorem lift_real (hA : 8 ≤ A) (hK : 27 ≤ K) (hb : Below A K)
    (ht : T ∈ p.canonical) (hp : p.σ=5) (hk : p.k=0.2)
    (hi : IncomingData T (R (p.fit T)) r a) (ha : a ∈ Icc (centerLo A) 28.75)
    (ho : Reach T (R (p.fit T)) a q) (hq : 1.2 < q)
    (hu : q < goal a (R (p.fit T) a)) (hc : Candidate T (R (p.fit T)) a q u) :
    R (p.fit T) u < (K:ℝ)/100 := by
  have h₀ : (27:ℝ) ≤ K := by exact_mod_cast hK
  rcases lt_or_ge a 20 with hx|hx
  · have h₁ : 12 ≤ a := by
      have hh := ha.1
      unfold centerLo at hh
      linarith only [hh,show (8:ℝ) ≤ A by exact_mod_cast hA]
    let s := ⌊4*(a-10)⌋₊
    have hs : A ≤ s := by
      apply Nat.le_floor
      have he := ha.1
      unfold centerLo at he
      linarith only [he]
    have he : a ∈ Icc (centerLo s) (centerHi s) := by
      have h := Nat.floor_le (show 0 ≤ 4*(a-10) by linarith only [h₁])
      have h' := Nat.lt_floor_add_one (4*(a-10))
      unfold centerHi centerLo s
      constructor <;> linarith only [h,h']
    have hS : s < 40 := by
      have h := he.1
      unfold centerLo at h
      exact_mod_cast (show (s:ℝ) < 40 by linarith only [h,hx])
    have h₄ : s < 40 ↔ a < 20 := iff_of_true hS hx
    have h₆ : s < 60 ↔ a < 25 := iff_of_true (by omega) (by linarith only [hx])
    obtain ⟨i,j,k,hh,_⟩ := every_candidate hc hi.risk hq hu
    obtain ⟨m,M,β,ξ,c,hc'⟩ := band_select hi he.2
    have hr := row_code hc' h₄ h₆
    have hn := necessary ht hp hk hi ho (by omega : s < 124) he hc' h₆
      (Rows40.marks hi (by linarith only [h₁])) hq hu hc hh (next:=false) (by simp)
    have hz : (k:ℝ)+1 ≤ K := by exact_mod_cast (show k+1 ≤ K from hb hp hr hs hS hn)
    have hv := hh.vCell.2
    unfold floorV at hv
    linarith only [hv,hz]
  have he := Rows40.actual27 ht hp hk hi ⟨hx,ha.2⟩ ho hq hu hc
  linarith only [h₀,he]

structure Rates where
  e₅ : ℕ
  n₅ : ℕ
  e₇ : ℕ
  n₇ : ℕ
  e₁₀ : ℕ
  n₁₀ : ℕ

def Allowed (t : Rates) (A x : ℕ) : Prop :=
  Lift.Valid (origin A-76) (origin A+x) t.e₅ t.n₅ ∧
  Lift.Valid (origin A-108) (origin A+x) t.e₇ t.n₇ ∧
  Lift.Valid (origin A-146) (origin A+x) t.e₁₀ t.n₁₀
instance (t : Rates) (A x : ℕ) : Decidable (Allowed t A x) := by unfold Allowed;infer_instance

def Paid (t : Rates) (l U h K : ℕ) : Prop :=
  0 < t.e₅+t.n₅ ∧ 0 < t.e₇+t.n₇ ∧ 0 < t.e₁₀+t.n₁₀ ∧
  K ≤ FineGate.Force.Curved.Rows60Fine.budget (t.e₅+t.n₅) l U 5 h ∧
  K ≤ FineGate.Force.Curved.Rows60Fine.budget (t.e₇+t.n₇) l U 7 h ∧
  K ≤ FineGate.Force.Curved.Rows60Fine.budget (t.e₁₀+t.n₁₀) l U 10 h
instance (t : Rates) (l U h K : ℕ) : Decidable (Paid t l U h K) := by unfold Paid;infer_instance

private theorem one_width (hp : p.σ=5) (hs : A ≤ s) (hj : x ≤ j)
    (hw : β=(B:ℝ)/40) (hm : (W:ℝ)/40 ≤ m) (hm' : 0 < m) (hW : W ≤ 146)
    (he : Lift.Valid (origin A-W) (origin A+x) z n) (hz : 0 < z+n)
    (hr : K ≤ FineGate.Force.Curved.Rows60Fine.budget (z+n) l U B h)
    (hl : 101 ≤ l) (hi : l ≤ i) (hu : i ≤ U) (hJ : j ≤ h) (hk : k < K)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  have ha : W < origin A := by unfold origin; omega
  have hf := (Lift.mass hp ha hm he).trans (FineGate.Force.Curved.Rows60Fine.north hp hs hj hm')
  exact FineGate.Force.Curved.Rows60Fine.discard hl hi hu hw hf hz hJ hr hk (fromCell hn)

/-- Separate tail bounds for all three widths covered by a single span test. -/
theorem press {t : Rates} (hp : p.σ=5) (hc : RowCode s m L β ξ c) (hs : A ≤ s)
    (hS : s < 40) (hj : x ≤ j) (hJ : j ≤ h) (ht : Allowed t A x)
    (he : Paid t l U h K) (hl : 101 ≤ l) (hi : l ≤ i) (hu : i ≤ U)
    (hd : j ≤ i) (hk : k < H)
    (hx : K=H ∨ 8800+(h+1)*(h+1) ≤ 400*K+(l-h)*(l-h))
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  have h₀ := (Rows60.exact_price hn.gate hd).1
  have h₁ := Nat.mul_le_mul (show l-h ≤ i-j by omega) (show l-h ≤ i-j by omega)
  have h₂ := Nat.mul_le_mul (Nat.add_le_add_right hJ 1) (Nat.add_le_add_right hJ 1)
  have hK : k < K := by omega
  obtain ⟨h₅,h₇,h₁₀⟩ := ht
  obtain ⟨hz₅,hz₇,hz₁₀,hr₅,hr₇,hr₁₀⟩ := he
  cases hc with
  | short _ =>
    exact one_width (W:=76) (B:=5) hp hs hj (by norm_num) (by norm_num) (by norm_num)
      (by decide) h₅ hz₅ hr₅ hl hi hu hJ hK hn
  | medium _ =>
    exact one_width (W:=108) (B:=7) hp hs hj (by norm_num) (by norm_num) (by norm_num)
      (by decide) h₇ hz₇ hr₇ hl hi hu hJ hK hn
  | long _ =>
    exact one_width (W:=146) (B:=10) hp hs hj (by norm_num) (by norm_num) (by norm_num)
      (by decide) h₁₀ hz₁₀ hr₁₀ hl hi hu hJ hK hn
  | middle _ _ => omega
  | late _ => omega

end Wits.Gaussian.V14.Geo.OuterTrial.Rows34
