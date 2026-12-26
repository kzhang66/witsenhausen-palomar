/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14SavingNearStep

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Saving
open Parameters Local Local.Low Trace Packet
open Real (exp sin cos)
set_option maxHeartbeats 3200000
set_option maxRecDepth 8000
variable {μ : Measure ℝ} [IsProbabilityMeasure μ] {p : Parameters} {T h f : ℝ → ℝ}
variable {a b d e g k l m n r s t u v w x y z θ ρ D V α β : ℝ}

namespace Near
open TableBound
variable {q L θ' ζ c M : ℝ}

def Advances (T f : ℝ → ℝ) :=
  ∀ r a, IncomingData T f r a → a ≤ 41 → ∃ q b, Step T f a q b

theorem using_checks (ht : T ∈ p.canonical) (hs : p.σ=5) (hk : p.k^2=0.04)
    (hj : ∀ r, JoinTwo T (R (p.fit T)) r)
    (hn : ∀ r a, IncomingData T (R (p.fit T)) r a → a ≤ 41 →
      ExteriorTests T (R (p.fit T)) r a) : Advances T (R (p.fit T)) :=
  fun r a hi ha => propagate ht hs hk hj ha hi (hn r a hi ha)

inductive Chain (T f : ℝ → ℝ) : ℕ → ℝ → ℝ → Prop
| start (a : ℝ) : Chain T f 0 a a
| add {n : ℕ} {a q b c : ℝ} : Step T f a q b → Chain T f n b c → Chain T f (n+1) a c

theorem chain_gain {n : ℕ} (h : Chain T f n a b) : a + 4.2*n ≤ b := by
  induction h with
  | start => simp
  | add hs _ ih =>
    rw [Nat.cast_add,Nat.cast_one]
    linarith only [hs.growth,ih]

theorem through {n : ℕ} (h : Advances T f) (ha : IncomingData T f r a)
    (hd : 41 < a+4.2*n) :
    ∃ k ≤ n, ∃ b, Chain T f k a b ∧ 41 < b := by
  induction n generalizing r a with
  | zero =>
    exact ⟨0,le_rfl,a,.start a,by simpa using hd⟩
  | succ n ih =>
    rcases lt_or_ge 41 a with hv|hv
    · exact ⟨0,Nat.zero_le _,a,.start a,hv⟩
    obtain ⟨q,b,hb⟩ := h r a ha hv
    rw [Nat.cast_succ] at hd
    obtain ⟨k,hn,c,hc,he⟩ := ih hb.incoming (by linarith only [hd,hb.growth])
    exact ⟨k+1,Nat.succ_le_succ hn,c,.add hb hc,he⟩

theorem reaches_41 (h : Advances T f) (ha : IncomingData T f r a) :
    ∃ k ≤ 8, ∃ b, Chain T f k a b ∧ 41 < b :=
  through h ha (by norm_num; linarith only [ha.first])

theorem each_center {n : ℕ} (h : Chain T f n a b)
    (hc : Center f x) (ha : a ≤ x) (hb : x < b) : ∃ q y, Step T f x q y := by
  induction h with
  | start => exact (not_lt_of_ge ha hb).elim
  | @add n a q b c hs _ ih =>
    rcases ha.eq_or_lt with he|he
    · subst x
      exact ⟨q,b,hs⟩
    exact ih (no_skip hs hc he) hb

theorem all_after (h : Advances T f) (ha : IncomingData T f r a)
    (hc : Center f x) (hx : x ∈ Icc a 41) :
    ∃! z : ℝ × ℝ, Step T f x z.1 z.2 := by
  obtain ⟨_,_,b,chain,hb⟩ := reaches_41 h ha
  obtain ⟨q,y,hy⟩ := each_center chain hc hx.1 (hx.2.trans_lt hb)
  refine ⟨(q,y),hy,?_⟩
  rintro ⟨v,w⟩ hw
  obtain ⟨rfl,rfl⟩ := step_unique hw hy
  rfl

end Near
end Wits.Gaussian.V14.Saving
