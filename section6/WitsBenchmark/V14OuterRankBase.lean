/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14OuterPressure

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Outer
set_option maxHeartbeats 4500000
set_option maxRecDepth 12000
open V13

namespace Ranking
/- Cut statistics and the exact arithmetic of projection from a retained grid row. -/
structure State where
  c : ℝ
  g : ℝ
  e : ℝ
  dl : ℝ
  dr : ℝ
  L : ℝ
  R : ℝ

def atCut (c prev next m₁ m₂ : ℝ) : State :=
  ⟨c,m₂-m₁,c-(m₂+m₁)/2,c-m₁,m₂-c,c-prev,next-c⟩

structure Box where
  gl : ℕ
  gh : ℕ
  el : ℕ
  eh : ℕ
  dl : ℕ
  dh : ℕ
  lh : ℕ
  rl : ℕ
  rh : ℕ

def Den : ℕ := 2^100
def read (d i : ℕ) := (i:ℝ)/(d:ℝ)

def Fit (x : State) (d : ℕ) (a : Box) : Prop :=
  read d a.gl ≤ 1000000*x.g ∧ 1000000*x.g ≤ read d a.gh ∧
  read d a.el ≤ 1000000*(x.e+1) ∧ 1000000*(x.e+1) ≤ read d a.eh ∧
  read d a.dl ≤ 1000000*x.dr ∧ 1000000*x.dr ≤ read d a.dh ∧
  1000000*x.L ≤ read d a.lh ∧ read d a.rl ≤ 1000000*x.R ∧ 1000000*x.R ≤ read d a.rh

def contains (b a : Box) : Bool :=
  decide (Den*b.gl ≤ a.gl) && decide (a.gh ≤ Den*b.gh) &&
  decide (Den*b.el ≤ a.el) && decide (a.eh ≤ Den*b.eh) &&
  decide (Den*b.dl ≤ a.dl) && decide (a.dh ≤ Den*b.dh) &&
  decide (a.lh ≤ Den*b.lh) && decide (Den*b.rl ≤ a.rl) && decide (a.rh ≤ Den*b.rh)

variable {i j : ℕ} {a b : Box} {x : State}

theorem lower (h : Den*i ≤ j) : read 1 i ≤ read Den j := by
  have ht : (Den:ℝ)*(i:ℝ) ≤ j := by exact_mod_cast h
  unfold read
  rw [Nat.cast_one,div_one,le_div_iff₀ (by unfold Den;positivity),mul_comm]
  exact ht

theorem upper (h : j ≤ Den*i) : read Den j ≤ read 1 i := by
  have ht : (j:ℝ) ≤ Den*(i:ℝ) := by exact_mod_cast h
  unfold read
  rw [Nat.cast_one,div_one,div_le_iff₀ (by unfold Den;positivity),mul_comm]
  exact ht

theorem Fit.enlarge (hx : Fit x Den a) (h : contains b a = true) : Fit x 1 b := by
  simp only [contains,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨h₁,h₂⟩,h₃⟩,h₄⟩,h₅⟩,h₆⟩,h₇⟩,h₈⟩,h₉⟩ := h
  obtain ⟨t₁,t₂,t₃,t₄,t₅,t₆,t₇,t₈,t₉⟩ := hx
  exact ⟨(lower h₁).trans t₁,t₂.trans (upper h₂),(lower h₃).trans t₃,t₄.trans (upper h₄),
    (lower h₅).trans t₅,t₆.trans (upper h₆),t₇.trans (upper h₇),(lower h₈).trans t₈,t₉.trans (upper h₉)⟩

structure Entry where
  index : ℕ
  first : ℕ
  last : ℕ
  el : ℕ
  eh : ℕ
  dl : ℕ
  dh : ℕ
  lh : ℕ
  rl : ℕ
  rh : ℕ

def Entry.box (a : Entry) : Box :=
  ⟨Den*((2100+a.first)*2000),Den*((2101+a.last)*2000),a.el,a.eh,a.dl,a.dh,a.lh,a.rl,a.rh⟩

def Entry.covers (r : Entry) (x : State) : Prop :=
  (r.index:ℝ) ≤ 80*x.c ∧ 80*x.c ≤ r.index+1 ∧ Fit x Den r.box

structure Query where
  lo : ℕ
  hi : ℕ
  box : Box

def Query.hit (q : Query) (r : Entry) : Bool :=
  decide (q.lo*2 ≤ (r.index+1)*25) && decide (r.index*25 ≤ q.hi*2)

def Query.test (q : Query) (r : Entry) : Bool :=
  !(q.hit r) || contains q.box r.box

def Query.support (q : Query) (x : State) : Prop :=
  (q.lo:ℝ) ≤ 1000*x.c ∧ 1000*x.c ≤ q.hi

theorem Query.obtain_fit {q : Query} {r : Entry}
    (h : q.test r = true) (hr : r.covers x) (hq : q.support x) : Fit x 1 q.box := by
  have h₁ : (q.lo:ℝ)*2 ≤ (r.index+1:ℝ)*25 := by linarith only [hr.2.1,hq.1]
  have h₂ : (r.index:ℝ)*25 ≤ (q.hi:ℝ)*2 := by linarith only [hr.1,hq.2]
  have he : q.hit r = true := by
    simp only [hit,Bool.and_eq_true,decide_eq_true_eq]
    exact ⟨by exact_mod_cast h₁,by exact_mod_cast h₂⟩
  rw [test,he] at h
  exact hr.2.2.enlarge h
end Ranking

end Wits.Gaussian.V14.Outer
