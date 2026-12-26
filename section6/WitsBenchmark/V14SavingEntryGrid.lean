/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14SavingStart
public import WitsBenchmark.V14GeoCells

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

variable {q i j : ℝ}

structure EntryPoint (a q D V : ℝ) : Prop where
  a_mem : a ∈ Ioo (4:ℝ) 11.222
  q_mem : q ∈ Ioo (2.15:ℝ) 4.15
  pos : 0 < D
  dist : q+D ∈ Ioo (4.60:ℝ) 8.15
  risk : V ∈ Ico (0:ℝ) 0.32
  price_low : 0.03832*q^2 ≤ V+0.04*D^2
  price_high : V+0.04*D^2 ≤ 0.16+0.04*q^2

structure EntryGrid (a q D V i j α k : ℝ) : Prop where
  a_index : i ∈ Icc (0:ℝ) 73
  q_index : j ∈ Icc (86:ℝ) 166
  D_index : α ∈ Icc (0:ℝ) 200
  V_index : k ∈ Icc (0:ℝ) 31
  a_mem : 10*(a-4) ∈ Ico i (i+1)
  q_mem : 40*q ∈ Ico j (j+1)
  D_mem : 40*D ∈ Ico α (α+1)
  V_mem : 100*V ∈ Ico k (k+1)

theorem entry_grid (h : EntryPoint a q D V) :
    ∃ i j α k : ℤ, EntryGrid a q D V i j α k := by
  have hD := grid_extent h.pos.le (by linarith [h.q_mem.1]) h.q_mem.2.le
    (distance_cap h.risk.1 h.price_high)
  obtain ⟨ha,hu⟩ := Geo.lower_index (l:=0) (r:=74) (x:=10*(a-4))
    (by norm_num;linarith [h.a_mem.1]) (by norm_num;linarith [h.a_mem.2])
  obtain ⟨hq,hv⟩ := Geo.lower_index (l:=86) (r:=167) (x:=40*q)
    (by norm_num;linarith [h.q_mem.1]) (by norm_num;linarith [h.q_mem.2])
  obtain ⟨hd,hw⟩ := Geo.lower_index (l:=0) (r:=201) (x:=40*D)
    (by norm_num;linarith [h.pos]) (by norm_num;linarith)
  obtain ⟨hr,hx⟩ := Geo.lower_index (l:=0) (r:=32) (x:=100*V)
    (by norm_num;linarith [h.risk.1]) (by norm_num;linarith [h.risk.2])
  norm_num at ha hq hd hr
  refine ⟨⌊10*(a-4)⌋,⌊40*q⌋,⌊40*D⌋,⌊100*V⌋,?_,?_,?_,?_,hu,hv,hw,hx⟩
  · exact ⟨by exact_mod_cast ha.1,ha.2⟩
  · exact ⟨by exact_mod_cast hq.1,hq.2⟩
  · exact ⟨by exact_mod_cast hd.1,hd.2⟩
  · exact ⟨by exact_mod_cast hr.1,hr.2⟩

def retained (j α k : ℝ) : Prop :=
  184 ≤ j+α+2 ∧ j+α ≤ 326 ∧ 958*j^2 ≤ 1000*(400*(k+1)+(α+1)^2) ∧
    400*k+α^2 ≤ 6400+(j+1)^2

theorem entry_retain (h : EntryPoint a q D V) (c : EntryGrid a q D V i j α k) :
    retained j α k := by
  obtain ⟨h₁,h₂⟩ := c.q_mem
  obtain ⟨h₃,h₄⟩ := c.D_mem
  obtain ⟨h₅,h₆⟩ := c.V_mem
  have hq : 0 ≤ j := by linarith only [c.q_index.1]
  have hd := c.D_index.1
  exact ⟨by linarith only [h.dist.1,h₂,h₄],by linarith only [h.dist.2,h₁,h₃],
    by linarith only [pow_le_pow_left₀ hq h₁ 2,pow_le_pow_left₀ (hd.trans h₃) h₄.le 2,
      h₆,h.price_low],
    by linarith only [pow_le_pow_left₀ hd h₃ 2,pow_le_pow_left₀ (hq.trans h₁) h₂.le 2,
      h₅,h.price_high]⟩

def scrutinize (i j α k : ℝ) : Prop :=
  j+α ≤ 210 ∨ j ≤ 98 ∨ 24 ≤ k ∨
    (22 ≤ k ∧ 25840000 ≤ (8200+200*i+50*(j+α+2))*1000+103*50*(α+1))

theorem entry_test {k : ℤ} (c : EntryGrid a q D V i j α k) (h : ¬scrutinize i j α k) :
    EntryTests a q D V := by
  unfold scrutinize at h
  push_neg at h
  obtain ⟨h₁,h₂,h₃,h₄⟩ := h
  have hn : (k:ℝ) ≤ 23 := by
    have ht : k < 24 := by exact_mod_cast h₃
    exact_mod_cast (show k ≤ 23 by omega)
  refine ⟨by linarith only [h₁,c.q_mem.1,c.D_mem.1],
    by linarith only [h₂,c.q_mem.1],?_,?_⟩
  · exact lt_of_not_ge (fun hu => by linarith only [hn,hu,c.V_mem.2])
  · intro hu
    by_contra! hh
    have hk : (22:ℝ) ≤ k := by
      have ht : (21:ℝ) < k := by linarith only [hh,c.V_mem.2]
      have hv : 21 < k := by exact_mod_cast ht
      exact_mod_cast (show 22 ≤ k by omega)
    have h₅ := h₄ hk
    linarith only [h₅,hu,c.a_mem.2,c.q_mem.2,c.D_mem.2]

end Wits.Gaussian.V14.Saving
