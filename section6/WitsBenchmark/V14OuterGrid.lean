/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14OuterQuantities
public import WitsBenchmark.V14OuterHalfAxis_M

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Outer
set_option maxRecDepth 12000
set_option maxHeartbeats 4200000
open V13 V13.Flow
variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable {p : ι → ℝ} {D₀ : ι → ι → ℝ} {W : ι → ℝ} {i : ι}

def Narrow.Columns (p : ι → ℝ) (D₀ : ι → ι → ℝ) (W : ι → ℝ) (i : ι) : Prop :=
  odds p D₀ W 1.4 i ≤ 0.06 ∧
  odds p D₀ W 1.65 i ≤ 0.35 ∧
  odds p D₀ W 1.70 i ≤ 0.5 ∧
  odds p D₀ W 1.75 i ≤ 0.72 ∧
  odds p D₀ W 1.80 i ≤ 1.06 ∧
  odds p D₀ W 1.85 i ≤ 1.56 ∧
  odds p D₀ W 1.90 i ≤ 2.29 ∧
  odds p D₀ W 1.95 i ≤ 3.38 ∧
  odds p D₀ W 2.00 i ≤ 4.98 ∧
  odds p D₀ W 2.10 i ≤ 10.82 ∧
  odds p D₀ W 2.20 i ≤ 23.53 ∧
  odds p D₀ W 2.3 i ≤ 51.16

theorem Narrow.select (h : Narrow.Columns p D₀ W i) {x : ℝ} (hx : |x| ≤ 2.3) :
    ∃ z, |x| ≤ z ∧ z ≤ 2.3 ∧ odds p D₀ W z i ≤ Narrow.threshold |x| := by
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11⟩ := h
  unfold Narrow.threshold
  split_ifs with r0 r1 r2 r3 r4 r5 r6 r7 r8 r9 r10
  · exact ⟨1.4,r0,by norm_num,h0⟩
  · exact ⟨1.65,r1,by norm_num,h1⟩
  · exact ⟨1.70,r2,by norm_num,h2⟩
  · exact ⟨1.75,r3,by norm_num,h3⟩
  · exact ⟨1.80,r4,by norm_num,h4⟩
  · exact ⟨1.85,r5,by norm_num,h5⟩
  · exact ⟨1.90,r6,by norm_num,h6⟩
  · exact ⟨1.95,r7,by norm_num,h7⟩
  · exact ⟨2.00,r8,by norm_num,h8⟩
  · exact ⟨2.10,r9,by norm_num,h9⟩
  · exact ⟨2.20,r10,by norm_num,h10⟩
  · exact ⟨2.3,hx,by norm_num,h11⟩

def Wide.Columns (p : ι → ℝ) (D₀ : ι → ι → ℝ) (W : ι → ℝ) (i : ι) : Prop :=
  odds p D₀ W 1.4 i ≤ 0.0271 ∧
  odds p D₀ W 1.65 i ≤ 0.1953 ∧
  odds p D₀ W 1.70 i ≤ 0.2901 ∧
  odds p D₀ W 1.75 i ≤ 0.4310 ∧
  odds p D₀ W 1.80 i ≤ 0.6404 ∧
  odds p D₀ W 1.85 i ≤ 0.9515 ∧
  odds p D₀ W 1.90 i ≤ 1.4137 ∧
  odds p D₀ W 1.95 i ≤ 2.1005 ∧
  odds p D₀ W 2.00 i ≤ 3.1210 ∧
  odds p D₀ W 2.10 i ≤ 6.8904 ∧
  odds p D₀ W 2.20 i ≤ 15.2124 ∧
  odds p D₀ W 2.3 i ≤ 33.5859

theorem Wide.select (h : Wide.Columns p D₀ W i) {x : ℝ} (hx : |x| ≤ 2.3) :
    ∃ z, |x| ≤ z ∧ z ≤ 2.3 ∧ odds p D₀ W z i ≤ Wide.threshold |x| := by
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11⟩ := h
  unfold Wide.threshold
  split_ifs with r0 r1 r2 r3 r4 r5 r6 r7 r8 r9 r10
  · exact ⟨1.4,r0,by norm_num,h0⟩
  · exact ⟨1.65,r1,by norm_num,h1⟩
  · exact ⟨1.70,r2,by norm_num,h2⟩
  · exact ⟨1.75,r3,by norm_num,h3⟩
  · exact ⟨1.80,r4,by norm_num,h4⟩
  · exact ⟨1.85,r5,by norm_num,h5⟩
  · exact ⟨1.90,r6,by norm_num,h6⟩
  · exact ⟨1.95,r7,by norm_num,h7⟩
  · exact ⟨2.00,r8,by norm_num,h8⟩
  · exact ⟨2.10,r9,by norm_num,h9⟩
  · exact ⟨2.20,r10,by norm_num,h10⟩
  · exact ⟨2.3,hx,by norm_num,h11⟩

structure Table (p : ι → ℝ) (D₀ : ι → ι → ℝ) (W : ι → ℝ) (i : ι) : Prop where
  first : height p D₀ W 1.4 i ≤ 0.84
  second : height p D₀ W 1.65 i ≤ 3.10
  narrow : W i = 0.42 → Narrow.Columns p D₀ W i
  wide : W i = 0.52 → Wide.Columns p D₀ W i

end Wits.Gaussian.V14.Outer
