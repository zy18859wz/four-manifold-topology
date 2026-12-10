import EmbeddedSurfaces.Geometry.SeedFirstOddSurface

/-! An explicit horizontal displacement of the odd odd-genus access arc
in the square page. The entire displaced family avoids the paired ports. -/
noncomputable section
open Set Function Topology ContinuousMap
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000
namespace EmbeddedSurfaces.Geometry.Seed.FirstOddStrip
open ProductMarking PageBoundary HeightBall PolygonTransport FirstOddCut
attribute [local irreducible] ProductMarking.actual Seed.surface Seed.level
variable (r : ℕ)
local notation "g" => (2*r+1)
private def banks : Set Square := ⋃ (i : Fin g) (b : Bool),range (port i b)
private theorem banks_compact : IsCompact (banks r) :=
  isCompact_iUnion fun i => isCompact_iUnion fun b => isCompact_range (port i b).continuous
private theorem off_bank (z : Square) (hz : z∈ banks r) : offset r z.val ≠ 0 := by
  rcases mem_iUnion.mp hz with ⟨i,h⟩
  rcases mem_iUnion.mp h with ⟨b,u,rfl⟩
  intro he
  obtain ⟨t,ht⟩:=(on_line r _).mpr he
  apply OddAccess.avoids r t i
  refine ⟨u,?_⟩
  cases b
  · exact ht.symm
  · exact (identified i false u).trans ht.symm
private theorem tip_bound : |(OddAccess.tip r).val.1| < 1 := by
  have hs:=banks_opposite r
  change (bank r false).val.1-((1+1)/2)*(OddAccess.tip r).val.1<0 ∧
    0<(bank r true).val.1-((1+1)/2)*(OddAccess.tip r).val.1 at hs
  have lo := (abs_le.mp (max_le_iff.mp (show max |(bank r false).val.1| |(bank r false).val.2|≤1 from
    mem_closedBall_zero_iff.mp (bank r false).property)).1).1
  have hi := (abs_le.mp (max_le_iff.mp (show max |(bank r true).val.1| |(bank r true).val.2|≤1 from
    mem_closedBall_zero_iff.mp (bank r true).property)).1).2
  exact abs_lt.mpr ⟨by linarith [hs.1],by linarith [hs.2]⟩
private theorem width_exists : ∃ d : ℝ, 0<d ∧ d+|(OddAccess.tip r).val.1|<1 ∧
    ∀ z∈banks r, d < |offset r z.val| := by
  have cont : Continuous (fun z : Square => offset r z.val) := by unfold FirstOddCut.offset; fun_prop
  let K:=(fun z : Square => offset r z.val) '' banks r
  have closed : IsClosed K := ((banks_compact r).image cont).isClosed
  have avoids : 0∈Kᶜ := by rintro ⟨z,hz,e⟩; exact off_bank r z hz e
  obtain ⟨ε,hε,hb⟩:=Metric.mem_nhds_iff.mp (closed.isOpen_compl.mem_nhds avoids)
  let d:=min (ε/2) ((1-|(OddAccess.tip r).val.1|)/2)
  have hp : 0<d:= lt_min (by linarith) (by linarith [tip_bound r])
  refine ⟨d,hp,by linarith [min_le_right (ε/2) ((1-|(OddAccess.tip r).val.1|)/2),tip_bound r],?_⟩
  intro z hz
  by_contra! h
  have hm:offset r z.val∈Metric.ball 0 ε := by
    rw [Metric.mem_ball,Real.dist_eq,sub_zero]; linarith [min_le_left (ε/2) ((1-|(OddAccess.tip r).val.1|)/2)]
  exact hb hm ⟨z,hz,rfl⟩

def width := Classical.choose (width_exists r)
theorem width_props : 0<width r ∧ width r+|(OddAccess.tip r).val.1|<1 ∧
    ∀ z∈banks r, width r < |offset r z.val| := Classical.choose_spec (width_exists r)

def shift (s : unitInterval) := width r*(2*s.val-1)
theorem shift_bound (s : unitInterval) : |shift r s|≤width r := by
  rw [shift,abs_mul,abs_of_pos (width_props r).1]
  simpa using mul_le_mul_of_nonneg_left (abs_le.mpr ⟨by linarith [s.property.1],by linarith [s.property.2]⟩ :
    |2*s.val-1|≤1) (width_props r).1.le

def translated (u s : unitInterval) : Square :=
  ⟨(u.val*(OddAccess.tip r).val.1+shift r s,2*u.val-1),by
    rw [mem_closedBall_zero_iff]; change max |u.val*(OddAccess.tip r).val.1+shift r s| |2*u.val-1|≤1
    apply max_le
    · calc
        _ ≤ |u.val * (OddAccess.tip r).val.1|+|shift r s| := abs_add_le _ _
        _ ≤ |(OddAccess.tip r).val.1|+width r := by
          rw [abs_mul,abs_of_nonneg u.property.1]; exact add_le_add (by simpa using (mul_le_mul_of_nonneg_right u.property.2 (abs_nonneg _))) (shift_bound r s)
        _ ≤ 1 := by linarith [(width_props r).2.1]
    · exact abs_le.mpr ⟨by linarith [u.property.1],by linarith [u.property.2]⟩⟩

theorem translated_cont : Continuous (fun p : unitInterval×unitInterval => translated r p.1 p.2) := by
  apply Continuous.subtype_mk; unfold shift; fun_prop

theorem translated_offset (u s : unitInterval) : offset r (translated r u s).val=shift r s := by
  change u.val*(OddAccess.tip r).val.1+shift r s-((2*u.val-1+1)/2)*(OddAccess.tip r).val.1=_; ring

theorem translated_off (u s : unitInterval) (i : Fin g) (b : Bool) (v : unitInterval) :
    translated r u s ≠ port i b v := by
  intro e
  have h:translated r u s∈banks r := mem_iUnion.mpr ⟨i,mem_iUnion.mpr ⟨b, v,e.symm⟩⟩
  have bad:=(width_props r).2.2 _ h
  rw [translated_offset] at bad
  exact bad.not_ge (shift_bound r s)

theorem translated_center (u : unitInterval) : translated r u FirstChords.half=OddAccess.segment r u := by
  apply Subtype.ext; apply Prod.ext
  · change u.val*_+width r*(2*(1/2)-1)=u.val*_; ring
  · rfl

end EmbeddedSurfaces.Geometry.Seed.FirstOddStrip
#print axioms EmbeddedSurfaces.Geometry.Seed.FirstOddStrip.translated_off
