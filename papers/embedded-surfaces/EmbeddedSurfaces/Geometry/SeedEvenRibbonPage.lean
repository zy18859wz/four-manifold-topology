import EmbeddedSurfaces.Geometry.SeedEvenRibbonLines

/-! The open polygonal band is saturated for the page identifications.
Its intersection with the perimeter consists exactly of the two southern
endpoint intervals, independent of the chosen paired port. -/
noncomputable section
open Set Function Topology ContinuousMap
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000
namespace EmbeddedSurfaces.Geometry.Seed.EvenRibbon
open ProductMarking HeightBall FirstChords FirstOddCut PolygonTransport FirstEvenLines PageBoundary
variable {g : ℕ}
def pageBand (i : Fin g) : Set (Page g) :=
  {x | ∃ (b : Bool) (t s : unitInterval), (0<s ∧ s<1) ∧ quotient g (line i b t s)=x}
def feet (g : ℕ) : Set (Page g) := {x | ∃ (b : Bool) (s : unitInterval), (0<s ∧ s<1) ∧ quotient g (southAt (endpoint g b s))=x}
theorem delta_lt {s : unitInterval} (h : 0<s ∧ s<1) : |delta g s|<w g := by
  rw [delta,abs_mul,abs_of_pos w_pos]
  have k: |2*s.val-1|<1:=abs_lt.mpr ⟨by linarith [show 0<s.val from h.1],by linarith [show s.val<1 from h.2]⟩
  simpa using mul_lt_mul_of_pos_right k (w_pos (g:=g))

private theorem undo (i : Fin g) (b : Bool) (q : Square) (h : |diff (center b) i b q.val|<w g) :
    ∃ t s : unitInterval, (0<s ∧ s<1) ∧ line i b t s=q := by
  let x:=diff (center b) i b q.val
  let c:=if b then -x else x
  have hc : |c|<w g := by cases b <;> simpa [c,x] using h
  have hl : -1<c/w g := (lt_div_iff₀ w_pos).mpr (by linarith [(abs_lt.mp hc).1])
  have hh : c/w g<1 := (div_lt_iff₀ w_pos).mpr (by linarith [(abs_lt.mp hc).2])
  let s : unitInterval:=⟨(1+c/w g)/2,by constructor <;> linarith⟩
  have ds : delta g s=c := by change (2*((1+c/w g)/2)-1)*w g=c; field_simp [(w_pos (g:=g)).ne']; ring
  let t:=yParameter q
  have dy : (line i b t s).val.2=q.val.2 := by
    rw [line_values]; change 2*((q.val.2+1)/2)-1=q.val.2; ring
  have dx:=line_diff i b t s; rw [ds] at dx
  change (line i b t s).val.1-arm (center b) i b (line i b t s).val.2=_ at dx
  rw [dy] at dx
  have equal : (if b then -c else c)=x := by cases b <;> simp [c]
  rw [equal] at dx
  exact ⟨t,s,⟨show 0<(1+c/w g)/2 by linarith,show (1+c/w g)/2<1 by linarith⟩,
    Subtype.ext (Prod.ext (sub_left_inj.mp dx) dy)⟩

theorem lifts (i : Fin g) {b : Bool} {t s : unitInterval} {z : Square}
    (eqn : quotient g (line i b t s)=quotient g z) :
    line i b t s=z ∨ t=1 ∧ z=line i (!b) 1 s := by
  rcases Quotient.exact eqn with h|⟨j,c,u,e,k⟩
  · exact Or.inl h
  · have y:=congrArg (fun w : Square => w.val.2) e
    rw [line_values] at y; change 2*t.val-1=1 at y
    have one : t=1:=Subtype.ext (by change t.val=1; linarith)
    subst t; rw [line_one] at e
    obtain ⟨rfl,rfl,rfl⟩:=port_unique e
    exact Or.inr ⟨rfl,k.trans (line_one ..).symm⟩

theorem preimage (i : Fin g) (z : Square) : quotient g z∈pageBand i ↔ ∃ b : Bool, |diff (center b) i b z.val|<w g := by
  constructor
  · rintro ⟨b,t,s,hs,e⟩
    have good (b : Bool) (t : unitInterval) : |diff (center b) i b (line i b t s).val|<w g := by
      rw [line_diff]; cases b <;> simpa using delta_lt (g:=g) hs
    rcases lifts i e with hz|⟨h,hz⟩
    · exact ⟨b,hz ▸ good _ _⟩
    · exact ⟨!b,hz ▸ good _ _⟩
  · rintro ⟨b,h⟩
    obtain ⟨t,s,hs,eqn⟩:=undo i b z h
    exact ⟨b,t,s,hs,congrArg (quotient g) eqn⟩

theorem page_open (i : Fin g) : IsOpen (pageBand i) := by
  apply (isQuotientMap_quotient_mk' (s:=pairing g)).isCoinducing.isOpen_preimage.mp
  change IsOpen ((quotient g) ⁻¹' pageBand i)
  have eqn : (quotient g) ⁻¹' pageBand i=⋃ (b : Bool),{z : Square | |diff (center b) i b z.val| < w g} := by
    ext z; rw [mem_preimage,preimage,mem_iUnion]; rfl
  rw [eqn]; apply isOpen_iUnion; intro b
  apply isOpen_lt _ continuous_const
  unfold diff arm; fun_prop

theorem foot_mem (i : Fin g) {x : Page g} (h : x∈feet g) : x∈pageBand i := by
  obtain ⟨b,s,hs,e⟩:=h
  exact ⟨b,0,s,hs,(congrArg (quotient g) (line_zero ..)).trans e⟩

theorem hits_perimeter (i : Fin g) {b : Bool} {s t : unitInterval} (hp : quotient g (line i b t s)∈perimeter g) :
    t=0 := by
  obtain ⟨z,e,norm,avoid⟩:=hp
  have no (c : Bool) (eqn : z=line i c 1 s) : False := by
    rw [line_one] at eqn
    have f:=avoid i c (bankTime s) eqn
    rcases f with h|h <;> have k:=congrArg Subtype.val h <;>
      change 1/4+s.val/2=_ at k <;> norm_num at k <;> linarith [s.property.1,s.property.2]
  rcases lifts i e.symm with eh|⟨_,ee⟩
  · by_contra ne
    by_cases he : t=1
    · exact no b (he ▸ eh.symm)
    have lo : 0<t.val:=lt_of_le_of_ne t.property.1 (fun e => ne (Subtype.ext e.symm))
    have hi : t.val<1:=lt_of_le_of_ne t.property.2 (fun e => he (Subtype.ext e))
    have endpoint_lt : (endpoint g b s).val<1 := by
      have d:=abs_le.mp (bound (g:=g) s); have sm:=w_small (g:=g)
      cases b <;> change _<1 <;> simp only [endpoint,Bool.false_eq_true,ite_false,ite_true] <;> linarith [d.1,d.2]
    have edge:=abs_le.mp (max_le_iff.mp (show max |(port i b (bankTime s)).val.1| |(port i b (bankTime s)).val.2|≤1 from
      mem_closedBall_zero_iff.mp (port i b (bankTime s)).property)).1
    have inner : ‖(line i b t s).val‖<1 := by
      rw [line_values]; change max |(1-t.val)*(endpoint g b s).val+t.val*(port i b (bankTime s)).val.1| |2*t.val-1|<1
      apply max_lt _ (abs_lt.mpr ⟨by linarith,by linarith⟩)
      have A:=mul_lt_mul_of_pos_left (show -1<(endpoint g b s).val by linarith [(endpoint g b s).property.1]) (sub_pos.mpr hi)
      have B:=mul_lt_mul_of_pos_left endpoint_lt (sub_pos.mpr hi)
      exact abs_lt.mpr ⟨by linarith [mul_le_mul_of_nonneg_left edge.1 lo.le],by linarith [mul_le_mul_of_nonneg_left edge.2 lo.le]⟩
    exact inner.ne (eh ▸ norm)
  · exact (no _ ee).elim

theorem perimeter_iff (i : Fin g) {x : Page g} (hp : x∈perimeter g) : x∈pageBand i ↔ x∈feet g := by
  refine ⟨?_,foot_mem i⟩
  rintro ⟨b,t,s,hs,rfl⟩
  obtain rfl:=hits_perimeter i hp
  exact ⟨b,s,hs,(congrArg (quotient g) (line_zero ..)).symm⟩
end EmbeddedSurfaces.Geometry.Seed.EvenRibbon
#print axioms EmbeddedSurfaces.Geometry.Seed.EvenRibbon.page_open
#print axioms EmbeddedSurfaces.Geometry.Seed.EvenRibbon.perimeter_iff
