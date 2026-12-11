import SurfaceConcordance.EightJSJSurface

/-! Two disks in the actual orbit space of V. They come from the
two semicircles at radii 0 ≤ r ≤ 1/2. The three-edge overlap is
computed using the defining quotient of the twisted interval bundle. -/
noncomputable section
namespace SurfaceConcordance.GraphBuild.Cut
open Geometric Topology Set Cyclic
open Klein (Ann V joint torus)
open scoped Manifold ContDiff Classical
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

def semicircle : Bool → C(I,Cycle)
  | false => alongArc 0 (1/2)
  | true => alongArc 0 (1/2-1)

theorem semi_inj (i : Bool) : Function.Injective (semicircle i) := by
  cases i <;> apply along_inj <;> norm_num

theorem semi_negative (i : Bool) (t : I) : semicircle (!i) t = -semicircle i t := by
  cases i
  · change ((0+(1/2-1)*t.val:ℝ):Cycle) = -((0+1/2*t.val:ℝ):Cycle)
    rw [← AddCircle.coe_neg]; congr 1; ring
  · change ((0+1/2*t.val:ℝ):Cycle) = -((0+(1/2-1)*t.val:ℝ):Cycle)
    rw [← AddCircle.coe_neg]; congr 1; ring

theorem semicircle_cover (x : Cycle) : ∃ i t,semicircle i t = x := by
  rcases along_cover 0 (1/2) (by norm_num) (by norm_num) x with h|h
  · exact ⟨false,h⟩
  · exact ⟨true,h⟩

theorem semi_meet (i : Bool) (t u : I) :
    semicircle i t = semicircle (!i) u ↔ t = u ∧ (t = 0 ∨ t = 1) := by
  have h (t u : I) : semicircle false t = semicircle true u ↔ t = u ∧ (t = 0 ∨ t = 1) := by
    constructor
    · intro e
      rcases along_meet 0 (1/2) (by norm_num) (by norm_num) e with ⟨a,b⟩|⟨a,b⟩
      · exact ⟨a.trans b.symm,.inl a⟩
      · exact ⟨a.trans b.symm,.inr a⟩
    · rintro ⟨rfl,b⟩; exact along_edge _ _ b
  cases i
  · exact h _ _
  · change semicircle true t = semicircle false u ↔ _
    rw [eq_comm,h]
    exact ⟨by rintro ⟨rfl,k⟩; exact ⟨rfl,k⟩,by rintro ⟨rfl,k⟩; exact ⟨rfl,k⟩⟩

def radius (r : I) : I :=
  ⟨r.val/2,by constructor <;> linarith [r.property.1,r.property.2]⟩

theorem radius_inj : Function.Injective radius := by
  intro r s h
  exact Subtype.ext (by linarith [show r.val/2 = s.val/2 from congrArg Subtype.val h])

theorem radius_turn (r s : I) :
    radius r = Klein.reflect.d (radius s) ↔ r = 1 ∧ s = 1 := by
  rw [Subtype.ext_iff]
  change r.val/2 = 1-s.val/2 ↔ _
  constructor
  · intro h
    exact ⟨Subtype.ext (show r.val = 1 by linarith [r.property.2,s.property.2]),
      Subtype.ext (show s.val = 1 by linarith [r.property.2,s.property.2])⟩
  · rintro ⟨rfl,rfl⟩; norm_num

def wing (i : Bool) : C(I × I,vSpin.Base) :=
  vBase.comp ⟨fun z => (radius z.1,semicircle i z.2),
    (show Continuous (fun z : I × I => radius z.1) from
      (show Continuous (fun z : I × I => z.1.val/2) by fun_prop).subtype_mk _).prodMk
      ((semicircle i).continuous.comp continuous_snd)⟩

theorem wing_closed (i : Bool) : IsClosedEmbedding (wing i) := by
  apply (wing i).continuous.isClosedEmbedding
  rintro ⟨r,t⟩ ⟨s,u⟩ h
  rcases (vBase_eq (radius r,semicircle i t) (radius s,semicircle i u)).mp h with e|e
  · exact Prod.ext (radius_inj (congrArg Prod.fst e.symm)) (semi_inj i (congrArg Prod.snd e.symm))
  · obtain ⟨a,b⟩ := (radius_turn s r).mp (congrArg Prod.fst e)
    have eq : semicircle i u = semicircle (!i) t :=
      (show semicircle i u = -semicircle i t from congrArg Prod.snd e).trans (semi_negative i t).symm
    exact Prod.ext (b.trans a.symm) ((semi_meet i u t).mp eq).1.symm

theorem wing_cover (x : vSpin.Base) : x ∈ range (wing false) ∨ x ∈ range (wing true) := by
  obtain ⟨⟨r,t⟩,rfl⟩ := vBase_onto x
  obtain ⟨s,u,eq⟩ : ∃ (s : I) (u : Cycle),vBase (r,t) = vBase (radius s,u) := by
    rcases le_total r.val (1/2) with h|h
    · refine ⟨⟨2*r.val,by constructor <;> linarith [r.property.1]⟩,t,(vBase_eq _ _).mpr
        (.inl (Prod.ext (Subtype.ext ?_) rfl))⟩
      change 2*r.val/2 = r.val; ring
    · refine ⟨⟨2*(1-r.val),by constructor <;> linarith [r.property.2]⟩,-t,(vBase_eq _ _).mpr
        (.inr (Prod.ext (Subtype.ext ?_) rfl))⟩
      change 2*(1-r.val)/2 = 1-r.val; ring
  obtain ⟨i,a,rfl⟩ := semicircle_cover u
  cases i
  · exact .inl ⟨(s,a),eq.symm⟩
  · exact .inr ⟨(s,a),eq.symm⟩

def threeEdges : Set (I × I) := {z | z.1 = 1 ∨ z.2 = 0 ∨ z.2 = 1}

theorem wing_cross (i : Bool) (x y : I × I) :
    wing i x = wing (!i) y ↔ x = y ∧ x ∈ threeEdges := by
  obtain ⟨r,t⟩ := x
  obtain ⟨s,u⟩ := y
  change vBase (radius r,semicircle i t) = vBase (radius s,semicircle (!i) u) ↔ _
  rw [vBase_eq]
  constructor
  · rintro (e|e)
    · obtain ⟨k,l⟩ := (semi_meet i t u).mp (congrArg Prod.snd e.symm)
      exact ⟨Prod.ext (radius_inj (congrArg Prod.fst e.symm)) k,.inr l⟩
    · obtain ⟨a,b⟩ := (radius_turn s r).mp (congrArg Prod.fst e)
      have k : semicircle (!i) u = semicircle (!i) t :=
        (show semicircle (!i) u = -semicircle i t from congrArg Prod.snd e).trans (semi_negative i t).symm
      exact ⟨Prod.ext (b.trans a.symm) (semi_inj _ k.symm),.inl b⟩
  · rintro ⟨e,a|a⟩
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
    · exact .inr (Prod.ext ((radius_turn _ _).mpr ⟨a,a⟩) (semi_negative _ _))
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
    exact .inl (Prod.ext rfl ((semi_meet _ _ _).mpr ⟨rfl,a⟩).symm)

end SurfaceConcordance.GraphBuild.Cut
