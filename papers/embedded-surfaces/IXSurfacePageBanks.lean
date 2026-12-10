import IXSurfacePageRegion
import Batteries.Tactic.OpenPrivate

/-! Each of the two boundary circles of the compact odd page is
nonseparating when viewed in its actual double. -/
noncomputable section
open Set Function Topology ContinuousMap
open scoped unitInterval
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
namespace EmbeddedSurfaces.Geometry.SurfaceBanks.PageRegion
open Seed HeightBall ProductMarking PageBoundary SurfaceSlit.Reflection
open private center spoke scale_inner inner_off horizon line from IXSurfacePageRegion
local notation "G" r => (2*r+1)

private theorem joined {g} (A : Set (Page g)) (sub : A⊆perimeter g) {x : Page g} (off : x∉A) :
    JoinedIn Aᶜ (center g) x := by
  obtain ⟨v,rfl⟩:=Quotient.mk_surjective x
  refine ⟨spoke g v,fun t=>?_⟩
  rcases eq_or_lt_of_le (show t≤1 from t.property.2) with rfl|lt
  · simpa using off
  · exact fun h=>inner_off (scale_inner v lt) (sub h)

private def up (g : ℕ) := horizon g 0 (Or.inl rfl)
private def down (g : ℕ) := horizon g 1 (Or.inr rfl)
private theorem bottom_path {g} {A : Set (Page g)} (x : Page g) :
    JoinedIn (up g '' A)ᶜ (down g (center g)) (down g x) := by
  obtain ⟨v,rfl⟩:=Quotient.mk_surjective x
  refine ⟨(spoke g v).map (down g).continuous,?_⟩
  rintro t ⟨p,_,e⟩
  exact (zero_ne_one : (0:I)≠1) (congrArg (fun a : wall g=>a.val.2) e)

private theorem vertical_path {g} {A : Set (Page g)} (x : perimeter g) (t : I)
    (off : t≠0 ∨ x.val∉A) : JoinedIn (up g '' A)ᶜ (line g x t) (down g x.val) := by
  let step : Path t 1 := {
    toFun s:=⟨(1-s.val)*t.val+s.val,by
      have h:=mul_nonneg (sub_nonneg.mpr s.property.2) t.property.1
      have k:=mul_le_mul_of_nonneg_left t.property.2 (sub_nonneg.mpr s.property.2)
      exact ⟨by linarith [s.property.1],by linarith⟩⟩
    source':=Subtype.ext (by simp)
    target':=Subtype.ext (by simp)
    continuous_toFun:=by fun_prop }
  refine ⟨step.map (line g x).continuous,?_⟩
  rintro s ⟨p,hp,eqn⟩
  have ez : (0:ℝ)=(1-s.val)*t.val+s.val:=congrArg (fun k : wall g=>k.val.2.val) eqn
  rcases off with nt|nx
  · have hp:=mul_nonneg (sub_nonneg.mpr s.property.2) t.property.1
    have sv : s.val=0:= by linarith [s.property.1]
    rw [sv] at ez
    exact nt (Subtype.ext (by simpa using ez.symm))
  · have ex : p=x.val:=congrArg (fun k : wall g=>k.val.1) eqn
    exact nx (ex ▸ hp)

private theorem cross {g} {A : Set (Page g)} (sub : A⊆perimeter g)
    (other : ∃ x∈perimeter g,x∉A) : IsPathConnected (up g '' A)ᶜ := by
  obtain ⟨z,hz,off⟩:=other
  let root:=down g (center g)
  have across : JoinedIn (up g '' A)ᶜ root (up g z) :=
    (bottom_path z).trans (vertical_path ⟨z,hz⟩ 0 (Or.inr off)).symm
  have atTop (x : Page g) (hx : x∉A) : JoinedIn (up g '' A)ᶜ root (up g x) := by
    obtain ⟨p,within⟩:= (joined A sub off).symm.trans (joined A sub hx)
    refine across.trans ⟨p.map (up g).continuous,?_⟩
    rintro t ⟨q,hq,eqn⟩
    have ex : q=p t:=congrArg (fun k : wall g=>k.val.1) eqn
    exact within t (ex ▸ hq)
  refine ⟨root,across.source_mem,?_⟩
  rintro ⟨⟨p,t⟩,hp⟩ outside
  rcases hp with (h|h)|rim
  · change t=0 at h; subst t
    exact atTop _ (fun h=>outside ⟨p,h,rfl⟩)
  · change t=1 at h; subst t; exact bottom_path _
  · by_cases h : t=0
    · subst t; exact atTop _ (fun h=>outside ⟨p,h,rfl⟩)
    · exact (bottom_path p).trans (vertical_path ⟨p,rim⟩ t (Or.inl h)).symm

theorem bank_nonseparating (r : ℕ) (b : Bool) :
    IsPathConnected (range ((roof (G r)).comp (model r b)))ᶜ := by
  let A:=range (model r b)
  have sub : A ⊆ perimeter (G r):=by rintro _ ⟨z,rfl⟩; exact (bankParam r (b,z)).property
  have off : model r (!b) 1∉A := by
    rintro ⟨z,e⟩
    have eqn : bankParam r (b,z)=bankParam r (!b,1):=Subtype.ext e
    have he := congrArg Prod.fst ((bankParam r).injective eqn)
    cases b <;> cases he
  have pc:=cross sub ⟨model r (!b) 1,(bankParam r (!b,1)).property,off⟩
  have map:=pc.image' (surfaceEquiv (G r)).symm.continuous.continuousOn
  rw [Homeomorph.image_compl] at map
  exact (show (surfaceEquiv (G r)).symm '' (up (G r) '' A)=range ((roof (G r)).comp (model r b)) by
    dsimp only [A]; rw [←range_comp,←range_comp]; rfl) ▸ map

end EmbeddedSurfaces.Geometry.SurfaceBanks.PageRegion
#print axioms EmbeddedSurfaces.Geometry.SurfaceBanks.PageRegion.bank_nonseparating
