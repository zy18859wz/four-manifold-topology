import EmbeddedSurfaces.Surface.LabelTwistIntersection
import EmbeddedSurfaces.Surface.FillTransport
import EmbeddedSurfaces.Surface.LabelRecovery
import EmbeddedSurfaces.Geometry.RimFiniteBands

/-! Extend a prescribed signed annulus by actual smooth annuli. The
transitivity inputs concern single circles on an oriented smooth surface.
Their statements contain no knot, mapping-class stabilizer, or cut-group
marking. -/
noncomputable section
open Set Function Topology ContinuousMap Manifold
open scoped Manifold ContDiff
namespace EmbeddedSurfaces.Geometry.Seed.FillTransport
open Labels FillChain
variable {g : ℕ} (o : Orientation 2 (surface g))
local notation "Σ₀" => orientedSurface g o

def Band.param (B : Band g) : ParamCurve Σ₀ := ⟨B.core,B.smoothEmbedding.isEmbedding⟩
def Band.label (B : Band g) : CurveClass Σ₀ := (B.param o).cls

/-- Positive smooth transitivity on the images of embedded nonseparating
circles. The orientation along either core is unrestricted. -/
def PositiveTransitive : Prop := ∀ (a b : Band g),
    IsPathConnected (range a.core)ᶜ → IsPathConnected (range b.core)ᶜ →
    ∃ e : Diff g, Preserves (X:=Σ₀) (Y:=Σ₀) e.toHomeomorph ∧ e '' range a.core=range b.core

/-- Every nonseparating unoriented isotopy class has a smooth bicollar. -/
def SmoothRepresentatives : Prop := ∀ c : CurveClass Σ₀, Nonseparating Σ₀ c →
    ∃ b : Band g, b.label o=c

variable {hg : 0<g} {head : Band g} (F : Family hg head)

def Family.prefix := List.ofFn (fun i => (F.band i).label o)

theorem Family.prefix_mark (pos : Preserves (X:=Σ₀) (Y:=Σ₀) F.placement.toHomeomorph) :
    F.prefix o=(ordered o).map (fun c => (QuotientGroup.mk (⟨F.placement.toHomeomorph,pos⟩ : positive Σ₀) : MappingClass Σ₀) • c) := by
  rw [Family.prefix,ordered,List.map_ofFn]
  apply congrArg List.ofFn
  funext i
  apply congrArg (curveClass Σ₀)
  exact Subtype.ext (F.images i)

theorem Family.rigid_bands (hg₂ : 2≤g) (pos : Preserves (X:=Σ₀) (Y:=Σ₀) F.placement.toHomeomorph)
    (smooth : SmoothRepresentatives o)
    (T : TwistAction Σ₀) (connected : DualGraphConnected Σ₀) (C : List (NonsepVertex Σ₀))
    (gen : T.Generates C) (centerless : Subgroup.center (MappingClass Σ₀)=⊥) :
    ∃ tail : List (Band g), let bands:=List.ofFn F.band++tail
      let D:=bands.map (Band.label o)
      D.Nodup ∧ D.IsChain (MeetOnce Σ₀) ∧ (∀ v∈D, Nonseparating Σ₀ v) ∧ stabilizer Σ₀ D=⊥ := by
  classical
  obtain ⟨_,nd,ch,ns,_⟩:=filling o hg₂
  let f : MappingClass Σ₀:=QuotientGroup.mk (⟨F.placement.toHomeomorph,pos⟩ : positive Σ₀)
  have dup : (F.prefix o).Nodup := by rw [F.prefix_mark o pos]; exact nd.map (MulAction.injective f)
  have chain : (F.prefix o).IsChain (MeetOnce Σ₀) := by
    rw [F.prefix_mark o pos]; exact List.isChain_map_of_isChain (fun c => f • c) (fun _ _ e=>meetOnce_action _ e) ch
  have allns : ∀ c∈F.prefix o,Nonseparating Σ₀ c := by
    intro c hc; rw [F.prefix_mark o pos] at hc; obtain ⟨b,hb,rfl⟩:=List.mem_map.mp hc
    exact nonseparating_action f (ns _ hb)
  have ne : F.prefix o≠[] := by
    intro h; have len:=congrArg List.length h
    simp only [Family.prefix,List.length_ofFn,List.length_nil] at len; omega
  let v : NonsepVertex Σ₀:=⟨(F.prefix o).getLast ne,allns _ (List.getLast_mem ne)⟩
  let P:=(F.prefix o).dropLast
  have split : P++[v.val]=F.prefix o:=List.dropLast_append_getLast ne
  obtain ⟨t,verified⟩:=T.extend_by_generators connected C gen centerless P v (split ▸ dup) (split ▸ chain)
    (fun c hc=>allns _ (split ▸ List.mem_append_left _ hc))
  rw [split] at verified
  have each (c) (h : c∈t) := smooth c (verified.2.2.1 c (List.mem_append_right _ h))
  let tail:=t.attach.map fun x => (each x.val x.property).choose
  have back : tail.map (Band.label o)=t := by
    change (t.attach.map _).map _=t
    rw [List.map_map]
    apply Eq.trans _ (List.attach_map_subtype_val t)
    apply List.map_congr_left
    intro x _; exact (each x.val x.property).choose_spec
  refine ⟨tail,?_⟩
  dsimp only
  simpa only [List.map_append,List.map_ofFn,back,Function.comp_def,Family.prefix] using verified

/-- Choose the initial geometric filling chain with its literal first
signed chart, and complete it by smooth annular representatives. -/
theorem anchored (hg₂ : 2≤g) (B : Band g) (conn : IsPathConnected (range B.core)ᶜ)
    (trans : PositiveTransitive o) (smooth : SmoothRepresentatives o)
    (T : TwistAction Σ₀) (connected : DualGraphConnected Σ₀) (C : List (NonsepVertex Σ₀))
    (gen : T.Generates C) (centerless : Subgroup.center (MappingClass Σ₀)=⊥) :
    ∃ (F : Family (lt_of_lt_of_le (by decide : 0<2) hg₂) B) (tail : List (Band g)),
      let D:=(List.ofFn F.band++tail).map (Band.label o)
      D.Nodup ∧ D.IsChain (MeetOnce Σ₀) ∧ (∀ v∈D,Nonseparating Σ₀ v) ∧ stabilizer Σ₀ D=⊥ := by
  let hg' : 0<g:=by omega
  let k:=first hg'
  obtain ⟨J,full,_,_,trace⟩:=FillChain.smooth_annulus k univ isOpen_univ (subset_univ _)
  let A : Band g:=⟨J,full⟩
  have eqA : range A.core=range (curve k):=trace
  obtain ⟨e,pos,matchHead⟩:=trans A B (eqA ▸ FillTransport.connected k) conn
  let F:=moved hg' B e (eqA ▸ matchHead)
  obtain ⟨tail,ok⟩:=F.rigid_bands o hg₂ pos smooth T connected C gen centerless
  exact ⟨F,tail,ok⟩

end EmbeddedSurfaces.Geometry.Seed.FillTransport
#print axioms EmbeddedSurfaces.Geometry.Seed.FillTransport.anchored
