module

public import Brunnian.Finite.Proper
public import Brunnian.Branched.SmoothLift
public import Brunnian.Branched.Inputs

/-!
# Components over an embedded submanifold

Trivial monodromy in a normal covering gives a diffeomorphism on *each*
component. A single such component suffices for the essential-embedding
obstruction, without normality or a nonstandardness hypothesis on higher
covers of the submanifold.
-/

@[expose] public section
noncomputable section
namespace Brunnian
open Function Set

namespace Cover
variable {A M T : Four} (p : Cover T M) (a : Emb A M)

def over : Region := T.pts ∩ p.f ⁻¹' (a.f '' A.pts)

def TrivialSheet : Prop :=
  ∃ x ∈ p.over a, IsDiff p.f (connectedComponentIn (p.over a) x) (a.f '' A.pts)

def AllTrivial : Prop :=
  ∀ x ∈ p.over a, IsDiff p.f (connectedComponentIn (p.over a) x) (a.f '' A.pts)

theorem over_nonempty : (p.over a).Nonempty := by
  obtain ⟨x,hx,h⟩ := p.onto (a.emb.maps A.base.property)
  exact ⟨x,hx,A.base,A.base.property,h.symm⟩

theorem AllTrivial.some {p : Cover T M} {a : Emb A M} (h : p.AllTrivial a) : p.TrivialSheet a := by
  obtain ⟨x,hx⟩ := p.over_nonempty a
  exact ⟨x,hx,h x hx⟩

theorem trivial_of_range (H : Branched.ContinuousLift) (hp : p.FinitelySheeted)
    (hn : p.π.range.Normal) (hr : a.π.range ≤ p.π.range) : p.AllTrivial a := by
  obtain ⟨d,hd⟩ := hp
  let s := SmoothCoverOn.of_cover p hd
  intro x hx
  let C := connectedComponentIn (p.over a) x
  have hxC : x ∈ C := mem_connectedComponentIn hx
  have sub : C ⊆ T.pts := (connectedComponentIn_subset _ _).trans inter_subset_left
  have maps : MapsTo p.f C (a.f '' A.pts) := fun _ h => (connectedComponentIn_subset _ _ h).2
  obtain ⟨z,hz,he⟩ := hx.2
  obtain ⟨l,hm,hc,hl,hlx⟩ := H p hn a.induced hr z hz x hx.1 he.symm
  have hs := p.localDiff.smooth_lift hm hc (a.emb.smooth.congr hl)
  have subl : l '' A.pts ⊆ C := by
    refine (A.isConnected.isPreconnected.image l hc).subset_connectedComponentIn
      ⟨z,hz,hlx⟩ ?_
    rintro _ ⟨w,hw,rfl⟩
    exact ⟨hm hw,w,hw,(hl hw).symm⟩
  obtain ⟨g,hg,hga,hag⟩ := a.emb.onto_image.inverse_exists
  have sm := hs.comp hg.smooth hg.maps
  have sp := p.localDiff.smooth.mono sub
  have inv : LeftInvOn (l ∘ g) p.f C := by
    have m := hm.comp (hg.maps.comp maps)
    apply s.unique (v := id) isPreconnected_connectedComponentIn m sub
      (sm.continuousOn.comp sp.continuousOn maps) continuousOn_id _ hxC
    · change l (g (p.f x)) = x
      rw [← he,hga hz,hlx]
    · intro y hy
      exact (hl (hg.maps (maps hy))).trans (hag (maps hy))
  refine ⟨⟨maps,sp,l ∘ g,inv,sm.mono maps.image_subset⟩,?_⟩
  rintro _ ⟨y,hy,rfl⟩
  exact ⟨l y,subl ⟨y,hy,rfl⟩,hl hy⟩

theorem trivial_obstruction (no : NoEssentialJ A) (ha : a.Essential)
    (hs : p.TrivialSheet a) : ¬ FitsJ T := by
  obtain ⟨x,_,h⟩ := hs
  obtain ⟨g,hg,_,hfg⟩ := h.inverse_exists
  let l := hg.toIsEmb.comp a.emb.onto_image.toIsEmb
  let j := Emb.ofMap A T (l.restrict Subset.rfl (fun _ hx =>
    (connectedComponentIn_subset (p.over a) x (l.maps hx)).1))
  have e : EqOn (p.f ∘ j.f) a.f A.pts := fun _ hz => hfg ⟨_,hz,rfl⟩
  obtain ⟨u,hu⟩ := (p.induced.comp j.induced).congr e |>.conjugate a.induced
  obtain ⟨y,hy⟩ := ha
  apply no.obstructs j
  refine ⟨y,fun h => hy ?_⟩
  rw [hu,MonoidHom.comp_apply,h,map_one,mul_one,mul_inv_cancel]

/-- This definition includes finite abelian covers with a noncyclic deck
group and does not attach a choice of generators to that group. -/
def Abelian : Prop := ∃ (G : Type) (_ : CommGroup G) (χ : M.π →* G), p.π.range = χ.ker

theorem abelian_trivial {ι : Type} (H : Branched.ContinuousLift) (hp : p.FinitelySheeted)
    (h : p.Abelian) (b : FreeGroup ι →* M.π) (e : Zed ≃* A.π)
    {w : FreeGroup ι} (hw : w ∈ commutator (FreeGroup ι)) (he : a.π (e zGen) = b w) :
    p.AllTrivial a := by
  obtain ⟨G,inst,χ,hχ⟩ := h
  apply p.trivial_of_range a H hp (hχ.symm ▸ inferInstanceAs χ.ker.Normal)
  apply cyclic_range_le e
  rw [he,hχ]
  exact Group.Abelianization.commutator_le_ker (χ.comp b) hw

end Cover
end Brunnian
