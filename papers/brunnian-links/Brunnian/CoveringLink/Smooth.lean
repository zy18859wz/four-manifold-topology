module

public import Brunnian.Branched.SmoothLift
public import Brunnian.Branched.Uniqueness

/-!
# Regularity of a lifted comparison

The only points where the covering map has no smooth local inverse are
the points on the branch sphere. There the comparison is known in a full
product neighborhood. This proves smoothness *up to* the boundary of a
retained region, in both directions.
-/

@[expose] public section
noncomputable section
namespace Brunnian.CyclicBranched
open Set Function

variable {u v q u' v' q' g G : V → V} {d : ℕ} {A X : Region}

theorem lift_away (a : CyclicBranched u v q d) (h : TopIso G (sphere 4) (sphere 4))
    (he : EqOn (G ∘ v) v' cap) :
    TopIso G (sphere 4 \ v '' belt) (sphere 4 \ v' '' belt) := by
  apply h.sdiff ((image_mono (show belt ⊆ cap from fun _ hz => hz.1)).trans
    (Partner.emb_region a.lift).maps.image_subset)
  rw [← image_comp]
  exact image_congr (he.mono (fun _ hz => hz.1))

theorem smooth_of_projection (P : LinkInputs) (S : Basis.Shapes)
    (a : CyclicBranched u v q d) (b : CyclicBranched u' v' q' d)
    (h : TopIso G (sphere 4) (sphere 4)) (he : EqOn (G ∘ v) v' cap)
    (hx : X ⊆ sphere 4) (s : SmoothOn (q' ∘ G) X) : SmoothOn G X := by
  obtain ⟨T,_,ht,_,hc,_⟩ := Branched.cut_tube P a.lift
  have ct : IsCompact (sphere 4 \ v '' int4 cap) := ht ▸ hc
  have cb := S.beltCpt.image_of_continuousOn
    (a.lift.smooth.continuousOn.mono (show belt ⊆ cap from fun _ hz => hz.1))
  apply SmoothOn.of_local
  intro x hx'
  by_cases hb : x ∈ v '' belt
  · obtain ⟨k,hk,hl,_⟩ := a.lift.onto_image.inverse_exists
    have sub : X ∩ (sphere 4 \ v '' int4 cap)ᶜ ⊆ v '' cap := by
      intro y hy
      exact image_mono inside_subset (by_contra fun ht => hy.2 ⟨hx hy.1,ht⟩)
    refine ⟨_,ct.isClosed.isOpen_compl,
      fun h => h.2 (image_mono S.beltInt hb),((b.lift.smooth.comp hk.smooth hk.maps).mono sub).congr ?_⟩
    intro y hy
    obtain ⟨z,hz,rfl⟩ := sub hy
    exact (he hz).trans (congrArg v' (hl hz).symm)
  · have sub : X ∩ (v '' belt)ᶜ ⊆ sphere 4 \ v '' belt :=
      fun _ hy => ⟨hx hy.1,hy.2⟩
    exact ⟨_,cb.isClosed.isOpen_compl,hb,b.away.localDiff.smooth_lift
      (fun _ hy => (a.lift_away h he).maps (sub hy))
      (h.continuous.mono (sub.trans sdiff_subset)) (s.mono inter_subset_left)⟩

theorem embed_of_projection (P : LinkInputs) (S : Basis.Shapes)
    (a : CyclicBranched u v q d) (b : CyclicBranched u' v' q' d)
    (h : TopIso G (sphere 4) (sphere 4)) (he : EqOn (G ∘ v) v' cap)
    (hx : X ⊆ sphere 4) (hp : MapsTo q X A)
    (hg : IsEmb g A (sphere 4)) (eq : EqOn (q' ∘ G) (g ∘ q) X) :
    IsEmb G X (sphere 4) := by
  have f := a.smooth_of_projection P S b h he hx
    ((hg.smooth.comp (a.smooth.mono hx) hp).congr eq)
  obtain ⟨k,hk,hl,_⟩ := h.inverse_exists
  obtain ⟨r,hr,sr⟩ := hg.inverse
  have hke : EqOn (k ∘ v') v cap := fun z hz =>
    (congrArg k (he hz).symm).trans (hl (inside_subset (a.lift.maps hz)))
  have sub := (image_mono hx).trans h.maps.image_subset
  have hm : MapsTo q' (G '' X) (g '' A) := by
    rintro _ ⟨x,hx',rfl⟩
    exact ⟨q x,hp hx',(eq hx').symm⟩
  have ek : EqOn (q ∘ k) (r ∘ q') (G '' X) := by
    rintro _ ⟨x,hx',rfl⟩
    exact (congrArg q (hl (hx hx'))).trans
      ((hr (hp hx')).symm.trans (congrArg r (eq hx').symm))
  exact ⟨fun _ h' => h.maps (hx h'),f,k,fun _ h' => hl (hx h'),
    b.smooth_of_projection P S a hk hke sub ((sr.comp (b.smooth.mono sub) hm).congr ek)⟩

end Brunnian.CyclicBranched
