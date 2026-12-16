module

public import Brunnian.Branched.Whiskers

/-!
# Equivalence of cyclic branched maps over an unknotted sphere

Lift the given map of exteriors in both directions. The index computation
over an infinite cyclic group supplies the lifting criterion. Normalize
at one boundary point and use connectedness of S¹ × S² for agreement on
the entire parametrized face. Paste the maps without changing any cap
coordinate.
-/

@[expose] public section
noncomputable section
namespace Brunnian
open Set Function

namespace Branched

variable {X Y X' Y' : Four} {d : ℕ} [NeZero d] {g : V → V}

theorem lift_cyclic (C : Classification) (p : Cover X Y) (p' : Cover X' Y')
    (hp : p.Degree d) (hp' : p'.Degree d) (e : Zed ≃* Y.π)
    (hg : TopIso g Y.pts Y'.pts) {x x' : V} (hx : x ∈ X.pts) (hx' : x' ∈ X'.pts)
    (hxe : p'.f x' = g (p.f x)) :
    ∃ l, MapsTo l X.pts X'.pts ∧ ContinuousOn l X.pts ∧
      EqOn (p'.f ∘ l) (g ∘ p.f) X.pts ∧ l x = x' := by
  obtain ⟨b,hb⟩ := hg.induces
  have h := (C.index (SmoothCoverOn.of_cover p hp) p.induced).2
  have h' := (C.index (SmoothCoverOn.of_cover p' hp') p'.induced).2
  refine C.continuous p' (cyclic_normal (e.trans b) _) (hb.comp p.induced) ?_ x hx x' hx' hxe
  rintro _ ⟨z,rfl⟩
  obtain ⟨a,ha⟩ := (index_power e h).mp (show p.π z ∈ p.π.range from ⟨z,rfl⟩)
  exact (index_power (e.trans b) h').mpr ⟨b a,by rw [← map_pow,ha]; rfl⟩

omit [NeZero d] in
theorem lift_inverse {l k : V → V} {U : Region} (p : Cover X Y) (hp : p.Degree d)
    (hl : MapsTo l X.pts U) (hk : MapsTo k U X.pts)
    (cl : ContinuousOn l X.pts) (ck : ContinuousOn k U)
    (he : EqOn (p.f ∘ (k ∘ l)) p.f X.pts) {x : V} (hx : x ∈ X.pts) (h : k (l x) = x) :
    LeftInvOn k l X.pts := by
  exact (SmoothCoverOn.of_cover p hp).unique X.isConnected.isPreconnected
    (hk.comp hl) (mapsTo_id _) (ck.comp cl hl) continuousOn_id he hx h

theorem cyclic_equivalence (C : Classification) (p : Cover X Y) (p' : Cover X' Y')
    (hp : p.Degree d) (hp' : p'.Degree d) (e : Zed ≃* Y.π)
    (hg : TopIso g Y.pts Y'.pts) {x x' : V} (hx : x ∈ X.pts) (hx' : x' ∈ X'.pts)
    (hxe : p'.f x' = g (p.f x)) :
    ∃ l, TopIso l X.pts X'.pts ∧ EqOn (p'.f ∘ l) (g ∘ p.f) X.pts ∧ l x = x' := by
  obtain ⟨l,hl,cl,he,hlx⟩ := lift_cyclic C p p' hp hp' e hg hx hx' hxe
  obtain ⟨b,_⟩ := hg.induces
  obtain ⟨r,hr,hrg,hgr⟩ := hg.inverse_exists
  obtain ⟨k,hk,ck,he',hkx⟩ := lift_cyclic C p' p hp' hp (e.trans b) hr hx' hx
    (by rw [hxe,hrg (p.maps hx)])
  refine ⟨l,⟨hl,cl,k,hk,ck,?_,?_⟩,he,hlx⟩
  · apply lift_inverse p hp hl hk cl ck _ hx (by rw [hlx,hkx])
    exact fun _ hz => (he' (hl hz)).trans ((congrArg r (he hz)).trans (hrg (p.maps hz)))
  · apply lift_inverse p' hp' hk hl ck cl _ hx' (by rw [hkx,hlx])
    exact fun _ hz => (he (hk hz)).trans ((congrArg g (he' hz)).trans (hgr (p'.maps hz)))

omit [NeZero d] in
theorem unpointed_equivalence (C : Classification) {f f' : V → V} (hd : d ≠ 0)
    (hp : SmoothCoverOn d f X.pts Y.pts) (hp' : SmoothCoverOn d f' X'.pts Y'.pts)
    (e : Zed ≃* Y.π) (hg : TopIso g Y.pts Y'.pts)
    {x x' : V} (hx : x ∈ X.pts) (hx' : x' ∈ X'.pts) (hxe : f' x' = g (f x)) :
    ∃ l, TopIso l X.pts X'.pts ∧ EqOn (f' ∘ l) (g ∘ f) X.pts ∧ l x = x' := by
  let : NeZero d := ⟨hd⟩
  obtain ⟨p,rfl,h⟩ := hp.pointed
  obtain ⟨p',rfl,h'⟩ := hp'.pointed
  exact cyclic_equivalence C p p' h h' e hg hx hx' hxe

theorem exterior_face (D : Basis.Shapes) {v : V → V} (h : IsEmb v cap (int4 (sphere 4))) :
    (sphere 4 \ v '' int4 cap) ∩ v '' cap = v '' seam := by
  ext x
  constructor
  · rintro ⟨hx,⟨z,hz,rfl⟩⟩
    have he : z ∈ bd4 cap := ⟨hz,fun hi => hx.2 ⟨z,hi,rfl⟩⟩
    exact ⟨z,D.capFace ▸ he,rfl⟩
  · rintro ⟨z,hz,rfl⟩
    have he : z ∈ bd4 cap := D.capFace.symm ▸ hz
    refine ⟨⟨(Basis.into_region h).maps he.1,?_⟩,⟨z,he.1,rfl⟩⟩
    rintro ⟨a,ha,heq⟩
    exact he.2 (h.inj (inside_subset ha) he.1 heq ▸ ha)

theorem exterior_union {v : V → V} (h : IsEmb v cap (int4 (sphere 4))) :
    (sphere 4 \ v '' int4 cap) ∪ v '' cap = sphere 4 := by
  simpa only [image_id] using (Basis.image_decomp h id).symm

end Branched

open Branched in
/-- Lift any homeomorphism in the prescribed normal coordinates. This
applies also to an arbitrary pair of covers over the same marked tube. -/
theorem CyclicBranched.lift_homeo (H : Branched.Inputs) {d : ℕ} {u v q u' v' q' g : V → V}
    (a : CyclicBranched u v q d) (a' : CyclicBranched u' v' q' d)
    (hE : Diffeomorphic (sphere 4 \ u '' int4 cap) handle)
    (hg : TopIso g (sphere 4) (sphere 4)) (he : EqOn (g ∘ u) u' cap) :
    ∃ G, TopIso G (sphere 4) (sphere 4) ∧ EqOn (q' ∘ G) (g ∘ q) (sphere 4) ∧
      EqOn (G ∘ v) v' cap := by
  obtain ⟨Y,_,hY,_,_,_⟩ := cut_tube H.links a.base
  obtain ⟨X,_,hX,_,hc,_⟩ := cut_tube H.links a.lift
  obtain ⟨Y',_,hY',_,_,_⟩ := cut_tube H.links a'.base
  obtain ⟨X',_,hX',_,_,_⟩ := cut_tube H.links a'.lift
  have hn : d ≠ 0 := Nat.ne_of_gt (lt_of_lt_of_le (by decide : 0 < 2) a.order)
  obtain ⟨e⟩ := cyclic_exterior H.toSources Y (hY.symm ▸ hE)
  have hg' : TopIso g Y.pts Y'.pts := by
    rw [hY,hY']
    apply hg.sdiff ((image_mono inside_subset).trans (Basis.into_region a.base).maps.image_subset)
    rw [← image_comp]
    exact image_congr (he.mono inside_subset)
  have hm (z : V) (hz : z ∈ cap) : q' (v' z) = g (q (v z)) := by
    rw [a.formula z hz,a'.formula z hz]
    exact (he ((power_cap hn).mpr hz)).symm
  have hv : MapsTo v seam X.pts := by
    rw [hX]
    exact fun z hz => ((exterior_face H.shapes a.lift).ge ⟨z,hz,rfl⟩).1
  have hv' : MapsTo v' seam X'.pts := by
    rw [hX']
    exact fun z hz => ((exterior_face H.shapes a'.lift).ge ⟨z,hz,rfl⟩).1
  have hp : SmoothCoverOn d q X.pts Y.pts := by rw [hX,hY]; exact a.exterior
  have hp' : SmoothCoverOn d q' X'.pts Y'.pts := by rw [hX',hY']; exact a'.exterior
  obtain ⟨z,hz⟩ := (seam_connected H.standard).nonempty
  obtain ⟨l,hl,hproj,hlz⟩ := unpointed_equivalence classification hn hp hp' e hg'
    (hv hz) (hv' hz) (hm z (Basis.seam_cap hz))
  have hs : EqOn (l ∘ v) v' seam := by
    apply hp'.unique (seam_connected H.standard).isPreconnected (hl.maps.comp hv) hv'
      (hl.continuous.comp (a.lift.smooth.continuousOn.mono Basis.seam_cap) hv)
      (a'.lift.smooth.continuousOn.mono Basis.seam_cap) _ hz hlz
    exact fun y hy => (hproj (hv hy)).trans (hm y (Basis.seam_cap hy)).symm
  obtain ⟨k,hk,hkv,_⟩ := a.lift.onto_image.inverse_exists
  have he₁ : X.pts ∩ v '' cap = v '' seam := hX.symm ▸ exterior_face H.shapes a.lift
  have he₂ : X'.pts ∩ v' '' cap = v' '' seam := hX'.symm ▸ exterior_face H.shapes a'.lift
  have heq : EqOn l (v' ∘ k) (X.pts ∩ v '' cap) := by
    rw [he₁]
    rintro _ ⟨y,hy,rfl⟩
    exact (hs hy).trans (congrArg v' (hkv (Basis.seam_cap hy)).symm)
  have hmeet : l '' (X.pts ∩ v '' cap) = X'.pts ∩ v' '' cap := by
    rw [he₁,he₂,← image_comp]
    exact image_congr hs
  have hcov : X.pts ∪ v '' cap = sphere 4 := by rw [hX,exterior_union a.lift]
  obtain ⟨G,hG,hGl,hGc⟩ := TopIso.join (Y := sphere 4) hl (a'.lift.onto_image.comp hk).top hc
    (H.shapes.capCpt.image_of_continuousOn a.lift.smooth.continuousOn) heq hmeet hcov
    (by rw [hX',exterior_union a'.lift])
  have hchart : EqOn (G ∘ v) v' cap :=
    fun y hy => (hGc ⟨y,hy,rfl⟩).trans (congrArg v' (hkv hy))
  refine ⟨G,hG,?_,hchart⟩
  intro x hx
  rw [← hcov] at hx
  rcases hx with hx | ⟨y,hy,rfl⟩
  · exact (congrArg q' (hGl hx)).trans (hproj hx)
  · exact (congrArg q' (hchart hy)).trans (hm y hy)

end Brunnian
