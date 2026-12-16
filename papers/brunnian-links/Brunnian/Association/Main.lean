module

public import Brunnian.Association.Placement
public import Brunnian.Partner.SphereUnit

/-!
# Associating sums and collecting all the standard product summands

No orientation choices or diffeomorphism classification of four-manifolds
are needed. The output uses the original manifold and a new sum diagram
in it. The summands keep their given smooth structures.
-/

@[expose] public section
noncomputable section
namespace Brunnian
open Set Function KnotUnits

namespace Association.Triple
variable {P Q N Y X Z : Four} (T : Triple P Q N Y X Z)

theorem overlap (cp : P.Closed) {l : V → V}
    (e : EqOn (l ∘ T.middle.right) (T.outer.right ∘ T.inner.left) T.center)
    (im : l '' (T.middle.left '' T.first) = T.outer.left '' T.first)
    {x y : V} (hx : x ∈ T.domain) (hy : y ∈ T.last) :
    l x = (T.outer.right ∘ T.inner.right) y ↔
      ∃ z ∈ sphere 3, T.ball z = x ∧ T.inner.rightBall z = y := by
  constructor
  · intro h
    have n : x ∉ T.middle.left '' int4 T.first := by
      intro a
      exact disjoint_left.mp T.separate (im.le ⟨x,image_mono inside_subset a,rfl⟩) ⟨y,hy,h.symm⟩
    obtain ⟨u,hu,rfl⟩ := (T.place cp).onto ⟨hx,n⟩
    have eq := T.outer.inr.inj (T.center_maps hu) (T.last_maps hy) ((e hu).symm.trans h)
    obtain ⟨z,hz,h₁,h₂⟩ := (T.inner.overlap u (T.center_sub hu) y hy).mp eq
    exact ⟨z,hz,congrArg T.middle.right h₁,h₂⟩
  · rintro ⟨z,hz,rfl,rfl⟩
    exact (e (T.inner_face hz)).trans
      (congrArg T.outer.right (FixedGluing.seam standard_round_inputs T.inner hz))

include T in
theorem regroup (a : Basis.CollarExtension) (cp : P.Closed) (cx : X.Closed) (cz : Z.Closed) :
    IsSum Z.pts N.pts X.pts := by
  obtain ⟨l,hl,e,im⟩ := T.extend a cp cx cz
  exact ⟨⟨T.ball,T.inner.rightBall,l,T.outer.right ∘ T.inner.right,T.ball_emb cz,T.inner.second,
    hl,T.outer.inr.comp (T.inner.inr.restrict Subset.rfl T.last_maps),T.covered cp e im cz,
    fun _ hx _ hy => T.overlap cp e im hx hy⟩⟩

end Association.Triple

/-- Reassociate any two given sums of closed smooth four-manifolds. The
output records the intermediate sum and a new decomposition of X itself. -/
theorem IsSum.associate (r : SmoothReplacement) (m : Basis.BallMotion)
    (a : Basis.CollarExtension) {P Q N Y X : Four}
    (cp : P.Closed) (cq : Q.Closed) (cy : Y.Closed) (cx : X.Closed)
    (d : IsSum P.pts Y.pts X.pts) (s : IsSum Q.pts N.pts Y.pts) :
    ∃ Z : Four, Z.Closed ∧ IsSum P.pts Q.pts Z.pts ∧ IsSum Z.pts N.pts X.pts := by
  obtain ⟨C⟩ := s
  obtain ⟨D⟩ := d
  obtain ⟨D',b,hb,dis,eq⟩ := Association.position_ball m cq cy C D
  obtain ⟨Z,E,cz,same,he⟩ := sum_at_balls r cp cq D'.first hb
  let T : Association.Triple P Q N Y X Z :=
    ⟨C,D',E,same,by rw [he]; exact dis,by rw [he]; exact eq⟩
  exact ⟨Z,cz,⟨E⟩,T.regroup a cp cx cz⟩

/-- Collect the copies of S¹ × S³ in a single summand J, leaving the
other summand N unchanged. This holds for any closed N. -/
theorem WithHandles.separate (r : SmoothReplacement) (D : Disks.Parametrized)
    (b : SupportedBoundaryGerm) {N X : Four} {s : ℕ} (hn : N.Closed) (hx : X.Closed)
    (h : WithHandles s N.pts X.pts) :
    ∃ J : Four, IsJ s J ∧ IsSum J.pts N.pts X.pts := by
  induction s generalizing X with
  | zero =>
    obtain ⟨S,hS,cS,⟨d⟩⟩ := standard_sphere_unit N hn
    obtain ⟨f,hf⟩ := (show Diffeomorphic N.pts X.pts from h)
    exact ⟨S,⟨cS,by rw [hS]; exact Diffeomorphic.refl _⟩,⟨(FixedGluing.swap d).post hf⟩⟩
  | succ s ih =>
    obtain ⟨Y,cy,t,d⟩ := h
    obtain ⟨Q,hQ,c⟩ := ih cy t
    obtain ⟨P,hP,cp⟩ := product_body
    have e : IsSum P.pts Y.pts X.pts := by rw [hP]; exact d
    obtain ⟨J,cJ,z,q⟩ := e.associate r (Disks.standard_ball_motion D) (standard_attachment b)
      cp hQ.1 cy hx c
    rw [hP] at z
    exact ⟨J,⟨cJ,Q,hQ.1,hQ.2,z⟩,q⟩

end Brunnian
