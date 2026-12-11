import SurfaceConcordance.SevenBox
import SurfaceConcordance.SevenAnn
/-! Attach the entire thickened annulus, with its two normal directions
identified only as dictated by the actual quotient of the twisted piece. -/
noncomputable section
namespace SurfaceConcordance.GraphBuild.Cyclic
open Geometric Set Topology
open Klein (Ann Mobius V reflect rim)
open scoped Manifold ContDiff
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

def radialBlock (n : ℤ) : C(Box,V) :=
  boxFlip.descend ⟨fun p => wideV n ((p.1.1,p.2),p.1.2),
    (wideV n).continuous.comp (by fun_prop)⟩ (fun p => wideV_turn n (p.1.1,p.2) p.1.2)

theorem radial_inj (n : ℤ) : Function.Injective (radialBlock n) := by
  intro x y h
  obtain ⟨⟨a,w⟩,rfl⟩ := boxQ_onto x
  obtain ⟨⟨b,v⟩,rfl⟩ := boxQ_onto y
  apply (box_eq _ _).mpr
  rcases (wideV_eq n a b w v).mp h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact .inl rfl
  · exact .inr rfl

theorem radial_cross (n : ℤ) (p : Box) (h : includeV (radialBlock n p) ∈ range includeQ) :
    ∃ u w, p = boxQ ((0,u),w) := by
  obtain ⟨⟨⟨t,u⟩,w⟩,rfl⟩ := boxQ_onto p
  rcases (wideV_in_Q_iff n (t,u) w).mp h with e|e
  · change t = 0 at e
    subst t
    exact ⟨u,w,rfl⟩
  · change t = 1 at e
    subst t
    refine ⟨u+Band.half,revW w,(box_turn _).symm.trans ?_⟩
    apply congrArg boxQ
    exact Prod.ext (Prod.ext unitInterval.symm_one rfl) rfl

def axisBox : C(Mobius,Box) := reflect.induce boxFlip
  ⟨fun t => (t,zeroW),continuous_id.prodMk continuous_const⟩
    (fun t => Prod.ext rfl revW_zero.symm)
theorem axis_mid (z) : axisBox (shrink z) = boxMid (axisBox z) := by
  obtain ⟨p,rfl⟩ := reflect.surj z
  rfl
theorem axis_out (a) : axisBox (outer a) = boxOut (a,zeroW) := rfl

variable (D : C(Flat,Q)) (hd : IsClosedEmbedding D)
    (start : ∀ u w, D ((0,u),w) = topAnn (crossW w,u))
    (n : ℤ)

theorem join_compat (start : ∀ u w, D ((0,u),w) = topAnn (crossW w,u))
    (u : Cycle) (w : Width) : includeV (radialBlock n (boxQ ((0,u),w))) =
    includeQ (D ((0,u),w)) := by
  change includeV (wideV n ((0,u),w)) = _
  rw [wideV_edge,start,seam_eq]

include hd start in
theorem join_box : ∃ L : C(Box,N), IsClosedEmbedding L ∧
    (∀ p, L (boxMid p) = includeV (radialBlock n p)) ∧
    (∀ z, L (boxOut z) = includeQ (D z)) := by
  have joint := join_compat D n start
  obtain ⟨L,m,o⟩ := paste_ranges boxMid boxOut mid_inj out_inj box_union
    (includeV.comp (radialBlock n)) (includeQ.comp D) (by
      rintro p ⟨⟨t,u⟩,w⟩ e
      obtain ⟨eq,rfl⟩ := box_cross e
      change t = 0 at eq
      subst t
      exact joint u w)
  have cross (p z) (e : L (boxMid p) = L (boxOut z)) : boxMid p = boxOut z := by
    rw [m,o] at e
    obtain ⟨u,w,rfl⟩ := radial_cross n p ⟨D z,e.symm⟩
    have q : ((0,u),w) = z := hd.injective (embed_Q.injective ((joint u w).symm.trans e))
    rw [← q,box_join]
  refine ⟨L,L.continuous.isClosedEmbedding ?_,m,o⟩
  intro x y e
  rcases box_union x with ⟨p,rfl⟩|⟨a,rfl⟩ <;>
    rcases box_union y with ⟨q,rfl⟩|⟨b,rfl⟩
  · rw [m,m] at e
    exact congrArg boxMid (radial_inj n (embed_V.injective e))
  · exact cross p b e
  · exact (cross q a e.symm).symm
  · rw [o,o] at e
    exact congrArg boxOut (hd.injective (embed_Q.injective e))

theorem box_axis {a : C(Ann,Q)} (zero : ∀ z, D (z,zeroW) = a z)
    (b : C(Mobius,N)) (old : ∀ x, b (shrink x) = includedBand n x)
    (add : ∀ z, b (outer z) = includeQ (a z))
    (L : C(Box,N)) (m : ∀ p, L (boxMid p) = includeV (radialBlock n p))
    (o : ∀ z, L (boxOut z) = includeQ (D z)) (x : Mobius) : L (axisBox x) = b x := by
  rcases mobius_union x with ⟨y,rfl⟩|⟨z,rfl⟩
  · obtain ⟨r,rfl⟩ := reflect.surj y
    rw [axis_mid,m,old]
    exact congrArg includeV (wideV_zero n r)
  · rw [axis_out,o,zero,add]

theorem box_face {T : Set N} (dis : Disjoint (range includeV) T)
    (meet : ∀ z w, includeQ (D (z,w)) ∈ T ↔ z.1 = 1)
    (L : C(Box,N)) (m : ∀ p, L (boxMid p) = includeV (radialBlock n p))
    (o : ∀ z, L (boxOut z) = includeQ (D z)) (x : Box) :
    L x ∈ T ↔ boxBase x ∈ range rim := by
  constructor
  · intro h
    rcases box_union x with ⟨y,rfl⟩|⟨⟨⟨t,u⟩,w⟩,rfl⟩
    · rw [m] at h
      exact (disjoint_left.mp dis (mem_range_self _) h).elim
    · rw [o] at h
      have e : t = 1 := (meet (t,u) w).mp h
      subst t
      exact ⟨u,(rim_outer u).symm⟩
  · rintro ⟨u,h⟩
    obtain ⟨⟨a,w⟩,rfl⟩ := boxQ_onto x
    change reflect.q (0,u) = reflect.q a at h
    rcases (reflect.eq _ _).mp h with rfl|rfl
    · rw [box_rim,o]
      exact (meet _ _).mpr rfl
    · have e : boxQ (reflect.turn (0,u),w) = boxQ ((0,u),revW w) := by
        rw [← box_turn ((0,u),revW w)]
        change boxQ _ = boxQ (reflect.turn (0,u),revW (revW w))
        rw [revW_revW]
      rw [e,box_rim,o]
      exact (meet _ _).mpr rfl

end SurfaceConcordance.GraphBuild.Cyclic

