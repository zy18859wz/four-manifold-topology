import SurfaceConcordance.GraphBuildDetector

/-! The pullback of the untwisted annulus mapping torus to the double.
It is connected because it is already connected over the bundle piece. -/
noncomputable section
namespace SurfaceConcordance.GraphBuild
open Topology Set
open Klein (Ann V joint reflect Mobius)
set_option maxHeartbeats 900000
set_option backward.isDefEq.respectTransparency false

abbrev Untwisted := Ann × Cycle
def pullSet : Set (N × Untwisted) := {p | retractV p.1 = joint.q p.2}
abbrev LiftN := ↥pullSet

instance lift_compact : CompactSpace LiftN :=
  isCompact_iff_compactSpace.mp (isClosed_eq (retractV.continuous.comp continuous_fst)
    (joint.continuous_q.comp continuous_snd)).isCompact

def projection : C(LiftN,N) :=
  ⟨fun z => z.1.1,continuous_subtype_val.fst⟩

def invol : C(LiftN,LiftN) :=
  ⟨fun z => ⟨(z.1.1,joint.turn z.1.2),
    (show retractV z.1.1 = joint.q z.1.2 from z.property).trans (joint.q_turn _).symm⟩,
    (continuous_subtype_val.fst.prodMk
      (joint.cont_turn.comp continuous_subtype_val.snd)).subtype_mk _⟩

theorem invol_sq : Function.Involutive invol := fun z =>
  Subtype.ext (Prod.ext rfl (joint.twice z.1.2))

theorem invol_free (z : LiftN) : invol z ≠ z :=
  fun e => joint.free z.1.2 (congrArg (fun w : LiftN => w.val.2) e)

theorem projection_onto : Function.Surjective projection := by
  intro x
  obtain ⟨u,h⟩ := joint.surj (retractV x)
  exact ⟨⟨(x,u),h.symm⟩,rfl⟩

theorem fibers (x y : LiftN) :
    projection x = projection y ↔ y = x ∨ y = invol x := by
  constructor
  · intro h
    have e : joint.q x.1.2 = joint.q y.1.2 :=
      Eq.trans (Eq.symm x.property) ((congrArg retractV h).trans y.property)
    rcases (joint.eq _ _).mp e with eq|eq
    · exact .inl (Subtype.ext (Prod.ext h.symm eq))
    · exact .inr (Subtype.ext (Prod.ext h.symm eq))
  · rintro (rfl|rfl) <;> rfl

theorem cover : IsCoveringMap projection :=
  Band.covering_of_involution invol invol_sq invol_free invol.continuous projection
    (.of_surjective_continuous projection_onto projection.continuous) fibers

def liftV : C(Untwisted,LiftN) :=
  ⟨fun z => ⟨(includeV (joint.q z),z),rfl⟩,
    ((includeV.continuous.comp joint.continuous_q).prodMk continuous_id).subtype_mk _⟩

theorem liftV_closed : IsClosedEmbedding liftV :=
  liftV.continuous.isClosedEmbedding (fun _ _ e => congrArg (fun z : LiftN => z.1.2) e)

theorem preimage_V : projection ⁻¹' range includeV = range liftV := by
  ext x
  constructor
  · rintro ⟨v,hv⟩
    have he : v = joint.q x.1.2 := (congrArg retractV hv).trans x.property
    exact ⟨x.1.2,Subtype.ext (Prod.ext ((congrArg includeV he.symm).trans hv) rfl)⟩
  · rintro ⟨u,rfl⟩
    exact ⟨joint.q u,rfl⟩

theorem reaches_V (x : LiftN) : ∃ y, Joined x (liftV y) := by
  let a := PathConnectedSpace.somePath (projection x) baseN
  let l := cover.liftPath a x a.source
  have h : l 1 ∈ projection ⁻¹' range includeV :=
    ⟨Klein.base,((congrFun (cover.liftPath_lifts a x a.source) 1).trans a.target).symm⟩
  rw [preimage_V] at h
  obtain ⟨y,hy⟩ := h
  exact ⟨y,⟨⟨l,cover.liftPath_zero a x a.source,hy.symm⟩⟩⟩

instance lift_connected : PathConnectedSpace LiftN where
  nonempty := ⟨liftV ((0,0),0)⟩
  joined x y := by
    haveI : PathConnectedSpace I := isPathConnected_iff_pathConnectedSpace.mp
      ((convex_Icc (0:ℝ) 1).isPathConnected (nonempty_Icc.mpr zero_le_one))
    obtain ⟨a,ha⟩ := reaches_V x
    obtain ⟨b,hb⟩ := reaches_V y
    exact (ha.trans ((PathConnectedSpace.joined a b).map liftV.continuous)).trans hb.symm

def sectionQ : C(Q,LiftN) :=
  ⟨fun z => ⟨(includeQ z,((0,ang (transverse z.1)),longitudinal z.1)),rfl⟩,
   (includeQ.continuous.prodMk ((continuous_const.prodMk
    (ang.continuous.comp (transverse.continuous.comp continuous_fst))).prodMk
    (longitudinal.continuous.comp continuous_fst))).subtype_mk _⟩

theorem sectionQ_projection (z : Q) : projection (sectionQ z) = includeQ z := rfl

theorem sectionQ_closed : IsClosedEmbedding sectionQ :=
  sectionQ.continuous.isClosedEmbedding fun _ _ h => embed_Q.injective (congrArg projection h)

theorem split_Q : projection ⁻¹' range includeQ =
    range sectionQ ∪ range (invol.comp sectionQ) ∧
    Disjoint (range sectionQ) (range (invol.comp sectionQ)) := by
  constructor
  · ext z
    constructor
    · rintro ⟨q,h⟩
      rcases (fibers (sectionQ q) z).mp h with eq|eq
      · exact .inl ⟨q,eq.symm⟩
      · exact .inr ⟨q,eq.symm⟩
    · rintro (⟨q,rfl⟩|⟨q,rfl⟩) <;> exact ⟨q,rfl⟩
  · rw [disjoint_left]
    rintro z ⟨x,rfl⟩ ⟨y,h⟩
    have e : y = x := embed_Q.injective (congrArg projection h)
    subst y
    exact invol_free _ h

def annulusAbove (n : ℤ) : C(Ann,LiftN) :=
  liftV.comp ⟨fun z => (Klein.arc n z.1,z.2),
    ((Klein.arc n).continuous.comp continuous_fst).prodMk continuous_snd⟩

theorem annulus_closed (n : ℤ) : IsClosedEmbedding (annulusAbove n) :=
  (annulusAbove n).continuous.isClosedEmbedding fun _ _ h =>
    congrArg (fun u : LiftN => (u.1.2.1.1,u.1.2.2)) h

theorem annulus_descends (n : ℤ) (z : Ann) :
    projection (annulusAbove n z) = includedBand n (reflect.q z) := rfl

theorem annulus_turn (n : ℤ) (z : Ann) :
    annulusAbove n (reflect.turn z) = invol (annulusAbove n z) := by
  apply Subtype.ext
  apply Prod.ext
  · change includedBand n (reflect.q (reflect.turn z)) = includedBand n (reflect.q z)
    rw [reflect.q_turn]
  · exact Prod.ext (Klein.arc_compatible n z.1) rfl

theorem band_preimage (n : ℤ) :
    projection ⁻¹' range (includedBand n) = range (annulusAbove n) := by
  ext z
  constructor
  · rintro ⟨x,h⟩
    obtain ⟨a,rfl⟩ := reflect.surj x
    rcases (fibers (annulusAbove n a) z).mp h with e|e
    · exact ⟨a,e.symm⟩
    · exact ⟨_,(annulus_turn n a).trans e.symm⟩
  · rintro ⟨a,rfl⟩
    exact ⟨reflect.q a,rfl⟩

theorem annulus_boundary (n : ℤ) (u : Cycle) :
    annulusAbove n (0,u) = sectionQ (topAnn (Concat.mid,u)) := by
  apply Subtype.ext
  apply Prod.ext
  · exact identified_rim n u
  · change ((0,(((n:ℝ)*0:ℝ):Cycle)),u) =
      ((0,ang (transverse (annular (Concat.mid,u)))),longitudinal (annular (Concat.mid,u)))
    rw [transverse_annular,longitudinal_annular,mul_zero,AddCircle.coe_zero]
    change ((0,0),u) = ((0,longitude Concat.mid),u)
    rw [longitude_zero]

end SurfaceConcordance.GraphBuild
