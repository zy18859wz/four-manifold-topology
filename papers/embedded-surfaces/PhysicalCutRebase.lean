import PhysicalCutEntry
import EmbeddedSurfaces.Geometry.RimAccessRebase

/-! Transport a geometric surgery entry along a specified path of the
parameter surface to the common basepoint of the tower. -/
noncomputable section
open Function Set OAI.AlgebraicTopology.VanKampen
open scoped OAI.AlgebraicTopology.VanKampen
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 220000
namespace EmbeddedSurfaces.Geometry.Rim.History.CutSite
open RecognizedTower SurgerySpan NormalUpdate RimIncidence Amalgam RoofStep Cutoff
variable {P Q : Type*} [Group P] [Group Q] {I : Type*}

def rebaseEntry (r : Q ≃* P) (e : Entry I Q) : Entry I P :=
  ⟨e.label,⟨e.cut.rank,e.cut.genus_pos,r.symm.trans e.cut.pres⟩,e.sign⟩

theorem entry_curve (r : Q ≃* P) (e : Entry I Q) : (rebaseEntry r e).cut.curve=r e.cut.curve := rfl

private theorem inserted_domain {U G : Type*} [Group U] [Group G]
    (c : HNNLongitude.Cut U) (i : Q ≃* c.extension) (r : Q ≃* P)
    (f g : Q →* G) (f' g' : P →* G) (u : G)
    (hf : ∀w, f' (r w)=f w) (hg : ∀w,g' (r w)=g w)
    (ok : Inserted c i f g u) : Inserted c (r.symm.trans i) f' g' u := by
  let j := r.symm.trans i
  have ef : f'.comp j.symm.toMonoidHom=f.comp i.symm.toMonoidHom := MonoidHom.ext (fun a => hf (i.symm a))
  have eg : g'.comp j.symm.toMonoidHom=g.comp i.symm.toMonoidHom := MonoidHom.ext (fun a => hg (i.symm a))
  change ∃ d : Commute u ((f'.comp j.symm.toMonoidHom) (HNNExtension.of c.plus)),
    g'.comp j.symm.toMonoidHom=HNNLongitude.insert c (f'.comp j.symm.toMonoidHom) u d
  rw [ef,eg]
  exact ok

variable {S : ClosedOriented 2} {X : ClosedOriented 4} {I₀ : Type}
variable {labels : I₀ → MarkedGroup.{0}} {knots : ∀ i,KnotDatum (labels i)}
variable {x y : S.carrier} {B : Embedded S X} {A : Site S} {e : Entry I₀ (Loops S.carrier y)}

/-- All local knot, sign and longitude fields are retained. The new lead
is the given access path followed by the old lead. -/
def prepend (site : CutSite labels knots y B A e) (p : Path x y)
    (stay : ∀t,p t∈access (B.block A) A.cutoff) :
    CutSite labels knots x B A (rebaseEntry (rebase p) e) where
  θ := site.θ
  lead := p.trans site.lead
  accessible := p.source ▸ stay 0
  slope := by
    change sourceSlope (F:=B.surfaceIn) (B.block A) A.cutoff («q»:=x) site.θ (p.trans site.lead)=rebase p e.cut.curve
    exact (AccessRebase.source (F:=B.surfaceIn) (B.block A) A.cutoff (x:=x) (y:=y) p site.θ site.lead).trans
      (congrArg (fun z : Loops S.carrier y => rebase p z) site.slope)
  knot := site.knot
  positive := site.positive
  sign := site.sign
  longitude := site.longitude
  inserted := by
    let c := B.block A
    let s := A.cutoff
    let h := B.aligned A
    let m := oldEdge c s
    let n := RimSurgery.knotEdge (meridian s.normalCircle 1)
    let θ := site.θ
    let lead := site.lead
    let hx : x∈access c s := p.source ▸ stay 0
    let f := (left m n).comp ((oldMark c s B.tube h θ lead).symm.toMonoidHom.comp (B.push y))
    let g := (normalMark c s B.tube A.framed h θ lead site.accessible).toMonoidHom.comp ((B.next A).push y)
    let f' := (left m n).comp ((oldMark c s B.tube h θ (p.trans lead)).symm.toMonoidHom.comp (B.push x))
    let g' := (normalMark c s B.tube A.framed h θ (p.trans lead) hx).toMonoidHom.comp ((B.next A).push x)
    let z := right m n (Seed.BasedDiskGroup.toCenter s (A.framed.constantLongitude 1),1) ^ (site.sign:ℤ)
    have hf (w : Loops S.carrier y) : f' (rebase p w)=f w :=
      congrArg (left m n) (AccessRebase.old_push c s B.tube h p θ lead w)
    have hg (w : Loops S.carrier y) : g' (rebase p w)=g w :=
      AccessRebase.normal_push c s B.tube A.framed h p θ lead hx site.accessible stay w
    exact inserted_domain (surfaceCut e.cut.rank) e.cut.pres (rebase p) f g f' g' z hf hg site.inserted

/-- A native bank site supplies a common-base site whenever the given
common base avoids the closed band. The connecting path is constructed. -/
theorem from_bank (conn : IsPathConnected (AnnularCut.removed A.cylinder A.cutoff.d)ᶜ)
    (off : x∈(AnnularCut.removed A.cylinder A.cutoff.d)ᶜ)
    (native : Entry I₀ (Loops S.carrier (AnnularCutTraversal.diagram (B.block A) A.cutoff conn).basepoint))
    (site : CutSite labels knots _ B A native) :
    ∃ p : Path x (AnnularCutTraversal.diagram (B.block A) A.cutoff conn).basepoint,
      (∀t,p t∈access (B.block A) A.cutoff) ∧ Nonempty (CutSite labels knots x B A (rebaseEntry (rebase p) native)) := by
  obtain ⟨p,stay⟩ := AccessRebase.to_bank (B.block A) A.cutoff conn off
  exact ⟨p,stay,⟨prepend site p stay⟩⟩

private theorem independent_whiskers {Y : Type} [TopologicalSpace Y] {u v : Y}
    (a b : Path u v) (w : Loops Y v) :
    ∃ k : Loops Y u, rebase b w=MulAut.conj k (rebase a w) := by
  let k := toLoop ((.mk b : Arrow _ _) ▷ (.mk a : Arrow _ _).symm)
  refine ⟨k,?_⟩
  apply toPathClass_injective
  simp [k,MulAut.conj_apply,rebase,DisjointMeridian.atStart,rev_trans,Path.Homotopic.Quotient.trans_assoc]

/-- The two access paths to a common point may be chosen independently.
A local next-letter conjugacy survives the change even if the path used
to compare adjacent native banks differs from their new whiskers. -/
theorem follows {Y : Type} [TopologicalSpace Y] {u v w : Y}
    (a : Path u v) (b : Path u w) (between : Path v w)
    (e : Entry I (Loops Y v)) (d : Entry I (Loops Y w))
    (localStep : Follows e.cut (rebaseEntry (rebase between) d).cut) :
    Follows (rebaseEntry (rebase a) e).cut (rebaseEntry (rebase b) d).cut := by
  obtain ⟨g,next⟩ := localStep
  obtain ⟨k,outer⟩ := independent_whiskers (a.trans between) b d.cut.curve
  have move : rebase a (rebase between d.cut.curve)=rebase (a.trans between) d.cut.curve :=
    old_follow a between _
  have cmp : (rebaseEntry (rebase b) d).cut.curve = MulAut.conj k (rebase a ((rebaseEntry (rebase between) d).cut.curve)) :=
    outer.trans (congrArg (MulAut.conj k) move.symm)
  refine ⟨k * rebase a g,?_⟩
  have occur : (rebaseEntry (rebase a) e).cut.crossing=rebase a e.cut.crossing := rfl
  rcases next with eqn|eqn
  · left; rw [cmp,eqn,occur]
    simp [MulAut.conj_apply,mul_assoc]
  · right; rw [cmp,eqn,occur]
    simp [MulAut.conj_apply,mul_assoc]

end EmbeddedSurfaces.Geometry.Rim.History.CutSite
#print axioms EmbeddedSurfaces.Geometry.Rim.History.CutSite.prepend
#print axioms EmbeddedSurfaces.Geometry.Rim.History.CutSite.from_bank
#print axioms EmbeddedSurfaces.Geometry.Rim.History.CutSite.follows
