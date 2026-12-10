import EmbeddedSurfaces.Geometry.RimVerticalMeridianPropagation
import EmbeddedSurfaces.Geometry.SeedNormalAbelianization
import EmbeddedSurfaces.Algebra.ConjugatedOdd

/-! The signed character of a geometric rim replacement and its kernel under
ordinary cyclic abelianization hypotheses on the two incoming factors. -/
noncomputable section
open Function Set OAI.AlgebraicTopology.VanKampen
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
namespace EmbeddedSurfaces.Geometry.Rim.SuccessorCharacter
open RimIncidence Cutoff Alexander Amalgam PositiveAbelianization
open Group.Abelianization

/-- A positive character on a group with cyclic abelianization already fixes
the signed abelianization isomorphism. -/
def signed {G : Type*} [Group G] (χ : G →* Zc) (m : G) (pos : χ m=.ofAdd 1)
    (cyclic : IsCyclic (Group.Abelianization G)) : Group.Abelianization G ≃* Zc := by
  let a : Marking G := ⟨χ,m,pos⟩
  let f := lift χ
  letI := cyclic
  have onto : Surjective f := fun n => ⟨of (powers a n),character_powers a n⟩
  exact MulEquiv.ofBijective f ⟨Seed.Meridian.injective_of_cyclic f onto,onto⟩

theorem signed_apply {G : Type*} [Group G] (χ : G →* Zc) (m : G) (pos : χ m=.ofAdd 1)
    (cyclic : IsCyclic (Group.Abelianization G)) (x : G) : signed χ m pos cyclic (of x)=χ x := rfl

theorem kernel {G : Type*} [Group G] (χ : G →* Zc) (m : G) (pos : χ m=.ofAdd 1)
    (cyclic : IsCyclic (Group.Abelianization G)) : χ.ker = commutator G :=
  ker_character (a:=⟨χ,m,pos⟩) (of_equiv _ (signed χ m pos cyclic) pos)

theorem cyclic_transport {G H : Type*} [Group G] [Group H] (e : G ≃* H)
    (h : IsCyclic (Group.Abelianization G)) : IsCyclic (Group.Abelianization H) :=
  e.abelianizationCongr.isCyclic.mp h

/-- The physical push-off is null for a positive integral character. When the
local cyclicity input holds, the same character has exactly the derived group
as its kernel and every pushed surface loop is a commutator product. -/
def Normalized {G S : Type*} [Group G] [Group S] (m : G) (push : S →* G) (localCyclicity : Prop) : Prop :=
  ∃ η : G →* Zc, η m=.ofAdd 1 ∧ η.comp push=1 ∧
    (localCyclicity → η.ker = commutator G ∧ push.range ≤ commutator G)

theorem normalized_of {G S : Type*} [Group G] [Group S] {m : G} {push : S →* G} {P : Prop}
    (η : G →* Zc) (pos : η m=.ofAdd 1) (null : η.comp push=1)
    (cyclic : P → IsCyclic (Group.Abelianization G)) : Normalized m push P := by
  refine ⟨η,pos,null,fun h => ?_⟩
  have e := kernel η m pos (cyclic h)
  refine ⟨e,?_⟩
  rintro _ ⟨x,rfl⟩
  rw [←e]
  exact DFunLike.congr_fun null x

theorem on_conj {G B : Type*} [Group G] [CommGroup B] (ψ : G →* B) (a b : G) :
    ψ (MulAut.conj a b) = ψ b := by
  simp [MulAut.conj_apply,mul_comm]

variable {X : ClosedOriented 4} {F : SurfaceIn X} (c : Coordinates F) {k : LongArc} (s : Cutoff k)
local notation "L" => oldEdge c s
local notation "R" => RimSurgery.knotEdge (meridian s.normalCircle 1)
local instance : PathConnectedSpace (c.outside k s.radius) := outsideConnected _ _
local instance : PathConnectedSpace (SliceExterior k) := k.complement_pathConnected

theorem extend_character (χ : OldGroup c s →* Zc) (η : Loops _ (s.normalCircle 1) →* Zc)
    (positive : χ (oldMeridian c s)=.ofAdd 1) (null : χ (oldSlope c s)=1)
    (localPos : η (meridian s.normalCircle 1)=.ofAdd 1) :
    ∃ ψ : GroupPushout L R →* Zc,
      (∀ x, ψ (left L R x)=χ x) ∧ (∀ x, ψ (right L R x)=η x.1) ∧
      (IsCyclic (Group.Abelianization (OldGroup c s)) →
       IsCyclic (Group.Abelianization (Loops _ (s.normalCircle 1))) →
       IsCyclic (Group.Abelianization (GroupPushout L R))) := by
  let a : Marking (OldGroup c s) := ⟨χ,oldMeridian c s,positive⟩
  let b : Marking (Loops _ (s.normalCircle 1)) := ⟨η,meridian s.normalCircle 1,localPos⟩
  have det (z : Zc × Zc) : χ (L z)=z.1 := by
    rw [old_edge_powers,map_mul,map_zpow,map_zpow,positive,null,one_zpow,mul_one]
    exact (MonoidHom.apply_mint _ (MonoidHom.id Zc) _).symm
  refine ⟨ConjugatedOdd.firstCharacter L b χ det,fun _ => lift_left ..,fun _ => lift_right ..,?_⟩
  intro cg ck
  have ga : Generated a := of_equiv _ (signed χ a.meridian positive cg) positive
  have gb : Generated b := of_equiv _ (signed η b.meridian localPos ck) localPos
  have derived : oldSlope c s ∈ commutator (OldGroup c s) := by rw [←ker_character ga]; exact null
  let e := (surgeryGroup c s).symm.trans (markedPresentation c s a b rfl rfl)
  let f := e.abelianizationCongr.trans (equiv (rim (oldSlope c s) (marked_commute c s a rfl) derived ga gb))
  exact f.isCyclic.mpr inferInstance

open Seed Seed.DiskHistory Seed.SurfaceFactor in
/-- At the base of the disk history ordinary cyclic abelianizations of the
knot groups suffice. The positive local characters fix all the signs. -/
theorem preliminary_cyclic {g : ℕ} (hg : 0<g) (p : StandardSphere 4) (A : Euclid 4 ≃L[ℝ] Puncture.Four)
    (a : Fin g → LongArc) (s : ∀ i, Cutoff (a i))
    (o : Orientation 2 (surface g)) (v : Orientation 4 (StandardSphere 4))
    (marks : ∀ i, Loops _ (FramedTube.endCircle (s i) 1) →* Zc)
    (pos : ∀ i, marks i (meridian (FramedTube.endCircle (s i)) 1)=.ofAdd 1)
    (cyclic : ∀ i, IsCyclic (Group.Abelianization (Loops _ (FramedTube.endCircle (s i) 1)))) :
    IsCyclic (Group.Abelianization (Loops _ (Seed.DiskWhiskers.base p A a s))) := by
  let A₀ i := signed (marks i) _ (pos i) (cyclic i)
  obtain ⟨e,_,_⟩ := geometric_abelianization p A a s o v A₀ pos hg
  exact e.isCyclic.mpr inferInstance

end EmbeddedSurfaces.Geometry.Rim.SuccessorCharacter
#print axioms EmbeddedSurfaces.Geometry.Rim.SuccessorCharacter.signed
#print axioms EmbeddedSurfaces.Geometry.Rim.SuccessorCharacter.kernel
#print axioms EmbeddedSurfaces.Geometry.Rim.SuccessorCharacter.extend_character
#print axioms EmbeddedSurfaces.Geometry.Rim.SuccessorCharacter.preliminary_cyclic
