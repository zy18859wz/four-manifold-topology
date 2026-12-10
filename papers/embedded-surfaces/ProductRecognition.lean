import SegmentStabilizers
import Mathlib.GroupTheory.Solvable
import TreeClassification
import EmbeddedSurfaces.Algebra.ConcreteRimStep

/-! Recognition in the actual surgery amalgam, including inheritance of
different labels. The knot-group facts about hyperbolic knot exteriors
enter as explicit group-theoretic hypotheses. -/
namespace EmbeddedSurfaces.ProductRecognition
open Alexander Amalgam MarkedRecognition
open scoped Pointwise
universe u v
variable {G K : Type u} [Group G] [Group K]
variable (a : Marking G) (b : Marking K) (h : G) (hc : Commute a.meridian h)

abbrev oldVertex := left (Rim.oldEdge a h hc) (RimSurgery.knotEdge b.meridian)
abbrev productVertex := right (Rim.oldEdge a h hc) (RimSurgery.knotEdge b.meridian)
abbrev coreMeridian := productVertex a b h hc (b.meridian,1)
abbrev productMark : (productVertex a b h hc).range := ⟨coreMeridian a b h hc,⟨_,rfl⟩⟩

/-- Local hypotheses in Theorem 10.8. The old transporter can be supplied
by the independent axis criterion. The last three fields are the precise
properties of the chosen hyperbolic knot group used for recognition. -/
structure Conditions : Prop where
  edgeInjective : Function.Injective (Rim.oldEdge a h hc)
  transporter : ∀ p n : ℤ, n ≠ 0 → ∀ g : G,
    g⁻¹ * (a.meridian ^ p * h ^ n) * g ∈ (Rim.oldEdge a h hc).range → g ∈ (Rim.oldEdge a h hc).range
  nullHomology : h ∈ commutator G
  meridianNonabelian : ∃ g l : G, Commute g a.meridian ∧ Commute l a.meridian ∧ ¬Commute g l
  centerless : Subgroup.center K = ⊥
  centralizers : ∀ k : K, k ≠ 1 → ∀ y z : K, Commute y k → Commute z k → Commute y z
  nonmetabelian : ∃ s t : commutator K, ¬Commute s t

/-- A group with commuting derived subgroup is solvable. Thus the
classical nonsolvability of a hyperbolic knot group supplies exactly the
obstruction used for hyperbolic witnesses on the tree. -/
theorem nonmetabelian_of_not_solvable (hn : ¬Group.IsSolvable K) :
    ∃ s t : commutator K, ¬Commute s t := by
  by_contra! h
  exact hn (Group.isSolvable_commutator_iff.mp (Group.isSolvable_of_comm (fun s t => (h s t).eq)))

/-- Form the local conditions from the classical nonabelian knot-group
centralizer and nonsolvability facts. Centerlessness follows: a nontrivial
central element would force the entire knot group to be abelian. -/
theorem conditions_of_knot_facts (hi : Function.Injective (Rim.oldEdge a h hc))
    (ht : ∀ p n : ℤ, n ≠ 0 → ∀ g : G,
      g⁻¹ * (a.meridian ^ p * h ^ n) * g ∈ (Rim.oldEdge a h hc).range → g ∈ (Rim.oldEdge a h hc).range)
    (hd : h ∈ commutator G)
    (hm : ∃ g l : G, Commute g a.meridian ∧ Commute l a.meridian ∧ ¬Commute g l)
    (hcent : ∀ k : K, k ≠ 1 → ∀ y z : K, Commute y k → Commute z k → Commute y z)
    (hns : ¬Group.IsSolvable K) : Conditions (K := K) a h hc := by
  refine ⟨hi,ht,hd,hm,?_,hcent,nonmetabelian_of_not_solvable hns⟩
  apply le_antisymm _ bot_le
  intro k hk
  by_contra hn
  apply hns
  apply Group.isSolvable_of_comm
  intro y z
  exact (hcent k hn y z (Subgroup.mem_center_iff.mp hk y) (Subgroup.mem_center_iff.mp hk z)).eq

variable {a b h hc} (hyp : Conditions (K := K) a h hc)
include hyp

private theorem nonab : ∃ x y : K, ¬Commute x y := by
  obtain ⟨s,t,hst⟩ := hyp.nonmetabelian
  exact ⟨s,t,fun he => hst ((commute_map_iff (commutator K).subtype_injective).mp he)⟩

private theorem oldSlope (n : ℤ) (hn : n ≠ 0) (g : G) :
    g⁻¹ * h ^ n * g ∈ (Rim.oldEdge a h hc).range → g ∈ (Rim.oldEdge a h hc).range := by
  simpa using hyp.transporter 0 n hn g

private theorem oldFirst (g : G) :
    g⁻¹ * h * g ∈ (Rim.oldEdge a h hc).range → g ∈ (Rim.oldEdge a h hc).range := by
  simpa using oldSlope hyp 1 one_ne_zero g

private theorem hzero : a.character h = 1 :=
  Group.Abelianization.commutator_le_ker a.character hyp.nullHomology

private theorem jInjective : Function.Injective (productVertex a b h hc) := by
  apply Monoid.PushoutI.of_injective (i := true)
  intro i
  cases i
  · exact hyp.edgeInjective
  · exact (Rim.proj_split b).injective

omit hyp in
private theorem same_mark : coreMeridian a b h hc = oldVertex a b h hc a.meridian :=
  ConcreteRimStep.meridian_identification a b (MonoidHom.id G) h hc

private theorem markReflection (v : K × RimSurgery.Cyclic) :
    (∃ q, productVertex a b h hc v = MulAut.conj q (coreMeridian a b h hc)) →
      ∃ p, v = MulAut.conj p (b.meridian,1) := by
  apply (MeridianConjugacy.right_iff a b h hc (hzero hyp) hyp.meridianNonabelian ?_ v).mp
  intro n hn g hg
  apply hyp.transporter 1 n hn g
  rw [zpow_one,mul_assoc,← (Subgroup.mem_centralizer_singleton_iff.mp hg).eq,inv_mul_cancel_left]
  exact ⟨(Multiplicative.ofAdd 1,Multiplicative.ofAdd n),by
    change a.meridian ^ (1 : ℤ) * h ^ n = _
    rw [zpow_one]⟩

/-- The product vertex and its positive meridian form a realizing pair. -/
theorem canonical_realizes :
    Realizes (coreMeridian a b h hc) b.meridian (productVertex a b h hc).range (productMark a b h hc) :=
  ConcreteRimStep.realizes a b (MonoidHom.id G) h hc hyp.edgeInjective hyp.centerless
    (nonab hyp) hyp.nullHomology (oldFirst hyp)

variable {F : Type*} [Group F] {m : F}
  {C : Subgroup (Rim.Pushout a b h hc)} {u : C}

/-- On the concrete Bass–Serre tree, every realizing centralizer for a
nonmetabelian knot label is contained in a conjugate vertex group. -/
theorem localizes (nonmeta : ∃ s t : commutator F, ¬Commute s t)
    (hr : Realizes (coreMeridian a b h hc) m C u) :
    ∃ q, C ≤ (oldVertex a b h hc).range.map (MulAut.conj q).toMonoidHom ∨
      C ≤ (productVertex a b h hc).range.map (MulAut.conj q).toMonoidHom := by
  let l := Rim.oldEdge a h hc
  let j := RimSurgery.knotEdge b.meridian
  let T := Segment.tree l j hyp.edgeInjective (Rim.proj_split b).injective
  apply TreeClassification.localizes T hr nonmeta _ _ ((left l j).comp l).range
    (Segment.vertex_stabilizer _ _ _ _) (Segment.dart_stabilizer _ _ _ _)
  · rintro _ ⟨s,rfl⟩ _ ⟨t,rfl⟩
    exact (Commute.all s t).map _
  · intro x he hd hn
    exact (TreeClassification.derived_edge_centralizer a b h hc (hzero hyp) hyp.edgeInjective
      (oldSlope hyp) x he hd hn).le

/-- First assertion of Theorem 10.8, for an actual rim-surgery group.
No uniqueness or preservation assumption on the new stage is used. -/
theorem unique_class
    (noOld : ∀ (D : Subgroup G) (v : D), ¬Realizes a.meridian b.meridian D v)
    {C : Subgroup (Rim.Pushout a b h hc)} {u : C}
    (hr : Realizes (coreMeridian a b h hc) b.meridian C u) :
    ∃ q, C = (productVertex a b h hc).range.map (MulAut.conj q).toMonoidHom ∧
      (u : Rim.Pushout a b h hc) = MulAut.conj q (coreMeridian a b h hc) :=
  unique_of_localization _ (Rim.toOld a b h hc) (retract_left _ _ _ _) a.meridian _
    (jInjective hyp) b.meridian same_mark hyp.centralizers (markReflection hyp) noOld hr
    (localizes hyp hyp.nonmetabelian hr)

/-- Second assertion of Theorem 10.8. Moving a distinct marked label into
the old vertex by conjugation gives the specified realization in the old
group itself. The retraction restricts to the inverse of its inclusion. -/
theorem inherit_distinct (nonmeta : ∃ s t : commutator F, ¬Commute s t)
    (distinct : ¬∃ e : K ≃* F, e b.meridian = m)
    (hr : Realizes (coreMeridian a b h hc) m C u) :
    ∃ q : Rim.Pushout a b h hc, let f := MulAut.conj q
      let D := C.map f.toMonoidHom
      let r := Rim.toOld a b h hc
      D ≤ (oldVertex a b h hc).range ∧
        Realizes a.meridian m (D.map r) ((r.subgroupMap D) ((f.subgroupMap C) u)) :=
  inherit_distinct_of_localization _ (Rim.toOld a b h hc) (retract_left _ _ _ _) a.meridian _
    (jInjective hyp) b.meridian same_mark hyp.centralizers (markReflection hyp) (canonical_realizes hyp)
    distinct hr (localizes hyp nonmeta hr)

/-- Recognition of the conjugacy class of the product vertex under every
positive-meridian-preserving automorphism, now a consequence of classification. -/
theorem recognizes
    (noOld : ∀ (D : Subgroup G) (v : D), ¬Realizes a.meridian b.meridian D v)
    (f : Rim.Pushout a b h hc ≃* Rim.Pushout a b h hc)
    (hf : f (coreMeridian a b h hc) = coreMeridian a b h hc) :
    ∃ q, (productVertex a b h hc).range.map f.toMonoidHom =
      (productVertex a b h hc).range.map (MulAut.conj q).toMonoidHom :=
  recognizes_of_unique (canonical_realizes hyp) (fun _ _ hr => unique_class hyp noOld hr) f hf

/-- The canonical collapse of a recognized stage admits a unique
descent of a marked automorphism. The kernel equality and the vertex
recognition used to construct it both refer to this actual pushout. -/
theorem unique_descent
    (e : Group.Abelianization K ≃* RimSurgery.Cyclic)
    (hp : e (Group.Abelianization.of b.meridian) = Multiplicative.ofAdd 1)
    (noOld : ∀ (D : Subgroup G) (v : D), ¬Realizes a.meridian b.meridian D v)
    (f : Rim.Pushout a b h hc ≃* Rim.Pushout a b h hc)
    (hf : f (coreMeridian a b h hc) = coreMeridian a b h hc) :
    let r := RimSurgery.collapse (Rim.oldEdge a h hc) b.meridian e hp
    ∃! g : G ≃* G, ∀ y, g (r y) = r (f y) := by
  obtain ⟨q,hq⟩ := recognizes hyp noOld f hf
  exact Descent.existsUnique_descend _ (retract_surjective _ _ _ _) f
    (RimSurgery.ker_invariant _ _ e hp f q hq)

omit hyp in
/-- The full §6.5 axis criterion discharges the old edge-injection and
transporter hypotheses of the recognition theorem on one and the same
old stage. -/
theorem conditions_of_axis (T : TauCeti.GTree G) (hh : T.IsHyperbolic h)
    (hfix : fixingSubgroup G (T.axis h) = Subgroup.zpowers a.meridian)
    (htf : ∀ x : G, x ^ 2 = 1 → x = 1)
    (alt : (∀ g ∈ MulAction.stabilizer G (T.axis h), ∃ n : ℤ,
      ∀ v ∈ T.axis h, g • v = h ^ n • v) ∨ (a.character h = 1 ∧ FreeBoundary.RootFree h))
    (hd : h ∈ commutator G)
    (hm : ∃ g l : G, Commute g a.meridian ∧ Commute l a.meridian ∧ ¬Commute g l)
    (hk : Subgroup.center K = ⊥)
    (hcK : ∀ k : K, k ≠ 1 → ∀ y z : K, Commute y k → Commute z k → Commute y z)
    (hn : ∃ s t : commutator K, ¬Commute s t) :
    Conditions (K := K) a h hc := by
  obtain ⟨c,hi,_,ht⟩ := AxisRigidity.axis_criterion T hh a.character a.positive hfix htf alt
  refine ⟨hi,?_,hd,hm,hk,hcK,hn⟩
  intro p n hne g hg
  exact (ht p n hne).1.le hg

omit hyp in
/-- The concrete step of the reverse induction now uses no assumption
of uniqueness or recognition in the new amalgam. -/
noncomputable def recognized_step {P : Type v} [Group P] (ρ : P →* G) (d : P)
    (hc : Commute a.meridian (ρ d)) (hyp : Conditions (K := K) a (ρ d) hc)
    (e : Group.Abelianization K ≃* RimSurgery.Cyclic)
    (hp : e (Group.Abelianization.of b.meridian) = Multiplicative.ofAdd 1)
    (noOld : ∀ (D : Subgroup G) (v : D), ¬Realizes a.meridian b.meridian D v)
    (ψ : P →* Rim.Pushout a b (ρ d) hc) (basepoint : Rim.Pushout a b (ρ d) hc)
    (compat : ∀ p, RimSurgery.collapse (Rim.oldEdge a (ρ d) hc) b.meridian e hp (ψ p) = ρ p)
    (create : Subgroup.zpowers (ψ d) = Subgroup.zpowers
      (MulAut.conj basepoint (productVertex a b (ρ d) hc (1,Multiplicative.ofAdd 1))))
    (oldConjugacy : CurveRecovery.reflectsCyclicConjugates ρ d) :
    ReverseInduction.Step (ConcreteRimStep.oldStage a ρ) (ConcreteRimStep.newStage a b ρ d hc ψ) d :=
  ConcreteRimStep.step a b ρ d hc e hp hyp.edgeInjective hyp.centerless
    (nonab hyp) hyp.nullHomology (oldFirst hyp) ψ basepoint compat create oldConjugacy
    (fun _ _ hr => unique_class hyp noOld hr)

end EmbeddedSurfaces.ProductRecognition

#print axioms EmbeddedSurfaces.ProductRecognition.canonical_realizes
#print axioms EmbeddedSurfaces.ProductRecognition.localizes
#print axioms EmbeddedSurfaces.ProductRecognition.unique_class
#print axioms EmbeddedSurfaces.ProductRecognition.inherit_distinct
#print axioms EmbeddedSurfaces.ProductRecognition.recognizes

#print axioms EmbeddedSurfaces.ProductRecognition.unique_descent
#print axioms EmbeddedSurfaces.ProductRecognition.conditions_of_axis
#print axioms EmbeddedSurfaces.ProductRecognition.recognized_step

#print axioms EmbeddedSurfaces.ProductRecognition.nonmetabelian_of_not_solvable
#print axioms EmbeddedSurfaces.ProductRecognition.conditions_of_knot_facts
