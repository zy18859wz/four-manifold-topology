import SurgeryAxis
import Mathlib.GroupTheory.GroupAction.SubMulAction.OfFixingSubgroup
import TowerTorsion
import EmbeddedSurfaces.Algebra.BoundaryPair

/-! Successive curves with one crossing, and finite induction in the
specified twice-punctured cut presentations. The input cut isomorphisms
identify the loops of the fixed source group. -/
namespace EmbeddedSurfaces.SurgerySpan
open Alexander HNNLongitude TauCeti MulAction ProductRecognition RecognizedTower
open scoped Pointwise
universe u v w
variable {P : Type v} [Group P] {G K : Type u} [Group G] [Group K] {R : Type w} [Group R]

private noncomputable def powersEquiv {F : Type*} [Group F] (x : F)
    (hi : Function.Injective fun n : ℤ => x ^ n) : Multiplicative ℤ ≃* Subgroup.zpowers x :=
  MulEquiv.ofBijective ((zpowersHom F x).codRestrict (Subgroup.zpowers x)
    (fun z => Subgroup.zpow_mem_zpowers x z.toAdd)) ⟨fun a b h => hi (congrArg Subtype.val h),
      fun z => by obtain ⟨n,hn⟩ := z.2; exact ⟨Multiplicative.ofAdd n,Subtype.ext hn⟩⟩

private theorem powersEquiv_one {F : Type*} [Group F] (x : F) (hi) :
    powersEquiv x hi (Multiplicative.ofAdd 1) = ⟨x,Subgroup.mem_zpowers x⟩ :=
  Subtype.ext (zpow_one _)

/-- In the basis of a twice-punctured genus-r surface the first boundary is
c and the second is the inverse of the boundary word with the induced
orientation, because both are traversed in the same annular direction. -/
noncomputable def surfaceCut (r : ℕ) : Cut (FreeBoundary.SurfaceFree r) := by
  let p := FreeBoundary.firstBoundary r
  let m := (FreeBoundary.secondBoundary r)⁻¹
  let e₁ := powersEquiv p (IsMulTorsionFree.zpow_right_injective (FreeBoundary.boundary_nontrivial r).1)
  let e₂ := powersEquiv m (IsMulTorsionFree.zpow_right_injective (inv_ne_one.mpr (FreeBoundary.boundary_nontrivial r).2))
  refine ⟨p,m,e₁.symm.trans e₂,?_⟩
  change ↑(e₂ (e₁.symm ⟨p,Subgroup.mem_zpowers p⟩)) = m
  have he : e₁ (Multiplicative.ofAdd 1) = ⟨p,Subgroup.mem_zpowers p⟩ := powersEquiv_one .. 
  rw [← he,e₁.symm_apply_apply]
  exact congrArg Subtype.val (powersEquiv_one m _)

theorem surfaceCut_disjoint {r : ℕ} (hr : r ≠ 0) :
    Subgroup.zpowers (surfaceCut r).plus ⊓ Subgroup.zpowers (surfaceCut r).minus = ⊥ := by
  change Subgroup.zpowers (FreeBoundary.firstBoundary r) ⊓ Subgroup.zpowers (FreeBoundary.secondBoundary r)⁻¹ = ⊥
  rw [Subgroup.zpowers_inv,inf_comm]
  have he : (MulAut.conj (1 : FreeBoundary.SurfaceFree r)).toMonoidHom = MonoidHom.id _ :=
    MonoidHom.ext (fun x => by simp)
  simpa only [he,Subgroup.map_id] using FreeBoundary.boundary_cyclic_disjoint hr 1

theorem surfaceCut_infinite {r : ℕ} (pres : P ≃* (surfaceCut r).extension) :
    Function.Injective (fun n : ℤ => (curve (surfaceCut r) pres)^n) := by
  have hi := pres.symm.injective.comp (HNNExtension.of_injective (φ := (surfaceCut r).glue))
  intro n m h
  change (cutInclusion (surfaceCut r) pres (FreeBoundary.firstBoundary r))^n = _ at h
  rw [← map_zpow] at h
  change cutInclusion (surfaceCut r) pres _ = (cutInclusion (surfaceCut r) pres (FreeBoundary.firstBoundary r))^m at h
  rw [← map_zpow] at h
  exact IsMulTorsionFree.zpow_right_injective (FreeBoundary.boundary_nontrivial r).1 (hi h)

namespace Data
variable (s : Data P R G K)
abbrev μ := s.J (s.b.meridian,1)

theorem mark_eq : s.μ = s.I s.a.meridian :=
  ConcreteRimStep.meridian_identification s.a s.b s.ρ s.d (s.central s.d)

abbrev output : State P :=
  { PreliminarySpectrum.rim (⟨G,s.a⟩ : MarkedGroup) ⟨K,s.b⟩ (s.ρ s.d) (s.central s.d) with pushOff := s.ψ }

theorem output_injective : Function.Injective s.ψ := fun x y h =>
  s.faithful ((s.retract_push x).symm.trans ((congrArg s.r h).trans (s.retract_push y)))

theorem output_central (p : P) : Commute s.μ (s.ψ p) :=
  pushOff_commutes_meridian s.cut s.pres s.a s.b s.ρ (s.central s.d) s.ℓ s.ε s.central s.peripheral p

theorem output_derived (hd : ∀ p, s.ρ p ∈ commutator G) (p : P) : s.ψ p ∈ commutator _ :=
  pushOff_mem_derived s.cut s.pres s.a s.b s.ρ (s.central s.d) s.ℓ s.ε hd s.longitude_zero p

theorem output_meridian_nonabelian
    (disjoint : Subgroup.zpowers s.cut.plus ⊓ Subgroup.zpowers s.cut.minus = ⊥) :
    ∃ x y : s.Ambient, Commute x s.μ ∧ Commute y s.μ ∧ ¬Commute x y := by
  refine ⟨s.ψ s.t,s.ψ s.d,(s.output_central _).symm,(s.output_central _).symm,?_⟩
  intro h
  have hc := (commute_map_iff s.output_injective).mp h
  have htc : (MulAut.conj s.t) s.d = s.d := by rw [MulAut.conj_apply,hc.eq,mul_inv_cancel_right]
  have he : s.cut.minus = s.cut.plus := s.cut_injective ((boundary_relation s.cut s.pres).symm.trans htc)
  have hb : s.cut.plus ∈ Subgroup.zpowers s.cut.plus ⊓ Subgroup.zpowers s.cut.minus :=
    ⟨Subgroup.mem_zpowers _, he ▸ Subgroup.mem_zpowers _⟩
  rw [disjoint] at hb
  change s.cut.plus = 1 at hb
  have hd : s.d = 1 := by change cutInclusion s.cut s.pres s.cut.plus = 1; rw [hb,map_one]
  have hz := s.infinite (a₁ := 0) (a₂ := 1) (by simp [hd])
  exact (zero_ne_one : (0:ℤ) ≠ 1) hz

/-- Rebased unoriented consecutive curves are allowed. -/
def IsCrossing (p : P) : Prop := ∃ g : P, p = MulAut.conj g s.t ∨ p = MulAut.conj g s.t⁻¹

private theorem rebased (p : P) (hc : s.IsCrossing p) :
    ∃ g : P, ∃ y : s.Ambient, (y = s.ψ s.t ∨ y = (s.ψ s.t)⁻¹) ∧ s.ψ p = MulAut.conj (s.ψ g) y := by
  obtain ⟨g,h | h⟩ := hc
  · exact ⟨g,_,Or.inl rfl,by simp [h,MulAut.conj_apply]⟩
  · exact ⟨g,_,Or.inr rfl,by simp [h,MulAut.conj_apply]⟩

theorem crossing_data (p : P) (hc : s.IsCrossing p)
    (disjoint : Subgroup.zpowers s.cut.plus ⊓ Subgroup.zpowers s.cut.minus = ⊥) :
    s.T.IsHyperbolic (s.ψ p) ∧ FreeBoundary.RootFree (s.ψ p) ∧
      fixingSubgroup s.Ambient (s.T.axis (s.ψ p)) = Subgroup.zpowers s.μ := by
  obtain ⟨g,y,hy,he⟩ := s.rebased p hc
  have yl : s.T.translationLength y = 2 := by rcases hy with rfl | rfl <;> simp [s.crossing_axis.1]
  have ya : s.T.axis y = s.T.axis (s.ψ s.t) := by rcases hy with rfl | rfl <;> simp
  have len : s.T.translationLength (s.ψ p) = 2 := by rw [he,MulAut.conj_apply,GTree.translationLength_conj,yl]
  have hm : (MulAut.conj (s.ψ g)) (s.I s.a.meridian) = s.μ := by
    rw [← s.mark_eq,MulAut.conj_apply,(s.output_central g).symm.eq,mul_inv_cancel_right]
  refine ⟨GTree.translationLength_pos_iff.mp (len ▸ by decide),?_,?_⟩
  · intro k n h
    rw [← h,GTree.translationLength_zpow] at len
    have hn := s.length_ne_one k
    have hpos : 0 < s.T.translationLength k := by by_contra! hz; rw [Nat.eq_zero_of_le_zero hz,mul_zero] at len; contradiction
    have hmin : 2 ≤ s.T.translationLength k := by omega
    have h₁ : n.natAbs ≠ 0 := by intro hz; rw [hz,zero_mul] at len; contradiction
    have h₂ : n.natAbs < 2 := by by_contra! hge; have := Nat.mul_le_mul hge hmin; omega
    omega
  · rw [he,MulAut.conj_apply,← s.T.smul_axis,ya,SubMulAction.fixingSubgroup_smul_eq_fixingSubgroup_map_conj,
      s.axis_kernel disjoint,MonoidHom.map_zpowers]
    exact congrArg Subgroup.zpowers hm

/-- Full local algebraic conclusion of Theorem 8.3, including the
centralizer and transporter of every mixed power off the meridian. -/
theorem carrier [IsMulTorsionFree G] [IsMulTorsionFree K] (p : P) (hc : s.IsCrossing p)
    (disjoint : Subgroup.zpowers s.cut.plus ⊓ Subgroup.zpowers s.cut.minus = ⊥)
    (hd : ∀ x, s.ρ x ∈ commutator G) :
    let comm := s.output_central p
    Function.Injective (Rim.oldEdge s.output.mark (s.ψ p) comm) ∧
      (∀ m n : ℤ, n ≠ 0 →
        {g : s.Ambient | g⁻¹ * (s.μ ^ m * s.ψ p ^ n) * g ∈ (Rim.oldEdge s.output.mark (s.ψ p) comm).range} =
          ((Rim.oldEdge s.output.mark (s.ψ p) comm).range : Set s.output.carrier) ∧
        Subgroup.centralizer {s.μ ^ m * s.ψ p ^ n} = (Rim.oldEdge s.output.mark (s.ψ p) comm).range) ∧
      CurveRecovery.reflectsCyclicConjugates s.ψ p := by
  obtain ⟨hyp,root,kernel⟩ := s.crossing_data p hc disjoint
  have tf := TowerTorsion.rim s.a s.b (s.ρ s.d) (s.central s.d) s.edge_injective
  have zero := Group.Abelianization.commutator_le_ker s.output.mark.character (s.output_derived hd p)
  obtain ⟨_,inj,_,mixed⟩ := AxisRigidity.axis_criterion s.T hyp s.output.mark.character s.output.mark.positive
    kernel (TowerTorsion.no_involutions tf) (Or.inr ⟨zero,root⟩)
  exact ⟨inj,mixed,s.reflects p hyp⟩

end Data

/-- An explicit cut identification for a nonseparating oriented curve of
the fixed group P. The edge is the actual boundary word of a twice-punctured
positive-genus surface. -/
structure CutAt (P : Type v) [Group P] where
  rank : ℕ
  genus_pos : rank ≠ 0
  pres : P ≃* (surfaceCut rank).extension

noncomputable abbrev CutAt.curve (C : CutAt P) := HNNLongitude.curve (surfaceCut C.rank) C.pres
noncomputable abbrev CutAt.crossing (C : CutAt P) := HNNLongitude.crossing (surfaceCut C.rank) C.pres

/-- Consecutive curves admit a common adapted presentation, up to arbitrary
surface basing and inversion. These presentation isomorphisms must be
constructed geometrically for a given ordered family of curves. -/
def Follows (C D : CutAt P) : Prop :=
  ∃ g : P, D.curve = MulAut.conj g C.crossing ∨ D.curve = MulAut.conj g C.crossing⁻¹

/-- Local knot information, all external to the surface group tower. -/
structure KnotDatum (k : MarkedGroup.{u}) where
  longitude : k.carrier
  commutes : Commute k.mark.meridian longitude
  independent : ∀ n : ℤ, n ≠ 0 → longitude ^ n ∉ Subgroup.zpowers k.mark.meridian
  nullHomology : longitude ∈ commutator k.carrier
  ab : Group.Abelianization k.carrier ≃* RimSurgery.Cyclic
  positive : ab (Group.Abelianization.of k.mark.meridian) = Multiplicative.ofAdd 1
  torsionFree : IsMulTorsionFree k.carrier
  centralizers : ∀ k' : k.carrier, k' ≠ 1 → ∀ y z : k.carrier, Commute y k' → Commute z k' → Commute y z
  nonsolvable : ¬Group.IsSolvable k.carrier

/-- The seed normalization and injectivity which must be proved in both
parity constructions. Each successive cut preserves all four properties. -/
structure Normalized (a : State.{u} P) : Prop where
  faithful : Function.Injective a.pushOff
  derived : ∀ p, a.pushOff p ∈ commutator a.carrier
  central : ∀ p, Commute a.mark.meridian (a.pushOff p)
  torsionFree : IsMulTorsionFree a.carrier

variable {I : Type w} {labels : I → MarkedGroup.{u}}
structure Entry (I : Type w) (P : Type v) [Group P] where
  label : I
  cut : CutAt P
  sign : ℤˣ

noncomputable def Entry.record (e : Entry I P) : I × P := (e.label,e.cut.curve)

variable (labels)
noncomputable def entryData {a : State.{u} P} (norm : Normalized a) (e : Entry I P) (k : KnotDatum (labels e.label)) :
    Data P (FreeBoundary.SurfaceFree e.cut.rank) a.carrier (labels e.label).carrier where
  cut := surfaceCut e.cut.rank
  pres := e.cut.pres
  a := a.mark
  b := (labels e.label).mark
  ρ := a.pushOff
  faithful := norm.faithful
  central := norm.central
  zero p := Group.Abelianization.commutator_le_ker a.mark.character (norm.derived p)
  infinite := surfaceCut_infinite e.cut.pres
  ℓ := k.longitude
  ε := e.sign
  peripheral := k.commutes
  independent := k.independent
  longitude_zero := k.nullHomology
  ab := k.ab
  positive := k.positive

/-- Only the first curve needs a separate carrier and recovery proof.
The next such pair is constructed from the preceding crossing theorem. -/
structure Ready {a : State.{u} P} (n : Normalized a) (e : Entry I P) : Prop where
  localConditions : Conditions (K := (labels e.label).carrier) a.mark (a.pushOff e.cut.curve) (n.central _)
  reflection : CurveRecovery.reflectsCyclicConjugates a.pushOff e.cut.curve

noncomputable def entrySurgery {a : State.{u} P} {n : Normalized a} {e : Entry I P}
    (knots : ∀ i, KnotDatum (labels i)) (ready : Ready labels n e) : Surgery a (labels e.label) e.cut.curve :=
  hnnSurgery (surfaceCut e.cut.rank) e.cut.pres a (labels e.label) (n.central _) ready.localConditions
    (knots _).ab (knots _).positive (knots _).longitude e.sign (knots _).nullHomology ready.reflection

theorem nextNormal {a : State.{u} P} {n : Normalized a} {e : Entry I P}
    (knots : ∀ i, KnotDatum (labels i)) (ready : Ready labels n e) :
    Normalized (entrySurgery labels knots ready).result := by
  let s := entryData labels n e (knots _)
  let := n.torsionFree
  let := (knots e.label).torsionFree
  exact ⟨s.output_injective,s.output_derived n.derived,s.output_central,
    TowerTorsion.rim s.a s.b (s.ρ s.d) (s.central _) s.edge_injective⟩

theorem nextReady {a : State.{u} P} {n : Normalized a} {e f : Entry I P}
    (knots : ∀ i, KnotDatum (labels i)) (ready : Ready labels n e) (cross : Follows e.cut f.cut) :
    Ready labels (nextNormal labels knots ready) f := by
  let s := entryData labels n e (knots _)
  let := n.torsionFree
  let := (knots e.label).torsionFree
  have disj : Subgroup.zpowers s.cut.plus ⊓ Subgroup.zpowers s.cut.minus = ⊥ := surfaceCut_disjoint e.cut.genus_pos
  obtain ⟨inj,carrier,reflection⟩ := s.carrier f.cut.curve cross disj n.derived
  refine ⟨?_,reflection⟩
  exact conditions_of_knot_facts s.output.mark _ (s.output_central _) inj
    (fun m b hb g hg => (carrier m b hb).1.le hg) (s.output_derived n.derived _) (s.output_meridian_nonabelian disj)
    (knots f.label).centralizers (knots f.label).nonsolvable

private theorem assemble_from {seed a : State.{u} P} {records : List (I × P)}
    (h : History seed labels a records) (n : Normalized a) (knots : ∀ i, KnotDatum (labels i))
    (l : List (Entry I P)) (first : ∀ e ∈ l.head?, Ready labels n e)
    (chain : l.IsChain (fun e f => Follows e.cut f.cut)) (nodup : (l.map Entry.label).Nodup)
    (fresh : ∀ e ∈ l, e.label ∉ records.map Prod.fst) :
    ∃ z : State P, Nonempty (History seed labels z (records ++ l.map Entry.record)) ∧ Normalized z := by
  induction l generalizing a records with
  | nil => exact ⟨a,by simpa using (Nonempty.intro h),n⟩
  | cons e l ih =>
    have re := first e (by simp)
    let step := entrySurgery labels knots re
    let old := History.add h e.label e.cut.curve (fresh e (by simp)) step
    have hfirst : ∀ f ∈ l.head?, Ready labels (nextNormal labels knots re) f := by
      cases l with
      | nil => simp
      | cons f tail =>
        simpa only [List.head?_cons,Option.mem_some_iff,forall_eq'] using
          (nextReady labels knots re (List.isChain_cons_cons.mp chain).1)
    obtain ⟨z,H,N⟩ := ih old (nextNormal labels knots re) hfirst (List.IsChain.tail chain)
      (List.nodup_cons.mp nodup).2 (by
        intro f hf
        have hdiff : f.label ≠ e.label := fun he =>
          (List.nodup_cons.mp nodup).1 (he ▸ List.mem_map_of_mem hf)
        simpa [hdiff] using fresh f (List.mem_cons_of_mem _ hf))
    exact ⟨z,by simpa [Entry.record,List.append_assoc] using H,N⟩

/-- Corollary 8.4 at group level. The entire sequence of actual pushouts
and compatible longitude-inserted surface maps is constructed from the
seed, the list of cut identifications, and the signed chosen knots. -/
theorem assemble {seed : State.{u} P} (n : Normalized seed) (knots : ∀ i, KnotDatum (labels i))
    (l : List (Entry I P)) (first : ∀ e ∈ l.head?, Ready labels n e)
    (chain : l.IsChain (fun e f => Follows e.cut f.cut)) (distinct : (l.map Entry.label).Nodup) :
    ∃ z : State P, Nonempty (History seed labels z (l.map Entry.record)) ∧ Normalized z := by
  simpa using assemble_from labels (History.start : History seed labels seed []) n knots l first chain distinct (by simp)


/-- The entry list supplies and distinguishes the actual knots. A compatible
surface automorphism at its terminal group fixes every recorded curve up to
based conjugacy and inverse. -/
theorem assemble_and_recover {seed : State.{u} P} (n : Normalized seed) (knots : ∀ i, KnotDatum (labels i))
    (l : List (Entry I P)) (first : ∀ e ∈ l.head?, Ready labels n e)
    (chain : l.IsChain (fun e f => Follows e.cut f.cut)) (distinct : (l.map Entry.label).Nodup)
    (pairwise : DistinctLabels labels) (absent : ∀ i, Absent seed.toMarkedGroup (labels i)) :
    ∃ z : State.{u} P, Nonempty (History seed labels z (l.map Entry.record)) ∧
      ∀ (f : P ≃* P) (g : z.carrier ≃* z.carrier), g z.mark.meridian = z.mark.meridian →
        (∀ p, g (z.pushOff p) = z.pushOff (f p)) → ∀ e ∈ l,
        ∃ q : P, f e.cut.curve = MulAut.conj q e.cut.curve ∨ f e.cut.curve = MulAut.conj q e.cut.curve⁻¹ := by
  obtain ⟨z,⟨H⟩,_⟩ := assemble labels n knots l first chain distinct
  refine ⟨z,⟨H⟩,?_⟩
  intro f g hg hfg e he
  exact H.recover pairwise absent n.faithful f g hg hfg (List.mem_map.mpr ⟨e,he,rfl⟩)

end EmbeddedSurfaces.SurgerySpan
